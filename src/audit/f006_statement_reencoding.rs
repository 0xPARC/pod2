//! # Finding 6 (Low–Medium): public statements can be re-encoded without changing their hash
//!
//! ## Where
//!
//! - `StatementArg::None` and `StatementArg::Literal(v)` with `v.raw() == EMPTY_VALUE` have
//!   identical field encodings (`src/middleware/statement.rs` ~L572-591). Every empty container
//!   (Set, Dictionary, Array) has root `EMPTY_HASH = 0`, so this case is realistic.
//! - The native conversion of backend `Custom` and `Intro` statements to middleware statements
//!   (`src/backends/plonky2/mainpod/statement.rs`, the `filter_map` in the `Custom`/`Intro` arms)
//!   silently **drops** `None` args, even interior ones.
//!
//! ## Impact
//!
//! A real, verified MainPod proving `two_equal({}, 5, {})` can be re-serialized with
//! `[None, 5, None]` as the args. The statements root is unchanged, so `verify()` passes, and the
//! exposed middleware statement becomes `two_equal(5)`. The args are shifted and the arity is 1
//! against `args_len = 3`. A consumer that reads args by position sees a statement that was never
//! proved.
//!
//! Related re-encodings that keep the hash:
//! - an `Intro` statement's predicate `name` and `args_len` aren't hashed (only the vd hash is),
//!   so they can be changed freely;
//! - typed values with the same raw value (Int / Raw / Bool …) are interchangeable in the
//!   serialized form.
//!
//! ## Suggested fix
//!
//! At deserialization:
//! - require canonical args: no `None` before a non-`None` arg, and arg count equal to the
//!   predicate's arity;
//! - re-derive or canonicalize Intro metadata and typed values, or treat only the raw form as
//!   authoritative in consumers.

use std::collections::HashSet;

use plonky2::{
    iop::witness::{PartialWitness, WitnessWrite},
    plonk::{circuit_builder::CircuitBuilder, circuit_data::CircuitConfig},
};

use crate::{
    backends::plonky2::{
        basetypes::{C, F},
        circuits::{common::CircuitBuilderPod, mainpod::verify_transitive_eq_circuit},
        mainpod::{self, Prover},
        Result,
    },
    frontend::{self, MainPodBuilder, SerializedMainPod},
    middleware::{
        containers::Set, CustomPredicateRef, Hash, NativeOperation, OperationType, Params,
        Predicate, Statement, StatementArg, ToFields, Value, ValueRef, EMPTY_VALUE,
    },
};

/// PoC: re-encode a real proven `two_equal({}, 5, {})` as `two_equal(5)`; `verify()` still
/// passes.
#[test]
#[should_panic(expected = "Invalid number of arguments in custom predicate")]
fn poc_statement_arg_none_empty_literal_malleability() {
    let params = Params::default();
    let vd_set = &*crate::middleware::DEFAULT_VD_SET;
    let module = crate::lang::load_module(
        r#"
        two_equal(x,y,z) = OR(
            Equal(x,y)
            Equal(y,z)
            Equal(x,z)
        )
        "#,
        "test",
        &params,
        &[],
    )
    .unwrap();
    let cpr = CustomPredicateRef {
        batch: module.batch.clone(),
        index: 0,
    };
    let empty = Value::from(Set::new(HashSet::new()));
    assert_eq!(empty.raw(), EMPTY_VALUE);
    let mut builder = MainPodBuilder::new(&params, vd_set);
    let eq_st = builder
        .priv_op(frontend::Operation::eq(empty.clone(), empty.clone()))
        .unwrap();
    let op = frontend::Operation::custom(cpr.clone(), [Statement::None, Statement::None, eq_st]);
    let st = Statement::Custom(
        cpr.clone(),
        vec![
            ValueRef::Literal(empty.clone()),
            ValueRef::Literal(Value::from(5)),
            ValueRef::Literal(empty.clone()),
        ],
    );
    builder.insert(true, (st, op)).unwrap();
    let pod = builder.prove(&Prover {}).unwrap();
    pod.pod.verify().unwrap();
    let ser: SerializedMainPod = pod.into();
    let mut json = serde_json::to_value(&ser).unwrap();

    let forged = mainpod::Statement(
        Predicate::Custom(cpr.clone()),
        vec![
            StatementArg::None,
            StatementArg::Literal(Value::from(5)),
            StatementArg::None,
        ],
    );
    json["data"]["public_statements"] = serde_json::to_value(vec![forged]).unwrap();
    let ser2: SerializedMainPod = serde_json::from_value(json).unwrap();
    let pod2 = frontend::MainPod::try_from(ser2).unwrap();
    pod2.pod.verify().expect("re-encoded real pod verifies");
    assert!(pod2.public_statements.contains(&Statement::Custom(
        cpr,
        vec![ValueRef::Literal(Value::from(5))]
    )));
}

/// PoC: the same conflation between an anchored key and a literal.  `Key(r, 0)` and `Literal(r)`
/// have the same 8 elements, so a `TransitiveEqualFromStatements` that only compares the elements
/// derives `Equal(1, 2)` from `Equal(1, Key(r, 0))` and `Equal(r, 2)`.
///
/// `Key(r, 0)` has no middleware representation, so its targets are set by hand.  This checks the
/// comparison in isolation: the other operations reject references with a zero key.
#[test]
#[should_panic(expected = "Key(r, 0) is accepted as Literal(r)")]
fn poc_transitive_eq_zero_key_literal_conflation() {
    let r = Value::from(Hash([F(5), F(6), F(7), F(8)]));
    // With `is_key`, the second arg of the first statement is `Key(r, 0)` instead of `Literal(r)`
    let transitive_eq = |is_key: bool| -> Result<()> {
        let params = Params::default();
        let mut builder = CircuitBuilder::new(CircuitConfig::standard_recursion_config());
        let st_target = builder.add_virtual_statement(false);
        let op_type_target = builder.add_virtual_operation_type();
        let op_args_target = [
            builder.add_virtual_statement(false),
            builder.add_virtual_statement(false),
        ];
        let ok = verify_transitive_eq_circuit(
            &params,
            &mut builder,
            &st_target,
            &op_type_target,
            &op_args_target,
        );
        builder.assert_one(ok.target);

        let mut pw = PartialWitness::<F>::new();
        st_target.set_targets(&mut pw, &Statement::equal(1, 2).into())?;
        op_type_target.set_targets(
            &mut pw,
            &OperationType::Native(NativeOperation::TransitiveEqualFromStatements),
        )?;
        op_args_target[1].set_targets(&mut pw, &Statement::equal(r.clone(), 2).into())?;
        let st0 = mainpod::Statement::from(Statement::equal(1, r.clone()));
        pw.set_hash_target(
            *op_args_target[0].pred_hash(),
            st0.predicate().hash().into(),
        )?;
        for (i, target) in op_args_target[0].args.iter().enumerate() {
            let arg = st0.1.get(i).cloned().unwrap_or(StatementArg::None);
            pw.set_target_arr(&target.elements, &arg.to_fields())?;
            pw.set_bool_target(target.kind.present, !arg.is_none())?;
            pw.set_bool_target(target.kind.key, is_key && i == 1)?;
        }
        let data = builder.build::<C>();
        let proof = data.prove(pw)?;
        Ok(data.verify(proof)?)
    };

    // Control: the chain through `Literal(r)` is valid.
    transitive_eq(false).expect("valid transitive equality");

    transitive_eq(true).expect("Key(r, 0) is accepted as Literal(r)");
}
