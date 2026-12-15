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

use crate::{
    backends::plonky2::mainpod::{self, Prover},
    frontend::{self, MainPodBuilder, SerializedMainPod},
    middleware::{
        containers::Set, CustomPredicateRef, Params, Predicate, Statement, StatementArg, Value,
        ValueRef, EMPTY_VALUE,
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
