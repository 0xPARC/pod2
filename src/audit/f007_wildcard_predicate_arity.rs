//! # Finding 7 (Low): wildcard-predicate templates skip the arity check; intro pods can inject `None(args…)`
//!
//! ## Where
//!
//! `src/backends/plonky2/circuits/mainpod/mod.rs`:
//! - `make_custom_statement_circuit` (~L1462-1523), via `make_predicate_from_template_circuit`
//!   (~L1415). A template whose predicate is a wildcard, e.g. `?P(?a, ?b)`, is matched only by
//!   comparing statement encodings. The native checker additionally requires the template and the
//!   statement to have the same number of args (`check_custom_pred_argument` in
//!   `src/middleware/operation.rs` ~L829). The circuit has no such check.
//! - `normalize_statement_circuit` (~L1526-1544) replaces an intro pod's statement predicate with
//!   `Intro(vd_hash)` **only when the raw predicate is not `None`**. So any intro pod can commit a
//!   raw `None(x, y, …)` statement with arbitrary args, and it enters the statement table as a
//!   `None` statement with args. Intro pods aren't checked against the vd set, so anyone can make
//!   one.
//!
//! The root cause is that `StatementArg::None` and `Literal(0)` encode identically (see
//! finding 6), so the circuit relies on `None` padding instead of an arity check.
//!
//! ## Impact
//!
//! With `holds(P, a, b) = AND(?P(?a, ?b))`:
//! - the hardcoded `None` statement (table index 0) satisfies `?P(?a, ?b)` with `P = hash(None)`
//!   and `a = b = 0`;
//! - a 2-arg statement satisfies a 3-arg template, with the missing arg bound to zero;
//! - an injected `None(1337, 4242)` makes `holds(hash(None), 1337, 4242)` provable.
//!
//! The native checker rejects all of these.
//!
//! Severity is Low because an attacker can already make an intro pod that states
//! `Intro(own_vd)(a, b)`. So any wildcard-predicate template with an unconstrained `P` is already
//! vacuous. The gap only adds `P = hash(None)` and zero-filled arity mismatches. It matters if an
//! app or SDK pattern treats `hash(None)` as a sentinel or allowlisted value.
//!
//! The native-operations review traced every other consumer of `None` statements with args
//! (`StatementCache`, `verify_none_circuit`, `verify_replace_value_with_entry_circuit`,
//! TransitiveEq, LtToNeq, Contains…, the input statement region, public statement insertion) and
//! found nothing exploitable.
//!
//! ## Suggested fix
//!
//! - In `normalize_statement_circuit`, require that an intro pod's `None` statement has all args
//!   `None`, or always replace the predicate.
//! - For wildcard-predicate templates, add an arity check, for example by encoding the arity in
//!   the predicate or using a per-template "arg present" mask, or at least reject
//!   `P == hash(None)`.
//!
//! Fixing this changes the MainPod circuit, so the vd set must be regenerated.

use plonky2::{
    iop::witness::PartialWitness,
    plonk::{circuit_builder::CircuitBuilder, circuit_data::CircuitConfig},
};

use crate::{
    backends::plonky2::{
        basetypes::{C, F},
        circuits::{
            common::CircuitBuilderPod,
            mainpod::{make_custom_statement_circuit, tests::OpenedInputStatement},
        },
        mainpod, Result,
    },
    frontend::{self, CustomPredicateBatchBuilder, StatementTmplBuilder},
    middleware::{
        self, CustomPredicateRef, Hash, NativePredicate, OperationType, Params, Predicate,
        Statement, StatementArg, Value, ValueRef, BASE_PARAMS, EMPTY_VALUE,
    },
};

/// Verifier data hash of the attacker's intro pod.
const INTRO_VD_HASH: Hash = Hash([F(1), F(2), F(3), F(4)]);

fn value_ref(v: impl Into<ValueRef>) -> ValueRef {
    v.into()
}

/// Proves the `make_custom_statement_circuit` gadget in isolation. Unlike the helper in
/// `circuits/mainpod/tests.rs`, it takes *backend* statements, so we can feed statements that
/// the middleware type can't represent (e.g. `None` with args).
///
/// With `from_intro_pod`, the first op arg isn't a free witness: it's opened from an intro pod
/// with the same circuit that the MainPod uses, so it has to pass the checks done there.
fn custom_gadget_backend(
    params: &Params,
    custom_predicate: CustomPredicateRef,
    mut op_args: Vec<mainpod::Statement>,
    mut args: Vec<Value>,
    expected_st: mainpod::Statement,
    from_intro_pod: bool,
) -> Result<()> {
    for _ in op_args.len()..BASE_PARAMS.max_operation_args {
        op_args.push(mainpod::Statement::none());
    }
    for _ in args.len()..params.max_custom_predicate_wildcards {
        args.push(Value::from(EMPTY_VALUE));
    }
    let config = CircuitConfig::standard_recursion_config();
    let mut builder = CircuitBuilder::new(config);
    let custom_predicate_target = builder.add_virtual_custom_predicate_entry();
    let mut op_args_target: Vec<_> = (0..op_args.len())
        .map(|_| builder.add_virtual_statement(false))
        .collect();
    let opened = from_intro_pod.then(|| OpenedInputStatement::new(&mut builder));
    if let Some(opened) = &opened {
        op_args_target[0] = opened.statement.clone();
    }
    let args_target: Vec<_> = (0..args.len())
        .map(|_| builder.add_virtual_value())
        .collect();
    let (st_target, op_type_target) = make_custom_statement_circuit(
        params,
        &mut builder,
        &custom_predicate_target,
        &op_args_target,
        &args_target,
    )?;
    let mut pw = PartialWitness::<F>::new();
    custom_predicate_target.set_targets(&mut pw, &custom_predicate)?;
    if let Some(opened) = &opened {
        opened.set_targets(&mut pw, false, INTRO_VD_HASH, &op_args[0])?;
    }
    for (t, a) in op_args_target
        .iter()
        .zip(op_args.iter())
        .skip(from_intro_pod as usize)
    {
        t.set_targets(&mut pw, a)?;
    }
    for (t, a) in args_target.iter().zip(args.iter()) {
        t.set_targets(&mut pw, &Value::from(a.raw()))?;
    }
    st_target.set_targets(&mut pw, &expected_st)?;
    op_type_target.set_targets(&mut pw, &OperationType::Custom(custom_predicate))?;
    let data = builder.build::<C>();
    let proof = data.prove(pw)?;
    Ok(data.verify(proof)?)
}

/// `holds(P, a, b) = AND( ?P(?a, ?b) )`
fn holds_batch(params: &Params) -> frontend::Result<CustomPredicateRef> {
    let mut builder = CustomPredicateBatchBuilder::new(params.clone(), "audit".into());
    let stb = StatementTmplBuilder::new_from_wc("P").arg("a").arg("b");
    let _ = builder.predicate_and("holds", &["P", "a", "b"], &[], &[stb])?;
    let batch = builder.finish()?;
    Ok(CustomPredicateRef::new(batch, 0))
}

/// PoC: `?P(?a, ?b)` is satisfied in-circuit by the hardcoded `None` statement, binding
/// `P = hash(None), a = b = 0`. The native check rejects the same deduction (arity 2 != 0).
#[test]
#[should_panic(expected = "was set twice with different values")]
fn poc_wildcard_pred_template_matches_none_statement() {
    let params = Params::default();
    let cpr = holds_batch(&params).unwrap();
    let none_pred_val = Value::from(Predicate::Native(NativePredicate::None).hash());
    let zero = Value::from(EMPTY_VALUE);
    let args = vec![none_pred_val.clone(), zero.clone(), zero.clone()];

    // Native check rejects
    let mw_st = Statement::Custom(
        cpr.clone(),
        vec![
            value_ref(none_pred_val.clone()),
            value_ref(zero.clone()),
            value_ref(zero.clone()),
        ],
    );
    let mw_op = middleware::Operation::Custom(cpr.clone(), vec![Statement::None]);
    assert!(mw_op.check(&params, &mw_st).is_err());

    // Circuit accepts
    let out = mainpod::Statement::from(mw_st);
    custom_gadget_backend(
        &params,
        cpr,
        vec![mainpod::Statement::none()],
        args,
        out,
        false,
    )
    .unwrap();
}

/// PoC: the same template is satisfied by a `None` statement carrying arbitrary args, as injected
/// by an intro pod (see [`poc_intro_normalization_keeps_none_with_args`]). This proves
/// `holds(hash(None), 1337, 4242)`.
#[test]
#[should_panic(expected = "was set twice with different values")]
fn poc_wildcard_pred_template_matches_none_with_args() {
    let params = Params::default();
    let cpr = holds_batch(&params).unwrap();
    let none_pred_val = Value::from(Predicate::Native(NativePredicate::None).hash());
    let a = Value::from(1337);
    let b = Value::from(4242);
    let args = vec![none_pred_val.clone(), a.clone(), b.clone()];
    let fake_none = mainpod::Statement(
        Predicate::Native(NativePredicate::None),
        vec![
            StatementArg::Literal(a.clone()),
            StatementArg::Literal(b.clone()),
        ],
    );
    let out = mainpod::Statement::from(Statement::Custom(
        cpr.clone(),
        vec![value_ref(none_pred_val), value_ref(a), value_ref(b)],
    ));
    custom_gadget_backend(
        &params,
        cpr.clone(),
        vec![fake_none.clone()],
        args,
        out,
        true,
    )
    .unwrap();

    // Sanity: wildcard values inconsistent with the op arg must be rejected.
    let bad_args = vec![
        Value::from(Predicate::Native(NativePredicate::None).hash()),
        Value::from(1),
        Value::from(4242),
    ];
    let bad_out = mainpod::Statement::from(Statement::Custom(
        cpr.clone(),
        bad_args.iter().cloned().map(value_ref).collect(),
    ));
    assert!(custom_gadget_backend(&params, cpr, vec![fake_none], bad_args, bad_out, true).is_err());
}

/// PoC: an intro pod's raw statement `None(1337, 4242)` enters the statement table unchanged, i.e.
/// as a `None`-predicate statement with non-empty args.
#[test]
#[should_panic(expected = "was set twice with different values")]
fn poc_intro_normalization_keeps_none_with_args() {
    let open_from_intro_pod = |raw: &mainpod::Statement| -> Result<()> {
        let config = CircuitConfig::standard_recursion_config();
        let mut builder = CircuitBuilder::new(config);
        let opened = OpenedInputStatement::new(&mut builder);
        let expected = builder.add_virtual_statement(false);
        builder.connect_flattenable(&opened.statement, &expected);

        let mut pw = PartialWitness::<F>::new();
        opened.set_targets(&mut pw, false, INTRO_VD_HASH, raw)?;
        expected.set_targets(&mut pw, raw)?;
        let data = builder.build::<C>();
        let proof = data.prove(pw)?;
        Ok(data.verify(proof)?)
    };

    // Control: an intro pod can output `None` without args.
    open_from_intro_pod(&mainpod::Statement::none()).expect("None() is allowed");

    let fake_none = mainpod::Statement(
        Predicate::Native(NativePredicate::None),
        vec![
            StatementArg::Literal(Value::from(1337)),
            StatementArg::Literal(Value::from(4242)),
        ],
    );
    open_from_intro_pod(&fake_none).unwrap();
}
