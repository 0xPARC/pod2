//! # custom-1 (Info): txlib's entry-form guard template is reachable by the f07 × H2 arity gap
//!
//! This is a **consequence of two known items** (audit1 f07: wildcard-predicate templates have no
//! arity check; audit3 H2: `ReplaceValueWithEntry` writes anchored keys into padding arg slots),
//! not a new root cause. It is written down because the H2 note says it can't touch Digital
//! Objects: "txlib's wildcard template `guard(new, state_header, chain_start, chain_end)` has 4
//! wildcard-literal args, which never equal a `Key(R, K)`". That is only true for one of txlib's
//! four guard dispatches.
//!
//! ## Where
//!
//! - `make_predicate_from_template_circuit` / `make_custom_statement_circuit`
//!   (`src/backends/plonky2/circuits/mainpod/mod.rs:1430`, `:1477`): a wildcard-predicate template
//!   is matched by comparing the 44-element statement encoding only.
//! - `verify_replace_value_with_entry_circuit` (`mod.rs:1268`): zips all 5 arg slots.
//! - txlib (`digital-objects-network/libs/txlib/src/predicates/txlib.podlang`):
//!   `ReplayInsert`, `ReplayMutate` and `ReplayDelete` dispatch the type guard as
//!   `guard(obj, state_header, before_tx.chain_start, before_tx.chain_end)`: the last two args
//!   are **anchored keys** into the transaction dict. Only `ReplayActionInsert` uses four
//!   wildcard literals.
//!
//! ## Mechanism
//!
//! `before_tx.chain_start` instantiates to the arg `(before_tx, key("chain_start"))`. With H2, a
//! statement `G(obj, state_header)` of **any 2-arg predicate** `G` becomes
//! `G(obj, state_header, tx["chain_start"], tx["chain_end"])` whenever both entries hold the
//! empty value (`{}`, raw `0`): the padding slots "contain" the value 0. That 4-arg statement
//! then satisfies the 4-arg wildcard template with `guard = hash(G)`. No intro pod is needed
//! (f07's `None(args…)` injection needs one). The native checker rejects the
//! `ReplaceValueWithEntry` step.
//!
//! The literal form `guard(obj, state_header, cs, ce)` is met by a 2-arg statement only with
//! `cs = ce = {}` (raw 0), as f07 already says.
//!
//! ## Impact
//!
//! None found in DO, for two independent reasons:
//!
//! 1. `guard` is bound to `obj.type` by `tx::TxInsert/TxMutate/TxDelete`
//!    (`DictContains(obj, "type", type)`). The statement that meets the template has predicate
//!    hash `obj.type`, so the trick only applies to objects whose type is the hash of a predicate
//!    with fewer than 4 public args. SDK class guards (`IsX(state, state_header, chain0, chain)`)
//!    have exactly 4, so their statements never have a free padding slot in positions 2 and 3.
//!    An attacker-chosen type is the attacker's own class: its guard is whatever they want
//!    anyway (an intro predicate or their own custom predicate already gives that).
//! 2. The three entry-form dispatches run on the `inner_tx` that `ReplayAction` builds:
//!    `chain_start`/`chain_end` are set to `before_chain`/`after_chain`, which are Poseidon
//!    outputs (`Hash(before_tx.inputs, {}, chain_start)` and the event chain). They are `{}`
//!    only in the initial `before_tx` of `TxFinalized`, which never reaches these predicates
//!    directly (`ReplayActions` only calls `ReplayAction`, `ReplayActionsStep` and
//!    `ReplayActionInsert`).
//!
//! It would matter for an application that (a) dispatches through a wildcard predicate with
//! entry args and (b) allowlists predicate hashes of mixed arity, or uses the empty value as a
//! live state. `331a1145` (DO's pin) has the same circuit code.
//!
//! ## Suggested fix
//!
//! The f07 / H2 fixes: give statements an explicit arity (or make `None` args distinguishable
//! from the empty value), and make `ReplaceValueWithEntry` leave `None` slots alone.

use std::{collections::HashSet, iter};

use plonky2::{iop::witness::PartialWitness, plonk::circuit_data::CircuitConfig};

use crate::{
    backends::plonky2::{
        basetypes::{CircuitBuilder, C, F},
        circuits::{
            common::CircuitBuilderPod,
            mainpod::{
                make_custom_statement_circuit,
                tests::{operation_verify, Aux},
            },
        },
        mainpod::{self, OperationArg, OperationAux},
    },
    dict,
    frontend::{CustomPredicateBatchBuilder, StatementTmplBuilder as STB},
    middleware::{
        self, containers::Set, AnchoredKey, CustomPredicateRef, Key, NativeOperation,
        OperationType, Params, Predicate, Statement, StatementArg, Value, ValueRef, BASE_PARAMS,
        EMPTY_VALUE,
    },
};

/// Proves `make_custom_statement_circuit` alone, with backend statements as op args.
fn custom_gadget(
    params: &Params,
    custom_predicate: &CustomPredicateRef,
    mut op_args: Vec<mainpod::Statement>,
    mut wildcards: Vec<Value>,
    expected_st: mainpod::Statement,
) -> bool {
    op_args.resize(BASE_PARAMS.max_operation_args, mainpod::Statement::none());
    wildcards.resize(
        params.max_custom_predicate_wildcards,
        Value::from(EMPTY_VALUE),
    );
    let mut builder = CircuitBuilder::new(CircuitConfig::standard_recursion_config());
    let cp_target = builder.add_virtual_custom_predicate_entry();
    let op_args_target: Vec<_> = (0..op_args.len())
        .map(|_| builder.add_virtual_statement(false))
        .collect();
    let wildcards_target: Vec<_> = (0..wildcards.len())
        .map(|_| builder.add_virtual_value())
        .collect();
    let (st_target, _) = make_custom_statement_circuit(
        params,
        &mut builder,
        &cp_target,
        &op_args_target,
        &wildcards_target,
    )
    .unwrap();
    let mut pw = PartialWitness::<F>::new();
    cp_target.set_targets(&mut pw, custom_predicate).unwrap();
    for (t, v) in op_args_target.iter().zip(&op_args) {
        t.set_targets(&mut pw, v).unwrap();
    }
    for (t, v) in wildcards_target.iter().zip(&wildcards) {
        t.set_targets(&mut pw, &Value::from(v.raw())).unwrap();
    }
    st_target.set_targets(&mut pw, &expected_st).unwrap();
    let data = builder.build::<C>();
    data.prove(pw).is_ok_and(|proof| data.verify(proof).is_ok())
}

struct Batch {
    /// `two_arg(obj, state_header) = AND()`: stands for any predicate with 2 public args.
    two_arg: CustomPredicateRef,
    /// `dispatch_entries(obj, state_header, tx, private: guard) =
    ///      AND( guard(obj, state_header, tx.chain_start, tx.chain_end) )`
    /// The shape of the guard dispatch in txlib's `ReplayInsert` / `ReplayMutate` /
    /// `ReplayDelete`.
    dispatch_entries: CustomPredicateRef,
    /// `dispatch_literals(obj, state_header, cs, ce, private: guard) =
    ///      AND( guard(obj, state_header, cs, ce) )`
    /// The shape of the guard dispatch in txlib's `ReplayActionInsert`.
    dispatch_literals: CustomPredicateRef,
}

fn batch(params: &Params) -> Batch {
    let mut b = CustomPredicateBatchBuilder::new(params.clone(), "audit4_custom_01".into());
    b.predicate_and("two_arg", &["obj", "state_header"], &[], &[])
        .unwrap();
    b.predicate_and(
        "dispatch_entries",
        &["obj", "state_header", "tx"],
        &["guard"],
        &[STB::new_from_wc("guard")
            .arg("obj")
            .arg("state_header")
            .arg(("tx", "chain_start"))
            .arg(("tx", "chain_end"))],
    )
    .unwrap();
    b.predicate_and(
        "dispatch_literals",
        &["obj", "state_header", "cs", "ce"],
        &["guard"],
        &[STB::new_from_wc("guard")
            .arg("obj")
            .arg("state_header")
            .arg("cs")
            .arg("ce")],
    )
    .unwrap();
    let batch = b.finish().unwrap();
    Batch {
        two_arg: CustomPredicateRef::new(batch.clone(), 0),
        dispatch_entries: CustomPredicateRef::new(batch.clone(), 1),
        dispatch_literals: CustomPredicateRef::new(batch, 2),
    }
}

fn lit(v: &Value) -> ValueRef {
    ValueRef::Literal(v.clone())
}

/// PoC: a 2-arg statement meets txlib's entry-form 4-arg guard template when the transaction
/// dict's `chain_start` and `chain_end` hold the empty value. Everything happens in MainPod
/// gadgets; no intro pod is involved.
#[test]
#[should_panic(
    expected = "circuit turns two_arg(obj, sh) into two_arg(obj, sh, tx.chain_start, tx.chain_end)"
)]
fn poc_two_arg_statement_meets_entry_form_guard_template() {
    let params = Params::default();
    let b = batch(&params);
    let empty = Value::from(Set::new(HashSet::new()));
    assert_eq!(empty.raw(), EMPTY_VALUE);

    let obj =
        Value::from(dict!({"type" => Value::from(Predicate::Custom(b.two_arg.clone()).hash())}));
    let state_header = Value::from("state header");
    // txlib's initial transaction dict has exactly this shape:
    // {"created": {}, "nullifiers": {}, "chain_start": {}, "chain_end": {}}
    let tx = dict!({
        "created" => empty.clone(),
        "nullifiers" => empty.clone(),
        "chain_start" => empty.clone(),
        "chain_end" => empty.clone()
    });

    // Statement table of the forging MainPod:
    // 0: None
    // 1: two_arg(obj, state_header)            (any 2-arg predicate the prover can satisfy)
    // 2: Contains(tx, "chain_start", {})
    // 3: Contains(tx, "chain_end", {})
    let st_two_arg: mainpod::Statement =
        Statement::Custom(b.two_arg.clone(), vec![lit(&obj), lit(&state_header)]).into();
    let st_cs: mainpod::Statement =
        Statement::contains(tx.clone(), "chain_start", empty.clone()).into();
    let st_ce: mainpod::Statement =
        Statement::contains(tx.clone(), "chain_end", empty.clone()).into();

    // Step 1 (H2): ReplaceValueWithEntry fills the two padding slots with the entries.
    let ak_cs = AnchoredKey::new(tx.commitment(), Key::from("chain_start"));
    let ak_ce = AnchoredKey::new(tx.commitment(), Key::from("chain_end"));
    let st_four_arg = mainpod::Statement(
        Predicate::Custom(b.two_arg.clone()),
        vec![
            StatementArg::Literal(obj.clone()),
            StatementArg::Literal(state_header.clone()),
            StatementArg::Key(ak_cs.clone()),
            StatementArg::Key(ak_ce.clone()),
        ],
    );
    let mut op_args: Vec<_> = iter::repeat(OperationArg::None)
        .take(BASE_PARAMS.max_statement_args + 1)
        .collect();
    op_args[2] = OperationArg::Index(2);
    op_args[3] = OperationArg::Index(3);
    op_args[BASE_PARAMS.max_statement_args] = OperationArg::Index(1);
    let op = mainpod::Operation(
        OperationType::Native(NativeOperation::ReplaceValueWithEntry),
        op_args,
        OperationAux::None,
    );
    let prev_statements = vec![
        Statement::None.into(),
        st_two_arg.clone(),
        st_cs.clone(),
        st_ce.clone(),
    ];
    operation_verify(
        st_four_arg.clone(),
        op.clone(),
        prev_statements,
        Aux::default(),
    )
    .expect("circuit turns two_arg(obj, sh) into two_arg(obj, sh, tx.chain_start, tx.chain_end)");

    // The native checker refuses the same step.
    let native_op = middleware::Operation::ReplaceValueWithEntry(
        vec![
            Statement::None,
            Statement::None,
            Statement::contains(tx.clone(), "chain_start", empty.clone()),
            Statement::contains(tx.clone(), "chain_end", empty.clone()),
        ],
        Statement::Custom(b.two_arg.clone(), vec![lit(&obj), lit(&state_header)]),
    );
    let native_out = Statement::Custom(
        b.two_arg.clone(),
        vec![
            lit(&obj),
            lit(&state_header),
            ValueRef::Key(ak_cs),
            ValueRef::Key(ak_ce),
        ],
    );
    assert!(!matches!(native_op.check(&params, &native_out), Ok(true)));

    // Step 2 (f07): the 4-arg statement of a 2-arg predicate meets the wildcard template
    // `guard(obj, state_header, tx.chain_start, tx.chain_end)` with guard = hash(two_arg).
    let guard = Value::from(Predicate::Custom(b.two_arg.clone()).hash());
    let tx_value = Value::from(tx.clone());
    let out: mainpod::Statement = Statement::Custom(
        b.dispatch_entries.clone(),
        vec![lit(&obj), lit(&state_header), lit(&tx_value)],
    )
    .into();
    assert!(
        custom_gadget(
            &params,
            &b.dispatch_entries,
            vec![st_four_arg],
            vec![
                obj.clone(),
                state_header.clone(),
                tx_value.clone(),
                guard.clone()
            ],
            out.clone(),
        ),
        "the entry-form guard dispatch accepts a statement of a 2-arg predicate"
    );

    // Control: the unmodified 2-arg statement doesn't meet the entry-form template...
    assert!(!custom_gadget(
        &params,
        &b.dispatch_entries,
        vec![st_two_arg.clone()],
        vec![obj.clone(), state_header.clone(), tx_value, guard.clone()],
        out,
    ));

    // ...and step 1 fails when a chain field holds a real chain value (a nonzero hash), which is
    // the case wherever txlib runs this dispatch.
    let chain = Value::from(middleware::hash_str("a chain value"));
    let live_tx = dict!({"chain_start" => chain.clone(), "chain_end" => chain.clone()});
    let live_cs: mainpod::Statement =
        Statement::contains(live_tx.clone(), "chain_start", chain.clone()).into();
    let live_ce: mainpod::Statement =
        Statement::contains(live_tx.clone(), "chain_end", chain.clone()).into();
    let live_out = mainpod::Statement(
        Predicate::Custom(b.two_arg.clone()),
        vec![
            StatementArg::Literal(obj.clone()),
            StatementArg::Literal(state_header.clone()),
            StatementArg::Key(AnchoredKey::new(
                live_tx.commitment(),
                Key::from("chain_start"),
            )),
            StatementArg::Key(AnchoredKey::new(
                live_tx.commitment(),
                Key::from("chain_end"),
            )),
        ],
    );
    assert!(operation_verify(
        live_out,
        op,
        vec![Statement::None.into(), st_two_arg, live_cs, live_ce],
        Aux::default(),
    )
    .is_err());
}

/// Bound of the literal form (txlib's `ReplayActionInsert`): a 2-arg statement meets
/// `guard(obj, state_header, cs, ce)` only with `cs = ce = {}`. With real chain values it
/// doesn't, and a statement of a predicate with the template's arity is needed.
#[test]
#[should_panic(expected = "assertion failed: run(&empty, &empty)")]
fn poc_two_arg_statement_meets_literal_guard_template_only_with_empty_chain() {
    let params = Params::default();
    let b = batch(&params);
    let obj = Value::from("obj");
    let state_header = Value::from("state header");
    let guard = Value::from(Predicate::Custom(b.two_arg.clone()).hash());
    let st_two_arg: mainpod::Statement =
        Statement::Custom(b.two_arg.clone(), vec![lit(&obj), lit(&state_header)]).into();
    let run = |cs: &Value, ce: &Value| {
        let out: mainpod::Statement = Statement::Custom(
            b.dispatch_literals.clone(),
            vec![lit(&obj), lit(&state_header), lit(cs), lit(ce)],
        )
        .into();
        custom_gadget(
            &params,
            &b.dispatch_literals,
            vec![st_two_arg.clone()],
            vec![
                obj.clone(),
                state_header.clone(),
                cs.clone(),
                ce.clone(),
                guard.clone(),
            ],
            out,
        )
    };
    let empty = Value::from(EMPTY_VALUE);
    let chain = Value::from(middleware::hash_str("a chain value"));
    // f07: accepted with both chain args empty (the native checker rejects: arity 2 != 4).
    assert!(run(&empty, &empty));
    let native_op = middleware::Operation::Custom(
        b.dispatch_literals.clone(),
        vec![Statement::Custom(
            b.two_arg.clone(),
            vec![lit(&obj), lit(&state_header)],
        )],
    );
    let native_out = Statement::Custom(
        b.dispatch_literals.clone(),
        vec![lit(&obj), lit(&state_header), lit(&empty), lit(&empty)],
    );
    assert!(!matches!(native_op.check(&params, &native_out), Ok(true)));
    // Rejected as soon as one chain arg is a real value.
    assert!(!run(&chain, &empty));
    assert!(!run(&empty, &chain));
    assert!(!run(&chain, &chain));
    // An Int 0 is not the empty value.
    assert!(!run(&Value::from(0), &Value::from(0)));
}
