//! # Finding 16 (Low): `ReplaceValueWithEntry` can write anchored keys into padding arg slots
//!
//! ## Where
//!
//! `verify_replace_value_with_entry_circuit` (`src/backends/plonky2/circuits/mainpod/mod.rs`
//! ~L1268-1307) zips **all** `max_statement_args` (5) arg slots of `st_in` with the 5 entry
//! op-args. A slot past the predicate's arity holds `StatementArg::None`, which encodes as eight
//! zeros. `statement_arg_is_value` accepts it as the value `0`, so if the prover has any
//! `Contains(R, K, v)` with `v.raw() == 0` (every empty Set / Dict / Array has root `EMPTY_HASH =
//! 0`), the padding slot is replaced by `Key(R, K)`.
//!
//! The spec (`pod2.md`) zips over `args_in`, the statement's real args:
//! `args_out = for each (arg_in, entry) in zip([args_in], [entries])`. The native checker
//! (`check_replace_value_with_entry`, `src/middleware/operation.rs` ~L492) also zips only over
//! `st_in.args()`, and `Statement::from_args` rejects an `Lt` with 3 args. The circuit is weaker.
//!
//! ## Impact
//!
//! From `Lt(5, 42)` and `Contains(d, "e", {})` the MainPod proves `Lt(5, 42, d["e"])`, a 3-arg
//! `Lt`. The same works for any predicate, including custom ones (`P(a, b)` becomes
//! `P(a, b, d["e"])`), and up to all 5 slots. The statement's hash changes, so it doesn't
//! collide with any honest statement. It only matches a template that expects an anchored key in
//! a slot past the predicate's arity, which a literal-predicate template never does (the
//! compiler pads with `None`). With a wildcard-predicate template (finding 7, no arity check),
//! `?P(?a, ?b, ?d["e"])` can be met by a 2-arg statement. That is the finding 7 arity gap again, with
//! the extra arg bound to an anchored key whose value is 0, consistent with the circuit treating
//! `P(a, b)` as `P(a, b, 0)` (finding 6).
//!
//! Root cause: `None` and `Literal(0)` share an encoding (finding 6). This is a new consumer of that
//! conflation, not covered by the PoCs of findings 6 and 7.
//!
//! **Digital Objects:** not affected in practice. DO only accepts `TxFinalized` with exactly 4
//! args, rebuilt locally; txlib's wildcard template `guard(new, state_header, chain_start,
//! chain_end)` has 4 wildcard-literal args, which never equal a `Key(R, K)` with `K != 0`.
//! The pinned `331a1145` has the same code.
//!
//! ## Suggested fix
//!
//! In `verify_replace_value_with_entry_circuit`, require the entry op-arg to be `None` for every
//! slot where `st_in`'s arg is `StatementArg::None`, or more simply: require `entry.pred_is_none`
//! wherever `arg_in` is all zeros. A proper fix is an explicit arity / "arg present" encoding
//! (the fix of findings 6 and 7). Changing the circuit means regenerating the vd set.

use std::{collections::HashSet, iter};

use crate::{
    backends::plonky2::{
        circuits::mainpod::tests::{operation_verify, Aux},
        mainpod::{self, OperationArg, OperationAux},
    },
    dict,
    middleware::{
        self, containers::Set, AnchoredKey, Key, NativeOperation, NativePredicate, OperationType,
        Predicate, Statement, StatementArg, Value, BASE_PARAMS, EMPTY_VALUE,
    },
};

/// PoC: the MainPod's ReplaceValueWithEntry gadget accepts `Lt(5, 42) -> Lt(5, 42, d["e"])`.
#[test]
#[should_panic(expected = "circuit accepts an anchored key in Lt's padding slot")]
fn poc_replace_value_with_entry_fills_padding_slot() {
    let empty = Value::from(Set::new(HashSet::new()));
    assert_eq!(empty.raw(), EMPTY_VALUE);
    let d = dict!({"a" => 42, "e" => empty.clone()});

    // Statement table:
    // 0: None
    // 1: Lt(5, 42)
    // 2: Contains(d, "e", {})   (a dict entry whose value is an empty set)
    let st_in: mainpod::Statement = Statement::lt(5, 42).into();
    let st_entry: mainpod::Statement = Statement::contains(d.clone(), "e", empty.clone()).into();

    // Replace the *third* arg slot of Lt, which is padding (`StatementArg::None`).
    let mut op_args: Vec<_> = iter::repeat(OperationArg::None)
        .take(BASE_PARAMS.max_statement_args + 1)
        .collect();
    op_args[2] = OperationArg::Index(2);
    op_args[BASE_PARAMS.max_statement_args] = OperationArg::Index(1);
    let op = mainpod::Operation(
        OperationType::Native(NativeOperation::ReplaceValueWithEntry),
        op_args,
        OperationAux::None,
    );

    let ak = AnchoredKey::new(d.commitment(), Key::from("e"));
    let st_out = mainpod::Statement(
        Predicate::Native(NativePredicate::Lt),
        vec![
            StatementArg::Literal(Value::from(5)),
            StatementArg::Literal(Value::from(42)),
            StatementArg::Key(ak.clone()),
        ],
    );

    // Control: the same replacement with a nonzero-valued entry `Contains(d, "a", 42)` is
    // rejected, because the padding slot's "value" is 0, not 42.
    let st_entry_42: mainpod::Statement = Statement::contains(d.clone(), "a", 42).into();
    let st_out_42 = mainpod::Statement(
        Predicate::Native(NativePredicate::Lt),
        vec![
            StatementArg::Literal(Value::from(5)),
            StatementArg::Literal(Value::from(42)),
            StatementArg::Key(AnchoredKey::new(d.commitment(), Key::from("a"))),
        ],
    );
    assert!(operation_verify(
        st_out_42,
        op.clone(),
        vec![Statement::None.into(), st_in.clone(), st_entry_42],
        Aux::default(),
    )
    .is_err());

    let prev_statements = vec![Statement::None.into(), st_in, st_entry];
    // Bug: the circuit accepts a 3-arg Lt.
    operation_verify(st_out, op, prev_statements, Aux::default())
        .expect("circuit accepts an anchored key in Lt's padding slot");

    // The middleware can't even represent this statement.
    assert!(middleware::Statement::from_args(
        Predicate::Native(NativePredicate::Lt),
        vec![
            StatementArg::Literal(Value::from(5)),
            StatementArg::Literal(Value::from(42)),
            StatementArg::Key(ak),
        ],
    )
    .is_err());
}
