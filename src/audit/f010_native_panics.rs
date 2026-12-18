//! # Finding 10 (Low): native panics reachable from attacker input
//!
//! Three places in the native (non-circuit) code panic instead of returning an error. None of them
//! affects circuit soundness. They are DoS vectors for services that run native checks on
//! untrusted data, such as mock pods (finding 1) or deserialized batches.
//!
//! ## 10a. Merkle `verify_state_transition` underflow
//!
//! `src/backends/plonky2/primitives/merkletree/mod.rs` ~L482:
//! `if divergence_lvl != new_siblings.len() - 1`.
//!
//! An Insert proof (or a Delete, which is re-checked as the reverse Insert) with
//! `op_proof.other_leaf = Some(..)` and an empty sibling list passes both `verify_nonexistence`
//! and `verify` when `old_root = kv_hash(k1, v1)` and `new_root = kv_hash(k2, v2)`. Then `0 - 1`
//! underflows. Debug builds panic; release builds wrap, and the proof is rejected.
//!
//! The circuit is not affected: it requires `divergence_found`.
//!
//! **Fix:** move the `new_siblings.is_empty()` check above the divergence check, or use
//! `checked_sub`.
//!
//! ## 10b. Out-of-range wildcard index in the native custom-op check
//!
//! `src/middleware/operation.rs` ~L679 (`wc_check_or_set`) and ~L817 (`wc_values[wc.index]`).
//!
//! `CustomPredicate::new` and deserialization never check that template wildcard indices are
//! `< max_custom_predicate_wildcards`. A batch containing `Wildcard(50)` makes `Operation::check`
//! panic with "index out of bounds". The circuit can't satisfy such an index (its 8-entry random
//! access requires index < 8), so soundness is unaffected.
//!
//! **Fix:** check wildcard indices in `CustomPredicate::new`, in deserialization and in
//! `check_st_tmpl`, returning an error.
//!
//! ## 10c. Deserializing an oversized batch panics
//!
//! `src/middleware/custom.rs` ~L389 (`CustomPredicateBatchData::deserialize` → `new_full`) and
//! ~L235 (`to_fields`).
//!
//! Deserialization hashes each predicate with `to_fields`, which panics when a predicate has more
//! than `max_custom_predicate_arity` (5) statements or more than 5 template args. An
//! attacker-supplied batch, e.g. one embedded in a serialized statement or pod, crashes the
//! process.
//!
//! **Fix:** check sizes during deserialization (route it through `CustomPredicate::new`), and
//! make `to_fields` unable to panic.

use crate::middleware::{
    CustomPredicate, CustomPredicateBatch, CustomPredicateRef, NativePredicate, Operation, Params,
    Predicate, PredicateOrWildcard, Statement, StatementTmpl, StatementTmplArg, Value, ValueRef,
    Wildcard,
};

fn wc(i: usize) -> Wildcard {
    Wildcard::new(format!("w{i}"), i)
}

fn eq_tmpl(args: Vec<StatementTmplArg>) -> StatementTmpl {
    StatementTmpl {
        pred_or_wc: PredicateOrWildcard::Predicate(Predicate::Native(NativePredicate::Equal)),
        args,
    }
}

/// PoC 10a: an Insert proof with `other_leaf` set and no siblings panics in the native verifier
/// (debug builds; in release builds the subtraction wraps and the proof is rejected).
#[test]
#[cfg(debug_assertions)]
#[should_panic(expected = "expected panic (debug overflow)")]
fn poc_merkle_insert_other_leaf_empty_siblings_panics() {
    use crate::{
        backends::plonky2::primitives::merkletree::{
            kv_hash, verify_state_transition, MerkleProof, MerkleTreeOp,
            MerkleTreeStateTransitionProof,
        },
        middleware::RawValue,
    };

    let (k1, v1) = (RawValue::from(0i64), RawValue::from(7i64));
    let (k2, v2) = (RawValue::from(1i64), RawValue::from(8i64));
    let pf = MerkleTreeStateTransitionProof {
        op: MerkleTreeOp::Insert,
        old_root: kv_hash(&k1, Some(v1)),
        op_proof: MerkleProof {
            existence: false,
            siblings: vec![],
            other_leaf: Some((k1, v1)),
        },
        new_root: kv_hash(&k2, Some(v2)),
        op_key: k2,
        op_value: v2,
        value: None,
        siblings: vec![],
        last_sibling_children: None,
    };
    let r = std::panic::catch_unwind(|| verify_state_transition(&pf));
    assert!(r.is_err(), "expected panic (debug overflow)");
}

/// PoC 10b: a template with wildcard index 50 makes the native custom-op check panic.
#[test]
#[should_panic(expected = "expected panic")]
fn poc_native_check_panics_on_out_of_range_wildcard() {
    let params = Params::default();
    let pred = CustomPredicate {
        name: "bad".into(),
        conjunction: true,
        statements: vec![eq_tmpl(vec![
            StatementTmplArg::Wildcard(wc(0)),
            StatementTmplArg::Wildcard(wc(50)),
        ])],
        args_len: 1,
        wildcard_names: vec!["a".into()],
    };
    let batch = CustomPredicateBatch::new("bad".into(), vec![pred]);
    let cpr = CustomPredicateRef::new(batch, 0);
    let st_out = Statement::Custom(cpr.clone(), vec![ValueRef::from(1)]);
    let op = Operation::Custom(cpr, vec![Statement::equal(1, 1)]);
    let r = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| op.check(&params, &st_out)));
    assert!(r.is_err(), "expected panic");
}

/// PoC 10c: deserializing a batch whose predicate has 6 statements panics.
#[test]
#[should_panic(expected = "expected panic")]
fn poc_batch_deserialize_panics_on_too_many_statements() {
    let params = Params::default();
    let pred = CustomPredicate::and(
        &params,
        "p".into(),
        vec![eq_tmpl(vec![
            StatementTmplArg::Wildcard(wc(0)),
            StatementTmplArg::Literal(Value::from(1)),
        ])],
        1,
        vec!["a".into()],
    )
    .unwrap();
    let batch = CustomPredicateBatch::new("b".into(), vec![pred]);
    let mut json = serde_json::to_value(&*batch).unwrap();
    let sts = &mut json["data"]["Full"]["predicates"][0]["statements"];
    let one = sts[0].clone();
    *sts = serde_json::Value::Array(vec![one; 6]);
    let s = json.to_string();
    let r = std::panic::catch_unwind(|| serde_json::from_str::<CustomPredicateBatch>(&s));
    assert!(r.is_err(), "expected panic, got {:?}", r.map(|x| x.is_ok()));
}
