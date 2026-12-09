//! Evidence (full circuit): public statements.
//!
//! The pod's first public input is the root of a Merkle tree of statement hashes. The circuit
//! builds it from the empty tree (or from input pod 0's tree) through verified state
//! transitions; row `r` with `is_pub = 1` picks one transition, whose old root must be the
//! running root and whose value must be the hash of row `r`
//! (`verify_public_statement_insertion_circuit`).
//!
//! The tests pass while a verifier that rebuilds `Array([st.hash()…]).commitment()` accepts a
//! proof only for exactly the statements of verified rows.
//!
//! ```text
//! cargo test --release --features mock --lib audit4::evidence_fullcircuit_public -- --test-threads=1 --nocapture
//! ```

use plonky2::field::types::Field;

use super::{evidence_fullcircuit_native_ops::scratch, fullcircuit_harness::*};
use crate::middleware::{NativePredicate as NP, Value, F};

fn false_statement() -> RawSt {
    RawSt::from(&nst(NP::Lt, vec![l(9), l(1)]))
}

/// The verifier accepts the proof for exactly the published list: not for a prefix, a superset,
/// another order or another statement.
#[test]
fn fullcircuit_public_exact_list() {
    let mut s = scratch();
    s.job.publish(&[s.eq11, s.lt12]);
    let sts = s.job.public_statements();
    assert_eq!(sts.len(), 2);
    let proof = s.job.prove().expect_valid("two public statements");
    assert!(accepts(&proof, &sts));
    assert!(!accepts(&proof, &sts[..1]), "fewer statements than proven");
    assert!(!accepts(&proof, &sts[1..]), "fewer statements than proven");
    assert!(!accepts(&proof, &[]), "no statements");
    assert!(
        !accepts(&proof, &[sts[1].clone(), sts[0].clone()]),
        "another order"
    );
    let more = [sts[0].clone(), sts[1].clone(), false_statement()];
    assert!(!accepts(&proof, &more), "more statements than proven");
    assert!(
        !accepts(&proof, &[sts[0].clone(), false_statement()]),
        "another statement"
    );
}

/// A row can also be published with an *update* of an earlier key instead of an insertion (the
/// circuit accepts any transition). The tree then holds the later row's hash only. This is
/// harmless: the value written is still the hash of a verified row.
#[test]
fn fullcircuit_public_update_transition_is_harmless() {
    let mut s = scratch();
    let (h_eq, h_lt) = (s.job.row(s.eq11).hash(), s.job.row(s.lt12).hash());
    let mut arr = sts_array(&[]);
    let p0 = arr.insert(0, Value::from(h_eq)).unwrap();
    let p1 = arr.update(0, &Value::from(h_lt)).unwrap();
    s.job
        .input
        .statements_is_pub
        .iter_mut()
        .for_each(|b| *b = false);
    s.job.input.statements_is_pub[s.eq11] = true;
    s.job.input.statements_is_pub[s.lt12] = true;
    s.job.input.sts_mt_proofs = vec![p0, p1];
    let lt12 = s.job.row(s.lt12);
    let a = attack(
        "control: Equal(1,1) inserted at key 0, then Lt(1,2) written over it",
        &s.job,
        &[lt12],
    );
    assert!(a.accepted, "{}", a.outcome.describe());
}

#[test]
fn fullcircuit_public_attacks() {
    let fu = Job::first_universal();
    let fake = false_statement();
    let mut r = vec![];

    // The hash put in the tree is not the row's.
    {
        let mut s = scratch();
        s.job.publish_with(&[], &[s.lt12], &[fake.hash()]);
        r.push(attack(
            "row Lt(1,2) published with the hash of Lt(9,1)",
            &s.job,
            std::slice::from_ref(&fake),
        ));
    }
    {
        let mut s = scratch();
        s.job.publish_with(&[], &[fu + s.j], &[fake.hash()]);
        r.push(attack(
            "a padding row (None) published with the hash of Lt(9,1)",
            &s.job,
            std::slice::from_ref(&fake),
        ));
    }
    {
        let mut s = scratch();
        s.job.publish_with(&[], &[1], &[fake.hash()]);
        r.push(attack(
            "an input-region row published with the hash of Lt(9,1)",
            &s.job,
            std::slice::from_ref(&fake),
        ));
    }
    // The tree doesn't start empty.
    {
        let mut s = scratch();
        let h = s.job.row(s.lt12).hash();
        s.job.publish_with(&[fake.hash()], &[s.lt12], &[h]);
        let claimed = [fake.clone(), s.job.row(s.lt12)];
        r.push(attack(
            "Lt(1,2) inserted into a tree that already holds Lt(9,1)",
            &s.job,
            &claimed,
        ));
    }
    // `is_pub` is not a bit.
    {
        let mut s = scratch();
        s.job.publish(&[s.lt12]);
        s.job.ov_is_pub(s.lt12, F::TWO);
        let claimed = [s.job.row(s.lt12)];
        r.push(attack("is_pub = 2 on the published row", &s.job, &claimed));
    }
    // Games with the transition a public row picks.
    {
        let mut s = scratch();
        s.job.publish(&[s.eq11, s.lt12]);
        s.job.ov_pub_insert_idx(s.eq11, F::ONE);
        s.job.ov_pub_insert_idx(s.lt12, F::ZERO);
        let claimed = [s.job.row(s.lt12), s.job.row(s.eq11)];
        r.push(attack(
            "two public rows with their transitions swapped",
            &s.job,
            &claimed,
        ));
    }
    {
        let mut s = scratch();
        s.job.publish(&[s.eq11]);
        s.job.ov_is_pub(s.lt12, F::ONE);
        s.job.ov_pub_insert_idx(s.lt12, F::ZERO);
        let claimed = [s.job.row(s.eq11), s.job.row(s.lt12)];
        r.push(attack(
            "a second public row reusing the first row's transition",
            &s.job,
            &claimed,
        ));
    }
    for idx in [1u64, 5, 23, 24, 30, 31] {
        let mut s = scratch();
        s.job.publish(&[s.eq11]);
        s.job.ov_is_pub(s.lt12, F::ONE);
        s.job.ov_pub_insert_idx(s.lt12, F::from_canonical_u64(idx));
        let claimed = [s.job.row(s.eq11), s.job.row(s.lt12)];
        r.push(attack(
            &format!("a second public row pointing at unused transition {idx} (of 24)"),
            &s.job,
            &claimed,
        ));
    }
    {
        // The row's flag is 0 but the attacker still wants its (false) content in the tree:
        // the only way in is a transition, and a transition is only applied for a flagged row.
        let mut s = scratch();
        let h = s.job.row(s.lt12).hash();
        s.job.publish_with(&[], &[s.lt12], &[h]);
        let mut arr = sts_array(&[h]);
        let extra = arr.insert(1, Value::from(fake.hash())).unwrap();
        s.job.input.sts_mt_proofs.push(extra);
        let claimed = [s.job.row(s.lt12), fake.clone()];
        r.push(attack(
            "an extra, valid transition inserting Lt(9,1) that no row picks",
            &s.job,
            &claimed,
        ));
    }
    assert_all_rejected(&r);
}
