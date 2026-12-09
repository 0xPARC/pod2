//! Evidence (full circuit): Merkle operations and entries (anchored keys).
//!
//! Same method as [`super::evidence_fullcircuit_native_ops`]: honest witness of the real
//! recursive MainPod, one deviation, real proving and verification. The test passes while
//! every deviation is rejected and the controls are accepted.
//!
//! Covered: false `Contains / NotContains / ContainerInsert / ContainerUpdate /
//! ContainerDelete`; one Merkle proof reused for another root / key / value; a proof of the
//! wrong kind (existence for non-existence, update for insert, …); a false `Contains` pointed
//! at every row of the aux table in turn (there is no "disabled" slot: padding slots hold a
//! valid proof of an unrelated tree); an anchored key with key = 0; `ReplaceValueWithEntry`
//! with an entry whose value differs, a non-`Contains` entry, and a zero key.
//!
//! ```text
//! cargo test --release --features mock --lib audit4::evidence_fullcircuit_merkle_entries -- --test-threads=1 --nocapture
//! ```

use std::collections::{HashMap, HashSet};

use plonky2::field::types::Field;

use super::fullcircuit_harness::*;
use crate::{
    backends::plonky2::mainpod::{self, OperationAux},
    dict,
    frontend::Operation as FOp,
    middleware::{
        containers::{Dictionary, Set},
        NativeOperation as NO, NativePredicate as NP, StatementArg, StrKey, Value, F,
    },
};

struct M {
    job: Job,
    d: Value,
    d_ins: Value, // d + {n: 1}
    d_upd: Value, // d with a = 6
    d_del: Value, // d without b
    set: Value,   // { {} }: its only key has raw value 0
    j: usize,
}
// Universal row indices of the honest rows.
const J_CONTAINS_A: usize = 0;
const J_CONTAINS_B: usize = 1;
const J_NOT_CONTAINS: usize = 2;
const J_INSERT: usize = 3;
const J_UPDATE: usize = 4;
const J_DELETE: usize = 5;
const J_SET: usize = 6;
const J_LT12: usize = 7;
const J_EQ11: usize = 8;

fn m() -> M {
    let d = dict!({"a" => 5, "b" => 50, "c" => 7});
    let mut d_ins = d.clone();
    d_ins.insert(&StrKey::from("n"), &Value::from(1)).unwrap();
    let mut d_upd = d.clone();
    d_upd.update(&StrKey::from("a"), &Value::from(6)).unwrap();
    let mut d_del = d.clone();
    d_del.delete(&StrKey::from("b")).unwrap();
    let empty = Value::from(Dictionary::new(HashMap::new()));
    let set = Set::new(HashSet::from([empty.clone()]));
    let (dv, iv, uv, xv) = (
        Value::from(d.clone()),
        Value::from(d_ins),
        Value::from(d_upd),
        Value::from(d_del),
    );
    let mut b = new_builder();
    b.priv_op(FOp::dict_contains(d.clone(), "a", 5)).unwrap();
    b.priv_op(FOp::dict_contains(d.clone(), "b", 50)).unwrap();
    b.priv_op(FOp::dict_not_contains(d.clone(), "zz")).unwrap();
    b.priv_op(FOp::dict_insert(dv.clone(), "n", 1, iv.clone()))
        .unwrap();
    b.priv_op(FOp::dict_update(dv.clone(), "a", 6, uv.clone()))
        .unwrap();
    b.priv_op(FOp::dict_delete(dv.clone(), "b", xv.clone()))
        .unwrap();
    b.priv_op(FOp::set_contains(set.clone(), empty)).unwrap();
    b.priv_op(FOp::lt(1, 2)).unwrap();
    b.priv_op(FOp::eq(1, 1)).unwrap();
    let job = job_from_builder(&b);
    let j = job.first_free();
    assert_eq!(j, 9, "unexpected layout");
    M {
        job,
        d: dv,
        d_ins: iv,
        d_upd: uv,
        d_del: xv,
        set: Value::from(set),
        j,
    }
}

/// Controls: the honest rows prove and are accepted, all public.
#[test]
fn fullcircuit_merkle_controls() {
    let mut s = m();
    let f = Job::first_universal();
    let rows: Vec<usize> = (0..s.j).map(|j| f + j).collect();
    s.job.publish(&rows);
    let claimed = s.job.public_statements();
    let a = attack(
        "controls: Contains/NotContains/Insert/Update/Delete/set",
        &s.job,
        &claimed,
    );
    assert!(a.accepted, "{}", a.outcome.describe());
}

/// Rewrite row `j`'s statement (and optionally its op code / aux), publish it, claim it.
fn rewrite(
    name: &str,
    j: usize,
    f: impl Fn(&M, &mut mainpod::Statement, &mut mainpod::Operation, &[mainpod::Operation]),
) -> Attack {
    let mut s = m();
    let ops = s.job.input.operations.clone();
    let mut st = s.job.st_mut(j).clone();
    let mut op = s.job.op_mut(j).clone();
    f(&s, &mut st, &mut op, &ops);
    *s.job.st_mut(j) = st.clone();
    *s.job.op_mut(j) = op;
    s.job.publish(&[Job::first_universal() + j]);
    attack(name, &s.job, &[RawSt::from(&st)])
}

fn native(op: &mut mainpod::Operation, no: NO) {
    op.0 = crate::middleware::OperationType::Native(no);
}

#[test]
fn fullcircuit_merkle_false_statements() {
    let mut r = vec![];
    let other = Value::from(dict!({"a" => 5}));
    // Contains / NotContains
    r.push(rewrite(
        "Contains(d,a,6) with the proof of (a,5)",
        J_CONTAINS_A,
        |_, st, _, _| st.1[2] = l(6),
    ));
    r.push(rewrite(
        "Contains(d,b,5) with the proof of (a,5)",
        J_CONTAINS_A,
        |_, st, _, _| st.1[1] = l("b"),
    ));
    let o = other.clone();
    r.push(rewrite(
        "Contains(d',a,5) with the proof for d",
        J_CONTAINS_A,
        move |_, st, _, _| st.1[0] = l(o.clone()),
    ));
    r.push(rewrite(
        "Contains(d,zz,1) with the non-existence proof of zz",
        J_NOT_CONTAINS,
        |_, st, op, _| {
            st.0 = crate::middleware::Predicate::Native(NP::Contains);
            st.1[2] = l(1);
            native(op, NO::ContainsFromEntries);
        },
    ));
    r.push(rewrite(
        "NotContains(d,a) with the existence proof of a",
        J_CONTAINS_A,
        |_, st, op, _| {
            st.0 = crate::middleware::Predicate::Native(NP::NotContains);
            st.1.truncate(2);
            native(op, NO::NotContainsFromEntries);
        },
    ));
    r.push(rewrite(
        "NotContains(d,a) with the non-existence proof of zz",
        J_NOT_CONTAINS,
        |_, st, _, _| st.1[1] = l("a"),
    ));
    r.push(rewrite(
        "Contains(d,a,5) <- NotContainsFromEntries op code",
        J_CONTAINS_A,
        |_, _, op, _| native(op, NO::NotContainsFromEntries),
    ));
    // Transitions
    r.push(rewrite(
        "ContainerInsert(d,n,1,d_upd) (wrong new root)",
        J_INSERT,
        |s, st, _, _| st.1[3] = l(s.d_upd.clone()),
    ));
    r.push(rewrite(
        "ContainerInsert(d,n,2,d_ins) (wrong value)",
        J_INSERT,
        |_, st, _, _| st.1[2] = l(2),
    ));
    r.push(rewrite(
        "ContainerInsert(d,a,6,d_upd) with the update proof (key exists)",
        J_UPDATE,
        |_, st, op, _| {
            st.0 = crate::middleware::Predicate::Native(NP::ContainerInsert);
            native(op, NO::ContainerInsertFromEntries);
        },
    ));
    r.push(rewrite(
        "ContainerUpdate(d,n,1,d_ins) with the insert proof (key absent)",
        J_INSERT,
        |_, st, op, _| {
            st.0 = crate::middleware::Predicate::Native(NP::ContainerUpdate);
            native(op, NO::ContainerUpdateFromEntries);
        },
    ));
    r.push(rewrite(
        "ContainerUpdate(d,a,7,d_upd) (wrong value)",
        J_UPDATE,
        |_, st, _, _| st.1[2] = l(7),
    ));
    r.push(rewrite(
        "ContainerUpdate(d,b,6,d_upd) (wrong key)",
        J_UPDATE,
        |_, st, _, _| st.1[1] = l("b"),
    ));
    r.push(rewrite(
        "ContainerDelete(d,b,d) (new root = old root)",
        J_DELETE,
        |s, st, _, _| st.1[2] = l(s.d.clone()),
    ));
    r.push(rewrite(
        "ContainerDelete(d,a,d_del) with the delete proof of b",
        J_DELETE,
        |_, st, _, _| st.1[1] = l("a"),
    ));
    r.push(rewrite(
        "ContainerDelete(d_del,b,d) (roots swapped)",
        J_DELETE,
        |s, st, _, _| {
            st.1[0] = l(s.d_del.clone());
            st.1[2] = l(s.d.clone());
        },
    ));
    r.push(rewrite(
        "ContainerInsert(d_del,b,50,d) with the delete proof (the reverse fact)",
        J_DELETE,
        |s, st, op, _| {
            *st = nst(
                NP::ContainerInsert,
                vec![l(s.d_del.clone()), l("b"), l(50), l(s.d.clone())],
            );
            native(op, NO::ContainerInsertFromEntries);
        },
    ));
    r.push(rewrite(
        "ContainerDelete(d_ins,n,d) with the insert proof (the reverse fact)",
        J_INSERT,
        |s, st, op, _| {
            *st = nst(
                NP::ContainerDelete,
                vec![l(s.d_ins.clone()), l("n"), l(s.d.clone())],
            );
            native(op, NO::ContainerDeleteFromEntries);
        },
    ));
    r.push(rewrite(
        "Contains(d,n,1) with the insert transition as aux",
        J_INSERT,
        |s, st, op, _| {
            *st = nst(NP::Contains, vec![l(s.d.clone()), l("n"), l(1)]);
            native(op, NO::ContainsFromEntries);
        },
    ));
    r.push(rewrite(
        "ContainerInsert(d,a,5,d) with the existence proof of a as aux",
        J_CONTAINS_A,
        |s, st, op, _| {
            *st = nst(
                NP::ContainerInsert,
                vec![l(s.d.clone()), l("a"), l(5), l(s.d.clone())],
            );
            native(op, NO::ContainerInsertFromEntries);
        },
    ));
    assert_all_rejected(&r);
}

/// A false `Contains` pointed at every row of the aux table (95 rows for default params: the
/// zero sentinel, Merkle proofs, transitions, custom-predicate checks, public keys, signatures,
/// used or padding).
#[test]
fn fullcircuit_merkle_false_contains_every_aux_row() {
    let n = mainpod::OperationAux::table_size(&env().params);
    let mut r = vec![];
    // Index `n` is the first one past the table; it still falls inside the last random-access
    // chunk. Larger indices violate the random-access gate's index decomposition.
    for aux in 0..=n {
        let mut s = m();
        let st = nst(NP::Contains, vec![l(s.d.clone()), l("a"), l(6)]);
        s.job.set_row(
            s.j,
            st.clone(),
            NO::ContainsFromEntries,
            &[],
            OperationAux::None,
        );
        s.job.ov_aux_index(
            s.j,
            F::from_canonical_usize(aux & 63),
            F::from_canonical_usize(aux >> 6),
        );
        s.job.publish(&[Job::first_universal() + s.j]);
        r.push(attack(
            &format!("Contains(d,a,6) with aux row {aux}"),
            &s.job,
            &[RawSt::from(&st)],
        ));
    }
    assert_all_rejected(&r);
}

/// Entries: anchored keys must be backed by a `Contains` with the same root, key and value,
/// and a nonzero key.
#[test]
fn fullcircuit_entries_misuse() {
    let f = Job::first_universal();
    let mut r = vec![];
    let one = |name: &str, build: &dyn Fn(&M) -> (mainpod::Statement, NO, Vec<usize>)| {
        let mut s = m();
        let (st, op, args) = build(&s);
        s.job
            .set_row(s.j, st.clone(), op, &args, OperationAux::None);
        s.job.publish(&[f + s.j]);
        attack(name, &s.job, &[RawSt::from(&st)])
    };
    let dk = |s: &M, k: &str| key(crate::middleware::Hash(s.d.raw().0), k);

    // Key = 0: `AnchoredKey(set, 0)` encodes like `Literal(set)`. The set's only member is {}
    // (raw 0), so `Contains(set, 0, 0)` is a real row. Try to read `Literal(set)` as that entry.
    r.push(one(
        "Equal(Literal(set) read as set[0], {}) <- EqualFromEntries(Contains(set,0,0), None)",
        &|s| {
            let empty = Value::from(Dictionary::new(HashMap::new()));
            (
                nst(NP::Equal, vec![l(s.set.clone()), l(empty)]),
                NO::EqualFromEntries,
                vec![f + J_SET, 0],
            )
        },
    ));
    r.push(one(
        "NotEqual(Literal(set) read as set[0], 5) <- NotEqualFromEntries(Contains(set,0,0), None)",
        &|s| {
            (
                nst(NP::NotEqual, vec![l(s.set.clone()), l(5)]),
                NO::NotEqualFromEntries,
                vec![f + J_SET, 0],
            )
        },
    ));
    // ReplaceValueWithEntry
    r.push(one(
        "Lt(d.b,2) <- Replace([Contains(d,b,50)], Lt(1,2)) (value differs)",
        &|s| {
            (
                nst(NP::Lt, vec![dk(s, "b"), l(2)]),
                NO::ReplaceValueWithEntry,
                vec![f + J_CONTAINS_B, 0, 0, 0, 0, f + J_LT12],
            )
        },
    ));
    r.push(one(
        "Lt(1,d.a) <- Replace([_, Contains(d,a,5)], Lt(1,2)) (value differs)",
        &|s| {
            (
                nst(NP::Lt, vec![l(1), dk(s, "a")]),
                NO::ReplaceValueWithEntry,
                vec![0, f + J_CONTAINS_A, 0, 0, 0, f + J_LT12],
            )
        },
    ));
    r.push(one(
        "Lt(d.a,2) <- Replace([Equal(1,1)], Lt(1,2)) (entry is not a Contains)",
        &|s| {
            (
                nst(NP::Lt, vec![dk(s, "a"), l(2)]),
                NO::ReplaceValueWithEntry,
                vec![f + J_EQ11, 0, 0, 0, 0, f + J_LT12],
            )
        },
    ));
    r.push(one(
        "Lt(d.a,2) <- Replace([None], Lt(1,2)) (no entry at all)",
        &|s| {
            (
                nst(NP::Lt, vec![dk(s, "a"), l(2)]),
                NO::ReplaceValueWithEntry,
                vec![0, 0, 0, 0, 0, f + J_LT12],
            )
        },
    ));
    r.push(one("Lt(1,2,Literal(set)) <- Replace([_,_,Contains(set,0,0)], Lt(1,2)) (zero key in a padding slot)", &|s| {
        (nst(NP::Lt, vec![l(1), l(2), l(s.set.clone())]), NO::ReplaceValueWithEntry, vec![0, 0, f + J_SET, 0, 0, f + J_LT12])
    }));
    r.push(one(
        "Lt(2,1) <- Replace([None…], Lt(1,2)) (args reordered)",
        &|_| {
            (
                nst(NP::Lt, vec![l(2), l(1)]),
                NO::ReplaceValueWithEntry,
                vec![0, 0, 0, 0, 0, f + J_LT12],
            )
        },
    ));
    r.push(one(
        "Contains(d,b,5) <- Replace([None…], Contains(d,a,5)) (arg changed)",
        &|s| {
            (
                nst(NP::Contains, vec![l(s.d.clone()), l("b"), l(5)]),
                NO::ReplaceValueWithEntry,
                vec![0, 0, 0, 0, 0, f + J_CONTAINS_A],
            )
        },
    ));
    // An entry operand whose Contains row has itself been rewritten to hold anchored keys.
    {
        let mut s = m();
        let j = s.j;
        // row j: Contains(d, "a", d.a)  <- Replace([_,_,Contains(d,a,5)], Contains(d,a,5))  (legitimate)
        let c = nst(
            NP::Contains,
            vec![
                l(s.d.clone()),
                l("a"),
                StatementArg::Key(match dk(&s, "a") {
                    StatementArg::Key(k) => k,
                    _ => unreachable!(),
                }),
            ],
        );
        s.job.set_row(
            j,
            c,
            NO::ReplaceValueWithEntry,
            &[0, 0, f + J_CONTAINS_A, 0, 0, f + J_CONTAINS_A],
            OperationAux::None,
        );
        // row j+1: Lt(d.a, 3) using row j as the entry (5 < 3 is false)
        let st = nst(NP::Lt, vec![dk(&s, "a"), l(3)]);
        s.job.set_row(
            j + 1,
            st.clone(),
            NO::LtFromEntries,
            &[f + j, 0],
            OperationAux::None,
        );
        s.job.publish(&[f + j + 1]);
        r.push(attack(
            "Lt(d.a,3) with entry = Contains(d,a,d.a) (a Contains holding an anchored key)",
            &s.job,
            &[RawSt::from(&st)],
        ));
    }
    assert_all_rejected(&r);
}
