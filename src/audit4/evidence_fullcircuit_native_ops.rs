//! Evidence (full circuit): a malicious prover can't publish a false native statement.
//!
//! Every case starts from an honest witness of the real `Params::default()` recursive MainPod
//! (see [`super::fullcircuit_harness`]), writes one deviating row, publishes it, and runs real
//! plonky2 proving and verification. The test passes while **every** deviation is rejected and
//! the matching true statements (the controls) are accepted.
//!
//! Covered here: false `Equal / NotEqual / Lt / LtEq / Sum / Product / Max / Hash` with literals
//! and with entries, `TransitiveEqualFromStatements` / `LtToNotEqual` misuse, a wrong op code
//! for the statement's predicate, op codes outside the defined set, and operation arguments
//! that point at wrong rows, later rows, out-of-range indices, the None row or padding rows.
//!
//! ```text
//! cargo test --release --features mock --lib audit4::evidence_fullcircuit_native_ops -- --test-threads=1 --nocapture
//! ```

use std::collections::HashMap;

use plonky2::field::types::Field;

use super::fullcircuit_harness::*;
use crate::{
    backends::plonky2::mainpod::{self, OperationAux},
    dict,
    frontend::{self, Operation as FOp},
    middleware::{
        containers::Dictionary, hash_values, Hash, NativeOperation as NO, NativePredicate as NP,
        RawValue, Value, F,
    },
};

/// An honest witness with a few true statements other rows can refer to.
pub(crate) struct Scratch {
    pub job: Job,
    /// `{a: 5, b: 50, e: {}, s: "str"}`
    pub d: Hash,
    /// Rows (statement-table indices).
    pub c_a: usize, // Contains(d, "a", 5)
    pub c_b: usize,    // Contains(d, "b", 50)
    pub c_e: usize,    // Contains(d, "e", {})   ({} has raw value 0)
    pub eq11: usize,   // Equal(1, 1)
    pub eq22: usize,   // Equal(2, 2)
    pub lt12: usize,   // Lt(1, 2)
    pub lteq33: usize, // LtEq(3, 3)
    pub lt_da: usize,  // Lt(d.a, 42)
    pub eq_da: usize,  // Equal(d.a, 5)
    /// First free universal row (index `j`, table row `first_universal() + j`).
    pub j: usize,
}

pub(crate) fn scratch_dict() -> Dictionary {
    let empty = Dictionary::new(HashMap::new());
    dict!({"a" => 5, "b" => 50, "e" => empty, "s" => "str"})
}

pub(crate) fn scratch() -> Scratch {
    let d = scratch_dict();
    let empty = Value::from(Dictionary::new(HashMap::new()));
    assert_eq!(empty.raw(), RawValue([F::ZERO; 4]));
    let mut b = new_builder();
    b.priv_op(FOp::dict_contains(d.clone(), "a", 5)).unwrap();
    b.priv_op(FOp::dict_contains(d.clone(), "b", 50)).unwrap();
    b.priv_op(FOp::dict_contains(d.clone(), "e", empty))
        .unwrap();
    b.priv_op(FOp::eq(1, 1)).unwrap();
    b.priv_op(FOp::eq(2, 2)).unwrap();
    b.priv_op(FOp::lt(1, 2)).unwrap();
    b.priv_op(FOp::lt_eq(3, 3)).unwrap();
    b.priv_op(FOp::lt(frontend::entry(&d, "a").unwrap(), 42))
        .unwrap();
    b.priv_op(FOp::eq(frontend::entry(&d, "a").unwrap(), 5))
        .unwrap();
    let job = job_from_builder(&b);
    let f = Job::first_universal();
    let j = job.first_free();
    assert_eq!(j, 9, "unexpected scratch layout");
    Scratch {
        job,
        d: d.commitment(),
        c_a: f,
        c_b: f + 1,
        c_e: f + 2,
        eq11: f + 3,
        eq22: f + 4,
        lt12: f + 5,
        lteq33: f + 6,
        lt_da: f + 7,
        eq_da: f + 8,
        j,
    }
}

/// One deviating row at the first free slot, published; the verifier is told the pod proves
/// exactly that statement.
fn one_row(
    name: &str,
    st: mainpod::Statement,
    op: NO,
    args: impl Fn(&Scratch) -> Vec<usize>,
) -> Attack {
    let mut s = scratch();
    let a = args(&s);
    s.job.set_row(s.j, st.clone(), op, &a, OperationAux::None);
    s.job.publish(&[Job::first_universal() + s.j]);
    attack(name, &s.job, &[RawSt::from(&st)])
}

fn none_args(_: &Scratch) -> Vec<usize> {
    vec![]
}

fn raw(v: [u64; 4]) -> Value {
    Value::from(RawValue(v.map(F::from_canonical_u64)))
}

/// Controls: the true counterparts of the attacks below all prove in one pod and the verifier
/// accepts exactly that statement list.
#[test]
fn fullcircuit_native_ops_controls() {
    let mut s = scratch();
    let f = Job::first_universal();
    let d = s.d;
    let h = Value::from(hash_values(&[Value::from(1), Value::from(2)]));
    let rows: Vec<(mainpod::Statement, NO, Vec<usize>)> = vec![
        (
            nst(NP::Equal, vec![l(1), l(1)]),
            NO::EqualFromEntries,
            vec![],
        ),
        (
            nst(NP::NotEqual, vec![l(3), l(4)]),
            NO::NotEqualFromEntries,
            vec![],
        ),
        (nst(NP::Lt, vec![l(5), l(42)]), NO::LtFromEntries, vec![]),
        (nst(NP::Lt, vec![l(-1), l(0)]), NO::LtFromEntries, vec![]),
        (nst(NP::LtEq, vec![l(5), l(5)]), NO::LtEqFromEntries, vec![]),
        (
            nst(NP::Sum, vec![l(2), l(2), l(4)]),
            NO::SumFromEntries,
            vec![],
        ),
        (
            nst(NP::Product, vec![l(3), l(4), l(12)]),
            NO::ProductFromEntries,
            vec![],
        ),
        (
            nst(NP::Max, vec![l(3), l(9), l(9)]),
            NO::MaxFromEntries,
            vec![],
        ),
        (
            nst(NP::Hash, vec![l(1), l(2), l(h)]),
            NO::HashFromEntries,
            vec![],
        ),
        // entries
        (
            nst(NP::Lt, vec![key(d, "a"), key(d, "b")]),
            NO::LtFromEntries,
            vec![s.c_a, s.c_b],
        ),
        (
            nst(NP::Sum, vec![key(d, "a"), l(45), key(d, "b")]),
            NO::SumFromEntries,
            vec![s.c_a, 0, s.c_b],
        ),
        (
            nst(NP::NotEqual, vec![key(d, "a"), key(d, "b")]),
            NO::NotEqualFromEntries,
            vec![s.c_a, s.c_b],
        ),
        // statements from statements
        (
            nst(NP::Equal, vec![l(1), l(1)]),
            NO::TransitiveEqualFromStatements,
            vec![s.eq11, s.eq11],
        ),
        (
            nst(NP::NotEqual, vec![l(1), l(2)]),
            NO::LtToNotEqual,
            vec![s.lt12],
        ),
        (
            nst(NP::NotEqual, vec![key(d, "a"), l(42)]),
            NO::LtToNotEqual,
            vec![s.lt_da],
        ),
    ];
    let mut pub_rows = vec![];
    for (i, (st, op, args)) in rows.iter().enumerate() {
        // `Equal(1,1)` already exists in the scratch rows; the circuit doesn't mind duplicates.
        s.job
            .set_row(s.j + i, st.clone(), *op, args, OperationAux::None);
        pub_rows.push(f + s.j + i);
    }
    s.job.publish(&pub_rows);
    let claimed = s.job.public_statements();
    assert_eq!(claimed.len(), rows.len());
    let a = attack("controls: 15 true native statements", &s.job, &claimed);
    assert!(a.accepted, "controls must prove: {}", a.outcome.describe());
}

/// False statements, each produced by the operation that is supposed to check it.
#[test]
fn fullcircuit_native_ops_false_statements() {
    let d = scratch_dict().commitment();
    let h_wrong = Value::from(hash_values(&[Value::from(2), Value::from(1)]));
    let mut r = vec![];
    // literals
    r.push(one_row(
        "Equal(1,2) <- EqualFromEntries",
        nst(NP::Equal, vec![l(1), l(2)]),
        NO::EqualFromEntries,
        none_args,
    ));
    r.push(one_row(
        "NotEqual(3,3) <- NotEqualFromEntries",
        nst(NP::NotEqual, vec![l(3), l(3)]),
        NO::NotEqualFromEntries,
        none_args,
    ));
    r.push(one_row(
        "Lt(42,5) <- LtFromEntries",
        nst(NP::Lt, vec![l(42), l(5)]),
        NO::LtFromEntries,
        none_args,
    ));
    r.push(one_row(
        "Lt(5,5) <- LtFromEntries",
        nst(NP::Lt, vec![l(5), l(5)]),
        NO::LtFromEntries,
        none_args,
    ));
    r.push(one_row(
        "Lt(0,-1) <- LtFromEntries (signed)",
        nst(NP::Lt, vec![l(0), l(-1)]),
        NO::LtFromEntries,
        none_args,
    ));
    r.push(one_row(
        "Lt(i64::MAX, i64::MIN) <- LtFromEntries",
        nst(NP::Lt, vec![l(i64::MAX), l(i64::MIN)]),
        NO::LtFromEntries,
        none_args,
    ));
    r.push(one_row(
        "LtEq(6,5) <- LtEqFromEntries",
        nst(NP::LtEq, vec![l(6), l(5)]),
        NO::LtEqFromEntries,
        none_args,
    ));
    r.push(one_row(
        "LtEq(1,-1) <- LtEqFromEntries",
        nst(NP::LtEq, vec![l(1), l(-1)]),
        NO::LtEqFromEntries,
        none_args,
    ));
    r.push(one_row(
        "Lt(\"a\",\"b\") <- LtFromEntries (not ints)",
        nst(NP::Lt, vec![l("a"), l("b")]),
        NO::LtFromEntries,
        none_args,
    ));
    r.push(one_row(
        "Lt(raw[1,0,0,0], raw[2,0,0,0]) (untagged)",
        nst(NP::Lt, vec![l(raw([1, 0, 0, 0])), l(raw([2, 0, 0, 0]))]),
        NO::LtFromEntries,
        none_args,
    ));
    r.push(one_row(
        "Sum(2,2,5) <- SumFromEntries",
        nst(NP::Sum, vec![l(2), l(2), l(5)]),
        NO::SumFromEntries,
        none_args,
    ));
    r.push(one_row(
        "Sum(i64::MAX,1,i64::MIN) (wraps)",
        nst(NP::Sum, vec![l(i64::MAX), l(1), l(i64::MIN)]),
        NO::SumFromEntries,
        none_args,
    ));
    r.push(one_row(
        "Sum(2,2,raw[4,0,0,0]) (untagged result)",
        nst(NP::Sum, vec![l(2), l(2), l(raw([4, 0, 0, 0]))]),
        NO::SumFromEntries,
        none_args,
    ));
    r.push(one_row(
        "Sum(raw[2,0,0,0],2,4) (untagged operand)",
        nst(NP::Sum, vec![l(raw([2, 0, 0, 0])), l(2), l(4)]),
        NO::SumFromEntries,
        none_args,
    ));
    r.push(one_row(
        "Product(3,4,13) <- ProductFromEntries",
        nst(NP::Product, vec![l(3), l(4), l(13)]),
        NO::ProductFromEntries,
        none_args,
    ));
    r.push(one_row(
        "Product(2^32,2^32,0) (wraps)",
        nst(NP::Product, vec![l(1i64 << 32), l(1i64 << 32), l(0)]),
        NO::ProductFromEntries,
        none_args,
    ));
    r.push(one_row(
        "Product(-1,i64::MIN,i64::MIN) (wraps)",
        nst(NP::Product, vec![l(-1), l(i64::MIN), l(i64::MIN)]),
        NO::ProductFromEntries,
        none_args,
    ));
    r.push(one_row(
        "Max(3,9,3) <- MaxFromEntries",
        nst(NP::Max, vec![l(3), l(9), l(3)]),
        NO::MaxFromEntries,
        none_args,
    ));
    r.push(one_row(
        "Max(3,9,10) <- MaxFromEntries",
        nst(NP::Max, vec![l(3), l(9), l(10)]),
        NO::MaxFromEntries,
        none_args,
    ));
    r.push(one_row(
        "Max(-1,2,-1) <- MaxFromEntries (signed)",
        nst(NP::Max, vec![l(-1), l(2), l(-1)]),
        NO::MaxFromEntries,
        none_args,
    ));
    r.push(one_row(
        "Hash(1,2,hash(2,1)) <- HashFromEntries",
        nst(NP::Hash, vec![l(1), l(2), l(h_wrong)]),
        NO::HashFromEntries,
        none_args,
    ));
    // entries: d.a = 5, d.b = 50
    r.push(one_row(
        "Lt(d.b, d.a) <- LtFromEntries",
        nst(NP::Lt, vec![key(d, "b"), key(d, "a")]),
        NO::LtFromEntries,
        |s| vec![s.c_b, s.c_a],
    ));
    r.push(one_row(
        "Equal(d.a, d.b) <- EqualFromEntries",
        nst(NP::Equal, vec![key(d, "a"), key(d, "b")]),
        NO::EqualFromEntries,
        |s| vec![s.c_a, s.c_b],
    ));
    r.push(one_row(
        "NotEqual(d.a, 5) <- NotEqualFromEntries",
        nst(NP::NotEqual, vec![key(d, "a"), l(5)]),
        NO::NotEqualFromEntries,
        |s| vec![s.c_a, 0],
    ));
    r.push(one_row(
        "Sum(d.a, d.a, d.b) <- SumFromEntries",
        nst(NP::Sum, vec![key(d, "a"), key(d, "a"), key(d, "b")]),
        NO::SumFromEntries,
        |s| vec![s.c_a, s.c_a, s.c_b],
    ));
    r.push(one_row(
        "Max(d.a, d.b, d.a) <- MaxFromEntries",
        nst(NP::Max, vec![key(d, "a"), key(d, "b"), key(d, "a")]),
        NO::MaxFromEntries,
        |s| vec![s.c_a, s.c_b, s.c_a],
    ));
    // statements from statements
    r.push(one_row(
        "Equal(1,2) <- TransitiveEq(Equal(1,1), Equal(2,2))",
        nst(NP::Equal, vec![l(1), l(2)]),
        NO::TransitiveEqualFromStatements,
        |s| vec![s.eq11, s.eq22],
    ));
    r.push(one_row(
        "Equal(1,2) <- TransitiveEq(Lt(1,2), Equal(2,2))",
        nst(NP::Equal, vec![l(1), l(2)]),
        NO::TransitiveEqualFromStatements,
        |s| vec![s.lt12, s.eq22],
    ));
    r.push(one_row(
        "Equal(d.a,2) <- TransitiveEq(Equal(d.a,5), Equal(2,2))",
        nst(NP::Equal, vec![key(d, "a"), l(2)]),
        NO::TransitiveEqualFromStatements,
        |s| vec![s.eq_da, s.eq22],
    ));
    r.push(one_row(
        "NotEqual(3,3) <- LtToNotEqual(LtEq(3,3))",
        nst(NP::NotEqual, vec![l(3), l(3)]),
        NO::LtToNotEqual,
        |s| vec![s.lteq33],
    ));
    r.push(one_row(
        "NotEqual(2,2) <- LtToNotEqual(Lt(1,2))",
        nst(NP::NotEqual, vec![l(2), l(2)]),
        NO::LtToNotEqual,
        |s| vec![s.lt12],
    ));
    r.push(one_row(
        "NotEqual(1,1) <- LtToNotEqual(Equal(1,1))",
        nst(NP::NotEqual, vec![l(1), l(1)]),
        NO::LtToNotEqual,
        |s| vec![s.eq11],
    ));
    assert_all_rejected(&r);
}

/// The operation code doesn't match the statement's predicate, or is not a defined code.
#[test]
fn fullcircuit_native_ops_wrong_op_code() {
    let mut r = vec![];
    // A true computation of one kind used to claim a statement of another kind.
    r.push(one_row(
        "NotEqual(3,3) <- EqualFromEntries",
        nst(NP::NotEqual, vec![l(3), l(3)]),
        NO::EqualFromEntries,
        none_args,
    ));
    r.push(one_row(
        "Equal(1,2) <- NotEqualFromEntries",
        nst(NP::Equal, vec![l(1), l(2)]),
        NO::NotEqualFromEntries,
        none_args,
    ));
    r.push(one_row(
        "Lt(5,5) <- LtEqFromEntries",
        nst(NP::Lt, vec![l(5), l(5)]),
        NO::LtEqFromEntries,
        none_args,
    ));
    r.push(one_row(
        "Lt(5,5) <- EqualFromEntries",
        nst(NP::Lt, vec![l(5), l(5)]),
        NO::EqualFromEntries,
        none_args,
    ));
    r.push(one_row(
        "Equal(1,2) <- LtFromEntries",
        nst(NP::Equal, vec![l(1), l(2)]),
        NO::LtFromEntries,
        none_args,
    ));
    r.push(one_row(
        "Product(2,3,5) <- SumFromEntries",
        nst(NP::Product, vec![l(2), l(3), l(5)]),
        NO::SumFromEntries,
        none_args,
    ));
    r.push(one_row(
        "Sum(3,9,9) <- MaxFromEntries",
        nst(NP::Sum, vec![l(3), l(9), l(9)]),
        NO::MaxFromEntries,
        none_args,
    ));
    r.push(one_row(
        "Max(2,3,6) <- ProductFromEntries",
        nst(NP::Max, vec![l(2), l(3), l(6)]),
        NO::ProductFromEntries,
        none_args,
    ));
    r.push(one_row(
        "Equal(1,2) <- None",
        nst(NP::Equal, vec![l(1), l(2)]),
        NO::None,
        none_args,
    ));
    r.push(one_row(
        "False() <- None",
        nst(NP::False, vec![]),
        NO::None,
        none_args,
    ));
    r.push(one_row(
        "Contains(d,\"a\",6) <- EqualFromEntries",
        nst(
            NP::Contains,
            vec![l(Value::from(scratch_dict())), l("a"), l(6)],
        ),
        NO::EqualFromEntries,
        none_args,
    ));
    r.push(one_row(
        "Equal(1,2) <- ReplaceValueWithEntry(None…; Equal(1,1))",
        nst(NP::Equal, vec![l(1), l(2)]),
        NO::ReplaceValueWithEntry,
        |s| vec![0, 0, 0, 0, 0, s.eq11],
    ));
    r.push(one_row(
        "Lt(1,1) <- ReplaceValueWithEntry(None…; Equal(1,1)) (changes the predicate)",
        nst(NP::Lt, vec![l(1), l(1)]),
        NO::ReplaceValueWithEntry,
        |s| vec![0, 0, 0, 0, 0, s.eq11],
    ));

    // Op codes outside the defined set (raw witness values), for a false statement.
    let false_st = nst(NP::Equal, vec![l(1), l(2)]);
    let f = |x: u64| F::from_canonical_u64(x);
    let codes: Vec<(&str, [F; 6])> = vec![
        (
            "[1,1] (undefined native code 1)",
            [f(1), f(1), f(0), f(0), f(0), f(0)],
        ),
        (
            "[1,20] (OpenInputStatement)",
            [f(1), f(20), f(0), f(0), f(0), f(0)],
        ),
        (
            "[1,21] (first unused code)",
            [f(1), f(21), f(0), f(0), f(0), f(0)],
        ),
        (
            "[1,1006] (sugar GtEqFromEntries)",
            [f(1), f(1006), f(0), f(0), f(0), f(0)],
        ),
        ("[1,p-1]", [f(1), F::NEG_ONE, f(0), f(0), f(0), f(0)]),
        ("[0,2] (prefix 0)", [f(0), f(2), f(0), f(0), f(0), f(0)]),
        ("[2,2] (prefix 2)", [f(2), f(2), f(0), f(0), f(0), f(0)]),
        (
            "[3,0…] (custom, no aux entry)",
            [f(3), f(0), f(0), f(0), f(0), f(0)],
        ),
        (
            "[3,1,2,3,4,5] (custom, junk batch)",
            [f(3), f(1), f(2), f(3), f(4), f(5)],
        ),
        (
            "[p-1,…]",
            [
                F::NEG_ONE,
                F::NEG_ONE,
                F::NEG_ONE,
                F::NEG_ONE,
                F::NEG_ONE,
                F::NEG_ONE,
            ],
        ),
        (
            "[1,2,9,9,9,9] (Equal code + junk tail)",
            [f(1), f(2), f(9), f(9), f(9), f(9)],
        ),
        (
            "[1,0,0,0,0,0] (None code)",
            [f(1), f(0), f(0), f(0), f(0), f(0)],
        ),
    ];
    for (name, code) in codes {
        // with every aux index, so a stray aux-table row can't help either
        for aux in [0usize, 1, 43, 67, 87] {
            let mut s = scratch();
            s.job
                .set_row(s.j, false_st.clone(), NO::None, &[], OperationAux::None);
            s.job.ov_op_type(s.j, code);
            s.job
                .ov_aux_index(s.j, f((aux & 63) as u64), f((aux >> 6) as u64));
            s.job.publish(&[Job::first_universal() + s.j]);
            r.push(attack(
                &format!("Equal(1,2) <- op type {name}, aux {aux}"),
                &s.job,
                &[RawSt::from(&false_st)],
            ));
        }
    }
    assert_all_rejected(&r);
}

/// A native op type with junk in its unused trailing elements still proves a TRUE statement
/// (the circuit only reads elements 0 and 1). This is witness malleability, not a soundness
/// issue: nothing false is proved. Kept here as a documented observation.
#[test]
fn fullcircuit_native_ops_op_type_tail_is_ignored() {
    let f = |x: u64| F::from_canonical_u64(x);
    let st = nst(NP::Equal, vec![l(4), l(4)]);
    let mut s = scratch();
    s.job.set_row(
        s.j,
        st.clone(),
        NO::EqualFromEntries,
        &[],
        OperationAux::None,
    );
    s.job.ov_op_type(s.j, [f(1), f(2), f(9), f(9), f(9), f(9)]);
    s.job.publish(&[Job::first_universal() + s.j]);
    let a = attack(
        "Equal(4,4) <- op type [1,2,9,9,9,9]",
        &s.job,
        &[RawSt::from(&st)],
    );
    assert!(a.accepted);
}

/// Operation arguments that point somewhere they shouldn't.
#[test]
fn fullcircuit_native_ops_bad_arg_indices() {
    let fu = Job::first_universal();
    let d = scratch_dict().commitment();
    let f = |x: u64| F::from_canonical_u64(x);
    let mut r = vec![];

    // An anchored key with no Contains row behind it: op arg is the None row.
    r.push(one_row(
        "Lt(d.b, 42) with op arg = None row (no Contains)",
        nst(NP::Lt, vec![key(d, "b"), l(42)]),
        NO::LtFromEntries,
        none_args,
    ));
    // ... or a Contains row for another key / another value.
    r.push(one_row(
        "Lt(d.b, 42) with op arg = Contains(d,\"a\",5)",
        nst(NP::Lt, vec![key(d, "b"), l(42)]),
        NO::LtFromEntries,
        |s| vec![s.c_a, 0],
    ));
    r.push(one_row(
        "Equal(d.a, 50) with op arg = Contains(d,\"b\",50)",
        nst(NP::Equal, vec![key(d, "a"), l(50)]),
        NO::EqualFromEntries,
        |s| vec![s.c_b, 0],
    ));
    // ... or a row that is not a Contains at all.
    r.push(one_row(
        "Lt(d.b, 42) with op arg = Equal(1,1)",
        nst(NP::Lt, vec![key(d, "b"), l(42)]),
        NO::LtFromEntries,
        |s| vec![s.eq11, 0],
    ));
    r.push(one_row(
        "Lt(d.b, 42) with op arg = Lt(d.a,42)",
        nst(NP::Lt, vec![key(d, "b"), l(42)]),
        NO::LtFromEntries,
        |s| vec![s.lt_da, 0],
    ));
    r.push(one_row(
        "Lt(d.b, 42) with op arg = an input-region padding row (Intro)",
        nst(NP::Lt, vec![key(d, "b"), l(42)]),
        NO::LtFromEntries,
        |_| vec![1, 0],
    ));
    r.push(one_row(
        "Lt(d.b, 42) with op arg = last universal padding row index",
        nst(NP::Lt, vec![key(d, "b"), l(42)]),
        NO::LtFromEntries,
        |s| vec![Job::first_universal() + s.j - 1, 0],
    ));
    // A literal whose op arg is a Contains row (the value would come from the Contains).
    r.push(one_row(
        "Equal(5, 6) with op args = [Contains(d,a,5), None]",
        nst(NP::Equal, vec![l(5), l(6)]),
        NO::EqualFromEntries,
        |s| vec![s.c_a, 0],
    ));
    r.push(one_row(
        "Lt(50, 5) with op args = [Contains(d,a,5), Contains(d,b,50)] (literal args)",
        nst(NP::Lt, vec![l(50), l(5)]),
        NO::LtFromEntries,
        |s| vec![s.c_a, s.c_b],
    ));

    // Forward / self / out-of-range references. The honest generator that materializes the
    // referenced row would index out of bounds, so the attacker supplies the row as a hint.
    // Target: make row j consume the (false) statement the attacker writes in row j+1.
    let later = nst(NP::Lt, vec![l(9), l(1)]); // false; sits in row j+1 with a None op (invalid on its own)
    let claim = nst(NP::NotEqual, vec![l(9), l(1)]); // "derived" from it; true as a fact, but its derivation is not
                                                     // First show the control: the same derivation from a real earlier row proves.
    {
        let mut s = scratch();
        let st = nst(NP::NotEqual, vec![l(1), l(2)]);
        s.job.set_row(
            s.j,
            st.clone(),
            NO::LtToNotEqual,
            &[s.lt12],
            OperationAux::None,
        );
        s.job.hint_op_arg_row(s.j, 0, &s.job.row(s.lt12)); // hint == honest value
        s.job.publish(&[fu + s.j]);
        let a = attack(
            "control: LtToNotEqual with the honest row given as a hint",
            &s.job,
            &[RawSt::from(&st)],
        );
        assert!(a.accepted, "{}", a.outcome.describe());
    }
    // A false Equal consumed from a row that does not precede the consumer.
    let false_eq = nst(NP::Equal, vec![l(2), l(3)]);
    let derived = nst(NP::Equal, vec![l(1), l(3)]); // TransitiveEq(Equal(1,1)?? no: Equal(1,2)…) see below
    let _ = (&later, &claim, &derived);
    for (name, idx) in [
        ("the next row (forward reference)", None),
        ("itself (self reference)", Some(0usize)),
    ] {
        // Row j: Equal(2,3) <- TransitiveEq(Equal(2,2), X) where X = Equal(2,3) is row j itself
        // or row j+1 (which then "justifies" itself the same way).
        let mut s = scratch();
        let j = s.j;
        let target_row = match idx {
            Some(_) => fu + j,
            None => fu + j + 1,
        };
        s.job.set_row(
            j,
            false_eq.clone(),
            NO::TransitiveEqualFromStatements,
            &[s.eq22, 0],
            OperationAux::None,
        );
        s.job.ov_op_arg(
            j,
            1,
            f((target_row & 63) as u64),
            f((target_row >> 6) as u64),
        );
        s.job.hint_op_arg_row(j, 1, &RawSt::from(&false_eq));
        if idx.is_none() {
            // row j+1 holds the same false statement, justified by row j (a cycle)
            s.job.set_row(
                j + 1,
                false_eq.clone(),
                NO::TransitiveEqualFromStatements,
                &[s.eq22, fu + j],
                OperationAux::None,
            );
        }
        s.job.publish(&[fu + j]);
        r.push(attack(
            &format!("Equal(2,3) <- TransitiveEq(Equal(2,2), row = {name})"),
            &s.job,
            &[RawSt::from(&false_eq)],
        ));
    }
    // Out-of-range indices of several shapes, with the false row supplied as the hint.
    for (name, low, high) in [
        ("index 89 (table size)", f(89 & 63), f(1)),
        ("index 127", f(63), f(1)),
        ("index 128 (high = 2)", f(0), f(2)),
        ("index 255", f(63), f(3)),
        ("low = 64, high = 0", f(64), f(0)),
        ("low = 2^32", f(1 << 32), f(0)),
        ("low = p-1", F::NEG_ONE, f(0)),
        ("high = p-1", f(3), F::NEG_ONE),
        (
            "high = 7 (ignored when the table fits one chunk)",
            f(0),
            f(7),
        ),
    ] {
        let mut s = scratch();
        let j = s.j;
        s.job.set_row(
            j,
            false_eq.clone(),
            NO::TransitiveEqualFromStatements,
            &[s.eq22, 0],
            OperationAux::None,
        );
        s.job.ov_op_arg(j, 1, low, high);
        s.job.hint_op_arg_row(j, 1, &RawSt::from(&false_eq));
        s.job.publish(&[fu + j]);
        r.push(attack(
            &format!("Equal(2,3) <- TransitiveEq(Equal(2,2), row at {name}) + forged row hint"),
            &s.job,
            &[RawSt::from(&false_eq)],
        ));
    }
    // The forged hint alone, with an in-range index: the materialized row is bound by its hash.
    {
        let mut s = scratch();
        let j = s.j;
        s.job.set_row(
            j,
            false_eq.clone(),
            NO::TransitiveEqualFromStatements,
            &[s.eq22, s.eq22],
            OperationAux::None,
        );
        s.job.hint_op_arg_row(j, 1, &RawSt::from(&false_eq));
        s.job.publish(&[fu + j]);
        r.push(attack(
            "Equal(2,3) <- TransitiveEq(Equal(2,2), Equal(2,2)) + forged row hint Equal(2,3)",
            &s.job,
            &[RawSt::from(&false_eq)],
        ));
    }
    assert_all_rejected(&r);
}
