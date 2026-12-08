//! # Area "ops": native value operations, evidence of soundness (no finding)
//!
//! These tests aren't a PoC for a bug. They record the adversarial cases the third audit pass
//! tried against the MainPod circuit for the native value operations, and they **pass while the
//! circuit is sound**: each case asserts that `verify_operation_circuit` accepts exactly the
//! statements the spec (`Security/Invariants/pod2.md`, "Operations > Native") calls true.
//!
//! Covered: None, EqualFromEntries, NotEqualFromEntries, LtEqFromEntries, LtFromEntries,
//! TransitiveEqualFromStatements, LtToNotEqual, SumFromEntries, ProductFromEntries,
//! MaxFromEntries, HashFromEntries. The cases are i64 boundaries (MIN, MAX, -1, 0, limb
//! boundaries at 2^31 / 2^32), overflow, mixed signs, non-canonical limbs, anchored-key vs literal
//! operands, swapped argument positions, extra arguments, op/predicate mismatches, and `None` or
//! wrongly typed statements as operands.
//!
//! Only honest witness generators run here. Adversarial internal witnesses for the i64 helpers
//! (non-canonical limb splits) are already tested in `circuits/common.rs`
//! (`test_i64_add_rejects_noncanonical_carry`, `test_i64_mul_rejects_*`).
//!
//! ```text
//! cargo test --release --features mock --lib audit3::evidence_value_ops -- --test-threads=2
//! ```

use std::panic::{catch_unwind, AssertUnwindSafe};

use plonky2::field::{goldilocks_field::GoldilocksField, types::Field};

use crate::{
    backends::plonky2::{
        circuits::mainpod::tests::{operation_verify, Aux},
        mainpod::{self, OperationArg, OperationAux},
    },
    dict,
    middleware::{
        hash_values, AnchoredKey, NativeOperation, NativePredicate, OperationType, Predicate,
        RawValue, Statement, StatementArg, Value, VALUE_INT_TAG,
    },
};

const MIN: i64 = i64::MIN;
const MAX: i64 = i64::MAX;

fn lit(v: impl Into<Value>) -> StatementArg {
    StatementArg::Literal(v.into())
}

fn st(pred: NativePredicate, args: Vec<StatementArg>) -> mainpod::Statement {
    mainpod::Statement(Predicate::Native(pred), args)
}

/// Runs the gadget-level op verification; a panic or an error means "rejected".
fn accepts(
    out: mainpod::Statement,
    op: NativeOperation,
    args: Vec<OperationArg>,
    prev: Vec<mainpod::Statement>,
) -> bool {
    let op = mainpod::Operation(OperationType::Native(op), args, OperationAux::None);
    matches!(
        catch_unwind(AssertUnwindSafe(|| operation_verify(
            out,
            op,
            prev,
            Aux::default()
        ))),
        Ok(Ok(()))
    )
}

/// Literal-only operation: every operand points at the `None` statement at index 0.
fn accepts_lit(out: mainpod::Statement, op: NativeOperation, n: usize) -> bool {
    accepts(
        out,
        op,
        vec![OperationArg::Index(0); n],
        vec![Statement::None.into()],
    )
}

fn check_all(cases: &[(&str, bool, bool)]) {
    let wrong: Vec<_> = cases
        .iter()
        .filter(|(_, expected, got)| expected != got)
        .collect();
    assert!(wrong.is_empty(), "circuit disagrees with spec: {wrong:?}");
}

fn int3(pred: NativePredicate, op: NativeOperation, a: i64, b: i64, c: i64) -> bool {
    accepts_lit(st(pred, vec![lit(a), lit(b), lit(c)]), op, 3)
}

#[test]
fn sum_boundaries_and_overflow() {
    use NativeOperation::SumFromEntries as Op;
    use NativePredicate::Sum as P;
    let mut cases = vec![];
    for (a, b) in [
        (MAX, MIN),
        (-1, 1),
        (MIN, 0),
        (MAX - 1, 1),
        (-(1 << 32), 1),
        ((1 << 32) - 1, 1),
        (-1, -1),
        (MIN + 1, -1),
    ] {
        let c = a.checked_add(b).unwrap();
        cases.push(("sum ok", true, int3(P, Op, a, b, c)));
        cases.push((
            "sum off by one",
            false,
            int3(P, Op, a, b, c.wrapping_add(1)),
        ));
    }
    for (a, b) in [
        (MAX, 1),
        (MIN, -1),
        (MAX, MAX),
        (MIN, MIN),
        (1 << 62, 1 << 62),
    ] {
        cases.push(("sum wraps", false, int3(P, Op, a, b, a.wrapping_add(b))));
    }
    // Non-canonical limb: [2^32, 0, 0, INT_TAG] "means" 2^32 but isn't a valid i64 encoding.
    let nc = RawValue([
        GoldilocksField::from_canonical_u64(1 << 32),
        GoldilocksField::ZERO,
        GoldilocksField::ZERO,
        VALUE_INT_TAG,
    ]);
    cases.push((
        "sum noncanonical input",
        false,
        accepts_lit(st(P, vec![lit(nc), lit(0), lit(1i64 << 32)]), Op, 3),
    ));
    cases.push((
        "sum noncanonical output",
        false,
        accepts_lit(st(P, vec![lit(1i64 << 32), lit(0), lit(nc)]), Op, 3),
    ));
    check_all(&cases);
}

#[test]
fn product_boundaries_and_overflow() {
    use NativeOperation::ProductFromEntries as Op;
    use NativePredicate::Product as P;
    let mut cases = vec![];
    for (a, b) in [
        (MIN, 1),
        (1, MIN),
        (-1, -1),
        (0, MIN),
        (MIN, 0),
        (-(1 << 32), 1 << 31),
        (1 << 31, -(1 << 32)),
        (3037000499, 3037000499),
        (-3037000499, 3037000499),
        (-1, MAX),
        ((1 << 32) - 1, (1 << 31) - 1),
    ] {
        let c = a.checked_mul(b).unwrap();
        cases.push(("product ok", true, int3(P, Op, a, b, c)));
        cases.push(("product wrong", false, int3(P, Op, a, b, c ^ 1)));
    }
    for (a, b) in [
        (MIN, -1),
        (-1, MIN),
        (1 << 32, 1 << 31),
        (1 << 31, 1 << 32),
        (3037000500, 3037000500),
        (-3037000500, -3037000500),
        (MIN, MIN),
        (1 << 32, 1 << 32),
        (MAX, 2),
        ((1 << 32) + 1, (1 << 32) - 1),
    ] {
        assert!(a.checked_mul(b).is_none());
        cases.push(("product wraps", false, int3(P, Op, a, b, a.wrapping_mul(b))));
    }
    check_all(&cases);
}

#[test]
fn lt_lteq_signs_and_boundaries() {
    use NativeOperation::{LtEqFromEntries, LtFromEntries};
    use NativePredicate::{Lt, LtEq};
    let lt = |a: i64, b: i64| accepts_lit(st(Lt, vec![lit(a), lit(b)]), LtFromEntries, 2);
    let lteq = |a: i64, b: i64| accepts_lit(st(LtEq, vec![lit(a), lit(b)]), LtEqFromEntries, 2);
    let pairs = [
        (5, 5),
        (-1, 0),
        (0, -1),
        (MIN, MAX),
        (MAX, MIN),
        (-2, -1),
        (-1, -2),
        (1, 1 << 32),
        (1 << 32, 1),
        (MIN, MIN + 1),
        (MAX - 1, MAX),
        (MIN, MIN),
        (-1, -1),
        ((1 << 31) - 1, 1 << 31),
        (-(1 << 32), (1 << 32) - 1),
    ];
    let mut cases = vec![];
    for (a, b) in pairs {
        cases.push(("lt", a < b, lt(a, b)));
        cases.push(("lteq", a <= b, lteq(a, b)));
    }
    check_all(&cases);
}

#[test]
fn max_signs_and_boundaries() {
    use NativeOperation::MaxFromEntries as Op;
    use NativePredicate::Max as P;
    let triples = [
        (-5, -3, -3),
        (-3, -5, -3),
        (-5, -3, -5),
        (MIN, MAX, MAX),
        (MIN, MAX, MIN),
        (MIN, MIN, MIN),
        (-1, 0, 0),
        (0, -1, 0),
        (0, -1, -1),
        (-1, 0, -1),
        (3, 3, 4),
        (3, 3, 3),
        (1, 2, 3),
        (1 << 32, 1, 1 << 32),
        (1 << 32, 1, 1),
    ];
    let cases: Vec<_> = triples
        .into_iter()
        .map(|(a, b, c)| ("max", c == a.max(b), int3(P, Op, a, b, c)))
        .collect();
    check_all(&cases);
}

#[test]
fn hash_ordering() {
    let (a, b) = (Value::from(7), Value::from("x"));
    let h = |x: &Value, y: &Value| Value::from(hash_values(&[x.clone(), y.clone()]));
    let hash = |c: Value| {
        accepts_lit(
            st(
                NativePredicate::Hash,
                vec![lit(a.clone()), lit(b.clone()), lit(c)],
            ),
            NativeOperation::HashFromEntries,
            3,
        )
    };
    check_all(&[
        ("hash(a,b)", true, hash(h(&a, &b))),
        ("hash(b,a)", false, hash(h(&b, &a))),
        (
            "hash(a,b,0)",
            false,
            hash(Value::from(hash_values(&[
                a.clone(),
                b.clone(),
                Value::from(0),
            ]))),
        ),
    ]);
}

/// Equal / NotEqual with one side a literal and the other an anchored key that resolves to the
/// same value; swapped operand order; anchored key without a backing Contains.
#[test]
fn eq_neq_reference_vs_literal() {
    let d = dict!({"k" => 5});
    let ak = || StatementArg::Key(AnchoredKey::from((&d, "k")));
    let prev = || {
        vec![
            Statement::None.into(),
            Statement::contains(d.clone(), "k", 5).into(),
        ]
    };
    let i0 = || OperationArg::Index(0);
    let i1 = || OperationArg::Index(1);
    let run = |p, op, args: Vec<StatementArg>, ops: Vec<OperationArg>| {
        accepts(st(p, args), op, ops, prev())
    };
    use NativeOperation::{EqualFromEntries as EqOp, NotEqualFromEntries as NeqOp};
    use NativePredicate::{Equal, NotEqual};
    check_all(&[
        (
            "Eq(ak=5, 5)",
            true,
            run(Equal, EqOp, vec![ak(), lit(5)], vec![i1(), i0()]),
        ),
        (
            "Neq(ak=5, 5)",
            false,
            run(NotEqual, NeqOp, vec![ak(), lit(5)], vec![i1(), i0()]),
        ),
        (
            "Neq(5, ak=5)",
            false,
            run(NotEqual, NeqOp, vec![lit(5), ak()], vec![i0(), i1()]),
        ),
        (
            "Neq(ak=5, 6)",
            true,
            run(NotEqual, NeqOp, vec![ak(), lit(6)], vec![i1(), i0()]),
        ),
        (
            "Eq(ak=5, 6)",
            false,
            run(Equal, EqOp, vec![ak(), lit(6)], vec![i1(), i0()]),
        ),
        // operand order swapped relative to the output args
        (
            "Eq swapped refs",
            false,
            run(Equal, EqOp, vec![ak(), lit(5)], vec![i0(), i1()]),
        ),
        // anchored key without Contains backing (None operand)
        (
            "Eq(ak, 5) unbacked",
            false,
            run(Equal, EqOp, vec![ak(), lit(5)], vec![i0(), i0()]),
        ),
        // the literal of the Contains value where an anchored key is expected
        (
            "Neq(5,5) lits",
            false,
            run(NotEqual, NeqOp, vec![lit(5), lit(5)], vec![i0(), i0()]),
        ),
    ]);
}

/// The output predicate is fixed by the op type, and the shape (arity, None padding) is enforced.
#[test]
fn op_fixes_predicate_and_shape() {
    use NativeOperation as O;
    use NativePredicate as P;
    let three = || vec![lit(2), lit(3), lit(5)];
    check_all(&[
        (
            "Sum(2,3,5)",
            true,
            accepts_lit(st(P::Sum, three()), O::SumFromEntries, 3),
        ),
        (
            "Sum op -> Product",
            false,
            accepts_lit(st(P::Product, three()), O::SumFromEntries, 3),
        ),
        (
            "Sum op -> Max",
            false,
            accepts_lit(st(P::Max, three()), O::SumFromEntries, 3),
        ),
        (
            "Sum op -> Lt",
            false,
            accepts_lit(st(P::Lt, vec![lit(2), lit(3)]), O::SumFromEntries, 3),
        ),
        (
            "Sum extra arg",
            false,
            accepts_lit(
                st(P::Sum, vec![lit(2), lit(3), lit(5), lit(7)]),
                O::SumFromEntries,
                3,
            ),
        ),
        (
            "Sum gap arg",
            false,
            accepts_lit(
                st(
                    P::Sum,
                    vec![lit(2), lit(3), lit(5), StatementArg::None, lit(7)],
                ),
                O::SumFromEntries,
                3,
            ),
        ),
        (
            "Eq op -> NotEqual",
            false,
            accepts_lit(
                st(P::NotEqual, vec![lit(5), lit(6)]),
                O::EqualFromEntries,
                2,
            ),
        ),
        (
            "Neq op -> Equal",
            false,
            accepts_lit(
                st(P::Equal, vec![lit(5), lit(5)]),
                O::NotEqualFromEntries,
                2,
            ),
        ),
        (
            "Lt op -> LtEq(5,5)",
            false,
            accepts_lit(st(P::LtEq, vec![lit(5), lit(5)]), O::LtFromEntries, 2),
        ),
        (
            "LtEq op -> Lt(5,5)",
            false,
            accepts_lit(st(P::Lt, vec![lit(5), lit(5)]), O::LtEqFromEntries, 2),
        ),
        (
            "Lt extra arg",
            false,
            accepts_lit(st(P::Lt, vec![lit(1), lit(2), lit(3)]), O::LtFromEntries, 2),
        ),
        (
            "Max op -> Sum(3,3,3)",
            false,
            accepts_lit(
                st(P::Sum, vec![lit(3), lit(3), lit(3)]),
                O::MaxFromEntries,
                3,
            ),
        ),
        ("None", true, accepts_lit(st(P::None, vec![]), O::None, 0)),
        (
            "None op -> Equal(1,1)",
            false,
            accepts_lit(st(P::Equal, vec![lit(1), lit(1)]), O::None, 0),
        ),
        (
            "None with args",
            false,
            accepts_lit(st(P::None, vec![lit(1)]), O::None, 0),
        ),
        // Alias op codes are not backend ops
        (
            "GtFromEntries code",
            false,
            accepts_lit(st(P::Lt, vec![lit(1), lit(2)]), O::GtFromEntries, 2),
        ),
    ]);
}

#[test]
fn transitive_eq_and_lt_to_neq() {
    let d = dict!({"a" => 5, "b" => 5, "c" => 9});
    let ak = |k: &str| StatementArg::Key(AnchoredKey::from((&d, k)));
    use NativeOperation::{LtToNotEqual, TransitiveEqualFromStatements as Trans};
    use NativePredicate::{Equal, Lt, LtEq, NotEqual};
    let (i0, i1) = (OperationArg::Index(0), OperationArg::Index(1));
    let trans = |out: Vec<StatementArg>, s1: mainpod::Statement, s2: mainpod::Statement| {
        accepts(
            st(Equal, out),
            Trans,
            vec![i0.clone(), i1.clone()],
            vec![s1, s2],
        )
    };
    let to_neq = |out: Vec<StatementArg>, s: mainpod::Statement| {
        accepts(st(NotEqual, out), LtToNotEqual, vec![i0.clone()], vec![s])
    };
    check_all(&[
        (
            "Eq(a,b),Eq(b,5) -> Eq(a,5)",
            true,
            trans(
                vec![ak("a"), lit(5)],
                st(Equal, vec![ak("a"), ak("b")]),
                st(Equal, vec![ak("b"), lit(5)]),
            ),
        ),
        (
            "swapped output",
            false,
            trans(
                vec![lit(5), ak("a")],
                st(Equal, vec![ak("a"), ak("b")]),
                st(Equal, vec![ak("b"), lit(5)]),
            ),
        ),
        (
            "middle ak vs literal",
            false,
            trans(
                vec![ak("a"), lit(5)],
                st(Equal, vec![ak("a"), lit(5)]),
                st(Equal, vec![ak("b"), lit(5)]),
            ),
        ),
        (
            "NotEqual operand",
            false,
            trans(
                vec![ak("a"), lit(9)],
                st(Equal, vec![ak("a"), ak("b")]),
                st(NotEqual, vec![ak("b"), lit(9)]),
            ),
        ),
        (
            "None operand",
            false,
            trans(
                vec![ak("a"), StatementArg::None],
                st(Equal, vec![ak("a"), StatementArg::None]),
                Statement::None.into(),
            ),
        ),
        (
            "Lt(a,c) -> Neq(a,c)",
            true,
            to_neq(vec![ak("a"), ak("c")], st(Lt, vec![ak("a"), ak("c")])),
        ),
        (
            "Lt(a,c) -> Neq(c,a)",
            false,
            to_neq(vec![ak("c"), ak("a")], st(Lt, vec![ak("a"), ak("c")])),
        ),
        (
            "LtEq -> Neq",
            false,
            to_neq(vec![ak("a"), ak("b")], st(LtEq, vec![ak("a"), ak("b")])),
        ),
        (
            "None -> Neq(None, None)",
            false,
            to_neq(
                vec![StatementArg::None, StatementArg::None],
                Statement::None.into(),
            ),
        ),
        (
            "None -> Neq()",
            false,
            to_neq(vec![], Statement::None.into()),
        ),
    ]);
}
