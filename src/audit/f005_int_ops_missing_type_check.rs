//! # Finding 5 (Low–Medium): the Sum, Product and Max circuits don't check that operands are Ints
//!
//! ## Where
//!
//! `src/backends/plonky2/circuits/mainpod/mod.rs`:
//! - `verify_sum_from_entries_circuit` (~L1162) and `verify_product_from_entries_circuit`
//!   (~L1190) never call `assert_i64`.
//! - `verify_max_from_entries_circuit` (~L1218) only range-checks inside the comparison branch.
//!   When all three arguments are equal, nothing about their type is checked.
//! - The arithmetic helpers in `circuits/common.rs` (`i64_add`, `i64_wrapping_add`, `i64_mul`,
//!   `assert_i64_less_if`) don't check elements 2 and 3 of the value. The low limb isn't
//!   range-checked; the high limb is only bounded indirectly through `split_le` in
//!   `i64_is_negative`.
//!
//! By contrast, `verify_lt_lteq_from_entries_circuit` calls `assert_i64` on both operands: element
//! 2 = 0, element 3 = `INT_TAG`, both limbs < 2^32.
//!
//! The spec (`book/src/statements.md` ~L81) says these statements "only hold for values of type
//! Int", and natively `check_int_fn` returns a type error.
//!
//! ## Impact
//!
//! The circuit accepts Sum, Product and Max statements that the native semantics call false, e.g.
//! `Max("hello","hello","hello")`, `Sum([3,0,123,456], 4, 7)`, and "max(v, 0) = 0" for a
//! non-canonical `v`.
//!
//! The audit did **not** find a false statement where every argument is a canonical Int: outputs
//! that are canonical Ints are computed correctly. It becomes exploitable when an application
//! predicate (pexe or SDK) lets the prover pick a value and relies only on Sum, Product or Max
//! (not Lt/LtEq) to force it to be an integer.
//!
//! ## Suggested fix
//!
//! Call `builder.assert_i64` on all three values, gated by `op_code_ok` as in
//! `verify_lt_lteq_from_entries_circuit`. For Max, do it also in the all-equal case.
//!
//! Fixing this changes the MainPod circuit, so the vd set must be regenerated.

use plonky2::field::{goldilocks_field::GoldilocksField, types::Field};

use crate::{
    backends::plonky2::{
        circuits::mainpod::tests::{operation_verify, Aux},
        mainpod::{self, OperationArg, OperationAux},
    },
    middleware::{self, NativeOperation, OperationType, Params, RawValue, Statement},
};

fn native_ok(op: middleware::Operation, st: &Statement) -> bool {
    matches!(op.check(&Params::default(), st), Ok(true))
}

fn op3(op: NativeOperation) -> mainpod::Operation {
    mainpod::Operation(
        OperationType::Native(op),
        vec![
            OperationArg::Index(0),
            OperationArg::Index(0),
            OperationArg::Index(0),
        ],
        OperationAux::None,
    )
}

fn none3() -> (Statement, Statement, Statement) {
    (Statement::None, Statement::None, Statement::None)
}

/// A raw value that is not an Int: elements 2 and 3 are arbitrary.
fn non_int(v: u64) -> RawValue {
    RawValue([
        GoldilocksField::from_canonical_u64(v),
        GoldilocksField::ZERO,
        GoldilocksField::from_canonical_u64(123),
        GoldilocksField::from_canonical_u64(456),
    ])
}

/// PoC: `Max("hello", "hello", "hello")`. No operand checks at all when all args are equal.
#[test]
#[should_panic(expected = "was set twice with different values")]
fn poc_max_accepts_string_operands() {
    let st = Statement::max("hello", "hello", "hello");
    let (a, b, c) = none3();
    assert!(!native_ok(
        middleware::Operation::MaxFromEntries(a, b, c),
        &st
    ));
    operation_verify(
        st.into(),
        op3(NativeOperation::MaxFromEntries),
        vec![Statement::None.into()],
        Aux::default(),
    )
    .unwrap()
}

/// PoC: `Max(v, 0, 0)` with `v = [p-1, 0, 0, INT_TAG]`, a non-canonical "int" whose low limb
/// isn't range-checked. The circuit accepts "max(v, 0) = 0".
#[test]
#[should_panic(expected = "was set twice with different values")]
fn poc_max_accepts_noncanonical_low_limb() {
    let v = RawValue([
        GoldilocksField::NEG_ONE,
        GoldilocksField::ZERO,
        GoldilocksField::ZERO,
        GoldilocksField::NEG_ONE, // VALUE_INT_TAG
    ]);
    let st = Statement::max(v, 0, 0);
    let (a, b, c) = none3();
    assert!(!native_ok(
        middleware::Operation::MaxFromEntries(a, b, c),
        &st
    ));
    operation_verify(
        st.into(),
        op3(NativeOperation::MaxFromEntries),
        vec![Statement::None.into()],
        Aux::default(),
    )
    .unwrap()
}

fn poc_sum_accepts_non_int_operand(st: Statement) {
    let (a, b, c) = none3();
    assert!(!native_ok(
        middleware::Operation::SumFromEntries(a, b, c),
        &st
    ));
    operation_verify(
        st.into(),
        op3(NativeOperation::SumFromEntries),
        vec![Statement::None.into()],
        Aux::default(),
    )
    .unwrap()
}

/// PoC: `Sum(a, 4, 7)` where `a = [3, 0, 123, 456]` is not an Int.
#[test]
#[should_panic(expected = "was set twice with different values")]
fn poc_sum_accepts_non_int_operand_a() {
    poc_sum_accepts_non_int_operand(Statement::sum(non_int(3), 4, 7))
}
// The following two tests were added after the fix as extra regression tests
#[test]
#[should_panic(expected = "was set twice with different values")]
fn poc_sum_accepts_non_int_operand_b() {
    poc_sum_accepts_non_int_operand(Statement::sum(3, non_int(4), 7))
}
#[test]
#[should_panic(expected = "was set twice with different values")]
fn poc_sum_accepts_non_int_operand_c() {
    poc_sum_accepts_non_int_operand(Statement::sum(3, 4, non_int(7)))
}

fn poc_product_accepts_non_int_operand(st: Statement) {
    let (a, b, c) = none3();
    assert!(!native_ok(
        middleware::Operation::ProductFromEntries(a, b, c),
        &st
    ));
    operation_verify(
        st.into(),
        op3(NativeOperation::ProductFromEntries),
        vec![Statement::None.into()],
        Aux::default(),
    )
    .unwrap()
}

/// PoC: `Product(a, 2, 6)` where `a = [3, 0, 123, 456]` is not an Int.
#[test]
#[should_panic(expected = "was set twice with different values")]
fn poc_product_accepts_non_int_operand_a() {
    poc_product_accepts_non_int_operand(Statement::product(non_int(3), 2, 6))
}
// The following two tests were added after the fix as extra regression tests
#[test]
#[should_panic(expected = "was set twice with different values")]
fn poc_product_accepts_non_int_operand_b() {
    poc_product_accepts_non_int_operand(Statement::product(3, non_int(2), 6))
}
#[test]
#[should_panic(expected = "was set twice with different values")]
fn poc_product_accepts_non_int_operand_c() {
    poc_product_accepts_non_int_operand(Statement::product(3, 2, non_int(6)))
}
