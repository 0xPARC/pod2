//! # Finding 9 (Low): native Sum and Product wrap on overflow in release builds
//!
//! ## Where
//!
//! `src/middleware/operation.rs` (~L257-263):
//!
//! ```ignore
//! pub(crate) fn sum_op(x: i64, y: i64) -> i64 { x + y }
//! pub(crate) fn prod_op(x: i64, y: i64) -> i64 { x * y }
//! ```
//!
//! The Cargo profile has no `overflow-checks` setting, so in release builds these wrap silently,
//! and in debug builds they panic.
//!
//! ## Impact
//!
//! `Operation::check`, and therefore `MockMainPod` and any native pre-check, accepts
//! `Sum(i64::MAX, 1, i64::MIN)` and `Product(i64::MAX, 2, -2)` in release builds. The circuit
//! correctly rejects them: it has explicit overflow checks.
//!
//! The native checker and the circuit therefore disagree. The native side is meant to be the
//! spec, and the mock prover can produce pods with these statements (see also finding 1).
//!
//! ## Suggested fix
//!
//! Use `checked_add` / `checked_mul` and treat `None` as "statement doesn't hold".

#[cfg(not(debug_assertions))]
use crate::middleware::{self, Params, Statement};
#[cfg(not(debug_assertions))]
fn assert_native_ok(op: middleware::Operation, st: &Statement) {
    assert!(op.check(&Params::default(), st).unwrap())
}

/// PoC (release builds only; debug builds panic on the overflow instead).
#[test]
#[cfg(not(debug_assertions))]
#[should_panic(expected = "addition overflow")]
fn poc_native_sum_wrap_in_release() {
    let st = Statement::sum(i64::MAX, 1, i64::MIN);
    assert_native_ok(
        middleware::Operation::SumFromEntries(Statement::None, Statement::None, Statement::None),
        &st,
    );
}

#[test]
#[cfg(not(debug_assertions))]
#[should_panic(expected = "multiplication overflow")]
fn poc_native_product_wrap_in_release() {
    let st = Statement::product(i64::MAX, 2, -2);
    assert_native_ok(
        middleware::Operation::ProductFromEntries(
            Statement::None,
            Statement::None,
            Statement::None,
        ),
        &st,
    );
}
