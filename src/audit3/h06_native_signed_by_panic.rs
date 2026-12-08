//! # Finding H6 (Info): native Schnorr verification panics on a non-subgroup public key
//!
//! ## Where
//!
//! - `src/backends/plonky2/primitives/ec/curve.rs` ~L426-433: `From<HomogPoint> for Point`
//!   divides by `z` and `t` with no zero check, so `Point + Point` panics ("Tried to invert
//!   zero") on an exceptional pair.
//! - `src/backends/plonky2/primitives/ec/schnorr.rs` ~L57: `Signature::verify` adds `e·pk` to
//!   `s·G` without checking that `pk` is in the subgroup.
//! - `src/middleware/operation.rs` ~L487: `check_signed_by` calls it.
//!
//! The (x, u) addition formulas are complete only on the prime-order group (the points with a
//! non-square x). Take the on-curve, non-subgroup point `T = (b / G.x, G.u)`, which is `−G + N`.
//! Then `G ⊕ T` is the unrepresentable order-2 point, and its `z` is 0. Native `Point::from_str`
//! accepts `T` from an 80-byte uncompressed string with no checks (noted in audit1 f11), so
//! `Operation::check(SignedByFromEntries(.., sig = {s: 1, e: 1}), SignedBy(m, T))` panics instead
//! of returning `false`.
//!
//! ## Impact
//!
//! Native only. It's a DoS where native checks run on untrusted pods or values. The circuit is
//! not affected: `SignedByTarget.pk` comes from `add_virtual_point_target`, which proves
//! `pk = 2·sqrt` (subgroup), and the addition gates only ever see subgroup points. This is the
//! same class as known f10.
//!
//! ## Does it affect DO?
//!
//! No. DO never runs pod2 native checks or `Point` deserialization on untrusted input. Same code
//! in `331a1145`.
//!
//! ## Suggested fix
//!
//! In `check_signed_by` (and `Signature::verify`), return `false` when `!pk.is_in_subgroup()`.
//! Make `Point::from_str` reject uncompressed points that aren't on the curve or in the subgroup.

use num::BigUint;

use crate::{
    backends::plonky2::primitives::ec::{curve::Point, schnorr::Signature},
    middleware::{Operation, Params, RawValue, Statement, TypedValue, Value},
};

#[test]
fn poc_native_signed_by_check_panics_on_non_subgroup_pk() {
    let g = Point::generator();
    let t = Point {
        x: Point::b() / g.x,
        u: g.u,
    };
    assert!(t.is_on_curve());
    assert!(!t.is_in_subgroup());

    // The point goes through the public string encoding (80-byte uncompressed form).
    let t2: Point = t.to_string().parse().unwrap();
    assert_eq!(t, t2);

    let sig = Signature {
        s: BigUint::from(1u32),
        e: BigUint::from(1u32),
    };
    let op = Operation::SignedByFromEntries(Statement::None, Statement::None, sig);
    let st = Statement::SignedBy(
        Value::from(RawValue::from(0)).into(),
        Value::from(TypedValue::PublicKey(t2)).into(),
    );
    let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
        op.check(&Params::default(), &st)
    }));
    assert!(res.is_err(), "expected a panic, got {:?}", res);
}

/// Contrast (supports the "verified sound" claim for the circuit): on subgroup points the
/// formulas have no exceptional case, including the identity, doubling and `P + (−P)`.
#[test]
fn subgroup_edge_cases_have_nonzero_denominators() {
    use num_bigint::RandBigInt;
    use rand::rngs::OsRng;

    use crate::backends::plonky2::primitives::ec::curve::GROUP_ORDER;

    let g = Point::generator();
    let o = &BigUint::ZERO * g;
    assert!(o.is_zero());
    for _ in 0..200 {
        let p = &OsRng.gen_biguint_below(&GROUP_ORDER) * g;
        let q = &OsRng.gen_biguint_below(&GROUP_ORDER) * g;
        // `+` panics on a zero denominator.
        for (a, b) in [(p, q), (p, p), (p, p.inverse()), (p, o), (o, o), (o, p), (g, p)] {
            let r = a + b;
            assert!(r.is_in_subgroup());
        }
        assert!((p + p.inverse()).is_zero());
    }
}
