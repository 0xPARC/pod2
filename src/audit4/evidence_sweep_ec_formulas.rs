//! # Evidence (not a finding): facts about ecGFp5 that the in-circuit point arithmetic relies on
//!
//! The curve gates constrain additions in cross-multiplied form (`x3 * z = x`, `u3 * t = u`), so
//! their soundness needs `z != 0` and `t != 0` (see `sweep_01_...`), and
//! `check_point_in_subgroup` proves membership by exhibiting a point whose double is the claimed
//! point. These native checks sample the algebraic facts used in the report's argument:
//!
//! 1. the addition law never hits a zero denominator on the prime-order subgroup, including
//!    the special cases `N + N`, `N + P`, `P + P`, `P + (-P)`;
//! 2. a zero denominator does happen when the addend is one of the two curve points with
//!    `x = b / P.x`, which are outside the subgroup: `z = 0` for `(b / P.x, P.u)` and `t = 0`
//!    (together with a zero `u` numerator) for `(b / P.x, -P.u)`. Two subgroup points never
//!    satisfy `x1 * x2 = b`;
//! 3. the double of **any** curve point is in the subgroup (also for a point outside it), so
//!    "is the double of an on-curve point" implies subgroup membership.

use plonky2::field::{
    extension::quintic::QuinticExtension,
    goldilocks_field::GoldilocksField,
    types::{Field, Sample},
};

use crate::{
    audit4::sweep_01_ecaddxu_free_output_on_zero_denominator::{add_homog, partner},
    backends::plonky2::primitives::ec::curve::Point,
};

type ECField = QuinticExtension<GoldilocksField>;

fn neutral() -> Point {
    Point {
        x: ECField::ZERO,
        u: ECField::ZERO,
    }
}

fn subgroup_samples() -> Vec<Point> {
    let g = Point::generator();
    let mut points = vec![neutral(), g, g.inverse(), g.double(), g.double() + g];
    points.extend((0..40).map(|_| Point::new_rand_from_subgroup()));
    points
}

/// The local copy of the addition formulas agrees with the crate's `Point + Point`.
#[test]
fn evidence_local_formula_matches_the_crate() {
    for p in subgroup_samples() {
        for q in subgroup_samples().into_iter().take(8) {
            let [x, z, u, t] = add_homog(p, q);
            let sum = p + q;
            assert_eq!(sum.x * z, x);
            assert_eq!(sum.u * t, u);
            assert!(sum.is_in_subgroup());
        }
    }
}

/// Fact 1: no zero denominator on the subgroup.
#[test]
fn evidence_no_zero_denominator_on_subgroup() {
    let points = subgroup_samples();
    for &p in &points {
        assert!(p.is_in_subgroup());
        for &q in points.iter().chain([&p, &p.inverse()]) {
            let [_, z, _, t] = add_homog(p, q);
            assert_ne!(z, ECField::ZERO);
            assert_ne!(t, ECField::ZERO);
            // The degenerate cases of fact 2 need x1 * x2 = b.
            assert_ne!(p.x * q.x, Point::b());
        }
    }
}

/// Fact 2: the two degenerate addends for a subgroup point `P` are outside the subgroup.
#[test]
fn evidence_zero_denominators_need_a_point_outside_the_subgroup() {
    for p in subgroup_samples().into_iter().skip(1) {
        // Same u: the sum is the point at infinity. x is undetermined, u is forced.
        let s = partner(p);
        assert!(s.is_on_curve());
        assert!(!s.is_in_subgroup());
        let [x, z, u, t] = add_homog(p, s);
        assert_eq!(z, ECField::ZERO);
        assert_ne!(x, ECField::ZERO);
        assert_eq!(u, ECField::ZERO);
        assert_ne!(t, ECField::ZERO);

        // Opposite u: the formula for u degenerates to 0 / 0. u is undetermined, x is forced.
        let s = partner(p).inverse();
        assert!(s.is_on_curve());
        assert!(!s.is_in_subgroup());
        let [_, z, u, t] = add_homog(p, s);
        assert_ne!(z, ECField::ZERO);
        assert_eq!(u, ECField::ZERO);
        assert_eq!(t, ECField::ZERO);
    }
}

/// Fact 3: doubles are in the subgroup, whatever the coset of the input.
#[test]
fn evidence_doubles_are_in_subgroup() {
    for p in subgroup_samples().into_iter().skip(1) {
        let s = partner(p);
        let [_, z, _, t] = add_homog(s, s);
        assert_ne!(z, ECField::ZERO);
        assert_ne!(t, ECField::ZERO);
        let d = s.double();
        assert!(d.is_in_subgroup());
        assert_eq!(d, p.double().inverse());
    }
    // Random field elements are (almost) never on the curve, and the native subgroup test
    // rejects them.
    for _ in 0..20 {
        let p = Point {
            x: ECField::rand(),
            u: ECField::rand(),
        };
        assert!(!p.is_on_curve());
        assert!(!p.is_in_subgroup());
    }
}
