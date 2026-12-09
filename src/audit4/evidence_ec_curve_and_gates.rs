//! # Evidence (area `ec`): the ecGFp5 gadgets compute the group law, and only the group law
//!
//! Not a finding. These tests pass while the properties hold. They back the "verified sound"
//! claims for `PublicKey` and `SignedBy` in the `ec` report.
//!
//! The soundness argument for `linear_combination_point_gen` (the `ECAddXuGate`) is:
//!
//! 1. The gate constrains every intermediate point only through `x3·Z = X` and `u3·T = U`
//!    (`gates/curve.rs` `double_constraint` / `select_and_add_constraint`). There is no inverse
//!    witness, so a step with `Z = 0, X = 0` or `T = 0, U = 0` would leave a coordinate free.
//! 2. The (x, u) formulas compute `P1 + P2 + N` (curve addition, `N = (0,0)`) wherever the
//!    denominators are nonzero. The only pairs of curve points with a zero denominator are
//!    `(P, P+N)` (then `T = U = 0`) and `(P, N−P)` (then `Z = 0, X ≠ 0`). Both have one point
//!    in the group `G = N + E[r]` and the other outside it.
//! 3. So on `G × G` the formulas are complete, each constraint has an invertible coefficient,
//!    and every output wire is determined by the inputs.
//! 4. The MainPod only feeds subgroup-checked points to the gate (`add_virtual_point_target`
//!    for the SignedBy public key, constants otherwise), and `check_point_in_subgroup` is sound
//!    because `S ⊞ S = 2S + N` is in `G` for every curve point `S` and never hits a zero
//!    denominator.
//!
//! What each test covers:
//!
//! - [`curve_parameters_are_double_odd`]: `b` and `a² − 4b` are non-squares in GF(p^5), the
//!   group order is a 319-bit prime, `n·G = N`, and `p^5 < 2^320` (so the challenge fits the
//!   10-limb integer).
//! - [`toy_curves_formulas_are_complete_exactly_on_same_coset_pairs`]: exhaustive check of
//!   points 2 and 3 above over small prime fields (every pair of points of every curve tried).
//! - [`real_curve_formula_matches_independent_weierstrass_addition`]: on the real curve, the
//!   native `Point + Point` equals an independent affine Weierstrass `P1 + P2 + N`, for random
//!   points of both cosets; the two exceptional pair shapes behave as stated; doubling any
//!   curve point lands in the subgroup.
//! - [`xu_gate_row_is_determined_for_subgroup_inputs`]: for random subgroup inputs and random
//!   selector bits, the honest row satisfies all 90 constraints, all 18 denominators are
//!   nonzero (including those of the additions that are *not* selected), and changing any one
//!   of the 90 output wires breaks a constraint.
//! - [`circuit_linear_combination_matches_native_on_edge_cases`]: the in-circuit
//!   `a·G + b·P` equals the native result for edge scalars (0, 1, n−1, n, 2^320−1) and edge
//!   points (identity, `G`, `−G`), which force `P + P`, `P + (−P)` and identity operands inside
//!   the gate.
//! - [`circuit_hash_to_biguint_matches_native_on_edge_cases`] checks that
//!   `field_elements_to_biguint`
//!   equals `Σ h_i·p^i` for limb patterns at the range boundaries.

use std::array;

use num::{BigUint, One, Zero};
use num_bigint::RandBigInt;
use plonky2::{
    field::{
        extension::{quintic::QuinticExtension, FieldExtension},
        goldilocks_field::GoldilocksField,
        types::{Field, Field64, Sample},
    },
    gates::gate::Gate,
    hash::hash_types::HashOut,
    iop::{target::Target, witness::PartialWitness},
    plonk::{circuit_data::CircuitConfig, vars::EvaluationVars},
};
use rand::{rngs::OsRng, Rng};

use crate::backends::plonky2::{
    basetypes::{CircuitBuilder, C, D, F, FE},
    primitives::ec::{
        bits::CircuitBuilderBits,
        curve::{
            CircuitBuilderElliptic, CircuitBuilderSignature, Point, WitnessWriteCurve, GROUP_ORDER,
        },
        gates::curve::ECAddXuGate,
    },
};

pub(crate) type Fq = QuinticExtension<GoldilocksField>;

pub(crate) fn identity() -> Point {
    Point {
        x: Fq::ZERO,
        u: Fq::ZERO,
    }
}

/// The (x, u) addition formulas of ecGFp5 written from the paper (a = 2), independently of
/// `curve.rs::add_homog`. Returns `[X, Z, U, T]` with `x3 = X/Z`, `u3 = U/T`.
pub(crate) fn homog(x1: Fq, u1: Fq, x2: Fq, u2: Fq) -> [Fq; 4] {
    let b = Point::b();
    let two = Fq::TWO;
    let t1 = x1 * x2;
    let t3 = u1 * u2;
    let t5 = x1 + x2;
    let t6 = u1 + u2;
    let t7 = t1 + b;
    let t9 = t3 * (two * b * t5 + two * t7);
    let t10 = (Fq::ONE + two * t3) * (t5 + t7);
    [b * (t10 - t7), t7 - t9, t6 * (b - t1), t7 + t9]
}

/// `P + N` as a curve point: `(b/x, −u)`. Maps the subgroup onto the other coset.
pub(crate) fn plus_n(p: Point) -> Point {
    assert!(!p.x.is_zero());
    Point {
        x: Point::b() / p.x,
        u: -p.u,
    }
}

pub(crate) fn rand_subgroup_point() -> Point {
    loop {
        let p = Point::new_rand_from_subgroup();
        if !p.x.is_zero() {
            return p;
        }
    }
}

/// Builds the 116 wires of one `ECAddXuGate` row the way an honest prover would.
/// Wire layout (see `gates/curve.rs`): 0..3 selectors for G, 3..6 selectors for y, 6..16 y,
/// 16..26 accumulator, then for round i: double at 106−30i, +G at 96−30i, +y at 86−30i.
/// An addition that is not selected is not computed, so this also works when its formula is
/// degenerate.
pub(crate) fn xu_row(sel_g: [bool; 3], sel_y: [bool; 3], y: Point, acc: Point) -> Vec<F> {
    let g = Point::generator();
    let mut w = vec![F::ZERO; 116];
    for i in 0..3 {
        w[i] = F::from_bool(sel_g[i]);
        w[3 + i] = F::from_bool(sel_y[i]);
    }
    let put = |w: &mut Vec<F>, at: usize, p: &Point| {
        w[at..at + 5].copy_from_slice(&p.x.0);
        w[at + 5..at + 10].copy_from_slice(&p.u.0);
    };
    put(&mut w, 6, &y);
    put(&mut w, 16, &acc);
    let mut p = acc;
    for i in 0..3 {
        p = p + p;
        put(&mut w, 106 - 30 * i, &p);
        if sel_g[i] {
            p += g;
        }
        put(&mut w, 96 - 30 * i, &p);
        if sel_y[i] {
            p += y;
        }
        put(&mut w, 86 - 30 * i, &p);
    }
    w
}

/// Evaluates the 90 constraints of `ECAddXuGate` on one row.
pub(crate) fn xu_eval(wires: &[F]) -> Vec<FE> {
    let wires_ext: Vec<FE> = wires
        .iter()
        .map(|w| <FE as FieldExtension<D>>::from_basefield(*w))
        .collect();
    let pi_hash = HashOut::<F>::ZERO;
    let vars = EvaluationVars::<F, D> {
        local_constants: &[],
        local_wires: &wires_ext,
        public_inputs_hash: &pi_hash,
    };
    <ECAddXuGate as Gate<F, D>>::eval_unfiltered(&ECAddXuGate, vars)
}

pub(crate) fn xu_row_ok(wires: &[F]) -> bool {
    let cs = xu_eval(wires);
    assert_eq!(cs.len(), 90);
    cs.iter().all(|c| c.is_zero())
}

fn is_square(x: Fq) -> bool {
    let e: BigUint = (Fq::order() - BigUint::one()) >> 1;
    x.is_zero() || x.exp_biguint(&e) == Fq::ONE
}

fn is_probable_prime(n: &BigUint) -> bool {
    let one = BigUint::one();
    let two = &one + &one;
    let nm1 = n - &one;
    let s = nm1.trailing_zeros().unwrap();
    let d = &nm1 >> s;
    'witness: for a in [
        2u32, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
    ] {
        let mut x = BigUint::from(a).modpow(&d, n);
        if x == one || x == nm1 {
            continue;
        }
        for _ in 1..s {
            x = x.modpow(&two, n);
            if x == nm1 {
                continue 'witness;
            }
        }
        return false;
    }
    true
}

#[test]
fn curve_parameters_are_double_odd() {
    // y² = x(x² + a·x + b) with a = 2, b = 263·z. The curve has order 2r with r odd iff b and
    // a² − 4b are non-squares.
    let b = Point::b();
    assert!(!is_square(b));
    assert!(!is_square(Fq::TWO * Fq::TWO - Fq::TWO * Fq::TWO * b));

    let n = &*GROUP_ORDER;
    assert!(is_probable_prime(n));
    assert_eq!(n.bits(), 319);
    let g = Point::generator();
    assert!(g.is_in_subgroup());
    assert!(!g.is_zero());
    assert!((n * g).is_zero());

    // The Schnorr challenge is an integer below p^5, which must fit 10 limbs of 32 bits.
    let p5 = Fq::order();
    assert!(p5 < (BigUint::one() << 320));
    // It can exceed n: the circuit and the native code both use it unreduced.
    assert!(&p5 > n);
}

/// Exhaustive check over small prime fields GF(q), curve y² = x(x² + 2x + b).
#[test]
fn toy_curves_formulas_are_complete_exactly_on_same_coset_pairs() {
    fn run(q: u64, b: u64) {
        let a = 2u64;
        let pw = |mut x: u64, mut e: u64| {
            let mut r = 1u64;
            x %= q;
            while e > 0 {
                if e & 1 == 1 {
                    r = r * x % q;
                }
                x = x * x % q;
                e >>= 1;
            }
            r
        };
        let inv = |x: u64| pw(x, q - 2);
        let sub = |x: u64, y: u64| (x + q - y % q) % q;
        let is_sq = |x: u64| x.is_multiple_of(q) || pw(x, (q - 1) / 2) == 1;
        assert!(!is_sq(b) && !is_sq(sub(a * a, 4 * b)));

        // Affine Weierstrass points; `None` is the point at infinity.
        type W = Option<(u64, u64)>;
        let mut pts: Vec<(u64, u64)> = vec![];
        for x in 0..q {
            let rhs = x * ((x * x + a * x + b) % q) % q;
            for y in 0..q {
                if y * y % q == rhs {
                    pts.push((x, y));
                }
            }
        }
        let w_add = |p: W, r: W| -> W {
            let (Some((x1, y1)), Some((x2, y2))) = (p, r) else {
                return p.or(r);
            };
            if x1 == x2 && (y1 + y2) % q == 0 {
                return None;
            }
            let l = if p == r {
                (3 * x1 * x1 + 2 * a * x1 + b) % q * inv(2 * y1 % q) % q
            } else {
                sub(y2, y1) * inv(sub(x2, x1)) % q
            };
            let x3 = sub(sub(sub(l * l % q, a), x1), x2);
            let y3 = sub(l * sub(x1, x3) % q, y1);
            Some((x3, y3))
        };
        let n_pt: W = Some((0, 0));
        let xu = |p: (u64, u64)| -> (u64, u64) {
            if p.1 == 0 {
                (0, 0)
            } else {
                (p.0, p.0 * inv(p.1) % q)
            }
        };
        let in_g = |p: (u64, u64)| p == (0, 0) || !is_sq(p.0);
        let homog = |x1: u64, u1: u64, x2: u64, u2: u64| -> [u64; 4] {
            let t1 = x1 * x2 % q;
            let t3 = u1 * u2 % q;
            let t5 = (x1 + x2) % q;
            let t6 = (u1 + u2) % q;
            let t7 = (t1 + b) % q;
            let t9 = t3 * ((2 * b * t5 + a * t7) % q) % q;
            let t10 = (1 + a * t3) % q * ((t5 + t7) % q) % q;
            [
                b * sub(t10, t7) % q,
                sub(t7, t9),
                t6 * sub(b, t1) % q,
                (t7 + t9) % q,
            ]
        };

        // The on-curve equation of `check_point_on_curve` has exactly the affine points as
        // solutions (N as (0,0)).
        let mut sols = vec![];
        for x in 0..q {
            for u in 0..q {
                if x == u * u % q * ((x * (x + a) + b) % q) % q {
                    sols.push((x, u));
                }
            }
        }
        let mut expected: Vec<_> = pts.iter().map(|p| xu(*p)).collect();
        expected.sort();
        sols.sort();
        assert_eq!(sols, expected, "q={q} b={b}");

        // Subgroup elements have distinct u coordinates.
        let mut us: Vec<_> = pts.iter().filter(|p| in_g(**p)).map(|p| xu(*p).1).collect();
        let n_g = us.len();
        us.sort();
        us.dedup();
        assert_eq!(us.len(), n_g);
        assert_eq!(2 * n_g, pts.len() + 1, "G has index 2");

        for &p in &pts {
            // Doubling any curve point: no zero denominator, result in G.
            let (x, u) = xu(p);
            let [xx, z, uu, t] = homog(x, u, x, u);
            assert!(z != 0 && t != 0);
            let dbl = w_add(w_add(Some(p), Some(p)), n_pt).unwrap();
            assert_eq!(xu(dbl), (xx * inv(z) % q, uu * inv(t) % q));
            assert!(in_g(dbl));

            for &r in &pts {
                let (x1, u1) = xu(p);
                let (x2, u2) = xu(r);
                let [xx, z, uu, t] = homog(x1, u1, x2, u2);
                let truth = w_add(w_add(Some(p), Some(r)), n_pt);
                if z != 0 && t != 0 {
                    // The formula is P + R + N.
                    assert_eq!(xu(truth.unwrap()), (xx * inv(z) % q, uu * inv(t) % q));
                    continue;
                }
                // A zero denominator only happens across cosets, in exactly two shapes.
                assert!(
                    in_g(p) != in_g(r),
                    "q={q} b={b}: incomplete on a same-coset pair"
                );
                let p_plus_n = w_add(Some(p), n_pt);
                let n_minus_p = w_add(Some((p.0, (q - p.1) % q)), n_pt);
                if Some(r) == p_plus_n {
                    // u3 is unconstrained by `u3·T = U`.
                    assert!(t == 0 && uu == 0 && z != 0);
                } else {
                    // P + R + N is the point at infinity: `x3·Z = X` has no solution.
                    assert_eq!(Some(r), n_minus_p);
                    assert!(truth.is_none());
                    assert!(z == 0 && xx != 0 && t != 0);
                }
            }
        }
    }

    let mut curves = 0;
    for q in [43u64, 59, 67, 83, 103, 127, 131] {
        let pw = |mut x: u64, mut e: u64| {
            let mut r = 1u64;
            while e > 0 {
                if e & 1 == 1 {
                    r = r * x % q;
                }
                x = x * x % q;
                e >>= 1;
            }
            r
        };
        let is_sq = |x: u64| x.is_multiple_of(q) || pw(x % q, (q - 1) / 2) == 1;
        for b in 2..q {
            if !is_sq(b) && !is_sq((4 + 4 * q * q - 4 * b) % q) {
                run(q, b);
                curves += 1;
            }
        }
    }
    assert!(curves > 100, "only {curves} curves checked");
}

/// Affine Weierstrass arithmetic on y² = x³ + 2x² + b·x over GF(p^5), `None` = infinity.
type W = Option<(Fq, Fq)>;

fn w_add(p: W, r: W) -> W {
    let (Some((x1, y1)), Some((x2, y2))) = (p, r) else {
        return p.or(r);
    };
    if x1 == x2 && (y1 + y2).is_zero() {
        return None;
    }
    let three = Fq::from_canonical_u64(3);
    let four = Fq::from_canonical_u64(4);
    let l = if x1 == x2 {
        (three * x1 * x1 + four * x1 + Point::b()) / (Fq::TWO * y1)
    } else {
        (y2 - y1) / (x2 - x1)
    };
    let x3 = l * l - Fq::TWO - x1 - x2;
    let y3 = l * (x1 - x3) - y1;
    Some((x3, y3))
}

fn to_w(p: Point) -> W {
    if p.u.is_zero() {
        assert!(p.x.is_zero());
        Some((Fq::ZERO, Fq::ZERO))
    } else {
        Some((p.x, p.x / p.u))
    }
}

fn from_w(w: W) -> Point {
    let (x, y) = w.expect("point at infinity has no (x, u) form");
    if y.is_zero() {
        identity()
    } else {
        Point { x, u: x / y }
    }
}

#[test]
fn real_curve_formula_matches_independent_weierstrass_addition() {
    let n_w: W = Some((Fq::ZERO, Fq::ZERO));
    for _ in 0..20 {
        let p = rand_subgroup_point();
        let r = rand_subgroup_point();
        // All four coset combinations. `plus_n` leaves the subgroup but stays on the curve.
        for (p, r) in [
            (p, r),
            (plus_n(p), r),
            (p, plus_n(r)),
            (plus_n(p), plus_n(r)),
        ] {
            assert!(p.is_on_curve() && r.is_on_curve());
            let expected = from_w(w_add(w_add(to_w(p), to_w(r)), n_w));
            assert_eq!(p + r, expected);
            let [x, z, u, t] = homog(p.x, p.u, r.x, r.u);
            assert_eq!(Point { x: x / z, u: u / t }, expected);
            // Same coset in, subgroup out; mixed cosets in, other coset out.
            assert_eq!(
                expected.is_in_subgroup(),
                p.is_in_subgroup() == r.is_in_subgroup()
            );
        }

        // Doubling any curve point lands in the subgroup (this is `check_point_in_subgroup`).
        for s in [p, plus_n(p)] {
            let [x, z, u, t] = homog(s.x, s.u, s.x, s.u);
            assert!(!z.is_zero() && !t.is_zero());
            assert!(Point { x: x / z, u: u / t }.is_in_subgroup());
        }

        // The two exceptional shapes, both across cosets.
        let [_, z, u, t] = homog(p.x, p.u, plus_n(p).x, plus_n(p).u);
        assert!(t.is_zero() && u.is_zero() && !z.is_zero());
        let n_minus_p = plus_n(p.inverse());
        let [x, z, _, t] = homog(p.x, p.u, n_minus_p.x, n_minus_p.u);
        assert!(z.is_zero() && !x.is_zero() && !t.is_zero());
    }

    // Edge cases inside the subgroup: identity operands, P + P, P + (−P).
    let p = rand_subgroup_point();
    let id = identity();
    for (a, b) in [(id, id), (id, p), (p, id), (p, p), (p, p.inverse())] {
        let [_, z, _, t] = homog(a.x, a.u, b.x, b.u);
        assert!(!z.is_zero() && !t.is_zero());
        assert_eq!(a + b, from_w(w_add(w_add(to_w(a), to_w(b)), n_w)));
    }
    assert!((p + p.inverse()).is_zero());
}

#[test]
fn xu_gate_row_is_determined_for_subgroup_inputs() {
    let g = Point::generator();
    let mut rng = OsRng;
    let special = [identity(), g, g.inverse(), g + g];
    for round in 0..40 {
        let (y, acc) = if round < 16 {
            (special[round % 4], special[round / 4])
        } else {
            (rand_subgroup_point(), rand_subgroup_point())
        };
        let sel_g: [bool; 3] = array::from_fn(|_| rng.gen());
        let sel_y: [bool; 3] = array::from_fn(|_| rng.gen());
        let row = xu_row(sel_g, sel_y, y, acc);
        assert!(xu_row_ok(&row));

        // The gate's result is the native double-and-add.
        let mut expected = acc;
        for i in 0..3 {
            expected = expected + expected;
            if sel_g[i] {
                expected += g;
            }
            if sel_y[i] {
                expected += y;
            }
        }
        assert_eq!(&row[26..31], &expected.x.0);
        assert_eq!(&row[31..36], &expected.u.0);

        // Every step's denominators are invertible, selected or not. With `x3·Z = …` and
        // `u3·T = …` this makes each output coordinate unique.
        let pt = |at: usize| Point {
            x: QuinticExtension(array::from_fn(|k| row[at + k])),
            u: QuinticExtension(array::from_fn(|k| row[at + 5 + k])),
        };
        for i in 0..3 {
            let before = if i == 0 { pt(16) } else { pt(116 - 30 * i) };
            let doubled = pt(106 - 30 * i);
            let after_g = pt(96 - 30 * i);
            for (a, b) in [(before, before), (doubled, g), (after_g, y)] {
                let [_, z, _, t] = homog(a.x, a.u, b.x, b.u);
                assert!(!z.is_zero() && !t.is_zero());
            }
        }

        // Changing any single output wire breaks the row.
        for wire in 26..116 {
            let mut bad = row.clone();
            bad[wire] += F::ONE;
            assert!(!xu_row_ok(&bad), "wire {wire} is not constrained");
        }
        // (Input wires are bound by copy constraints, not by the gate: e.g. the `y` wires are
        // free in the gate when no `y` selector is set, and a selector is free when it would
        // add the identity.)
    }
}

#[test]
fn circuit_linear_combination_matches_native_on_edge_cases() -> anyhow::Result<()> {
    let n = GROUP_ORDER.clone();
    let one = BigUint::one();
    let max = (BigUint::one() << 320) - BigUint::one();
    let g = Point::generator();
    let p = rand_subgroup_point();
    let r = |_: ()| OsRng.gen_biguint_below(&max);

    let cases: Vec<(BigUint, BigUint, Point)> = vec![
        (r(()), r(()), p),
        (BigUint::zero(), BigUint::zero(), p),
        (n.clone(), BigUint::zero(), p),
        (BigUint::zero(), n.clone(), p),
        (max.clone(), max.clone(), p),
        // P + P inside the gate: the accumulator is G when G is added as `y`.
        (one.clone(), one.clone(), g),
        // P + (−P): the accumulator is G when −G is added.
        (one.clone(), one.clone(), g.inverse()),
        (&n - &one, one.clone(), g),
        (one.clone(), &n - &one, g),
        // Identity as the point.
        (r(()), r(()), identity()),
        (BigUint::zero(), r(()), identity()),
        // Scalars above the group order behave as their reduction.
        (&n + 5u32, &n + 7u32, p),
    ];

    let config = CircuitConfig::standard_recursion_config();
    let mut builder = CircuitBuilder::new(config);
    let mut pw = PartialWitness::<F>::new();
    for (a, b, pt) in &cases {
        let a_t = builder.add_virtual_biguint320_target();
        let b_t = builder.add_virtual_biguint320_target();
        let p_t = builder.add_virtual_point_target();
        let out = builder.linear_combination_point_gen(&a_t.bits, &b_t.bits, &p_t);
        let expected = a * g + b * *pt;
        assert_eq!(expected, &(a % &n) * g + &(b % &n) * *pt);
        // Constants: the proof only exists if the gate's output equals the native result.
        for i in 0..5 {
            let cx = builder.constant(expected.x.0[i]);
            let cu = builder.constant(expected.u.0[i]);
            builder.connect(out.x.components[i], cx);
            builder.connect(out.u.components[i], cu);
        }
        pw.set_biguint320_target(&a_t, a)?;
        pw.set_biguint320_target(&b_t, b)?;
        pw.set_point_target(&p_t, pt)?;
    }
    let data = builder.build::<C>();
    let proof = data.prove(pw)?;
    data.verify(proof)
}

#[test]
fn circuit_hash_to_biguint_matches_native_on_edge_cases() -> anyhow::Result<()> {
    let p = GoldilocksField::ORDER;
    let hi = 0xFFFF_FFFFu64;
    let cases: Vec<[u64; 5]> = vec![
        [0; 5],
        [p - 1; 5],
        [1, 0, 0, 0, 0],
        [0, 0, 0, 0, 1],
        [0, 0, 0, 0, p - 1],
        [p - 1, 0, 0, 0, 0],
        [hi, hi << 32, 1 << 32, (hi - 1) << 32 | hi, p - 2],
        [p - 1, 0, p - 1, 0, p - 1],
        [0, p - 1, 0, p - 1, 0],
        array::from_fn(|_| F::rand().0 % p),
    ];
    let config = CircuitConfig::standard_recursion_config();
    let mut builder = CircuitBuilder::new(config);
    for case in &cases {
        let mut expected = BigUint::zero();
        for v in case.iter().rev() {
            expected = expected * p + *v;
        }
        let targets: [Target; 5] =
            array::from_fn(|i| builder.constant(F::from_canonical_u64(case[i])));
        let got = builder.field_elements_to_biguint(&targets);
        let want = builder.constant_biguint320(&expected);
        builder.connect_biguint320(&got, &want);
        // The bits used as scalar-multiplication selectors are the bits of the same limbs.
        for (i, bit) in got.bits.iter().enumerate() {
            let c = builder.constant_bool(expected.bit(i as u64));
            builder.connect(bit.target, c.target);
        }
    }
    let data = builder.build::<C>();
    let proof = data.prove(PartialWitness::<F>::new())?;
    data.verify(proof)
}
