//! # Finding sweep-1 (Info, latent): `ECAddXuGate` leaves its output free when a denominator is 0
//!
//! ## Where
//!
//! - `ECAddXuGate::eval_unfiltered` / `eval_unfiltered_circuit`
//!   (`src/backends/plonky2/primitives/ec/gates/curve.rs` ~L483-568): every one of the nine
//!   sub-steps is constrained in "cross-multiplied" form,
//!   `x3 * z = sel * x + (1 - sel) * x1 * z` and `u3 * t = sel * u + (1 - sel) * u1 * t`,
//!   where `[x, z, u, t] = add_homog(acc, addend)` is computed **whether or not** the selector
//!   bit is set.
//! - `CircuitBuilderSignature::linear_combination_point_gen`
//!   (`src/backends/plonky2/primitives/ec/curve.rs` ~L580-635): takes any `PointTarget` as `p`,
//!   doesn't assert `p.checked_in_subgroup` (`add_point` does assert `checked_on_curve`), and
//!   marks its result `checked_on_curve: true`.
//!
//! Every other division in the code base (`nnf_div`, `add_point`) forces the denominator to be
//! invertible with an inverse witness. This gate doesn't, and there are two ways to hit a zero:
//!
//! - `addend = (b / acc.x, acc.u)`: the sum is the point at infinity, `z = 0`, and the first
//!   equation reads `0 = sel * x`, which holds for **any** `x3` when `sel = 0`;
//! - `addend = (b / acc.x, -acc.u)`: the formula for `u` degenerates to `0 / 0` (`u = t = 0`), and
//!   the second equation reads `0 = 0` for **any** `u3`, whatever the selector is.
//!
//! Both addends are on the curve and never in the prime-order subgroup when `acc` is.
//!
//! ## Impact
//!
//! None today: both callers pass a subgroup point (`constant_point(-G)` for `PublicKeyOf`, and a
//! `pk` built with `add_virtual_point_target`, which runs `check_point_in_subgroup`, for
//! `SignedBy`). The accumulator starts at the identity, and the ecGFp5 addition law is complete
//! on the subgroup (`z != 0`, `t != 0`), so by induction no sub-step can hit a zero denominator.
//! `evidence_sweep_ec_formulas` checks the facts this relies on.
//!
//! It is a latent hazard: the gadget's soundness silently depends on a precondition that it
//! neither checks nor documents. With an on-curve, non-subgroup `p` (which
//! `add_virtual_point_target_unsafe` + `check_point_on_curve` would give), a prover can make a
//! coordinate of the result anything, as the PoCs show: `1*G + 0*p` "equals" a point with an
//! arbitrary `x`, and `1*G + 1*p` a point with an arbitrary `u`. Everything computed after the
//! free sub-step runs on garbage.
//!
//! **Digital Objects:** not affected. Same code at the pinned `331a1145`.
//!
//! ## Suggested fix
//!
//! In `linear_combination_point_gen`, `assert!(p.checked_in_subgroup)` (and document that the
//! gate is only sound for subgroup inputs). A constraint-level fix (inverse witnesses for `z`
//! and `t`) would cost wires and isn't needed once the precondition is enforced.

use std::array;

use num::BigUint;
use plonky2::{
    field::{
        extension::quintic::QuinticExtension, goldilocks_field::GoldilocksField, types::Field,
    },
    iop::{
        generator::{GeneratedValues, SimpleGenerator, WitnessGeneratorRef},
        target::Target,
        witness::{PartialWitness, PartitionWitness, WitnessWrite},
    },
    plonk::circuit_data::CircuitConfig,
    util::serialization::{Buffer, IoResult, Read},
};

use crate::{
    audit4::util::proves,
    backends::plonky2::{
        basetypes::{CircuitBuilder, CircuitData, CommonCircuitData, C, D},
        primitives::ec::{
            bits::CircuitBuilderBits,
            curve::{
                CircuitBuilderElliptic, CircuitBuilderSignature, Point, PointTarget,
                WitnessWriteCurve,
            },
        },
    },
    middleware::F,
};

type ECField = QuinticExtension<GoldilocksField>;

/// The other curve point with the same `u`: `(b / x, u)`. For `p` in the subgroup this is
/// `N - p` in the underlying curve group, which is on the curve but outside the subgroup.
pub(crate) fn partner(p: Point) -> Point {
    Point {
        x: Point::b() / p.x,
        u: p.u,
    }
}

/// The crate's addition formulas (`curve::add_homog`, private to the `ec` module) written with
/// plain field operations: `[x, z, u, t]` with the sum being `(x / z, u / t)`.
/// `evidence_sweep_ec_formulas` checks this copy against `Point + Point`.
pub(crate) fn add_homog(p: Point, q: Point) -> [ECField; 4] {
    let b = Point::b();
    let t1 = p.x * q.x;
    let t3 = p.u * q.u;
    let t5 = p.x + q.x;
    let t6 = p.u + q.u;
    let t7 = t1 + b;
    let t9 = t3 * (t5 * b.double() + t7.double());
    let t10 = (t3.double() + ECField::ONE) * (t5 + t7);
    let x = (t10 - t7) * b;
    let z = t7 - t9;
    let u = t6 * (b - t1);
    let t = t7 + t9;
    [x, z, u, t]
}

/// Replaces the witness generation of one `ECAddXuGate` row. Constraints are untouched.
#[derive(Clone, Debug)]
struct FixedRowGenerator {
    row: usize,
    /// Values for wires `26..116` (the gate's 90 "output" wires).
    values: Vec<F>,
}

impl SimpleGenerator<F, D> for FixedRowGenerator {
    fn id(&self) -> String {
        "FixedRowGenerator".into()
    }
    fn dependencies(&self) -> Vec<Target> {
        vec![]
    }
    fn run_once(
        &self,
        _witness: &PartitionWitness<F>,
        out: &mut GeneratedValues<F>,
    ) -> anyhow::Result<()> {
        for (i, v) in self.values.iter().enumerate() {
            out.set_target(Target::wire(self.row, 26 + i), *v)?;
        }
        Ok(())
    }
    fn serialize(&self, _: &mut Vec<u8>, _: &CommonCircuitData) -> IoResult<()> {
        unreachable!("adversarial generator, only used in this test")
    }
    fn deserialize(_: &mut Buffer, _: &CommonCircuitData) -> IoResult<Self> {
        unreachable!("adversarial generator, only used in this test")
    }
}

struct Circuit {
    data: CircuitData,
    p: PointTarget,
}

/// `r = 1*G + k*p` with `p` an unchecked point and `k` 0 or 1; `r.x` and `r.u` are the public
/// inputs.
fn build(k: u32) -> Circuit {
    let mut builder = CircuitBuilder::new(CircuitConfig::standard_recursion_config());
    let one = builder.constant_biguint320(&BigUint::from(1u32));
    let k = builder.constant_biguint320(&BigUint::from(k));
    let p = builder.add_virtual_point_target_unsafe();
    let r = builder.linear_combination_point_gen(&one.bits, &k.bits, &p);
    builder.register_public_inputs(&r.x.components);
    builder.register_public_inputs(&r.u.components);
    Circuit {
        data: builder.build::<C>(),
        p,
    }
}

/// Make the last `ECAddXuGate` row (the one that handles scalar bits 2..0) output
/// `(out_x, out_u)` from its final "+p" step, with every earlier step computed honestly.
fn forge_last_row(data: &mut CircuitData, out_x: ECField, out_u: ECField) {
    let g = Point::generator();
    let (gen_index, row) = data
        .prover_only
        .generators
        .iter()
        .enumerate()
        .filter(|(_, generator)| generator.0.id() == "ECAddXuGenerator")
        .map(|(i, generator)| {
            let mut bytes = Vec::new();
            generator.0.serialize(&mut bytes, &data.common).unwrap();
            (i, Buffer::new(&bytes).read_usize().unwrap())
        })
        .max_by_key(|(_, row)| *row)
        .expect("the circuit has ECAddXuGate rows");

    // Wire layout of the three double / +G / +p rounds, see `ECAddXuGenerator::run_once`: round
    // i writes the doubling to 106-30i.., the +G result to 96-30i.. and the +p result to
    // 86-30i.. . The accumulator enters this row as the identity (all higher scalar bits are 0).
    let mut values = vec![F::ZERO; 90];
    let mut write =
        |wire: usize, v: &ECField| values[wire - 26..wire - 26 + 5].copy_from_slice(&v.0);
    // Rounds 0 and 1, and the doubling of round 2: still the identity (all zeros).
    // Round 2, +G (selector a[0] = 1): G.
    write(36, &g.x);
    write(41, &g.u);
    // Round 2, +p: the gate's output. Must be G (selector b[0] = 0) or G + p (b[0] = 1) ...
    // unless a denominator is zero.
    write(26, &out_x);
    write(31, &out_u);

    data.prover_only.generators[gen_index] =
        WitnessGeneratorRef::new(FixedRowGenerator { row, values }.adapter());
}

fn public_point(data: &CircuitData, pw: PartialWitness<F>) -> Option<(ECField, ECField)> {
    let proof = data.prove(pw).ok()?;
    let pis = proof.public_inputs.clone();
    data.verify(proof).ok()?;
    Some((
        QuinticExtension(array::from_fn(|i| pis[i])),
        QuinticExtension(array::from_fn(|i| pis[5 + i])),
    ))
}

/// PoC 1: with `p = (b / G.x, G.u)` (on the curve, not in the subgroup) the circuit proves that
/// `1*G + 0*p` has an `x` coordinate chosen by the prover.
#[test]
fn poc_ecaddxu_output_is_free_when_denominator_is_zero() {
    let g = Point::generator();
    let s = partner(g);
    assert!(s.is_on_curve());
    assert!(!s.is_in_subgroup());
    let [_, z, _, _] = add_homog(g, s);
    assert_eq!(z, ECField::ZERO);

    // Honest witness generation: the result is G.
    let honest = build(0);
    let mut pw = PartialWitness::new();
    pw.set_point_target(&honest.p, &s).unwrap();
    assert_eq!(public_point(&honest.data, pw), Some((g.x, g.u)));

    // Forged witness: any x at all.
    let forged_x = QuinticExtension([F(1), F(2), F(3), F(4), F(5)]);
    assert_ne!(forged_x, g.x);
    let mut forged = build(0);
    forge_last_row(&mut forged.data, forged_x, g.u);
    let mut pw = PartialWitness::new();
    pw.set_point_target(&forged.p, &s).unwrap();
    assert_eq!(
        public_point(&forged.data, pw),
        Some((forged_x, g.u)),
        "the forged x coordinate verifies"
    );
}

/// PoC 2: with `p = (b / G.x, -G.u)` the circuit proves that `1*G + 1*p` has a `u` coordinate
/// chosen by the prover, although the "+p" step is selected.
#[test]
fn poc_ecaddxu_u_is_free_for_a_selected_step() {
    let g = Point::generator();
    let s = partner(g).inverse();
    assert!(s.is_on_curve());
    assert!(!s.is_in_subgroup());
    let [x, z, u, t] = add_homog(g, s);
    assert_eq!(t, ECField::ZERO);
    assert_eq!(u, ECField::ZERO);
    let x3 = x / z;

    for forged_u in [
        QuinticExtension([F(5), F(4), F(3), F(2), F(1)]),
        QuinticExtension([F(7), F(0), F(0), F(0), F(0)]),
    ] {
        let mut forged = build(1);
        forge_last_row(&mut forged.data, x3, forged_u);
        let mut pw = PartialWitness::new();
        pw.set_point_target(&forged.p, &s).unwrap();
        assert_eq!(
            public_point(&forged.data, pw),
            Some((x3, forged_u)),
            "the forged u coordinate verifies"
        );
    }
}

/// Control: forged rows are rejected when `p` is a subgroup point, which is what both
/// production callers pass. The gap needs a zero denominator, and that needs a non-subgroup `p`.
#[test]
fn control_forged_row_is_rejected_for_subgroup_point() {
    let g = Point::generator();
    let forged = QuinticExtension([F(1), F(2), F(3), F(4), F(5)]);
    for p in [g, g.double(), g.inverse(), g.double() + g] {
        assert!(p.is_in_subgroup());
        // 1*G + 0*p = G: neither coordinate can be changed.
        for (out_x, out_u) in [(forged, g.u), (g.x, forged)] {
            let mut circuit = build(0);
            forge_last_row(&mut circuit.data, out_x, out_u);
            let mut pw = PartialWitness::new();
            pw.set_point_target(&circuit.p, &p).unwrap();
            assert!(!proves(&circuit.data, pw));
        }
        // The honest values pass through the same forging path (so the control is meaningful).
        let mut circuit = build(0);
        forge_last_row(&mut circuit.data, g.x, g.u);
        let mut pw = PartialWitness::new();
        pw.set_point_target(&circuit.p, &p).unwrap();
        assert_eq!(public_point(&circuit.data, pw), Some((g.x, g.u)));
    }
    // 1*G + 1*G = 2G with a forged u is rejected too.
    let sum = g.double();
    let mut circuit = build(1);
    forge_last_row(&mut circuit.data, sum.x, forged);
    let mut pw = PartialWitness::new();
    pw.set_point_target(&circuit.p, &g).unwrap();
    assert!(!proves(&circuit.data, pw));
    let mut circuit = build(1);
    forge_last_row(&mut circuit.data, sum.x, sum.u);
    let mut pw = PartialWitness::new();
    pw.set_point_target(&circuit.p, &g).unwrap();
    assert_eq!(public_point(&circuit.data, pw), Some((sum.x, sum.u)));
}
