//! # Finding ec-1 (Info, hardening): `ECAddXuGate` leaves an output coordinate free for a point outside the subgroup, and nothing asserts the precondition
//!
//! ## Where
//!
//! - `src/backends/plonky2/primitives/ec/gates/curve.rs`, `ECAddXuGate::eval_unfiltered`
//!   (`select_and_add_constraint`, ~L509) and `eval_unfiltered_circuit` (~L610): each step is
//!   constrained as `x3·Z = sel·X + (1−sel)·x1·Z` and `u3·T = sel·U + (1−sel)·u1·T`, where
//!   `X/Z`, `U/T` is the sum of the accumulator and the point. There is no inverse witness for
//!   `Z` or `T`.
//! - `src/backends/plonky2/primitives/ec/curve.rs`, `linear_combination_point_gen` (~L580): it
//!   takes any `PointTarget`, doesn't assert `checked_on_curve` or `checked_in_subgroup` (the
//!   sibling `add_point` and `connect_point` do assert theirs), and returns a point marked
//!   `checked_on_curve: true`.
//! - `src/backends/plonky2/primitives/ec/schnorr.rs`, `SignatureTarget::verify` (~L152): same,
//!   it accepts any `&PointTarget`.
//!
//! ## Mechanism
//!
//! The (x, u) formulas are complete on the subgroup `G`, but not on the whole curve. For a
//! curve point `P` and `Q = P + N` (`N = (0,0)`, so `Q = (b/x, −u)` is on the curve and in the
//! other coset) both `T` and `U` are zero. The `u3` constraint then reads `u3·0 = 0` **whatever
//! the selector is**, so `u3` is free even when the addition isn't selected.
//!
//! With a public key `y = t·G + N` (on the curve, not in the subgroup, `t` known to the
//! prover) this forges `SignatureTarget::verify`:
//!
//! 1. pick any `u*`, set `e = H(u* ‖ msg)`, retry until `e` is even;
//! 2. set `s = t·(1 − e) mod n`. Then just before the last "add y" step the accumulator is
//!    `s·G + e·y = t·G`, the degenerate partner of `y`;
//! 3. the last step isn't selected (`e` is even), `x3` stays, and `u3` is set to `u*`.
//!
//! The circuit then sees `R.u = u*` and `e == H(R.u ‖ msg)`.
//!
//! ## Impact
//!
//! **Not reachable in the MainPod**, on HEAD or on `331a1145`: the only callers pass
//! subgroup-checked points (`SignedByTarget::new_virtual` uses `add_virtual_point_target`, and
//! PublicKey uses a constant). `check_point_in_subgroup` is sound (see
//! `evidence_ec_curve_and_gates`), so `SignedBy` and `PublicKey` hold.
//!
//! It is a trap for the next caller: the subgroup check is what makes the gate sound, not only
//! what makes the key well-formed, and an on-curve check is not enough. The flags on
//! `PointTarget` exist to catch this, but this entry point doesn't read them. The forgeable
//! keys are ones the attacker builds, so even then the gain is limited to statements about
//! keys nobody else uses.
//!
//! ## Does it affect DO?
//!
//! No. DO doesn't use `SignedBy` or `PublicKey`, and the MainPod circuit it verifies only uses
//! the gate with subgroup points.
//!
//! ## Suggested fix
//!
//! In `linear_combination_point_gen`, `assert!(p.checked_in_subgroup)` (as `connect_point`
//! does), and set the result's `checked_on_curve` from the input instead of `true`. Document
//! on `ECAddXuGate` that it is only sound for points of the subgroup.
//!
//! ## Tests
//!
//! - [`poc_gate_row_accepts_any_u_for_non_subgroup_point`]: one gate row, all 90 constraints
//!   hold for five different values of the output `u`.
//! - [`poc_forged_signature_verifies_with_on_curve_only_public_key`]: a full proof. The
//!   verifier circuit is built with the library's `SignatureTarget::verify` on a public key
//!   that is only checked to be on the curve; the proof is accepted for a signature the native
//!   verifier rejects. The prover differs from the honest one only in one witness generator.
//! - [`control_subgroup_point_row_rejects_a_changed_u`]: the same row shape with a subgroup
//!   point is rejected.

use std::array;

use num::{BigUint, One, Zero};
use plonky2::{
    field::{
        extension::quintic::QuinticExtension,
        goldilocks_field::GoldilocksField,
        types::{Field, Field64, Sample},
    },
    gates::gate::Gate,
    hash::{
        hash_types::HashOutTarget,
        hashing::hash_n_to_m_no_pad,
        poseidon::{PoseidonHash, PoseidonPermutation},
    },
    iop::{
        ext_target::ExtensionTarget,
        generator::{GeneratedValues, SimpleGenerator, WitnessGeneratorRef},
        target::Target,
        witness::{PartialWitness, PartitionWitness, WitnessWrite},
    },
    plonk::{
        circuit_data::{CircuitConfig, CommonCircuitData},
        vars::{EvaluationTargets, EvaluationVars},
    },
    util::serialization::{Buffer, IoResult},
};

use super::evidence_ec_curve_and_gates::{
    homog, identity, plus_n, rand_subgroup_point, xu_row, xu_row_ok, Fq,
};
use crate::{
    backends::plonky2::{
        basetypes::{CircuitBuilder, CircuitData, C, D, F, FE},
        circuits::common::CircuitBuilderPod,
        primitives::ec::{
            bits::CircuitBuilderBits,
            curve::{CircuitBuilderElliptic, Point, PointTarget, WitnessWriteCurve, GROUP_ORDER},
            gates::curve::ECAddXuGate,
            schnorr::{Signature, SignatureTarget},
        },
    },
    middleware::RawValue,
};

#[test]
fn poc_gate_row_accepts_any_u_for_non_subgroup_point() {
    let g = Point::generator();
    // y = G + N: on the curve, outside the subgroup.
    let y = plus_n(g);
    assert!(y.is_on_curve() && !y.is_in_subgroup());

    // The pair (G, y) is degenerate for the u coordinate.
    let [_, z, u, t] = homog(g.x, g.u, y.x, y.u);
    assert!(t.is_zero() && u.is_zero() && !z.is_zero());

    // One row computing 0·8 → double, double, double, +G in the last round, never +y.
    // The honest result is G.
    let row = xu_row([false, false, true], [false, false, false], y, identity());
    assert!(xu_row_ok(&row));
    assert_eq!(&row[26..31], &g.x.0);
    assert_eq!(&row[31..36], &g.u.0);

    // The output u (wires 31..36, routed to the next row or to the hash) can be anything.
    for _ in 0..5 {
        let mut forged = row.clone();
        let u_star = Fq::rand();
        forged[31..36].copy_from_slice(&u_star.0);
        assert!(xu_row_ok(&forged));
        assert_ne!(&forged[31..36], &g.u.0);
    }

    // The output x is still bound.
    let mut bad = row.clone();
    bad[26] += F::ONE;
    assert!(!xu_row_ok(&bad));
}

#[test]
fn control_subgroup_point_row_rejects_a_changed_u() {
    let g = Point::generator();
    for y in [g, g.inverse(), identity(), rand_subgroup_point()] {
        let row = xu_row([false, false, true], [false, false, false], y, identity());
        assert!(xu_row_ok(&row));
        let mut forged = row.clone();
        forged[31..36].copy_from_slice(&Fq::rand().0);
        assert!(!xu_row_ok(&forged));
    }
}

/// `ECAddXuGate` with the same id, constraints and layout, so that a circuit built with it has
/// the same verifier data. Only the witness generator differs: on one chosen row it writes a
/// chosen value into the output `u` wires.
#[derive(Clone, Debug)]
struct ProverSideXuGate {
    forced_u: Option<[F; 5]>,
}

impl Gate<F, D> for ProverSideXuGate {
    fn id(&self) -> String {
        <ECAddXuGate as Gate<F, D>>::id(&ECAddXuGate)
    }
    fn serialize(&self, _dst: &mut Vec<u8>, _cd: &CommonCircuitData<F, D>) -> IoResult<()> {
        unimplemented!()
    }
    fn deserialize(_src: &mut Buffer, _cd: &CommonCircuitData<F, D>) -> IoResult<Self> {
        unimplemented!()
    }
    fn eval_unfiltered(&self, vars: EvaluationVars<F, D>) -> Vec<FE> {
        <ECAddXuGate as Gate<F, D>>::eval_unfiltered(&ECAddXuGate, vars)
    }
    fn eval_unfiltered_circuit(
        &self,
        builder: &mut CircuitBuilder,
        vars: EvaluationTargets<D>,
    ) -> Vec<ExtensionTarget<D>> {
        <ECAddXuGate as Gate<F, D>>::eval_unfiltered_circuit(&ECAddXuGate, builder, vars)
    }
    fn generators(&self, row: usize, _local_constants: &[F]) -> Vec<WitnessGeneratorRef<F, D>> {
        vec![WitnessGeneratorRef::new(
            ProverSideXuGenerator {
                row,
                forced_u: self.forced_u,
            }
            .adapter(),
        )]
    }
    fn num_wires(&self) -> usize {
        <ECAddXuGate as Gate<F, D>>::num_wires(&ECAddXuGate)
    }
    fn num_constants(&self) -> usize {
        <ECAddXuGate as Gate<F, D>>::num_constants(&ECAddXuGate)
    }
    fn degree(&self) -> usize {
        <ECAddXuGate as Gate<F, D>>::degree(&ECAddXuGate)
    }
    fn num_constraints(&self) -> usize {
        <ECAddXuGate as Gate<F, D>>::num_constraints(&ECAddXuGate)
    }
}

#[derive(Clone, Debug)]
struct ProverSideXuGenerator {
    row: usize,
    forced_u: Option<[F; 5]>,
}

impl SimpleGenerator<F, D> for ProverSideXuGenerator {
    fn id(&self) -> String {
        "ProverSideXuGenerator".to_string()
    }
    fn dependencies(&self) -> Vec<Target> {
        (0..26).map(|i| Target::wire(self.row, i)).collect()
    }
    fn run_once(
        &self,
        witness: &PartitionWitness<F>,
        out_buffer: &mut GeneratedValues<F>,
    ) -> anyhow::Result<()> {
        // Run the library's generator, then overwrite the output `u` if asked to.
        let honest = <ECAddXuGate as Gate<F, D>>::generators(&ECAddXuGate, self.row, &[]);
        let mut tmp = GeneratedValues::empty();
        assert!(honest[0].0.run(witness, &mut tmp));
        for (target, value) in tmp.target_values {
            let forced = self.forced_u.and_then(|u| {
                (0..5).find_map(|k| (target == Target::wire(self.row, 31 + k)).then_some(u[k]))
            });
            out_buffer.set_target(target, forced.unwrap_or(value))?;
        }
        Ok(())
    }
    fn serialize(&self, _dst: &mut Vec<u8>, _cd: &CommonCircuitData<F, D>) -> IoResult<()> {
        unimplemented!()
    }
    fn deserialize(_src: &mut Buffer, _cd: &CommonCircuitData<F, D>) -> IoResult<Self> {
        unimplemented!()
    }
}

struct SigCircuit {
    data: CircuitData,
    pk: PointTarget,
    msg: HashOutTarget,
    sig: SignatureTarget,
}

/// "Verify a Schnorr signature for a public key that is checked to be on the curve".
///
/// With `forced_u = None` this only calls library code. Otherwise it repeats
/// `SignatureTarget::verify` and `linear_combination_point_gen` line by line with
/// [`ProverSideXuGate`] in place of `ECAddXuGate`.
fn build_sig_circuit(forced_u: Option<[F; 5]>) -> SigCircuit {
    let config = CircuitConfig::standard_recursion_config();
    let mut builder = CircuitBuilder::new(config);

    let mut pk = builder.add_virtual_point_target_unsafe();
    builder.check_point_on_curve(&mut pk);
    let msg = builder.add_virtual_hash();
    let sig = SignatureTarget::add_virtual_target(&mut builder);

    let verified = match forced_u {
        None => sig.verify(&mut builder, msg, &pk),
        Some(_) => {
            // curve.rs: linear_combination_point_gen
            let (a, b) = (&sig.s.bits, &sig.e.bits);
            let zero = builder.identity_point();
            let zero_target = builder.zero();
            let mut ans = zero.clone();
            for x in 0..107 {
                let mut inputs = Vec::with_capacity(26);
                if x == 0 {
                    inputs.push(zero_target);
                } else {
                    inputs.push(a[320 - 3 * x].target);
                }
                inputs.push(a[319 - 3 * x].target);
                inputs.push(a[318 - 3 * x].target);
                if x == 0 {
                    inputs.push(zero_target);
                } else {
                    inputs.push(b[320 - 3 * x].target);
                }
                inputs.push(b[319 - 3 * x].target);
                inputs.push(b[318 - 3 * x].target);
                inputs.extend_from_slice(&pk.x.components);
                inputs.extend_from_slice(&pk.u.components);
                inputs.extend_from_slice(&ans.x.components);
                inputs.extend_from_slice(&ans.u.components);

                // gates/curve.rs: ECAddXuGate::apply. Only the last row is tampered with.
                let gate = ProverSideXuGate {
                    forced_u: forced_u.filter(|_| x == 106),
                };
                let row = builder.add_gate(gate, vec![]);
                for (i, &t) in inputs.iter().enumerate() {
                    builder.connect(t, Target::wire(row, i));
                }
                ans.x.components = array::from_fn(|i| Target::wire(row, 26 + i));
                ans.u.components = array::from_fn(|i| Target::wire(row, 31 + i));
            }
            // schnorr.rs: SignatureTarget::verify
            let inputs = ans
                .u
                .components
                .into_iter()
                .chain(msg.elements)
                .collect::<Vec<_>>();
            let e_hash = builder.hash_n_to_m_no_pad::<PoseidonHash>(inputs, 5);
            let e = builder.field_elements_to_biguint(&e_hash);
            builder.is_equal_slice(&sig.e.limbs, &e.limbs)
        }
    };
    builder.assert_one(verified.target);

    SigCircuit {
        data: builder.build::<C>(),
        pk,
        msg,
        sig,
    }
}

/// `e = H(u ‖ msg)` as an integer, as in `schnorr.rs`.
fn challenge(u: &Fq, msg: &RawValue) -> BigUint {
    let inputs: Vec<F> = u.0.into_iter().chain(msg.0).collect();
    let h = hash_n_to_m_no_pad::<F, PoseidonPermutation<F>>(&inputs, 5);
    let mut e = BigUint::zero();
    for v in h.iter().rev() {
        e = e * GoldilocksField::ORDER + v.0 % GoldilocksField::ORDER;
    }
    e
}

#[test]
fn poc_forged_signature_verifies_with_on_curve_only_public_key() -> anyhow::Result<()> {
    let n = &*GROUP_ORDER;
    let g = Point::generator();
    // The public key G + N: on the curve, not in the subgroup. Its subgroup part is 1·G.
    let pk = plus_n(g);
    assert!(pk.is_on_curve() && !pk.is_in_subgroup());

    let msg = RawValue(F::rand_array());

    // The verifier's circuit: library code only.
    let honest = build_sig_circuit(None);

    // Pick the value the circuit will see as R.u, until the challenge is even and the
    // double-and-add path has no other degenerate step. With a key outside the subgroup, an
    // early step can also add a point to its degenerate partner (for example the accumulator
    // is G and the next challenge bit adds pk); the witness generator then divides by zero.
    // The prover just picks another `u*` (one of the first three runs of this test hit it).
    let (u_star, forged, proof) = loop {
        let u_star: Fq = QuinticExtension(F::rand_array());
        let e = challenge(&u_star, &msg);
        if e.bit(0) {
            continue;
        }
        // s = 1 − e mod n, so that s·G + e·pk = G just before the last "add pk" step.
        let s = (BigUint::one() + n - (&e % n)) % n;
        let forged = Signature { s, e };

        // The prover's circuit: same constraints, one witness generator changed.
        let prover = build_sig_circuit(Some(u_star.0));
        assert_eq!(prover.data.verifier_only, honest.data.verifier_only);
        assert_eq!(prover.data.common, honest.data.common);

        let mut pw = PartialWitness::<F>::new();
        pw.set_point_target(&prover.pk, &pk)?;
        pw.set_hash_target(prover.msg, msg.0.into())?;
        pw.set_biguint320_target(&prover.sig.s, &forged.s)?;
        pw.set_biguint320_target(&prover.sig.e, &forged.e)?;
        let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| prover.data.prove(pw)));
        if let Ok(Ok(proof)) = res {
            break (u_star, forged, proof);
        }
    };

    // It is not a signature: the true R is G, and H(G.u ‖ msg) is not e.
    assert_ne!(u_star, g.u);
    assert!(!forged.verify(pk, msg));

    // Accepted by the verifier data of the unmodified circuit.
    honest.data.verifier_data().verify(proof)?;

    // Control: the honest prover can't prove it, its generator computes R.u = G.u.
    let mut pw = PartialWitness::<F>::new();
    pw.set_point_target(&honest.pk, &pk)?;
    pw.set_hash_target(honest.msg, msg.0.into())?;
    pw.set_biguint320_target(&honest.sig.s, &forged.s)?;
    pw.set_biguint320_target(&honest.sig.e, &forged.e)?;
    assert!(honest.data.prove(pw).is_err());
    Ok(())
}
