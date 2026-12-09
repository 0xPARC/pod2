//! # Evidence (not a finding): what the recursion gadget pins, and what it leaves open
//!
//! Area: recursion boundary (`RecursiveCircuit::build_targets`,
//! `src/backends/plonky2/recursion/circuit.rs` L234-285, and plonky2's `verify_proof`).
//!
//! The MainPod verifies each input proof with
//! - the **common data as a circuit constant** (degree, gate set, selectors, number of public
//!   inputs, FRI parameters), and
//! - the **verifier-only data as a witness** (`circuit_digest`, `constants_sigmas_cap`),
//!
//! and identifies the input circuit by `hash(circuit_digest ‖ constants_sigmas_cap)`. plonky2's
//! `circuit_digest` doesn't commit to the common data (only to the cap, the domain separator
//! and the degree bits), so the questions are: is the pair (constant common data, vd hash)
//! enough to pin a circuit, and are the public inputs of the input proof bound?
//!
//! The tests use two small circuits `A` and `B` with identical common data and an outer
//! circuit that does what `build_targets` does for one slot. They pass while this holds:
//!
//! 1. any circuit with the right common data is accepted (that is what an intro pod is), but
//!    under its own vd hash;
//! 2. a proof of `B` is never accepted under `A`'s vd hash: neither with `A`'s verifier data,
//!    nor with `A`'s digest and `B`'s cap (the H5 relabelling: accepted, but the hash differs),
//!    nor with `B`'s digest and `A`'s cap;
//! 3. the public inputs the outer circuit sees are the ones the inner proof was made for.
//!
//! So for `is_main = 1` (vd hash in the vd set) and for an intro circuit referenced by its vd
//! hash in a predicate, the verified circuit is the intended one; H5 stays informational.
//!
//! ```text
//! cargo test --release --features mock --lib audit4::evidence_recursion_verifier_data -- --test-threads=2
//! ```

use std::panic::{catch_unwind, AssertUnwindSafe};

use plonky2::{
    field::types::Field,
    hash::hash_types::{HashOut, HashOutTarget},
    iop::{
        target::Target,
        witness::{PartialWitness, WitnessWrite},
    },
    plonk::{
        circuit_builder::CircuitBuilder,
        circuit_data::{
            CircuitConfig, CircuitData, VerifierCircuitTarget, VerifierOnlyCircuitData,
        },
        proof::{ProofWithPublicInputs, ProofWithPublicInputsTarget},
    },
};

use crate::{
    backends::plonky2::{
        basetypes::{C, D},
        recursion::circuit::{hash_verifier_data, hash_verifier_data_gadget},
    },
    middleware::F,
};

type Proof = ProofWithPublicInputs<F, C, D>;
type VerifierOnly = VerifierOnlyCircuitData<C, D>;

/// Inner circuit with one public input `y`: `A` proves `y = x * x`, `B` proves
/// `y = x * x + x`. What matters is only that they are different circuits with the same common
/// data.
fn inner(is_a: bool) -> (CircuitData<F, C, D>, Target) {
    let mut builder = CircuitBuilder::<F, D>::new(CircuitConfig::standard_recursion_config());
    let x = builder.add_virtual_target();
    let y = if is_a {
        builder.mul(x, x)
    } else {
        builder.mul_add(x, x, x)
    };
    builder.register_public_input(y);
    (builder.build::<C>(), x)
}

fn prove_inner(data: &CircuitData<F, C, D>, x_target: Target, x: u64) -> Proof {
    let mut pw = PartialWitness::new();
    pw.set_target(x_target, F::from_canonical_u64(x)).unwrap();
    let proof = data.prove(pw).expect("inner proof");
    data.verify(proof.clone()).expect("inner proof verifies");
    proof
}

/// One input slot of the recursive circuit: constant common data, witness verifier data, and
/// the verifier-data hash and inner public inputs exposed.
struct Outer {
    data: CircuitData<F, C, D>,
    proof: ProofWithPublicInputsTarget<D>,
    vd: VerifierCircuitTarget,
}

impl Outer {
    fn new(inner: &CircuitData<F, C, D>) -> Self {
        let mut builder = CircuitBuilder::<F, D>::new(CircuitConfig::standard_recursion_config());
        let vd = builder.add_virtual_verifier_data(builder.config.fri_config.cap_height);
        let proof = builder.add_virtual_proof_with_pis(&inner.common);
        builder.verify_proof::<C>(&proof, &vd, &inner.common);
        let vd_hash: HashOutTarget = hash_verifier_data_gadget(&mut builder, &vd);
        builder.register_public_inputs(&vd_hash.elements);
        builder.register_public_inputs(&proof.public_inputs);
        Self {
            data: builder.build::<C>(),
            proof,
            vd,
        }
    }

    /// Returns (vd hash, inner public input) as the outer circuit outputs them, or an error if
    /// the slot rejects.
    fn run(&self, proof: &Proof, vd: &VerifierOnly) -> Result<(HashOut<F>, F), String> {
        let mut pw = PartialWitness::new();
        pw.set_proof_with_pis_target(&self.proof, proof).unwrap();
        pw.set_verifier_data_target(&self.vd, vd).unwrap();
        let outer_proof = catch_unwind(AssertUnwindSafe(|| self.data.prove(pw)))
            .map_err(|_| "prover panicked".to_string())?
            .map_err(|e| format!("prove: {e}"))?;
        self.data
            .verify(outer_proof.clone())
            .map_err(|e| format!("verify: {e}"))?;
        let pis = &outer_proof.public_inputs;
        Ok((HashOut::from_vec(pis[..4].to_vec()), pis[4]))
    }
}

#[test]
fn vd_hash_and_constant_common_data_pin_the_circuit() {
    let (a, a_x) = inner(true);
    let (mut b, b_x) = inner(false);
    // Same common data: `B` is a valid "intro pod" for a verifier built for `A`.
    assert_eq!(a.common, b.common);
    assert_ne!(
        a.verifier_only.constants_sigmas_cap,
        b.verifier_only.constants_sigmas_cap
    );
    let vd_a = a.verifier_only.clone();
    let vd_b = b.verifier_only.clone();
    let hash_a = hash_verifier_data(&vd_a);
    let hash_b = hash_verifier_data(&vd_b);
    assert_ne!(hash_a, hash_b);

    let outer = Outer::new(&a);
    let proof_a = prove_inner(&a, a_x, 7);
    let proof_b = prove_inner(&b, b_x, 7);
    let y_a = F::from_canonical_u64(49);
    let y_b = F::from_canonical_u64(56);

    // 1. Both circuits are accepted, each under its own vd hash.
    assert_eq!(outer.run(&proof_a, &vd_a), Ok((hash_a, y_a)));
    assert_eq!(outer.run(&proof_b, &vd_b), Ok((hash_b, y_b)));

    // 2. A proof of B is not accepted with A's verifier data, nor with half of it.
    assert!(outer.run(&proof_b, &vd_a).is_err());
    let digest_a_cap_b = VerifierOnly {
        circuit_digest: vd_a.circuit_digest,
        constants_sigmas_cap: vd_b.constants_sigmas_cap.clone(),
    };
    let digest_b_cap_a = VerifierOnly {
        circuit_digest: vd_b.circuit_digest,
        constants_sigmas_cap: vd_a.constants_sigmas_cap.clone(),
    };
    assert!(outer.run(&proof_b, &digest_a_cap_b).is_err());
    assert!(outer.run(&proof_b, &digest_b_cap_a).is_err());
    assert!(outer.run(&proof_a, &digest_b_cap_a).is_err());

    // H5 (known): B re-proved with A's digest is accepted, but its vd hash is still not A's.
    b.prover_only.circuit_digest = vd_a.circuit_digest;
    b.verifier_only.circuit_digest = vd_a.circuit_digest;
    let proof_b_relabelled = prove_inner(&b, b_x, 7);
    let (hash_relabelled, y) = outer
        .run(&proof_b_relabelled, &digest_a_cap_b)
        .expect("known: H5");
    assert_eq!(y, y_b);
    assert_eq!(hash_relabelled, hash_verifier_data(&digest_a_cap_b));
    assert_ne!(hash_relabelled, hash_a);
    assert_ne!(hash_relabelled, hash_b);
    // ...and it still isn't accepted as A.
    assert!(outer.run(&proof_b_relabelled, &vd_a).is_err());

    // 3. The public inputs are bound: A's proof with another `y` is rejected.
    let mut tampered = proof_a.clone();
    tampered.public_inputs[0] = F::from_canonical_u64(50);
    assert!(outer.run(&tampered, &vd_a).is_err());
}
