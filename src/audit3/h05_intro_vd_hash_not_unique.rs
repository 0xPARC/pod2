//! # Finding H5 (Info): an intro circuit's `vd_hash` is not unique; any prover can relabel it
//!
//! ## Where
//!
//! `RecursiveCircuit::build_targets` (`src/backends/plonky2/recursion/circuit.rs` ~L240-275)
//! computes `verifier_data_hash = hash(circuit_digest, constants_sigmas_cap)` from the verifier
//! data targets passed to `verify_proof`. Both are witnesses. plonky2 uses `circuit_digest` only
//! as a Fiat-Shamir seed (`challenger.observe_hash`, `get_challenges.rs` L49 / L292); nothing
//! checks that it is the digest of `constants_sigmas_cap` and the common data. The code comment
//! there acknowledges this.
//!
//! For an intro pod (`is_main = 0`) the MainPod then labels its statements
//! `Intro(verifier_data_hash)` (`normalize_statement_circuit`).
//!
//! ## Impact
//!
//! A prover who has a proof for intro circuit `C` can re-prove the same witness with any digest
//! `d'` and get a valid proof for the verifier data `(cap_C, d')`. Its statements then appear as
//! `Intro(hash(d', cap_C))`, a label that differs from the canonical `Intro(vd_C)`. So:
//! - **no impersonation:** reaching a specific label `X = hash(d_X, cap_X)` still needs
//!   `cap = cap_X`, the same circuit (or a Poseidon collision). Allow-listing by vd hash, which
//!   is what custom predicate templates do, stays sound;
//! - **deny-listing or uniqueness by vd hash is unsound:** one circuit has unboundedly many
//!   labels.
//! - For `is_main = 1` the label must be in the vd set, so only the canonical digest works.
//!
//! **Digital Objects:** not affected; DO's templates reference intro predicates by their
//! canonical vd hash (allow-list). The pinned `331a1145` has the same code.
//!
//! ## Suggested fix
//!
//! None needed for soundness. Document that intro vd hashes are only meaningful as positive
//! identifiers, or identify an intro circuit by `constants_sigmas_cap` (plus the fixed common
//! data) only.

use plonky2::{
    field::types::Field,
    hash::hash_types::HashOut,
    iop::witness::{PartialWitness, WitnessWrite},
    plonk::{circuit_builder::CircuitBuilder, circuit_data::CircuitConfig},
};

use crate::{
    backends::plonky2::{
        basetypes::{C, D},
        recursion::circuit::hash_verifier_data,
    },
    middleware::F,
};

/// PoC: the same circuit proves and verifies under a forged `circuit_digest`, which yields a
/// different `verifier_data_hash`.
#[test]
fn poc_intro_vd_hash_relabel_with_fake_digest() {
    let mut builder = CircuitBuilder::<F, D>::new(CircuitConfig::standard_recursion_config());
    let x = builder.add_virtual_target();
    let y = builder.square(x);
    builder.register_public_input(y);
    let mut data = builder.build::<C>();
    let canonical_vd_hash = hash_verifier_data(&data.verifier_only);

    let fake_digest = HashOut {
        elements: [
            F::from_canonical_u64(1),
            F::from_canonical_u64(2),
            F::from_canonical_u64(3),
            F::from_canonical_u64(4),
        ],
    };
    assert_ne!(fake_digest, data.verifier_only.circuit_digest);
    data.prover_only.circuit_digest = fake_digest;
    data.verifier_only.circuit_digest = fake_digest;

    let mut pw = PartialWitness::new();
    pw.set_target(x, F::from_canonical_u64(7)).unwrap();
    let proof = data.prove(pw).expect("prove with fake digest");
    // Same constraints (same constants_sigmas_cap), forged digest: verifies.
    data.verify(proof).expect("verifies under the forged verifier data");

    let relabelled_vd_hash = hash_verifier_data(&data.verifier_only);
    assert_ne!(canonical_vd_hash, relabelled_vd_hash);
}
