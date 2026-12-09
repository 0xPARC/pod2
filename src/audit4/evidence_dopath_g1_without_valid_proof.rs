//! # Evidence, known: G1 (`plonky2/src/hash/path_compression.rs:87`): still reachable, and no
//! valid proof is needed
//!
//! Not a new finding. Two facts about the known panic that the earlier write-ups left open:
//!
//! 1. **Preconditions.** The panic is in `decompress`, which runs before `verify`. All the
//!    attacker's bytes have to do is pass `get_inferred_elements`
//!    (`plonk/get_challenges.rs:224`), i.e. carry one initial-tree entry for each Fiat-Shamir
//!    query index. Those indices are a public function of the caps, the openings, the commit
//!    caps, the final polynomial, the PoW witness and the public inputs, and nothing has checked
//!    any of them yet (the PoW check is in `verify_fri_proof`). So an **all-zero** "proof" with
//!    the right 28 indices and empty sibling lists panics the verifier:
//!    [`all_zero_proof_reaches_g1`]. Cost to the attacker: one transcript evaluation.
//!
//! 2. **What "fix: decompress panic (#4)" (fork commit `109d517d`) fixed.** A different site:
//!    `initial_trees_proofs[&x_index]` (a `HashMap` index) in `get_inferred_elements`, which
//!    panicked whenever the stored indices were not the Fiat-Shamir ones. It is now the error
//!    `fri_query_index missing from initial_trees_proofs`: [`wrong_indices_are_a_clean_error`].
//!    That fix is what makes G1 need the right indices; it doesn't touch
//!    `decompress_merkle_proofs`.
//!
//! In DO: `parse_blob` -> `verify_shrunk_main_pod` -> `decompress` (`libs/payload/src/proof.rs:
//! 134`). The synchronizer calls it with no `catch_unwind` inside a spawned task whose exit
//! stops the process, and the blob is still on chain after the restart. `331a1145` and HEAD use
//! the same plonky2 rev `60e32369`.

use plonky2::{
    fri::proof::FriProof,
    plonk::proof::{Proof, ProofWithPublicInputs},
    util::serialization::{Buffer, Read},
};

use super::{
    dopath_harness::{build_tiny, demo_pis, run, Outcome, Part, Raw, Target},
    evidence_dopath_fuzz_compressed_proof::G1_SITE,
};
use crate::backends::plonky2::basetypes::{C, D, F};

/// The honest proof's *shape* (list lengths, all determined by the public circuit data) with
/// every value set to zero.
fn zeroed(t: &Target) -> Raw {
    let mut raw = Raw::from_proof(
        &t.proofs[0].compressed,
        &t.data.common.fri_params.reduction_arity_bits,
    );
    for loc in raw.locs() {
        *raw.at(&loc) = 0;
    }
    raw
}

/// The Fiat-Shamir query indices of the proof fields in `raw` for `public_inputs`, computed
/// with plonky2's public API only.
fn fs_indices(t: &Target, raw: &Raw, public_inputs: &[F]) -> Vec<u32> {
    let cp = Buffer::new(&raw.bytes())
        .read_compressed_proof::<F, C, D>(&t.data.common)
        .unwrap();
    let p = ProofWithPublicInputs::<F, C, D> {
        proof: Proof {
            wires_cap: cp.wires_cap,
            plonk_zs_partial_products_cap: cp.plonk_zs_partial_products_cap,
            quotient_polys_cap: cp.quotient_polys_cap,
            openings: cp.openings,
            opening_proof: FriProof {
                commit_phase_merkle_caps: cp.opening_proof.commit_phase_merkle_caps,
                query_round_proofs: vec![],
                final_poly: cp.opening_proof.final_poly,
                pow_witness: cp.opening_proof.pow_witness,
            },
        },
        public_inputs: public_inputs.to_vec(),
    };
    p.get_challenges(
        p.get_public_inputs_hash(),
        &t.data.verifier_only.circuit_digest,
        &t.data.common,
    )
    .unwrap()
    .fri_challenges
    .fri_query_indices
    .into_iter()
    .map(|i| i as u32)
    .collect()
}

/// Re-keys the query entries of `raw` to `indices`, each with an empty sibling list.
fn set_queries(raw: &mut Raw, indices: Vec<u32>) {
    let strip = |parts: &[Part]| {
        let mut parts = parts.to_vec();
        parts.iter_mut().for_each(|p| p.siblings.clear());
        parts
    };
    let init = strip(raw.initial.values().next().unwrap());
    raw.initial = indices.iter().map(|i| (*i, init.clone())).collect();
    let mut shifted = indices.clone();
    for (step, arity_bits) in raw.steps.iter_mut().zip(&raw.arity_bits) {
        let entry = strip(step.values().next().unwrap());
        shifted.iter_mut().for_each(|i| *i >>= arity_bits);
        *step = shifted.iter().map(|i| (*i, entry.clone())).collect();
    }
    raw.indices = indices;
}

#[test]
fn all_zero_proof_reaches_g1() {
    // Degree 2^7, one FRI reduction step. The honest proof is only used for its lengths.
    let t = build_tiny("tiny1", 100, &[demo_pis(1)]);
    // The verifier's public inputs: whatever the payload fields give. Any value works.
    let public_inputs = demo_pis(77).to_vec();
    let mut raw = zeroed(&t);
    let indices = fs_indices(&t, &raw, &public_inputs);
    assert_eq!(indices.len(), 28);
    set_queries(&mut raw, indices);
    assert!(raw.caps.iter().flatten().flatten().all(|x| *x == 0) && raw.pow == 0);

    let outcome = run(&t, &raw.bytes(), &public_inputs, &t.proofs[0]);
    match outcome {
        Outcome::Panic(at) => assert!(at.starts_with(G1_SITE), "{at}"),
        other => panic!("G1 is fixed or unreachable now: {other:?}"),
    }
}

#[test]
fn wrong_indices_are_a_clean_error() {
    let t = build_tiny("tiny1", 100, &[demo_pis(1)]);
    let public_inputs = demo_pis(77).to_vec();
    let mut raw = zeroed(&t);
    let mut indices = fs_indices(&t, &raw, &public_inputs);
    // One stored index that is not a Fiat-Shamir index: the pre-#4 panic site.
    let lde = 1u32 << t.data.common.fri_params.lde_bits();
    let absent = (0..lde).find(|i| !indices.contains(i)).unwrap();
    let victim = indices[0];
    indices
        .iter_mut()
        .filter(|i| **i == victim)
        .for_each(|i| *i = absent);
    set_queries(&mut raw, indices);
    assert_eq!(
        run(&t, &raw.bytes(), &public_inputs, &t.proofs[0]),
        Outcome::DecompressErr("fri_query_index missing from initial_trees_proofs".into())
    );
}
