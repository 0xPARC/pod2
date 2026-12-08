//! # Finding H1 (Low, Digital Objects only): a payload has many byte encodings that all verify
//!
//! ## Where
//!
//! 1. plonky2 fork `60e32369`, compressed proofs:
//!    - `read_merkle_proof` (`util/serialization/mod.rs` ~L405) takes the sibling count from a
//!      `u8` in the bytes. `decompress_merkle_proofs` (`hash/path_compression.rs` ~L56) consumes
//!      only the siblings it needs and silently ignores the rest. So any Merkle proof can carry
//!      up to 255 siblings, with arbitrary extra hashes, and still verifies. (Too *few* siblings
//!      is the known panic G1.)
//!    - `read_compressed_fri_query_rounds` (~L1044) reads `num_query_rounds` stored query
//!      indices, but `CompressedFriProof::decompress` uses the Fiat-Shamir indices and ignores
//!      the stored ones except as map keys. Their order (and any extra index when the
//!      challenges repeat one) is free.
//!    - `read_field` uses `from_canonical_u64` without a range check, and Goldilocks equality is
//!      on canonical values, so an element `x < 2^32 - 1` can also be written as `x + p`.
//!      Honest proof elements are uniformly random, so this almost never applies (and in debug
//!      builds `from_canonical_u64`'s `debug_assert!` panics instead).
//! 2. Digital Objects `libs/payload/src/payload.rs`:
//!    - `Payload::from_bytes` doesn't check that the input is fully consumed: any bytes after the
//!      `created` list are ignored;
//!    - `finalized_statement` builds `Set::new` from the `nullifiers` / `created` lists, so their
//!      order (and duplicates) don't change the statement the proof is checked against.
//!
//! ## Impact
//!
//! Not a soundness issue: every variant proves the same `TxFinalized` statement, so the
//! `tx_final`, `state_root`, nullifier set and created set are exactly what the proof attests.
//! But the blob bytes are malleable, and the meaning is not fully pinned:
//! - the order of `created` decides the indices objects get in the synchronizer's global
//!   `created` array (`apply_payload`), and that order is not proven. Anyone who sees a payload
//!   (an L1 blob in the mempool, or a relayer submission) can repost a variant with permuted
//!   `created`, or with a duplicated hash (which the synchronizer then rejects as
//!   "Duplicate ... within payload"). If the copy lands first, the original is rejected as a
//!   duplicate nullifier / creation: the tx still takes effect, but under a different L1 tx
//!   hash and with different array indices, and the honest submitter's relayer job sees its
//!   blob rejected;
//! - the relayer dedups by `tx_final` and keeps the *first* submitted bytes, so the first
//!   submitter picks the encoding;
//! - anything that keys on blob bytes or on the proof bytes (caches, dedup by blob hash,
//!   client-side "is my blob on chain?" checks) can be fooled.
//!
//! ## Suggested fix
//!
//! - DO: reject trailing bytes in `Payload::from_bytes`; require `nullifiers` and `created` to
//!   be strictly sorted (this also rejects duplicates early), or derive the created indices from
//!   a canonical order instead of payload order; identify blobs by
//!   `(tx_final, nullifiers, created)` rather than by bytes.
//! - plonky2 fork: in `decompress_merkle_proofs`, return an error unless every sibling is
//!   consumed (this also fixes G1); check that the stored indices equal the challenge indices;
//!   range-check field elements in `read_field`.

use std::collections::HashSet;

use plonky2::{
    hash::hash_types::HashOut,
    plonk::proof::{CompressedProof, CompressedProofWithPublicInputs},
    util::serialization::{Buffer, Read},
};

use super::evidence_fuzz_compressed_proof::{build_wrapper, ser};
use crate::{
    backends::plonky2::basetypes::{C, D, F},
    middleware::{containers::Set, Hash, Value, EMPTY_HASH},
};

fn verifies(w: &super::evidence_fuzz_compressed_proof::Wrapper, bytes: &[u8]) -> bool {
    let mut buf = Buffer::new(bytes);
    let proof: CompressedProof<F, C, D> = buf.read_compressed_proof(&w.data.common).unwrap();
    let p = CompressedProofWithPublicInputs {
        proof,
        public_inputs: w.public_inputs.clone(),
    }
    .decompress(&w.data.verifier_only.circuit_digest, &w.data.common)
    .unwrap();
    w.data.verify(p).is_ok()
}

/// PoC (plonky2 side): add a junk sibling to one Merkle proof and permute the stored query
/// indices. The bytes differ, the proof still verifies with the same public inputs.
#[test]
fn poc_compressed_proof_is_malleable() {
    let w = build_wrapper();
    let honest = ser(&w.compressed);
    assert!(verifies(&w, &honest));

    let mut forged = w.compressed.clone();
    let qrp = &mut forged.opening_proof.query_round_proofs;
    let k = *qrp.initial_trees_proofs.keys().next().unwrap();
    qrp.initial_trees_proofs.get_mut(&k).unwrap().evals_proofs[0]
        .1
        .siblings
        .push(HashOut {
            elements: [F(0xdead), F(0xbeef), F(1), F(2)],
        });
    qrp.steps[0]
        .values_mut()
        .next()
        .unwrap()
        .merkle_proof
        .siblings
        .push(HashOut::ZERO);
    qrp.indices.reverse();
    let forged_bytes = ser(&forged);

    assert_ne!(forged_bytes, honest);
    assert!(forged_bytes.len() > honest.len());
    assert!(verifies(&w, &forged_bytes), "malleated proof no longer verifies");

    // Bytes after the proof are not consumed by the reader either.
    let mut trailing = honest.clone();
    trailing.extend_from_slice(b"anything");
    assert!(verifies(&w, &trailing));
}

/// PoC (DO statement side): the set commitments DO rebuilds from the payload lists don't depend
/// on order or duplicates, so `[a, b]`, `[b, a]` and `[a, b, a]` give the same `TxFinalized`
/// statement and the same proof verifies for all of them.
#[test]
fn poc_payload_lists_order_and_duplicates_not_bound() {
    let h = |i: u64| Hash([F(i), F(i + 1), F(i + 2), F(i + 3)]);
    // Same as `Payload::finalized_statement` in DO.
    let hashes_to_set =
        |hs: &[Hash]| Set::new(hs.iter().map(|h| Value::from(*h)).collect::<HashSet<_>>());
    let (a, b) = (h(10), h(20));
    let c1 = hashes_to_set(&[a, b]).commitment();
    let c2 = hashes_to_set(&[b, a]).commitment();
    let c3 = hashes_to_set(&[a, b, a]).commitment();
    assert_eq!(c1, c2);
    assert_eq!(c1, c3);
    // And an empty list is the empty root.
    assert_eq!(hashes_to_set(&[]).commitment(), EMPTY_HASH);
}
