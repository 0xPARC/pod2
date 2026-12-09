//! # Finding dopath-1 (Low): `parse_blob` builds two attacker-shaped Merkle trees before it verifies anything
//!
//! ## Invariant
//!
//! No invariant of `pod2.md` is broken: nothing false is accepted. This is a resource
//! (liveness) issue on the path that `Scenarios.md` scenario 5 is about ("A user sends a
//! malicious blob that makes the synchronizer panic"): here the blob or request doesn't crash
//! the service, it makes it work ~16x harder than an honest one before any check.
//!
//! ## Where
//!
//! - DO `libs/payload/src/proof.rs:157` (`parse_blob` step 2, `payload.finalized_statement(..)`)
//!   runs before step 3 (`verify_shrunk_main_pod`, line 160);
//! - DO `libs/payload/src/payload.rs:97-109`: `Set::new(hashes.iter().map(Value::from).collect())`
//!   for `nullifiers` and for `created`, up to 255 hashes each (`read_hashes`, `u8` count);
//! - pod2 `src/middleware/containers.rs:719` (`Set::new`) -> `Container::new` ->
//!   `primitives/merkletree/mod.rs:121` (`insert_tx`): a sparse tree of `MAX_DEPTH = 256` where a
//!   leaf sits at the first depth at which its key path differs from every other key. The key of
//!   a set element is its raw value, which for `Value::from(Hash)` is the 32 payload bytes
//!   themselves; the path is their bits, least significant first.
//!
//! ## Mechanism
//!
//! The elements are chosen by whoever wrote the blob, and no proof has been checked yet. With
//! random hashes the leaves of a 254-element tree are 8 to ~16 levels deep. With hashes that
//! pairwise share their first 254 path bits (same first three limbs, fourth limb differing in
//! bit 62 only) every pair hangs at depth 255, so every insertion walks and re-hashes ~255
//! levels. `Set::new` then costs ~16x more, for each of the two lists, and all of it happens on
//! a payload whose "proof" never has to verify (it only has to parse: any bytes of the right
//! length do).
//!
//! Measured here (release, one thread, an otherwise busy machine): one 254-element adversarial
//! set ~50 ms against ~3 ms for random hashes, so ~100 ms per payload, while a whole honest
//! wrapper proof takes 5-9 ms to decompress and verify (`evidence_dopath_fuzz_compressed_proof`,
//! "slowest" column). The adversarial payload is ~16 kB of hashes plus the proof bytes, far
//! below the relayer's limit `MAX_SIMPLE_BLOB_PAYLOAD_BYTES = 126945`.
//!
//! ## Does it affect DO
//!
//! - Relayer (`services/relayer/src/api.rs:160`): `parse_blob` is called synchronously inside the
//!   async `submit_proof` handler, without `spawn_blocking` and before any proof check. Each
//!   unauthenticated POST with such a payload holds a tokio worker for ~0.1 s of CPU; a handful
//!   of requests per second per core keeps the relayer's runtime busy (the same worker threads
//!   serve every other request). No valid proof, signature or fee is needed.
//! - Synchronizer (`services/synchronizer/src/state_machine.rs:119`): the same cost per blob
//!   that starts with the payload magic, but each one costs the attacker blob gas, and there are
//!   at most a few blobs per block; negligible.
//!
//! The pin `331a1145` has the same `Set::new` / `insert_tx` code (`git diff 331a1145 HEAD --
//! src/backends/plonky2/primitives/merkletree/mod.rs` doesn't touch the insertion path), so the
//! deployed DO behaves the same.
//!
//! ## Suggested fix
//!
//! In DO, not in pod2: nothing needs the sets before the proof is known to be good, but the
//! statement hash does, so the order can't simply be swapped. Options, cheapest first:
//! - run `parse_blob` in `spawn_blocking` in the relayer, and put a concurrency limit on the
//!   route;
//! - bound the two counts by what a transaction can actually produce, if that is below 255,
//!   before building anything;
//! - have the payload carry the two set roots and verify the proof against them first, then
//!   check the lists against the roots only for proofs that verified.
//!
//! ## PoC
//!
//! [`adversarial_lists_make_the_pre_verification_work_16x_larger`] asserts the tree depths
//! (deterministic) and prints the timings; it also runs the copied `parse_blob` to show that the
//! work is done on a payload that is then rejected.

use std::collections::HashSet;

use plonky2::field::types::Sample;

use super::{
    dopath_do_payload::{parse_blob, tx_finalized_pred, Payload},
    dopath_harness::{build_tiny, catch, demo_pis, timed},
    evidence_dopath_payload_binding::h,
};
use crate::{
    backends::plonky2::basetypes::F,
    middleware::{containers::Set, Hash, Value},
};

fn build_set(hashes: &[Hash]) -> Set {
    Set::new(
        hashes
            .iter()
            .map(|x| Value::from(*x))
            .collect::<HashSet<_>>(),
    )
}

/// Depth of each element's leaf.
fn depths(hashes: &[Hash]) -> Vec<usize> {
    let set = build_set(hashes);
    hashes
        .iter()
        .map(|x| set.prove(&Value::from(*x)).unwrap().siblings.len())
        .collect()
}

/// 127 pairs of hashes; the two hashes of a pair share path bits 0..=253.
fn deep_pairs(seed: u64) -> Vec<Hash> {
    (0..127u64)
        .flat_map(|i| {
            let mut a = h(seed + i);
            a.0[3] = F(a.0[3].0 & ((1 << 62) - 1));
            let mut b = a;
            b.0[3] = F(a.0[3].0 | (1 << 62));
            [a, b]
        })
        .collect()
}

#[test]
fn adversarial_lists_make_the_pre_verification_work_16x_larger() {
    let random_hashes = |n: usize| -> Vec<Hash> { (0..n).map(|_| Hash(F::rand_array())).collect() };
    let random = random_hashes(254);
    let deep = deep_pairs(1000);
    assert_eq!(deep.iter().collect::<HashSet<_>>().len(), 254);

    // Deterministic part: how deep the leaves are.
    let (d_random, d_deep) = (depths(&random), depths(&deep));
    let max_random = *d_random.iter().max().unwrap();
    let min_deep = *d_deep.iter().min().unwrap();
    println!(
        "leaf depth: random hashes max {max_random}, mean {:.1}; adversarial hashes min {min_deep}",
        d_random.iter().sum::<usize>() as f64 / 254.0
    );
    assert!(max_random <= 40);
    assert_eq!(min_deep, 255);

    // Timing part (printed; the assertion is loose because the machine is shared).
    let best = |hs: &[Hash]| (0..5).map(|_| timed(|| build_set(hs)).1).min().unwrap();
    let (t_random, t_deep) = (best(&random), best(&deep));
    println!("Set::new, 254 elements: random {t_random:?}, adversarial {t_deep:?}");
    assert!(t_deep > 4 * t_random);

    // The work is done for a payload whose proof doesn't verify: the copied `parse_blob` builds
    // both sets and only then rejects. (Any parseable proof bytes do; here, an honest proof of
    // some other public inputs, on a small stand-in circuit.)
    let t = build_tiny("tiny", 0, &[demo_pis(1)]);
    let pred = tx_finalized_pred();
    let payload = |nullifiers: Vec<Hash>, created: Vec<Hash>| Payload {
        proof: t.proofs[0].compressed.clone(),
        tx_final: h(1),
        state_root: h(2),
        nullifiers,
        created,
    };
    let cheap = payload(random.clone(), random_hashes(254)).to_bytes();
    let costly = payload(deep, deep_pairs(3000)).to_bytes();
    assert_eq!(cheap.len(), costly.len());
    assert!(costly.len() < 4095 * 31, "fits the relayer's payload limit");
    let run = |bytes: &[u8]| {
        (0..3)
            .map(|_| {
                let (r, d) = timed(|| catch(|| parse_blob(&t, &pred, h(999), bytes)));
                // Decoded, then refused by the proof check; no panic.
                assert!(matches!(r, Ok(Err(_))), "{r:?}");
                d
            })
            .min()
            .unwrap()
    };
    let (p_cheap, p_costly) = (run(&cheap), run(&costly));
    println!(
        "parse_blob of a {}-byte payload that is rejected: random lists {p_cheap:?}, adversarial lists {p_costly:?}",
        costly.len()
    );
    assert!(p_costly > 3 * p_cheap);
}
