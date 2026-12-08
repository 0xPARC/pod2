//! # Fuzz harness (scenario 5 / 20): plonky2's compressed-proof path on untrusted bytes
//!
//! Not a finding by itself: a regression harness that records what the plonky2 fork at
//! `60e32369` does with mutated compressed proofs, following exactly the sequence Digital
//! Objects runs in `ProofParser::parse_blob` / `verify_shrunk_main_pod`:
//! `Buffer::read_compressed_proof` -> `CompressedProofWithPublicInputs::decompress` ->
//! `CircuitData::verify`, under `catch_unwind`.
//!
//! The circuit has the same shape as DO's shrunk wrapper (`libs/payload/src/shrink.rs`):
//! `standard_recursion_config`, one inner proof verified against `constant_verifier_data`, and
//! the inner 9 public inputs re-registered. (Degree 2^11 here instead of the real wrapper's, so
//! the test stays cheap; every length in the reader comes from `CommonCircuitData`, so the
//! code paths are the same.)
//!
//! Mutations: every sibling list (pop / clear / push), every stored query index (xor 1, +2^20,
//! u32::MAX, 0, swap, reverse), byte flips (xor 0x01, xor 0x80, 0xff, 0x00) at ~3000 evenly
//! spread offsets, truncation, extension, single-byte insertion and deletion.
//!
//! Result (the test asserts it):
//! - the **only** panic site is G1 (`hash/path_compression.rs:87`, `p.next().unwrap()`), reached
//!   by any sibling list that is too short;
//! - no byte flip and no index change was accepted (all `ReadErr`, `DecompressErr` or
//!   `VerifyErr`);
//! - the only accepted mutations are the malleable ones of finding H1
//!   ([`super::h01_payload_proof_malleability`]): extra siblings, permuted stored indices,
//!   trailing bytes after the proof (the reader stops before them). None of them changes the
//!   proven statement.

use std::{
    collections::BTreeMap,
    panic::{self, AssertUnwindSafe},
    sync::Mutex,
    time::Instant,
};

use plonky2::{
    field::types::Field,
    hash::hash_types::HashOut,
    iop::witness::{PartialWitness, WitnessWrite},
    plonk::{
        circuit_data::{CircuitConfig, CircuitData},
        proof::{CompressedProof, CompressedProofWithPublicInputs},
    },
    util::serialization::{Buffer, Read, Write},
};

use crate::backends::plonky2::basetypes::{CircuitBuilder, C, D, F};

static LAST_PANIC: Mutex<Option<String>> = Mutex::new(None);

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Outcome {
    ReadErr,
    DecompressErr(String),
    VerifyErr,
    Accepted,
    Panic(String),
}

pub(super) struct Wrapper {
    pub data: CircuitData<F, C, D>,
    pub public_inputs: Vec<F>,
    pub compressed: CompressedProof<F, C, D>,
}

/// Same shape as DO's shrunk wrapper (`libs/payload/src/shrink.rs`): a
/// `standard_recursion_config` circuit that verifies one inner proof against constant verifier
/// data and re-exposes its public inputs.
pub(super) fn build_wrapper() -> Wrapper {
    let config = CircuitConfig::standard_recursion_config();
    let mut b = CircuitBuilder::new(config.clone());
    let x = b.add_virtual_target();
    let y = b.mul(x, x);
    b.register_public_input(y);
    for _ in 0..8 {
        let t = b.add_virtual_target();
        b.register_public_input(t);
    }
    let inner = b.build::<C>();
    let mut pw = PartialWitness::new();
    pw.set_target(x, F::from_canonical_u64(7)).unwrap();
    // fill the other 8 public inputs
    let inner_proof = {
        let mut pw = pw;
        for (i, t) in inner.prover_only.public_inputs[1..].iter().enumerate() {
            pw.set_target(*t, F::from_canonical_u64(100 + i as u64)).unwrap();
        }
        inner.prove(pw).unwrap()
    };

    let mut b = CircuitBuilder::new(config);
    let pt = b.add_virtual_proof_with_pis(&inner.common);
    let vd = b.constant_verifier_data(&inner.verifier_only);
    b.verify_proof::<C>(&pt, &vd, &inner.common);
    b.register_public_inputs(&pt.public_inputs);
    let data = b.build::<C>();
    let mut pw = PartialWitness::new();
    pw.set_proof_with_pis_target(&pt, &inner_proof).unwrap();
    let proof = data.prove(pw).unwrap();
    data.verify(proof.clone()).unwrap();
    let compressed = proof
        .compress(&data.verifier_only.circuit_digest, &data.common)
        .unwrap();
    Wrapper {
        public_inputs: compressed.public_inputs.clone(),
        compressed: compressed.proof,
        data,
    }
}

pub(super) fn install_hook() {
    panic::set_hook(Box::new(|info| {
        let loc = info
            .location()
            .map(|l| format!("{}:{}", l.file(), l.line()))
            .unwrap_or_default();
        let msg = if let Some(s) = info.payload().downcast_ref::<&str>() {
            s.to_string()
        } else if let Some(s) = info.payload().downcast_ref::<String>() {
            s.clone()
        } else {
            String::new()
        };
        *LAST_PANIC.lock().unwrap() = Some(format!("{loc} | {msg}"));
    }));
}

/// The exact sequence `ProofParser::parse_blob` runs on the proof bytes.
pub(super) fn run(w: &Wrapper, bytes: &[u8]) -> Outcome {
    let r = panic::catch_unwind(AssertUnwindSafe(|| {
        let mut buf = Buffer::new(bytes);
        let proof = match buf.read_compressed_proof::<F, C, D>(&w.data.common) {
            Ok(p) => p,
            Err(_) => return Outcome::ReadErr,
        };
        let cp = CompressedProofWithPublicInputs {
            proof,
            public_inputs: w.public_inputs.clone(),
        };
        let p = match cp.decompress(&w.data.verifier_only.circuit_digest, &w.data.common) {
            Ok(p) => p,
            Err(e) => return Outcome::DecompressErr(e.to_string()),
        };
        match w.data.verify(p) {
            Ok(()) => Outcome::Accepted,
            Err(_) => Outcome::VerifyErr,
        }
    }));
    match r {
        Ok(o) => o,
        Err(_) => Outcome::Panic(LAST_PANIC.lock().unwrap().take().unwrap_or_default()),
    }
}

pub(super) fn ser(p: &CompressedProof<F, C, D>) -> Vec<u8> {
    let mut v = Vec::new();
    v.write_compressed_proof(p).unwrap();
    v
}

fn bump(stats: &mut BTreeMap<(String, Outcome), usize>, kind: &str, o: Outcome) {
    // Collapse the G1 panic and verify errors; keep everything else distinct.
    *stats.entry((kind.to_string(), o)).or_default() += 1;
}

#[test]
fn fuzz_compressed_proof_only_g1_panics() {
    let t = Instant::now();
    let w = build_wrapper();
    let honest = ser(&w.compressed);
    println!(
        "degree_bits={} proof bytes={} build+prove {:?}",
        w.data.common.degree_bits(),
        honest.len(),
        t.elapsed()
    );
    install_hook();
    assert_eq!(run(&w, &honest), Outcome::Accepted);
    let t = Instant::now();
    run(&w, &honest);
    println!("one run {:?}", t.elapsed());

    let mut stats = BTreeMap::new();

    // A. Structural: sibling lists.
    let keys: Vec<usize> = {
        let mut k: Vec<_> = w
            .compressed
            .opening_proof
            .query_round_proofs
            .initial_trees_proofs
            .keys()
            .copied()
            .collect();
        k.sort();
        k
    };
    for &k in &keys {
        for tree in 0..4 {
            for kind in ["pop", "clear", "push", "push_zero"] {
                let mut p = w.compressed.clone();
                let mp = &mut p
                    .opening_proof
                    .query_round_proofs
                    .initial_trees_proofs
                    .get_mut(&k)
                    .unwrap()
                    .evals_proofs[tree]
                    .1;
                match kind {
                    "pop" => {
                        if mp.siblings.pop().is_none() {
                            continue;
                        }
                    }
                    "clear" => {
                        if mp.siblings.is_empty() {
                            continue;
                        }
                        mp.siblings.clear()
                    }
                    "push" => {
                        let h = mp.siblings.first().copied().unwrap_or(HashOut::ZERO);
                        mp.siblings.push(h)
                    }
                    _ => mp.siblings.push(HashOut::ZERO),
                }
                bump(&mut stats, &format!("init_sib_{kind}"), run(&w, &ser(&p)));
            }
        }
    }
    for step in 0..w.compressed.opening_proof.query_round_proofs.steps.len() {
        let skeys: Vec<usize> = w.compressed.opening_proof.query_round_proofs.steps[step]
            .keys()
            .copied()
            .collect();
        for k in skeys {
            for kind in ["pop", "clear", "push"] {
                let mut p = w.compressed.clone();
                let mp = &mut p.opening_proof.query_round_proofs.steps[step]
                    .get_mut(&k)
                    .unwrap()
                    .merkle_proof;
                match kind {
                    "pop" => {
                        if mp.siblings.pop().is_none() {
                            continue;
                        }
                    }
                    "clear" => {
                        if mp.siblings.is_empty() {
                            continue;
                        }
                        mp.siblings.clear()
                    }
                    _ => mp.siblings.push(HashOut::ZERO),
                }
                bump(&mut stats, &format!("step_sib_{kind}"), run(&w, &ser(&p)));
            }
        }
    }

    // B. Stored query indices.
    let n_idx = w.compressed.opening_proof.query_round_proofs.indices.len();
    for k in 0..n_idx {
        for kind in ["xor1", "plus2^20", "u32max", "zero", "swap"] {
            let mut p = w.compressed.clone();
            let idx = &mut p.opening_proof.query_round_proofs.indices;
            match kind {
                "xor1" => idx[k] ^= 1,
                "plus2^20" => idx[k] += 1 << 20,
                "u32max" => idx[k] = u32::MAX as usize,
                "zero" => idx[k] = 0,
                _ => idx.swap(k, (k + 1) % n_idx),
            }
            bump(&mut stats, &format!("idx_{kind}"), run(&w, &ser(&p)));
        }
    }
    {
        let mut p = w.compressed.clone();
        p.opening_proof.query_round_proofs.indices.reverse();
        bump(&mut stats, "idx_reverse", run(&w, &ser(&p)));
    }

    // C. Byte-level mutations.
    let stride = (honest.len() / 3000).max(1);
    for pos in (0..honest.len()).step_by(stride) {
        for (kind, f) in [
            ("xor01", (|b: u8| b ^ 0x01) as fn(u8) -> u8),
            ("xor80", |b| b ^ 0x80),
            ("ff", |_| 0xff),
            ("00", |_| 0x00),
        ] {
            let mut b = honest.clone();
            let nb = f(b[pos]);
            if nb == b[pos] {
                continue;
            }
            b[pos] = nb;
            bump(&mut stats, &format!("byte_{kind}"), run(&w, &b));
        }
    }
    // D. Truncation / extension.
    for n in (0..honest.len()).step_by(stride * 4) {
        bump(&mut stats, "truncate", run(&w, &honest[..n]));
    }
    for extra in [1usize, 8, 32, 1000] {
        let mut b = honest.clone();
        b.extend(std::iter::repeat_n(0xab, extra));
        bump(&mut stats, "extend", run(&w, &b));
    }
    // E. Delete / insert one byte.
    for pos in (0..honest.len()).step_by(stride * 4) {
        let mut b = honest.clone();
        b.remove(pos);
        bump(&mut stats, "delete_byte", run(&w, &b));
        let mut b = honest.clone();
        b.insert(pos, 0x00);
        bump(&mut stats, "insert_byte", run(&w, &b));
    }

    let _ = panic::take_hook();
    for ((kind, o), n) in &stats {
        println!("{kind:>16} {n:>6}  {o:?}");
    }

    let malleable = [
        "extend",
        "idx_swap",
        "idx_reverse",
        "init_sib_push",
        "init_sib_push_zero",
        "step_sib_push",
    ];
    let mut g1_hits = 0;
    for ((kind, o), n) in &stats {
        match o {
            Outcome::Panic(msg) => {
                assert!(
                    msg.contains("hash/path_compression.rs:87"),
                    "new panic site ({kind}): {msg}"
                );
                g1_hits += n;
            }
            Outcome::Accepted => assert!(
                malleable.contains(&kind.as_str()),
                "mutation {kind} was ACCEPTED by the verifier"
            ),
            _ => {}
        }
    }
    assert!(g1_hits > 0, "G1 no longer reachable: plonky2 changed?");
}
