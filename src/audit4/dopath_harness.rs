//! Shared harness for the `dopath` tests: stand-in circuits for Digital Objects' shrunk wrapper,
//! a raw (u64-level) model of a plonky2 `CompressedProof` that can be mutated field by field,
//! and a runner that performs exactly the sequence `ProofParser::parse_blob` /
//! `verify_shrunk_main_pod` run on the proof bytes
//! (`Buffer::read_compressed_proof` -> `CompressedProofWithPublicInputs::decompress` ->
//! `VerifierCircuitData::verify`) under `catch_unwind`.
//!
//! Nothing here is a finding; see the `dopath_*` and `evidence_dopath_*` files.

use std::{
    cell::{Cell, RefCell},
    collections::BTreeMap,
    panic::{self, AssertUnwindSafe},
    sync::Once,
    time::{Duration, Instant},
};

use plonky2::{
    field::{
        extension::FieldExtension,
        types::{Field, PrimeField64},
    },
    gates::noop::NoopGate,
    iop::witness::{PartialWitness, WitnessWrite},
    plonk::{
        circuit_data::{CircuitConfig, CircuitData},
        proof::{CompressedProof, CompressedProofWithPublicInputs, ProofWithPublicInputs},
    },
    util::serialization::{Buffer, Read, Write},
};

use crate::backends::plonky2::basetypes::{CircuitBuilder, C, D, F};

/// Goldilocks order.
pub(super) const P: u64 = 0xffff_ffff_0000_0001;

// ---------------------------------------------------------------------------------------------
// Panic capture (per thread, so the runner can be used from a thread pool and other tests keep
// their normal panic output).
// ---------------------------------------------------------------------------------------------

thread_local! {
    static CAPTURING: Cell<bool> = const { Cell::new(false) };
    static LAST_PANIC: RefCell<Option<String>> = const { RefCell::new(None) };
}
static HOOK: Once = Once::new();

fn install_hook() {
    HOOK.call_once(|| {
        let prev = panic::take_hook();
        panic::set_hook(Box::new(move |info| {
            if !CAPTURING.with(|c| c.get()) {
                return prev(info);
            }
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
            // Keep only the path inside the crate, so the message doesn't depend on $CARGO_HOME.
            let loc = loc
                .rsplit_once("/plonky2/src/")
                .map(|(_, l)| format!("plonky2/src/{l}"))
                .unwrap_or(loc);
            LAST_PANIC.with(|p| *p.borrow_mut() = Some(format!("{loc} | {msg}")));
        }));
    });
}

/// Runs `f`, turning a panic into `Err(location | message)`.
pub(super) fn catch<T>(f: impl FnOnce() -> T) -> Result<T, String> {
    install_hook();
    CAPTURING.with(|c| c.set(true));
    let r = panic::catch_unwind(AssertUnwindSafe(f));
    CAPTURING.with(|c| c.set(false));
    r.map_err(|_| LAST_PANIC.with(|p| p.borrow_mut().take().unwrap_or_default()))
}

// ---------------------------------------------------------------------------------------------
// Stand-in circuits
// ---------------------------------------------------------------------------------------------

pub(super) struct HonestProof {
    pub public_inputs: Vec<F>,
    pub compressed: CompressedProof<F, C, D>,
    /// What `decompress` returns for the honest bytes.
    pub decompressed: ProofWithPublicInputs<F, C, D>,
}

pub(super) struct Target {
    pub name: &'static str,
    pub data: CircuitData<F, C, D>,
    pub proofs: Vec<HonestProof>,
}

fn pad_to(b: &mut CircuitBuilder, num_gates: usize) {
    while b.num_gates() < num_gates {
        b.add_gate(NoopGate, vec![]);
    }
}

/// A circuit with 9 unconstrained public inputs (the MainPod's public-input shape), padded to at
/// least `min_gates` gates.
fn free_pi_circuit(min_gates: usize) -> (CircuitData<F, C, D>, Vec<plonky2::iop::target::Target>) {
    let mut b = CircuitBuilder::new(CircuitConfig::standard_recursion_config());
    let ts = b.add_virtual_targets(9);
    // One multiplication so the circuit is not only public inputs.
    let _ = b.mul(ts[0], ts[1]);
    b.register_public_inputs(&ts);
    pad_to(&mut b, min_gates);
    (b.build::<C>(), ts)
}

fn finish(data: &CircuitData<F, C, D>, proof: ProofWithPublicInputs<F, C, D>) -> HonestProof {
    data.verify(proof.clone()).unwrap();
    let compressed = proof
        .clone()
        .compress(&data.verifier_only.circuit_digest, &data.common)
        .unwrap();
    let decompressed = compressed
        .clone()
        .decompress(&data.verifier_only.circuit_digest, &data.common)
        .unwrap();
    assert_eq!(decompressed, proof);
    HonestProof {
        public_inputs: compressed.public_inputs,
        compressed: compressed.proof,
        decompressed,
    }
}

/// Small non-recursive circuit; one proof per element of `pis`.
/// `min_gates = 0` gives a degree below 2^5, i.e. *no* FRI reduction step and a 2^8 (or smaller)
/// LDE domain; `min_gates = 100` gives degree 2^7 with one reduction step. In both the 28 query
/// indices collide all the time, which exercises the de-duplication paths of the compressed
/// format.
pub(super) fn build_tiny(name: &'static str, min_gates: usize, pis: &[[F; 9]]) -> Target {
    let (data, ts) = free_pi_circuit(min_gates);
    let proofs = pis
        .iter()
        .map(|pi| {
            let mut pw = PartialWitness::new();
            for (t, v) in ts.iter().zip(pi) {
                pw.set_target(*t, *v).unwrap();
            }
            finish(&data, data.prove(pw).unwrap())
        })
        .collect();
    Target { name, data, proofs }
}

/// Same construction as DO's shrunk wrapper (`libs/payload/src/shrink.rs`):
/// `standard_recursion_config`, one inner proof verified against `constant_verifier_data`, the
/// inner 9 public inputs re-registered. Padded to degree 2^13, the degree of the real wrapper,
/// so the FRI shape is the same: LDE 2^16, arities [4, 4], final polynomial of 32 coefficients,
/// 28 queries, cap height 4.
pub(super) fn build_wrapper(pis: &[[F; 9]]) -> Target {
    let (inner, ts) = free_pi_circuit(0);
    let config = CircuitConfig::standard_recursion_config();
    let mut b = CircuitBuilder::new(config);
    let pt = b.add_virtual_proof_with_pis(&inner.common);
    let vd = b.constant_verifier_data(&inner.verifier_only);
    b.verify_proof::<C>(&pt, &vd, &inner.common);
    b.register_public_inputs(&pt.public_inputs);
    pad_to(&mut b, (1 << 12) + 1);
    let data = b.build::<C>();
    assert_eq!(data.common.degree_bits(), 13);
    assert_eq!(data.common.fri_params.reduction_arity_bits, vec![4, 4]);
    let proofs = pis
        .iter()
        .map(|pi| {
            let mut pw = PartialWitness::new();
            for (t, v) in ts.iter().zip(pi) {
                pw.set_target(*t, *v).unwrap();
            }
            let inner_proof = inner.prove(pw).unwrap();
            let mut pw = PartialWitness::new();
            pw.set_proof_with_pis_target(&pt, &inner_proof).unwrap();
            finish(&data, data.prove(pw).unwrap())
        })
        .collect();
    Target {
        name: "wrapper",
        data,
        proofs,
    }
}

pub(super) fn demo_pis(seed: u64) -> [F; 9] {
    std::array::from_fn(|i| F::from_canonical_u64(seed * 1000 + i as u64 + 1))
}

// ---------------------------------------------------------------------------------------------
// Runner
// ---------------------------------------------------------------------------------------------

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) enum Outcome {
    ReadErr,
    DecompressErr(String),
    VerifyErr,
    /// The proof verified. `same` tells whether `decompress` returned exactly the honest
    /// uncompressed proof, i.e. the mutation only touched bytes that decompression drops.
    Accepted {
        same: bool,
    },
    Panic(String),
}

/// The exact sequence `ProofParser::parse_blob` runs on the proof bytes, with the verifier's own
/// `public_inputs`. `honest` is only used to fill `Accepted::same`.
pub(super) fn run(t: &Target, bytes: &[u8], public_inputs: &[F], honest: &HonestProof) -> Outcome {
    let r = catch(|| {
        let mut buf = Buffer::new(bytes);
        let proof = match buf.read_compressed_proof::<F, C, D>(&t.data.common) {
            Ok(p) => p,
            Err(_) => return Outcome::ReadErr,
        };
        let cp = CompressedProofWithPublicInputs {
            proof,
            public_inputs: public_inputs.to_vec(),
        };
        let p = match cp.decompress(&t.data.verifier_only.circuit_digest, &t.data.common) {
            Ok(p) => p,
            Err(e) => return Outcome::DecompressErr(e.to_string()),
        };
        let same = p == honest.decompressed;
        match t.data.verifier_data().verify(p) {
            Ok(()) => Outcome::Accepted { same },
            Err(_) => Outcome::VerifyErr,
        }
    });
    r.unwrap_or_else(Outcome::Panic)
}

pub(super) fn timed<T>(f: impl FnOnce() -> T) -> (T, Duration) {
    let t = Instant::now();
    let r = f();
    (r, t.elapsed())
}

pub(super) fn ser(p: &CompressedProof<F, C, D>) -> Vec<u8> {
    let mut v = Vec::new();
    v.write_compressed_proof(p).unwrap();
    v
}

// ---------------------------------------------------------------------------------------------
// Raw model of the serialized compressed proof
// ---------------------------------------------------------------------------------------------

pub(super) type H4 = [u64; 4];

/// One length-prefixed-sibling Merkle opening: the leaf data and the (compressed) siblings.
#[derive(Clone, Debug, PartialEq)]
pub(super) struct Part {
    pub leaf: Vec<u64>,
    pub siblings: Vec<H4>,
}

/// The serialized form of a `CompressedProof`, as plain integers: every `u64` can be given any
/// value (including non-canonical field elements) and every list any length.
#[derive(Clone, Debug, PartialEq)]
pub(super) struct Raw {
    /// wires, zs/partial products, quotient.
    pub caps: Vec<Vec<H4>>,
    /// The 9 opening vectors in wire order, as base-field limbs.
    pub openings: Vec<Vec<u64>>,
    pub commit_caps: Vec<Vec<H4>>,
    pub indices: Vec<u32>,
    /// Initial-tree openings (4 parts each) by query index.
    pub initial: BTreeMap<u32, Vec<Part>>,
    /// Per reduction step: the opening (one part) by coset index.
    pub steps: Vec<BTreeMap<u32, Vec<Part>>>,
    pub final_poly: Vec<u64>,
    pub pow: u64,
    pub arity_bits: Vec<usize>,
    /// Appended verbatim.
    pub trailer: Vec<u8>,
}

/// A named byte range of the serialization.
#[derive(Clone, Debug)]
pub(super) struct Span {
    pub name: String,
    pub start: usize,
    pub end: usize,
}

fn h4(h: &plonky2::hash::hash_types::HashOut<F>) -> H4 {
    h.elements.map(|e| e.to_canonical_u64())
}

fn ext_limbs(v: &[<F as plonky2::field::extension::Extendable<D>>::Extension]) -> Vec<u64> {
    v.iter()
        .flat_map(|e| {
            let limbs: [F; D] = e.to_basefield_array();
            limbs.map(|x| x.to_canonical_u64())
        })
        .collect()
}

impl Raw {
    pub(super) fn from_proof(p: &CompressedProof<F, C, D>, arity_bits: &[usize]) -> Self {
        let cap = |c: &plonky2::hash::merkle_tree::MerkleCap<F, _>| c.0.iter().map(h4).collect();
        let o = &p.openings;
        let q = &p.opening_proof.query_round_proofs;
        let part = |leaf: Vec<u64>, mp: &plonky2::hash::merkle_proofs::MerkleProof<F, _>| Part {
            leaf,
            siblings: mp.siblings.iter().map(h4).collect(),
        };
        Raw {
            caps: vec![
                cap(&p.wires_cap),
                cap(&p.plonk_zs_partial_products_cap),
                cap(&p.quotient_polys_cap),
            ],
            openings: vec![
                ext_limbs(&o.constants),
                ext_limbs(&o.plonk_sigmas),
                ext_limbs(&o.wires),
                ext_limbs(&o.plonk_zs),
                ext_limbs(&o.plonk_zs_next),
                ext_limbs(&o.lookup_zs),
                ext_limbs(&o.lookup_zs_next),
                ext_limbs(&o.partial_products),
                ext_limbs(&o.quotient_polys),
            ],
            commit_caps: p
                .opening_proof
                .commit_phase_merkle_caps
                .iter()
                .map(cap)
                .collect(),
            indices: q.indices.iter().map(|i| *i as u32).collect(),
            initial: q
                .initial_trees_proofs
                .iter()
                .map(|(i, itp)| {
                    let parts = itp
                        .evals_proofs
                        .iter()
                        .map(|(v, mp)| part(v.iter().map(|x| x.to_canonical_u64()).collect(), mp))
                        .collect();
                    (*i as u32, parts)
                })
                .collect(),
            steps: q
                .steps
                .iter()
                .map(|m| {
                    m.iter()
                        .map(|(i, s)| (*i as u32, vec![part(ext_limbs(&s.evals), &s.merkle_proof)]))
                        .collect()
                })
                .collect(),
            final_poly: ext_limbs(&p.opening_proof.final_poly.coeffs),
            pow: p.opening_proof.pow_witness.to_canonical_u64(),
            arity_bits: arity_bits.to_vec(),
            trailer: vec![],
        }
    }

    /// Serializes like plonky2's `write_compressed_proof`, and returns the byte range of every
    /// field. The entries of `initial` / `steps` are written for the indices the *reader* will
    /// derive from `self.indices` (sorted, de-duplicated, shifted); an index without an entry
    /// gets a copy of the first entry as filler, so the byte structure always matches what the
    /// reader expects.
    pub(super) fn write(&self) -> (Vec<u8>, Vec<Span>) {
        let mut out = Vec::new();
        let mut spans = Vec::new();
        fn put(out: &mut Vec<u8>, spans: &mut Vec<Span>, name: String, bytes: &[u8]) {
            let start = out.len();
            out.extend_from_slice(bytes);
            spans.push(Span {
                name,
                start,
                end: out.len(),
            });
        }
        let limbs = |v: &[u64]| v.iter().flat_map(|x| x.to_le_bytes()).collect::<Vec<u8>>();
        let hash = |h: &H4| limbs(h);
        let put_parts = |out: &mut Vec<u8>, spans: &mut Vec<Span>, name: &str, parts: &[Part]| {
            for (j, part) in parts.iter().enumerate() {
                put(out, spans, format!("{name}/{j}/leaf"), &limbs(&part.leaf));
                put(
                    out,
                    spans,
                    format!("{name}/{j}/siblen"),
                    &[part.siblings.len() as u8],
                );
                for (k, s) in part.siblings.iter().enumerate() {
                    put(out, spans, format!("{name}/{j}/sib{k}"), &hash(s));
                }
            }
        };
        for (i, cap) in self.caps.iter().enumerate() {
            for (j, h) in cap.iter().enumerate() {
                put(&mut out, &mut spans, format!("cap{i}/{j}"), &hash(h));
            }
        }
        for (i, o) in self.openings.iter().enumerate() {
            put(&mut out, &mut spans, format!("openings{i}"), &limbs(o));
        }
        for (i, cap) in self.commit_caps.iter().enumerate() {
            for (j, h) in cap.iter().enumerate() {
                put(&mut out, &mut spans, format!("commit_cap{i}/{j}"), &hash(h));
            }
        }
        for (i, idx) in self.indices.iter().enumerate() {
            put(
                &mut out,
                &mut spans,
                format!("index{i}"),
                &idx.to_le_bytes(),
            );
        }
        let mut sorted: Vec<u32> = self.indices.clone();
        sorted.sort_unstable();
        sorted.dedup();
        let filler = self.initial.values().next().cloned().unwrap_or_default();
        for i in &sorted {
            let parts = self.initial.get(i).unwrap_or(&filler);
            put_parts(&mut out, &mut spans, &format!("initial[{i}]"), parts);
        }
        for (s, (a, map)) in self.arity_bits.iter().zip(&self.steps).enumerate() {
            sorted.iter_mut().for_each(|x| *x >>= a);
            sorted.dedup();
            let filler = map.values().next().cloned().unwrap_or_default();
            for i in &sorted {
                let parts = map.get(i).unwrap_or(&filler);
                put_parts(&mut out, &mut spans, &format!("step{s}[{i}]"), parts);
            }
        }
        put(
            &mut out,
            &mut spans,
            "final_poly".into(),
            &limbs(&self.final_poly),
        );
        put(&mut out, &mut spans, "pow".into(), &self.pow.to_le_bytes());
        out.extend_from_slice(&self.trailer);
        (out, spans)
    }

    pub(super) fn bytes(&self) -> Vec<u8> {
        self.write().0
    }
}

/// Address of one `u64` of a [`Raw`].
#[derive(Clone, Debug)]
pub(super) enum Loc {
    Cap(usize, usize, usize),
    Opening(usize, usize),
    CommitCap(usize, usize, usize),
    InitLeaf(u32, usize, usize),
    InitSib(u32, usize, usize, usize),
    StepEval(usize, u32, usize),
    StepSib(usize, u32, usize, usize),
    FinalPoly(usize),
    Pow,
}

impl Loc {
    pub(super) fn class(&self) -> &'static str {
        match self {
            Loc::Cap(..) => "cap",
            Loc::Opening(..) => "opening",
            Loc::CommitCap(..) => "commit_cap",
            Loc::InitLeaf(..) => "init_leaf",
            Loc::InitSib(..) => "init_sib",
            Loc::StepEval(..) => "step_eval",
            Loc::StepSib(..) => "step_sib",
            Loc::FinalPoly(..) => "final_poly",
            Loc::Pow => "pow",
        }
    }
}

impl Raw {
    pub(super) fn at(&mut self, loc: &Loc) -> &mut u64 {
        match *loc {
            Loc::Cap(i, j, k) => &mut self.caps[i][j][k],
            Loc::Opening(i, j) => &mut self.openings[i][j],
            Loc::CommitCap(i, j, k) => &mut self.commit_caps[i][j][k],
            Loc::InitLeaf(i, t, k) => &mut self.initial.get_mut(&i).unwrap()[t].leaf[k],
            Loc::InitSib(i, t, s, k) => &mut self.initial.get_mut(&i).unwrap()[t].siblings[s][k],
            Loc::StepEval(st, i, k) => &mut self.steps[st].get_mut(&i).unwrap()[0].leaf[k],
            Loc::StepSib(st, i, s, k) => &mut self.steps[st].get_mut(&i).unwrap()[0].siblings[s][k],
            Loc::FinalPoly(i) => &mut self.final_poly[i],
            Loc::Pow => &mut self.pow,
        }
    }

    /// Every `u64` of the proof.
    pub(super) fn locs(&self) -> Vec<Loc> {
        let mut v = Vec::new();
        for (i, cap) in self.caps.iter().enumerate() {
            for j in 0..cap.len() {
                v.extend((0..4).map(|k| Loc::Cap(i, j, k)));
            }
        }
        for (i, o) in self.openings.iter().enumerate() {
            v.extend((0..o.len()).map(|j| Loc::Opening(i, j)));
        }
        for (i, cap) in self.commit_caps.iter().enumerate() {
            for j in 0..cap.len() {
                v.extend((0..4).map(|k| Loc::CommitCap(i, j, k)));
            }
        }
        for (i, parts) in &self.initial {
            for (t, part) in parts.iter().enumerate() {
                v.extend((0..part.leaf.len()).map(|k| Loc::InitLeaf(*i, t, k)));
                for s in 0..part.siblings.len() {
                    v.extend((0..4).map(|k| Loc::InitSib(*i, t, s, k)));
                }
            }
        }
        for (st, map) in self.steps.iter().enumerate() {
            for (i, parts) in map {
                v.extend((0..parts[0].leaf.len()).map(|k| Loc::StepEval(st, *i, k)));
                for s in 0..parts[0].siblings.len() {
                    v.extend((0..4).map(|k| Loc::StepSib(st, *i, s, k)));
                }
            }
        }
        v.extend((0..self.final_poly.len()).map(Loc::FinalPoly));
        v.push(Loc::Pow);
        v
    }

    /// Every Merkle opening: `(step or None for the initial trees, index, part)`.
    pub(super) fn merkle_proofs(&self) -> Vec<(Option<usize>, u32, usize)> {
        let mut v = Vec::new();
        for (i, parts) in &self.initial {
            v.extend((0..parts.len()).map(|t| (None, *i, t)));
        }
        for (st, map) in self.steps.iter().enumerate() {
            v.extend(map.keys().map(|i| (Some(st), *i, 0)));
        }
        v
    }

    pub(super) fn part(&mut self, mp: &(Option<usize>, u32, usize)) -> &mut Part {
        match mp.0 {
            None => &mut self.initial.get_mut(&mp.1).unwrap()[mp.2],
            Some(st) => &mut self.steps[st].get_mut(&mp.1).unwrap()[mp.2],
        }
    }
}

#[test]
fn raw_model_roundtrips() {
    for t in [
        build_tiny("tiny0", 0, &[demo_pis(1)]),
        build_tiny("tiny1", 100, &[demo_pis(1)]),
    ] {
        let h = &t.proofs[0];
        let raw = Raw::from_proof(
            &h.compressed,
            &t.data.common.fri_params.reduction_arity_bits,
        );
        let (bytes, spans) = raw.write();
        let expect = ser(&h.compressed);
        let first_diff = bytes.iter().zip(&expect).position(|(a, b)| a != b);
        let span = first_diff.and_then(|d| spans.iter().find(|s| s.start <= d && d < s.end));
        assert!(
            bytes == expect,
            "{}: len {} vs {}, first diff {:?} in {:?}",
            t.name,
            bytes.len(),
            expect.len(),
            first_diff,
            span
        );
        assert_eq!(spans.last().unwrap().end, bytes.len());
        assert_eq!(
            run(&t, &bytes, &h.public_inputs, h),
            Outcome::Accepted { same: true }
        );
        // The field is F_p^2, so the extension limbs are two per element.
        assert_eq!(D, 2);
        let _ = F::ZERO;
    }
}
