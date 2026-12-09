//! # Evidence (scenarios 5 and 20): structure-aware fuzzing of the compressed-proof path
//!
//! Not a finding. A regression harness for what the plonky2 fork at `60e32369` does with a
//! mutated `CompressedProof`, through exactly the calls Digital Objects makes in
//! `ProofParser::parse_blob` / `verify_shrunk_main_pod` (`libs/payload/src/proof.rs`):
//! `Buffer::read_compressed_proof` -> `CompressedProofWithPublicInputs::decompress` ->
//! `VerifierCircuitData::verify`, with the public inputs supplied by the verifier.
//!
//! ## Targets
//!
//! - `wrapper`: the construction of DO's shrunk wrapper (`libs/payload/src/shrink.rs`), padded
//!   to the real wrapper's degree 2^13, so the FRI shape is the real one (LDE 2^16, arities
//!   `[4, 4]`, 32 final coefficients, 28 queries, cap height 4);
//! - `tiny0`: degree below 2^5, *no* FRI reduction step, LDE of 2^8 or less;
//! - `tiny1`: degree 2^7, one reduction step.
//!
//!   In the tiny targets the 28 query indices repeat and share cosets all the time, so the
//!   de-duplication logic of the compressed format (`seen_indices_by_depth` in
//!   `get_inferred_elements`, `evals_by_depth` in `CompressedFriProof::decompress`,
//!   `decompress_merkle_proofs`) runs on every proof.
//!
//! ## Mutations (see [`Mut`])
//!
//! Unlike `audit3::evidence_fuzz_compressed_proof` (byte flips at sampled offsets), these are
//! exhaustive over the *fields* of the proof, through the raw model in [`super::dopath_harness::Raw`]:
//! - every `u64` of the proof (cap hashes, the 9 opening vectors, commit-phase caps, every leaf
//!   value, every Merkle sibling, every step evaluation, the final polynomial, the PoW witness):
//!   `^1`, `=0`, `=u64::MAX`, and the non-canonical encoding `x + p` where it exists;
//! - every Merkle sibling list: pop, clear, delete first, swap, push (copy / zero / up to 255);
//! - every stored query index: bit flips, out-of-domain values, duplicates of another index, a
//!   fresh junk index; and permutations of the list;
//! - whole entries of the query maps swapped or replaced;
//! - every serialized field zero-filled, `0xff`-filled, deleted or duplicated;
//! - truncation at every field boundary (every byte offset for the tiny targets), extension;
//! - every component replaced by the one of a second valid proof of the same circuit, and the
//!   second proof as a whole against the first proof's public inputs;
//! - the verifier-side public inputs changed, shortened, extended.
//!
//! ## What the test asserts
//!
//! 1. **Panics:** the only panic site is the known G1
//!    (`plonky2/src/hash/path_compression.rs:87`, `p.next().unwrap()`), reached by any sibling
//!    list that is too short. The fork's "fix: decompress panic (#4)" fixed a different panic
//!    (the `HashMap` index `initial_trees_proofs[&x_index]` in `get_inferred_elements`); G1 is
//!    still reachable at the pinned rev.
//! 2. **Soundness:** the oracle is semantic, not a list of mutation kinds. After each run the
//!    mutant's bytes are parsed back into the raw model and compared with the honest proof by
//!    `slack_equivalent`: same caps, openings, commit caps, final polynomial and PoW witness,
//!    and for every Fiat-Shamir index / coset the honest leaf with the honest siblings as a
//!    prefix. The test asserts `accepted <=> slack-equivalent`, and that every accepted mutant
//!    *decompresses to exactly the honest uncompressed proof*. So the unbound bytes are exactly
//!    the ones decompression drops (the precise extent of the known H1):
//!    - extra Merkle siblings after the ones `decompress_merkle_proofs` consumes (the count is a
//!      `u8`, so up to 255 per opening);
//!    - the order of the 28 stored query indices, and, when the Fiat-Shamir indices repeat, the
//!      free slots, which can hold any junk index (even outside the LDE domain) together with a
//!      full junk opening;
//!    - bytes after the proof;
//!    - the second encoding `x + p` of a field element `x < 2^32 - 1`.
//!
//!    Nothing else is accepted: no value change, no splice from another valid proof, no other
//!    public inputs.
//! 3. Truncation anywhere is a clean `ReadErr`.

use std::collections::{BTreeMap, BTreeSet};

use plonky2::{
    field::types::Field,
    util::serialization::{Buffer, Read},
};
use rayon::prelude::*;

use super::dopath_harness::{
    build_tiny, build_wrapper, demo_pis, run, timed, Loc, Outcome, Part, Raw, Span, Target, P,
};
use crate::backends::plonky2::basetypes::{C, D, F};

pub(super) const G1_SITE: &str = "plonky2/src/hash/path_compression.rs:87";

type Mp = (Option<usize>, u32, usize);

#[derive(Clone, Debug)]
enum Mut {
    /// Change one `u64`.
    Val(Loc, &'static str),
    /// Change one sibling list.
    Sib(Mp, &'static str),
    /// Set stored query index `k` to a value.
    Idx(usize, &'static str, u32),
    IdxPerm(&'static str),
    SwapInit(u32, u32),
    SwapStep(usize, u32, u32),
    /// Replace an entry by a copy of another one.
    ReplaceInit(u32, u32),
    ReplaceStep(usize, u32, u32),
    Truncate(usize),
    Extend(usize),
    /// Byte-level change of one serialized field.
    Span(usize, &'static str),
    /// Take a component from a second valid proof.
    Splice(&'static str),
}

struct Ctx<'a> {
    base: &'a Raw,
    bytes: &'a [u8],
    spans: &'a [Span],
    other: &'a Raw,
}

impl Mut {
    fn kind(&self, ctx: &Ctx) -> String {
        match self {
            Mut::Val(loc, op) => format!("val/{}/{op}", loc.class()),
            Mut::Sib(mp, op) => {
                format!("sib/{}/{op}", if mp.0.is_some() { "step" } else { "init" })
            }
            Mut::Idx(_, op, _) => format!("idx/{op}"),
            Mut::IdxPerm(op) => format!("idx/{op}"),
            Mut::SwapInit(..) => "entry/swap_init".into(),
            Mut::SwapStep(..) => "entry/swap_step".into(),
            Mut::ReplaceInit(..) => "entry/replace_init".into(),
            Mut::ReplaceStep(..) => "entry/replace_step".into(),
            Mut::Truncate(_) => "bytes/truncate".into(),
            Mut::Extend(_) => "bytes/extend".into(),
            Mut::Span(i, op) => {
                let name = &ctx.spans[*i].name;
                let class = if name.ends_with("siblen") {
                    "siblen"
                } else if name.contains("/sib") {
                    "sibling"
                } else if name.ends_with("/leaf") {
                    "leaf"
                } else {
                    name.split(|c: char| c.is_ascii_digit() || c == '/')
                        .next()
                        .unwrap()
                };
                format!("span/{class}/{op}")
            }
            Mut::Splice(what) => format!("splice/{what}"),
        }
    }

    /// The mutated bytes, or `None` when the mutation doesn't apply or changes nothing.
    fn apply(&self, ctx: &Ctx) -> Option<Vec<u8>> {
        let mut r = ctx.base.clone();
        match self {
            Mut::Val(loc, op) => {
                let v = r.at(loc);
                let new = match *op {
                    "xor1" => *v ^ 1,
                    "zero" => 0,
                    "max" => u64::MAX,
                    "noncanon" if *v < (1 << 32) - 1 => *v + P,
                    _ => return None,
                };
                // Skip no-ops, also modulo p: `max` is the second encoding of 2^32 - 2.
                if new % P == *v % P && *op != "noncanon" {
                    return None;
                }
                *v = new;
            }
            Mut::Sib(mp, op) => {
                let s = &mut r.part(mp).siblings;
                match *op {
                    "pop" => {
                        s.pop()?;
                    }
                    "clear" if !s.is_empty() => s.clear(),
                    "del_first" if !s.is_empty() => {
                        s.remove(0);
                    }
                    "swap01" if s.len() >= 2 && s[0] != s[1] => s.swap(0, 1),
                    "push_copy" => s.push(s.first().copied().unwrap_or([7; 4])),
                    "push_zero" => s.push([0; 4]),
                    "push_to_255" => s.resize(255, [u64::MAX; 4]),
                    _ => return None,
                }
            }
            Mut::Idx(k, _, v) => {
                if r.indices[*k] == *v {
                    return None;
                }
                r.indices[*k] = *v;
            }
            Mut::IdxPerm(op) => {
                match *op {
                    "reverse" => r.indices.reverse(),
                    "rotate" => r.indices.rotate_left(1),
                    "sort" => r.indices.sort_unstable(),
                    _ => unreachable!(),
                }
                if r.indices == ctx.base.indices {
                    return None;
                }
            }
            Mut::SwapInit(a, b) => {
                let (x, y) = (r.initial[a].clone(), r.initial[b].clone());
                if x == y {
                    return None;
                }
                r.initial.insert(*a, y);
                r.initial.insert(*b, x);
            }
            Mut::SwapStep(s, a, b) => {
                let (x, y) = (r.steps[*s][a].clone(), r.steps[*s][b].clone());
                if x == y {
                    return None;
                }
                r.steps[*s].insert(*a, y);
                r.steps[*s].insert(*b, x);
            }
            Mut::ReplaceInit(a, b) => {
                let y = r.initial[b].clone();
                if r.initial[a] == y {
                    return None;
                }
                r.initial.insert(*a, y);
            }
            Mut::ReplaceStep(s, a, b) => {
                let y = r.steps[*s][b].clone();
                if r.steps[*s][a] == y {
                    return None;
                }
                r.steps[*s].insert(*a, y);
            }
            Mut::Truncate(n) => return Some(ctx.bytes[..*n].to_vec()),
            Mut::Extend(n) => {
                let mut b = ctx.bytes.to_vec();
                b.extend(std::iter::repeat_n(0xab, *n));
                return Some(b);
            }
            Mut::Span(i, op) => {
                let sp = &ctx.spans[*i];
                let mut b = ctx.bytes.to_vec();
                match *op {
                    "zero" => b[sp.start..sp.end].fill(0),
                    "ff" => b[sp.start..sp.end].fill(0xff),
                    "delete" => {
                        b.drain(sp.start..sp.end);
                    }
                    "dup" => {
                        let copy = b[sp.start..sp.end].to_vec();
                        b.splice(sp.end..sp.end, copy);
                    }
                    _ => unreachable!(),
                }
                // A change that is a no-op on the field values is not interesting here (the
                // non-canonical encodings are covered by `Val(_, "noncanon")`).
                if b == ctx.bytes || sp.start == sp.end {
                    return None;
                }
                return Some(b);
            }
            Mut::Splice(what) => {
                let o = ctx.other;
                match *what {
                    "cap0" => r.caps[0] = o.caps[0].clone(),
                    "cap1" => r.caps[1] = o.caps[1].clone(),
                    "cap2" => r.caps[2] = o.caps[2].clone(),
                    "openings" => r.openings = o.openings.clone(),
                    "commit_caps" if !o.commit_caps.is_empty() => {
                        r.commit_caps = o.commit_caps.clone()
                    }
                    "queries" => {
                        r.indices = o.indices.clone();
                        r.initial = o.initial.clone();
                        r.steps = o.steps.clone();
                    }
                    "final_poly" => r.final_poly = o.final_poly.clone(),
                    "pow" => r.pow = o.pow,
                    "all" => r = o.clone(),
                    _ => return None,
                }
            }
        }
        if r == *ctx.base {
            return None;
        }
        Some(r.bytes())
    }

    /// Whether the mutation only touches encoding slack (the classes of H1), so the proof must
    /// still verify and decompress to the honest uncompressed proof.
    fn is_slack(&self, ctx: &Ctx) -> bool {
        let set = |v: &[u32]| v.iter().copied().collect::<BTreeSet<u32>>();
        let honest = set(&ctx.base.indices);
        match self {
            Mut::Val(_, op) => *op == "noncanon",
            Mut::Sib(_, op) => op.starts_with("push"),
            // A stored index list is fine iff it still contains every Fiat-Shamir index. (The
            // honest list is exactly the Fiat-Shamir indices, with their repetitions.)
            Mut::Idx(k, _, v) => {
                let mut idx = ctx.base.indices.clone();
                idx[*k] = *v;
                set(&idx).is_superset(&honest)
            }
            Mut::IdxPerm(_) => true,
            Mut::Extend(_) => true,
            // Duplicating the last field (the PoW witness) only appends trailing bytes.
            Mut::Span(i, "dup") => *i == ctx.spans.len() - 1,
            _ => false,
        }
    }
}

fn mutations(t: &Target, ctx: &Ctx, exhaustive_truncation: bool) -> Vec<Mut> {
    let base = ctx.base;
    let lde = 1u32 << t.data.common.fri_params.lde_bits();
    let mut m = Vec::new();
    for loc in base.locs() {
        for op in ["xor1", "zero", "max", "noncanon"] {
            m.push(Mut::Val(loc.clone(), op));
        }
    }
    for mp in base.merkle_proofs() {
        for op in [
            "pop",
            "clear",
            "del_first",
            "swap01",
            "push_copy",
            "push_zero",
            "push_to_255",
        ] {
            m.push(Mut::Sib(mp, op));
        }
    }
    let n = base.indices.len();
    let used: BTreeSet<u32> = base.indices.iter().copied().collect();
    let junk = (0..lde).find(|i| !used.contains(i)).unwrap();
    for k in 0..n {
        let v = base.indices[k];
        for (op, new) in [
            ("xor1", v ^ 1),
            ("xor16", v ^ 16),
            ("xor_top", v ^ (lde >> 1)),
            ("plus_lde", v + lde),
            ("u32max", u32::MAX),
            ("zero", 0),
            ("dup_of_next", base.indices[(k + 1) % n]),
            ("junk_new", junk),
        ] {
            m.push(Mut::Idx(k, op, new));
        }
    }
    for op in ["reverse", "rotate", "sort"] {
        m.push(Mut::IdxPerm(op));
    }
    let keys: Vec<u32> = base.initial.keys().copied().collect();
    for w in keys.windows(2) {
        m.push(Mut::SwapInit(w[0], w[1]));
        m.push(Mut::ReplaceInit(w[0], w[1]));
        m.push(Mut::ReplaceInit(w[1], w[0]));
    }
    for (s, map) in base.steps.iter().enumerate() {
        let keys: Vec<u32> = map.keys().copied().collect();
        for w in keys.windows(2) {
            m.push(Mut::SwapStep(s, w[0], w[1]));
            m.push(Mut::ReplaceStep(s, w[0], w[1]));
            m.push(Mut::ReplaceStep(s, w[1], w[0]));
        }
    }
    let len = ctx.bytes.len();
    if exhaustive_truncation {
        m.extend((0..len).map(Mut::Truncate));
    } else {
        let mut cuts = BTreeSet::new();
        for sp in ctx.spans {
            cuts.extend([sp.start, sp.start + 1, sp.end.saturating_sub(1)]);
        }
        m.extend(cuts.into_iter().filter(|c| *c < len).map(Mut::Truncate));
    }
    for extra in [1, 7, 8, 32, 1000] {
        m.push(Mut::Extend(extra));
    }
    for (i, sp) in ctx.spans.iter().enumerate() {
        // The stored indices have their own mutations above (setting one to 0 or 0xffffffff can
        // be legitimately harmless when the Fiat-Shamir indices repeat).
        if sp.name.starts_with("index") {
            continue;
        }
        for op in ["zero", "ff", "delete", "dup"] {
            m.push(Mut::Span(i, op));
        }
    }
    for what in [
        "cap0",
        "cap1",
        "cap2",
        "openings",
        "commit_caps",
        "queries",
        "final_poly",
        "pow",
        "all",
    ] {
        m.push(Mut::Splice(what));
    }
    m
}

/// Whether `r` (what the reader parsed) is the honest proof `h` up to the encoding slack of H1:
/// same caps, openings, commit-phase caps, final polynomial and PoW witness as field elements;
/// for every honest query index and coset the same leaf data and the honest siblings as a
/// *prefix* of the sibling list. Free: sibling-list tails, extra index entries, the order of the
/// stored indices, non-canonical encodings (`Raw::from_proof` canonicalizes), trailing bytes.
fn slack_equivalent(r: &Raw, h: &Raw) -> bool {
    let parts_ok = |rp: Option<&Vec<Part>>, hp: &Vec<Part>| {
        rp.is_some_and(|rp| {
            rp.len() == hp.len()
                && rp
                    .iter()
                    .zip(hp)
                    .all(|(a, b)| a.leaf == b.leaf && a.siblings.starts_with(&b.siblings))
        })
    };
    r.caps == h.caps
        && r.openings == h.openings
        && r.commit_caps == h.commit_caps
        && r.final_poly == h.final_poly
        && r.pow == h.pow
        && h.initial
            .iter()
            .all(|(k, hp)| parts_ok(r.initial.get(k), hp))
        && r.steps.len() == h.steps.len()
        && h.steps
            .iter()
            .zip(&r.steps)
            .all(|(hm, rm)| hm.iter().all(|(k, hp)| parts_ok(rm.get(k), hp)))
}

#[derive(Default)]
pub(super) struct Report {
    pub stats: BTreeMap<(String, Outcome), usize>,
    pub runs: usize,
    pub slack_accepted: BTreeMap<String, usize>,
    pub slowest: (std::time::Duration, String),
}

/// Runs every mutation of proof `i` of `t` and checks the three properties of the module doc.
fn fuzz_one(t: &Target, i: usize, exhaustive_truncation: bool, threads: usize) -> Report {
    let honest = &t.proofs[i];
    let arity = &t.data.common.fri_params.reduction_arity_bits;
    let base = Raw::from_proof(&honest.compressed, arity);
    let other = Raw::from_proof(&t.proofs[(i + 1) % t.proofs.len()].compressed, arity);
    let (bytes, spans) = base.write();
    let ctx = Ctx {
        base: &base,
        bytes: &bytes,
        spans: &spans,
        other: &other,
    };
    let pis = &honest.public_inputs;
    assert_eq!(
        run(t, &bytes, pis, honest),
        Outcome::Accepted { same: true }
    );

    let muts = mutations(t, &ctx, exhaustive_truncation);
    let pool = rayon::ThreadPoolBuilder::new()
        .num_threads(threads)
        .build()
        .unwrap();
    type Row = (String, bool, bool, Outcome, std::time::Duration, String);
    let results: Vec<Row> = pool.install(|| {
        muts.par_iter()
            .filter_map(|m| {
                let b = m.apply(&ctx)?;
                let (o, d) = timed(|| run(t, &b, pis, honest));
                // What the real reader makes of the mutant, compared with the honest proof.
                let equiv = Buffer::new(&b)
                    .read_compressed_proof::<F, C, D>(&t.data.common)
                    .is_ok_and(|p| slack_equivalent(&Raw::from_proof(&p, arity), &base));
                let dbg = match m {
                    Mut::Span(i, _) => format!("{m:?} ({})", spans[*i].name),
                    _ => format!("{m:?}"),
                };
                Some((m.kind(&ctx), m.is_slack(&ctx), equiv, o, d, dbg))
            })
            .collect()
    });

    let mut rep = Report::default();
    for (kind, slack, equiv, o, d, dbg) in results {
        rep.runs += 1;
        if d > rep.slowest.0 {
            rep.slowest = (d, dbg.clone());
        }
        if let Outcome::Panic(msg) = &o {
            assert!(
                msg.starts_with(G1_SITE),
                "{}: new panic site for {dbg}: {msg}",
                t.name
            );
        }
        // The designed slack mutations are slack...
        assert!(
            !slack || equiv,
            "{}: {dbg} should only touch encoding slack",
            t.name
        );
        // ...and a mutant is accepted if and only if it is the honest proof up to slack, in
        // which case it decompresses to the very same uncompressed proof.
        if equiv {
            assert_eq!(o, Outcome::Accepted { same: true }, "{}: {dbg}", t.name);
            *rep.slack_accepted.entry(kind.clone()).or_default() += 1;
        } else {
            assert!(
                !matches!(o, Outcome::Accepted { .. }),
                "{}: mutation {dbg} was ACCEPTED by the verifier",
                t.name
            );
        }
        if kind == "bytes/truncate" {
            assert_eq!(o, Outcome::ReadErr, "{}: {dbg}", t.name);
        }
        // Collapse the error strings so the table stays small.
        let o = match o {
            Outcome::DecompressErr(_) => Outcome::DecompressErr(String::new()),
            o => o,
        };
        *rep.stats.entry((kind, o)).or_default() += 1;
    }

    // The verifier's public inputs: any change is rejected, without a panic.
    let mut pi_muts: Vec<Vec<F>> = Vec::new();
    for k in 0..pis.len() {
        let mut p = pis.clone();
        p[k] += F::ONE;
        pi_muts.push(p);
        let mut p = pis.clone();
        p[k] = F::ZERO;
        pi_muts.push(p);
    }
    let mut p = pis.clone();
    p.swap(0, 1);
    pi_muts.push(p);
    pi_muts.push(pis[..pis.len() - 1].to_vec());
    pi_muts.push([pis.clone(), vec![F::ZERO]].concat());
    pi_muts.push(vec![]);
    pi_muts.push(t.proofs[(i + 1) % t.proofs.len()].public_inputs.clone());
    for p in pi_muts {
        if p == *pis {
            continue;
        }
        let o = run(t, &bytes, &p, honest);
        assert!(
            matches!(o, Outcome::DecompressErr(_) | Outcome::VerifyErr),
            "{}: public inputs {p:?}: {o:?}",
            t.name
        );
        rep.runs += 1;
        *rep.stats
            .entry(("public_inputs".into(), Outcome::VerifyErr))
            .or_default() += 1;
    }
    rep
}

fn print(t: &Target, i: usize, rep: &Report) {
    println!(
        "== {} proof {i}: degree 2^{}, fri {:?}, {} runs, slowest {:?} ({})",
        t.name,
        t.data.common.degree_bits(),
        t.data.common.fri_params.reduction_arity_bits,
        rep.runs,
        rep.slowest.0,
        &rep.slowest.1[..rep.slowest.1.len().min(60)],
    );
    for ((kind, o), n) in &rep.stats {
        println!("| {kind:<26} | {n:>7} | {o:?}");
    }
}

fn g1_hits(rep: &Report) -> usize {
    rep.stats
        .iter()
        .filter(|((_, o), _)| matches!(o, Outcome::Panic(_)))
        .map(|(_, n)| n)
        .sum()
}

fn has_repeated_indices(t: &Target, i: usize) -> bool {
    let idx = &t.proofs[i]
        .compressed
        .opening_proof
        .query_round_proofs
        .indices;
    idx.iter().collect::<BTreeSet<_>>().len() < idx.len()
}

/// The tiny targets: thousands of index and coset collisions, every byte offset truncated.
#[test]
fn fuzz_tiny_targets() {
    // Proofs differ from run to run (plonky2 fills unused wires at random). With 28 queries
    // over an LDE domain of 2^10, about 31% of the tiny1 proofs repeat an index; 40 proofs make
    // "none repeats" a 1-in-millions event (12 proofs failed about 1 run in 80).
    let pis: Vec<[F; 9]> = (1..=40).map(demo_pis).collect();
    for (name, min_gates) in [("tiny0", 0), ("tiny1", 100)] {
        let t = build_tiny(name, min_gates, &pis);
        // One proof whose Fiat-Shamir indices repeat (so a stored slot is free for a junk
        // index), and the first one.
        let with_dup = (0..t.proofs.len())
            .find(|i| has_repeated_indices(&t, *i))
            .expect("no proof with repeated query indices");
        let mut junk_index_accepted = 0;
        let mut g1 = 0;
        for i in BTreeSet::from([0, with_dup]) {
            let rep = fuzz_one(&t, i, true, 4);
            print(&t, i, &rep);
            junk_index_accepted += rep.slack_accepted.get("idx/junk_new").copied().unwrap_or(0);
            g1 += g1_hits(&rep);
        }
        assert!(g1 > 0, "G1 no longer reachable: plonky2 changed?");
        assert!(
            junk_index_accepted > 0,
            "a junk index in a free slot is no longer accepted: plonky2 changed?"
        );
    }
}

/// The wrapper-shaped target (the real FRI shape of DO's shrunk proof).
#[test]
fn fuzz_wrapper_target() {
    let t = build_wrapper(&[demo_pis(1), demo_pis(2)]);
    let rep = fuzz_one(&t, 0, false, 4);
    print(&t, 0, &rep);
    assert!(
        g1_hits(&rep) > 0,
        "G1 no longer reachable: plonky2 changed?"
    );
    println!("accepted (encoding slack only): {:?}", rep.slack_accepted);
}
