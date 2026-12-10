//! # Evidence (table): the generic operation machinery matches an independent model of the spec
//!
//! Not a finding. This is a **differential test** of `verify_operation_circuit`
//! (`src/backends/plonky2/circuits/mainpod/mod.rs` L719-835) and `StatementCache` (L100-244),
//! run on the real MainPod inner circuit with raw witnesses (see [`super::table_harness`]).
//!
//! The statement table holds 11 honestly justified rows: `Contains` rows (one with a zero key,
//! one with a zero value), and `Equal` / `Lt` rows with literal and entry args. (Before the
//! argument-kind encoding, row 11 was made with the known H2 trick, `Lt(5, 7, d["e"])`; the
//! circuit now rejects it, so row 11 is `Lt(5, d["j"])`.) The row under test is row 12. For
//! each of several thousand pseudo-random cases the test picks
//!
//! - an op type (all native codes, unused codes, wrong prefixes),
//! - op-arg indices into the table and an aux index,
//! - an output statement, built the way the op would build it and then perturbed (another
//!   predicate, another arg, swapped args, one field element off by one, another index, ...),
//!
//! and compares the circuit's verdict with [`model`], a from-scratch implementation of the
//! `pod2.md` semantics on raw encodings:
//!
//! - *None*; *Equal / NotEqual*; *Lt / LtEq*; *TransitiveEqualFromStatements*; *LtToNotEqual*;
//!   *ReplaceValueWithEntry*; plus Contains / Sum / Product / Max / Hash so that every branch of
//!   the `any(op_checks)` combination is exercised;
//! - an entry operand is only resolved through a `Contains(root, key, value)` row with three
//!   literal args, and the output arg must be exactly the anchored key `(root, key)`. Arguments
//!   carry their kind (`None`, literal, anchored key), so a zero key needs no special case:
//!   `Key(root, 0)` is a different argument from the literal `root`.
//!
//! The test fails if the circuit accepts anything the model rejects, or rejects anything the
//! model accepts. The model still classifies the known H2 behaviour (padding slots count as the
//! value 0, and extra args of a source row are ignored) separately (`Verdict::KnownH2`); since
//! the argument-kind encoding the test requires that no case is accepted only through it.
//!
//! A second test sweeps **every** op type `(prefix, code)` with `prefix` in `0..=5` and `code`
//! in `0..=24` or `1001..=1014` against false, malformed and true statements, to show that a row
//! is never justified by an op type for which no check fires, by a wrong prefix, or by a branch
//! of another operation.
//!
//! ```text
//! cargo test --release --features mock --lib audit4::evidence_table_op_machinery -- --test-threads=2
//! ```
//!
//! (About 3 minutes: 8000 + 6318 witnesses on a 2^13-row circuit.)

use std::collections::HashMap;

use plonky2::field::types::Field;
use rand::{rngs::StdRng, Rng, SeedableRng};

use super::table_harness::*;
use crate::{
    backends::plonky2::primitives::merkletree::{MerkleClaimAndProof, MerkleTree},
    middleware::{
        hash_str, hash_tagged, Hash, HashDomain, IntroPredicateRef, NativeOperation as NO,
        NativePredicate as NP, Predicate, RawValue, F,
    },
};

const TEST_ROW: usize = 12;

struct Fixture {
    h: Harness,
    base: Wit,
    /// The statement table before the row under test (index 0 is the None row).
    table: Vec<RawSt>,
    /// (root, key, value) of each aux entry, by aux-table index. Index 0 is the sentinel.
    aux: Vec<Option<(RawValue, RawValue, RawValue)>>,
    arg_pool: Vec<RawArg>,
    pred_pool: Vec<Hash>,
}

fn key(s: &str) -> RawValue {
    RawValue::from(hash_str(s))
}

fn fixture() -> Fixture {
    let h = Harness::new(params_ops(TEST_ROW, 4));
    let kvs: HashMap<RawValue, RawValue> = [
        (key("k"), int(5)),
        (key("e"), RAW0),
        (key("j"), int(7)),
        (RAW0, int(9)),
    ]
    .into_iter()
    .collect();
    let mt = MerkleTree::new(&kvs);
    let d = RawValue::from(mt.root());
    let lit = RawArg::lit;
    let ak = |k: &str| RawArg::ak(d, key(k));

    let mut w = h.empty_wit();
    let mut aux = vec![None];
    for k in [key("k"), key("e"), RAW0, key("j")] {
        let (v, proof) = mt.prove(&k).unwrap();
        w.merkle_medium
            .push(MerkleClaimAndProof::new(mt.root(), k, Some(v), proof));
        aux.push(Some((d, k, v)));
    }
    let a = |i| h.aux_merkle_medium(i);
    w.rows = vec![
        // 1: Contains(d, "k", 5)
        (
            RawSt::native(NP::Contains, &[lit(d), lit(key("k")), lit(int(5))]),
            RawOp::native(NO::ContainsFromEntries, &[], a(0)),
        ),
        // 2: Contains(d, "e", 0)
        (
            RawSt::native(NP::Contains, &[lit(d), lit(key("e")), lit(RAW0)]),
            RawOp::native(NO::ContainsFromEntries, &[], a(1)),
        ),
        // 3: Contains(d, 0, 9): a zero key
        (
            RawSt::native(NP::Contains, &[lit(d), lit(RAW0), lit(int(9))]),
            RawOp::native(NO::ContainsFromEntries, &[], a(2)),
        ),
        // 4: Equal(d["k"], 5)
        (
            RawSt::native(NP::Equal, &[ak("k"), lit(int(5))]),
            RawOp::native(NO::EqualFromEntries, &[1, 0], 0),
        ),
        // 5: Equal(5, d["k"])
        (
            RawSt::native(NP::Equal, &[lit(int(5)), ak("k")]),
            RawOp::native(NO::EqualFromEntries, &[0, 1], 0),
        ),
        // 6: Lt(5, 7)
        (
            RawSt::native(NP::Lt, &[lit(int(5)), lit(int(7))]),
            RawOp::native(NO::LtFromEntries, &[], 0),
        ),
        // 7: Lt(d["k"], 7)
        (
            RawSt::native(NP::Lt, &[ak("k"), lit(int(7))]),
            RawOp::native(NO::LtFromEntries, &[1, 0], 0),
        ),
        // 8: Contains(d, "j", 7)
        (
            RawSt::native(NP::Contains, &[lit(d), lit(key("j")), lit(int(7))]),
            RawOp::native(NO::ContainsFromEntries, &[], a(3)),
        ),
        // 9: Equal(d, d): a literal whose first half equals the root of the entries
        (
            RawSt::native(NP::Equal, &[lit(d), lit(d)]),
            RawOp::native(NO::EqualFromEntries, &[], 0),
        ),
        // 10: LtEq(5, 5)
        (
            RawSt::native(NP::LtEq, &[lit(int(5)), lit(int(5))]),
            RawOp::native(NO::LtEqFromEntries, &[], 0),
        ),
        // 11: Lt(5, d["j"])
        (
            RawSt::native(NP::Lt, &[lit(int(5)), ak("j")]),
            RawOp::native(NO::LtFromEntries, &[0, 8], 0),
        ),
    ];
    h.run(&w).expect("the base table is accepted");

    let mut table = vec![RawSt::none()];
    table.extend(w.rows.iter().map(|(st, _)| *st));
    let h57 = RawValue::from(hash_tagged(
        HashDomain::HashOp,
        &int(5).0.into_iter().chain(int(7).0).collect::<Vec<_>>(),
    ));
    let arg_pool = vec![
        RawArg::none(),
        lit(int(5)),
        lit(int(7)),
        lit(int(9)),
        lit(int(12)),
        lit(int(35)),
        lit(int(-3)),
        lit(d),
        lit(key("k")),
        lit(h57),
        ak("k"),
        ak("e"),
        ak("j"),
        ak("nope"),
        RawArg::ak(int(5), key("k")),
    ];
    let intro = Predicate::Intro(IntroPredicateRef {
        name: "x".into(),
        args_len: 2,
        verifier_data_hash: Hash([f(1), f(2), f(3), f(4)]),
    });
    let pred_pool = [
        NP::None,
        NP::False,
        NP::Equal,
        NP::NotEqual,
        NP::LtEq,
        NP::Lt,
        NP::Contains,
        NP::NotContains,
        NP::Sum,
        NP::Product,
        NP::Max,
        NP::Hash,
    ]
    .into_iter()
    .map(|p| Predicate::Native(p).hash())
    .chain([intro.hash(), Hash([f(9), f(8), f(7), f(6)])])
    .collect();
    Fixture {
        h,
        base: w,
        table,
        aux,
        arg_pool,
        pred_pool,
    }
}

#[derive(Debug, PartialEq, Eq, Clone, Copy)]
enum Verdict {
    Valid,
    /// Only valid under the known H2 behaviour.
    KnownH2,
    Invalid,
}

fn native_arity(st: &RawSt) -> Option<usize> {
    [
        NP::None,
        NP::Equal,
        NP::NotEqual,
        NP::LtEq,
        NP::Lt,
        NP::Contains,
        NP::NotContains,
        NP::Sum,
        NP::Product,
        NP::Max,
        NP::Hash,
    ]
    .into_iter()
    .find(|p| st.is_native(*p))
    .map(|p| p.arity())
}

fn arity(st: &RawSt) -> usize {
    native_arity(st).unwrap_or_else(|| {
        (0..N_ARGS)
            .rev()
            .find(|i| !st.args[*i].is_none())
            .map_or(0, |i| i + 1)
    })
}

fn tail_none(st: &RawSt, from: usize) -> bool {
    st.args[from..].iter().all(|a| a.is_none())
}

/// The spec, on raw encodings. `strict = false` adds the known H2 behaviour.
fn model_with(fx: &Fixture, st: &RawSt, op: &RawOp, strict: bool) -> bool {
    let t = |i: usize| &fx.table[op.args[i]];
    if op.op_type[0] != F::ONE {
        return false;
    }
    // `Contains(root, key, value)` usable as an entry: three literal args.
    let entry = |e: &RawSt| -> Option<(RawArg, RawValue)> {
        (e.is_native(NP::Contains)
            && e.args[..3].iter().all(|a| a.is_value())
            && (!strict || tail_none(e, 3)))
        .then(|| {
            (
                RawArg::ak(e.args[0].first(), e.args[1].first()),
                e.args[2].first(),
            )
        })
    };
    // Value of operand `i` of a `...FromEntries` operation.
    let resolve = |i: usize| -> Option<RawValue> {
        let e = t(i);
        if e.is_native(NP::None) {
            st.args[i].is_value().then(|| st.args[i].first())
        } else {
            entry(e).and_then(|(ak, v)| (st.args[i] == ak).then_some(v))
        }
    };
    let shape = |p: NP| st.is_native(p) && tail_none(st, p.arity());
    let ints =
        |n: usize| -> Option<Vec<i64>> { (0..n).map(|i| resolve(i).and_then(is_i64)).collect() };
    let code = op.op_type[1].0;
    let is = |o: NO| code == o as u64;
    if is(NO::None) {
        *st == RawSt::none()
    } else if is(NO::EqualFromEntries) || is(NO::NotEqualFromEntries) {
        let p = if is(NO::EqualFromEntries) {
            NP::Equal
        } else {
            NP::NotEqual
        };
        match (shape(p), resolve(0), resolve(1)) {
            (true, Some(a), Some(b)) => (a == b) == is(NO::EqualFromEntries),
            _ => false,
        }
    } else if is(NO::LtFromEntries) || is(NO::LtEqFromEntries) {
        let p = if is(NO::LtFromEntries) {
            NP::Lt
        } else {
            NP::LtEq
        };
        match (shape(p), ints(2)) {
            (true, Some(v)) => {
                if is(NO::LtFromEntries) {
                    v[0] < v[1]
                } else {
                    v[0] <= v[1]
                }
            }
            _ => false,
        }
    } else if is(NO::TransitiveEqualFromStatements) {
        let (a, b) = (t(0), t(1));
        a.is_native(NP::Equal)
            && b.is_native(NP::Equal)
            && (!strict || (tail_none(a, 2) && tail_none(b, 2)))
            && a.args[1] == b.args[0]
            && *st == RawSt::native(NP::Equal, &[a.args[0], b.args[1]])
    } else if is(NO::LtToNotEqual) {
        let a = t(0);
        a.is_native(NP::Lt)
            && (!strict || tail_none(a, 2))
            && *st == RawSt::native(NP::NotEqual, &[a.args[0], a.args[1]])
    } else if is(NO::ContainsFromEntries) {
        match (shape(NP::Contains), resolve(0), resolve(1), resolve(2)) {
            (true, Some(r), Some(k), Some(v)) => fx.aux[op.aux] == Some((r, k, v)),
            _ => false,
        }
    } else if is(NO::SumFromEntries) || is(NO::ProductFromEntries) || is(NO::MaxFromEntries) {
        let (p, res): (NP, fn(i64, i64) -> Option<i64>) = if is(NO::SumFromEntries) {
            (NP::Sum, |a, b| a.checked_add(b))
        } else if is(NO::ProductFromEntries) {
            (NP::Product, |a, b| a.checked_mul(b))
        } else {
            (NP::Max, |a, b| Some(a.max(b)))
        };
        match (shape(p), ints(3)) {
            (true, Some(v)) => res(v[0], v[1]) == Some(v[2]),
            _ => false,
        }
    } else if is(NO::HashFromEntries) {
        match (shape(NP::Hash), resolve(0), resolve(1), resolve(2)) {
            (true, Some(a), Some(b), Some(c)) => {
                c == RawValue::from(hash_tagged(
                    HashDomain::HashOp,
                    &a.0.into_iter().chain(b.0).collect::<Vec<_>>(),
                ))
            }
            _ => false,
        }
    } else if is(NO::ReplaceValueWithEntry) {
        let st_in = t(N_ARGS);
        let mut out = [RawArg::none(); N_ARGS];
        for i in 0..N_ARGS {
            let (e, arg_in) = (t(i), st_in.args[i]);
            out[i] = if e.is_native(NP::None) {
                arg_in
            } else {
                match entry(e) {
                    Some((ak, v))
                        if arg_in.is_value()
                            && arg_in.first() == v
                            && (!strict || i < arity(st_in)) =>
                    {
                        ak
                    }
                    _ => return false,
                }
            };
        }
        *st == RawSt {
            pred: st_in.pred,
            args: out,
        }
    } else {
        // NotContains (no non-existence proof in the aux table), the EC and container-update
        // ops (not built into this circuit), OpenInputStatement, unused and sugar codes.
        false
    }
}

fn model(fx: &Fixture, st: &RawSt, op: &RawOp) -> Verdict {
    if model_with(fx, st, op, true) {
        Verdict::Valid
    } else if model_with(fx, st, op, false) {
        Verdict::KnownH2
    } else {
        Verdict::Invalid
    }
}

fn pick<T: Copy>(rng: &mut StdRng, xs: &[T]) -> T {
    xs[rng.gen_range(0..xs.len())]
}

const CONTAINS_ROWS: [usize; 4] = [1, 2, 3, 8];
const EQUAL_ROWS: [usize; 3] = [4, 5, 9];
const LT_ROWS: [usize; 3] = [6, 7, 11];

fn gen_case(fx: &Fixture, rng: &mut StdRng) -> (RawSt, RawOp) {
    let codes: [u64; 20] = [
        0, 2, 2, 3, 3, 4, 5, 5, 6, 6, 6, 7, 7, 8, 10, 11, 12, 13, 19, 19,
    ];
    let other_codes: [u64; 12] = [1, 9, 14, 15, 16, 17, 18, 20, 21, 22, 1001, 1008];
    let code = if rng.gen_bool(0.93) {
        pick(rng, &codes)
    } else {
        pick(rng, &other_codes)
    };
    let any_row = |rng: &mut StdRng| rng.gen_range(0..TEST_ROW);
    let mut idx = [0usize; N_OP_ARGS];
    for (i, slot) in idx.iter_mut().enumerate() {
        let r: f64 = rng.gen();
        *slot = match code {
            6 => {
                if r < 0.85 {
                    pick(rng, &EQUAL_ROWS)
                } else {
                    any_row(rng)
                }
            }
            7 => {
                if r < 0.85 {
                    pick(rng, &LT_ROWS)
                } else {
                    any_row(rng)
                }
            }
            19 if i == N_ARGS => {
                if r < 0.9 {
                    rng.gen_range(1..TEST_ROW)
                } else {
                    0
                }
            }
            _ => {
                if r < 0.55 {
                    0
                } else if r < 0.9 {
                    pick(rng, &CONTAINS_ROWS)
                } else {
                    any_row(rng)
                }
            }
        };
    }
    let mut op = RawOp::raw(1, code, &idx, 0);
    let t = |i: usize| fx.table[idx[i]];
    let as_ak = |e: RawSt| RawArg::ak(e.args[0].first(), e.args[1].first());
    // Operand `i` the way an honest prover would write it.
    let operand = |rng: &mut StdRng, i: usize| -> RawArg {
        let e = t(i);
        if e.is_native(NP::None) {
            pick(rng, &fx.arg_pool[..10])
        } else {
            as_ak(e)
        }
    };
    let value_of = |a: RawArg| -> Option<i64> {
        let v = if a.is_value() {
            a.first()
        } else {
            fx.aux
                .iter()
                .flatten()
                .find(|(r, k, _)| RawArg::ak(*r, *k) == a)?
                .2
        };
        is_i64(v)
    };
    let mut st = match code {
        0 => RawSt::none(),
        2..=5 => {
            let p = [NP::Equal, NP::NotEqual, NP::LtEq, NP::Lt][code as usize - 2];
            RawSt::native(p, &[operand(rng, 0), operand(rng, 1)])
        }
        6 => RawSt::native(NP::Equal, &[t(0).args[0], t(1).args[1]]),
        7 => RawSt::native(NP::NotEqual, &[t(0).args[0], t(0).args[1]]),
        8 => {
            let e = pick(rng, &CONTAINS_ROWS);
            op.aux = if rng.gen_bool(0.8) {
                fx.base.rows[e - 1].1.aux
            } else {
                rng.gen_range(0..fx.aux.len())
            };
            RawSt::native(NP::Contains, &fx.table[e].args[..3])
        }
        10..=12 => {
            let p = [NP::Sum, NP::Product, NP::Max][code as usize - 10];
            let (a, b) = (operand(rng, 0), operand(rng, 1));
            let c = match (value_of(a), value_of(b)) {
                (Some(x), Some(y)) if rng.gen_bool(0.7) => RawArg::lit(int(match code {
                    10 => x + y,
                    11 => x * y,
                    _ => x.max(y),
                })),
                _ => operand(rng, 2),
            };
            // The third operand is written as a literal, so its op arg must be the None row.
            if c.is_value() {
                op.args[2] = 0;
            }
            RawSt::native(p, &[a, b, c])
        }
        13 => {
            let (a, b) = (RawArg::lit(int(5)), RawArg::lit(int(7)));
            op.args[..3].copy_from_slice(&[0, 0, 0]);
            RawSt::native(NP::Hash, &[a, b, fx.arg_pool[9]])
        }
        19 => {
            let st_in = t(N_ARGS);
            let mut args = st_in.args;
            for (i, arg) in args.iter_mut().enumerate() {
                if !t(i).is_native(NP::None) {
                    *arg = as_ak(t(i));
                }
            }
            RawSt {
                pred: st_in.pred,
                args,
            }
        }
        _ => RawSt::native(pick(rng, &[NP::Equal, NP::None, NP::Lt]), &[]),
    };
    // Perturbations.
    let n_perturb = pick(rng, &[0, 0, 1, 1, 1, 2]);
    for _ in 0..n_perturb {
        match rng.gen_range(0..9) {
            0 => st.pred = pick(rng, &fx.pred_pool).0,
            1 | 2 => st.args[rng.gen_range(0..N_ARGS)] = pick(rng, &fx.arg_pool),
            3 => {
                let (i, j) = (rng.gen_range(0..N_ARGS), rng.gen_range(0..N_ARGS));
                st.args.swap(i, j);
            }
            4 => {
                let i = rng.gen_range(0..44);
                if i < 4 {
                    st.pred[i] += F::ONE;
                } else {
                    st.args[(i - 4) / 8].0[(i - 4) % 8] += F::ONE;
                }
            }
            5 | 6 => op.args[rng.gen_range(0..N_OP_ARGS)] = any_row(rng),
            7 => {
                if rng.gen_bool(0.7) {
                    op.op_type[1] = f(pick(rng, &codes));
                } else {
                    op.op_type[0] = f(pick(rng, &[0, 2, 3, 4]));
                }
            }
            _ => op.aux = rng.gen_range(0..fx.aux.len()),
        }
    }
    (st, op)
}

fn differential(seed: u64, n: usize) {
    let fx = fixture();
    let mut rng = StdRng::seed_from_u64(seed);
    let (mut accepted, mut known_h2, mut rejected, mut confirmed_by_proof) = (0, 0, 0, 0);
    for case in 0..n {
        let (st, op) = gen_case(&fx, &mut rng);
        let verdict = model(&fx, &st, &op);
        let mut w = fx.base.clone();
        w.rows.push((st, op));
        let pw = fx.h.witness(&w);
        // Witness generation catches violated copy constraints, but not range checks: when it
        // succeeds, a real proof decides. Model-valid cases are only proved now and then.
        let circuit_accepts = if !fx.h.witness_generates(&pw) {
            false
        } else if verdict == Verdict::Valid && case % 8 != 0 {
            true
        } else {
            confirmed_by_proof += 1;
            fx.h.run_pw(pw).is_ok()
        };
        match (verdict, circuit_accepts) {
            (Verdict::Valid, true) => accepted += 1,
            (Verdict::KnownH2, true) => known_h2 += 1,
            (Verdict::Invalid, false) => rejected += 1,
            (Verdict::Invalid, true) => panic!(
                "SOUNDNESS: the circuit accepts what the spec model rejects (seed {seed}, case \
                 {case}):\n{st:?}\n{op:?}"
            ),
            (_, false) => panic!(
                "the circuit rejects what the model accepts as {verdict:?} (seed {seed}, case \
                 {case}):\n{st:?}\n{op:?}"
            ),
        }
    }
    println!(
        "seed {seed}: {n} cases: {accepted} valid and accepted, {known_h2} accepted only through \
         known H2, {rejected} invalid and rejected; {confirmed_by_proof} decided by a real proof"
    );
    // The generator must reach both sides often enough for the comparison to mean something.
    assert!(accepted > n / 10 && rejected > n / 10);
    // H2 is fixed by the argument-kind encoding: nothing is accepted only through it.
    assert_eq!(known_h2, 0, "accepted only through the known H2 behaviour");
}

#[test]
fn evidence_op_machinery_matches_spec_model_seed_1() {
    differential(1, 4000);
}

#[test]
fn evidence_op_machinery_matches_spec_model_seed_2() {
    differential(2, 4000);
}

/// Every op type against a few statements: only the intended `(1, code)` justifies a row.
#[test]
fn evidence_op_type_gating_sweep() {
    let fx = fixture();
    let lit = |x: i64| RawArg::lit(int(x));
    let statements = [
        RawSt::native(NP::Equal, &[lit(1), lit(2)]),    // false
        RawSt::native(NP::NotEqual, &[lit(5), lit(5)]), // false
        RawSt::native(NP::Lt, &[lit(7), lit(5)]),       // false
        RawSt::native(NP::None, &[lit(5)]),             // None with an arg
        RawSt::native(NP::False, &[]),
        RawSt::native(NP::Equal, &[lit(5), lit(5)]), // true: only (1, EqualFromEntries)
        RawSt::none(),                               // true: only (1, None)
        fx.table[4],                                 // a copy of row 4: only Replace / Equal
        // Equal(d["k"], d["k"]): only TransitiveEqual of rows 4 and 5 (or Equal with entries)
        RawSt::native(NP::Equal, &[fx.table[4].args[0], fx.table[5].args[1]]),
    ];
    let idx_sets: [[usize; N_OP_ARGS]; 3] =
        [[0; N_OP_ARGS], [4, 5, 0, 0, 0, 4], [6, 1, 8, 0, 0, 0]];
    let (mut accepted, mut rejected) = (0, 0);
    let mut accepted_types = std::collections::BTreeSet::new();
    for prefix in 0..=5u64 {
        for code in (0..=24u64).chain(1001..=1014) {
            for st in &statements {
                for idx in &idx_sets {
                    let op = RawOp::raw(prefix, code, idx, 0);
                    let verdict = model(&fx, st, &op);
                    let mut w = fx.base.clone();
                    w.rows.push((*st, op));
                    let pw = fx.h.witness(&w);
                    let ok = fx.h.witness_generates(&pw) && fx.h.run_pw(pw).is_ok();
                    assert_eq!(
                        ok,
                        verdict != Verdict::Invalid,
                        "prefix {prefix}, code {code}, {st:?}, {idx:?}"
                    );
                    if ok {
                        accepted += 1;
                        accepted_types.insert((prefix, code));
                    } else {
                        rejected += 1;
                    }
                }
            }
        }
    }
    println!("{accepted} accepted, {rejected} rejected; accepting op types: {accepted_types:?}");
    // Only native None, EqualFromEntries, TransitiveEqualFromStatements and
    // ReplaceValueWithEntry can justify one of these statements.
    assert_eq!(
        accepted_types.into_iter().collect::<Vec<_>>(),
        vec![(1, 0), (1, 2), (1, 6), (1, 19)]
    );

    // Malleability only: the 4 trailing elements of a native op type are unconstrained.
    let mut op = RawOp::native(NO::EqualFromEntries, &[], 0);
    op.op_type[2..].copy_from_slice(&[f(9), f(9), f(9), f(9)]);
    let mut w = fx.base.clone();
    w.rows.push((statements[5], op));
    fx.h.run(&w).expect("trailing op-type elements are free");
}
