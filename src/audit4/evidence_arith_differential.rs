//! # Area `arith`: differential test of the value operations against the spec (no finding)
//!
//! This is not a PoC. The tests **pass while the circuit agrees with the spec**: for every case
//! `verify_operation_circuit` (through the crate's `operation_verify` test helper, which builds
//! the operation circuit, proves and verifies) must accept exactly when the statement is true
//! under `Security/Invariants/pod2.md`, "Operations > Native":
//!
//! - `Equal a b` iff `a = b` (as 4-element raw values), `NotEqual a b` iff `a != b`;
//! - `Lt` / `LtEq` iff both are Ints and `a < b` / `a <= b` as i64;
//! - `Sum` / `Product` iff all three are Ints and `c = a + b` / `c = a * b` **without overflow**;
//! - `Max` iff all three are Ints and `c = max(a, b)`;
//! - `Hash a b c` iff `c = Poseidon(a ‖ b)`.
//!
//! "Int" means the canonical encoding `[lo, hi, 0, p-1]` with `lo, hi < 2^32`. The oracle in
//! this file ([`spec`]) is written from the spec and shares no code with
//! `middleware/operation.rs` or with the circuit.
//!
//! What the cases cover, unlike a table of honest i64 pairs:
//! - operands a **malicious prover** could put in a statement: limbs `>= 2^32`, limbs that are
//!   "negative" field elements, a decomposition `(lo + 2^32, hi - 1)` of the same number, a
//!   missing or wrong Int tag, a nonzero third element, the empty value, random raw values;
//! - results chosen to tempt a missing check: the wrapping result of an overflow, the limb-wise
//!   field sum, a malformed encoding of the right result, `Max(x, x, x)` for a non-Int `x`
//!   (the f05 shape);
//! - every operand either as a literal or through an entry (`Contains(root, key, value)` and an
//!   anchored key in the statement), chosen at random per operand;
//! - products and sums right at the i64 overflow boundary.
//!
//! The second test runs every operation code of this area against every predicate of this
//! area, to check the op-code / predicate gating: a statement is only accepted through its own
//! operation. The third test checks operand shapes that must be rejected.
//!
//! About 3900 circuits are built and proved (~1 minute in release). While the loops run, a
//! process-wide silent panic hook is installed, so the panic messages of other tests running at
//! the same time may be hidden.
//!
//! ```text
//! cargo test --release --features mock --lib audit4::evidence_arith_differential -- --test-threads=2
//! ```
//!
//! `AUDIT4_ARITH_CASES=<n>` changes the number of random cases per predicate (default 400).

use std::panic::{self, catch_unwind, AssertUnwindSafe};

use plonky2::{
    field::types::{Field, PrimeField64},
    hash::poseidon::PoseidonHash,
    plonk::config::Hasher,
};
use rand::{Rng, SeedableRng};
use rand_chacha::ChaCha8Rng;

use crate::{
    backends::plonky2::{
        circuits::mainpod::tests::{operation_verify, Aux},
        mainpod::{self, OperationArg, OperationAux},
    },
    middleware::{
        AnchoredKey, Hash, Key, NativeOperation as Op, NativePredicate as Pred, OperationType,
        Predicate, RawValue, StatementArg, Value, F,
    },
};

/// Goldilocks modulus.
const P: u64 = 0xFFFF_FFFF_0000_0001;
/// `VALUE_INT_TAG` = -1.
const TAG: u64 = P - 1;
const B32: u64 = 1 << 32;

/// A raw value as canonical field representatives.
type Raw = [u64; 4];

const PREDS: [Pred; 8] = [
    Pred::Equal,
    Pred::NotEqual,
    Pred::LtEq,
    Pred::Lt,
    Pred::Sum,
    Pred::Product,
    Pred::Max,
    Pred::Hash,
];

fn op_of(pred: Pred) -> Op {
    match pred {
        Pred::Equal => Op::EqualFromEntries,
        Pred::NotEqual => Op::NotEqualFromEntries,
        Pred::LtEq => Op::LtEqFromEntries,
        Pred::Lt => Op::LtFromEntries,
        Pred::Sum => Op::SumFromEntries,
        Pred::Product => Op::ProductFromEntries,
        Pred::Max => Op::MaxFromEntries,
        Pred::Hash => Op::HashFromEntries,
        _ => unreachable!(),
    }
}

//
// Spec oracle
//

fn int(v: i64) -> Raw {
    [(v as u64) & 0xffff_ffff, (v as u64) >> 32, 0, TAG]
}

/// The i64 a raw value stands for, if it is a canonical Int.
fn as_int(r: &Raw) -> Option<i64> {
    (r[2] == 0 && r[3] == TAG && r[0] < B32 && r[1] < B32).then(|| ((r[1] << 32) | r[0]) as i64)
}

fn hash2(a: &Raw, b: &Raw) -> Raw {
    let input: Vec<F> = a
        .iter()
        .chain(b.iter())
        .map(|x| F::from_canonical_u64(*x))
        .collect();
    PoseidonHash::hash_no_pad(&input)
        .elements
        .map(|e| e.to_canonical_u64())
}

fn ints3(a: &Raw, b: &Raw, c: &Raw) -> Option<(i64, i64, i64)> {
    Some((as_int(a)?, as_int(b)?, as_int(c)?))
}

/// Truth of `pred(args)` according to `pod2.md`.
fn spec(pred: Pred, args: &[Raw]) -> bool {
    match (pred, args) {
        (Pred::Equal, [a, b]) => a == b,
        (Pred::NotEqual, [a, b]) => a != b,
        (Pred::Lt, [a, b]) => matches!((as_int(a), as_int(b)), (Some(x), Some(y)) if x < y),
        (Pred::LtEq, [a, b]) => matches!((as_int(a), as_int(b)), (Some(x), Some(y)) if x <= y),
        (Pred::Sum, [a, b, c]) => {
            matches!(ints3(a, b, c), Some((x, y, z)) if x.checked_add(y) == Some(z))
        }
        (Pred::Product, [a, b, c]) => {
            matches!(ints3(a, b, c), Some((x, y, z)) if x.checked_mul(y) == Some(z))
        }
        (Pred::Max, [a, b, c]) => matches!(ints3(a, b, c), Some((x, y, z)) if z == x.max(y)),
        (Pred::Hash, [a, b, c]) => *c == hash2(a, b),
        _ => false,
    }
}

//
// Circuit side
//

#[derive(Clone, Copy, Debug)]
struct Operand {
    raw: Raw,
    /// Resolve through `Contains(root, key, raw)` and an anchored key instead of a literal.
    entry: bool,
}

fn value(raw: &Raw) -> Value {
    Value::from(RawValue(raw.map(F::from_canonical_u64)))
}

fn lit(raw: &Raw) -> StatementArg {
    StatementArg::Literal(value(raw))
}

fn entry_root(i: usize) -> Hash {
    Hash([
        F::from_canonical_u64(0xD1C7 + i as u64),
        F::from_canonical_u64(11),
        F::from_canonical_u64(22),
        F::from_canonical_u64(33),
    ])
}

/// `Contains(root_i, "k<i>", raw)` and the anchored key that points at it.
fn entry(i: usize, raw: &Raw) -> (mainpod::Statement, StatementArg) {
    let root = entry_root(i);
    let key = Key::new(format!("k{i}"));
    let contains = mainpod::Statement(
        Predicate::Native(Pred::Contains),
        vec![
            StatementArg::Literal(Value::from(root)),
            StatementArg::Literal(Value::from(key.raw())),
            lit(raw),
        ],
    );
    (contains, StatementArg::Key(AnchoredKey::new(root, key)))
}

/// Builds the circuit, proves and verifies. A panic or an error is a rejection.
fn run(st: mainpod::Statement, op: mainpod::Operation, prev: Vec<mainpod::Statement>) -> bool {
    matches!(
        catch_unwind(AssertUnwindSafe(|| operation_verify(
            st,
            op,
            prev,
            Aux::default()
        ))),
        Ok(Ok(()))
    )
}

fn accepts(op: Op, pred: Pred, operands: &[Operand]) -> bool {
    let mut prev = vec![mainpod::Statement::none()];
    let mut st_args = Vec::new();
    let mut op_args = Vec::new();
    for (i, operand) in operands.iter().enumerate() {
        if operand.entry {
            let (contains, ak) = entry(i, &operand.raw);
            prev.push(contains);
            st_args.push(ak);
            op_args.push(OperationArg::Index(prev.len() - 1));
        } else {
            st_args.push(lit(&operand.raw));
            op_args.push(OperationArg::Index(0));
        }
    }
    run(
        mainpod::Statement(Predicate::Native(pred), st_args),
        mainpod::Operation(OperationType::Native(op), op_args, OperationAux::None),
        prev,
    )
}

/// Runs `f` with a silent panic hook: rejected witnesses panic or error thousands of times.
fn quietly<T>(f: impl FnOnce() -> T) -> T {
    let hook = panic::take_hook();
    panic::set_hook(Box::new(|_| {}));
    let out = catch_unwind(AssertUnwindSafe(f));
    panic::set_hook(hook);
    match out {
        Ok(v) => v,
        Err(e) => panic::resume_unwind(e),
    }
}

//
// Case generation
//

const BOUNDARY: [i64; 27] = [
    i64::MIN,
    i64::MIN + 1,
    -(1 << 62),
    -(1 << 32) - 1,
    -(1 << 32),
    -(1 << 32) + 1,
    -(1 << 31) - 1,
    -(1 << 31),
    -(1 << 31) + 1,
    -3037000500,
    -3037000499,
    -2,
    -1,
    0,
    1,
    2,
    3037000499,
    3037000500,
    (1 << 31) - 1,
    1 << 31,
    (1 << 31) + 1,
    (1 << 32) - 1,
    1 << 32,
    (1 << 32) + 1,
    1 << 62,
    i64::MAX - 1,
    i64::MAX,
];

fn gen_i64(rng: &mut ChaCha8Rng) -> i64 {
    match rng.gen_range(0..5) {
        0 => BOUNDARY[rng.gen_range(0..BOUNDARY.len())],
        1 => rng.gen::<i64>(),
        2 => rng.gen_range(-20..=20),
        3 => rng.gen::<i32>() as i64,
        // Around the limb boundaries.
        _ => (rng.gen_range(-3i64..=3) << 32).wrapping_add(rng.gen_range(-2..=2)),
    }
}

/// A value that is **not** an Int, but that a circuit with a missing check could take for `v`.
fn malform(v: i64, rng: &mut ChaCha8Rng) -> Raw {
    let [lo, hi, _, _] = int(v);
    let raw = match rng.gen_range(0..12) {
        // Tag and third element.
        0 => [lo, hi, 0, 0],
        1 => [lo, hi, 1, TAG],
        2 => [lo, hi, 0, TAG - 1],
        3 => [lo, hi, 0, 1],
        4 => [lo, hi, TAG, 0],
        5 => [lo, hi, 1 + rng.gen::<u64>() % (P - 1), rng.gen::<u64>() % P],
        // Same `lo + 2^32 * hi` over the field, limbs out of range.
        6 => [lo + B32, (hi + P - 1) % P, 0, TAG],
        7 => [lo + P - B32, hi + 1, 0, TAG],
        // Limbs out of range.
        8 => [P - 1 - lo, hi, 0, TAG],
        9 => [lo, P - 1 - hi, 0, TAG],
        10 => [lo, hi + B32, 0, TAG],
        _ => [lo + B32, hi, 0, TAG],
    };
    assert!(as_int(&raw).is_none());
    raw
}

fn gen_value(rng: &mut ChaCha8Rng) -> Raw {
    match rng.gen_range(0..20) {
        0..=12 => int(gen_i64(rng)),
        13..=17 => {
            let v = gen_i64(rng);
            malform(v, rng)
        }
        18 => [0; 4],
        _ => [(); 4].map(|_| rng.gen::<u64>() % P),
    }
}

/// What a circuit that only looks at the two limbs would compute with: `lo + 2^32 * hi` mod
/// 2^64, as i64. For an Int this is its value.
fn naive(r: &Raw) -> i64 {
    (r[0] as u128 + ((r[1] as u128) << 32)) as u64 as i64
}

fn clamp(x: i128) -> i64 {
    x.clamp(i64::MIN as i128, i64::MAX as i128) as i64
}

fn pm1(rng: &mut ChaCha8Rng) -> i64 {
    if rng.gen() {
        1
    } else {
        -1
    }
}

/// One random case for `pred`: the operands' raw values.
fn gen_case(pred: Pred, rng: &mut ChaCha8Rng) -> Vec<Raw> {
    let a = gen_value(rng);
    let x = naive(&a);
    match pred {
        Pred::Equal | Pred::NotEqual => {
            let b = match rng.gen_range(0..20) {
                0..=8 => a,
                // The same number in another encoding.
                9..=11 => malform(x, rng),
                12 => int(x),
                _ => gen_value(rng),
            };
            vec![a, b]
        }
        Pred::Lt | Pred::LtEq => {
            let b = match rng.gen_range(0..20) {
                0..=3 => a,
                4..=7 => int(x.wrapping_add(pm1(rng))),
                8..=9 => int(x.wrapping_add(pm1(rng) << 32)),
                10..=11 => int(x.wrapping_neg()),
                12..=13 => malform(x.wrapping_add(1), rng),
                _ => gen_value(rng),
            };
            vec![a, b]
        }
        Pred::Sum | Pred::Product => {
            let is_sum = pred == Pred::Sum;
            // Second operand: often right at the overflow boundary.
            let b = match rng.gen_range(0..20) {
                0..=6 => {
                    let bound = if rng.gen() { i64::MAX } else { i64::MIN } as i128;
                    let d = rng.gen_range(-1i128..=1);
                    if is_sum {
                        int(clamp(bound - x as i128 + d))
                    } else if x != 0 {
                        int(clamp(bound / x as i128 + d))
                    } else {
                        int(gen_i64(rng))
                    }
                }
                7..=9 => int(rng.gen_range(-3..=3)),
                _ => gen_value(rng),
            };
            let y = naive(&b);
            let wrapped = if is_sum {
                x.wrapping_add(y)
            } else {
                x.wrapping_mul(y)
            };
            let c = match rng.gen_range(0..20) {
                // The right result when there is no overflow, the wrapped one otherwise.
                0..=9 => int(wrapped),
                10..=11 => int(wrapped.wrapping_add(pm1(rng))),
                12..=13 => malform(wrapped, rng),
                14 => a,
                15 => b,
                // Limb-wise field arithmetic without carries.
                16..=17 => {
                    let f = |i: usize| {
                        let (p, q) = (a[i] as u128, b[i] as u128);
                        (if is_sum { p + q } else { p * q } % P as u128) as u64
                    };
                    [f(0), f(1), 0, TAG]
                }
                _ => gen_value(rng),
            };
            vec![a, b, c]
        }
        Pred::Max => {
            let b = match rng.gen_range(0..20) {
                0..=4 => a,
                5..=7 => int(x.wrapping_add(pm1(rng))),
                8..=9 => malform(x, rng),
                _ => gen_value(rng),
            };
            let y = naive(&b);
            let (hi, lo) = if x >= y { (a, b) } else { (b, a) };
            let c = match rng.gen_range(0..20) {
                0..=7 => hi,
                8..=10 => lo,
                11..=12 => int(x.max(y)),
                13..=14 => malform(x.max(y), rng),
                15..=16 => int(x.max(y).wrapping_add(pm1(rng))),
                _ => gen_value(rng),
            };
            vec![a, b, c]
        }
        Pred::Hash => {
            let b = gen_value(rng);
            let h = hash2(&a, &b);
            let c = match rng.gen_range(0..20) {
                0..=9 => h,
                10..=12 => hash2(&b, &a),
                13..=15 => {
                    let mut h = h;
                    let i = rng.gen_range(0..4);
                    h[i] = (h[i] + 1) % P;
                    h
                }
                16 => a,
                17 => hash2(&a, &a),
                _ => gen_value(rng),
            };
            vec![a, b, c]
        }
        _ => unreachable!(),
    }
}

fn cases_per_pred() -> usize {
    std::env::var("AUDIT4_ARITH_CASES")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(400)
}

/// Random and boundary operands, well formed or not, literal or through entries: the circuit
/// accepts iff the spec says the statement is true.
#[test]
fn circuit_accepts_iff_spec_true() {
    let n = cases_per_pred();
    let mut rng = ChaCha8Rng::seed_from_u64(0xA4_17);
    let mut wrong = Vec::new();
    let mut summary = Vec::new();
    quietly(|| {
        for pred in PREDS {
            let (mut n_true, mut n_false, mut n_entries, mut n_malformed) = (0, 0, 0, 0);
            for _ in 0..n {
                let raws = gen_case(pred, &mut rng);
                let operands: Vec<Operand> = raws
                    .iter()
                    .map(|raw| Operand {
                        raw: *raw,
                        entry: rng.gen_range(0..4) == 0,
                    })
                    .collect();
                let expected = spec(pred, &raws);
                let got = accepts(op_of(pred), pred, &operands);
                if expected {
                    n_true += 1;
                } else {
                    n_false += 1;
                }
                n_entries += operands.iter().filter(|o| o.entry).count();
                n_malformed += raws.iter().filter(|r| as_int(r).is_none()).count();
                if expected != got && wrong.len() < 20 {
                    wrong.push(format!(
                        "{pred:?}: spec says {expected}, circuit says {got}: {operands:x?}"
                    ));
                }
            }
            summary.push(format!(
                "{pred:?}: {n_true} true, {n_false} false, {n_entries} operands through \
                 entries, {n_malformed} non-Int operands"
            ));
            // The test must not be vacuous in either direction.
            assert!(n_true >= n / 8, "{pred:?}: too few true cases ({n_true})");
            assert!(
                n_false >= n / 8,
                "{pred:?}: too few false cases ({n_false})"
            );
        }
    });
    println!("{}", summary.join("\n"));
    assert!(
        wrong.is_empty(),
        "the circuit disagrees with the spec:\n{}",
        wrong.join("\n")
    );
}

/// Every operation code of this area against every predicate of this area: a statement is only
/// accepted through the operation that belongs to its predicate, and only when it is true.
/// This is what stops, e.g., `LtEqFromEntries` from producing `Lt(3, 3)`, `EqualFromEntries`
/// from producing `NotEqual(3, 3)`, or `MaxFromEntries` from producing `Sum(3, 4, 4)`.
#[test]
fn op_code_and_predicate_are_bound() {
    let h = hash2(&int(3), &int(4));
    // Operand triples that are true for at least one 3-ary predicate each, and pairs that
    // cover <, = and > for the 2-ary ones.
    let pairs = [
        [int(3), int(3)],
        [int(3), int(4)],
        [int(4), int(3)],
        [int(-1), int(0)],
    ];
    let triples = [
        [int(3), int(4), int(7)],  // Sum
        [int(3), int(4), int(12)], // Product
        [int(3), int(4), int(4)],  // Max
        [int(2), int(2), int(4)],  // Sum and Product
        [int(0), int(0), int(0)],  // Sum, Product and Max
        [int(3), int(4), h],       // Hash
    ];
    let ops: Vec<Op> = PREDS.iter().map(|p| op_of(*p)).chain([Op::None]).collect();
    let mut wrong = Vec::new();
    let mut accepted = 0;
    quietly(|| {
        for pred in PREDS {
            let cases: Vec<Vec<Raw>> = if pred.arity() == 2 {
                pairs.iter().map(|c| c.to_vec()).collect()
            } else {
                triples.iter().map(|c| c.to_vec()).collect()
            };
            for raws in cases {
                for &op in &ops {
                    for entry in [false, true] {
                        let operands: Vec<Operand> = raws
                            .iter()
                            .map(|raw| Operand { raw: *raw, entry })
                            .collect();
                        let expected = op == op_of(pred) && spec(pred, &raws);
                        let got = accepts(op, pred, &operands);
                        accepted += got as usize;
                        if expected != got {
                            wrong.push(format!(
                                "{op:?} -> {pred:?}{raws:x?} (entries: {entry}): expected \
                                 {expected}, got {got}"
                            ));
                        }
                    }
                }
            }
        }
    });
    assert!(accepted > 20, "no positive cases ran");
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

/// Operand shapes that must not resolve to a value.
#[test]
fn malformed_operand_shapes_are_rejected() {
    let none = || mainpod::Statement::none();
    let st =
        |pred: Pred, args: Vec<StatementArg>| mainpod::Statement(Predicate::Native(pred), args);
    let op = |op: Op, args: &[usize]| {
        mainpod::Operation(
            OperationType::Native(op),
            args.iter().map(|i| OperationArg::Index(*i)).collect(),
            OperationAux::None,
        )
    };
    let five = int(5);
    let (contains, ak) = entry(0, &five);
    let root = entry_root(0);
    let mut cases: Vec<(&str, bool, bool)> = Vec::new();
    quietly(|| {
        // Baseline: the entry resolves.
        cases.push((
            "Equal(root[k], 5) through Contains(root, k, 5)",
            true,
            run(
                st(Pred::Equal, vec![ak.clone(), lit(&five)]),
                op(Op::EqualFromEntries, &[1, 0]),
                vec![none(), contains.clone()],
            ),
        ));
        // An anchored key in the statement, but the operation argument is the None statement:
        // nothing backs the value.
        cases.push((
            "anchored key with no Contains behind it",
            false,
            run(
                st(Pred::Equal, vec![ak.clone(), ak.clone()]),
                op(Op::EqualFromEntries, &[0, 0]),
                vec![none(), contains.clone()],
            ),
        ));
        // The statement shows a literal, the operation argument is a Contains with another value.
        cases.push((
            "literal 6 backed by Contains(root, k, 5)",
            false,
            run(
                st(Pred::Lt, vec![lit(&int(6)), lit(&int(7))]),
                op(Op::LtFromEntries, &[1, 0]),
                vec![none(), contains.clone()],
            ),
        ));
        // `AnchoredKey(root, 0)` encodes like `Literal(root)`. With a `Contains(root, 0, 5)`
        // statement the prover would get `Equal(root, 5)` for a root that is not 5.
        let zero_key_contains = st(
            Pred::Contains,
            vec![
                StatementArg::Literal(Value::from(root)),
                lit(&[0; 4]),
                lit(&five),
            ],
        );
        cases.push((
            "Equal(Literal(root), 5) through Contains(root, 0, 5)",
            false,
            run(
                st(
                    Pred::Equal,
                    vec![StatementArg::Literal(Value::from(root)), lit(&five)],
                ),
                op(Op::EqualFromEntries, &[1, 0]),
                vec![none(), zero_key_contains],
            ),
        ));
        // The entry must be a Contains statement: the same arguments under other predicates
        // don't resolve.
        for pred in [
            Pred::NotContains,
            Pred::Equal,
            Pred::Hash,
            Pred::Sum,
            Pred::None,
        ] {
            let fake = mainpod::Statement(Predicate::Native(pred), contains.1.clone());
            cases.push((
                "entry that is not a Contains statement",
                false,
                run(
                    st(Pred::Equal, vec![ak.clone(), lit(&five)]),
                    op(Op::EqualFromEntries, &[1, 0]),
                    vec![none(), fake],
                ),
            ));
        }
        // A Contains whose value argument is itself an anchored key is not a value.
        let (_, ak2) = entry(1, &five);
        let nested = st(
            Pred::Contains,
            vec![contains.1[0].clone(), contains.1[1].clone(), ak2],
        );
        cases.push((
            "Contains(root, k, other[k2]) used as an entry",
            false,
            run(
                st(Pred::Equal, vec![ak.clone(), lit(&five)]),
                op(Op::EqualFromEntries, &[1, 0]),
                vec![none(), nested],
            ),
        ));
        // Extra arguments after the operands.
        cases.push((
            "Equal(5, 5, 5)",
            false,
            run(
                st(Pred::Equal, vec![lit(&five), lit(&five), lit(&five)]),
                op(Op::EqualFromEntries, &[0, 0]),
                vec![none()],
            ),
        ));
        cases.push((
            "Sum(2, 3, 5, 5)",
            false,
            run(
                st(
                    Pred::Sum,
                    vec![lit(&int(2)), lit(&int(3)), lit(&five), lit(&five)],
                ),
                op(Op::SumFromEntries, &[0, 0, 0]),
                vec![none()],
            ),
        ));
        cases.push((
            "Lt(2, 3, root[k])",
            false,
            run(
                st(Pred::Lt, vec![lit(&int(2)), lit(&int(3)), ak.clone()]),
                op(Op::LtFromEntries, &[0, 0, 1]),
                vec![none(), contains.clone()],
            ),
        ));
        // A missing operand is the empty value, not an Int.
        cases.push((
            "Lt(2) with the second operand missing",
            false,
            run(
                st(Pred::Lt, vec![lit(&int(2))]),
                op(Op::LtFromEntries, &[0, 0]),
                vec![none()],
            ),
        ));
        cases.push((
            "Sum(0, 0) with the result missing",
            false,
            run(
                st(Pred::Sum, vec![lit(&int(0)), lit(&int(0))]),
                op(Op::SumFromEntries, &[0, 0, 0]),
                vec![none()],
            ),
        ));
    });
    let wrong: Vec<_> = cases.iter().filter(|(_, e, g)| e != g).collect();
    assert!(wrong.is_empty(), "(case, expected, got): {wrong:?}");
}
