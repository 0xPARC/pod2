//! # Evidence (area `custom`): `make_custom_statement_circuit` equals a reference model
//!
//! ## What is checked
//!
//! `make_custom_statement_circuit` (`src/backends/plonky2/circuits/mainpod/mod.rs`) is the gadget
//! that decides whether a custom predicate, a wildcard assignment and a list of operation-argument
//! statements derive a `Custom(batch_id, index)(args…)` statement. This test drives the gadget with
//! **raw field elements** (not with the typed native structs), so it also covers encodings the
//! native code can't produce: unknown template-arg prefixes, unknown predicate-or-wildcard
//! prefixes, junk in unused template fields, a zero anchored key, `None` versus the empty value.
//!
//! The reference model below is a direct transcription of the semantics in `pod2.md`
//! ("Custom Predicates") at the encoding level:
//!
//! - template predicate: prefix `0` means "this predicate hash", anything else means "the
//!   predicate hash is the value of wildcard `data[0]`";
//! - template arg: `1` literal, `2` anchored key `(wildcard value, key)`, `3` wildcard value,
//!   anything else `None`;
//! - AND: all 5 instantiated templates equal op args `0..5`; OR: at least one does;
//! - the output is `Custom(id, index)` applied to the first `args_len` wildcards, `None` after.
//!
//! Statements are compared in their circuit layout: the predicate hash, then per argument its 8
//! elements and its two kind bits (`present`, `key`): `None` is `(0, 0)`, a literal or wildcard
//! value `(1, 0)` and an anchored key `(1, 1)`. An operand whose kind fields aren't bits is
//! rejected (they are boolean-checked).
//!
//! For 600 random cases (honest instantiations and seven kinds of mutation) the circuit accepts
//! exactly when the model does, and the statement / operation type it outputs are the model's.
//! Dedicated cases check that a non-boolean conjunction flag and `args_len > 5` are rejected.
//!
//! ## Why it matters
//!
//! Together with the hash binding of the predicate to `(batch_id, index)` (see
//! `evidence_custom_mainpod_link`), this is the constraint set behind the two "Custom Predicates"
//! bullets of `pod2.md`. The same code is in DO's pin `331a1145` (`git diff 331a1145 HEAD` shows
//! only a visibility change in this gadget).

use plonky2::{
    field::types::{Field, PrimeField64},
    iop::witness::{PartialWitness, WitnessWrite},
    plonk::circuit_data::CircuitConfig,
};
use rand::{Rng, SeedableRng};
use rand_chacha::ChaCha20Rng;

use crate::{
    backends::plonky2::{
        basetypes::{CircuitBuilder, CircuitData, C, F},
        circuits::{
            common::{
                CircuitBuilderPod, CustomPredicateEntryTarget, Flattenable, StatementTarget,
                ValueTarget,
            },
            mainpod::make_custom_statement_circuit,
        },
    },
    middleware::{hash_tagged, HashDomain, NativePredicate, Params, Predicate, BASE_PARAMS},
};

const N_TMPL: usize = 5; // max_custom_predicate_arity
const N_ARGS: usize = 5; // max_statement_args
const N_WC: usize = 8; // max_custom_predicate_wildcards (default params)
const N_OP_ARGS: usize = 6; // max_operation_args
const ARG_LEN: usize = 8 + 2; // elements + kind bits
const ST_LEN: usize = 4 + N_ARGS * ARG_LEN;

type V = [F; 4];

#[derive(Clone, Debug)]
pub(super) struct RawTmpl {
    pub pred: [F; 5],
    pub args: [[F; 9]; N_ARGS],
}

#[derive(Clone, Debug)]
pub(super) struct RawCase {
    pub id: V,
    pub index: F,
    pub conj: F,
    pub args_len: F,
    pub tmpls: Vec<RawTmpl>,
    pub wc: [V; N_WC],
    pub op_args: Vec<[F; ST_LEN]>,
}

pub(super) struct Gadget {
    data: CircuitData,
    cp: CustomPredicateEntryTarget,
    op_args: Vec<StatementTarget>,
    args: Vec<ValueTarget>,
}

impl Gadget {
    pub(super) fn new(params: &Params) -> Self {
        assert_eq!(params.max_custom_predicate_wildcards, N_WC);
        assert_eq!(BASE_PARAMS.max_custom_predicate_arity, N_TMPL);
        assert_eq!(BASE_PARAMS.max_statement_args, N_ARGS);
        assert_eq!(BASE_PARAMS.max_operation_args, N_OP_ARGS);
        let mut builder = CircuitBuilder::new(CircuitConfig::standard_recursion_config());
        let cp = builder.add_virtual_custom_predicate_entry();
        let op_args: Vec<_> = (0..N_OP_ARGS)
            .map(|_| builder.add_virtual_statement(false))
            .collect();
        let args: Vec<_> = (0..N_WC).map(|_| builder.add_virtual_value()).collect();
        let (st, op_type) =
            make_custom_statement_circuit(params, &mut builder, &cp, &op_args, &args).unwrap();
        builder.register_public_inputs(&st.flatten());
        builder.register_public_inputs(&op_type.elements);
        Self {
            data: builder.build::<C>(),
            cp,
            op_args,
            args,
        }
    }

    /// Returns the gadget's outputs (statement ‖ op type) if the witness satisfies the circuit.
    pub(super) fn run(&self, case: &RawCase) -> Option<Vec<F>> {
        let mut pw = PartialWitness::<F>::new();
        pw.set_target_arr(&self.cp.id.elements, &case.id).unwrap();
        pw.set_target(self.cp.index, case.index).unwrap();
        pw.set_target(self.cp.predicate.conjunction.target, case.conj)
            .unwrap();
        pw.set_target(self.cp.predicate.args_len, case.args_len)
            .unwrap();
        for (t, raw) in self.cp.predicate.statements.iter().zip(&case.tmpls) {
            pw.set_target_arr(&t.pred_hash_or_wc().elements, &raw.pred)
                .unwrap();
            for (at, araw) in t.args.iter().zip(&raw.args) {
                pw.set_target_arr(&at.elements, araw).unwrap();
            }
        }
        for (t, raw) in self.op_args.iter().zip(&case.op_args) {
            pw.set_target_arr(&t.flatten(), raw).unwrap();
        }
        for (t, raw) in self.args.iter().zip(&case.wc) {
            pw.set_target_arr(&t.elements, raw).unwrap();
        }
        let proof = self.data.prove(pw).ok()?;
        let public_inputs = proof.public_inputs.clone();
        self.data.verify(proof).ok()?;
        Some(public_inputs)
    }
}

/// Instantiated statement of template `t` under the wildcard assignment, or `None` when a used
/// wildcard index is out of range (the random-access gate can't be satisfied then).
pub(super) fn model_tmpl(t: &RawTmpl, wc: &[V; N_WC]) -> Option<[F; ST_LEN]> {
    let idx = |f: F| -> Option<usize> {
        let i = f.to_canonical_u64();
        (i < N_WC as u64).then_some(i as usize)
    };
    let mut st = [F::ZERO; ST_LEN];
    let pred_hash: V = if t.pred[0] == F::ZERO {
        [t.pred[1], t.pred[2], t.pred[3], t.pred[4]]
    } else {
        wc[idx(t.pred[1])?]
    };
    st[..4].copy_from_slice(&pred_hash);
    for (j, a) in t.args.iter().enumerate() {
        let (first, second, kind): (V, V, [F; 2]) = match a[0].to_canonical_u64() {
            1 => ([a[1], a[2], a[3], a[4]], [F::ZERO; 4], [F::ONE, F::ZERO]),
            2 => (wc[idx(a[1])?], [a[5], a[6], a[7], a[8]], [F::ONE, F::ONE]),
            3 => (wc[idx(a[1])?], [F::ZERO; 4], [F::ONE, F::ZERO]),
            _ => ([F::ZERO; 4], [F::ZERO; 4], [F::ZERO; 2]),
        };
        let o = 4 + ARG_LEN * j;
        st[o..o + 4].copy_from_slice(&first);
        st[o + 4..o + 8].copy_from_slice(&second);
        st[o + 8..o + 10].copy_from_slice(&kind);
    }
    Some(st)
}

/// Reference model: `Some(statement ‖ op_type)` iff the derivation is valid.
pub(super) fn model(case: &RawCase) -> Option<Vec<F>> {
    let conj = match case.conj.to_canonical_u64() {
        0 => false,
        1 => true,
        _ => return None,
    };
    let args_len = case.args_len.to_canonical_u64();
    if args_len > N_ARGS as u64 {
        return None;
    }
    let kinds_are_bits = case.op_args.iter().all(|st| {
        (0..N_ARGS).all(|j| {
            st[4 + ARG_LEN * j + 8..4 + ARG_LEN * (j + 1)]
                .iter()
                .all(|b| b.to_canonical_u64() <= 1)
        })
    });
    if !kinds_are_bits {
        return None;
    }
    let mut matches = Vec::new();
    for (t, op_arg) in case.tmpls.iter().zip(&case.op_args) {
        matches.push(&model_tmpl(t, &case.wc)? == op_arg);
    }
    let ok = if conj {
        matches.iter().all(|m| *m)
    } else {
        matches.iter().any(|m| *m)
    };
    if !ok {
        return None;
    }
    let pred_fields = [
        F::from_canonical_u64(3),
        case.id[0],
        case.id[1],
        case.id[2],
        case.id[3],
        case.index,
        F::ZERO,
        F::ZERO,
    ];
    let mut out = hash_tagged(HashDomain::Predicate, &pred_fields).0.to_vec();
    for i in 0..N_ARGS {
        let present = (i as u64) < args_len;
        if present {
            out.extend(case.wc[i]);
        } else {
            out.extend([F::ZERO; 4]);
        }
        out.extend([F::ZERO; 4]);
        out.extend([F::from_bool(present), F::ZERO]);
    }
    out.extend(&pred_fields[..6]);
    Some(out)
}

fn rand_v(rng: &mut ChaCha20Rng) -> V {
    std::array::from_fn(|_| F::from_canonical_u64(rng.gen_range(0..u32::MAX as u64)))
}

fn gen_case(rng: &mut ChaCha20Rng) -> RawCase {
    let native_hash = |p| Predicate::Native(p).hash().0;
    // Small pools, so that equal values show up in different places by chance.
    let mut value_pool: Vec<V> = (0..4).map(|_| rand_v(rng)).collect();
    value_pool.push([F::ZERO; 4]); // the empty value, encoded like a `None` arg
    value_pool.push(native_hash(NativePredicate::None));
    let pred_pool: Vec<V> = vec![
        native_hash(NativePredicate::None),
        native_hash(NativePredicate::False),
        native_hash(NativePredicate::Equal),
        rand_v(rng),
        value_pool[0],
    ];
    let key_pool: Vec<V> = vec![rand_v(rng), rand_v(rng), [F::ZERO; 4]];
    let pick = |rng: &mut ChaCha20Rng, pool: &[V]| pool[rng.gen_range(0..pool.len())];
    let junk = |rng: &mut ChaCha20Rng| {
        if rng.gen_bool(0.15) {
            F::from_canonical_u64(rng.gen_range(1..1000))
        } else {
            F::ZERO
        }
    };

    let wc: [V; N_WC] = std::array::from_fn(|_| {
        if rng.gen_bool(0.2) {
            pick(rng, &pred_pool)
        } else {
            pick(rng, &value_pool)
        }
    });
    let tmpls: Vec<RawTmpl> = (0..N_TMPL)
        .map(|_| {
            let pred = match rng.gen_range(0..20) {
                0..=12 => {
                    let h = pick(rng, &pred_pool);
                    [F::ZERO, h[0], h[1], h[2], h[3]]
                }
                13..=17 => [
                    F::ONE,
                    F::from_canonical_usize(rng.gen_range(0..N_WC)),
                    junk(rng),
                    junk(rng),
                    junk(rng),
                ],
                // Unknown prefix: the circuit treats everything that isn't 0 as a wildcard.
                _ => [
                    F::from_canonical_u64(rng.gen_range(2..9)),
                    F::from_canonical_usize(rng.gen_range(0..N_WC)),
                    F::ZERO,
                    F::ZERO,
                    F::ZERO,
                ],
            };
            let args = std::array::from_fn(|_| {
                let mut a = [F::ZERO; 9];
                match rng.gen_range(0..12) {
                    0..=2 => {
                        // None, sometimes with junk behind the prefix
                        for x in a.iter_mut().skip(1) {
                            *x = junk(rng);
                        }
                    }
                    3..=4 => {
                        a[0] = F::ONE;
                        a[1..5].copy_from_slice(&pick(rng, &value_pool));
                        for x in a.iter_mut().skip(5) {
                            *x = junk(rng);
                        }
                    }
                    5..=7 => {
                        a[0] = F::from_canonical_u64(2);
                        a[1] = F::from_canonical_usize(rng.gen_range(0..N_WC));
                        for x in a.iter_mut().take(5).skip(2) {
                            *x = junk(rng);
                        }
                        a[5..9].copy_from_slice(&pick(rng, &key_pool));
                    }
                    8..=10 => {
                        a[0] = F::from_canonical_u64(3);
                        a[1] = F::from_canonical_usize(rng.gen_range(0..N_WC));
                        for x in a.iter_mut().skip(2) {
                            *x = junk(rng);
                        }
                    }
                    _ => {
                        // Unknown prefix (4 = SelfPredicateHash, which must be normalized away
                        // before this gadget; 5.. are undefined): behaves as None.
                        a[0] = F::from_canonical_u64(rng.gen_range(4..8));
                        a[1] = F::from_canonical_usize(rng.gen_range(0..N_WC));
                        for x in a.iter_mut().skip(2) {
                            *x = junk(rng);
                        }
                    }
                }
                a
            });
            RawTmpl { pred, args }
        })
        .collect();

    // Honest op args: every template instantiated; the 6th op arg is unused by the gadget.
    let mut op_args: Vec<[F; ST_LEN]> = tmpls
        .iter()
        .map(|t| model_tmpl(t, &wc).expect("indices in range"))
        .collect();
    // Its kind fields must still be bits.
    op_args.push(std::array::from_fn(|k| {
        let is_kind = k >= 4 && (k - 4) % ARG_LEN >= 8;
        F::from_canonical_u64(rng.gen_range(0..if is_kind { 2 } else { 5 }))
    }));

    let mut case = RawCase {
        id: rand_v(rng),
        index: F::from_canonical_u64(rng.gen_range(0..1 << 16)),
        conj: F::from_bool(rng.gen_bool(0.5)),
        args_len: F::from_canonical_usize(rng.gen_range(0..=N_ARGS)),
        tmpls,
        wc,
        op_args,
    };

    // Mutations
    let none_st = {
        let mut st = [F::ZERO; ST_LEN];
        st[..4].copy_from_slice(&native_hash(NativePredicate::None));
        st
    };
    match rng.gen_range(0..10) {
        0..=2 => {} // honest
        3 => {
            // one field of one op arg
            let i = rng.gen_range(0..N_TMPL);
            let j = rng.gen_range(0..ST_LEN);
            case.op_args[i][j] += F::ONE;
        }
        4 => {
            // one op arg replaced by the None statement (what an OR's unused branch gets)
            let i = rng.gen_range(0..N_TMPL);
            case.op_args[i] = none_st;
        }
        5 => {
            // all op args but one replaced by None
            let keep = rng.gen_range(0..N_TMPL);
            for i in 0..N_TMPL {
                if i != keep {
                    case.op_args[i] = none_st;
                }
            }
        }
        6 => {
            // every op arg is None
            for i in 0..N_TMPL {
                case.op_args[i] = none_st;
            }
        }
        7 => {
            // a wildcard changes after the op args were fixed
            let i = rng.gen_range(0..N_WC);
            case.wc[i] = rand_v(rng);
        }
        8 => {
            // two op args swapped
            let i = rng.gen_range(0..N_TMPL);
            let j = rng.gen_range(0..N_TMPL);
            case.op_args.swap(i, j);
        }
        _ => {
            // a template arg changes kind after the op args were fixed
            let i = rng.gen_range(0..N_TMPL);
            let j = rng.gen_range(0..N_ARGS);
            case.tmpls[i].args[j][0] = F::from_canonical_u64(rng.gen_range(0..4));
        }
    }
    case
}

#[test]
fn evidence_custom_gadget_matches_reference_model() {
    let params = Params::default();
    let gadget = Gadget::new(&params);
    let mut rng = ChaCha20Rng::seed_from_u64(0xC057_0401);
    let (mut accepted, mut rejected, mut or_accepted, mut and_rejected) = (0, 0, 0, 0);
    let mut skipped = 0;
    for i in 0..600 {
        let case = gen_case(&mut rng);
        if case.tmpls.iter().any(|t| model_tmpl(t, &case.wc).is_none()) {
            // A mutation produced a wildcard index >= 8. plonky2's random-access witness
            // generator panics on that in release builds, so the case can't be run here. It is
            // rejected by the `RandomAccessGate` itself, which constrains the index to 3 boolean
            // limbs (`plonky2/src/gates/random_access.rs`, `eval_unfiltered`).
            skipped += 1;
            continue;
        }
        let expected = model(&case);
        let got = gadget.run(&case);
        assert_eq!(got, expected, "case {i} differs from the model: {case:?}");
        let conj = case.conj == F::ONE;
        match expected {
            Some(_) => {
                accepted += 1;
                or_accepted += usize::from(!conj);
            }
            None => {
                rejected += 1;
                and_rejected += usize::from(conj);
            }
        }
    }
    println!(
        "accepted {accepted} (OR {or_accepted}), rejected {rejected} (AND {and_rejected}), \
         skipped {skipped}"
    );
    // The matrix must exercise both outcomes for both kinds of predicate.
    assert!(accepted >= 60 && rejected >= 60, "{accepted} / {rejected}");
    assert!(or_accepted >= 20 && and_rejected >= 20);
    assert!(accepted - or_accepted >= 20 && rejected - and_rejected >= 20);
}

/// The conjunction flag must be a bit and `args_len` at most `max_statement_args`: otherwise an
/// honest-looking instantiation is rejected.
#[test]
fn evidence_custom_gadget_rejects_malformed_header() {
    let params = Params::default();
    let gadget = Gadget::new(&params);
    let mut rng = ChaCha20Rng::seed_from_u64(0xC057_0402);
    let mut base = gen_case(&mut rng);
    // Make it an honest AND instantiation.
    base.op_args = base
        .tmpls
        .iter()
        .map(|t| model_tmpl(t, &base.wc).unwrap())
        .chain([[F::ZERO; ST_LEN]])
        .collect();
    base.conj = F::ONE;
    base.args_len = F::from_canonical_u64(3);
    assert!(gadget.run(&base).is_some());

    for conj in [2u64, 3, F::NEG_ONE.to_canonical_u64()] {
        let mut case = base.clone();
        case.conj = F::from_canonical_u64(conj);
        assert!(gadget.run(&case).is_none(), "conjunction = {conj}");
    }
    for args_len in [6u64, 7, 8, 1 << 32, F::NEG_ONE.to_canonical_u64()] {
        let mut case = base.clone();
        case.args_len = F::from_canonical_u64(args_len);
        assert!(gadget.run(&case).is_none(), "args_len = {args_len}");
    }
}
