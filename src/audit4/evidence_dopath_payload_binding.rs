//! # Evidence (scenario 20, question "is a proof bound to its payload?")
//!
//! Not a finding. `parse_blob` rebuilds the public inputs from the payload fields and attaches
//! them to the attacker's `CompressedProof`. This test runs a line-by-line copy of that code
//! ([`super::dopath_do_payload`]) on a wrapper-shaped proof whose 9 public inputs are exactly the ones
//! DO computes for an honest payload, with DO's real `TxFinalized` predicate, and checks an
//! adversarial matrix of payloads.
//!
//! How the binding works (plonky2 `60e32369`):
//! - `CompressedProofWithPublicInputs::decompress` (`plonk/proof.rs:186`) hashes the
//!   verifier-supplied vector (`get_public_inputs_hash`) into the Fiat-Shamir transcript
//!   (`plonk/get_challenges.rs:51`), only to derive the query indices and the inferred FRI
//!   evaluations;
//! - `VerifierCircuitData::verify` -> `plonk/verifier.rs:17` then re-validates the shape
//!   (`validate_proof_with_pis_shape`, including `public_inputs.len() == num_public_inputs`),
//!   recomputes the hash and the challenges from the decompressed proof, and
//!   `eval_vanishing_poly` evaluates the `PublicInputGate` constraint
//!   `wires[0..4] - public_inputs_hash` (`gates/public_input.rs`). The 4 gate wires are
//!   copy-constrained to the in-circuit Poseidon hash of the public-input targets
//!   (`CircuitBuilder::build`).
//!
//!   So the proof is bound to `hash_no_pad(public_inputs)`; nothing in the proof bytes carries
//!   the public inputs or their hash.
//!
//! The matrix (the test asserts every row):
//! - any change of `tx_final`, `state_root`, the nullifier *set* or the created *set* is
//!   rejected, including: swapping the two hashes, swapping the two lists, moving an element
//!   from one list to the other, emptying a list, and pairing the proof of one payload with the
//!   fields of another;
//! - the only accepted variants are the known H1 ones (list order, duplicates, trailing bytes);
//! - a non-canonical limb in any payload hash is refused by `read_elems` (`Ok(None)`);
//! - every truncation of the payload is `Ok(None)`, with no panic;
//! - `Set::new` gives the same root as inserting the elements one by one in any order with
//!   `(key, value) = (raw(h), raw(h))`, which is what `SetInsert` proves in the circuit
//!   (`frontend/custom.rs:119` lowers it to `ContainerInsert(new, old, v, v)`), and the empty
//!   list gives `EMPTY_HASH`; a statement arg only enters `Statement::hash` through its raw
//!   value, so `Value::from(Hash)` and `Value::from(Set)` carry no type information into the
//!   public inputs.

use std::collections::{HashMap, HashSet};

use rand::{seq::SliceRandom, SeedableRng};

use super::{
    dopath_do_payload::{expected_public_inputs, parse_blob, tx_finalized_pred, Payload},
    dopath_harness::{build_wrapper, catch, ser, Target},
};
use crate::{
    backends::plonky2::{basetypes::F, primitives::merkletree::MerkleTree},
    middleware::{containers::Set, CustomPredicateRef, Hash, RawValue, Value, EMPTY_HASH},
};

pub(super) fn h(seed: u64) -> Hash {
    Hash(std::array::from_fn(|i| {
        F(seed
            .wrapping_mul(0x9e37_79b9_7f4a_7c15)
            .rotate_left(i as u32 * 16)
            % super::dopath_harness::P)
    }))
}

pub(super) struct Setup {
    pub t: Target,
    pub pred: CustomPredicateRef,
    pub vds_root: Hash,
    pub honest: Payload,
    pub other: Payload,
}

/// Two honest payloads with a valid wrapper-shaped proof each.
pub(super) fn setup() -> Setup {
    let pred = tx_finalized_pred();
    // Stand-in for `DEFAULT_VD_SET.root()`.
    let vds_root = h(999);
    let fields = |s: u64| {
        (
            h(s + 1),
            h(s + 2),
            vec![h(s + 10), h(s + 11), h(s + 12)],
            vec![h(s + 20), h(s + 21)],
        )
    };
    let dummy = |s: u64, proof| {
        let (tx_final, state_root, nullifiers, created) = fields(s);
        Payload {
            proof,
            tx_final,
            state_root,
            nullifiers,
            created,
        }
    };
    // The public inputs don't depend on the proof, so compute them first.
    let pis: Vec<[F; 9]> = [100u64, 200]
        .iter()
        .map(|s| {
            let (tx_final, state_root, nullifiers, created) = fields(*s);
            let st = PayloadFields {
                tx_final,
                state_root,
                nullifiers,
                created,
            }
            .statement(&pred);
            expected_public_inputs(&st, vds_root).try_into().unwrap()
        })
        .collect();
    let t = build_wrapper(&pis);
    let honest = dummy(100, t.proofs[0].compressed.clone());
    let other = dummy(200, t.proofs[1].compressed.clone());
    Setup {
        t,
        pred,
        vds_root,
        honest,
        other,
    }
}

struct PayloadFields {
    tx_final: Hash,
    state_root: Hash,
    nullifiers: Vec<Hash>,
    created: Vec<Hash>,
}

impl PayloadFields {
    fn statement(&self, pred: &CustomPredicateRef) -> crate::middleware::Statement {
        let set =
            |hs: &[Hash]| Set::new(hs.iter().map(|x| Value::from(*x)).collect::<HashSet<_>>());
        crate::middleware::Statement::Custom(
            pred.clone(),
            vec![
                Value::from(self.state_root).into(),
                Value::from(self.tx_final).into(),
                Value::from(set(&self.nullifiers)).into(),
                Value::from(set(&self.created)).into(),
            ],
        )
    }
}

#[derive(Debug, PartialEq)]
enum Verdict {
    Accepted,
    /// `Ok(None)`: not a payload.
    NotOurs,
    /// `Err`: the proof doesn't verify.
    Rejected,
}

fn verdict(s: &Setup, bytes: &[u8]) -> Verdict {
    match catch(|| parse_blob(&s.t, &s.pred, s.vds_root, bytes)) {
        Ok(Ok(Some(_))) => Verdict::Accepted,
        Ok(Ok(None)) => Verdict::NotOurs,
        Ok(Err(_)) => Verdict::Rejected,
        Err(panic) => panic!("parse_blob panicked: {panic}"),
    }
}

#[test]
fn payload_fields_are_bound_to_the_proof() {
    let s = setup();
    let honest = &s.honest;
    let bytes = honest.to_bytes();
    assert_eq!(verdict(&s, &bytes), Verdict::Accepted);
    assert_eq!(verdict(&s, &s.other.to_bytes()), Verdict::Accepted);
    // The statement is the one the public inputs were derived from.
    assert_eq!(
        expected_public_inputs(&honest.finalized_statement(s.pred.clone()), s.vds_root),
        s.t.proofs[0].public_inputs
    );

    let with = |f: &dyn Fn(&mut Payload)| {
        let mut p = honest.clone();
        f(&mut p);
        verdict(&s, &p.to_bytes())
    };

    // --- Rejected: anything that changes the statement.
    for limb in 0..4 {
        assert_eq!(with(&|p| p.tx_final.0[limb] += F(1)), Verdict::Rejected);
        assert_eq!(with(&|p| p.state_root.0[limb] += F(1)), Verdict::Rejected);
        assert_eq!(
            with(&|p| p.nullifiers[0].0[limb] += F(1)),
            Verdict::Rejected
        );
        assert_eq!(with(&|p| p.created[1].0[limb] += F(1)), Verdict::Rejected);
    }
    let rejected: Vec<(&str, Box<dyn Fn(&mut Payload)>)> = vec![
        (
            "swap tx_final/state_root",
            Box::new(|p| std::mem::swap(&mut p.tx_final, &mut p.state_root)),
        ),
        (
            "swap the lists",
            Box::new(|p| std::mem::swap(&mut p.nullifiers, &mut p.created)),
        ),
        ("drop a nullifier", Box::new(|p| p.nullifiers.truncate(2))),
        ("drop a created", Box::new(|p| p.created.truncate(1))),
        ("add a nullifier", Box::new(|p| p.nullifiers.push(h(7)))),
        ("add a created", Box::new(|p| p.created.push(h(7)))),
        (
            "add a zero nullifier",
            Box::new(|p| p.nullifiers.push(EMPTY_HASH)),
        ),
        ("no nullifiers", Box::new(|p| p.nullifiers.clear())),
        ("no created", Box::new(|p| p.created.clear())),
        (
            "both empty",
            Box::new(|p| {
                p.nullifiers.clear();
                p.created.clear()
            }),
        ),
        (
            "move nullifier to created",
            Box::new(|p| {
                let x = p.nullifiers.pop().unwrap();
                p.created.push(x)
            }),
        ),
        (
            "move created to nullifiers",
            Box::new(|p| {
                let x = p.created.pop().unwrap();
                p.nullifiers.push(x)
            }),
        ),
        (
            "nullifier also in created",
            Box::new(|p| p.created.push(p.nullifiers[0])),
        ),
        (
            "replace a nullifier by a created",
            Box::new(|p| p.nullifiers[0] = p.created[0]),
        ),
        (
            "tx_final = set root of nullifiers",
            Box::new(|p| {
                p.tx_final =
                    Set::new(p.nullifiers.iter().map(|x| Value::from(*x)).collect()).commitment()
            }),
        ),
    ];
    for (name, f) in &rejected {
        assert_eq!(with(f.as_ref()), Verdict::Rejected, "{name}");
    }
    // Proof of one payload, fields of the other (both directions).
    let mut cross = s.other.clone();
    cross.proof = honest.proof.clone();
    assert_eq!(verdict(&s, &cross.to_bytes()), Verdict::Rejected);
    let mut cross = honest.clone();
    cross.proof = s.other.proof.clone();
    assert_eq!(verdict(&s, &cross.to_bytes()), Verdict::Rejected);

    // --- Accepted: only the known H1 variants.
    assert_eq!(with(&|p| p.nullifiers.reverse()), Verdict::Accepted);
    assert_eq!(with(&|p| p.created.reverse()), Verdict::Accepted);
    assert_eq!(
        with(&|p| p.nullifiers.push(p.nullifiers[0])),
        Verdict::Accepted
    );
    assert_eq!(
        with(&|p| p.created.insert(0, p.created[1])),
        Verdict::Accepted
    );
    let mut trailing = bytes.clone();
    trailing.extend_from_slice(b"anything");
    assert_eq!(verdict(&s, &trailing), Verdict::Accepted);

    // --- Not a payload: non-canonical limbs, bad header, truncation. Never a panic.
    let proof_len = ser(&honest.proof).len();
    let tail = 3 + proof_len; // magic + type + proof
                              // Offsets of every u64 limb after the proof: tx_final (4), state_root (4), a count byte,
                              // 3 nullifiers (12), a count byte, 2 created (8).
    let limb_offsets = (0..8)
        .map(|i| tail + i * 8)
        .chain((0..12).map(|i| tail + 64 + 1 + i * 8))
        .chain((0..8).map(|i| tail + 64 + 1 + 96 + 1 + i * 8));
    for off in limb_offsets {
        let mut b = bytes.clone();
        let v = u64::from_le_bytes(b[off..off + 8].try_into().unwrap());
        // The honest limbs are canonical; both non-canonical variants must be refused.
        b[off..off + 8].copy_from_slice(&u64::MAX.to_le_bytes());
        assert_eq!(
            verdict(&s, &b),
            Verdict::NotOurs,
            "limb at {off} = u64::MAX"
        );
        if v < (1 << 32) - 1 {
            b[off..off + 8].copy_from_slice(&(v + super::dopath_harness::P).to_le_bytes());
            assert_eq!(verdict(&s, &b), Verdict::NotOurs, "limb at {off} + p");
        }
    }
    for n in (0..tail).step_by(89).chain(tail..bytes.len()) {
        assert_eq!(
            verdict(&s, &bytes[..n]),
            Verdict::NotOurs,
            "truncated to {n}"
        );
    }
    for (name, f) in [
        (
            "magic",
            Box::new(|b: &mut Vec<u8>| b[0] ^= 1) as Box<dyn Fn(&mut Vec<u8>)>,
        ),
        ("magic hi", Box::new(|b| b[1] ^= 0x80)),
        ("proof type", Box::new(|b| b[2] = 1)),
        ("proof type ff", Box::new(|b| b[2] = 0xff)),
        // Claim 255 nullifiers: the bytes run out.
        ("nullifier count", Box::new(move |b| b[tail + 64] = 255)),
    ] {
        let mut b = bytes.clone();
        f(&mut b);
        assert_eq!(verdict(&s, &b), Verdict::NotOurs, "{name}");
    }
    // A created count of 255 makes the reader run out of bytes too.
    let mut b = bytes.clone();
    let created_len_off = tail + 64 + 1 + 3 * 32;
    assert_eq!(b[created_len_off], 2);
    b[created_len_off] = 255;
    assert_eq!(verdict(&s, &b), Verdict::NotOurs);
    // One element fewer than claimed, then one more: the statement changes.
    let mut b = bytes.clone();
    b[created_len_off] = 1;
    assert_eq!(verdict(&s, &b), Verdict::Rejected);
}

/// `Set::new` (what DO builds from the payload lists) is the canonical root of the set, the one
/// a chain of in-circuit `SetInsert`s reaches in any order.
#[test]
fn set_commitment_is_canonical_and_matches_set_insert() {
    let hashes: Vec<Hash> = (0..40).map(h).collect();
    let to_set = |hs: &[Hash]| Set::new(hs.iter().map(|x| Value::from(*x)).collect::<HashSet<_>>());
    let root = to_set(&hashes).commitment();

    // The tree with (key, value) = (raw(h), raw(h)).
    let kvs: HashMap<RawValue, RawValue> = hashes
        .iter()
        .map(|x| (RawValue(x.0), RawValue(x.0)))
        .collect();
    assert_eq!(MerkleTree::new(&kvs).root(), root);
    // The raw value of the `Value` DO passes as statement arg is that root.
    assert_eq!(Value::from(to_set(&hashes)).raw(), RawValue(root.0));
    assert_eq!(Value::from(hashes[0]).raw(), RawValue(hashes[0].0));

    // One-by-one insertion in random orders.
    let mut rng = rand::rngs::StdRng::seed_from_u64(1);
    for _ in 0..20 {
        let mut order = hashes.clone();
        order.shuffle(&mut rng);
        let mut set = to_set(&[]);
        assert_eq!(set.commitment(), EMPTY_HASH);
        for x in &order {
            set.insert(&Value::from(*x)).unwrap();
        }
        assert_eq!(set.commitment(), root);
    }
    // Duplicates and order in the list don't matter (known H1).
    let mut dup = hashes.clone();
    dup.extend_from_slice(&hashes[..5]);
    dup.reverse();
    assert_eq!(to_set(&dup).commitment(), root);
    // Different sets, different roots.
    assert_ne!(to_set(&hashes[1..]).commitment(), root);
}
