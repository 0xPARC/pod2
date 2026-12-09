//! # Finding merkle-2 (Low): a Dict has many provable roots; the circuit accepts non-canonical trees
//!
//! **Invariant (pod2.md, "Merkle trees"):** "Assuming no hash collision, there's a one to one
//! mapping between a Dict: Value → Value and a merkle tree identified by a root", and "Any Dict:
//! Value → Value has a single merkle tree representation".
//!
//! ## Where
//!
//! `src/backends/plonky2/primitives/merkletree/circuit.rs`:
//! - `verify_merkle_proof_circuit` (L59-133) and `verify_merkle_proof_existence_circuit`
//!   (L210-235) only check that a terminal hashes up to the given root along the queried key's
//!   path. Nothing ties the *shape* of the rest of the tree to the canonical one.
//! - Case ii of non-existence (L94-98) requires `other_key != key`, but **not** that
//!   `other_key`'s own path leads to the position where its leaf was found.
//!
//! The canonical shape is only enforced on *transitions* (`verify_merkle_state_transition_circuit`,
//! L445-593): from a canonical old root they produce the canonical new root. A root that the
//! prover picks freely (a private wildcard, an object, an intro-pod argument...) is never forced
//! through a transition.
//!
//! ## Mechanism
//!
//! Put a leaf where its key's path does not lead. No lookup ever returns it (its key resolves
//! elsewhere), but it is a perfectly good "other leaf" terminal for every key whose path *does*
//! lead there. With `k1` on the left branch (path bit 0 = 0) and a "blocker" `kb` whose path
//! also goes left:
//!
//! ```text
//! R1 = H1(k1, v1)                         canonical root of {k1: v1}
//! R2 = H2( H1(k1, v1), H1(kb, vb) )       blocker leaf parked on the right branch
//! R3 = H2( H1(kr, vr), H1(kb, vb) )       kr's path goes right, kb's goes left: both misplaced
//! ```
//!
//! - `R1` and `R2` are different roots of the **same** Dict `{k1: v1}`: for both,
//!   `Contains(R, k1, v1)` is provable and `NotContains(R, q)` is provable for *every* other key
//!   `q`, including `kb` itself. No hash collision is involved.
//! - `R3 != EMPTY` is a root of the **empty** Dict: `NotContains(R3, q)` is provable for every
//!   key, nothing is contained.
//!
//! The roots differ in what can be done next, which a Dict should not allow:
//!
//! | root | Dict | `ContainerInsert(R, q, ..)`, `q` on the right | `ContainerDelete(R, k1, ..)` |
//! |------|------|---------------------------------|------------------------------|
//! | `R1` | `{k1: v1}` | provable | provable (→ empty) |
//! | `R2` | `{k1: v1}` | **no witness** although `NotContains(R2, q)` holds | **no witness** although `Contains(R2, k1, v1)` holds |
//! | `R3` | `{}` | **no witness** for any key | – |
//!
//! (An update of `k1` in `R2` works: it keeps the siblings.)
//!
//! Note what does **not** break: lookups stay deterministic. For any root, the terminal on a
//! key's path is unique, so `Contains(R, k, v)` excludes `NotContains(R, k)` and
//! `Contains(R, k, v')`; and every accepted transition changes the abstract dictionary exactly as
//! the spec says (see `evidence_merkle_gadget_matrix`). What fails is uniqueness of the root,
//! and with it two things that follow from it in a real Dict: "equal Dicts have equal roots",
//! and "an absent key can be inserted / a present key can be deleted".
//!
//! ## Impact
//!
//! Any predicate that takes a container root from the prover and
//! - compares roots to decide whether two containers are equal or different (`Equal`/`NotEqual`
//!   on roots, a root used as an identifier or hashed into one), or
//! - assumes that `NotContains(R, k)` means "k can be added later", or that an entry can later
//!   be removed, or that `R != {}` means "has an entry",
//!
//! gets a weaker guarantee than the spec promises. Concretely a prover can mint a container that
//! passes every `Contains`/`NotContains` check a counterparty makes, yet is permanently frozen
//! for inserts in whole key ranges, or holds an entry that can never be deleted. The cost is
//! zero (no grinding, unlike H4's 32-bit prefix collisions).
//!
//! ## Does it affect DO
//!
//! Not at the txlib level, as far as I can see: every container txlib reasons about is either
//! rebuilt natively by the verifier (the `nullifiers`/`created` sets of `TxFinalized`, the state
//! header) or derived in-circuit from literals (`{}`, the `before_tx` schema) through
//! transitions, which keep trees canonical on HEAD. Objects (`new`/`old`) are prover-chosen Dict
//! roots: a class guard that only inspects fields with `Contains`/`NotContains` admits
//! non-canonical objects, so an object can be traded that the next owner cannot insert a field
//! into or delete a field from. SDK-generated guards build objects with `DictUpdate` from
//! templates, which preserves whatever shape the template has. `331a1145` behaves the same for
//! this finding (and additionally lets a *delete* produce a non-canonical root: G2).
//!
//! ## Suggested fix
//!
//! Enforcing a canonical shape for an arbitrary root isn't possible with a path proof, so the
//! options are:
//! - document the invariant as it really holds: roots → Dicts is a function, but not injective
//!   for prover-chosen roots; canonical only for roots reached from `{}` (or a literal) through
//!   transitions;
//! - in case ii of non-existence, additionally require that `other_key`'s path agrees with the
//!   queried key's path down to the terminal's depth. This removes misplaced "blocker" leaves as
//!   usable terminals (so `R2`/`R3` lose their `NotContains` proofs), at ~`max_depth` extra
//!   constraints. It doesn't remove all non-canonical shapes (e.g. a leaf next to an opaque
//!   subtree), but it restores "NotContains ⇒ insertable" for every tree whose terminals are
//!   openable.

use super::merkle_common::{
    circuit_root, deepest_sibling, h1, h2, key_with_path, ClaimCircuit, ClaimWitness, Lookup, Node,
    TransitionCircuit, TransitionWitness, DIV_SENTINEL,
};
use crate::{
    backends::plonky2::primitives::merkletree::keypath,
    middleware::{Hash, RawValue, EMPTY_HASH, EMPTY_VALUE},
};

const MAX_DEPTH: usize = 32; // `Params::default().containers.max_depth_medium`

fn v(i: i64) -> RawValue {
    RawValue::from(i)
}

/// Keys used to probe a root: left and right branches, deep and shallow, including the
/// misplaced keys themselves.
fn probes(extra: &[RawValue]) -> Vec<RawValue> {
    let mut qs: Vec<RawValue> = [
        0b0u64,
        0b1,
        0b10,
        0b11,
        0b100,
        0b101,
        0xffff_fffe,
        0xffff_ffff,
    ]
    .iter()
    .enumerate()
    .map(|(i, bits)| key_with_path(*bits, 100 + i as u64))
    .collect();
    qs.extend_from_slice(extra);
    qs
}

/// The honest witness for whatever the model tree says about `key`.
fn honest_claim(tree: &Node, key: RawValue) -> ClaimWitness {
    let (siblings, terminal) = tree.walk(key);
    match terminal {
        Node::Leaf(k, val) if *k == key => {
            ClaimWitness::existence(tree.hash(), key, *val, siblings)
        }
        Node::Leaf(k, val) => ClaimWitness::absent_other(tree.hash(), key, siblings, (*k, *val)),
        Node::Empty => ClaimWitness::absent_empty(tree.hash(), key, siblings),
        _ => unreachable!(),
    }
}

#[test]
fn poc_one_dict_two_roots() {
    let claim = ClaimCircuit::new(MAX_DEPTH);

    let (k1, v1) = (key_with_path(0b0, 1), v(11));
    let (kb, vb) = (key_with_path(0b0, 2), v(22)); // blocker: its path goes LEFT
    assert!(!keypath(k1)[0] && !keypath(kb)[0]);

    let r1 = Node::leaf((k1, v1));
    let r2 = Node::inter(Node::leaf((k1, v1)), Node::leaf((kb, vb))); // blocker parked RIGHT
    assert_ne!(r1.hash(), r2.hash());
    assert_eq!(r2.hash(), h2(h1(k1, v1), h1(kb, vb)));

    // Both roots answer every probe identically, with verifying proofs: k1 -> v1, everything
    // else (the blocker's own key included) is provably absent.
    for q in probes(&[k1, kb]) {
        let (w1, w2) = (honest_claim(&r1, q), honest_claim(&r2, q));
        assert_eq!(w1.existence, q == k1);
        assert_eq!(w2.existence, q == k1);
        assert!(claim.accepts_full(&w1), "R1 {q}");
        assert!(claim.accepts_full(&w2), "R2 {q}");
        assert_eq!(r1.get(q), r2.get(q));
    }
    // The blocker leaf is physically in R2 but is not an entry: Contains(R2, kb, vb) has no
    // witness (its position is not on its key's path).
    assert_eq!(r2.get(kb), Lookup::None);
    for siblings in [
        vec![],
        vec![h1(k1, v1)],
        vec![h1(kb, vb)],
        vec![EMPTY_HASH, h1(k1, v1)],
    ] {
        assert!(!claim.accepts(&ClaimWitness::existence(r2.hash(), kb, vb, siblings)));
    }
}

#[test]
fn poc_nonempty_root_of_the_empty_dict() {
    let claim = ClaimCircuit::new(MAX_DEPTH);

    let (kr, vr) = (key_with_path(0b1, 3), v(33)); // path goes RIGHT, parked LEFT
    let (kb, vb) = (key_with_path(0b0, 2), v(22)); // path goes LEFT, parked RIGHT
    let r3 = Node::inter(Node::leaf((kr, vr)), Node::leaf((kb, vb)));
    assert_ne!(r3.hash(), EMPTY_HASH);

    // Every key is provably absent, the two parked keys included.
    for q in probes(&[kr, kb]) {
        let w = honest_claim(&r3, q);
        assert!(!w.existence && w.case_ii);
        assert!(claim.accepts_full(&w), "{q}");
        assert_eq!(r3.get(q), Lookup::None);
    }
    // Same answers as the real empty root.
    for q in probes(&[kr, kb]) {
        assert!(claim.accepts(&ClaimWitness::absent_empty(EMPTY_HASH, q, vec![])));
    }
}

/// Every transition witness a prover could reasonably try for `(op, old_root, key, value)`:
/// both terminal cases, every divergence level, the old siblings with up to one slot changed.
fn transition_candidates(
    op: u64,
    old: &Node,
    key: RawValue,
    value: RawValue,
    others: &[(RawValue, RawValue)],
    hashes: &[Hash],
) -> Vec<TransitionWitness> {
    let (walk, _) = old.walk(key);
    let mut sibling_sets = vec![walk.clone(), vec![]];
    for slot in 0..3 {
        for h in hashes {
            let mut s = walk.clone();
            s.resize(s.len().max(slot + 1), EMPTY_HASH);
            s[slot] = *h;
            sibling_sets.push(s);
        }
    }
    let mut out = Vec::new();
    for old_side in &sibling_sets {
        for new_side in &sibling_sets {
            let mut terminals: Vec<(bool, RawValue, RawValue)> =
                vec![(false, EMPTY_VALUE, EMPTY_VALUE)];
            terminals.extend(others.iter().map(|(k, val)| (true, *k, *val)));
            for (case_ii, other_key, other_value) in terminals {
                let terminal = if case_ii {
                    h1(other_key, other_value)
                } else {
                    EMPTY_HASH
                };
                // insert (0): op_proof on the old root with `old_side`, new leaf with `new_side`
                // delete (2): op_proof on the new root with `new_side`, old leaf with `old_side`
                let (op_proof_siblings, leaf_siblings) = if op == 2 {
                    (new_side, old_side)
                } else {
                    (old_side, new_side)
                };
                let (old_root, new_root) = if op == 2 {
                    (old.hash(), circuit_root(key, terminal, op_proof_siblings))
                } else {
                    (old.hash(), circuit_root(key, h1(key, value), leaf_siblings))
                };
                let op_proof = ClaimWitness {
                    root: if op == 2 { new_root } else { old_root },
                    key,
                    value: EMPTY_VALUE,
                    existence: false,
                    siblings: op_proof_siblings.clone(),
                    case_ii,
                    other_key,
                    other_value,
                };
                for divergence_level in [deepest_sibling(leaf_siblings), 0, 1, 2, DIV_SENTINEL] {
                    for children in [(EMPTY_HASH, EMPTY_HASH), (hashes[0], hashes[1])] {
                        out.push(TransitionWitness {
                            op,
                            old_root,
                            new_root,
                            op_key: key,
                            op_value: value,
                            siblings: leaf_siblings.clone(),
                            op_proof: op_proof.clone(),
                            divergence_level,
                            last_sibling_children: children,
                        });
                    }
                }
            }
        }
    }
    out
}

#[test]
fn poc_frozen_inserts_and_undeletable_entry() {
    let claim = ClaimCircuit::new(MAX_DEPTH);
    let transition = TransitionCircuit::new(MAX_DEPTH);

    let (k1, v1) = (key_with_path(0b0, 1), v(11));
    let (kb, vb) = (key_with_path(0b0, 2), v(22));
    let (kr, vr) = (key_with_path(0b1, 3), v(33));
    let r1 = Node::leaf((k1, v1));
    let r2 = Node::inter(Node::leaf((k1, v1)), Node::leaf((kb, vb)));
    let r3 = Node::inter(Node::leaf((kr, vr)), Node::leaf((kb, vb)));

    let (q, vq) = (key_with_path(0b1, 50), v(55));
    let others = [(k1, v1), (kb, vb), (kr, vr), (q, vq)];
    let hashes = [
        h1(k1, v1),
        h1(kb, vb),
        h1(kr, vr),
        h1(q, vq),
        EMPTY_HASH,
        r2.hash(),
    ];
    // The distinct new roots over all accepted candidate witnesses.
    let accepted = |op, old: &Node, key, value| -> Vec<Hash> {
        let mut roots: Vec<Hash> = Vec::new();
        for w in transition_candidates(op, old, key, value, &others, &hashes) {
            if transition.accepts(&w) && !roots.contains(&w.new_root) {
                assert!(transition.accepts_full(&w));
                roots.push(w.new_root);
            }
        }
        roots
    };

    // --- Insert of a key on the right branch -------------------------------------------------
    // q is provably absent from R1, R2 and R3.
    for root in [&r1, &r2, &r3] {
        assert!(claim.accepts_full(&honest_claim(root, q)));
        assert_eq!(root.get(q), Lookup::None);
    }
    // R1 (canonical): the insert is provable and gives the canonical {k1, q} root.
    let r1_q = Node::inter(Node::leaf((k1, v1)), Node::leaf((q, vq)));
    assert_eq!(accepted(0, &r1, q, vq), vec![r1_q.hash()]);
    // R2 and R3 (same Dicts as R1 and {}): no witness. The terminal on q's path is a leaf whose
    // key path diverges from q's *above* its position, so no divergence level satisfies the
    // circuit.
    assert!(accepted(0, &r2, q, vq).is_empty());
    assert!(accepted(0, &r3, q, vq).is_empty());
    // In R3 the left branch is frozen as well.
    let (ql, vql) = (key_with_path(0b10, 51), v(56));
    assert!(claim.accepts_full(&honest_claim(&r3, ql)));
    assert!(accepted(0, &r3, ql, vql).is_empty());
    // (The real empty root takes both inserts.)
    assert_eq!(accepted(0, &Node::Empty, q, vq), vec![h1(q, vq)]);

    // --- Delete of the only entry ------------------------------------------------------------
    // R1: deleting k1 gives the empty root.
    assert_eq!(accepted(2, &r1, k1, v1), vec![EMPTY_HASH]);
    // Control, canonical two-leaf tree {k1, q}: deleting k1 moves q's leaf up.
    assert_eq!(accepted(2, &r1_q, k1, v1), vec![h1(q, vq)]);
    // R2: Contains(R2, k1, v1) holds, but no delete witness exists: the sibling is a leaf, so it
    // can't open as an intermediate node (case i), and it can't move up because its path does
    // not diverge from k1's at that level (case ii).
    assert!(claim.accepts_full(&honest_claim(&r2, k1)));
    assert!(accepted(2, &r2, k1, v1).is_empty());

    // --- An update still works on R2 ---------------------------------------------------------
    let v1_new = v(12);
    let r2_updated = Node::inter(Node::leaf((k1, v1_new)), Node::leaf((kb, vb)));
    let update = TransitionWitness {
        op: 1,
        old_root: r2.hash(),
        new_root: r2_updated.hash(),
        op_key: k1,
        op_value: v1_new,
        siblings: vec![h1(kb, vb)],
        op_proof: ClaimWitness::existence(r2.hash(), k1, v1, vec![h1(kb, vb)]),
        divergence_level: 0,
        last_sibling_children: (EMPTY_HASH, EMPTY_HASH),
    };
    assert!(transition.accepts_full(&update));
}
