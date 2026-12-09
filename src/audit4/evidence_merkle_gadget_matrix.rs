//! # Evidence (not a finding): the Merkle gadgets against an abstract dictionary model
//!
//! An adversarial matrix for the three gadgets of
//! `src/backends/plonky2/primitives/merkletree/circuit.rs`, at `max_depth = 3`, over trees a
//! malicious prover can build: canonical ones, and non-canonical ones (leaves at the wrong
//! depth or on the wrong branch, a leaf next to an empty node, `H2(EMPTY, EMPTY)` nodes, leaves
//! as roots, subtrees with an unknown preimage, two keys with identical paths).
//!
//! Ground truth is the model in [`super::merkle_common::Node`]: `Node::get(key)` is the abstract
//! `mt(root).get(key)` of the spec, defined for **any** tree shape as "the walk along the key's
//! path ends in a leaf with that key". The tests assert that every witness the circuits accept
//! is true in that model:
//!
//! - **Claims** ([`claims_agree_with_the_model`]): for every tree, key, claim kind (existence
//!   with two values, empty terminal, other-leaf terminal with every leaf of the pool, invalid
//!   flag combinations) and a family of sibling arrays (the honest walk at every length, with
//!   every slot replaced by every known hash):
//!   - an accepted existence claim means `get(key) = Some(value)`;
//!   - an accepted non-existence claim means `get(key) = None`;
//!   - the honest witness is accepted exactly when the terminal is openable
//!     (`Node::openable`), and nothing is accepted otherwise;
//!   - the existence-only gadget accepts exactly the same existence witnesses.
//! - **Transitions** ([`transitions_agree_with_the_model`]): for every tree, key, value and op,
//!   and a family of witnesses (every accepted op-proof, the other sibling array with every slot
//!   replaced by every known hash, every divergence level, several sibling openings, both
//!   terminal cases with every leaf of the pool):
//!   - an accepted insert means `get_old(key) = None`, an accepted update/delete means
//!     `get_old(key) = Some(_)` (and for delete, the statement-independent `op_value` is that
//!     value);
//!   - the new root's dictionary is the old one with exactly that key changed
//!     (`get_new(q) = get_old(q)` for every other key of the pool);
//!   - the new root is unique per `(old_root, op, key, value)` over all accepted witnesses
//!     (determinism, the #577 class) for canonical **and** non-canonical old roots;
//!   - from a canonical old root, the new root is the canonical root of the new dictionary.
//!
//! Acceptance is decided by witness generation ([`super::merkle_common`] explains why that is
//! exact for these gadgets); a sample of accepted and rejected witnesses is cross-checked with
//! the full prover.
//!
//! `MERKLE_EVIDENCE_TREES=<n>` raises the number of random trees (default 20).

use std::collections::HashMap;

use super::merkle_common::{
    canonical, circuit_root, deepest_sibling, h1, key_with_path, ClaimCircuit, ClaimWitness,
    ExistenceCircuit, Lookup, Node, Rng, TransitionCircuit, TransitionWitness, DIV_SENTINEL,
};
use crate::middleware::{Hash, RawValue, EMPTY_HASH, EMPTY_VALUE, F};

const MAX_DEPTH: usize = 3;

struct Pool {
    keys: Vec<RawValue>,
    values: [RawValue; 2],
    leaves: Vec<(RawValue, RawValue)>,
    opaque: Hash,
}

fn pool() -> Pool {
    // Path bits (bit i of element 0): a, a2 = 000 (identical paths, different keys),
    // b = 100, c = 010, e = 001, d = 110.
    let keys = vec![
        key_with_path(0b000, 1),
        key_with_path(0b000, 2),
        key_with_path(0b001, 3),
        key_with_path(0b010, 4),
        key_with_path(0b100, 5),
        key_with_path(0b011, 6),
    ];
    let values = [RawValue::from(1000), RawValue::from(1001)];
    let mut leaves: Vec<_> = keys.iter().map(|k| (*k, values[0])).collect();
    leaves.push((keys[0], values[1]));
    use plonky2::field::types::Field;
    let opaque = Hash([
        F::from_canonical_u64(0xdead),
        F::from_canonical_u64(0xbeef),
        F::from_canonical_u64(3),
        F::from_canonical_u64(4),
    ]);
    Pool {
        keys,
        values,
        leaves,
        opaque,
    }
}

fn random_tree(rng: &mut Rng, pool: &Pool, depth_left: usize) -> Node {
    if depth_left == 0 || rng.below(100) < 35 {
        match rng.below(100) {
            0..=24 => Node::Empty,
            25..=89 => Node::leaf(*rng.pick(&pool.leaves)),
            _ => Node::Opaque(pool.opaque),
        }
    } else {
        Node::inter(
            random_tree(rng, pool, depth_left - 1),
            random_tree(rng, pool, depth_left - 1),
        )
    }
}

/// Canonical trees of every sub-dictionary of the pool (one key per path), every tree of depth
/// <= 1, and random trees of depth <= 3.
fn trees(pool: &Pool) -> Vec<Node> {
    let mut out = Vec::new();
    // Canonical: subsets of {a, b, c, e, d} (a2 shares a's whole path, so it replaces a in half).
    let distinct = [0usize, 2, 3, 4, 5];
    for mask in 0u32..32 {
        for a_variant in [0usize, 1] {
            let entries: Vec<_> = distinct
                .iter()
                .enumerate()
                .filter(|(i, _)| mask & (1 << i) != 0)
                .map(|(_, k)| {
                    let k = if *k == 0 { a_variant } else { *k };
                    (pool.keys[k], pool.values[(mask as usize + k) % 2])
                })
                .collect();
            if a_variant == 1 && mask & 1 == 0 {
                continue;
            }
            out.push(canonical(&entries));
        }
    }
    // Every tree of depth <= 1.
    let mut terminals = vec![Node::Empty, Node::Opaque(pool.opaque)];
    terminals.extend(pool.leaves.iter().map(|kv| Node::leaf(*kv)));
    out.extend(terminals.iter().cloned());
    for l in &terminals {
        for r in &terminals {
            out.push(Node::inter(l.clone(), r.clone()));
        }
    }
    // Random trees.
    let n: usize = std::env::var("MERKLE_EVIDENCE_TREES")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(20);
    let mut rng = Rng(0x1234_5678_9abc_def1);
    for _ in 0..n {
        out.push(random_tree(&mut rng, pool, 3));
    }
    out
}

fn is_canonical(tree: &Node) -> bool {
    !tree.nodes().iter().any(|n| matches!(n, Node::Opaque(_))) && {
        let leaves = tree.leaves();
        // Two keys with identical paths have no canonical tree within the model's depth.
        let distinct_paths = leaves
            .iter()
            .enumerate()
            .all(|(i, (k, _))| leaves[..i].iter().all(|(k2, _)| k2.0[0] != k.0[0]));
        distinct_paths && canonical(&leaves) == *tree
    }
}

/// Leaves a prover can name as "other leaf": the pool's and the tree's own.
fn other_leaves(tree: &Node, pool: &Pool) -> Vec<(RawValue, RawValue)> {
    let mut out = pool.leaves.clone();
    for kv in tree.leaves() {
        if !out.contains(&kv) {
            out.push(kv);
        }
    }
    out
}

/// Hashes a prover has at hand for a tree: every node, every pool leaf, EMPTY, an opaque value.
fn known_hashes(tree: &Node, pool: &Pool) -> Vec<Hash> {
    let mut hs = vec![EMPTY_HASH, pool.opaque];
    hs.extend(pool.leaves.iter().map(|(k, v)| h1(*k, *v)));
    hs.extend(tree.nodes().iter().map(|n| n.hash()));
    let mut out: Vec<Hash> = Vec::new();
    for h in hs {
        if !out.contains(&h) {
            out.push(h);
        }
    }
    out
}

fn normalize(mut siblings: Vec<Hash>) -> Vec<Hash> {
    siblings.resize(MAX_DEPTH, EMPTY_HASH);
    siblings
}

/// `base` and every array that differs from it in one slot.
fn one_slot_variants(base: &[Hash], hashes: &[Hash]) -> Vec<Vec<Hash>> {
    let base = normalize(base.to_vec());
    let mut out = vec![base.clone()];
    for slot in 0..MAX_DEPTH {
        for h in hashes {
            let mut s = base.clone();
            s[slot] = *h;
            if !out.contains(&s) {
                out.push(s);
            }
        }
    }
    out
}

/// Sibling arrays to try for `key`: the honest walk cut at every length, each with every slot
/// replaced by every known hash.
fn sibling_family(tree: &Node, key: RawValue, hashes: &[Hash]) -> Vec<Vec<Hash>> {
    let (walk, _) = tree.walk(key);
    let mut out: Vec<Vec<Hash>> = Vec::new();
    for len in 0..=walk.len().min(MAX_DEPTH) {
        for s in one_slot_variants(&walk[..len], hashes) {
            if !out.contains(&s) {
                out.push(s);
            }
        }
    }
    out
}

/// Every claim kind for `(root, key)` with the given siblings; the last two have invalid flags.
fn claim_kinds(
    root: Hash,
    key: RawValue,
    siblings: &[Hash],
    pool: &Pool,
    others: &[(RawValue, RawValue)],
) -> Vec<ClaimWitness> {
    let s = siblings.to_vec();
    let mut out = vec![
        ClaimWitness::existence(root, key, pool.values[0], s.clone()),
        ClaimWitness::existence(root, key, pool.values[1], s.clone()),
        ClaimWitness::absent_empty(root, key, s.clone()),
    ];
    for other in others {
        out.push(ClaimWitness::absent_other(root, key, s.clone(), *other));
    }
    // existence = 1 together with case_ii = 1
    let mut both = ClaimWitness::absent_other(root, key, s.clone(), pool.leaves[2]);
    both.existence = true;
    both.value = pool.values[0];
    out.push(both);
    // existence with a stray other leaf (must behave like plain existence)
    let mut stray = ClaimWitness::existence(root, key, pool.values[0], s);
    stray.other_key = pool.leaves[2].0;
    stray.other_value = pool.leaves[2].1;
    out.push(stray);
    out
}

fn claim_is_true(tree: &Node, w: &ClaimWitness) -> bool {
    if w.existence && w.case_ii {
        return false;
    }
    match (w.existence, tree.get(w.key)) {
        (true, Lookup::Some(v)) => v == w.value,
        (false, Lookup::None) => true,
        _ => false,
    }
}

#[test]
fn claims_agree_with_the_model() {
    let pool = pool();
    let claim = ClaimCircuit::new(MAX_DEPTH);
    let existence = ExistenceCircuit::new(MAX_DEPTH);
    let (mut tried, mut accepted, mut full_checked) = (0u64, 0u64, 0u64);

    for tree in trees(&pool) {
        let root = tree.hash();
        let hashes = known_hashes(&tree, &pool);
        let others = other_leaves(&tree, &pool);
        for key in &pool.keys {
            let mut accepted_here = 0;
            for siblings in sibling_family(&tree, *key, &hashes) {
                for w in claim_kinds(root, *key, &siblings, &pool, &others) {
                    tried += 1;
                    let ok = claim.accepts(&w);
                    // Soundness: accepted => true in the abstract dictionary.
                    assert!(!ok || claim_is_true(&tree, &w), "{tree:?}\n{w:?}");
                    // The existence-only gadget agrees on existence witnesses.
                    if w.existence && !w.case_ii {
                        assert_eq!(
                            existence.accepts(root, w.key, w.value, &w.siblings),
                            ok,
                            "{tree:?}\n{w:?}"
                        );
                    }
                    if ok {
                        accepted += 1;
                        accepted_here += 1;
                    }
                    // Cross-check the fast oracle with the full prover on a sample.
                    if (ok && accepted % 97 == 0) || tried % 20011 == 0 {
                        assert_eq!(claim.accepts_full(&w), ok);
                        if w.existence && !w.case_ii {
                            assert_eq!(
                                existence.accepts_full(root, w.key, w.value, &w.siblings),
                                ok
                            );
                        }
                        full_checked += 1;
                    }
                }
            }
            // Completeness: something is accepted iff the terminal is openable.
            assert_eq!(
                accepted_here > 0,
                tree.openable(*key, MAX_DEPTH),
                "{tree:?} {key}"
            );
        }
    }
    println!("claims: tried {tried}, accepted {accepted}, cross-checked {full_checked}");
    assert!(accepted > 500 && full_checked > 20);
}

struct Stats {
    tried: u64,
    accepted: u64,
    full_checked: u64,
    canonical_checked: u64,
}

/// Checks one accepted transition against the model and returns its new root.
#[allow(clippy::too_many_arguments)]
fn check_accepted_transition(
    tree: &Node,
    w: &TransitionWitness,
    pool: &Pool,
    resolve: &dyn Fn(Hash) -> Node,
    stats: &mut Stats,
) {
    let key = w.op_key;
    let old = tree.get(key);
    // The new tree, rebuilt from the witness as the circuit hashes it.
    let (new_tree, expected_new) = match w.op {
        0 | 1 => {
            let new_tree = Node::rebuild(key, Node::Leaf(key, w.op_value), &w.siblings, resolve);
            if w.op == 0 {
                assert_eq!(
                    old,
                    Lookup::None,
                    "insert of a present key\n{tree:?}\n{w:?}"
                );
                assert!(!w.op_proof.existence);
            } else {
                assert!(
                    matches!(old, Lookup::Some(v) if v == w.op_proof.value),
                    "update of an absent key\n{tree:?}\n{w:?}"
                );
                assert!(w.op_proof.existence && !w.op_proof.case_ii);
            }
            (new_tree, Lookup::Some(w.op_value))
        }
        2 => {
            assert_eq!(
                old,
                Lookup::Some(w.op_value),
                "delete of an absent key\n{tree:?}\n{w:?}"
            );
            assert!(!w.op_proof.existence);
            let terminal = if w.op_proof.case_ii {
                Node::Leaf(w.op_proof.other_key, w.op_proof.other_value)
            } else {
                Node::Empty
            };
            let new_tree = Node::rebuild(key, terminal, &w.op_proof.siblings, resolve);
            (new_tree, Lookup::None)
        }
        _ => panic!("accepted op {}", w.op),
    };
    assert_eq!(new_tree.hash(), w.new_root);
    // The dictionary changes at `key` only.
    for q in &pool.keys {
        let expected = if *q == key {
            expected_new
        } else {
            tree.get(*q)
        };
        assert_eq!(new_tree.get(*q), expected, "{tree:?}\n{w:?}\nkey {q}");
    }
    // Canonical in, canonical out.
    if is_canonical(tree) {
        let mut entries: Vec<_> = tree
            .leaves()
            .into_iter()
            .filter(|(k, _)| *k != key)
            .collect();
        if w.op != 2 {
            entries.push((key, w.op_value));
        }
        assert_eq!(
            canonical(&entries).hash(),
            w.new_root,
            "non-canonical result\n{tree:?}\n{w:?}"
        );
        stats.canonical_checked += 1;
    }
}

#[test]
fn transitions_agree_with_the_model() {
    let pool = pool();
    let claim = ClaimCircuit::new(MAX_DEPTH);
    let existence = ExistenceCircuit::new(MAX_DEPTH);
    let transition = TransitionCircuit::new(MAX_DEPTH);
    let mut stats = Stats {
        tried: 0,
        accepted: 0,
        full_checked: 0,
        canonical_checked: 0,
    };
    let mut rng = Rng(0xfeed_f00d_1234_5678);
    let divergences = |siblings: &[Hash]| {
        let mut ds = vec![deepest_sibling(siblings), 0, 1, 2, 3, DIV_SENTINEL];
        ds.dedup();
        ds
    };

    for tree in trees(&pool) {
        let root = tree.hash();
        let hashes = known_hashes(&tree, &pool);
        let others = other_leaves(&tree, &pool);
        let nodes: HashMap<Hash, Node> = tree
            .nodes()
            .into_iter()
            .cloned()
            .chain(others.iter().map(|kv| Node::leaf(*kv)))
            .filter(|n| !matches!(n, Node::Opaque(_)))
            .map(|n| (n.hash(), n))
            .collect();
        let resolve = |h: Hash| -> Node {
            if h == EMPTY_HASH {
                Node::Empty
            } else {
                nodes.get(&h).cloned().unwrap_or(Node::Opaque(h))
            }
        };
        // Openings to offer for the delete check: every intermediate node of the tree, plus
        // junk.
        let mut openings = vec![(EMPTY_HASH, EMPTY_HASH), (hashes[2], hashes[3])];
        for n in tree.nodes() {
            if let Node::Inter(l, r) = n {
                let o = (l.hash(), r.hash());
                if !openings.contains(&o) {
                    openings.push(o);
                }
            }
        }

        for key in &pool.keys {
            let family = sibling_family(&tree, *key, &hashes);
            // Op-proofs on the old root that the claim gadget accepts (for insert and update).
            let mut old_claims: Vec<ClaimWitness> = Vec::new();
            for siblings in &family {
                for w in claim_kinds(root, *key, siblings, &pool, &others) {
                    if claim.accepts(&w) {
                        old_claims.push(w);
                    }
                }
            }
            for value in pool.values {
                // new root -> number of accepted witnesses, per op
                let mut new_roots: [Vec<Hash>; 3] = [vec![], vec![], vec![]];
                let mut run = |w: TransitionWitness, stats: &mut Stats, rng: &mut Rng| {
                    stats.tried += 1;
                    let ok = transition.accepts(&w);
                    if ok {
                        stats.accepted += 1;
                        check_accepted_transition(&tree, &w, &pool, &resolve, stats);
                        let roots = &mut new_roots[w.op as usize];
                        if !roots.contains(&w.new_root) {
                            roots.push(w.new_root);
                        }
                    }
                    if (ok && stats.accepted.is_multiple_of(53)) || rng.below(40_000) == 0 {
                        assert_eq!(transition.accepts_full(&w), ok);
                        stats.full_checked += 1;
                    }
                };

                // --- insert (0) and update (1) ---
                for op_proof in &old_claims {
                    for new_siblings in one_slot_variants(&op_proof.siblings, &hashes) {
                        let new_root = circuit_root(*key, h1(*key, value), &new_siblings);
                        for divergence_level in divergences(&new_siblings) {
                            for op in [0, 1] {
                                run(
                                    TransitionWitness {
                                        op,
                                        old_root: root,
                                        new_root,
                                        op_key: *key,
                                        op_value: value,
                                        siblings: new_siblings.clone(),
                                        op_proof: op_proof.clone(),
                                        divergence_level,
                                        last_sibling_children: openings[0],
                                    },
                                    &mut stats,
                                    &mut rng,
                                );
                            }
                        }
                    }
                }

                // --- delete (2): `value` is the deleted value ---
                for old_siblings in &family {
                    if !existence.accepts(root, *key, value, old_siblings) {
                        continue;
                    }
                    for new_siblings in one_slot_variants(old_siblings, &hashes) {
                        let mut terminals = vec![(false, EMPTY_VALUE, EMPTY_VALUE)];
                        terminals.extend(others.iter().map(|(k, v)| (true, *k, *v)));
                        for (case_ii, other_key, other_value) in terminals {
                            let terminal = if case_ii {
                                h1(other_key, other_value)
                            } else {
                                EMPTY_HASH
                            };
                            let new_root = circuit_root(*key, terminal, &new_siblings);
                            let op_proof = ClaimWitness {
                                root: new_root,
                                key: *key,
                                value: EMPTY_VALUE,
                                existence: false,
                                siblings: new_siblings.clone(),
                                case_ii,
                                other_key,
                                other_value,
                            };
                            for divergence_level in divergences(old_siblings) {
                                for opening in &openings {
                                    run(
                                        TransitionWitness {
                                            op: 2,
                                            old_root: root,
                                            new_root,
                                            op_key: *key,
                                            op_value: value,
                                            siblings: old_siblings.clone(),
                                            op_proof: op_proof.clone(),
                                            divergence_level,
                                            last_sibling_children: *opening,
                                        },
                                        &mut stats,
                                        &mut rng,
                                    );
                                }
                            }
                        }
                    }
                }

                // Determinism: one new root per (old root, op, key, value), whatever the witness.
                for (op, roots) in new_roots.iter().enumerate() {
                    assert!(
                        roots.len() <= 1,
                        "op {op}: {} new roots\n{tree:?}\nkey {key}",
                        roots.len()
                    );
                }
                // Completeness on canonical trees: the op the dictionary allows is provable
                // whenever the canonical result fits the gadget's depth.
                if is_canonical(&tree) {
                    let present = tree.get(*key);
                    let mut entries: Vec<_> = tree
                        .leaves()
                        .into_iter()
                        .filter(|(k, _)| k != key)
                        .collect();
                    let fits = |entries: &[(RawValue, RawValue)]| {
                        // No other key shares this key's whole modelled path, and the walk fits.
                        entries.iter().all(|(k, _)| k == key || k.0[0] != key.0[0])
                            && canonical(entries).walk(*key).0.len() <= MAX_DEPTH
                    };
                    let with_key: Vec<_> = entries.iter().cloned().chain([(*key, value)]).collect();
                    if present == Lookup::None && fits(&with_key) {
                        assert_eq!(new_roots[0], vec![canonical(&with_key).hash()]);
                    }
                    if matches!(present, Lookup::Some(_)) && tree.openable(*key, MAX_DEPTH) {
                        assert_eq!(new_roots[1], vec![canonical(&with_key).hash()]);
                    }
                    if present == Lookup::Some(value) && tree.openable(*key, MAX_DEPTH) {
                        entries.retain(|(k, _)| k != key);
                        assert_eq!(new_roots[2], vec![canonical(&entries).hash()]);
                    }
                }
            }
        }
    }
    println!(
        "transitions: tried {}, accepted {}, cross-checked {}, canonical results checked {}",
        stats.tried, stats.accepted, stats.full_checked, stats.canonical_checked
    );
    assert!(stats.accepted > 1000 && stats.full_checked > 20 && stats.canonical_checked > 200);
}
