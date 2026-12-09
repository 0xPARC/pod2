//! # Evidence (not a finding): native tree vs circuit, against a `HashMap` ground truth
//!
//! A property test at the MainPod's medium depth (32). Random dictionaries (Int keys, hash-like
//! keys, keys with long shared path prefixes) go through random insert / update / delete
//! sequences on the native `MerkleTree`. For every honest proof, and for a set of mutations of
//! it, three things are compared:
//!
//! - the **ground truth**, computed from a plain `HashMap` (for transitions: the precondition on
//!   the key, and `new_root ==` the root of a tree built from scratch from the new map);
//! - the **native verifier** (`merkletree::verify`, `verify_nonexistence`,
//!   `verify_state_transition`);
//! - the **circuit** (`verify_merkle_proof_circuit`, `verify_merkle_state_transition_circuit`,
//!   raw witnesses).
//!
//! Asserted:
//! - honest proofs are accepted by both, and the native tree's new root is the from-scratch root
//!   (the native ops are deterministic and canonical);
//! - **the circuit never accepts a false claim**;
//! - the native transition verifier never accepts a false claim;
//! - the native claim verifiers accept a false claim only in the `merkle-1` class
//!   (non-existence with an other-leaf terminal that isn't on the key's path); the test counts
//!   those and requires that there are some, so it also documents that finding.
//!
//! Known harmless disagreements, not asserted on: the circuit ignores `EMPTY` siblings after the
//! deepest non-empty one, while the native verifier hashes every sibling it is given (so it
//! rejects a true claim padded with empty siblings, and accepts roots like `H2(leaf, EMPTY)` that
//! the circuit can't open).

use std::collections::HashMap;

use super::merkle_common::{
    circuit_root, deepest_sibling, h1, key_with_path, ClaimCircuit, ClaimWitness, Rng,
    TransitionCircuit, TransitionWitness,
};
use crate::{
    backends::plonky2::primitives::merkletree::{
        self, MerkleProof, MerkleTree, MerkleTreeOp, MerkleTreeStateTransitionProof,
    },
    middleware::{hash_str, Hash, RawValue, EMPTY_HASH, EMPTY_VALUE},
};

const MAX_DEPTH: usize = 32;
/// Number of random dictionaries; each goes through 14 ops. `MERKLE_EVIDENCE_ROUNDS` overrides.
const DEFAULT_ROUNDS: usize = 10;

type Dict = HashMap<RawValue, RawValue>;

fn random_key(rng: &mut Rng) -> RawValue {
    match rng.below(4) {
        // Int keys: path = low 32 bits.
        0 => RawValue::from(rng.below(64) as i64),
        // Hash-like keys.
        1 => RawValue::from(hash_str(&format!("key-{}", rng.below(1000)))),
        // Long shared prefixes: only the top path bits differ.
        2 => key_with_path(((rng.below(8) as u64) << 28) | 0x00ab_cdef, rng.next() % 4),
        // Short shared prefixes.
        _ => key_with_path(rng.next() % 32, rng.next() % 4),
    }
}

/// Keys whose first 32 path bits coincide can't share a provable container (H4): keep them out.
fn fits(dict: &Dict, key: &RawValue) -> bool {
    let low = |k: &RawValue| k.0[0].0 & 0xffff_ffff;
    dict.keys().all(|k| k == key || low(k) != low(key))
}

fn root_of(dict: &Dict) -> Hash {
    MerkleTree::new(dict).root()
}

fn random_hash(rng: &mut Rng) -> Hash {
    h1(
        RawValue::from(rng.next() as i64),
        RawValue::from(rng.next() as i64),
    )
}

/// One claim witness in native and circuit form. `value = None` is a non-existence claim.
struct Claim {
    key: RawValue,
    value: Option<RawValue>,
    proof: MerkleProof,
}

impl Claim {
    fn truth(&self, dict: &Dict) -> bool {
        dict.get(&self.key).copied() == self.value
    }
    fn native(&self, root: Hash) -> bool {
        match self.value {
            Some(v) => merkletree::verify(root, &self.proof, &self.key, &v).is_ok(),
            None => merkletree::verify_nonexistence(root, &self.proof, &self.key).is_ok(),
        }
    }
    fn witness(&self, root: Hash) -> Option<ClaimWitness> {
        (self.proof.siblings.len() <= MAX_DEPTH).then(|| ClaimWitness {
            root,
            key: self.key,
            value: self.value.unwrap_or(EMPTY_VALUE),
            existence: self.value.is_some(),
            siblings: self.proof.siblings.clone(),
            case_ii: self.value.is_none() && self.proof.other_leaf.is_some(),
            other_key: self.proof.other_leaf.map_or(EMPTY_VALUE, |l| l.0),
            other_value: self.proof.other_leaf.map_or(EMPTY_VALUE, |l| l.1),
        })
    }
}

fn sibling_mutations(siblings: &[Hash], rng: &mut Rng) -> Vec<Vec<Hash>> {
    let mut out = vec![siblings.to_vec()];
    let mut push = |s: Vec<Hash>| out.push(s);
    if !siblings.is_empty() {
        push(siblings[..siblings.len() - 1].to_vec());
        let i = rng.below(siblings.len());
        for h in [EMPTY_HASH, random_hash(rng)] {
            let mut s = siblings.to_vec();
            s[i] = h;
            push(s);
        }
    }
    for h in [EMPTY_HASH, random_hash(rng)] {
        let mut s = siblings.to_vec();
        s.push(h);
        push(s);
    }
    out
}

fn claim_candidates(tree: &MerkleTree, dict: &Dict, key: RawValue, rng: &mut Rng) -> Vec<Claim> {
    let entries: Vec<(RawValue, RawValue)> = dict.iter().map(|(k, v)| (*k, *v)).collect();
    // Proofs to start from: this key's honest proof, and other keys' honest proofs.
    let mut proofs: Vec<MerkleProof> = Vec::new();
    match dict.get(&key) {
        Some(_) => proofs.push(tree.prove(&key).unwrap().1),
        None => proofs.push(tree.prove_nonexistence(&key).unwrap()),
    }
    for _ in 0..2 {
        if !entries.is_empty() {
            let (k, _) = rng.pick(&entries);
            proofs.push(tree.prove(k).unwrap().1);
        }
        proofs.push(
            tree.prove_nonexistence(&random_key_absent(dict, rng))
                .unwrap(),
        );
    }

    let mut values = vec![None, Some(RawValue::from(424242)), Some(EMPTY_VALUE)];
    values.extend(dict.get(&key).map(|v| Some(*v)));
    values.extend(entries.first().map(|(_, v)| Some(*v)));

    let mut others: Vec<Option<(RawValue, RawValue)>> = vec![None];
    others.extend(dict.get(&key).map(|v| Some((key, *v))));
    for _ in 0..2 {
        if !entries.is_empty() {
            others.push(Some(*rng.pick(&entries)));
        }
    }

    let mut out = Vec::new();
    for proof in &proofs {
        for siblings in sibling_mutations(&proof.siblings, rng) {
            for value in &values {
                let mut other_leaves = others.clone();
                other_leaves.push(proof.other_leaf);
                for other_leaf in other_leaves {
                    out.push(Claim {
                        key,
                        value: *value,
                        proof: MerkleProof {
                            existence: value.is_some(),
                            siblings: siblings.clone(),
                            other_leaf,
                        },
                    });
                }
            }
        }
    }
    // The merkle-1 forgery, explicitly: another member's existence proof as "other leaf".
    for (k, v) in entries.iter().filter(|(k, _)| *k != key).take(3) {
        out.push(Claim {
            key,
            value: None,
            proof: MerkleProof {
                existence: false,
                siblings: tree.prove(k).unwrap().1.siblings,
                other_leaf: Some((*k, *v)),
            },
        });
    }
    out
}

fn random_key_absent(dict: &Dict, rng: &mut Rng) -> RawValue {
    loop {
        let key = random_key(rng);
        if !dict.contains_key(&key) {
            return key;
        }
    }
}

fn transition_witness(p: &MerkleTreeStateTransitionProof) -> Option<TransitionWitness> {
    (p.siblings.len() <= MAX_DEPTH && p.op_proof.siblings.len() <= MAX_DEPTH).then(|| {
        TransitionWitness {
            op: p.op as u64,
            old_root: p.old_root,
            new_root: p.new_root,
            op_key: p.op_key,
            op_value: p.op_value,
            siblings: p.siblings.clone(),
            op_proof: ClaimWitness {
                root: if p.op == MerkleTreeOp::Delete {
                    p.new_root
                } else {
                    p.old_root
                },
                key: p.op_key,
                value: p.value.unwrap_or(EMPTY_VALUE),
                existence: p.op_proof.existence,
                siblings: p.op_proof.siblings.clone(),
                case_ii: !p.op_proof.existence && p.op_proof.other_leaf.is_some(),
                other_key: p.op_proof.other_leaf.map_or(EMPTY_VALUE, |l| l.0),
                other_value: p.op_proof.other_leaf.map_or(EMPTY_VALUE, |l| l.1),
            },
            divergence_level: deepest_sibling(&p.siblings),
            last_sibling_children: p.last_sibling_children.unwrap_or((EMPTY_HASH, EMPTY_HASH)),
        }
    })
}

/// Whether the statement a transition proof stands for is true, given the dictionaries of the
/// roots we know.
fn transition_truth(p: &MerkleTreeStateTransitionProof, known: &[(Hash, &Dict)]) -> bool {
    let Some((_, old)) = known.iter().find(|(root, _)| *root == p.old_root) else {
        return false;
    };
    let mut new: Dict = (*old).clone();
    let present = old.contains_key(&p.op_key);
    match p.op {
        MerkleTreeOp::Insert if !present => new.insert(p.op_key, p.op_value),
        MerkleTreeOp::Update if present => new.insert(p.op_key, p.op_value),
        MerkleTreeOp::Delete if present => new.remove(&p.op_key),
        _ => return false,
    };
    root_of(&new) == p.new_root
}

fn transition_mutations(
    p: &MerkleTreeStateTransitionProof,
    dict: &Dict,
    rng: &mut Rng,
) -> Vec<MerkleTreeStateTransitionProof> {
    let entries: Vec<(RawValue, RawValue)> = dict.iter().map(|(k, v)| (*k, *v)).collect();
    let ops = [
        MerkleTreeOp::Insert,
        MerkleTreeOp::Update,
        MerkleTreeOp::Delete,
    ];
    let mut out = Vec::new();

    // Relabel the op, with and without swapping the roots, with every existence flag / value.
    for op in ops {
        for swap in [false, true] {
            for existence in [false, true] {
                for value in [p.value, Some(p.op_value), None] {
                    let mut m = p.clone();
                    m.op = op;
                    if swap {
                        (m.old_root, m.new_root) = (p.new_root, p.old_root);
                    }
                    m.op_proof.existence = existence;
                    m.value = value;
                    out.push(m);
                }
            }
        }
    }
    // Other key / value.
    for key in entries
        .iter()
        .map(|(k, _)| *k)
        .take(2)
        .chain([random_key_absent(dict, rng)])
    {
        let mut m = p.clone();
        m.op_key = key;
        out.push(m);
    }
    for value in [RawValue::from(777), EMPTY_VALUE] {
        let mut m = p.clone();
        m.op_value = value;
        out.push(m.clone());
        m.value = Some(value);
        out.push(m);
    }
    // Sibling edits on either side.
    for s in sibling_mutations(&p.siblings, rng) {
        let mut m = p.clone();
        m.siblings = s;
        out.push(m);
    }
    for s in sibling_mutations(&p.op_proof.siblings, rng) {
        let mut m = p.clone();
        m.op_proof.siblings = s;
        out.push(m);
    }
    // Other-leaf edits.
    let mut other_leaves = vec![None, Some((p.op_key, p.op_value))];
    other_leaves.extend(entries.iter().take(2).map(|kv| Some(*kv)));
    for other_leaf in other_leaves {
        let mut m = p.clone();
        m.op_proof.other_leaf = other_leaf;
        out.push(m);
    }
    // Sibling-opening edits.
    for children in [
        None,
        Some((EMPTY_HASH, EMPTY_HASH)),
        Some((random_hash(rng), random_hash(rng))),
    ] {
        let mut m = p.clone();
        m.last_sibling_children = children;
        out.push(m);
    }

    // Self-consistent forgeries: the new root is recomputed for a different tree shape.
    let leaf = h1(p.op_key, p.op_value);
    match p.op {
        // Delete that leaves an empty slot instead of moving the sibling leaf up (#577).
        MerkleTreeOp::Delete => {
            let uncollapsed = MerkleProof {
                existence: false,
                siblings: p.siblings.clone(),
                other_leaf: None,
            };
            for children in [
                None,
                Some((EMPTY_HASH, EMPTY_HASH)),
                p.last_sibling_children,
            ] {
                let mut m = p.clone();
                m.op_proof = uncollapsed.clone();
                m.new_root = circuit_root(p.op_key, EMPTY_HASH, &p.siblings);
                m.last_sibling_children = children;
                out.push(m);
            }
            // Delete that moves the sibling leaf up by fewer / more levels than canonical.
            if let Some((k, v)) = p.op_proof.other_leaf {
                for extra in 1..3 {
                    let mut s = p.op_proof.siblings.clone();
                    s.extend(std::iter::repeat_n(EMPTY_HASH, extra - 1));
                    s.push(random_hash(rng));
                    let mut m = p.clone();
                    m.op_proof.siblings = s.clone();
                    m.new_root = circuit_root(p.op_key, h1(k, v), &s);
                    out.push(m);
                }
            }
        }
        // Insert that pushes the two leaves deeper than their divergence level, or puts the new
        // leaf next to the old one without pushing down.
        MerkleTreeOp::Insert => {
            if let (Some(d), Some(_)) = (p.siblings.len().checked_sub(1), p.op_proof.other_leaf) {
                let mut deeper = p.siblings[..d].to_vec();
                deeper.push(EMPTY_HASH);
                deeper.push(p.siblings[d]);
                let mut m = p.clone();
                m.new_root = circuit_root(p.op_key, leaf, &deeper);
                m.siblings = deeper;
                out.push(m);
                if d > 0 {
                    let mut shallower = p.siblings[..d - 1].to_vec();
                    shallower.push(p.siblings[d]);
                    let mut m = p.clone();
                    m.new_root = circuit_root(p.op_key, leaf, &shallower);
                    m.siblings = shallower;
                    out.push(m);
                }
            }
            // Insert over an existing leaf: replace the terminal's sibling set arbitrarily.
            for s in sibling_mutations(&p.siblings, rng) {
                let mut m = p.clone();
                m.new_root = circuit_root(p.op_key, leaf, &s);
                m.siblings = s;
                out.push(m);
            }
        }
        // Update that also swaps a sibling.
        MerkleTreeOp::Update => {
            for s in sibling_mutations(&p.siblings, rng) {
                let mut m = p.clone();
                m.new_root = circuit_root(p.op_key, leaf, &s);
                m.siblings = s;
                out.push(m);
            }
        }
        MerkleTreeOp::ReadOnly => unreachable!(),
    }
    out
}

#[test]
fn native_and_circuit_against_ground_truth() {
    let claim = ClaimCircuit::new(MAX_DEPTH);
    let transition = TransitionCircuit::new(MAX_DEPTH);
    let mut rng = Rng(0x0dd_ba11_5eed_cafe);

    let rounds: usize = std::env::var("MERKLE_EVIDENCE_ROUNDS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(DEFAULT_ROUNDS);

    let (mut claims, mut claims_accepted, mut native_false_claims) = (0u64, 0u64, 0u64);
    let (mut transitions, mut transitions_accepted) = (0u64, 0u64);
    let (mut honest_ops, mut full_checked) = (0u64, 0u64);

    for round in 0..rounds {
        let mut dict = Dict::new();
        let mut tree = MerkleTree::new(&dict);
        for step in 0..14 {
            assert_eq!(tree.root(), root_of(&dict));
            let root = tree.root();

            // --- claims on the current tree ---
            let mut keys: Vec<RawValue> = dict.keys().copied().take(3).collect();
            keys.push(random_key_absent(&dict, &mut rng));
            for key in keys {
                // Honest proof first.
                let honest = match dict.get(&key) {
                    Some(v) => Claim {
                        key,
                        value: Some(*v),
                        proof: tree.prove(&key).unwrap().1,
                    },
                    None => Claim {
                        key,
                        value: None,
                        proof: tree.prove_nonexistence(&key).unwrap(),
                    },
                };
                assert!(honest.truth(&dict) && honest.native(root));
                assert!(claim.accepts(&honest.witness(root).unwrap()));

                for c in claim_candidates(&tree, &dict, key, &mut rng) {
                    claims += 1;
                    let truth = c.truth(&dict);
                    let circuit_ok = c.witness(root).is_some_and(|w| claim.accepts(&w));
                    // The circuit never accepts a false claim.
                    assert!(
                        !circuit_ok || truth,
                        "round {round} step {step}: {:?}",
                        c.proof
                    );
                    claims_accepted += circuit_ok as u64;
                    if c.native(root) && !truth {
                        // merkle-1: only non-existence claims with an other-leaf terminal.
                        assert!(c.value.is_none() && c.proof.other_leaf.is_some());
                        native_false_claims += 1;
                    }
                }
            }

            // --- one random op, honest and mutated ---
            let entries: Vec<(RawValue, RawValue)> = dict.iter().map(|(k, v)| (*k, *v)).collect();
            let old_dict = dict.clone();
            let value = RawValue::from(rng.below(1000) as i64);
            let proof = match rng.below(if entries.is_empty() { 1 } else { 4 }) {
                0 | 1 => {
                    let key = random_key_absent(&dict, &mut rng);
                    if !fits(&dict, &key) {
                        continue;
                    }
                    dict.insert(key, value);
                    tree.insert(&key, &value).unwrap()
                }
                2 => {
                    let (key, _) = *rng.pick(&entries);
                    dict.insert(key, value);
                    tree.update(&key, &value).unwrap()
                }
                _ => {
                    let (key, _) = *rng.pick(&entries);
                    dict.remove(&key);
                    tree.delete(&key).unwrap()
                }
            };
            honest_ops += 1;
            // Native ops are canonical, and the honest proof passes both verifiers.
            assert_eq!(proof.new_root, root_of(&dict));
            let known = [(proof.old_root, &old_dict), (proof.new_root, &dict)];
            assert!(transition_truth(&proof, &known));
            merkletree::verify_state_transition(&proof).unwrap();
            let w = transition_witness(&proof).unwrap();
            assert!(transition.accepts(&w));
            if honest_ops % 16 == 0 {
                assert!(transition.accepts_full(&w));
                full_checked += 1;
            }

            for m in transition_mutations(&proof, &old_dict, &mut rng) {
                transitions += 1;
                let truth = transition_truth(&m, &known);
                let circuit_ok = transition_witness(&m).is_some_and(|w| transition.accepts(&w));
                let native_ok = merkletree::verify_state_transition(&m).is_ok();
                // Neither verifier accepts a false transition.
                assert!(
                    !circuit_ok || truth,
                    "circuit, round {round} step {step}: {m:?}"
                );
                assert!(
                    !native_ok || truth,
                    "native, round {round} step {step}: {m:?}"
                );
                transitions_accepted += circuit_ok as u64;
            }
        }
    }
    println!(
        "claims: {claims} tried, {claims_accepted} accepted by the circuit (all true), \
         {native_false_claims} false ones accepted natively (merkle-1)"
    );
    println!(
        "transitions: {honest_ops} honest ops ({full_checked} fully proved), {transitions} \
         mutations tried, {transitions_accepted} accepted by the circuit (all true)"
    );
    assert!(honest_ops > 80 && claims > 50_000 && transitions > 5_000);
    assert!(native_false_claims > 0);
}

/// The one place where the native existence verifier and the circuit read a proof differently
/// (Info, no false statement on either side): `EMPTY` siblings below the deepest non-empty one.
/// The circuit skips them (the terminal sits right below the deepest non-empty sibling); the
/// native verifier hashes every sibling it is given.
#[test]
fn native_and_circuit_disagree_on_trailing_empty_siblings() {
    use super::merkle_common::h2;

    let claim = ClaimCircuit::new(MAX_DEPTH);
    let (k, v) = (key_with_path(0b0, 1), RawValue::from(5));
    let leaf = h1(k, v);
    let existence = |siblings: Vec<Hash>| MerkleProof {
        existence: true,
        siblings,
        other_leaf: None,
    };

    // 1. Root = H2(leaf, EMPTY): a non-canonical tree (the native tree would use `leaf` itself).
    //    Natively `Contains(root, k, v)` verifies; the circuit has no witness for it.
    let uncollapsed = h2(leaf, EMPTY_HASH);
    merkletree::verify(uncollapsed, &existence(vec![EMPTY_HASH]), &k, &v).unwrap();
    for siblings in [vec![], vec![EMPTY_HASH], vec![EMPTY_HASH, EMPTY_HASH]] {
        assert!(!claim.accepts(&ClaimWitness::existence(uncollapsed, k, v, siblings)));
    }
    // Natively even `H2(EMPTY, EMPTY)` nodes hash through (`compute_root_from_node` doesn't use
    // `Intermediate::new`'s shortcut).
    let hollow = h2(h2(EMPTY_HASH, EMPTY_HASH), EMPTY_HASH);
    let absent = MerkleProof {
        existence: false,
        siblings: vec![EMPTY_HASH, EMPTY_HASH],
        other_leaf: None,
    };
    merkletree::verify_nonexistence(hollow, &absent, &k).unwrap();
    assert!(!claim.accepts(&ClaimWitness::absent_empty(
        hollow,
        k,
        absent.siblings.clone()
    )));

    // 2. Root = leaf (canonical single-entry tree): the claim is true. The circuit accepts it
    //    with any number of trailing empty siblings; the native verifier only without them.
    merkletree::verify(leaf, &existence(vec![]), &k, &v).unwrap();
    assert!(merkletree::verify(leaf, &existence(vec![EMPTY_HASH]), &k, &v).is_err());
    assert!(claim.accepts_full(&ClaimWitness::existence(leaf, k, v, vec![])));
    assert!(claim.accepts_full(&ClaimWitness::existence(
        leaf,
        k,
        v,
        vec![EMPTY_HASH, EMPTY_HASH]
    )));
}
