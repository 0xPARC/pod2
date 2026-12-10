//! Shared helpers for the `merkle_*` PoCs and evidence tests (not a finding).
//!
//! The harnesses here drive the Merkle gadgets of
//! `src/backends/plonky2/primitives/merkletree/circuit.rs` with **raw** witnesses: every prover
//! input (roots, keys, values, flags, sibling arrays, divergence level, sibling opening) is set
//! directly, bypassing `set_targets` and every native check, which is what a malicious prover
//! does.
//!
//! Two acceptance oracles are offered:
//! - [`accepts`]: runs plonky2's witness generation only (`generate_partial_witness`). In these
//!   gadgets every assertion is a copy constraint (`connect`, `assert_zero`, `assert_bool`,
//!   `conditional_assert_eq`), and every gate output is a function of its inputs, so a witness
//!   is rejected exactly when witness generation finds a copy-constraint conflict. This is
//!   ~1000x faster than proving, so it is used for the large test matrices.
//! - [`accepts_full`]: proves and verifies. Used on everything the fast oracle accepts in the
//!   PoCs (and on samples in the matrices), so "accepted" always means "a verifying proof
//!   exists".

use plonky2::{
    field::types::Field,
    hash::hash_types::HashOut,
    iop::{
        generator::generate_partial_witness,
        witness::{PartialWitness, WitnessWrite},
    },
    plonk::{circuit_builder::CircuitBuilder, circuit_data::CircuitConfig},
};

use crate::{
    backends::plonky2::{
        basetypes::{CircuitData, C, D},
        primitives::merkletree::{
            keypath, kv_hash, verify_merkle_proof_circuit, verify_merkle_proof_existence_circuit,
            verify_merkle_state_transition_circuit, MerkleClaimAndProofTarget,
            MerkleProofExistenceTarget, MerkleTreeStateTransitionProofTarget,
        },
    },
    middleware::{hash_tagged, Hash, HashDomain, RawValue, EMPTY_HASH, EMPTY_VALUE, F},
};

/// The "leaf at the root" sentinel of `divergence_level` (`merkletree::MAX_DEPTH`, private).
pub(super) const DIV_SENTINEL: u64 = 256;

/// Raw node hash: `flag` 1 is a leaf (`HashDomain::MerkleLeaf`), 2 an intermediate node
/// (`HashDomain::MerkleNode`). (Originally the flag filled the initial Poseidon state; since
/// domain-tagged hashing it selects the domain.)
pub(super) fn hash_with_flag(flag: u64, inputs: [F; 8]) -> Hash {
    let domain = match flag {
        1 => HashDomain::MerkleLeaf,
        2 => HashDomain::MerkleNode,
        _ => panic!("no Merkle domain for flag {flag}"),
    };
    hash_tagged(domain, &inputs)
}

/// Leaf node hash `H1(key, value)`.
pub(super) fn h1(key: RawValue, value: RawValue) -> Hash {
    kv_hash(&key, Some(value))
}

/// Intermediate node hash `H2(left, right)`, **without** the native shortcut that maps
/// `(EMPTY, EMPTY)` to `EMPTY`.
pub(super) fn h2(left: Hash, right: Hash) -> Hash {
    hash_with_flag(
        2,
        [
            left.0[0], left.0[1], left.0[2], left.0[3], right.0[0], right.0[1], right.0[2],
            right.0[3],
        ],
    )
}

/// A key whose path starts with the given bits (bit `i` of element 0) and that is otherwise
/// tagged by `tag`, so that several distinct keys can share a path prefix.
pub(super) fn key_with_path(path_bits: u64, tag: u64) -> RawValue {
    RawValue([
        F::from_canonical_u64(path_bits),
        F::from_canonical_u64(tag),
        F::ZERO,
        F::ZERO,
    ])
}

/// The root the circuit computes for a leaf hash, a key and a sibling array
/// (`compute_root_from_leaf`): the terminal sits right below the deepest non-empty sibling, and
/// siblings past it are ignored.
pub(super) fn circuit_root(key: RawValue, terminal: Hash, siblings: &[Hash]) -> Hash {
    let path = keypath(key);
    let depth = siblings
        .iter()
        .rposition(|s| *s != EMPTY_HASH)
        .map_or(0, |i| i + 1);
    let mut h = terminal;
    for i in (0..depth).rev() {
        h = if path[i] {
            h2(siblings[i], h)
        } else {
            h2(h, siblings[i])
        };
    }
    h
}

/// Pads a sibling list with `EMPTY_HASH` up to `max_depth`.
pub(super) fn pad(siblings: &[Hash], max_depth: usize) -> Vec<Hash> {
    assert!(siblings.len() <= max_depth);
    let mut v = siblings.to_vec();
    v.resize(max_depth, EMPTY_HASH);
    v
}

fn set_hash(pw: &mut PartialWitness<F>, t: plonky2::hash::hash_types::HashOutTarget, h: Hash) {
    pw.set_hash_target(t, HashOut { elements: h.0 }).unwrap();
}

/// Every prover input of `verify_merkle_proof_circuit`.
#[derive(Clone, Debug)]
pub(super) struct ClaimWitness {
    pub root: Hash,
    pub key: RawValue,
    pub value: RawValue,
    pub existence: bool,
    pub siblings: Vec<Hash>,
    pub case_ii: bool,
    pub other_key: RawValue,
    pub other_value: RawValue,
}

impl ClaimWitness {
    pub fn existence(root: Hash, key: RawValue, value: RawValue, siblings: Vec<Hash>) -> Self {
        Self {
            root,
            key,
            value,
            existence: true,
            siblings,
            case_ii: false,
            other_key: EMPTY_VALUE,
            other_value: EMPTY_VALUE,
        }
    }
    /// Non-existence with an empty terminal (case i).
    pub fn absent_empty(root: Hash, key: RawValue, siblings: Vec<Hash>) -> Self {
        Self {
            root,
            key,
            value: EMPTY_VALUE,
            existence: false,
            siblings,
            case_ii: false,
            other_key: EMPTY_VALUE,
            other_value: EMPTY_VALUE,
        }
    }
    /// Non-existence with a different-key leaf terminal (case ii).
    pub fn absent_other(
        root: Hash,
        key: RawValue,
        siblings: Vec<Hash>,
        other: (RawValue, RawValue),
    ) -> Self {
        Self {
            root,
            key,
            value: EMPTY_VALUE,
            existence: false,
            siblings,
            case_ii: true,
            other_key: other.0,
            other_value: other.1,
        }
    }
}

fn set_claim(
    pw: &mut PartialWitness<F>,
    t: &MerkleClaimAndProofTarget,
    w: &ClaimWitness,
    max_depth: usize,
) {
    set_hash(pw, t.root, w.root);
    pw.set_target_arr(&t.key.elements, &w.key.0).unwrap();
    pw.set_target_arr(&t.value.elements, &w.value.0).unwrap();
    pw.set_bool_target(t.existence, w.existence).unwrap();
    pw.set_bool_target(t.case_ii_selector, w.case_ii).unwrap();
    pw.set_target_arr(&t.other_key.elements, &w.other_key.0)
        .unwrap();
    pw.set_target_arr(&t.other_value.elements, &w.other_value.0)
        .unwrap();
    let siblings = pad(&w.siblings, max_depth);
    for (st, s) in t.siblings.iter().zip(siblings) {
        set_hash(pw, *st, s);
    }
}

fn fast_accepts(data: &CircuitData, pw: PartialWitness<F>) -> bool {
    generate_partial_witness(pw, &data.prover_only, &data.common).is_ok()
}

fn full_accepts(data: &CircuitData, pw: PartialWitness<F>) -> bool {
    match data.prove(pw) {
        Ok(proof) => data.verify(proof).is_ok(),
        Err(_) => false,
    }
}

/// `verify_merkle_proof_circuit` (existence and non-existence), as used by the MainPod's medium
/// Contains/NotContains slots.
pub(super) struct ClaimCircuit {
    pub max_depth: usize,
    data: CircuitData,
    target: MerkleClaimAndProofTarget,
}

impl ClaimCircuit {
    pub fn new(max_depth: usize) -> Self {
        let mut builder = CircuitBuilder::<F, D>::new(CircuitConfig::standard_recursion_config());
        let target = MerkleClaimAndProofTarget::new_virtual(max_depth, &mut builder);
        verify_merkle_proof_circuit(&mut builder, &target);
        Self {
            max_depth,
            data: builder.build::<C>(),
            target,
        }
    }
    fn pw(&self, w: &ClaimWitness) -> PartialWitness<F> {
        let mut pw = PartialWitness::<F>::new();
        set_claim(&mut pw, &self.target, w, self.max_depth);
        pw
    }
    pub fn accepts(&self, w: &ClaimWitness) -> bool {
        fast_accepts(&self.data, self.pw(w))
    }
    pub fn accepts_full(&self, w: &ClaimWitness) -> bool {
        full_accepts(&self.data, self.pw(w))
    }
}

/// `verify_merkle_proof_existence_circuit`, as used by the MainPod's small Contains slots, the
/// vd-set membership and `OpenInputStatement`.
pub(super) struct ExistenceCircuit {
    pub max_depth: usize,
    data: CircuitData,
    target: MerkleProofExistenceTarget,
}

impl ExistenceCircuit {
    pub fn new(max_depth: usize) -> Self {
        let mut builder = CircuitBuilder::<F, D>::new(CircuitConfig::standard_recursion_config());
        let target = MerkleProofExistenceTarget::new_virtual(max_depth, &mut builder);
        verify_merkle_proof_existence_circuit(&mut builder, &target);
        Self {
            max_depth,
            data: builder.build::<C>(),
            target,
        }
    }
    fn pw(
        &self,
        root: Hash,
        key: RawValue,
        value: RawValue,
        siblings: &[Hash],
    ) -> PartialWitness<F> {
        let mut pw = PartialWitness::<F>::new();
        set_hash(&mut pw, self.target.root, root);
        pw.set_target_arr(&self.target.key.elements, &key.0)
            .unwrap();
        pw.set_target_arr(&self.target.value.elements, &value.0)
            .unwrap();
        for (st, s) in self
            .target
            .siblings
            .iter()
            .zip(pad(siblings, self.max_depth))
        {
            set_hash(&mut pw, *st, s);
        }
        pw
    }
    pub fn accepts(&self, root: Hash, key: RawValue, value: RawValue, siblings: &[Hash]) -> bool {
        fast_accepts(&self.data, self.pw(root, key, value, siblings))
    }
    pub fn accepts_full(
        &self,
        root: Hash,
        key: RawValue,
        value: RawValue,
        siblings: &[Hash],
    ) -> bool {
        full_accepts(&self.data, self.pw(root, key, value, siblings))
    }
}

/// Every prover input of `verify_merkle_state_transition_circuit`.
///
/// `op`: 0 = insert, 1 = update, 2 = delete. `op_proof.root` and `op_proof.key` are connected by
/// the circuit to the claim root (old root; new root for a delete) and `op_key`; they are set
/// here from `op_proof` as given, so an inconsistent witness is simply rejected.
#[derive(Clone, Debug)]
pub(super) struct TransitionWitness {
    pub op: u64,
    pub old_root: Hash,
    pub new_root: Hash,
    pub op_key: RawValue,
    pub op_value: RawValue,
    pub siblings: Vec<Hash>,
    pub op_proof: ClaimWitness,
    pub divergence_level: u64,
    pub last_sibling_children: (Hash, Hash),
}

/// `verify_merkle_state_transition_circuit`, as used by the MainPod's transition slots and by the
/// public-statements tree.
pub(super) struct TransitionCircuit {
    pub max_depth: usize,
    data: CircuitData,
    target: MerkleTreeStateTransitionProofTarget,
}

impl TransitionCircuit {
    pub fn new(max_depth: usize) -> Self {
        let mut builder = CircuitBuilder::<F, D>::new(CircuitConfig::standard_recursion_config());
        let target = MerkleTreeStateTransitionProofTarget::new_virtual(max_depth, &mut builder);
        verify_merkle_state_transition_circuit(&mut builder, &target);
        Self {
            max_depth,
            data: builder.build::<C>(),
            target,
        }
    }
    fn pw(&self, w: &TransitionWitness) -> PartialWitness<F> {
        let t = &self.target;
        let mut pw = PartialWitness::<F>::new();
        pw.set_target(t.op, F::from_canonical_u64(w.op)).unwrap();
        set_hash(&mut pw, t.old_root, w.old_root);
        set_hash(&mut pw, t.new_root, w.new_root);
        pw.set_target_arr(&t.op_key.elements, &w.op_key.0).unwrap();
        pw.set_target_arr(&t.op_value.elements, &w.op_value.0)
            .unwrap();
        for (st, s) in t.siblings.iter().zip(pad(&w.siblings, self.max_depth)) {
            set_hash(&mut pw, *st, s);
        }
        set_claim(&mut pw, &t.op_proof, &w.op_proof, self.max_depth);
        pw.set_target(
            t.divergence_level,
            F::from_canonical_u64(w.divergence_level),
        )
        .unwrap();
        set_hash(
            &mut pw,
            t.last_sibling_children[0],
            w.last_sibling_children.0,
        );
        set_hash(
            &mut pw,
            t.last_sibling_children[1],
            w.last_sibling_children.1,
        );
        pw
    }
    pub fn accepts(&self, w: &TransitionWitness) -> bool {
        fast_accepts(&self.data, self.pw(w))
    }
    pub fn accepts_full(&self, w: &TransitionWitness) -> bool {
        full_accepts(&self.data, self.pw(w))
    }
}

/// The divergence level the circuit forces: the deepest non-empty sibling, or the sentinel.
pub(super) fn deepest_sibling(siblings: &[Hash]) -> u64 {
    siblings
        .iter()
        .rposition(|s| *s != EMPTY_HASH)
        .map_or(DIV_SENTINEL, |i| i as u64)
}

#[test]
fn helpers_match_the_native_tree() {
    use std::collections::HashMap;

    use crate::backends::plonky2::primitives::merkletree::MerkleTree;

    // h1/h2/circuit_root reproduce the native tree's hashes.
    let (ka, kb) = (key_with_path(0b0, 1), key_with_path(0b1, 2));
    let (va, vb) = (RawValue::from(10), RawValue::from(20));
    let tree = MerkleTree::new(&HashMap::from([(ka, va), (kb, vb)]));
    assert_eq!(tree.root(), h2(h1(ka, va), h1(kb, vb)));
    assert_eq!(tree.root(), circuit_root(ka, h1(ka, va), &[h1(kb, vb)]));
    assert_eq!(tree.root(), circuit_root(kb, h1(kb, vb), &[h1(ka, va)]));

    // The fast oracle and the full prover agree on an honest and on a forged claim.
    let claim = ClaimCircuit::new(4);
    let good = ClaimWitness::existence(tree.root(), ka, va, vec![h1(kb, vb)]);
    let bad = ClaimWitness::existence(tree.root(), ka, vb, vec![h1(kb, vb)]);
    assert!(claim.accepts(&good) && claim.accepts_full(&good));
    assert!(!claim.accepts(&bad) && !claim.accepts_full(&bad));
}

// ---------------------------------------------------------------------------------------------
// Abstract model: arbitrary (also non-canonical) trees, and the dictionary they stand for.
// ---------------------------------------------------------------------------------------------

/// A tree as a malicious prover can build it: any shape, leaves anywhere, and subtrees whose
/// preimage is not revealed (`Opaque`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) enum Node {
    Empty,
    Leaf(RawValue, RawValue),
    Inter(Box<Node>, Box<Node>),
    Opaque(Hash),
}

/// The result of resolving a key in a tree.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Lookup {
    Some(RawValue),
    None,
    /// The walk runs into an opaque subtree, or goes below the modelled depth.
    Unknown,
}

impl Node {
    pub fn inter(left: Node, right: Node) -> Node {
        Node::Inter(Box::new(left), Box::new(right))
    }
    pub fn leaf(kv: (RawValue, RawValue)) -> Node {
        Node::Leaf(kv.0, kv.1)
    }
    pub fn hash(&self) -> Hash {
        match self {
            Node::Empty => EMPTY_HASH,
            Node::Leaf(k, v) => h1(*k, *v),
            Node::Inter(l, r) => h2(l.hash(), r.hash()),
            Node::Opaque(h) => *h,
        }
    }

    /// The dictionary a tree stands for: `key -> value` iff the walk along the key's path ends
    /// in a leaf with that key. This is the abstract `mt(root).get(key)` of the spec, defined
    /// for every tree shape; it does not depend on whether a proof exists.
    pub fn get(&self, key: RawValue) -> Lookup {
        let path = keypath(key);
        let mut node = self;
        let mut depth = 0;
        loop {
            match node {
                Node::Empty => return Lookup::None,
                Node::Leaf(k, v) => {
                    return if *k == key {
                        Lookup::Some(*v)
                    } else {
                        Lookup::None
                    }
                }
                Node::Opaque(_) => return Lookup::Unknown,
                Node::Inter(l, r) => {
                    node = if path[depth] { r } else { l };
                    depth += 1;
                }
            }
        }
    }

    /// The honest walk for `key`: the siblings down to the terminal node, and that terminal.
    pub fn walk(&self, key: RawValue) -> (Vec<Hash>, &Node) {
        let path = keypath(key);
        let mut node = self;
        let mut siblings = Vec::new();
        while let Node::Inter(l, r) = node {
            let (next, sibling) = if path[siblings.len()] { (r, l) } else { (l, r) };
            siblings.push(sibling.hash());
            node = next;
        }
        (siblings, node)
    }

    /// Whether the circuit can open the terminal of `key`'s walk with a `max_depth` gadget: the
    /// terminal must be a leaf or an empty node, within depth, and (unless it is the root) its
    /// sibling must be non-empty, because the gadget places the terminal right below the
    /// deepest non-empty sibling.
    pub fn openable(&self, key: RawValue, max_depth: usize) -> bool {
        let (siblings, terminal) = self.walk(key);
        siblings.len() <= max_depth
            && !matches!(terminal, Node::Opaque(_))
            && siblings.last().is_none_or(|s| *s != EMPTY_HASH)
    }

    /// Every node of the tree (pre-order).
    pub fn nodes(&self) -> Vec<&Node> {
        let mut out = vec![self];
        if let Node::Inter(l, r) = self {
            out.extend(l.nodes());
            out.extend(r.nodes());
        }
        out
    }

    /// All `(key, value)` leaves physically present, wherever they sit.
    pub fn leaves(&self) -> Vec<(RawValue, RawValue)> {
        self.nodes()
            .into_iter()
            .filter_map(|n| match n {
                Node::Leaf(k, v) => Some((*k, *v)),
                _ => None,
            })
            .collect()
    }

    /// The tree obtained by hanging `terminal` at the end of `key`'s path below `siblings`, as
    /// the circuit computes it. Sibling hashes are resolved through `resolve`.
    pub fn rebuild(
        key: RawValue,
        terminal: Node,
        siblings: &[Hash],
        resolve: &dyn Fn(Hash) -> Node,
    ) -> Node {
        let path = keypath(key);
        let depth = siblings
            .iter()
            .rposition(|s| *s != EMPTY_HASH)
            .map_or(0, |i| i + 1);
        let mut node = terminal;
        for i in (0..depth).rev() {
            let sibling = resolve(siblings[i]);
            node = if path[i] {
                Node::inter(sibling, node)
            } else {
                Node::inter(node, sibling)
            };
        }
        node
    }
}

/// The canonical tree of a dictionary (what `MerkleTree::new` builds), as a model `Node`.
pub(super) fn canonical(entries: &[(RawValue, RawValue)]) -> Node {
    fn build(entries: &[(RawValue, RawValue)], level: usize) -> Node {
        match entries {
            [] => Node::Empty,
            [kv] => Node::leaf(*kv),
            _ => {
                let (right, left): (Vec<_>, Vec<_>) =
                    entries.iter().partition(|(k, _)| keypath(*k)[level]);
                Node::inter(build(&left, level + 1), build(&right, level + 1))
            }
        }
    }
    build(entries, 0)
}

/// A small deterministic PRNG (xorshift64*), to keep the evidence tests reproducible.
pub(super) struct Rng(pub u64);

impl Rng {
    pub fn next(&mut self) -> u64 {
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545F4914F6CDD1D)
    }
    pub fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }
    pub fn pick<'a, T>(&mut self, xs: &'a [T]) -> &'a T {
        &xs[self.below(xs.len())]
    }
}

#[test]
fn model_matches_the_native_tree() {
    use std::collections::HashMap;

    use crate::backends::plonky2::primitives::merkletree::MerkleTree;

    let mut rng = Rng(0x9e3779b97f4a7c15);
    for _ in 0..200 {
        let n = rng.below(9);
        let mut dict = HashMap::new();
        for _ in 0..n {
            // 4 path bits: plenty of shared prefixes.
            let key = key_with_path(rng.next() % 16, rng.next() % 3);
            // Keys with identical element 0 only split at depth >= 64: skip them here.
            if dict.keys().all(|k: &RawValue| k.0[0] != key.0[0]) {
                dict.insert(key, RawValue::from(rng.below(100) as i64));
            }
        }
        let entries: Vec<_> = dict.iter().map(|(k, v)| (*k, *v)).collect();
        let model = canonical(&entries);
        let native = MerkleTree::new(&dict);
        assert_eq!(model.hash(), native.root());
        for (k, v) in &entries {
            assert_eq!(model.get(*k), Lookup::Some(*v));
            let (siblings, _) = model.walk(*k);
            assert_eq!(siblings, native.prove(k).unwrap().1.siblings);
            assert!(model.openable(*k, 32));
        }
        let absent = key_with_path(rng.next() % 16, 99);
        assert_eq!(model.get(absent), Lookup::None);
        let (siblings, _) = model.walk(absent);
        assert_eq!(
            siblings,
            native.prove_nonexistence(&absent).unwrap().siblings
        );
    }
}
