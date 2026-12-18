//! Module that implements the MerkleTree specified at
//! <https://0xparc.github.io/pod2/merkletree.html> .
use std::{collections::HashMap, fmt, iter::IntoIterator};

use anyhow::anyhow;
use itertools::zip_eq;
use plonky2::{
    field::types::Field,
    hash::{
        hash_types::NUM_HASH_OUT_ELTS, hashing::PlonkyPermutation, poseidon::PoseidonPermutation,
    },
};
use serde::{Deserialize, Serialize};

use crate::middleware::{Hash, RawValue, EMPTY_HASH, EMPTY_VALUE, F};

pub mod circuit;
pub use circuit::*;
pub mod db;
pub use db::{DB, TX};
pub mod error;
pub use error::{TreeError, TreeResult};
use error::{TreeError as Error, TreeResult as Result};

// TODO: Replace all `&RawValue` for `RawValue`.  This type is very small and `Copy` so there's
// no benefit in passing a reference instead of a copy.  Moreover, most of the times the value is
// being copied in methods that receive the reference: see all `*key` and `*value` in the code.

/// Theoretical max depth of a merkle tree.  This limits appears because we store keys of 256 bits.
const MAX_DEPTH: usize = 256;

/// Implements the MerkleTree specified at
/// <https://0xparc.github.io/pod2/merkletree.html>
#[derive(Clone, Debug)]
pub struct MerkleTree {
    root: Hash,
    db: Box<dyn DB>,
}

impl PartialEq for MerkleTree {
    fn eq(&self, other: &Self) -> bool {
        self.root() == other.root()
    }
}
impl Eq for MerkleTree {}

pub(crate) fn load_node(db: &dyn db::Read, hash: Hash) -> Result<Node> {
    match db.load_node(hash) {
        Err(e) => Err(Error::Database(e)),
        Ok(None) => Err(Error::node_not_found(hash)),
        Ok(Some(node)) => Ok(node),
    }
}

fn store_node(tx: &mut dyn TX, node: Node) -> Result<()> {
    match tx.store_node(node) {
        Ok(_) => Ok(()),
        Err(e) => Err(Error::Database(e)),
    }
}

fn prove(db: &dyn db::Read, root: Hash, key: &RawValue) -> Result<(RawValue, MerkleProof)> {
    let path = keypath(*key);

    let mut siblings: Vec<Hash> = Vec::new();
    match down(
        db,
        (path, 0),
        root,
        *key,
        Some(&mut siblings),
        MerkleTreeOp::ReadOnly,
    )? {
        Some((k, v)) if &k == key => Ok((
            v,
            MerkleProof {
                existence: true,
                siblings,
                other_leaf: None,
            },
        )),
        _ => Err(Error::key_not_found()),
    }
}

/// returns a proof of non-existence, which proves that the given
/// `key` does not exist in the tree. The return value specifies
/// the key-value pair in the leaf reached as a result of
/// resolving `key` as well as a `MerkleProof`.
fn prove_nonexistence(db: &dyn db::Read, root: Hash, key: &RawValue) -> Result<MerkleProof> {
    let path = keypath(*key);

    let mut siblings: Vec<Hash> = Vec::new();

    // note: non-existence of a key can be in 2 cases:
    match down(
        db,
        (path, 0),
        root,
        *key,
        Some(&mut siblings),
        MerkleTreeOp::ReadOnly,
    )? {
        // case i) the expected leaf does not exist
        None => Ok(MerkleProof {
            existence: false,
            siblings,
            other_leaf: None,
        }),
        // case ii) the expected leaf does exist in the tree, but it has a different `key`
        Some((k, v)) if &k != key => Ok(MerkleProof {
            existence: false,
            siblings,
            other_leaf: Some((k, v)),
        }),
        _ => Err(Error::key_exists()),
    }
    // both cases prove that the given key don't exist in the tree.
}

pub fn insert_tx(
    tx: &mut dyn TX,
    root: Hash,
    key: &RawValue,
    value: &RawValue,
) -> Result<MerkleTreeStateTransitionProof> {
    let proof_non_existence = prove_nonexistence(tx, root, key)?;

    let old_root = root;
    let root = apply_op(tx, MerkleTreeOp::Insert, root, *key, Some(*value))?;

    let (v, proof) = prove(tx, root, key)?;
    assert!(proof.existence);
    assert_eq!(v, *value);
    assert!(proof.other_leaf.is_none());

    Ok(MerkleTreeStateTransitionProof {
        op: MerkleTreeOp::Insert, // insertion
        old_root,
        op_proof: proof_non_existence,
        new_root: root,
        op_key: *key,
        op_value: *value,
        value: None,
        siblings: proof.siblings,
        last_sibling_children: None,
    })
}

pub fn update_tx(
    tx: &mut dyn TX,
    root: Hash,
    key: &RawValue,
    value: &RawValue,
) -> Result<MerkleTreeStateTransitionProof> {
    let (old_value, old_proof) = prove(tx, root, key)?;

    let old_root = root;
    let root = apply_op(tx, MerkleTreeOp::Update, root, *key, Some(*value))?;

    let (v, proof) = prove(tx, root, key)?;
    assert!(proof.existence);
    assert_eq!(v, *value);
    assert!(proof.other_leaf.is_none());

    Ok(MerkleTreeStateTransitionProof {
        op: MerkleTreeOp::Update,
        old_root,
        op_proof: old_proof,
        new_root: root,
        op_key: *key,
        op_value: *value,
        value: Some(old_value),
        siblings: proof.siblings,
        last_sibling_children: None,
    })
}

pub fn delete_tx(
    tx: &mut dyn TX,
    root: Hash,
    key: &RawValue,
) -> Result<MerkleTreeStateTransitionProof> {
    let (value, proof_existence) = prove(tx, root, key)?;

    let old_root = root;
    let root = apply_op(tx, MerkleTreeOp::Delete, root, *key, None)?;

    let proof = prove_nonexistence(tx, root, key)?;
    assert!(!proof.existence);

    // If the deleted leaf's slot stays empty, open its last sibling to show that it is an
    // intermediate node (a leaf would have moved up instead).
    let last_sibling_children = match (proof.other_leaf, last_sibling(&proof_existence.siblings)) {
        (None, Some(sibling)) => match load_node(tx, sibling)? {
            Node::Intermediate(n) => Some((n.left, n.right)),
            Node::Leaf(_) => {
                return Err(Error::custom(
                    "empty terminal after deletion next to a leaf sibling",
                ))
            }
        },
        _ => None,
    };

    Ok(MerkleTreeStateTransitionProof {
        op: MerkleTreeOp::Delete,
        old_root,
        op_proof: proof,
        new_root: root,
        op_key: *key,
        op_value: value,
        value: None,
        siblings: proof_existence.siblings,
        last_sibling_children,
    })
}

/// Goes down from the current node until it encounters a terminal node,
/// viz. a leaf or empty node, or until it reaches the maximum depth. The
/// `siblings` parameter is used to store the siblings while going down to
/// the leaf, if the given parameter is set to `None`, then no siblings are
/// stored. In this way, the same method `down` can be used by MerkleTree
/// methods `get`, `contains`, `prove` and `prove_nonexistence`.
///
/// Be aware that this method will return the found leaf at the given path,
/// which may contain a different key and value than the expected one. And
/// while it does not return explicitly a `siblings` variable, the input
/// `siblings` is modified adding there the siblings found along the path.
fn down(
    db: &dyn db::Read,
    path_and_lvl: (Vec<bool>, usize), // path and lvl
    curr_node_hash: Hash,             // hash of current level node
    new_key: RawValue,                // key to be added/found at the leaf
    mut siblings: Option<&mut Vec<Hash>>,
    op: MerkleTreeOp,
) -> Result<Option<(RawValue, RawValue)>> {
    let (path, lvl) = path_and_lvl;

    if lvl > MAX_DEPTH {
        return Err(Error::max_depth());
    }

    if curr_node_hash == EMPTY_HASH {
        return Ok(None);
    }

    let node = load_node(db, curr_node_hash)?;
    match node {
        Node::Intermediate(n) => {
            if path[lvl] {
                if let Some(s) = siblings.as_mut() {
                    s.push(n.left);
                }
                down(db, (path, lvl + 1), n.right, new_key, siblings, op)
            } else {
                if let Some(s) = siblings.as_mut() {
                    s.push(n.right);
                }
                down(db, (path, lvl + 1), n.left, new_key, siblings, op)
            }
        }
        Node::Leaf(old_leaf) => {
            if op == MerkleTreeOp::ReadOnly {
                return Ok(Some((old_leaf.key, old_leaf.value)));
            }

            if new_key == old_leaf.key {
                if op == MerkleTreeOp::Insert {
                    // in Insert, key should not exist
                    return Err(Error::key_exists());
                }
                // we're at the operation Update/Delete case
                return Ok(Some((old_leaf.key, old_leaf.value)));
            }

            down_till_divergence(
                lvl,
                curr_node_hash.into(),
                old_leaf.path,
                path,
                siblings.ok_or(Error::custom("expected siblings, got None"))?,
            )?;
            Ok(Some((old_leaf.key, old_leaf.value)))
        }
    }
}

/// goes down through a 'virtual' path till finding a divergence. This
/// method is used for when adding a new leaf another already existing leaf
/// is found, so that both leaves (new and old) are pushed down the path
/// till their keys diverge.
fn down_till_divergence(
    lvl: usize,
    old_key: RawValue,
    old_path: Vec<bool>,
    new_path: Vec<bool>,
    siblings: &mut Vec<Hash>,
) -> Result<()> {
    if lvl > MAX_DEPTH {
        return Err(Error::max_depth());
    }
    if old_path[lvl] == new_path[lvl] {
        siblings.push(EMPTY_HASH);
        return down_till_divergence(lvl + 1, old_key, old_path, new_path, siblings);
    }
    // reached the divergence
    siblings.push(old_key.into());
    Ok(())
}

/// go up recursively updating the intermediate nodes
fn up(
    tx: &mut dyn TX,
    path: Vec<bool>,
    curr_lvl: usize,
    key: Hash,
    siblings: Vec<Hash>,
    op: MerkleTreeOp,
    // first_zeroes should be set to `true` when calling `up` from outside
    // the method itself. It is used internally to know when to go up
    // 'virtually' for the first batch of zeroes.
    first_zeroes: bool,
) -> Result<Hash> {
    // recall, in the delete case, the `key` is the `remaining_key`
    let key_node = load_node(tx, key)?;
    if op == MerkleTreeOp::Delete
        && first_zeroes
        && matches!(key_node, Node::Leaf(..))
        && siblings[curr_lvl] == EMPTY_HASH
    {
        // - if we're at operation delete, the node that we're holding is a leaf,
        // and we're at the first consecutive zero siblings
        // - in operation Delete, go up till the first non-zero sibling and
        // pair the given key with that sibling.
        // This is only done for the first batch of zero siblings, that is,
        // after a non-zero sibling, no matter how many zero siblings it
        // has, don't do this logic anymore.
        if curr_lvl == 0 {
            return Ok(key);
        }
        return up(tx, path, curr_lvl - 1, key, siblings, op, true);
    }

    let node = if path[curr_lvl] {
        Intermediate::new(siblings[curr_lvl], key)
    } else {
        Intermediate::new(key, siblings[curr_lvl])
    };
    let node_hash = node.hash; // variable to avoid cloning `node` later

    // store in db
    store_node(tx, Node::Intermediate(node))?;

    if curr_lvl == 0 {
        return Ok(node_hash);
    }
    up(tx, path, curr_lvl - 1, node_hash, siblings, op, false)
}

/// verifies an inclusion proof for the given `key` and `value`
pub fn verify(root: Hash, proof: &MerkleProof, key: &RawValue, value: &RawValue) -> Result<()> {
    let h = proof.compute_root_from_leaf(key, Some(*value))?;

    if h != root {
        Err(Error::proof_fail("inclusion".to_string()))
    } else {
        Ok(())
    }
}

/// verifies a non-inclusion proof for the given `key`, that is, the given
/// `key` does not exist in the tree
pub fn verify_nonexistence(root: Hash, proof: &MerkleProof, key: &RawValue) -> Result<()> {
    match proof.other_leaf {
        Some((k, _v)) if &k == key => Err(Error::invalid_proof("non-existence".to_string())),
        _ => {
            let k = proof.other_leaf.map(|(k, _)| k).unwrap_or(*key);
            let v: Option<RawValue> = proof.other_leaf.map(|(_, v)| v);
            // A key is absent when its own path ends at an empty node or at another key's leaf.
            let h = proof.compute_root_from_node(&kv_hash(&k, v), keypath(*key))?;

            if h != root {
                Err(Error::proof_fail("exclusion".to_string()))
            } else {
                Ok(())
            }
        }
    }
}

pub fn verify_state_transition(proof: &MerkleTreeStateTransitionProof) -> Result<()> {
    let new_siblings = proof.siblings.clone();

    match proof.op {
        // A deletion is but an insertion subject to a time reversal, except that the result
        // must be canonical: if the deleted leaf's slot stays empty, its last sibling must be an
        // intermediate node, otherwise that sibling is a leaf that should have moved up.
        MerkleTreeOp::Delete => {
            if proof.op_proof.other_leaf.is_none() {
                if let Some(sibling) = last_sibling(&proof.siblings) {
                    let (left, right) = proof.last_sibling_children.ok_or_else(|| {
                        Error::state_transition_fail(
                            "Invalid proof of deletion: missing last sibling opening".to_string(),
                        )
                    })?;
                    if Intermediate::new(left, right).hash != sibling {
                        return Err(Error::state_transition_fail(
                            "Invalid proof of deletion: last sibling is not an intermediate node"
                                .to_string(),
                        ));
                    }
                }
            }
            let equivalent_insertion_proof = MerkleTreeStateTransitionProof {
                op: MerkleTreeOp::Insert,
                new_root: proof.old_root,
                old_root: proof.new_root,
                ..proof.clone()
            };
            verify_state_transition(&equivalent_insertion_proof)
        }
        MerkleTreeOp::Update => {
            if proof.value.is_none() {
                return Err(Error::state_transition_fail(
                    "Invalid proof of update: proof.value should not be None".to_string(),
                ));
            }
            // check that for the old_root, (op_key, value) *does* exist in the tree
            verify(
                proof.old_root,
                &proof.op_proof,
                &proof.op_key,
                &proof.value.unwrap(), // unrawp is safe due prev `is_none` check
            )?;
            // check that for the new_root, (op_key, op_value) *does* exist in the tree
            verify(
                proof.new_root,
                &MerkleProof {
                    existence: true,
                    siblings: proof.siblings.clone(),
                    other_leaf: None,
                },
                &proof.op_key,
                &proof.op_value,
            )?;

            // All siblings should agree
            (proof.siblings == proof.op_proof.siblings)
                .then_some(())
                .ok_or(Error::state_transition_fail(format!(
                    "Invalid proof of update for key {}: Siblings don't match.",
                    proof.op_key
                )))
        }
        MerkleTreeOp::Insert => {
            // check that for the old_root, the new_key does not exist in the tree
            verify_nonexistence(proof.old_root, &proof.op_proof, &proof.op_key)?;

            // check that new_siblings verify with the new_root
            verify(
                proof.new_root,
                &MerkleProof {
                    existence: true,
                    siblings: new_siblings.clone(),
                    other_leaf: None,
                },
                &proof.op_key,
                &proof.op_value,
            )?;

            // if other_leaf exists, check path divergence
            if let Some((other_key, _)) = proof.op_proof.other_leaf {
                let old_path = keypath(other_key);
                let new_path = keypath(proof.op_key);

                let divergence_lvl: usize =
                    match zip_eq(old_path, new_path).position(|(x, y)| x != y) {
                        Some(d) => d,
                        None => return Err(Error::max_depth()),
                    };

                if Some(divergence_lvl) != new_siblings.len().checked_sub(1) {
                    return Err(Error::state_transition_fail(
                        "paths divergence does not match".to_string(),
                    ));
                }
            }

            // First rule out the case of insertion into empty tree.
            if new_siblings.is_empty() {
                return (proof.op_proof.siblings.is_empty() && proof.old_root == EMPTY_HASH)
                    .then_some(())
                    .ok_or(Error::state_transition_fail(
                        "new tree has no siblings yet old tree is not the empty tree".to_string(),
                    ));
            }

            // The old siblings are fully determined by the new ones. This makes the transition
            // unique in both directions: for a deletion, `op_proof` is checked against the
            // claimed new root, so any freedom here would allow several new roots.
            // - Case i (empty terminal): the new leaf takes the empty node's place, so both
            //   proofs have the same siblings.
            // - Case ii (other leaf): the other leaf moves down from its position (right below
            //   the deepest non-empty sibling above d) to d, next to the new leaf.
            let d = new_siblings.len() - 1;
            let expected_old_siblings = match proof.op_proof.other_leaf {
                None => new_siblings,
                Some((k, v)) => {
                    if new_siblings[d] != kv_hash(&k, Some(v)) {
                        return Err(Error::state_transition_fail(
                            "siblings don't match: new[d]!=old_leaf_hash".to_string(),
                        ));
                    }
                    let above = &new_siblings[..d];
                    above[..last_sibling_index(above).map_or(0, |i| i + 1)].to_vec()
                }
            };
            if proof.op_proof.siblings != expected_old_siblings {
                return Err(Error::state_transition_fail(
                    "siblings don't match: old siblings are not the expected ones".to_string(),
                ));
            }
            Ok(())
        }
        _ => Err(Error::invalid_proof("proof.op".to_string())),
    }
}

/// The level of the deepest non-empty sibling of a proof, the one the terminal node is paired
/// with.
pub(crate) fn last_sibling_index(siblings: &[Hash]) -> Option<usize> {
    siblings.iter().rposition(|s| *s != EMPTY_HASH)
}

/// The deepest non-empty sibling of a proof.
fn last_sibling(siblings: &[Hash]) -> Option<Hash> {
    last_sibling_index(siblings).map(|i| siblings[i])
}

impl MerkleTree {
    /// builds a new `MerkleTree` where the leaves contain the given key-values
    pub fn new(kvs: &HashMap<RawValue, RawValue>) -> Self {
        let db = db::MemDB::new();
        Self::new_with_db(Box::new(db), kvs).unwrap()
    }
    pub fn new_with_db(db: Box<dyn DB>, kvs: &HashMap<RawValue, RawValue>) -> Result<Self> {
        let mut leaves: Vec<Leaf> = kvs
            .iter()
            .map(|(&key, &value)| Leaf::new(key, value))
            .collect();
        leaves.sort_unstable_by(|left, right| left.path.cmp(&right.path));

        let root = {
            let mut tx = db.tx();
            let root = build_subtree(tx.as_mut(), &leaves, 0)?;
            tx.commit().map_err(Error::Database)?;
            root
        };

        Ok(Self { root, db })
    }

    pub fn empty_with_db(db: Box<dyn DB>) -> Self {
        Self::from_db(EMPTY_HASH, db)
    }

    pub fn from_db(root: Hash, db: Box<dyn DB>) -> Self {
        Self { root, db }
    }

    /// returns the root of the tree
    pub fn root(&self) -> Hash {
        self.root
    }

    /// returns the value at the given key
    pub fn get(&self, key: &RawValue) -> Result<Option<RawValue>> {
        let path = keypath(*key);
        let key_resolution = down(
            self.db.as_ref(),
            (path, 0),
            self.root,
            *key,
            None,
            MerkleTreeOp::ReadOnly,
        )?;
        match key_resolution {
            Some((k, v)) if &k == key => Ok(Some(v)),
            _ => Ok(None),
        }
    }

    /// returns a boolean indicating whether the key exists in the tree
    pub fn contains(&self, key: &RawValue) -> Result<bool> {
        let path = keypath(*key);
        match down(
            self.db.as_ref(),
            (path, 0),
            self.root,
            *key,
            None,
            MerkleTreeOp::ReadOnly,
        )? {
            Some((k, _)) if &k == key => Ok(true),
            _ => Ok(false),
        }
    }

    pub fn insert(
        &mut self,
        key: &RawValue,
        value: &RawValue,
    ) -> Result<MerkleTreeStateTransitionProof> {
        let mut tx = self.db.tx();
        let proof = insert_tx(tx.as_mut(), self.root, key, value)?;
        tx.commit().map_err(Error::Database)?;
        self.root = proof.new_root;
        Ok(proof)
    }

    pub fn update(
        &mut self,
        key: &RawValue,
        value: &RawValue,
    ) -> Result<MerkleTreeStateTransitionProof> {
        let mut tx = self.db.tx();
        let proof = update_tx(tx.as_mut(), self.root, key, value)?;
        tx.commit().map_err(Error::Database)?;
        self.root = proof.new_root;
        Ok(proof)
    }

    pub fn delete(&mut self, key: &RawValue) -> Result<MerkleTreeStateTransitionProof> {
        let mut tx = self.db.tx();
        let proof = delete_tx(tx.as_mut(), self.root, key)?;
        tx.commit().map_err(Error::Database)?;
        self.root = proof.new_root;
        Ok(proof)
    }

    /// returns a proof of existence, which proves that the given key exists in
    /// the tree. It returns the `value` of the leaf at the given `key`, and the
    /// `MerkleProof`.
    pub fn prove(&self, key: &RawValue) -> Result<(RawValue, MerkleProof)> {
        prove(self.db.as_ref(), self.root, key)
    }

    /// returns a proof of non-existence, which proves that the given
    /// `key` does not exist in the tree. The return value specifies
    /// the key-value pair in the leaf reached as a result of
    /// resolving `key` as well as a `MerkleProof`.
    pub fn prove_nonexistence(&self, key: &RawValue) -> Result<MerkleProof> {
        prove_nonexistence(self.db.as_ref(), self.root, key)
    }
}

/// Build the canonical subtree for path-sorted leaves and store every
/// reachable node exactly once.
fn build_subtree(tx: &mut dyn TX, leaves: &[Leaf], level: usize) -> Result<Hash> {
    match leaves {
        [] => Ok(EMPTY_HASH),
        [leaf] => {
            let hash = leaf.hash;
            store_node(tx, Node::Leaf(leaf.clone()))?;
            Ok(hash)
        }
        _ if level == MAX_DEPTH => Err(Error::custom(
            "distinct Merkle tree keys have identical paths",
        )),
        _ => {
            let first_right = leaves.partition_point(|leaf| !leaf.path[level]);
            let left = build_subtree(tx, &leaves[..first_right], level + 1)?;
            let right = build_subtree(tx, &leaves[first_right..], level + 1)?;
            let node = Intermediate::new(left, right);
            let hash = node.hash;
            store_node(tx, Node::Intermediate(node))?;
            Ok(hash)
        }
    }
}

// auxiliary methods

/// Applies given Merkle tree op.
pub(crate) fn apply_op(
    tx: &mut dyn TX,
    op: MerkleTreeOp,
    root: Hash,
    k: RawValue,
    maybe_value: Option<RawValue>,
) -> Result<Hash> {
    // Rule out invalid arguments
    match (op, maybe_value) {
        (MerkleTreeOp::Insert, None) | (MerkleTreeOp::Update, None) => {
            Err(Error::invalid_state_transition_proof_arg(format!(
                "{:?} op requires a value argument.",
                op
            )))
        }
        (MerkleTreeOp::Delete, Some(_)) => Err(Error::invalid_state_transition_proof_arg(format!(
            "{:?} op requires no value argument, yet one was provided.",
            op
        ))),
        (MerkleTreeOp::ReadOnly, _) => Err(Error::invalid_state_transition_proof_arg(format!(
            "{:?} 'read only' op should not reach the 'apply_op' method",
            op
        ))),
        _ => Ok(()),
    }?;

    // go down, update the leaf, go up storing new hashes in the db
    let path = keypath(k);
    let mut siblings: Vec<Hash> = Vec::new();
    let _ = down(
        tx,
        (path.clone(), 0), // from lvl 0
        root,
        k,
        Some(&mut siblings),
        op,
    )?;

    let node: Node = match (op, maybe_value) {
        (MerkleTreeOp::Insert, Some(value)) | (MerkleTreeOp::Update, Some(value)) => {
            Node::Leaf(Leaf::new(k, value))
        }
        (MerkleTreeOp::Delete, None) => {
            // return a node whose hash is 'empty', to indicate that there is no leaf
            Node::Intermediate(Intermediate {
                hash: EMPTY_HASH,
                left: EMPTY_HASH,
                right: EMPTY_HASH,
            })
        }
        _ => {
            return Err(Error::invalid_state_transition_proof_arg(format!(
                "{:?} op has invalid value type: {:?}",
                op, maybe_value
            )))
        }
    };
    let node_hash = node.hash(); // variable to avoid cloning `leaf` later
    store_node(tx, node)?;
    if siblings.is_empty() {
        // return the leaf's hash as root
        return Ok(node_hash);
    }

    let new_root = if op == MerkleTreeOp::Delete {
        if siblings.len() == 1 {
            // we're at the root-1 level, there is only a sibling, and we're
            // removing the current leaf.
            // If the sibling is a Leaf, the sibling (leaf) is now the new root
            let sibling_node = load_node(tx, siblings[0])?;
            if matches!(sibling_node, Node::Leaf(..)) {
                return Ok(siblings[0]);
            }
            // if the sibling is an Intermediate node, it means that the
            // branch goes deeper, so don't short the path going up and pair
            // it with an empty hash.
            let node = if path[0] {
                Intermediate::new(siblings[0], EMPTY_HASH)
            } else {
                Intermediate::new(EMPTY_HASH, siblings[0])
            };
            let node_hash = node.hash; // variable to avoid cloning `node` later

            // store in db
            store_node(tx, Node::Intermediate(node))?;
            return Ok(node_hash);
        }
        // use the last sibling as the key that we will push up from
        let l = siblings.len() - 1;
        let remaining_key = siblings[l];
        siblings[l] = EMPTY_HASH;
        // invert the last sibling level
        let mut path = path.clone();
        path[siblings.len() - 1] = !path[siblings.len() - 1];
        up(
            tx,
            path,
            siblings.len() - 1,
            remaining_key,
            siblings,
            op,
            true,
        )?
    } else {
        up(tx, path, siblings.len() - 1, node_hash, siblings, op, true)?
    };

    Ok(new_root)
}

/// Hash function for key-value pairs. Different branch pair hashes to
/// mitigate fake proofs.
pub fn kv_hash(key: &RawValue, value: Option<RawValue>) -> Hash {
    value
        .map(|v| hash_with_flag(F::ONE, &[key.0.to_vec(), v.0.to_vec()].concat()))
        .unwrap_or(EMPTY_HASH)
}

/// Variation of Poseidon hash which takes as input 1 Goldilock element as a
/// flag, and 8 Goldilocks elements as inputs to the hash. Performs the hashing
/// in a single gate.
/// The function is a fork of
/// [hash_n_to_m_no_pad](https://github.com/0xPolygonZero/plonky2/tree/5d9da5a65bbcba2c66eb29c035090eb2e9ccb05f/plonky2/src/hash/hashing.rs#L30)
/// from plonky2.
fn hash_with_flag(flag: F, inputs: &[F]) -> Hash {
    assert_eq!(
        inputs.len(),
        <PoseidonPermutation<F> as PlonkyPermutation<F>>::RATE
    );

    // this will set `perm` to a  `SPONGE_RATE+SPONGE_CAPACITY` (8+4=12) in our
    // case to a vector of repeated `flag` value. Later at the absorption step,
    // it will fit the inputs values at positions 0-8, keeping the flag values
    // at positions 8-12.
    let mut perm = <PoseidonPermutation<F> as PlonkyPermutation<F>>::new(core::iter::repeat(flag));

    // Absorb all input chunks.
    for input_chunk in inputs.chunks(<PoseidonPermutation<F> as PlonkyPermutation<F>>::RATE) {
        perm.set_from_slice(input_chunk, 0);
        perm.permute();
    }

    // Squeeze until we have the desired number of outputs.
    let mut outputs = Vec::new();
    loop {
        for &item in perm.squeeze() {
            outputs.push(item);
            if outputs.len() == NUM_HASH_OUT_ELTS {
                return Hash(crate::middleware::HashOut::from_vec(outputs).elements);
            }
        }
        perm.permute();
    }
}

impl MerkleTree {
    /// returns an iterator over the leaves of the tree
    pub fn iter(&self) -> Iter {
        Iter {
            state: if self.root == EMPTY_HASH {
                vec![]
            } else {
                vec![self.root]
            },
            db: self.db.clone(),
        }
    }
}
impl IntoIterator for &MerkleTree {
    type Item = (RawValue, RawValue);
    type IntoIter = Iter;
    fn into_iter(self) -> Self::IntoIter {
        self.iter()
    }
}
pub struct Iter {
    state: Vec<Hash>,
    db: Box<dyn DB>,
}
impl Iterator for Iter {
    type Item = (RawValue, RawValue);
    fn next(&mut self) -> Option<Self::Item> {
        let node_hash = self.state.pop()?;

        // Inspect node
        let node = load_node(self.db.as_ref(), node_hash).ok()?;

        match node {
            Node::Leaf(Leaf { key, value, .. }) => Some((key, value)),
            Node::Intermediate(Intermediate { left, right, .. }) => {
                [right, left].into_iter().for_each(|h| {
                    if h != EMPTY_HASH {
                        self.state.push(h)
                    }
                });
                self.next()
            }
        }
    }
}

impl fmt::Display for MerkleTree {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(
            f,
            "\nPaste in GraphViz (https://dreampuf.github.io/GraphvizOnline/):\n-----"
        )?;
        writeln!(f, "digraph hierarchy {{")?;
        writeln!(f, "node [fontname=Monospace,fontsize=10,shape=box]")?;
        print_graph_viz(f, self.db.as_ref(), self.root)?;
        writeln!(f, "\n}}\n-----")
    }
}

fn print_graph_viz(f: &mut fmt::Formatter<'_>, db: &dyn DB, hash: Hash) -> fmt::Result {
    if hash == EMPTY_HASH {
        return Ok(());
    }

    let node = load_node(db, hash).map_err(|_| fmt::Error)?;
    match node {
        Node::Intermediate(n) => {
            let left_hash: String = if n.left == EMPTY_HASH {
                writeln!(
                    f,
                    "\"{}_child_of_{}\" [label=\"{}\"]",
                    n.left, n.hash, n.left
                )?;
                format!("\"{}_child_of_{}\"", n.left, n.hash)
            } else {
                writeln!(f, "\"{}\"", n.left)?;
                format!("\"{}\"", n.left)
            };
            let right_hash = if n.right == EMPTY_HASH {
                writeln!(
                    f,
                    "\"{}_child_of_{}\" [label=\"{}\"]",
                    n.right, n.hash, n.right
                )?;
                format!("\"{}_child_of_{}\"", n.right, n.hash)
            } else {
                writeln!(f, "\"{}\"", n.right,)?;
                format!("\"{}\"", n.right)
            };
            writeln!(f, "\"{}\" -> {{ {} {} }}", n.hash, left_hash, right_hash,)?;
            print_graph_viz(f, db, n.left)?;
            print_graph_viz(f, db, n.right)
        }
        Node::Leaf(l) => {
            writeln!(f, "\"{}\" [style=filled]", l.hash)?;
            writeln!(f, "\"k:{}\\nv:{}\" [style=dashed]", l.key, l.value)?;
            writeln!(f, "\"{}\" -> {{ \"k:{}\\nv:{}\" }}", l.hash, l.key, l.value,)
        }
    }
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct MerkleProof {
    // note: currently we don't use the `_existence` field, we would use if we merge the methods
    // `verify` and `verify_nonexistence` into a single one
    #[allow(unused)]
    pub(crate) existence: bool,
    pub(crate) siblings: Vec<Hash>,
    // other_leaf is used for non-existence proofs
    pub(crate) other_leaf: Option<(RawValue, RawValue)>,
}

impl fmt::Display for MerkleProof {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        for (i, s) in self.siblings.iter().enumerate() {
            if i > 0 {
                write!(f, ", ")?;
            }
            write!(f, "{}", s)?;
        }
        Ok(())
    }
}

impl MerkleProof {
    /// Computes the root of the Merkle tree suggested by a Merkle proof given a
    /// key & value. If a value is not provided, the terminal node is assumed to
    /// be empty.
    fn compute_root_from_leaf(&self, key: &RawValue, value: Option<RawValue>) -> Result<Hash> {
        let path = keypath(*key);
        let h = kv_hash(key, value);
        self.compute_root_from_node(&h, path)
    }
    fn compute_root_from_node(&self, node_hash: &Hash, path: Vec<bool>) -> Result<Hash> {
        if self.siblings.len() > MAX_DEPTH {
            return Err(Error::max_depth());
        }
        let mut h = *node_hash;
        for (i, sibling) in self.siblings.iter().enumerate().rev() {
            let input: Vec<F> = if path[i] {
                [sibling.0, h.0].concat()
            } else {
                [h.0, sibling.0].concat()
            };
            h = hash_with_flag(F::TWO, &input);
        }
        Ok(h)
    }
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct MerkleClaimAndProof {
    pub root: Hash,
    pub key: RawValue,
    pub value: RawValue,
    pub proof: MerkleProof,
}

impl MerkleClaimAndProof {
    pub fn empty() -> Self {
        Self {
            root: EMPTY_HASH,
            key: EMPTY_VALUE,
            value: EMPTY_VALUE,
            proof: MerkleProof {
                existence: true,
                siblings: vec![],
                other_leaf: None,
            },
        }
    }
    /// Value used for padding.  This is a valid merkle proof.
    pub fn pad() -> Self {
        let [key, value] = [EMPTY_VALUE, EMPTY_VALUE];
        let root = kv_hash(&key, Some(value));
        Self {
            root,
            key,
            value,
            proof: MerkleProof {
                existence: true,
                siblings: vec![],
                other_leaf: None,
            },
        }
    }
    pub fn new(root: Hash, key: RawValue, value: Option<RawValue>, proof: MerkleProof) -> Self {
        Self {
            root,
            key,
            value: value.unwrap_or(EMPTY_VALUE),
            proof,
        }
    }
}

impl fmt::Display for MerkleClaimAndProof {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        self.proof.fmt(f)
    }
}

#[derive(Copy, Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum MerkleTreeOp {
    Insert = 0,
    Update,
    Delete,
    ReadOnly,
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct MerkleTreeStateTransitionProof {
    pub(crate) op: MerkleTreeOp,

    pub(crate) old_root: Hash,

    /// Insert: proof of non-existence of the op_key for the old_root
    /// Update: proof of existence of (op_key, value) for the old_root
    /// Delete: proof of non-existence of the op_key for the new_root
    pub(crate) op_proof: MerkleProof,

    pub(crate) new_root: Hash,

    /// Key & value relevant to transition proof. These are the
    /// inserted/updated key-value pair for insertions and updates. For
    /// deletions, these are the key-value pair that is deleted.
    pub(crate) op_key: RawValue,
    pub(crate) op_value: RawValue,

    /// Update: value to be replaced.
    pub(crate) value: Option<RawValue>,

    /// Insert: siblings of inserted (op_key, op_value) leading to new_root
    /// Update: siblings of updated (op_key, op_value) leading to new_root
    /// Delete: siblings of deleted (op_key, op_value) leading to old_root
    pub(crate) siblings: Vec<Hash>,

    /// Delete, when `op_proof` ends in an empty node: the children of the last non-empty
    /// sibling, showing that it is an intermediate node. This makes deletion deterministic:
    /// next to a leaf sibling the slot can't stay empty, as that leaf moves up.
    #[serde(default)]
    pub(crate) last_sibling_children: Option<(Hash, Hash)>,
}

impl MerkleTreeStateTransitionProof {
    pub fn empty() -> Self {
        let empty_proof_and_claim = MerkleClaimAndProof::empty();
        Self {
            op: MerkleTreeOp::Insert,
            old_root: empty_proof_and_claim.root,
            op_proof: empty_proof_and_claim.proof,
            new_root: empty_proof_and_claim.root,
            op_key: empty_proof_and_claim.key,
            op_value: empty_proof_and_claim.value,
            value: None,
            siblings: vec![],
            last_sibling_children: None,
        }
    }
    /// Value used for padding.  This is a valid transition proof.
    pub fn pad() -> Self {
        let pad_proof_and_claim = MerkleClaimAndProof::pad();
        Self {
            op: MerkleTreeOp::Update,
            old_root: pad_proof_and_claim.root,
            op_proof: pad_proof_and_claim.proof,
            new_root: pad_proof_and_claim.root,
            op_key: pad_proof_and_claim.key,
            op_value: pad_proof_and_claim.value,
            value: Some(pad_proof_and_claim.value),
            siblings: vec![],
            last_sibling_children: None,
        }
    }
}

// NOTE: currently we use automatic serialization/deserialization, which is
// used when storing the node into the DB; but we could manually implement it
// for more disk-space efficiency.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub enum Node {
    Leaf(Leaf),
    Intermediate(Intermediate),
}
impl Node {
    pub fn hash(&self) -> Hash {
        match self {
            Node::Leaf(Leaf { hash, .. }) => *hash,
            Node::Intermediate(Intermediate { hash, .. }) => *hash,
        }
    }
    // NOTE: this can be replaced by `.to_bytes` & `from_bytes` optimized methods at `Node`
    pub fn encode(&self) -> Result<Vec<u8>, anyhow::Error> {
        serde_json::to_vec(self).map_err(|e| anyhow!("failed to serialize node: {e}"))
    }
    pub fn decode(bytes: &[u8]) -> Result<Node, anyhow::Error> {
        serde_json::from_slice(bytes).map_err(|e| anyhow!("failed to deserialize node: {e}"))
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Intermediate {
    hash: Hash,
    left: Hash,
    right: Hash,
}
impl Intermediate {
    pub fn new(left: Hash, right: Hash) -> Self {
        if left == EMPTY_HASH && right == EMPTY_HASH {
            return Self {
                hash: EMPTY_HASH,
                left,
                right,
            };
        }
        let input: Vec<F> = [left.0.to_vec(), right.0.to_vec()].concat();
        let hash = hash_with_flag(F::TWO, &input);
        Self { hash, left, right }
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct Leaf {
    pub(crate) hash: Hash,
    pub(crate) path: Vec<bool>,
    pub(crate) key: RawValue,
    pub(crate) value: RawValue,
}
impl Leaf {
    pub fn new(key: RawValue, value: RawValue) -> Self {
        Self {
            hash: kv_hash(&key, Some(value)),
            path: keypath(key),
            key,
            value,
        }
    }
}

// NOTE 1: think if maybe the length of the returned vector can be <256
// (8*bytes.len()), so that we can do fewer iterations. For example, if the
// tree.max_depth is set to 20, we just need 20 iterations of the loop, not 256.
// NOTE 2: which approach do we take with keys that are longer than the
// max-depth? ie, what happens when two keys share the same path for more bits
// than the max_depth?
/// returns the path of the given key
pub(crate) fn keypath(k: RawValue) -> Vec<bool> {
    let bytes = k.to_bytes();
    debug_assert_eq!(MAX_DEPTH, bytes.len() * 8);
    (0..MAX_DEPTH)
        .map(|n| bytes[n / 8] & (1 << (n % 8)) != 0)
        .collect()
}

#[cfg(test)]
pub mod tests {
    use std::cmp::Ordering;

    use itertools::Itertools;
    use rand::{seq::SliceRandom, Rng, SeedableRng};
    use rand_chacha::ChaCha20Rng;

    use super::*;

    #[test]
    fn test_merkletree() -> Result<()> {
        let db = Box::new(db::MemDB::new());
        test_merkletree_opt(db)?;

        #[cfg(feature = "db_rocksdb")]
        {
            let db = Box::new(
                db::rocks::RocksDB::open(tempfile::TempDir::new().unwrap().path()).unwrap(),
            );
            test_merkletree_opt(db)?;
        }

        Ok(())
    }
    fn test_merkletree_opt(db: Box<dyn DB>) -> Result<()> {
        let mut kvs = HashMap::new();
        for i in 0..8 {
            if i == 1 {
                continue;
            }
            kvs.insert(RawValue::from(i), RawValue::from(1000 + i));
        }
        let key = RawValue::from(13);
        let value = RawValue::from(1013);
        kvs.insert(key, value);

        let tree = MerkleTree::new_with_db(db, &kvs)?;
        // when printing the tree, it should print the same tree as in
        // https://0xparc.github.io/pod2/merkletree.html#example-2
        println!("{}", tree);

        // Inclusion checks
        let (v, proof) = tree.prove(&RawValue::from(13))?;
        assert_eq!(v, RawValue::from(1013));
        println!("{}", proof);

        verify(tree.root(), &proof, &key, &value)?;

        // Exclusion checks
        let key = RawValue::from(12);
        let proof = tree.prove_nonexistence(&key)?;
        assert_eq!(
            proof.other_leaf.unwrap(),
            (RawValue::from(4), RawValue::from(1004))
        );
        println!("{}", proof);

        verify_nonexistence(tree.root(), &proof, &key)?;

        let key = RawValue::from(1);
        let proof = tree.prove_nonexistence(&RawValue::from(1))?;
        assert_eq!(proof.other_leaf, None);
        println!("{}", proof);

        verify_nonexistence(tree.root(), &proof, &key)?;

        // Check iterator
        let collected_kvs: Vec<_> = tree.into_iter().collect::<Vec<_>>();

        // Expected key ordering
        let cmp = |k1, k2| {
            let path1 = keypath(k1);
            let path2 = keypath(k2);

            let first_unequal_bits = std::iter::zip(path1, path2).find(|(b1, b2)| b1 != b2);

            match first_unequal_bits {
                Some((b1, b2)) => {
                    if !b1 & b2 {
                        Ordering::Less
                    } else {
                        Ordering::Greater
                    }
                }
                _ => Ordering::Equal,
            }
        };

        let sorted_kvs = kvs
            .into_iter()
            .sorted_by(|(k1, _), (k2, _)| cmp(*k1, *k2))
            .collect::<Vec<_>>();

        assert_eq!(collected_kvs, sorted_kvs);

        Ok(())
    }

    fn build_incrementally(entries: &[(RawValue, RawValue)]) -> Result<MerkleTree> {
        let mut tree = MerkleTree::empty_with_db(Box::new(db::MemDB::new()));
        for (key, value) in entries {
            tree.insert(key, value)?;
        }
        Ok(tree)
    }

    fn assert_bulk_matches_incremental(
        kvs: &HashMap<RawValue, RawValue>,
        entries: &[(RawValue, RawValue)],
    ) -> Result<()> {
        let bulk = MerkleTree::new(kvs);
        let incremental = build_incrementally(entries)?;

        assert_eq!(bulk.root(), incremental.root());
        assert_eq!(
            bulk.into_iter().collect_vec(),
            incremental.into_iter().collect_vec()
        );
        for (key, expected_value) in kvs {
            let (bulk_value, bulk_proof) = bulk.prove(key)?;
            let (incremental_value, incremental_proof) = incremental.prove(key)?;
            assert_eq!(bulk_value, *expected_value);
            assert_eq!(incremental_value, *expected_value);
            assert_eq!(bulk_proof, incremental_proof);
        }

        Ok(())
    }

    #[test]
    fn test_bulk_constructor_matches_incremental_insertion() -> Result<()> {
        let mut rng = ChaCha20Rng::seed_from_u64(0x5eed);

        for size in [0, 1, 2, 3, 10, 100, 1_000] {
            let mut kvs = HashMap::new();
            while kvs.len() < size {
                let key = RawValue::from(rng.gen_range(0..i64::MAX));
                let value = RawValue::from(rng.gen_range(0..i64::MAX));
                kvs.insert(key, value);
            }
            let mut entries = kvs.iter().map(|(&key, &value)| (key, value)).collect_vec();
            entries.shuffle(&mut rng);
            assert_bulk_matches_incremental(&kvs, &entries)?;
            entries.reverse();
            assert_bulk_matches_incremental(&kvs, &entries)?;
        }

        Ok(())
    }

    #[test]
    fn test_bulk_constructor_handles_maximum_shared_prefix() -> Result<()> {
        let low = RawValue::from(0);
        let high = RawValue([F::ZERO, F::ZERO, F::ZERO, F::from_canonical_u64(1 << 63)]);
        let entries = [(low, RawValue::from(1)), (high, RawValue::from(2))];
        let kvs = entries.into_iter().collect();

        assert_bulk_matches_incremental(&kvs, &entries)
    }

    #[test]
    fn test_bulk_constructor_stores_only_final_nodes() -> Result<()> {
        let kvs: HashMap<RawValue, RawValue> = (0..1_024)
            .map(|value| (RawValue::from(value), RawValue::from(value)))
            .collect();
        let db = db::MemDB::new();
        let tree = MerkleTree::new_with_db(Box::new(db.clone()), &kvs)?;

        assert_ne!(tree.root(), EMPTY_HASH);
        assert_eq!(db.len(), 2 * kvs.len() - 1);
        Ok(())
    }

    #[test]
    fn test_merkletree_pad() {
        let claim = MerkleClaimAndProof::pad();
        verify(claim.root, &claim.proof, &claim.key, &claim.value).unwrap();

        let proof = MerkleTreeStateTransitionProof::pad();
        verify_state_transition(&proof).unwrap();
    }

    #[test]
    fn test_key_not_found() -> Result<()> {
        let db = Box::new(db::MemDB::new());
        let mut tree = MerkleTree::empty_with_db(db.clone());
        let value_option = tree.get(&RawValue::from(5)).unwrap();
        assert_eq!(None, value_option);

        tree.insert(&RawValue::from(1), &RawValue::from(42))?;
        let value_option = tree.get(&RawValue::from(5)).unwrap();
        assert_eq!(None, value_option);

        // If the root doesn't exist there should be an error
        let tree = MerkleTree::from_db(Hash::from(RawValue::from(42)), db);
        let result = tree.get(&RawValue::from(5));
        assert!(result.is_err());

        Ok(())
    }

    // A terminal leaf with a different key proves absence only of keys whose path reaches it.
    #[test]
    fn test_nonexistence_rejects_terminal_off_queried_path() -> Result<()> {
        // Keys 0 and 1 are the leaves under the root. Key 2 is absent and its path ends in
        // leaf 0. Key 1 is present and its path goes to the other side.
        let tree = MerkleTree::new(&HashMap::from([
            (RawValue::from(0), RawValue::from(1000)),
            (RawValue::from(1), RawValue::from(1001)),
        ]));
        let proof = tree.prove_nonexistence(&RawValue::from(2))?;
        assert_eq!(
            proof.other_leaf,
            Some((RawValue::from(0), RawValue::from(1000)))
        );

        assert!(verify_nonexistence(tree.root(), &proof, &RawValue::from(2)).is_ok());
        assert!(verify_nonexistence(tree.root(), &proof, &RawValue::from(1)).is_err());
        Ok(())
    }

    #[test]
    fn test_delete_to_empty() -> Result<()> {
        let db = Box::new(db::MemDB::new());
        test_delete_to_empty_opt(db)?;

        #[cfg(feature = "db_rocksdb")]
        {
            let db = Box::new(
                db::rocks::RocksDB::open(tempfile::TempDir::new().unwrap().path()).unwrap(),
            );
            test_delete_to_empty_opt(db)?;
        }

        Ok(())
    }
    fn test_delete_to_empty_opt(db: Box<dyn DB>) -> Result<()> {
        let mut tree = MerkleTree::new_with_db(db, &HashMap::new())?;

        let (key, value) = (RawValue::from(2), RawValue::from(1002));
        let _ = tree.insert(&key, &value)?;

        let (key, value) = (RawValue::from(6), RawValue::from(1006));
        let _ = tree.insert(&key, &value)?;

        let (key, value) = (RawValue::from(3), RawValue::from(1003));
        let _ = tree.insert(&key, &value)?;

        let (key, value) = (RawValue::from(7), RawValue::from(1007));
        let _ = tree.insert(&key, &value)?;

        let _ = tree.delete(&RawValue::from(3))?;
        let _ = tree.delete(&RawValue::from(7))?;
        let _ = tree.delete(&RawValue::from(6))?;
        assert_eq!(
            tree.root,
            Leaf::new(RawValue::from(2), RawValue::from(1002)).hash
        );

        let _ = tree.delete(&RawValue::from(2))?;
        assert_eq!(tree.root, EMPTY_HASH);

        Ok(())
    }

    #[test]
    fn test_prove_verify() -> Result<()> {
        let db = Box::new(db::MemDB::new());
        test_prove_verify_opt(db)?;

        #[cfg(feature = "db_rocksdb")]
        {
            let db = Box::new(
                db::rocks::RocksDB::open(tempfile::TempDir::new().unwrap().path()).unwrap(),
            );
            test_prove_verify_opt(db)?;
        }

        Ok(())
    }
    fn test_prove_verify_opt(db: Box<dyn DB>) -> Result<()> {
        let kvs = [
            (1.into(), 55.into()),
            (2.into(), 88.into()),
            (175.into(), 0.into()),
        ]
        .into_iter()
        .collect();
        let tree = MerkleTree::new_with_db(db, &kvs)?;

        let (key, value) = (175.into(), 0.into());
        let (v, proof) = tree.prove(&key)?;
        assert_eq!(v, value);
        verify(tree.root(), &proof, &key, &value)?;

        let (key, value) = (2.into(), 88.into());
        let (v, proof) = tree.prove(&key)?;
        assert_eq!(v, value);
        verify(tree.root(), &proof, &key, &value)?;

        let (key, value) = (175.into(), 0.into());
        let (v, proof) = tree.prove(&key)?;
        assert_eq!(v, value);
        verify(tree.root(), &proof, &key, &value)?;

        Ok(())
    }

    #[test]
    fn test_update_leaf() -> Result<()> {
        let db = Box::new(db::MemDB::new());
        test_update_leaf_opt(db)?;

        #[cfg(feature = "db_rocksdb")]
        {
            let db = Box::new(
                db::rocks::RocksDB::open(tempfile::TempDir::new().unwrap().path()).unwrap(),
            );
            test_update_leaf_opt(db)?;
        }

        Ok(())
    }
    fn test_update_leaf_opt(db: Box<dyn DB>) -> Result<()> {
        let kvs = [
            (1.into(), 1.into()),
            (9.into(), 9.into()),
            (7.into(), 7.into()),
            (15.into(), 15.into()),
        ]
        .into_iter()
        .collect();
        let mut tree = MerkleTree::new_with_db(db.clone(), &kvs)?;
        let state_transition_proof = tree.update(&7.into(), &0.into())?;
        verify_state_transition(&state_transition_proof)?;

        let kvs = [
            (1.into(), 1.into()),
            (9.into(), 9.into()),
            (7.into(), 0.into()),
            (15.into(), 15.into()),
        ]
        .into_iter()
        .collect();
        let tree2 = MerkleTree::new_with_db(db, &kvs)?;

        assert_eq!(tree.root, tree2.root);

        // update the other leaves
        let state_transition_proof = tree.update(&1.into(), &0.into())?;
        verify_state_transition(&state_transition_proof)?;
        let state_transition_proof = tree.update(&9.into(), &0.into())?;
        verify_state_transition(&state_transition_proof)?;
        let state_transition_proof = tree.update(&15.into(), &0.into())?;
        verify_state_transition(&state_transition_proof)
    }

    #[test]
    fn test_update_delete_leaf() -> Result<()> {
        let db = Box::new(db::MemDB::new());
        test_update_delete_leaf_opt(db)?;

        #[cfg(feature = "db_rocksdb")]
        {
            let db = Box::new(
                db::rocks::RocksDB::open(tempfile::TempDir::new().unwrap().path()).unwrap(),
            );
            test_update_delete_leaf_opt(db)?;
        }

        Ok(())
    }
    fn test_update_delete_leaf_opt(db: Box<dyn DB>) -> Result<()> {
        let kvs: HashMap<RawValue, RawValue> = (0..10)
            .map(|i| (i.into(), i.into()))
            .collect::<HashMap<_, _>>();
        let mut mt = MerkleTree::new_with_db(db, &kvs)?;

        // insert
        (11..20)
            .map(|i| (i.into(), i.into()))
            .try_for_each(|(k, v)| {
                let mtp = mt.insert(&k, &v).unwrap();
                verify_state_transition(&mtp)
            })?;
        // update
        (11..20)
            .map(|i| (i.into(), (i + 1).into()))
            .try_for_each(|(k, v)| {
                let mtp = mt.update(&k, &v).unwrap();
                verify_state_transition(&mtp)
            })?;
        // delete
        (11..20).map(|i| i.into()).try_for_each(|k| {
            let mtp = mt.delete(&k).unwrap();
            verify_state_transition(&mtp)
        })?;

        Ok(())
    }

    #[test]
    fn test_delete_leaf() -> Result<()> {
        let db = Box::new(db::MemDB::new());
        test_delete_leaf_opt(db)?;

        #[cfg(feature = "db_rocksdb")]
        {
            let db = Box::new(
                db::rocks::RocksDB::open(tempfile::TempDir::new().unwrap().path()).unwrap(),
            );
            test_delete_leaf_opt(db)?;
        }

        Ok(())
    }
    fn test_delete_leaf_opt(db: Box<dyn DB>) -> Result<()> {
        let kvs = [(1.into(), 1.into()), (9.into(), 9.into())]
            .into_iter()
            .collect();
        let tree = MerkleTree::new_with_db(db.clone(), &kvs)?;
        let expected_root = tree.root;

        let kvs = [
            (1.into(), 1.into()),
            (9.into(), 9.into()),
            (7.into(), 7.into()),
            (15.into(), 15.into()),
        ]
        .into_iter()
        .collect();
        let mut tree = MerkleTree::new_with_db(db.clone(), &kvs)?;
        let state_transition_proof = tree.delete(&15.into())?;
        verify_state_transition(&state_transition_proof)?;

        let kvs = [
            (1.into(), 1.into()),
            (9.into(), 9.into()),
            (7.into(), 7.into()),
        ]
        .into_iter()
        .collect();
        let tree2 = MerkleTree::new_with_db(db, &kvs)?;

        assert_eq!(tree.root, tree2.root);

        // delete the leaf '7', which when deleted will leave an entire branch
        // empty
        let state_transition_proof = tree.delete(&7.into())?;
        verify_state_transition(&state_transition_proof)?;

        assert_eq!(tree.root, expected_root);

        Ok(())
    }

    #[test]
    fn test_delete_from_two_leaves() -> Result<()> {
        let db = Box::new(db::MemDB::new());
        test_delete_from_two_leaves_opt(db)?;

        #[cfg(feature = "db_rocksdb")]
        {
            let db = Box::new(
                db::rocks::RocksDB::open(tempfile::TempDir::new().unwrap().path()).unwrap(),
            );
            test_delete_from_two_leaves_opt(db)?;
        }

        Ok(())
    }
    fn test_delete_from_two_leaves_opt(db: Box<dyn DB>) -> Result<()> {
        // tree with two leaves whose keys diverge at the first bit, so that when
        // deleting one key leads to a tree with a single Leaf as a root
        let mut kvs = HashMap::new();
        kvs.insert(RawValue::from(0), RawValue::from(1000));
        kvs.insert(RawValue::from(1), RawValue::from(1001));

        let mut tree = MerkleTree::new_with_db(db.clone(), &kvs)?;
        tree.delete(&RawValue::from(1))?;

        // the expected_tree has a single leaf, which should match the tree that
        // started from two leaves and got one removed
        let expected = [(RawValue::from(0), RawValue::from(1000))]
            .into_iter()
            .collect::<HashMap<_, _>>();
        let expected_tree = MerkleTree::new_with_db(db, &expected)?;

        assert_eq!(tree.root(), expected_tree.root());
        Ok(())
    }

    #[test]
    fn test_state_transition() -> Result<()> {
        let db = Box::new(db::MemDB::new());
        test_state_transition_opt(db)?;

        #[cfg(feature = "db_rocksdb")]
        {
            let db = Box::new(
                db::rocks::RocksDB::open(tempfile::TempDir::new().unwrap().path()).unwrap(),
            );
            test_state_transition_opt(db)?;
        }

        Ok(())
    }
    fn test_state_transition_opt(db: Box<dyn DB>) -> Result<()> {
        let mut kvs = HashMap::new();
        for i in 0..8 {
            kvs.insert(RawValue::from(i), RawValue::from(1000 + i));
        }

        let mut tree = MerkleTree::new_with_db(db, &kvs)?;
        let old_root = tree.root();

        // key=37 shares path with key=5, till the level 6, needing 2 extra
        // 'empty' nodes between the original position of key=5 with the new
        // position of key=5 and key=37.
        let key = RawValue::from(37);
        let value = RawValue::from(1037);
        let state_transition_proof = tree.insert(&key, &value)?;

        verify_state_transition(&state_transition_proof)?;
        assert_eq!(state_transition_proof.old_root, old_root);
        assert_eq!(state_transition_proof.new_root, tree.root());
        assert_eq!(state_transition_proof.op_key, key);
        assert_eq!(state_transition_proof.op_value, value);
        assert_eq!(state_transition_proof.value, None);

        // Deleting this key should yield the old tree, and the proof
        // should be the same (mutatis mutandis).
        let mut tree_with_deleted_key = tree.clone();
        let state_transition_proof1 = tree_with_deleted_key.delete(&key)?;
        verify_state_transition(&state_transition_proof1)?;
        assert_eq!(
            state_transition_proof1.old_root,
            state_transition_proof.new_root
        );
        assert_eq!(
            state_transition_proof1.new_root,
            state_transition_proof.old_root
        );
        assert_eq!(
            state_transition_proof1.op_key,
            state_transition_proof.op_key
        );
        assert_eq!(
            state_transition_proof1.op_value,
            state_transition_proof.op_value
        );
        assert_eq!(
            state_transition_proof1.op_proof,
            state_transition_proof.op_proof
        );
        assert_eq!(
            state_transition_proof1.siblings,
            state_transition_proof.siblings
        );

        // 2nd part of the test. Add a new leaf
        let mut tree_with_another_leaf = tree.clone();
        let key = RawValue::from(21);
        let value = RawValue::from(1021);
        let state_transition_proof = tree_with_another_leaf.insert(&key, &value)?;

        verify_state_transition(&state_transition_proof)?;

        // Alternatively add this key with another value then update.
        let value1 = RawValue::from(99);
        tree.insert(&key, &value1)?;
        let state_transition_proof1 = tree.update(&key, &value)?;

        verify_state_transition(&state_transition_proof1)?;

        // `tree` and `tree_with_another_leaf` should coincide.
        assert_eq!(tree.root(), tree_with_another_leaf.root());

        Ok(())
    }
}
