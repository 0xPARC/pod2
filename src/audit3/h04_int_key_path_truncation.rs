//! # Finding H4 (Low, liveness): Int keys equal modulo 2^32 can't share a provable container
//!
//! **Severity:** Low (liveness only; soundness isn't affected).
//!
//! **Where:**
//! - `src/backends/plonky2/primitives/merkletree/circuit.rs`, `keypath_target`: the in-circuit
//!   path is the first `max_depth` bits of the key, taken from the raw key elements in order
//!   (element 0 first, little-endian). There is no hashing of the key.
//! - `src/middleware/basetypes.rs`, `impl From<i64> for RawValue`: an Int is
//!   `[lo32, hi32, 0, VALUE_INT_TAG]`, so element 0 only holds the low 32 bits; path bits 32..63
//!   of an Int key are always zero and the high word only shows up from bit 64.
//! - `src/middleware/mod.rs`, `ParamsContainers::default`: `max_depth_medium = 32`,
//!   `max_depth_small = 8`. The depth is fixed by the circuit (the prover only picks the slot).
//!
//! **Mechanism:** the native tree (256-bit paths) happily stores two keys that agree on their
//! first 32 path bits; they just sit deeper. The circuit can't reach that depth: every proof
//! (existence, non-existence, transition) for those keys, and for any other key whose path runs
//! into that subtree, needs more than `max_depth` siblings, so no witness exists. For Int keys,
//! agreeing on 32 bits means `a ≡ b (mod 2^32)`, and then they agree on 64 bits. Examples:
//! `1` and `1 + 2^32`, or `-1` and `2^32 - 1` (both have low word `0xffffffff`).
//! For hash-like keys (strings, container roots, nullifiers), it's a 32-bit prefix collision:
//! about 50% likely once a container holds ~2^16 keys, and an attacker who controls a key can
//! grind one against a given target in ~2^32 hashes (or 2^32 / N against any of N keys).
//!
//! **Impact:** a container that holds such a pair is stuck for every operation on the colliding
//! keys (and, for `NotContains`/`Insert`, on any key with the same prefix). It's a completeness
//! limit, not a soundness bug: the circuit never accepts a wrong claim, it just can't prove
//! true ones.
//!
//! **Does it affect DO:** not in a way an outside party can exploit, as far as I found.
//! - The global created set is an `Array` indexed by position (`libs/txlib/src/lib.rs`,
//!   `ArrayContains(created, index, obj)`), so its keys are `0..N` and stay distinct in 32 bits up
//!   to N = 2^32. That is also the global array's capacity limit.
//! - Per-tx sets (`inputs`, `created`, `nullifiers`) are built by the prover from its own
//!   objects; a collision only stops that prover's own tx (probability ~n^2 / 2^33 for n items).
//! - SDK (Rhai) scripts that build Int-keyed sets or arrays with values equal modulo 2^32 (e.g.
//!   `-1` and `4294967295`) can't be proven. That's a script-author footgun.
//!
//! `331a1145` has the same behaviour (`keypath_target` and the Int encoding are unchanged).
//!
//! **Suggested fix:** document the limit; or use a hash of the key (or a mix of all key
//! elements) as the path, so that Int keys spread across the first 32 bits; or raise
//! `max_depth_medium` for containers with untrusted keys.

use std::collections::HashMap;

use plonky2::{
    iop::witness::PartialWitness,
    plonk::{circuit_builder::CircuitBuilder, circuit_data::CircuitConfig},
};

use crate::{
    backends::plonky2::{
        basetypes::D,
        primitives::merkletree::{
            keypath, MerkleClaimAndProof, MerkleClaimAndProofTarget, MerkleTree,
            MerkleTreeStateTransitionProofTarget,
        },
    },
    middleware::{RawValue, F},
};

const MAX_DEPTH_MEDIUM: usize = 32;

/// Shared path prefix length of two keys (native 256-bit paths).
fn common_prefix(a: RawValue, b: RawValue) -> usize {
    keypath(a)
        .into_iter()
        .zip(keypath(b))
        .take_while(|(x, y)| x == y)
        .count()
}

#[test]
fn poc_int_keys_equal_mod_2_32_are_unprovable() {
    let medium = crate::middleware::Params::default()
        .containers
        .max_depth_medium;
    assert_eq!(medium, MAX_DEPTH_MEDIUM);

    for (a, b) in [(1i64, 1i64 + (1 << 32)), (-1i64, (1i64 << 32) - 1)] {
        let (ka, kb) = (RawValue::from(a), RawValue::from(b));
        // The two Int keys agree on the first 64 path bits.
        assert_eq!(common_prefix(ka, kb), 64, "{a} vs {b}");

        // Set {a, b}: natively fine, the leaves sit at depth 65.
        let set = MerkleTree::new(&HashMap::from([(ka, ka), (kb, kb)]));
        let (value, proof) = set.prove(&ka).unwrap();
        assert_eq!(value, ka);
        assert_eq!(proof.siblings.len(), 65);

        // SetContains(set, a) can't be witnessed by the circuit's medium Merkle gadget.
        let mut builder = CircuitBuilder::<F, D>::new(CircuitConfig::standard_recursion_config());
        let targets = MerkleClaimAndProofTarget::new_virtual(MAX_DEPTH_MEDIUM, &mut builder);
        let mut pw = PartialWitness::<F>::new();
        assert!(targets
            .set_targets(
                &mut pw,
                &MerkleClaimAndProof::new(set.root(), ka, Some(ka), proof)
            )
            .is_err());

        // SetInsert(Set {a}, b) can't be witnessed either: the divergence level is 64.
        let mut single = MerkleTree::new(&HashMap::from([(ka, ka)]));
        let insert = single.insert(&kb, &kb).unwrap();
        crate::backends::plonky2::primitives::merkletree::verify_state_transition(&insert).unwrap();
        assert_eq!(insert.siblings.len(), 65);
        let mut builder = CircuitBuilder::<F, D>::new(CircuitConfig::standard_recursion_config());
        let targets =
            MerkleTreeStateTransitionProofTarget::new_virtual(MAX_DEPTH_MEDIUM, &mut builder);
        let mut pw = PartialWitness::<F>::new();
        assert!(targets.set_targets(&mut pw, &insert).is_err());
    }
    // No other witness can work either: an existence or transition proof places the leaf at
    // depth (deepest non-empty sibling + 1) <= 32, and a leaf hash binds all 4 key elements, so a
    // valid proof would need the tree to have a terminal for this key within 32 levels.
}
