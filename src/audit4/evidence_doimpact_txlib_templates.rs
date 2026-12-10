//! # Evidence (not a finding): the compiled shape of DO's txlib predicates
//!
//! Supports the `doimpact` dependency analysis (which pod2 guarantees Digital Objects' txlib
//! relies on, and which known gaps at DO's pin `331a1145` touch them). The podlang sources are
//! the copies under `src/audit3/`, byte-identical to DO `d653e02`. The compiler is the same on
//! the pin and on HEAD (the only `src/lang` change is a duplicate-name check), and the events
//! and rekey batch ids match the ids DO pins.
//!
//! Three tests, all pass while the stated facts hold:
//!
//! - `doimpact_dump_and_check_txlib_templates` prints every compiled template (run with
//!   `-- --nocapture`) and asserts:
//!   - the only native predicates used are Contains, ContainerInsert, ContainerUpdate,
//!     ContainerDelete, Hash and Equal (so f05 has no template to act on);
//!   - the only container delete is `TxFinalBindings`' `DictDelete(after_tx, "inputs", ..)`;
//!   - the four guard dispatch sites use a private wildcard predicate that is also the `type`
//!     argument of the `tx_events` predicate in the same body;
//!   - the scope arguments of the guard call are plain wildcards only in `ReplayActionInsert`;
//!     in `ReplayInsert`, `ReplayMutate` and `ReplayDelete` they are anchored keys
//!     (`before_tx["chain_start"]`, `before_tx["chain_end"]`). audit3 H2 argued DO is not
//!     affected because the guard template "has 4 wildcard-literal args"; that is true for one
//!     site of four. What protects the other three is that the scope values inside a
//!     `ReplayAction` are Poseidon outputs (never raw zero), and that `type` pins the predicate.
//!
//! - `doimpact_tx_final_delete_shape` computes where the five tx-dict keys sit in the Merkle
//!   tree. The `inputs` leaf is at depth 6 and its last sibling is the `created` leaf. A
//!   pre-#577 delete can leave an empty node there instead of moving `created` up; the test
//!   shows with the existence gadget (identical on the pin and HEAD) that `created` can then
//!   no longer be opened under that root. `TxFinalBindings` opens `tx_final["created"]`, so
//!   on the pin `tx_final` is still unique, contrary to audit2 G2's malleability claim. This
//!   depends on the key hashes: renaming a tx-dict key or adding one can change it.
//!
//! - `doimpact_insert_accepts_uncollapsed_old_root` shows that the same non-canonical root is
//!   accepted as the *old* root of an insert, by the native verifier and by the HEAD circuit
//!   (#577 only constrains deletes). Not reachable in txlib, where every inserted-into
//!   container is a literal or is built from one; it matters for the choice of hardening:
//!   rewriting the delete as an insert in the other direction would not make `tx_final` unique.

use std::sync::Arc;

use crate::{
    lang::{load_module, Module},
    middleware::{NativePredicate, Params, Predicate, PredicateOrWildcard, StatementTmplArg},
};

const TX_EVENTS: &str = include_str!("../audit3/do_tx_events.podlang");
const TX_REKEY: &str = include_str!("../audit3/do_tx_rekey.podlang");
const TXLIB: &str = include_str!("../audit3/do_txlib.podlang");

fn modules() -> (Arc<Module>, Module, Module) {
    let params = Params::default();
    let events = Arc::new(load_module(TX_EVENTS, "txev", &params, &[]).unwrap());
    let h = format!("{:#}", events.batch.id());
    let rekey = load_module(
        &TX_REKEY.replace("0xTX_EVENTS_MODULE_HASH", &h),
        "txrk",
        &params,
        std::slice::from_ref(&events),
    )
    .unwrap();
    let txlib = load_module(
        &TXLIB.replace("0xTX_EVENTS_MODULE_HASH", &h),
        "tx",
        &params,
        std::slice::from_ref(&events),
    )
    .unwrap();
    (events, rekey, txlib)
}

fn dump(m: &Module, label: &str) {
    println!("== module {label}: batch id {:#}", m.batch.id());
    for (i, p) in m.batch.predicates().iter().enumerate() {
        let names = p.wildcard_names();
        println!(
            "[{i}] {} {} public=({}) private=({})",
            p.name,
            if p.is_conjunction() { "AND" } else { "OR" },
            names[..p.args_len()].join(", "),
            names[p.args_len()..].join(", "),
        );
        for st in p.statements() {
            println!("      {st:#}");
        }
    }
}

#[test]
fn doimpact_dump_and_check_txlib_templates() {
    let (events, rekey, txlib) = modules();
    dump(&events, "tx_events");
    dump(&rekey, "tx_rekey");
    dump(&txlib, "txlib");

    let mut deletes = vec![];
    let mut wildcard_calls = vec![];
    let mut natives = std::collections::BTreeSet::new();
    for (label, m) in [
        ("tx_events", &*events),
        ("tx_rekey", &rekey),
        ("txlib", &txlib),
    ] {
        assert!(m.splits.is_empty());
        for p in m.batch.predicates() {
            for st in p.statements() {
                match st.pred_or_wc() {
                    PredicateOrWildcard::Predicate(Predicate::Native(n)) => {
                        natives.insert(format!("{n:?}"));
                        if *n == NativePredicate::ContainerDelete {
                            deletes.push(format!("{label}::{}", p.name));
                        }
                    }
                    PredicateOrWildcard::Wildcard(w) => {
                        // every wildcard-predicate call: the predicate wildcard is private
                        // and the call has 4 args
                        assert!(w.index >= p.args_len(), "{}", p.name);
                        assert_eq!(st.args().len(), 4, "{}", p.name);
                        // first arg is the object, second the state header: plain wildcards
                        assert!(matches!(st.args()[0], StatementTmplArg::Wildcard(_)));
                        assert!(matches!(st.args()[1], StatementTmplArg::Wildcard(_)));
                        // The scope arguments: plain wildcards in the top-level fast path,
                        // anchored keys into the tx dict at the three in-action sites. (So
                        // audit3 H2's "4 wildcard-literal args" holds for one site of four.)
                        let scope_is_ak = st.args()[2..]
                            .iter()
                            .all(|a| matches!(a, StatementTmplArg::AnchoredKey(_, _)));
                        let scope_is_wc = st.args()[2..]
                            .iter()
                            .all(|a| matches!(a, StatementTmplArg::Wildcard(_)));
                        assert_eq!(scope_is_wc, p.name == "ReplayActionInsert", "{}", p.name);
                        assert_eq!(scope_is_ak, p.name != "ReplayActionInsert", "{}", p.name);
                        wildcard_calls.push((p.name.clone(), w.name.clone(), format!("{st:#}")));
                    }
                    _ => {}
                }
            }
        }
    }
    println!("native predicates used: {natives:?}");
    println!("wildcard-predicate calls: {wildcard_calls:#?}");

    // The only container delete in the three modules is TxFinalBindings' DictDelete.
    assert_eq!(deletes, vec!["txlib::TxFinalBindings".to_string()]);
    // No arithmetic or comparison: f05 (Sum/Product/Max typing) has no template to act on.
    for n in [
        "Sum",
        "Product",
        "Max",
        "Lt",
        "LtEq",
        "SignedBy",
        "PublicKey",
        "NotContains",
    ] {
        assert!(!natives.iter().any(|x| x == n), "{n} used");
    }
    // Guard dispatch sites.
    let callers: Vec<_> = wildcard_calls.iter().map(|c| c.0.as_str()).collect();
    assert_eq!(
        callers,
        vec![
            "ReplayActionInsert",
            "ReplayInsert",
            "ReplayMutate",
            "ReplayDelete"
        ]
    );
    // In every dispatching predicate the same private wildcard is the `type` argument of the
    // tx_events predicate (last arg of TxInsert/TxMutate/TxDelete).
    for (pname, wname, _) in &wildcard_calls {
        let p = txlib
            .batch
            .predicates()
            .iter()
            .find(|p| &p.name == pname)
            .unwrap();
        let ev = p
            .statements()
            .iter()
            .find(|st| {
                matches!(
                    st.pred_or_wc(),
                    PredicateOrWildcard::Predicate(Predicate::Custom(_))
                )
            })
            .expect("tx_events call");
        match ev.args().last().unwrap() {
            StatementTmplArg::Wildcard(w) => assert_eq!(&w.name, wname, "{pname}"),
            other => panic!("{pname}: {other:?}"),
        }
    }
}

// ---------------------------------------------------------------------------
// Shape of the tx dict, for the one container delete txlib uses
// (`TxFinalBindings`: `DictDelete(after_tx, "inputs", tx_final)`).
// ---------------------------------------------------------------------------

mod tx_dict_shape {
    use std::collections::HashMap;

    use plonky2::{
        iop::witness::PartialWitness,
        plonk::{circuit_builder::CircuitBuilder, circuit_data::CircuitConfig},
    };

    use crate::{
        backends::plonky2::{
            basetypes::{C, D},
            primitives::merkletree::{
                keypath, kv_hash, verify_merkle_proof_existence_circuit,
                verify_merkle_state_transition_circuit, verify_state_transition, Intermediate,
                MerkleClaimAndProof, MerkleProof, MerkleProofExistenceTarget, MerkleTree,
                MerkleTreeOp, MerkleTreeStateTransitionProof, MerkleTreeStateTransitionProofTarget,
                Node,
            },
        },
        middleware::{
            containers::{Dictionary, Set},
            Hash, Key, RawValue, Value, EMPTY_HASH, F,
        },
    };

    const KEYS: [&str; 5] = [
        "inputs",
        "created",
        "nullifiers",
        "chain_start",
        "chain_end",
    ];

    fn node(left: Hash, right: Hash) -> Hash {
        Node::Intermediate(Intermediate::new(left, right)).hash()
    }

    /// Node hashes along `path` from the root (index 0) down to `leaf` at depth
    /// `siblings.len()`.
    fn path_nodes(path: &[bool], siblings: &[Hash], leaf: Hash) -> Vec<Hash> {
        let mut nodes = vec![leaf; siblings.len() + 1];
        for i in (0..siblings.len()).rev() {
            nodes[i] = if path[i] {
                node(siblings[i], nodes[i + 1])
            } else {
                node(nodes[i + 1], siblings[i])
            };
        }
        nodes
    }

    /// Whether the MainPod's Merkle existence gadget (depth 32, identical on `331a1145` and
    /// HEAD) accepts `(key, value)` under `root` with these siblings.
    fn existence_gadget_accepts(
        root: Hash,
        key: RawValue,
        value: RawValue,
        siblings: Vec<Hash>,
    ) -> bool {
        let mut builder = CircuitBuilder::<F, D>::new(CircuitConfig::standard_recursion_config());
        let targets = MerkleProofExistenceTarget::new_virtual(32, &mut builder);
        verify_merkle_proof_existence_circuit(&mut builder, &targets);
        let mut pw = PartialWitness::<F>::new();
        let proof = MerkleProof {
            existence: true,
            siblings,
            other_leaf: None,
        };
        targets
            .set_targets(
                &mut pw,
                &MerkleClaimAndProof::new(root, key, Some(value), proof),
            )
            .unwrap();
        let data = builder.build::<C>();
        match data.prove(pw) {
            Ok(p) => data.verify(p).is_ok(),
            Err(_) => false,
        }
    }

    #[test]
    fn doimpact_tx_final_delete_shape() {
        // An empty container commits to EMPTY_HASH = 0: the top-level tx has
        // chain_start = chain_end = {} = raw zero.
        let empty = Value::from(Dictionary::new(HashMap::new()));
        assert_eq!(Hash::from(empty.raw()), EMPTY_HASH);

        // A plausible after_tx: non-empty inputs / created / nullifiers sets, zeroed scope.
        let set = |i: i64| Value::from(Set::new([Value::from(i)].into_iter().collect())).raw();
        let value_of = |k: &str| match k {
            "inputs" => set(1),
            "created" => set(2),
            "nullifiers" => set(3),
            _ => empty.raw(),
        };
        let raw_key = |k: &str| Key::from(k).raw();
        let kvs: HashMap<RawValue, RawValue> =
            KEYS.iter().map(|k| (raw_key(k), value_of(k))).collect();
        let mut tree = MerkleTree::new(&kvs);
        let old_root = tree.root();

        for k in KEYS {
            let p: String = keypath(raw_key(k))[..8]
                .iter()
                .map(|b| if *b { '1' } else { '0' })
                .collect();
            println!("path[..8] of {k:12} = {p}");
        }

        let inputs = raw_key("inputs");
        let (_, proof) = tree.prove(&inputs).unwrap();
        let depth = proof.siblings.len();
        let last = *proof.siblings.last().unwrap();
        let sibling_leaf = KEYS[1..]
            .iter()
            .copied()
            .find(|k| kv_hash(&raw_key(k), Some(value_of(k))) == last);
        println!("inputs leaf depth = {depth}, last sibling is leaf of {sibling_leaf:?}");

        // The canonical delete.
        let canonical = tree.delete(&inputs).unwrap().new_root;
        let mut kvs_wo = kvs.clone();
        kvs_wo.remove(&inputs);
        assert_eq!(canonical, MerkleTree::new(&kvs_wo).root());
        let canonical_tree = MerkleTree::new(&kvs_wo);

        // The pre-#577 alternative: keep every sibling and put an empty node where the
        // `inputs` leaf was.
        let path = keypath(inputs);
        let unc_nodes = path_nodes(&path, &proof.siblings, EMPTY_HASH);
        let old_nodes = path_nodes(&path, &proof.siblings, kv_hash(&inputs, Some(set(1))));
        assert_eq!(old_nodes[0], old_root);
        let uncollapsed = unc_nodes[0];
        println!("canonical tx_final   = {canonical:#}");
        println!("uncollapsed tx_final = {uncollapsed:#}");

        // Which keys can still be opened (existence gadget) under each root.
        let old_tree = MerkleTree::new(&kvs);
        let mut provable_unc = vec![];
        for k in &KEYS[1..] {
            let key = raw_key(k);
            let (v, p) = canonical_tree.prove(&key).unwrap();
            assert!(existence_gadget_accepts(
                canonical,
                key,
                v,
                p.siblings.clone()
            ));

            // Proof in the uncollapsed tree: the old-tree proof with the node on the `inputs`
            // branch swapped for the uncollapsed one.
            let (v, p) = old_tree.prove(&key).unwrap();
            let kp = keypath(key);
            let common = (0..depth).take_while(|i| kp[*i] == path[*i]).count();
            let mut siblings = p.siblings.clone();
            assert_eq!(siblings[common], old_nodes[common + 1]);
            siblings[common] = unc_nodes[common + 1];
            if existence_gadget_accepts(uncollapsed, key, v, siblings) {
                provable_unc.push(*k);
            }
        }
        println!("keys openable under the uncollapsed root: {provable_unc:?}");

        // Facts the analysis uses (they depend only on the five key hashes):
        match sibling_leaf {
            // The last sibling of `inputs` is a single leaf: the uncollapsed root differs from
            // the canonical one, and exactly that sibling key can no longer be opened in it.
            Some(dead) => {
                assert_ne!(uncollapsed, canonical);
                let expect: Vec<&str> = KEYS[1..].iter().copied().filter(|k| *k != dead).collect();
                assert_eq!(provable_unc, expect);
            }
            // The last sibling is an intermediate node: emptying the slot is the canonical
            // delete, so even the pre-#577 circuit has a single result.
            None => {
                assert_eq!(uncollapsed, canonical);
                assert_eq!(provable_unc, KEYS[1..].to_vec());
            }
        }
    }
    /// The same non-canonical root is also a valid *old* root of an insert, on the pin and on
    /// HEAD (the #577 check is on deletes only): `ContainerInsert(U, "inputs", v, after_tx)`
    /// holds for the uncollapsed `U` as well as for the canonical root. So writing the binding
    /// as `DictInsert(tx_final, "inputs", .., after_tx)` would not by itself make `tx_final`
    /// unique; what does is a later statement that opens the sibling key (`created`), or
    /// building `tx_final` forwards from a literal.
    ///
    /// This needs the last sibling of `inputs` to be a single leaf, which depends only on the
    /// five key hashes: true at the pin, false since domain-tagged hashing (then the test only
    /// checks that the root is unique).
    #[test]
    fn doimpact_insert_accepts_uncollapsed_old_root() {
        let empty = Value::from(Dictionary::new(HashMap::new())).raw();
        let set = |i: i64| Value::from(Set::new([Value::from(i)].into_iter().collect())).raw();
        let value_of = |k: &str| match k {
            "inputs" => set(1),
            "created" => set(2),
            "nullifiers" => set(3),
            _ => empty,
        };
        let raw_key = |k: &str| Key::from(k).raw();
        let kvs: HashMap<RawValue, RawValue> =
            KEYS.iter().map(|k| (raw_key(k), value_of(k))).collect();
        let tree = MerkleTree::new(&kvs);
        let inputs = raw_key("inputs");
        let (_, proof) = tree.prove(&inputs).unwrap();
        let uncollapsed = path_nodes(&keypath(inputs), &proof.siblings, EMPTY_HASH)[0];
        let mut kvs_wo = kvs.clone();
        kvs_wo.remove(&inputs);
        if uncollapsed == MerkleTree::new(&kvs_wo).root() {
            // The last sibling of `inputs` is an intermediate node, so the uncollapsed root is
            // the canonical one and there is no second old root to accept. This is the case
            // since domain-tagged hashing changed the key hashes (it depends only on them, see
            // `doimpact_tx_final_delete_shape`); the general property is merkle-2.
            return;
        }

        let forged = MerkleTreeStateTransitionProof {
            op: MerkleTreeOp::Insert,
            old_root: uncollapsed,
            op_proof: MerkleProof {
                existence: false,
                siblings: proof.siblings.clone(),
                other_leaf: None,
            },
            new_root: tree.root(),
            op_key: inputs,
            op_value: set(1),
            value: None,
            siblings: proof.siblings.clone(),
            last_sibling_children: None,
        };
        // The native verifier and the circuit both accept it.
        verify_state_transition(&forged).unwrap();
        let mut builder = CircuitBuilder::<F, D>::new(CircuitConfig::standard_recursion_config());
        let targets = MerkleTreeStateTransitionProofTarget::new_virtual(32, &mut builder);
        verify_merkle_state_transition_circuit(&mut builder, &targets);
        let mut pw = PartialWitness::<F>::new();
        targets.set_targets(&mut pw, &forged).unwrap();
        let data = builder.build::<C>();
        let p = data
            .prove(pw)
            .expect("insert from the uncollapsed root proves");
        data.verify(p).unwrap();
    }
}
