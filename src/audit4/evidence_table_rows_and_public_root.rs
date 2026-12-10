//! # Evidence (table): what can become a table row, and what can enter the public root
//!
//! Not a finding. Adversarial witnesses against the real MainPod inner circuit (see
//! [`super::table_harness`]), with two input pods whose public inputs are attacker-chosen the
//! way they are for a real attacker: pod `A` claims `is_main = 1` with a vd hash that is in the vd
//! set (so by the layer invariant its statements tree only holds verified statements), pod `B`
//! is an introduction pod (`is_main = 0`, arbitrary circuit, arbitrary statements tree).
//!
//! Checked here, each with a positive control:
//!
//! - **OpenInputStatement** (`build_input_statement_region_circuit`, mainpod/mod.rs L527-574): a
//!   row opened from a main pod is bit-identical to the leaf of its statements tree; a row
//!   opened from an intro pod always gets the predicate `Intro(vd_hash)` unless it is `None`,
//!   whatever predicate the intro circuit committed to; the pod index, the key and the Merkle
//!   proof are bound; `is_main` is boolean and `is_main = 1` needs a vd hash in the vd set.
//! - **Public root** (`verify_public_statement_insertion_circuit`, L1696-1713 and the loop at
//!   L1866-1920): the root the pod outputs is exactly the tree obtained by applying one verified
//!   transition per public row, whose value is that row's statement hash. A transition that is
//!   not consumed by a public row has no effect, a transition with any other value is rejected,
//!   `Update` / `Delete` transitions can only drop statements, and pod 0's root can only be
//!   inherited from a main pod.
//!
//! ```text
//! cargo test --release --features mock --lib audit4::evidence_table_rows -- --test-threads=2
//! ```

use std::collections::HashMap;

use plonky2::field::types::Field;

use super::table_harness::*;
use crate::{
    backends::plonky2::primitives::merkletree::{MerkleClaimAndProof, MerkleTree},
    middleware::{
        Hash, IntroPredicateRef, NativeOperation as NO, NativePredicate as NP, Params,
        ParamsContainers, ParamsMerkleProofs, Predicate, RawValue, ToFields, EMPTY_HASH, F,
    },
};

const VD_MAIN: Hash = Hash([F(11), F(12), F(13), F(14)]);
const VD_INTRO: Hash = Hash([F(21), F(22), F(23), F(24)]);

fn params() -> Params {
    Params {
        max_input_pods: 2,
        max_statements: 4,
        max_public_statements: 3,
        max_open_input_statement_ops: 2,
        max_custom_predicates: 0,
        max_custom_predicate_verification_ops: 0,
        max_custom_predicate_wildcards: 3,
        containers: ParamsContainers {
            state_ops: ParamsMerkleProofs {
                max_small: 0,
                max_medium: 1,
            },
            transition_ops: ParamsMerkleProofs {
                max_small: 0,
                max_medium: 0,
            },
            max_depth_small: 4,
            max_depth_medium: 8,
        },
        max_depth_mt_vds: 2,
        max_public_key_ops: 0,
        max_signed_by_ops: 0,
    }
}

fn intro_pred(vd: Hash) -> Predicate {
    Predicate::Intro(IntroPredicateRef {
        name: "intro".into(),
        args_len: 2,
        verifier_data_hash: vd,
    })
}

fn pred_fields(p: &Predicate) -> [F; 8] {
    p.to_fields().try_into().unwrap()
}

fn tree(hashes: &[Hash]) -> MerkleTree {
    let kvs: HashMap<RawValue, RawValue> = hashes
        .iter()
        .enumerate()
        .map(|(i, h)| (int(i as i64), RawValue::from(*h)))
        .collect();
    MerkleTree::new(&kvs)
}

struct Fixture {
    h: Harness,
    vd_tree: MerkleTree,
    /// Statements of main pod A: `Equal(1, 1)`, `Lt(1, 2)`, and the false `Equal(1, 2)`, which
    /// stands for "whatever a main pod verified" (the circuit can't tell).
    a_sts: Vec<(Predicate, [RawArg; N_ARGS])>,
    a_tree: MerkleTree,
    /// Raw statements committed by intro pod B: `Equal(1, 2)` under the native predicate,
    /// `None(7, 8)`, and a blank-intro statement.
    b_sts: Vec<(Predicate, [RawArg; N_ARGS])>,
    b_tree: MerkleTree,
}

fn args(xs: &[RawArg]) -> [RawArg; N_ARGS] {
    let mut a = [RawArg::none(); N_ARGS];
    a[..xs.len()].copy_from_slice(xs);
    a
}

fn fixture() -> Fixture {
    let lit = |x: i64| RawArg::lit(int(x));
    let vd_tree = MerkleTree::new(&[(int(0), RawValue::from(VD_MAIN))].into_iter().collect());
    let a_sts = vec![
        (Predicate::Native(NP::Equal), args(&[lit(1), lit(1)])),
        (Predicate::Native(NP::Lt), args(&[lit(1), lit(2)])),
        (Predicate::Native(NP::Equal), args(&[lit(1), lit(2)])),
    ];
    let b_sts = vec![
        (Predicate::Native(NP::Equal), args(&[lit(1), lit(2)])),
        (Predicate::Native(NP::None), args(&[lit(7), lit(8)])),
        (intro_pred(EMPTY_HASH), args(&[lit(3), lit(4)])),
    ];
    let hashes = |sts: &[(Predicate, [RawArg; N_ARGS])]| -> Vec<Hash> {
        sts.iter().map(|(p, a)| RawSt::new(p, a).hash()).collect()
    };
    Fixture {
        h: Harness::new(params()),
        a_tree: tree(&hashes(&a_sts)),
        b_tree: tree(&hashes(&b_sts)),
        vd_tree,
        a_sts,
        b_sts,
    }
}

impl Fixture {
    fn pod(&self, sts_root: Hash, is_main: u64, vd_hash: Hash) -> InputPod {
        let (v, proof) = self.vd_tree.prove(&int(0)).unwrap();
        InputPod {
            sts_root,
            vds_root: self.vd_tree.root(),
            is_main: f(is_main),
            vd_hash,
            vd_mt_proof: MerkleClaimAndProof::new(self.vd_tree.root(), int(0), Some(v), proof),
        }
    }
    fn pod_a(&self) -> InputPod {
        self.pod(self.a_tree.root(), 1, VD_MAIN)
    }
    fn pod_b(&self) -> InputPod {
        self.pod(self.b_tree.root(), 0, VD_INTRO)
    }
    /// Opens statement `i` of pod A (table position 0) or B (position 1).
    fn open(&self, pod: usize, i: usize) -> Opening {
        let (tree, sts) = if pod == 0 {
            (&self.a_tree, &self.a_sts)
        } else {
            (&self.b_tree, &self.b_sts)
        };
        let (_, proof) = tree.prove(&int(i as i64)).unwrap();
        Opening {
            pod_index: f(pod as u64),
            st_index: f(i as u64),
            proof,
            raw_pred: pred_fields(&sts[i].0),
            raw_args: sts[i].1,
        }
    }
    /// Pods [A, B], the two input rows open A[0] and B[2], nothing public.
    fn base(&self) -> Wit {
        Wit {
            vds_root: self.vd_tree.root(),
            input_pods: vec![self.pod_a(), self.pod_b()],
            extend_pod0: false,
            openings: vec![self.open(0, 0), self.open(1, 2)],
            rows: vec![],
            is_pub: vec![],
            pub_insert_idx: None,
            sts_mt_proofs: vec![],
            merkle_medium: vec![],
        }
    }
    /// Runs `w` with the transitions that insert `published` in order, and checks that the pod
    /// outputs exactly that tree.
    fn run_expect_root(&self, w: &Wit, published: &[RawSt]) {
        let mut w = w.clone();
        let hashes: Vec<Hash> = published.iter().map(|st| st.hash()).collect();
        let (root, proofs) = sts_tree(&hashes);
        w.sts_mt_proofs = proofs;
        let pis = self.h.run(&w).expect("accepted");
        assert_eq!(&pis[..4], &root.0, "published statements root");
        assert_eq!(&pis[4..8], &w.vds_root.0);
        assert_eq!(pis[8], F::ONE);
    }
}

fn st_a(fx: &Fixture, i: usize) -> RawSt {
    RawSt::new(&fx.a_sts[i].0, &fx.a_sts[i].1)
}

#[test]
fn evidence_open_input_statement() {
    let fx = fixture();
    let h = &fx.h;
    let lit = |x: i64| RawArg::lit(int(x));
    let intro_b = |a: &[RawArg]| RawSt::new(&intro_pred(VD_INTRO), a);

    // Control: A[0] = Equal(1, 1) and B[2] = Intro(blank)(3, 4), both public. The intro row is
    // published under Intro(VD_INTRO).
    let mut w = fx.base();
    w.is_pub = vec![true, true];
    fx.run_expect_root(&w, &[st_a(&fx, 0), intro_b(&[lit(3), lit(4)])]);

    // An intro pod commits to the *native* `Equal(1, 2)`. The row it yields is
    // `Intro(VD_INTRO)(1, 2)`: that is what gets published, ...
    let mut w = fx.base();
    w.openings[1] = fx.open(1, 0);
    w.is_pub = vec![false, true];
    fx.run_expect_root(&w, &[intro_b(&[lit(1), lit(2)])]);
    // ... the root that holds `Equal(1, 2)` can't be output, ...
    let equal_1_2 = RawSt::native(NP::Equal, &[lit(1), lit(2)]);
    let (false_root, false_proofs) = sts_tree(&[equal_1_2.hash()]);
    w.sts_mt_proofs = false_proofs;
    assert!(h.run(&w).is_err());
    // ... and no operation takes the row for an `Equal`: row 2 is the intro row.
    for (st, op) in [
        (
            RawSt::native(NP::Equal, &[lit(1), lit(2)]),
            RawOp::native(NO::TransitiveEqualFromStatements, &[2, 2], 0),
        ),
        (
            RawSt::native(NP::Equal, &[lit(1), lit(2)]),
            RawOp::native(NO::ReplaceValueWithEntry, &[0, 0, 0, 0, 0, 2], 0),
        ),
        (
            RawSt::native(NP::NotEqual, &[lit(1), lit(2)]),
            RawOp::native(NO::LtToNotEqual, &[2], 0),
        ),
    ] {
        let mut w2 = fx.base();
        w2.openings[1] = fx.open(1, 0);
        w2.rows = vec![(st, op)];
        assert!(h.run(&w2).is_err(), "{op:?}");
    }
    // Control for the loop above: the copy with the intro predicate is fine.
    let mut w2 = fx.base();
    w2.openings[1] = fx.open(1, 0);
    w2.rows = vec![(
        intro_b(&[lit(1), lit(2)]),
        RawOp::native(NO::ReplaceValueWithEntry, &[0, 0, 0, 0, 0, 2], 0),
    )];
    h.run(&w2)
        .expect("copying the intro row keeps its predicate");
    let _ = false_root;

    // Known (f07), now fixed: an intro pod's `None` statement with args is rejected (the args
    // of a `None` statement must be `None`). It used to be imported with its args.
    let mut w = fx.base();
    w.openings[1] = fx.open(1, 1);
    w.is_pub = vec![false, true];
    let (_, proofs) = sts_tree(&[RawSt::native(NP::None, &[lit(7), lit(8)]).hash()]);
    w.sts_mt_proofs = proofs;
    assert!(
        fx.h.run(&w).is_err(),
        "an intro pod's None statement with args is rejected"
    );

    // A main pod's statement is imported bit-identical, whatever it is: the circuit relies on
    // the vd set here. (A[2] is `Equal(1, 2)`; no real main pod could hold it.)
    let mut w = fx.base();
    w.openings[0] = fx.open(0, 2);
    w.is_pub = vec![true];
    fx.run_expect_root(&w, &[st_a(&fx, 2)]);
    // Changing any single field element of the opened statement breaks the opening.
    let mut rejected = 0;
    for i in 0..48 {
        let mut w = fx.base();
        if i < 8 {
            w.openings[0].raw_pred[i] += F::ONE;
        } else {
            w.openings[0].raw_args[(i - 8) / 8].0[(i - 8) % 8] += F::ONE;
        }
        assert!(!h.witness_generates(&h.witness(&w)), "element {i}");
        rejected += 1;
    }
    assert_eq!(rejected, 48);

    // The pod index, the key and the proof are bound.
    let mut w = fx.base();
    w.openings[1].pod_index = f(0); // B's statement against A's root
    assert!(h.run(&w).is_err());
    let mut w = fx.base();
    w.openings[0].st_index = f(1); // A[0] at key 1
    assert!(h.run(&w).is_err());
    let mut w = fx.base();
    w.openings[0].proof = fx.open(0, 1).proof;
    assert!(h.run(&w).is_err());
    // Taking B's `Equal(1, 2)` as if B were a main pod: the row would be `Equal(1, 2)` itself.
    // `is_main = 1` needs the vd hash in the vd set, and `is_main` must be a bit.
    for (is_main, vd, ok) in [
        (1, VD_INTRO, false),
        (2, VD_INTRO, false),
        (1, VD_MAIN, true),
    ] {
        let mut w = fx.base();
        w.input_pods[1] = fx.pod(fx.b_tree.root(), is_main, vd);
        w.openings[1] = fx.open(1, 0);
        assert_eq!(h.run(&w).is_ok(), ok, "is_main = {is_main}, vd = {vd}");
    }
    // An input pod proved against another vd set is rejected, intro or not.
    for pod in 0..2 {
        let mut w = fx.base();
        w.input_pods[pod].vds_root = Hash([f(1), f(1), f(1), f(1)]);
        assert!(h.run(&w).is_err());
    }
}

#[test]
fn evidence_public_root() {
    let fx = fixture();
    let h = &fx.h;
    let lit = |x: i64| RawArg::lit(int(x));
    let eq = |a: i64, b: i64| RawSt::native(NP::Equal, &[lit(a), lit(b)]);
    let eq_op = RawOp::native(NO::EqualFromEntries, &[], 0);
    let h_true = eq(5, 5).hash();
    let h_false = eq(1, 2).hash();

    // Control: a local row and an input row, published in table order (input rows first).
    let mut w = fx.base();
    w.rows = vec![(eq(5, 5), eq_op)];
    w.is_pub = vec![true, false, true];
    fx.run_expect_root(&w, &[st_a(&fx, 0), eq(5, 5)]);

    // A public row whose transition inserts another value (the hash of a false statement).
    let mut w = fx.base();
    w.rows = vec![(eq(5, 5), eq_op)];
    w.is_pub = vec![false, false, true];
    w.sts_mt_proofs = sts_tree(&[h_false]).1;
    assert!(h.run(&w).is_err());

    // A valid transition that no public row consumes changes nothing: the root stays empty.
    let mut w = fx.base();
    w.rows = vec![(eq(5, 5), eq_op)];
    w.sts_mt_proofs = sts_tree(&[h_false]).1;
    let pis = h.run(&w).unwrap();
    assert_eq!(&pis[..4], &EMPTY_HASH.0);

    // The transitions must chain: entry 1 (old root = {h_a0}) can't be used first, and one
    // entry can't be used twice.
    let mut w = fx.base();
    w.rows = vec![(eq(5, 5), eq_op)];
    w.is_pub = vec![true, false, true];
    w.sts_mt_proofs = sts_tree(&[st_a(&fx, 0).hash(), h_true]).1;
    let z = F::ZERO;
    for idxs in [
        [1, 0, 0, 0, 0, 0],
        [0, 0, 0, 0, 0, 0],
        [0, 0, 2, 0, 0, 0],
        [0, 0, 3, 0, 0, 0],
    ] {
        let mut w = w.clone();
        w.pub_insert_idx = Some(idxs.iter().map(|i| f(*i)).collect());
        assert!(h.run(&w).is_err(), "{idxs:?}");
    }
    // Control: explicit honest indices.
    w.pub_insert_idx = Some(vec![z, z, F::ONE, z, z, z]);
    h.run(&w).unwrap();
    // The flag is a bit: a non-boolean flag is rejected.
    let mut pw = h.witness(&w);
    let flag = h.targets("statements_is_pub/2")[0];
    pw.target_values.insert(flag, f(2));
    assert!(h.run_pw(pw).is_err());

    // `Update` and `Delete` transitions are accepted (the circuit doesn't force `Insert`), but
    // they can only replace a published hash by this row's hash, or drop this row's hash.
    let mut w = fx.base();
    w.rows = vec![(eq(5, 5), eq_op)];
    w.is_pub = vec![true, false, true];
    let mut t = MerkleTree::new(&Default::default());
    let p0 = t
        .insert(&int(0), &RawValue::from(st_a(&fx, 0).hash()))
        .unwrap();
    let p1 = t.update(&int(0), &RawValue::from(h_true)).unwrap();
    w.sts_mt_proofs = vec![p0.clone(), p1];
    let pis = h.run(&w).unwrap();
    assert_eq!(&pis[..4], &sts_tree(&[h_true]).0 .0);
    // ... updating to a hash that isn't the row's is rejected.
    let mut t = MerkleTree::new(&Default::default());
    t.insert(&int(0), &RawValue::from(st_a(&fx, 0).hash()))
        .unwrap();
    let p1_bad = t.update(&int(0), &RawValue::from(h_false)).unwrap();
    w.sts_mt_proofs = vec![p0.clone(), p1_bad];
    assert!(h.run(&w).is_err());
    // Delete: inherit A's root {A0, A1, A2}, open A[1] and "publish" it with a delete of key 1.
    let mut w = fx.base();
    w.extend_pod0 = true;
    w.openings[0] = fx.open(0, 1);
    w.is_pub = vec![true];
    let hashes: Vec<Hash> = (0..3).map(|i| st_a(&fx, i).hash()).collect();
    let mut t = tree(&hashes);
    w.sts_mt_proofs = vec![t.delete(&int(1)).unwrap()];
    let pis = h.run(&w).unwrap();
    assert_eq!(&pis[..4], &t.root().0, "a subset of A's statements");
    // ... a delete of another key (whose value isn't this row's hash) is rejected.
    let mut t = tree(&hashes);
    w.sts_mt_proofs = vec![t.delete(&int(0)).unwrap()];
    assert!(h.run(&w).is_err());

    // Inheriting pod 0's statements: only from a main pod.
    let mut w = fx.base();
    w.extend_pod0 = true;
    let pis = h.run(&w).unwrap();
    assert_eq!(&pis[..4], &fx.a_tree.root().0);
    let mut w = fx.base();
    w.input_pods = vec![fx.pod_b(), fx.pod_a()];
    w.openings = vec![fx.open(1, 0), fx.open(0, 2)];
    w.openings[0].pod_index = f(0); // B is now pod 0
    w.openings[1].pod_index = f(1);
    h.run(&w).expect("control: pods in the other order");
    w.extend_pod0 = true;
    assert!(h.run(&w).is_err(), "an intro pod's root can't be inherited");
}
