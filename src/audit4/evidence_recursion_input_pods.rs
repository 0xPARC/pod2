//! # Evidence (not a finding): adversarial matrix for the MainPod's input-pod handling
//!
//! Area: recursion boundary (`src/backends/plonky2/circuits/mainpod/mod.rs`,
//! `verify_main_pod_circuit` L1715-1924 and `build_input_statement_region_circuit` L527-574).
//!
//! The tests build the real MainPod inner circuit (`MainPodVerifyTarget::build`, the same code
//! the recursive circuit runs) with small params. The two input-proof slots are not plonky2
//! proofs but free targets (`VerifiedProofTarget`), so each test plays a malicious prover who
//! already owns an accepted input proof with the public inputs and verifier-data hash of its
//! choice. That is exactly what an intro pod gives an attacker: an arbitrary circuit with
//! arbitrary public inputs. What the tests check is what the MainPod then lets through.
//!
//! Every test passes while the property holds:
//!
//! - **Introduction pods** ("An introduction pod can't add non-introduction statements to a
//!   MainPod except for the None statement"): a statement opened from an `is_main = 0` pod
//!   always enters the table as `Intro(vd_hash)(args)`, whatever predicate the intro pod
//!   committed to; publishing the raw statement is rejected.
//! - **`is_main` / vd set**: `is_main` must be 0 or 1; `is_main = 1` needs the verifier-data
//!   hash to be in the vd set; every input pod (intro pods included) must carry this pod's
//!   `vds_root`.
//! - **OpenInputStatement** ("st iff proof is a witness that pod outputs st"): the opening is
//!   tied to the root, verifier data and `is_main` of the *same* input slot; the slot index
//!   can't leave the table; the statement index is bound by the Merkle proof.
//! - **Public statements root**: it can start from pod 0's root only if pod 0 is a main pod;
//!   every later change is a Merkle transition whose value is the hash of a table row, so the
//!   root only ever holds inherited or verified statement hashes (insert, update and delete
//!   are all sound here: delete can only remove).
//! - Selector booleans (`extend_pod0_pub_statements`, `statements_is_pub`) reject non-boolean
//!   witnesses.
//!
//! One case documents known behaviour: `None(args…)` from an intro pod is accepted
//! (known: f07).
//!
//! ```text
//! cargo test --release --features mock --lib audit4::evidence_recursion_input_pods -- --test-threads=2
//! ```

use std::{
    collections::HashMap,
    panic::{catch_unwind, AssertUnwindSafe},
};

use plonky2::{
    field::types::Field,
    hash::hash_types::HashOut,
    iop::{
        target::{BoolTarget, Target},
        witness::{PartialWitness, WitnessWrite},
    },
    plonk::{
        circuit_builder::CircuitBuilder,
        circuit_data::{CircuitConfig, CircuitData},
    },
};

use crate::{
    backends::plonky2::{
        basetypes::{VDSet, C, D},
        circuits::{
            common::StatementTarget,
            mainpod::{AuxTableInput, MainPodVerifyInput, MainPodVerifyTarget, NUM_PUBLIC_INPUTS},
        },
        mainpod::{self, MerkleProofs, MerkleTransitionProofs, Operation, OperationAux},
        primitives::merkletree::{MerkleProof, MerkleTreeStateTransitionProof},
        recursion::{InnerCircuit, VerifiedProofTarget},
    },
    middleware::{
        containers::Array, hash_fields, Hash, InputPodOpenStatement, IntroPredicateRef,
        NativeOperation, NativePredicate, OperationType, Params, ParamsContainers,
        ParamsMerkleProofs, Predicate, RawValue, Statement, ToFields, Value, ValueRef, EMPTY_HASH,
        F,
    },
};

const NUM_PODS: usize = 2;
const NUM_OPENS: usize = 2;

/// The only verifier-data hash in the vd set: stands for "the MainPod circuit".
fn vd_main() -> Hash {
    Hash::from(RawValue::from(1111))
}

/// A verifier-data hash that is not in the vd set: stands for an attacker's intro circuit.
fn vd_intro() -> Hash {
    Hash::from(RawValue::from(2222))
}

fn vd_set() -> VDSet {
    serde_json::from_value(serde_json::json!({ "vds_hashes": [vd_main()] })).expect("vd set")
}

fn equal(a: i64, b: i64) -> Statement {
    Statement::Equal(ValueRef::Literal(a.into()), ValueRef::Literal(b.into()))
}

/// What `normalize_statement_circuit` must turn `equal(a, b)` into when it comes from an intro
/// pod with verifier-data hash `vd`.
fn intro(vd: Hash, a: i64, b: i64) -> Statement {
    Statement::Intro(
        IntroPredicateRef {
            name: "x".to_string(),
            args_len: 2,
            verifier_data_hash: vd,
        },
        vec![a.into(), b.into()],
    )
}

fn tree(hashes: &[Hash]) -> Array {
    Array::new(hashes.iter().map(|h| Value::from(*h)).collect())
}

fn root_of(hashes: &[Hash]) -> Hash {
    tree(hashes).commitment()
}

/// Transition proofs for inserting `hashes` at indices `start..` into `tree`.
fn inserts(tree: &mut Array, start: usize, hashes: &[Hash]) -> Vec<MerkleTreeStateTransitionProof> {
    hashes
        .iter()
        .enumerate()
        .map(|(i, h)| tree.insert(start + i, Value::from(*h)).expect("insert"))
        .collect()
}

#[derive(Clone)]
struct Pod {
    is_main: u64,
    vd_hash: Hash,
    sts_root: Hash,
    vds_root: Hash,
}

impl Pod {
    fn main(sts_root: Hash) -> Self {
        Self {
            is_main: 1,
            vd_hash: vd_main(),
            sts_root,
            vds_root: vd_set().root(),
        }
    }
    fn intro(sts_root: Hash) -> Self {
        Self {
            is_main: 0,
            vd_hash: vd_intro(),
            sts_root,
            vds_root: vd_set().root(),
        }
    }
}

#[derive(Clone)]
struct Open {
    pod_index: usize,
    st_index: usize,
    proof: MerkleProof,
    raw: Statement,
}

impl Open {
    /// Open statement `st_index` of `tree`, claiming it is `raw` and belongs to input slot
    /// `pod_index`.
    fn new(pod_index: usize, tree: &Array, st_index: usize, raw: Statement) -> Self {
        let (_, proof) = tree.prove(st_index).expect("prove");
        Self {
            pod_index,
            st_index,
            proof,
            raw,
        }
    }
}

struct Scenario {
    pods: [Pod; NUM_PODS],
    opens: [Open; NUM_OPENS],
    extend: bool,
    is_pub: [bool; NUM_OPENS],
    sts_mt_proofs: Vec<MerkleTreeStateTransitionProof>,
}

struct Harness {
    params: Params,
    data: CircuitData<F, C, D>,
    main: MainPodVerifyTarget,
    /// `main` as JSON, to reach targets that `set_targets` doesn't let a caller choose.
    targets: serde_json::Value,
    verified: Vec<VerifiedProofTarget>,
}

type Tweak<'a> = &'a dyn Fn(&Harness, &mut PartialWitness<F>);

impl Harness {
    fn new() -> Self {
        let no_proofs = ParamsMerkleProofs {
            max_small: 0,
            max_medium: 0,
        };
        let params = Params {
            max_input_pods: NUM_PODS,
            max_statements: 1,
            max_public_statements: 2,
            max_open_input_statement_ops: NUM_OPENS,
            max_custom_predicates: 0,
            max_custom_predicate_verification_ops: 0,
            max_public_key_ops: 0,
            max_signed_by_ops: 0,
            containers: ParamsContainers {
                state_ops: no_proofs.clone(),
                transition_ops: no_proofs,
                ..Default::default()
            },
            ..Default::default()
        };
        let mut builder = CircuitBuilder::<F, D>::new(CircuitConfig::standard_recursion_config());
        let verified: Vec<VerifiedProofTarget> = (0..NUM_PODS)
            .map(|_| VerifiedProofTarget {
                public_inputs: builder.add_virtual_targets(NUM_PUBLIC_INPUTS),
                verifier_data_hash: builder.add_virtual_hash(),
            })
            .collect();
        // The inner circuit of the recursive MainPod, including its 9 public inputs.
        let main = <MainPodVerifyTarget as InnerCircuit>::build(&mut builder, &params, &verified)
            .expect("build");
        let targets = serde_json::to_value(&main).expect("targets as json");
        let data = builder.build::<C>();
        assert_eq!(data.common.num_public_inputs, NUM_PUBLIC_INPUTS);
        Self {
            params,
            data,
            main,
            targets,
            verified,
        }
    }

    fn raw_statement_target(&self, row: usize) -> StatementTarget {
        serde_json::from_value(self.targets["open_input_statements"][row]["raw_statement"].clone())
            .expect("raw statement target")
    }

    fn pod_index_target(&self, row: usize) -> Target {
        serde_json::from_value(
            self.targets["open_input_statements"][row]["input_pod_table_index"].clone(),
        )
        .expect("pod index target")
    }

    fn extend_target(&self) -> BoolTarget {
        serde_json::from_value(self.targets["extend_pod0_pub_statements"].clone())
            .expect("extend target")
    }

    fn is_pub_target(&self, row: usize) -> BoolTarget {
        serde_json::from_value(self.targets["statements_is_pub"][row].clone())
            .expect("is_pub target")
    }

    /// Returns the public statements root the circuit outputs, or an error if no proof can be
    /// made (or the proof doesn't verify).
    fn run_tweaked(&self, scn: &Scenario, tweak: Tweak) -> Result<Hash, String> {
        let vd_set = vd_set();
        let n_rows = 1 + NUM_OPENS + self.params.max_statements;
        let mut statements_is_pub = vec![false; n_rows];
        statements_is_pub[1..1 + NUM_OPENS].copy_from_slice(&scn.is_pub);
        let input = MainPodVerifyInput {
            vd_mt_proofs: vec![vd_set.get_vds_proof_0(); NUM_PODS],
            vds_set: vd_set.clone(),
            extend_pod0_pub_statements: scn.extend,
            statements_is_pub,
            sts_mt_proofs: scn.sts_mt_proofs.clone(),
            statements: vec![mainpod::Statement::none(); n_rows],
            operations: vec![Operation(
                OperationType::Native(NativeOperation::None),
                vec![],
                OperationAux::None,
            )],
            custom_predicates_with_mpt_proofs: Vec::new(),
            open_input_statements: scn
                .opens
                .iter()
                .map(|o| InputPodOpenStatement {
                    pod_index: o.pod_index,
                    vd_hash: EMPTY_HASH,
                    sts_root: EMPTY_HASH,
                    st_index: o.st_index,
                    proof: o.proof.clone(),
                    raw_statement: o.raw.clone(),
                })
                .collect(),
            pad_open_input_statement: None,
            aux_table_input: AuxTableInput {
                merkle_proofs: MerkleProofs::default(),
                merkle_transition_proofs: MerkleTransitionProofs::default(),
                public_key_sks: Vec::new(),
                signed_bys: Vec::new(),
                custom_predicate_verifications: Vec::new(),
            },
        };
        let mut pw = PartialWitness::<F>::new();
        self.main
            .set_targets(&mut pw, &input)
            .map_err(|e| format!("set_targets: {e}"))?;
        // The "verified proofs": public inputs [sts_root, vds_root, is_main] and the hash of
        // the verifier data the proof was checked against.
        for (verified, pod) in self.verified.iter().zip(&scn.pods) {
            let public_inputs = pod
                .sts_root
                .0
                .into_iter()
                .chain(pod.vds_root.0)
                .chain([F::from_canonical_u64(pod.is_main)]);
            for (target, value) in verified.public_inputs.iter().zip(public_inputs) {
                pw.set_target(*target, value).unwrap();
            }
            pw.set_hash_target(verified.verifier_data_hash, HashOut::from(pod.vd_hash))
                .unwrap();
        }
        tweak(self, &mut pw);

        // An unsatisfiable witness shows up as a generator error, a generator panic or a proof
        // that doesn't verify: all three mean "rejected".
        let proof = catch_unwind(AssertUnwindSafe(|| self.data.prove(pw)))
            .map_err(|_| "prover panicked".to_string())?
            .map_err(|e| format!("prove: {e}"))?;
        self.data
            .verify(proof.clone())
            .map_err(|e| format!("verify: {e}"))?;

        let pis = &proof.public_inputs;
        assert_eq!(pis.len(), NUM_PUBLIC_INPUTS);
        assert_eq!(&pis[4..8], &vd_set.root().0, "vds_root public input");
        assert_eq!(pis[8], F::ONE, "is_main public input");
        Ok(Hash([pis[0], pis[1], pis[2], pis[3]]))
    }

    fn run(&self, scn: &Scenario) -> Result<Hash, String> {
        self.run_tweaked(scn, &|_, _| {})
    }
}

/// Both rows open statement 0 of `tree` from slot `pod_index`, claiming it is `raw`.
fn open_twice(pod_index: usize, tree: &Array, raw: &Statement) -> [Open; NUM_OPENS] {
    let open = Open::new(pod_index, tree, 0, raw.clone());
    [open.clone(), open]
}

/// An intro pod commits to the native statement `Equal(1, 2)`. The MainPod relabels it to
/// `Intro(vd_hash)(1, 2)`; the raw statement can't be published.
#[test]
fn intro_pod_statement_is_always_relabelled() {
    let h = Harness::new();
    let raw = equal(1, 2);
    let relabelled = intro(vd_intro(), 1, 2);
    let intro_tree = tree(&[raw.hash()]);
    let pods = [
        Pod::intro(intro_tree.commitment()),
        Pod::intro(intro_tree.commitment()),
    ];
    let scn = |published: &Statement| Scenario {
        pods: pods.clone(),
        opens: open_twice(0, &intro_tree, &raw),
        extend: false,
        is_pub: [true, false],
        sts_mt_proofs: inserts(&mut tree(&[]), 0, &[published.hash()]),
    };

    // The relabelled statement is what the table row holds.
    assert_eq!(h.run(&scn(&relabelled)), Ok(root_of(&[relabelled.hash()])));
    // Attack: publish the native statement the intro pod committed to.
    assert!(h.run(&scn(&raw)).is_err());
    // Attack: publish it under another circuit's label (e.g. a trusted intro circuit, or the
    // MainPod's own verifier data).
    assert!(h.run(&scn(&intro(vd_main(), 1, 2))).is_err());

    // The same goes for a raw statement that already claims to be an intro statement of
    // another circuit, and for a custom-predicate-shaped one: the committed predicate is
    // ignored, only the args survive.
    for raw in [intro(vd_main(), 1, 2), intro(EMPTY_HASH, 1, 2)] {
        let intro_tree = tree(&[raw.hash()]);
        let pods = [
            Pod::intro(intro_tree.commitment()),
            Pod::intro(intro_tree.commitment()),
        ];
        let scn = |published: &Statement| Scenario {
            pods: pods.clone(),
            opens: open_twice(0, &intro_tree, &raw),
            extend: false,
            is_pub: [true, false],
            sts_mt_proofs: inserts(&mut tree(&[]), 0, &[published.hash()]),
        };
        assert_eq!(h.run(&scn(&relabelled)), Ok(root_of(&[relabelled.hash()])));
        if raw.hash() != relabelled.hash() {
            assert!(h.run(&scn(&raw)).is_err());
        }
    }
}

/// `is_main` decides everything, and it is tied to the vd set.
#[test]
fn is_main_needs_vd_set_membership_and_is_boolean() {
    let h = Harness::new();
    let raw = equal(1, 2);
    let pod_tree = tree(&[raw.hash()]);
    let scn = |pod0: Pod, published: &Statement| Scenario {
        pods: [pod0, Pod::intro(pod_tree.commitment())],
        opens: open_twice(0, &pod_tree, &raw),
        extend: false,
        is_pub: [true, false],
        sts_mt_proofs: inserts(&mut tree(&[]), 0, &[published.hash()]),
    };
    let main = Pod::main(pod_tree.commitment());

    // Baseline: a main pod (vd hash in the vd set) passes its statements through unchanged.
    assert_eq!(h.run(&scn(main.clone(), &raw)), Ok(root_of(&[raw.hash()])));

    // Attack: an arbitrary circuit claims is_main = 1.
    let fake_main = Pod {
        vd_hash: vd_intro(),
        ..main.clone()
    };
    assert!(h.run(&scn(fake_main.clone(), &raw)).is_err());
    assert!(h.run(&scn(fake_main, &intro(vd_intro(), 1, 2))).is_err());

    // Attack: non-boolean is_main (so that `not(is_main)` isn't 1 either).
    for is_main in [2, 3, F::NEG_ONE.0, F::NEG_ONE.0.div_ceil(2)] {
        for vd_hash in [vd_main(), vd_intro()] {
            let pod = Pod {
                is_main,
                vd_hash,
                ..main.clone()
            };
            for published in [&raw, &intro(vd_hash, 1, 2)] {
                assert!(h.run(&scn(pod.clone(), published)).is_err());
            }
        }
    }

    // is_main = 0 always means "relabel", even for a verifier data that is in the vd set.
    let demoted = Pod {
        is_main: 0,
        ..main.clone()
    };
    assert!(h.run(&scn(demoted.clone(), &raw)).is_err());
    let relabelled = intro(vd_main(), 1, 2);
    assert_eq!(
        h.run(&scn(demoted, &relabelled)),
        Ok(root_of(&[relabelled.hash()]))
    );
}

/// Every input pod must carry this pod's `vds_root`, whether or not anything is opened from
/// it and whether it is a main or an intro pod.
#[test]
fn every_input_pod_must_use_this_pods_vds_root() {
    let h = Harness::new();
    let raw = equal(1, 2);
    let pod_tree = tree(&[raw.hash()]);
    let other_vds_root = root_of(&[vd_intro()]);
    let scn = |pods: [Pod; NUM_PODS]| Scenario {
        pods,
        opens: open_twice(0, &pod_tree, &raw),
        extend: false,
        is_pub: [false, false],
        sts_mt_proofs: vec![],
    };
    let main = Pod::main(pod_tree.commitment());
    let intro_pod = Pod::intro(pod_tree.commitment());
    assert_eq!(
        h.run(&scn([main.clone(), intro_pod.clone()])),
        Ok(EMPTY_HASH)
    );

    for (slot, base) in [(0, &main), (1, &intro_pod), (0, &intro_pod), (1, &main)] {
        let mut pods = [main.clone(), intro_pod.clone()];
        pods[slot] = Pod {
            vds_root: other_vds_root,
            ..base.clone()
        };
        assert!(h.run(&scn(pods)).is_err(), "slot {slot}");
    }
}

/// An opening is tied to one input slot: its root, its verifier data and its `is_main`.
#[test]
fn opening_is_bound_to_one_input_slot() {
    let h = Harness::new();
    let honest = equal(3, 3);
    let forged = equal(1, 2);
    let main_tree = tree(&[honest.hash()]);
    let intro_tree = tree(&[forged.hash()]);
    let pods = [
        Pod::main(main_tree.commitment()),
        Pod::intro(intro_tree.commitment()),
    ];
    let scn = |pod_index: usize, published: &Statement| Scenario {
        pods: pods.clone(),
        opens: [
            Open::new(pod_index, &intro_tree, 0, forged.clone()),
            Open::new(0, &main_tree, 0, honest.clone()),
        ],
        extend: false,
        is_pub: [true, false],
        sts_mt_proofs: inserts(&mut tree(&[]), 0, &[published.hash()]),
    };
    let relabelled = intro(vd_intro(), 1, 2);

    // Honest use of slot 1 (the intro pod).
    assert_eq!(
        h.run(&scn(1, &relabelled)),
        Ok(root_of(&[relabelled.hash()]))
    );
    // Attack: open the intro pod's tree but claim the statement comes from slot 0 (main).
    assert!(h.run(&scn(0, &forged)).is_err());
    assert!(h.run(&scn(0, &relabelled)).is_err());
    // Attack: slot indices outside the table. (Here the witness generator of plonky2's
    // `RandomAccessGate` gives up; the constraint behind it is the gate's bit decomposition of
    // the index, which for a 2-entry table only allows 0 and 1.)
    for pod_index in [2u64, 3, 4, 1 << 32, F::NEG_ONE.0] {
        for published in [&forged, &relabelled] {
            let res = h.run_tweaked(&scn(1, published), &|h, pw| {
                pw.target_values
                    .insert(h.pod_index_target(0), F::from_canonical_u64(pod_index));
            });
            assert!(res.is_err(), "pod_index {pod_index}");
        }
    }
}

/// The statement index is bound by the Merkle proof, and it isn't limited to small arrays.
#[test]
fn opening_index_is_bound() {
    let h = Harness::new();
    let st_a = equal(7, 7);
    let st_b = equal(8, 8);
    let sparse = Array::from_sparse(HashMap::from([
        (5usize, Value::from(st_a.hash())),
        (700usize, Value::from(st_b.hash())),
    ]))
    .expect("sparse array");
    let pods = [
        Pod::main(sparse.commitment()),
        Pod::main(sparse.commitment()),
    ];
    let scn = |open: Open, published: &Statement| Scenario {
        pods: pods.clone(),
        opens: [open, Open::new(0, &sparse, 5, st_a.clone())],
        extend: false,
        is_pub: [true, false],
        sts_mt_proofs: inserts(&mut tree(&[]), 0, &[published.hash()]),
    };
    assert_eq!(
        h.run(&scn(Open::new(1, &sparse, 700, st_b.clone()), &st_b)),
        Ok(root_of(&[st_b.hash()]))
    );
    // Wrong statement for the index, and wrong index for the proof.
    assert!(h
        .run(&scn(Open::new(1, &sparse, 700, st_a.clone()), &st_a))
        .is_err());
    let mut wrong_index = Open::new(1, &sparse, 700, st_b.clone());
    wrong_index.st_index = 5;
    assert!(h.run(&scn(wrong_index, &st_b)).is_err());
}

/// The root can start from pod 0's root only if pod 0 is a main pod.
#[test]
fn inherited_root_needs_a_main_pod() {
    let h = Harness::new();
    let st = equal(1, 2);
    let pod_tree = tree(&[st.hash()]);
    let scn = |pod0: Pod, extend: bool| Scenario {
        pods: [pod0, Pod::intro(pod_tree.commitment())],
        opens: open_twice(0, &pod_tree, &st),
        extend,
        is_pub: [false, false],
        sts_mt_proofs: vec![],
    };
    let main = Pod::main(pod_tree.commitment());
    let intro_pod = Pod::intro(pod_tree.commitment());

    assert_eq!(h.run(&scn(main.clone(), true)), Ok(pod_tree.commitment()));
    assert_eq!(h.run(&scn(main.clone(), false)), Ok(EMPTY_HASH));
    assert_eq!(h.run(&scn(intro_pod.clone(), false)), Ok(EMPTY_HASH));
    // Attack: inherit an intro pod's (arbitrary) root.
    assert!(h.run(&scn(intro_pod.clone(), true)).is_err());
    // Attack: inherit from a pod that only claims is_main = 1.
    let fake_main = Pod {
        vd_hash: vd_intro(),
        ..main.clone()
    };
    assert!(h.run(&scn(fake_main, true)).is_err());
    // Attack: a non-boolean selector, which would output a mix of the two roots.
    for (pod0, selector) in [(&main, 2u64), (&main, F::NEG_ONE.0), (&intro_pod, 2)] {
        let res = h.run_tweaked(&scn(pod0.clone(), true), &|h, pw| {
            pw.target_values
                .insert(h.extend_target().target, F::from_canonical_u64(selector));
        });
        assert!(res.is_err());
    }
}

/// After the start, the root only changes through transitions whose value is the hash of a
/// table row. Insert and update add a verified hash; delete can only remove one.
#[test]
fn public_root_only_gets_verified_statement_hashes() {
    let h = Harness::new();
    let inherited = equal(1, 1);
    let raw = equal(5, 6);
    let relabelled = intro(vd_intro(), 5, 6);
    let main_tree = tree(&[inherited.hash()]);
    let intro_tree = tree(&[raw.hash()]);
    let pods = [
        Pod::main(main_tree.commitment()),
        Pod::intro(intro_tree.commitment()),
    ];
    // Row 1 (slot 0): Equal(1, 1) from the main pod. Row 2 (slot 1): Intro(vd)(5, 6).
    let opens = [
        Open::new(0, &main_tree, 0, inherited.clone()),
        Open::new(1, &intro_tree, 0, raw.clone()),
    ];
    let scn = |is_pub: [bool; NUM_OPENS], sts_mt_proofs| Scenario {
        pods: pods.clone(),
        opens: opens.clone(),
        extend: true,
        is_pub,
        sts_mt_proofs,
    };

    // Insert: the inherited root grows by the row-2 statement.
    let mut t = main_tree.clone();
    let proofs = inserts(&mut t, 1, &[relabelled.hash()]);
    assert_eq!(
        h.run(&scn([false, true], proofs)),
        Ok(root_of(&[inherited.hash(), relabelled.hash()]))
    );
    // Attack: insert a hash that is no row's hash (the intro pod's raw statement, or a
    // statement nobody proved).
    for forged in [raw.clone(), equal(1, 2)] {
        let mut t = main_tree.clone();
        let proofs = inserts(&mut t, 1, &[forged.hash()]);
        assert!(h.run(&scn([false, true], proofs.clone())).is_err());
        assert!(h.run(&scn([true, false], proofs)).is_err());
    }

    // Update: slot 0 of the inherited tree is replaced by the row-2 statement.
    let mut t = main_tree.clone();
    let update = t
        .update(0, &Value::from(relabelled.hash()))
        .expect("update");
    assert_eq!(
        h.run(&scn([false, true], vec![update.clone()])),
        Ok(root_of(&[relabelled.hash()]))
    );
    // ...but only by a row's hash.
    let mut t = main_tree.clone();
    let forged_update = t.update(0, &Value::from(raw.hash())).expect("update");
    assert!(h.run(&scn([false, true], vec![forged_update])).is_err());
    // ...and only for the row that is being published.
    assert!(h.run(&scn([true, false], vec![update])).is_err());

    // Delete: "publishing" row 1 with a delete proof removes its hash: a subset, still sound.
    let mut t = main_tree.clone();
    let delete = t.delete(0).expect("delete");
    assert_eq!(
        h.run(&scn([true, false], vec![delete.clone()])),
        Ok(EMPTY_HASH)
    );
    // A delete can't be used with another row's hash.
    assert!(h.run(&scn([false, true], vec![delete])).is_err());

    // A non-boolean `is_pub` is rejected.
    let mut t = main_tree.clone();
    let proofs = inserts(&mut t, 1, &[relabelled.hash()]);
    let res = h.run_tweaked(&scn([false, true], proofs), &|h, pw| {
        pw.target_values
            .insert(h.is_pub_target(1).target, F::from_canonical_u64(2));
    });
    assert!(res.is_err());
}

/// `None` is the one statement an intro pod can add as is (allowed by the spec). With args
/// it is accepted too, which is known: f07.
#[test]
#[should_panic(expected = "known: f07")]
fn intro_pod_none_statement_passes() {
    let h = Harness::new();

    // None(): allowed by the spec.
    let none = Statement::None;
    let intro_tree = tree(&[none.hash()]);
    let pods = [
        Pod::intro(intro_tree.commitment()),
        Pod::intro(intro_tree.commitment()),
    ];
    let scn = Scenario {
        pods,
        opens: open_twice(0, &intro_tree, &none),
        extend: false,
        is_pub: [true, false],
        sts_mt_proofs: inserts(&mut tree(&[]), 0, &[none.hash()]),
    };
    assert_eq!(h.run(&scn), Ok(root_of(&[none.hash()])));

    // None(42): known, f07. The raw statement keeps its args; only the predicate is checked.
    let arg_fields = crate::middleware::StatementArg::Literal(Value::from(42)).to_fields();
    let mut fields = Predicate::Native(NativePredicate::None).hash().to_fields();
    fields.extend(arg_fields.iter().copied());
    fields.resize(mainpod::Statement::none().to_fields().len(), F::ZERO);
    let none_42_hash = hash_fields(&fields);
    assert_ne!(none_42_hash, none.hash());
    let intro_tree = tree(&[none_42_hash]);
    let pods = [
        Pod::intro(intro_tree.commitment()),
        Pod::intro(intro_tree.commitment()),
    ];
    let scn = Scenario {
        pods,
        opens: open_twice(0, &intro_tree, &none),
        extend: false,
        is_pub: [true, false],
        sts_mt_proofs: inserts(&mut tree(&[]), 0, &[none_42_hash]),
    };
    let res = h.run_tweaked(&scn, &|h, pw| {
        for row in 0..NUM_OPENS {
            let raw = h.raw_statement_target(row);
            for (target, value) in raw.args[0].elements.iter().zip(&arg_fields) {
                pw.target_values.insert(*target, *value);
            }
        }
    });
    assert_eq!(res, Ok(root_of(&[none_42_hash])), "known: f07");
}
