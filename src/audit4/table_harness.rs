//! Test harness for the `table` area of the fourth audit pass (not a finding).
//!
//! It builds the **whole MainPod inner circuit** (`MainPodVerifyTarget::build`, i.e. everything
//! except the plonky2 recursive verifier gadgets) with small `Params`, and lets a test set
//! **every witness value raw**, the way a malicious prover would:
//!
//! - the statement rows (`pred_hash` and all 5 args, field element by field element);
//! - the operations (all 6 op-type elements, the op-arg indices, the aux index);
//! - the publication flags, the `pub_insert_idx` values and the statements-tree transitions;
//! - the opened input statements (raw predicate preimage, args, key, pod index);
//! - the public inputs and vd hash of each "verified" input proof (an intro pod is an arbitrary
//!   circuit, so its public inputs are attacker-chosen; `VerifiedProofTarget` has public fields).
//!
//! No non-audit source is changed: the private targets of `MainPodVerifyTarget` are found through
//! its `Serialize` impl (the JSON holds every `Target`), and the witness is first filled honestly
//! through `InnerCircuit::set_targets` and then overwritten in `PartialWitness::target_values`.
//!
//! `Harness::run` returns the 9 public inputs when the witness satisfies the circuit (a proof is
//! generated and verified) and an error otherwise.

use std::panic::{catch_unwind, AssertUnwindSafe};

use plonky2::{
    field::types::Field,
    iop::{
        generator::generate_partial_witness,
        target::Target,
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
        circuits::mainpod::{AuxTableInput, MainPodVerifyInput, MainPodVerifyTarget},
        mainpod::{self, MerkleProofs, MerkleTransitionProofs, OperationAux, Size},
        primitives::merkletree::{
            MerkleClaimAndProof, MerkleProof, MerkleTree, MerkleTreeStateTransitionProof,
        },
        recursion::{InnerCircuit, VerifiedProofTarget},
    },
    middleware::{
        self, hash_tagged, Hash, HashDomain, InputPodOpenStatement, NativeOperation,
        NativePredicate, OperationType, Params, ParamsContainers, ParamsMerkleProofs, Predicate,
        RawValue, F, VALUE_INT_TAG,
    },
};

pub(crate) const N_ARGS: usize = 5;
pub(crate) const N_OP_ARGS: usize = 6;

pub(crate) fn f(x: u64) -> F {
    F::from_canonical_u64(x)
}

pub(crate) fn int(x: i64) -> RawValue {
    RawValue::from(x)
}

pub(crate) const RAW0: RawValue = RawValue([F::ZERO; 4]);

/// A statement argument as the circuit sees it: 8 field elements and the two kind bits
/// `(present, key)`: `None` is `(0, 0)`, a literal `(1, 0)`, an anchored key `(1, 1)`.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub(crate) struct RawArg(pub [F; 8], pub [bool; 2]);

impl RawArg {
    pub fn none() -> Self {
        Self([F::ZERO; 8], [false, false])
    }
    pub fn lit(v: RawValue) -> Self {
        let mut e = [F::ZERO; 8];
        e[..4].copy_from_slice(&v.0);
        Self(e, [true, false])
    }
    pub fn ak(root: RawValue, key: RawValue) -> Self {
        let mut e = [F::ZERO; 8];
        e[..4].copy_from_slice(&root.0);
        e[4..].copy_from_slice(&key.0);
        Self(e, [true, true])
    }
    /// Values for the argument's targets in the order [`Harness::targets`] lists them: the 8
    /// elements, then the kind bits. `targets` walks the serialized target, whose object keys
    /// `serde_json` sorts, so the kind comes as `key`, then `present`.
    pub fn fields(&self) -> Vec<F> {
        let [present, key] = self.1;
        self.0
            .iter()
            .copied()
            .chain([F::from_bool(key), F::from_bool(present)])
            .collect()
    }
    pub fn first(&self) -> RawValue {
        RawValue(self.0[..4].try_into().unwrap())
    }
    pub fn is_value(&self) -> bool {
        self.1 == [true, false]
    }
    pub fn is_none(&self) -> bool {
        *self == Self::none()
    }
}

/// A statement as the circuit sees it: the predicate hash and 5 args. Its hashed encoding has
/// 45 field elements: the predicate hash, the 40 argument elements and the packed kind bits.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub(crate) struct RawSt {
    pub pred: [F; 4],
    pub args: [RawArg; N_ARGS],
}

impl RawSt {
    pub fn new(pred: &Predicate, args: &[RawArg]) -> Self {
        Self::with_pred_hash(pred.hash(), args)
    }
    pub fn with_pred_hash(pred_hash: Hash, args: &[RawArg]) -> Self {
        assert!(args.len() <= N_ARGS);
        let mut a = [RawArg::none(); N_ARGS];
        a[..args.len()].copy_from_slice(args);
        Self {
            pred: pred_hash.0,
            args: a,
        }
    }
    pub fn native(p: NativePredicate, args: &[RawArg]) -> Self {
        Self::new(&Predicate::Native(p), args)
    }
    pub fn none() -> Self {
        Self::native(NativePredicate::None, &[])
    }
    pub fn is_native(&self, p: NativePredicate) -> bool {
        self.pred == Predicate::Native(p).hash().0
    }
    pub fn flatten(&self) -> Vec<F> {
        let kinds = self
            .args
            .iter()
            .flat_map(|a| a.1)
            .enumerate()
            .fold(0u64, |acc, (i, b)| acc | ((b as u64) << i));
        self.pred
            .into_iter()
            .chain(self.args.iter().flat_map(|a| a.0))
            .chain([F::from_canonical_u64(kinds)])
            .collect()
    }
    pub fn hash(&self) -> Hash {
        hash_tagged(HashDomain::Statement, &self.flatten())
    }
}

/// An operation as the circuit sees it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct RawOp {
    pub op_type: [F; 6],
    /// Indices into the statement table (None row, input rows, universal rows).
    pub args: [usize; N_OP_ARGS],
    /// Index into the aux table (0 is the sentinel).
    pub aux: usize,
}

impl RawOp {
    pub fn raw(prefix: u64, code: u64, args: &[usize], aux: usize) -> Self {
        assert!(args.len() <= N_OP_ARGS);
        let mut a = [0usize; N_OP_ARGS];
        a[..args.len()].copy_from_slice(args);
        Self {
            op_type: [f(prefix), f(code), F::ZERO, F::ZERO, F::ZERO, F::ZERO],
            args: a,
            aux,
        }
    }
    pub fn native(op: NativeOperation, args: &[usize], aux: usize) -> Self {
        Self::raw(1, op as u64, args, aux)
    }
}

/// What the (assumed verified) proof of an input pod exposes.
#[derive(Clone, Debug)]
pub(crate) struct InputPod {
    pub sts_root: Hash,
    pub vds_root: Hash,
    pub is_main: F,
    pub vd_hash: Hash,
    /// Existence proof in the vd tree. Only bound to `vd_hash` when `is_main == 1`.
    pub vd_mt_proof: MerkleClaimAndProof,
}

/// An `OpenInputStatement` row.
#[derive(Clone, Debug)]
pub(crate) struct Opening {
    pub pod_index: F,
    pub st_index: F,
    pub proof: MerkleProof,
    /// Preimage of the raw statement's predicate hash (8 free field elements).
    pub raw_pred: [F; 8],
    pub raw_args: [RawArg; N_ARGS],
}

/// The whole witness of the inner circuit.
#[derive(Clone, Debug)]
pub(crate) struct Wit {
    pub vds_root: Hash,
    pub input_pods: Vec<InputPod>,
    pub extend_pod0: bool,
    pub openings: Vec<Opening>,
    /// Universal rows; missing rows are `None` justified by the `None` operation.
    pub rows: Vec<(RawSt, RawOp)>,
    /// Publication flag of every input row followed by every universal row (missing = false).
    pub is_pub: Vec<bool>,
    /// Overrides the honest `pub_insert_idx` assignment (the i-th public row uses entry i).
    pub pub_insert_idx: Option<Vec<F>>,
    pub sts_mt_proofs: Vec<MerkleTreeStateTransitionProof>,
    pub merkle_medium: Vec<MerkleClaimAndProof>,
}

pub(crate) struct Harness {
    pub params: Params,
    pub data: CircuitData<F, C, D>,
    pub target: MainPodVerifyTarget,
    tj: serde_json::Value,
    pub verified: Vec<VerifiedProofTarget>,
}

fn collect_targets(v: &serde_json::Value, out: &mut Vec<Target>) {
    match v {
        serde_json::Value::Object(m) => {
            if m.len() == 1 && (m.contains_key("VirtualTarget") || m.contains_key("Wire")) {
                out.push(serde_json::from_value(v.clone()).expect("a Target"));
            } else {
                for (_, child) in m {
                    collect_targets(child, out);
                }
            }
        }
        serde_json::Value::Array(a) => a.iter().for_each(|child| collect_targets(child, out)),
        _ => {}
    }
}

/// Small params: the op-machinery only (no input pods).
pub(crate) fn params_ops(max_statements: usize, merkle_medium: usize) -> Params {
    Params {
        max_input_pods: 0,
        max_statements,
        max_public_statements: 2,
        max_open_input_statement_ops: 0,
        max_custom_predicates: 0,
        max_custom_predicate_verification_ops: 0,
        max_custom_predicate_wildcards: 3,
        containers: ParamsContainers {
            state_ops: ParamsMerkleProofs {
                max_small: 0,
                max_medium: merkle_medium,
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

impl Harness {
    pub fn new(params: Params) -> Self {
        let config = CircuitConfig::standard_recursion_config();
        let mut builder = CircuitBuilder::<F, D>::new(config);
        let verified: Vec<_> = (0..params.max_input_pods)
            .map(|_| VerifiedProofTarget {
                public_inputs: builder.add_virtual_targets(9),
                verifier_data_hash: builder.add_virtual_hash(),
            })
            .collect();
        let target = MainPodVerifyTarget::build(&mut builder, &params, &verified).unwrap();
        let tj = serde_json::to_value(&target).unwrap();
        let data = builder.build::<C>();
        Self {
            params,
            data,
            target,
            tj,
            verified,
        }
    }

    /// All the targets under a `/`-separated path of the serialized `MainPodVerifyTarget`.
    pub fn targets(&self, path: &str) -> Vec<Target> {
        let mut v = &self.tj;
        for seg in path.split('/') {
            v = match seg.parse::<usize>() {
                Ok(i) => &v[i],
                Err(_) => &v[seg],
            };
            assert!(!v.is_null(), "no target at {path} (segment {seg})");
        }
        let mut out = Vec::new();
        collect_targets(v, &mut out);
        out
    }

    pub fn aux_merkle_medium(&self, i: usize) -> usize {
        OperationAux::MerkleProofIndex(Size::Medium, i).table_index(&self.params)
    }

    /// A witness with no input statements used, no rows and nothing public.
    pub fn empty_wit(&self) -> Wit {
        assert_eq!(self.params.max_input_pods, 0);
        Wit {
            vds_root: Hash([f(7), f(7), f(7), f(7)]),
            input_pods: vec![],
            extend_pod0: false,
            openings: vec![],
            rows: vec![],
            is_pub: vec![],
            pub_insert_idx: None,
            sts_mt_proofs: vec![],
            merkle_medium: vec![],
        }
    }

    pub fn witness(&self, w: &Wit) -> PartialWitness<F> {
        let p = &self.params;
        let n_in = p.max_open_input_statement_ops;
        assert_eq!(w.input_pods.len(), p.max_input_pods);
        assert_eq!(w.openings.len(), n_in);
        assert!(w.rows.len() <= p.max_statements);
        assert!(w.is_pub.len() <= n_in + p.max_statements);

        // 1. Honest fill: every row None, every table padded.
        let none_op = mainpod::Operation(
            OperationType::Native(NativeOperation::None),
            vec![],
            OperationAux::None,
        );
        let mut statements_is_pub = vec![false];
        statements_is_pub.extend(w.is_pub.iter().copied());
        statements_is_pub.resize(1 + n_in + p.max_statements, false);
        let vds_set: VDSet =
            serde_json::from_value(serde_json::json!({ "vds_hashes": Vec::<Hash>::new() }))
                .unwrap();
        let input = MainPodVerifyInput {
            vds_set,
            vd_mt_proofs: w.input_pods.iter().map(|p| p.vd_mt_proof.clone()).collect(),
            extend_pod0_pub_statements: w.extend_pod0,
            statements_is_pub,
            sts_mt_proofs: w.sts_mt_proofs.clone(),
            statements: vec![mainpod::Statement::none(); 1 + n_in + p.max_statements],
            operations: vec![none_op; p.max_statements],
            custom_predicates_with_mpt_proofs: vec![],
            open_input_statements: w
                .openings
                .iter()
                .map(|o| InputPodOpenStatement {
                    pod_index: 0,
                    vd_hash: Hash([F::ZERO; 4]),
                    sts_root: Hash([F::ZERO; 4]),
                    st_index: 0,
                    proof: o.proof.clone(),
                    raw_statement: middleware::Statement::None,
                })
                .collect(),
            pad_open_input_statement: None,
            aux_table_input: AuxTableInput {
                merkle_proofs: MerkleProofs {
                    medium: w.merkle_medium.clone(),
                    small: vec![],
                },
                merkle_transition_proofs: MerkleTransitionProofs::default(),
                public_key_sks: vec![],
                signed_bys: vec![],
                custom_predicate_verifications: vec![],
            },
        };
        let mut pw = PartialWitness::<F>::new();
        self.target.set_targets(&mut pw, &input).unwrap();

        // 2. Raw overrides.
        let mut set = |ts: Vec<Target>, vs: &[F]| {
            assert_eq!(ts.len(), vs.len());
            for (t, v) in ts.into_iter().zip(vs) {
                pw.target_values.insert(t, *v);
            }
        };
        set(self.targets("vds_root"), &w.vds_root.0);
        for (i, (st, op)) in w.rows.iter().enumerate() {
            set(self.targets(&format!("statements/{i}/pred_hash")), &st.pred);
            let args: Vec<F> = st.args.iter().flat_map(|a| a.fields()).collect();
            set(self.targets(&format!("statements/{i}/args")), &args);
            set(
                self.targets(&format!("operations/{i}/op_type")),
                &op.op_type,
            );
            for (j, idx) in op.args.iter().enumerate() {
                set(
                    self.targets(&format!("operations/{i}/args/{j}/low")),
                    &[f((idx & 63) as u64)],
                );
                set(
                    self.targets(&format!("operations/{i}/args/{j}/high")),
                    &[f((idx >> 6) as u64)],
                );
            }
            set(
                self.targets(&format!("operations/{i}/aux_index/low")),
                &[f((op.aux & 63) as u64)],
            );
            set(
                self.targets(&format!("operations/{i}/aux_index/high")),
                &[f((op.aux >> 6) as u64)],
            );
        }
        if let Some(idxs) = &w.pub_insert_idx {
            set(self.targets("pub_insert_idx"), idxs);
        }
        for (i, o) in w.openings.iter().enumerate() {
            let base = format!("open_input_statements/{i}");
            set(
                self.targets(&format!("{base}/input_pod_table_index")),
                &[o.pod_index],
            );
            set(self.targets(&format!("{base}/st_index")), &[o.st_index]);
            set(
                self.targets(&format!("{base}/raw_statement/pred")),
                &o.raw_pred,
            );
            let args: Vec<F> = o.raw_args.iter().flat_map(|a| a.fields()).collect();
            set(self.targets(&format!("{base}/raw_statement/args")), &args);
        }
        // The raw statement's pred_hash is computed in-circuit from `pred`: drop the honest value.
        for i in 0..w.openings.len() {
            for t in self.targets(&format!(
                "open_input_statements/{i}/raw_statement/pred_hash"
            )) {
                pw.target_values.remove(&t);
            }
        }
        for (vp, pod) in self.verified.iter().zip(&w.input_pods) {
            let pis: Vec<F> = pod
                .sts_root
                .0
                .into_iter()
                .chain(pod.vds_root.0)
                .chain([pod.is_main])
                .collect();
            for (t, v) in vp.public_inputs.iter().zip(pis) {
                pw.target_values.insert(*t, v);
            }
            pw.set_hash_target(vp.verifier_data_hash, pod.vd_hash.into())
                .unwrap();
        }
        pw
    }

    /// Cheap pre-check: witness generation fails as soon as a copy constraint (which is how
    /// `assert_one`, `connect` and friends are implemented) is violated.
    pub fn witness_generates(&self, pw: &PartialWitness<F>) -> bool {
        catch_unwind(AssertUnwindSafe(|| {
            generate_partial_witness(pw.clone(), &self.data.prover_only, &self.data.common).is_ok()
        }))
        .unwrap_or(false)
    }

    /// Proves and verifies. Returns the public inputs `[sts_root(4), vds_root(4), is_main]`.
    pub fn run_pw(&self, pw: PartialWitness<F>) -> Result<Vec<F>, String> {
        if !self.witness_generates(&pw) {
            return Err("witness generation failed (a copy constraint is violated)".into());
        }
        let r = catch_unwind(AssertUnwindSafe(|| -> anyhow::Result<Vec<F>> {
            let proof = self.data.prove(pw)?;
            let pis = proof.public_inputs.clone();
            self.data.verify(proof)?;
            Ok(pis)
        }));
        match r {
            Ok(Ok(pis)) => Ok(pis),
            Ok(Err(e)) => Err(format!("{e}")),
            Err(_) => Err("panic while proving".into()),
        }
    }

    pub fn run(&self, w: &Wit) -> Result<Vec<F>, String> {
        self.run_pw(self.witness(w))
    }
}

/// Root of the statements tree that holds `hashes[i]` at key `Int(i)`, with the transition
/// proofs that insert them one by one into an empty tree.
pub(crate) fn sts_tree(hashes: &[Hash]) -> (Hash, Vec<MerkleTreeStateTransitionProof>) {
    let mut tree = MerkleTree::new(&Default::default());
    let proofs = hashes
        .iter()
        .enumerate()
        .map(|(i, h)| {
            tree.insert(&int(i as i64), &RawValue::from(*h))
                .expect("insert")
        })
        .collect();
    (tree.root(), proofs)
}

pub(crate) fn is_i64(v: RawValue) -> Option<i64> {
    let (lo, hi) = (v.0[0].0, v.0[1].0);
    (v.0[2] == F::ZERO && v.0[3] == VALUE_INT_TAG && lo < (1 << 32) && hi < (1 << 32))
        .then_some(((hi << 32) | lo) as i64)
}
