//! # Malicious-prover harness for the real, complete, recursive MainPod circuit
//!
//! Earlier audit passes only had gadget-level PoCs. This harness proves and verifies the **real
//! `Params::default()` recursive MainPod circuit** (the one Digital Objects embeds as a constant)
//! with arbitrary, attacker-chosen witnesses:
//!
//! - [`env`] builds the circuit once per process (in-memory only, nothing is written to
//!   `~/.cache/pod2`), plus an attacker-written "intro" circuit ([`IntroCircuit`]) whose 9 public
//!   inputs are free witness values.
//! - [`Job`] is one complete witness assignment: the typed [`MainPodVerifyInput`] the honest
//!   prover would build, the input-pod proofs and verifier datas, the open-input rows, and a list
//!   of **raw overrides** `(Target, F)` that replace any witness value afterwards. Raw overrides
//!   reach every private target of the circuit (they are recovered by serializing the circuit's
//!   target struct to JSON and reading it back into mirror structs with public fields), so no
//!   visibility change to non-audit code is needed.
//! - Hint values that a plonky2 `SimpleGenerator` would compute (for example the statement row
//!   materialized by `vec_ref_projected`) can be overridden too: every generator of the circuit
//!   is wrapped in [`HintGen`], which replaces generated values by the override when one exists
//!   and tolerates a panicking generator. This is the "a generator is not a constraint" part of
//!   the attacker model.
//! - [`Job::prove`] runs real plonky2 witness generation, proving and verification, and
//!   classifies the result ([`Outcome`]). [`accepts`] then re-verifies the proof against the
//!   public inputs a verifier such as DO rebuilds from the statements it expects:
//!   `[Array([st.hash()…]).commitment(), vds_root, is_main = 1]`.
//!
//! Honest baselines come from the normal frontend: [`job_from_builder`] runs
//! `MainPodBuilder::prove` with a capturing prover that copies `Prover::prove`'s witness
//! assembly. Attacks then mutate the captured [`Job`].
//!
//! An attack counts as rejected only when a constraint rejects it: a copy constraint during
//! witness generation, a gate constraint at verification, or public inputs that differ from the
//! ones the verifier rebuilds. A panic in the harness or in an honest generator is reported as
//! inconclusive and fails [`assert_all_rejected`].
//!
//! Cost (32 cores): building the environment takes ~40 s and ~8 GB of RAM; each real proof
//! takes ~5 s; a witness rejected during witness generation takes well under a second. Run
//! with `--test-threads=1`: proving is serialized anyway (the overrides are process-global).

use std::{
    collections::HashMap,
    fmt,
    panic::{catch_unwind, AssertUnwindSafe},
    sync::{LazyLock, Mutex, RwLock},
};

use itertools::Itertools;
use plonky2::{
    field::types::Field,
    hash::hash_types::HashOutTarget,
    iop::{
        generator::{
            generate_partial_witness, GeneratedValues, WitnessGenerator, WitnessGeneratorRef,
        },
        target::{BoolTarget, Target},
        witness::{PartialWitness, WitnessWrite},
    },
    plonk::{
        circuit_data::{CircuitConfig, CommonCircuitData, VerifierCircuitTarget},
        proof::ProofWithPublicInputsTarget,
        prover::prove_with_partition_witness,
    },
    util::{
        serialization::{Buffer, IoResult, Read},
        timing::TimingTree,
    },
};
use serde::Deserialize;

use crate::{
    backends::plonky2::{
        basetypes::{
            CircuitBuilder, CircuitData, Proof, ProofWithPublicInputs, VerifierOnlyCircuitData, C,
            D,
        },
        cache_get_standard_rec_main_pod_common_circuit_data,
        circuits::{
            common::{
                CustomPredicateInBatchTarget, CustomPredicateVerifyEntryTarget, OperationTarget,
                StatementTarget,
            },
            mainpod::{AuxTableInput, MainPodVerifyInput, MainPodVerifyTarget},
        },
        mainpod::{
            self, extract_custom_predicate_verifications, extract_custom_predicates,
            extract_merkle_proofs, extract_merkle_transition_proofs, extract_public_key,
            extract_signatures, layout_statements, partition_inputs, process_public_statements,
            process_statements_operations, public_inputs, rec_main_pod_circuit_data, OperationArg,
            OperationAux,
        },
        primitives::{
            ec::bits::BigUInt320Target,
            merkletree::{
                MerkleClaimAndProofTarget, MerkleProofExistenceTarget,
                MerkleTreeStateTransitionProofTarget,
            },
        },
        recursion::{hash_verifier_data, pad_circuit, InnerCircuit},
        Error, Result,
    },
    frontend::MainPodBuilder,
    middleware::{
        self, containers::Array, hash_tagged, AnchoredKey, Hash, HashDomain, IntroPredicateRef,
        Key, MainPodInputs, MainPodProver, NativeOperation, NativePredicate, OperationType, Params,
        Pod, PodType, Predicate, StatementArg, ToFields, VDSet, Value, BASE_PARAMS, EMPTY_HASH, F,
    },
};

// -------------------------------------------------------------------------------------------
// Mirror structs: the circuit's targets, with public fields
// -------------------------------------------------------------------------------------------

/// Mirror of `recursion::RecursiveCircuitTarget<MainPodVerifyTarget>` (private fields).
#[derive(Deserialize)]
pub(crate) struct RecTargets {
    pub innercircuit_targ: MainPodVerifyTarget,
    pub proofs_targ: Vec<ProofWithPublicInputsTarget<D>>,
    pub verifier_datas_targ: Vec<VerifierCircuitTarget>,
}

/// Mirror of `circuits::mainpod::MainPodVerifyTarget` (private fields).
#[allow(dead_code)]
#[derive(Deserialize)]
pub(crate) struct MpTargets {
    pub vds_root: HashOutTarget,
    pub vd_mt_proofs: Vec<MerkleProofExistenceTarget>,
    pub extend_pod0_pub_statements: BoolTarget,
    /// Index `r - 1` for statement-table row `r` (row 0 is the constant None).
    pub statements_is_pub: Vec<BoolTarget>,
    pub pub_insert_idx: Vec<Target>,
    /// Universal rows only: index `r - 1 - max_open_input_statement_ops`.
    pub statements: Vec<StatementTarget>,
    pub operations: Vec<OperationTarget>,
    pub sts_mt_proofs: Vec<MerkleTreeStateTransitionProofTarget>,
    pub custom_predicates: Vec<CustomPredicateInBatchTarget>,
    pub open_input_statements: Vec<OpenInputTargets>,
    pub aux_table_input: AuxTargets,
}

#[derive(Deserialize)]
pub(crate) struct OpenInputTargets {
    pub input_pod_table_index: Target,
    pub proof_siblings: Vec<HashOutTarget>,
    pub st_index: Target,
    pub raw_statement: StatementTarget,
}

#[allow(dead_code)]
#[derive(Deserialize)]
pub(crate) struct MerkleProofsTargets {
    pub small: Vec<MerkleProofExistenceTarget>,
    pub medium: Vec<MerkleClaimAndProofTarget>,
}

#[allow(dead_code)]
#[derive(Deserialize)]
pub(crate) struct MerkleTransitionProofsTargets {
    pub small: Vec<MerkleTreeStateTransitionProofTarget>,
    pub medium: Vec<MerkleTreeStateTransitionProofTarget>,
}

#[allow(dead_code)]
#[derive(Deserialize)]
pub(crate) struct AuxTargets {
    pub merkle_proofs: MerkleProofsTargets,
    pub merkle_transition_proofs: MerkleTransitionProofsTargets,
    pub public_key_sks: Vec<BigUInt320Target>,
    pub custom_predicate_verifications: Vec<CustomPredicateVerifyEntryTarget>,
}

// -------------------------------------------------------------------------------------------
// Generator wrapper: lets a test override hint values
// -------------------------------------------------------------------------------------------

/// Overrides consulted by every wrapped generator while a [`Job`] is being proved.
static HINTS: LazyLock<RwLock<HashMap<Target, F>>> = LazyLock::new(|| RwLock::new(HashMap::new()));
/// Serializes proving: `HINTS` is process-global.
static PROVE_LOCK: Mutex<()> = Mutex::new(());

/// Wraps a plonky2 witness generator. Without overrides it is transparent. With overrides, any
/// value the inner generator produces for an overridden target is replaced, and a panic of the
/// inner generator (an honest generator may index out of bounds on attacker inputs) is treated
/// as "produced nothing".
#[derive(Clone)]
struct HintGen(WitnessGeneratorRef<F, D>);

impl fmt::Debug for HintGen {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "HintGen({})", self.0 .0.id())
    }
}

impl WitnessGenerator<F, D> for HintGen {
    fn id(&self) -> String {
        self.0 .0.id()
    }
    fn watch_list(&self) -> Vec<Target> {
        self.0 .0.watch_list()
    }
    fn run(
        &self,
        witness: &plonky2::iop::witness::PartitionWitness<F>,
        out_buffer: &mut GeneratedValues<F>,
    ) -> bool {
        let hints = HINTS.read().unwrap();
        if hints.is_empty() {
            return self.0 .0.run(witness, out_buffer);
        }
        let mut tmp = GeneratedValues::empty();
        let finished =
            catch_unwind(AssertUnwindSafe(|| self.0 .0.run(witness, &mut tmp))).unwrap_or(true);
        for (t, v) in tmp.target_values {
            let v = hints.get(&t).copied().unwrap_or(v);
            out_buffer.target_values.push((t, v));
        }
        finished
    }
    fn serialize(&self, dst: &mut Vec<u8>, common_data: &CommonCircuitData<F, D>) -> IoResult<()> {
        self.0 .0.serialize(dst, common_data)
    }
    fn deserialize(_src: &mut Buffer, _common_data: &CommonCircuitData<F, D>) -> IoResult<Self> {
        unimplemented!("HintGen is never deserialized")
    }
}

// -------------------------------------------------------------------------------------------
// Attacker-written intro circuit
// -------------------------------------------------------------------------------------------

/// An "intro pod" circuit as an attacker would write it: it has the 9 public inputs the
/// recursive verifier expects (`[sts_root(4), vds_root(4), is_main(1)]`) and **no constraints
/// at all**, so its proofs can claim any statements root, any vd-set root and any `is_main`.
pub(crate) struct IntroCircuit {
    pub data: CircuitData,
    pub pis: Vec<Target>,
}

impl IntroCircuit {
    /// `tag` only makes the circuit (and so its verifier data hash) different.
    pub(crate) fn build(common: &CommonCircuitData<F, D>, tag: u64) -> Self {
        #[cfg(not(feature = "zk"))]
        let config = CircuitConfig::standard_recursion_config();
        #[cfg(feature = "zk")]
        let config = CircuitConfig::standard_recursion_zk_config();
        let mut builder = CircuitBuilder::new(config);
        let pis = builder.add_virtual_targets(9);
        builder.register_public_inputs(&pis);
        // A constant that is otherwise unused: changes the constants polynomial, hence the vd.
        let c = builder.constant(F::from_canonical_u64(0xa77ac4e7 + tag));
        let d = builder.add_virtual_target();
        builder.connect(c, d);
        pad_circuit(&mut builder, common);
        let data = builder.build::<C>();
        assert_eq!(*common, data.common);
        Self { data, pis }
    }

    /// Prove with arbitrary public inputs.
    pub(crate) fn prove_raw(&self, pis: [F; 9]) -> ProofWithPublicInputs {
        let mut pw = PartialWitness::<F>::new();
        pw.set_target_arr(&self.pis, &pis).unwrap();
        let proof = self.data.prove(pw).expect("intro proof");
        self.data
            .verify(proof.clone())
            .expect("intro proof verifies");
        proof
    }

    /// An intro pod whose statements tree is `Array(raw_sts.map(hash))`.
    pub(crate) fn pod(&self, vds_root: Hash, is_main: F, raw_sts: Vec<RawSt>) -> InPod {
        let root = sts_array(&raw_sts.iter().map(|s| s.hash()).collect_vec()).commitment();
        self.pod_with_root(root, vds_root, is_main, raw_sts)
    }

    /// An intro pod with an arbitrary statements root (not necessarily the tree of `raw_sts`).
    pub(crate) fn pod_with_root(
        &self,
        sts_root: Hash,
        vds_root: Hash,
        is_main: F,
        raw_sts: Vec<RawSt>,
    ) -> InPod {
        let mut pis = [F::ZERO; 9];
        pis[..4].copy_from_slice(&sts_root.0);
        pis[4..8].copy_from_slice(&vds_root.0);
        pis[8] = is_main;
        let proof = self.prove_raw(pis);
        InPod {
            proof: proof.proof,
            pis: proof.public_inputs,
            vd: self.data.verifier_only.clone(),
            raw_sts,
        }
    }
}

// -------------------------------------------------------------------------------------------
// Raw statements
// -------------------------------------------------------------------------------------------

pub(crate) const NARGS: usize = BASE_PARAMS.max_statement_args;
pub(crate) type ArgF = [F; 8];

/// A statement as the circuit sees it: 8 predicate fields (only meaningful for open-input rows,
/// where the circuit hashes them), the 4-element predicate hash, 5 args of 8 elements, and the
/// kind of each arg as `[present, key]` (`None` `[0, 0]`, literal `[1, 0]`, anchored key
/// `[1, 1]`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct RawSt {
    pub pred: [F; 8],
    pub pred_hash: [F; 4],
    pub args: [ArgF; NARGS],
    pub kinds: [[bool; 2]; NARGS],
}

pub(crate) fn pred_hash(p: &Predicate) -> [F; 4] {
    p.hash().0
}

pub(crate) fn arg_fields(a: &StatementArg) -> ArgF {
    a.to_fields().try_into().expect("8 fields")
}

/// `Literal(v)` encoding: `[v, 0, 0, 0, 0]`.
pub(crate) fn lit(v: impl Into<Value>) -> ArgF {
    arg_fields(&StatementArg::Literal(v.into()))
}

/// Typed helpers for backend statements.
pub(crate) fn l(v: impl Into<Value>) -> StatementArg {
    StatementArg::Literal(v.into())
}
pub(crate) fn key(root: Hash, k: &str) -> StatementArg {
    StatementArg::Key(AnchoredKey::new(root, Key::from(k)))
}
pub(crate) fn nst(np: NativePredicate, args: Vec<StatementArg>) -> mainpod::Statement {
    mainpod::Statement(Predicate::Native(np), args)
}

pub(crate) const ARG_NONE: ArgF = [F::ZERO; 8];

impl RawSt {
    pub(crate) fn new(pred: &Predicate, args: &[ArgF]) -> Self {
        let pred_fields: [F; 8] = pred.to_fields().try_into().expect("8 fields");
        Self::from_pred_fields(pred_fields, args)
    }
    pub(crate) fn native(np: NativePredicate, args: &[ArgF]) -> Self {
        Self::new(&Predicate::Native(np), args)
    }
    /// A blank intro statement, as an intro circuit commits it (vd hash slot = 0).
    pub(crate) fn blank_intro(args: &[ArgF]) -> Self {
        Self::new(
            &Predicate::Intro(IntroPredicateRef {
                name: "x".into(),
                args_len: args.len(),
                verifier_data_hash: EMPTY_HASH,
            }),
            args,
        )
    }
    pub(crate) fn intro(vd_hash: Hash, args: &[ArgF]) -> Self {
        Self::new(
            &Predicate::Intro(IntroPredicateRef {
                name: "x".into(),
                args_len: args.len(),
                verifier_data_hash: vd_hash,
            }),
            args,
        )
    }
    /// The given args are present; an arg with a nonzero key half is an anchored key, any other
    /// a literal. (So an anchored key with key 0 can't be written this way.)
    pub(crate) fn from_pred_fields(pred: [F; 8], args: &[ArgF]) -> Self {
        assert!(args.len() <= NARGS);
        let mut a = [ARG_NONE; NARGS];
        a[..args.len()].copy_from_slice(args);
        let mut kinds = [[false; 2]; NARGS];
        for (k, arg) in kinds.iter_mut().zip(args) {
            *k = [true, arg[4..].iter().any(|x| *x != F::ZERO)];
        }
        Self {
            pred,
            pred_hash: hash_tagged(HashDomain::Predicate, &pred).0,
            args: a,
            kinds,
        }
    }
    pub(crate) fn none() -> Self {
        Self::native(NativePredicate::None, &[])
    }
    /// The hashed encoding: predicate hash, the 40 arg elements and the packed kind bits.
    pub(crate) fn flatten(&self) -> Vec<F> {
        let kinds = self
            .kinds
            .iter()
            .flatten()
            .enumerate()
            .fold(0u64, |acc, (i, b)| acc | ((*b as u64) << i));
        self.pred_hash
            .iter()
            .chain(self.args.iter().flatten())
            .copied()
            .chain([F::from_canonical_u64(kinds)])
            .collect()
    }
    pub(crate) fn hash(&self) -> Hash {
        hash_tagged(HashDomain::Statement, &self.flatten())
    }
    /// What `normalize_statement_circuit` turns this raw statement into.
    pub(crate) fn normalized(&self, is_main: bool, vd_hash: Hash) -> Self {
        if is_main || self.pred_hash == pred_hash(&Predicate::Native(NativePredicate::None)) {
            return self.clone();
        }
        let mut s = Self::intro(vd_hash, &[]);
        s.args = self.args;
        s.kinds = self.kinds;
        s
    }
    /// With another arg list, same predicate.
    pub(crate) fn with_args(&self, args: &[ArgF]) -> Self {
        Self::from_pred_fields(self.pred, args)
    }
}

impl From<&mainpod::Statement> for RawSt {
    fn from(st: &mainpod::Statement) -> Self {
        let args = st.1.iter().map(arg_fields).collect_vec();
        let mut raw = Self::new(&st.0, &args);
        for (k, arg) in raw.kinds.iter_mut().zip(&st.1) {
            let (present, key) = arg.kind_bits();
            *k = [present, key];
        }
        raw
    }
}

impl From<&middleware::Statement> for RawSt {
    fn from(st: &middleware::Statement) -> Self {
        Self::from(&mainpod::Statement::from(st.clone()))
    }
}

/// The public statements tree a verifier rebuilds: `Array([hash…])`.
pub(crate) fn sts_array(hashes: &[Hash]) -> Array {
    Array::new(hashes.iter().map(|h| Value::from(*h)).collect())
}

/// The public inputs a verifier such as DO rebuilds for a MainPod that claims `statements`.
pub(crate) fn expected_public_inputs(statements: &[RawSt], vds_root: Hash) -> Vec<F> {
    let root = sts_array(&statements.iter().map(|s| s.hash()).collect_vec()).commitment();
    public_inputs(root, vds_root, true)
}

// -------------------------------------------------------------------------------------------
// Input pods
// -------------------------------------------------------------------------------------------

/// One recursive input: a plonky2 proof, its public inputs, its verifier data and the raw
/// statements the prover claims are in its statements tree.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct InPod {
    pub proof: Proof,
    pub pis: Vec<F>,
    pub vd: VerifierOnlyCircuitData,
    pub raw_sts: Vec<RawSt>,
}

impl InPod {
    pub(crate) fn is_main(&self) -> bool {
        self.pis[8] == F::ONE
    }
    pub(crate) fn vd_hash(&self) -> Hash {
        Hash(hash_verifier_data(&self.vd).elements)
    }
    pub(crate) fn array(&self) -> Array {
        sts_array(&self.raw_sts.iter().map(|s| s.hash()).collect_vec())
    }
    pub(crate) fn proof_with_pis(&self) -> ProofWithPublicInputs {
        ProofWithPublicInputs {
            proof: self.proof.clone(),
            public_inputs: self.pis.clone(),
        }
    }
    /// The witness for opening statement `st_index` of this pod, placed in input slot `slot`.
    pub(crate) fn open(&self, slot: usize, st_index: usize) -> OpenRow {
        let (_, proof) = self
            .array()
            .prove(st_index)
            .expect("statement index in range");
        let mut siblings = proof.siblings.clone();
        siblings.resize(BASE_PARAMS.max_depth_public_statements_mt, EMPTY_HASH);
        OpenRow {
            pod_index: F::from_canonical_usize(slot),
            st_index: F::from_canonical_usize(st_index),
            siblings,
            raw: self.raw_sts[st_index].clone(),
        }
    }
}

/// The witness of one row of the input statement region.
#[derive(Clone, Debug)]
pub(crate) struct OpenRow {
    pub pod_index: F,
    pub st_index: F,
    pub siblings: Vec<Hash>,
    pub raw: RawSt,
}

/// [`InPod`] as a `middleware::Pod`, so honest chains can be built with the frontend.
#[derive(Clone, Debug, PartialEq, Eq)]
pub(crate) struct HPod {
    pub inner: InPod,
    pub statements: Vec<middleware::Statement>,
    pub params: Params,
    pub vd_set: VDSet,
}

impl Pod for HPod {
    fn params(&self) -> &Params {
        &self.params
    }
    fn verify(&self) -> Result<()> {
        // Only used for MainPods produced by the harness.
        let e = env();
        e.data
            .verify(self.inner.proof_with_pis())
            .map_err(|e| Error::plonky2_proof_fail("HPod", e))
    }
    fn is_main(&self) -> bool {
        self.inner.is_main()
    }
    fn pod_type(&self) -> (usize, &'static str) {
        (PodType::Main as usize, "Harness")
    }
    fn pub_raw_statements_mt(&self) -> Array {
        self.inner.array()
    }
    fn pub_raw_statements(&self) -> Vec<middleware::Statement> {
        self.statements.clone()
    }
    fn serialize_data(&self) -> serde_json::Value {
        unimplemented!()
    }
    fn deserialize_data(_: Params, _: serde_json::Value, _: VDSet) -> Result<Self> {
        unimplemented!()
    }
    fn verifier_data(&self) -> VerifierOnlyCircuitData {
        self.inner.vd.clone()
    }
    fn common_hash(&self) -> String {
        String::new()
    }
    fn proof(&self) -> Proof {
        self.inner.proof.clone()
    }
    fn vd_set(&self) -> &VDSet {
        &self.vd_set
    }
}

// -------------------------------------------------------------------------------------------
// Environment
// -------------------------------------------------------------------------------------------

pub(crate) struct Env {
    pub params: Params,
    /// The recursive MainPod circuit for `Params::default()`, generators wrapped in [`HintGen`].
    pub data: CircuitData,
    pub rec: RecTargets,
    pub t: MpTargets,
    /// `{ MainPod(default params) }`: equal to `DEFAULT_VD_SET`.
    pub vd_set: VDSet,
    /// The attacker's circuit.
    pub intro: IntroCircuit,
    /// Padding pod for unused input slots (plays the role of the honest prover's `EmptyPod`).
    pub pad_pod: InPod,
    /// For each op-arg index target (`IndexTarget::low`): the row `vec_ref_projected`
    /// materializes through a generator.
    pub revealed_rows: HashMap<Target, Vec<Target>>,
}

static ENV: LazyLock<Env> = LazyLock::new(build_env);

pub(crate) fn env() -> &'static Env {
    &ENV
}

fn build_env() -> Env {
    let params = Params::default();
    let common = cache_get_standard_rec_main_pod_common_circuit_data();
    let (target, mut data) = rec_main_pod_circuit_data(&params);

    // Recover every target of the circuit through serde.
    let json = serde_json::to_value(&target).expect("targets to json");
    let t: MpTargets =
        serde_json::from_value(json["innercircuit_targ"].clone()).expect("mirror targets");
    let rec: RecTargets = serde_json::from_value(json).expect("rec targets");

    // Find the rows materialized by `vec_ref_projected` (TableGetGenerator), then wrap every
    // generator.
    let mut revealed_rows = HashMap::new();
    for g in &data.prover_only.generators {
        if g.0.id() == "TableGetGenerator" {
            let mut bytes = Vec::new();
            g.0.serialize(&mut bytes, &data.common).expect("serialize");
            let mut buf = Buffer::new(&bytes);
            let _max_len = buf.read_usize().unwrap();
            let low = buf.read_target().unwrap();
            let _high = buf.read_target().unwrap();
            let n = buf.read_usize().unwrap();
            for _ in 0..n {
                let _ = buf.read_target_vec().unwrap();
            }
            let revealed = buf.read_target_vec().unwrap();
            revealed_rows.insert(low, revealed);
        }
    }
    let gens = std::mem::take(&mut data.prover_only.generators);
    data.prover_only.generators = gens
        .into_iter()
        .map(|g| WitnessGeneratorRef::new(HintGen(g)))
        .collect();

    let vd_set = VDSet::new(&[data.verifier_only.clone()]);
    let intro = IntroCircuit::build(&common, 0);
    let pad_pod = intro.pod(vd_set.root(), F::ZERO, vec![RawSt::blank_intro(&[])]);
    Env {
        params,
        data,
        rec,
        t,
        vd_set,
        intro,
        pad_pod,
        revealed_rows,
    }
}

// -------------------------------------------------------------------------------------------
// Job: one complete witness
// -------------------------------------------------------------------------------------------

pub(crate) struct Job {
    /// Typed part of the witness. `open_input_statements` is left empty: the open-input rows
    /// are set from [`Job::opens`] instead, so they can hold statements the middleware types
    /// can't express.
    pub input: MainPodVerifyInput,
    /// One per input slot (`max_input_pods`).
    pub pods: Vec<InPod>,
    /// One per input statement row (`max_open_input_statement_ops`).
    pub opens: Vec<OpenRow>,
    /// Raw overrides, applied last. Also used as generator hints.
    pub overrides: Vec<(Target, F)>,
}

#[derive(Debug)]
pub(crate) enum Outcome {
    /// Building the witness or a generator panicked.
    Panic(String),
    /// The typed witness could not even be assigned.
    Assign(String),
    /// Witness generation failed: a copy constraint (`connect`, `assert_*`) can't be met.
    WitnessConflict(String),
    /// plonky2 refused to build the proof.
    ProveError(String),
    /// A proof was produced but doesn't verify: a gate constraint is violated.
    InvalidProof(String),
    /// A valid proof of the MainPod circuit. Its public inputs are whatever the witness gave.
    Valid(ProofWithPublicInputs),
}

impl Outcome {
    pub(crate) fn proof(&self) -> Option<&ProofWithPublicInputs> {
        match self {
            Outcome::Valid(p) => Some(p),
            _ => None,
        }
    }
    pub(crate) fn expect_valid(self, what: &str) -> ProofWithPublicInputs {
        match self {
            Outcome::Valid(p) => p,
            o => panic!("{what}: expected a valid proof, got {}", o.describe()),
        }
    }
    pub(crate) fn describe(&self) -> String {
        let short = |s: &str| s.chars().take(160).collect::<String>();
        match self {
            Outcome::Panic(s) => format!("INCONCLUSIVE (harness panic: {})", short(s)),
            Outcome::Assign(s) => format!("INCONCLUSIVE (assign: {})", short(s)),
            Outcome::WitnessConflict(s) => format!("REJECTED (copy constraint: {})", short(s)),
            Outcome::ProveError(s) => format!("REJECTED (prover: {})", short(s)),
            Outcome::InvalidProof(s) => format!("REJECTED (gate constraint: {})", short(s)),
            Outcome::Valid(_) => "PROVED".to_string(),
        }
    }
}

/// Does a verifier that expects exactly `claimed` as the pod's public statements accept?
pub(crate) fn accepts(proof: &ProofWithPublicInputs, claimed: &[RawSt]) -> bool {
    let e = env();
    let pis = expected_public_inputs(claimed, e.vd_set.root());
    e.data
        .verify(ProofWithPublicInputs {
            proof: proof.proof.clone(),
            public_inputs: pis,
        })
        .is_ok()
}

impl Job {
    /// Number of the first universal row in the statement table.
    pub(crate) fn first_universal() -> usize {
        1 + env().params.max_open_input_statement_ops
    }

    /// Copy of `Prover::prove`'s witness assembly (`src/backends/plonky2/mainpod/mod.rs`).
    pub(crate) fn from_inputs(params: &Params, inputs: MainPodInputs) -> Result<Self> {
        let e = env();
        assert_eq!(params, &e.params);
        let pad = HPod {
            inner: e.pad_pod.clone(),
            statements: vec![middleware::Statement::Intro(
                IntroPredicateRef {
                    name: "x".into(),
                    args_len: 0,
                    verifier_data_hash: EMPTY_HASH,
                },
                vec![],
            )],
            params: params.clone(),
            vd_set: inputs.vd_set.clone(),
        };
        let pods: Vec<&dyn Pod> = inputs
            .pods
            .iter()
            .copied()
            .chain(std::iter::repeat(&pad as &dyn Pod))
            .take(params.max_input_pods)
            .collect();
        let inputs = MainPodInputs {
            pods: &pods,
            ..inputs
        };

        let partitioned = partition_inputs(params, &inputs)?;
        let local_operations = &partitioned.local_operations;
        let input_statements: Vec<_> = partitioned
            .local_statements
            .iter()
            .map(|(_, st)| st.clone())
            .collect();

        let mut aux_list = vec![OperationAux::None; params.max_statements];
        let merkle_proofs =
            extract_merkle_proofs(params, &mut aux_list, local_operations, &input_statements)?;
        let merkle_transition_proofs =
            extract_merkle_transition_proofs(params, &mut aux_list, local_operations)?;
        let custom_predicates = extract_custom_predicates(params, local_operations)?;
        let custom_predicate_verifications = extract_custom_predicate_verifications(
            params,
            &mut aux_list,
            local_operations,
            &input_statements,
            &custom_predicates,
        )?;
        let custom_predicates_with_mpt_proofs = custom_predicates
            .into_iter()
            .map(|cpr| {
                let (_, mtp) = cpr
                    .batch
                    .mt()
                    .prove(&Value::from(cpr.index as i64).raw())
                    .expect("index by construction exists");
                (cpr, mtp)
            })
            .collect_vec();
        let public_key_sks =
            extract_public_key(params, &mut aux_list, local_operations, &input_statements)?;
        let signed_bys =
            extract_signatures(params, &mut aux_list, local_operations, &input_statements)?;

        let (statements_is_pub, statements) = layout_statements(params, &inputs, &partitioned)?;
        let operations =
            process_statements_operations(params, &statements, &aux_list, &partitioned)?;
        let (_pub_sts_mt, sts_mt_proofs, _pub_sts) = process_public_statements(
            params,
            inputs.extend_pod0_pub_statements,
            inputs.pods,
            &statements_is_pub,
            &statements,
        )?;

        let in_pods: Vec<InPod> = inputs
            .pods
            .iter()
            .map(|pod| InPod {
                proof: pod.proof(),
                pis: public_inputs(pod.statements_root(), inputs.vd_set.root(), pod.is_main()),
                vd: pod.verifier_data(),
                raw_sts: pod.pub_raw_statements().iter().map(RawSt::from).collect(),
            })
            .collect();
        let mut vd_mt_proofs = Vec::new();
        for pod in &in_pods {
            vd_mt_proofs.push(if pod.is_main() {
                inputs.vd_set.get_vds_proof(&pod.vd)?
            } else {
                inputs.vd_set.get_vds_proof_0()
            });
        }

        // Open-input rows: the requested ones, then padding with (pod 0, statement 0).
        let mut opens: Vec<OpenRow> = partitioned
            .open_input_statements()
            .iter()
            .map(|o| in_pods[o.pod_index].open(o.pod_index, o.st_index))
            .collect();
        while opens.len() < params.max_open_input_statement_ops {
            opens.push(in_pods[0].open(0, 0));
        }

        let input = MainPodVerifyInput {
            vds_set: inputs.vd_set.clone(),
            vd_mt_proofs,
            extend_pod0_pub_statements: inputs.extend_pod0_pub_statements,
            statements_is_pub,
            sts_mt_proofs,
            statements,
            operations,
            custom_predicates_with_mpt_proofs,
            open_input_statements: vec![],
            pad_open_input_statement: None,
            aux_table_input: AuxTableInput {
                custom_predicate_verifications,
                merkle_proofs,
                public_key_sks,
                signed_bys,
                merkle_transition_proofs,
            },
        };
        Ok(Job {
            input,
            pods: in_pods,
            opens,
            overrides: vec![],
        })
    }

    // ---- typed access --------------------------------------------------------------------

    /// Statement-table row `r` as the circuit will see it (after intro normalization).
    pub(crate) fn row(&self, r: usize) -> RawSt {
        let first = Self::first_universal();
        if r == 0 {
            RawSt::none()
        } else if r < first {
            let o = &self.opens[r - 1];
            let pod = &self.pods[o.pod_index.0 as usize];
            o.raw.normalized(pod.is_main(), pod.vd_hash())
        } else {
            RawSt::from(&self.input.statements[r])
        }
    }

    /// Universal statement `j` (table row `first_universal() + j`).
    pub(crate) fn st_mut(&mut self, j: usize) -> &mut mainpod::Statement {
        &mut self.input.statements[Self::first_universal() + j]
    }
    pub(crate) fn op_mut(&mut self, j: usize) -> &mut mainpod::Operation {
        &mut self.input.operations[j]
    }

    /// Rows currently flagged public, in table order.
    pub(crate) fn public_rows(&self) -> Vec<usize> {
        (0..self.input.statements_is_pub.len())
            .filter(|r| self.input.statements_is_pub[*r])
            .collect()
    }

    /// The statements an honest verifier would be told this pod publishes (no inheritance).
    pub(crate) fn public_statements(&self) -> Vec<RawSt> {
        self.public_rows().iter().map(|r| self.row(*r)).collect()
    }

    /// Publish exactly `rows` (table row numbers), inserting `hashes[i]` for `rows[i]` at keys
    /// `start_len..` of the tree `start`. With honest hashes this is what the honest prover
    /// does.
    pub(crate) fn publish_with(&mut self, start: &[Hash], rows: &[usize], hashes: &[Hash]) {
        let mut arr = sts_array(start);
        let mut len = start.len();
        self.input
            .statements_is_pub
            .iter_mut()
            .for_each(|b| *b = false);
        self.input.sts_mt_proofs.clear();
        for (r, h) in rows.iter().zip_eq(hashes) {
            self.input.statements_is_pub[*r] = true;
            let proof = arr.insert(len, Value::from(*h)).expect("insert");
            self.input.sts_mt_proofs.push(proof);
            len += 1;
        }
    }

    /// Publish exactly `rows`, honestly.
    pub(crate) fn publish(&mut self, rows: &[usize]) {
        let hashes = rows.iter().map(|r| self.row(*r).hash()).collect_vec();
        self.publish_with(&[], rows, &hashes);
    }

    /// Write universal row `j`: statement `st`, produced by native operation `op` whose
    /// arguments are the statement-table rows `args`.
    pub(crate) fn set_row(
        &mut self,
        j: usize,
        st: mainpod::Statement,
        op: NativeOperation,
        args: &[usize],
        aux: OperationAux,
    ) {
        *self.st_mut(j) = st;
        self.set_op(j, OperationType::Native(op), args, aux);
    }

    /// Replace the operation of universal row `j`.
    pub(crate) fn set_op(
        &mut self,
        j: usize,
        op: OperationType,
        args: &[usize],
        aux: OperationAux,
    ) {
        let mut op_args = args.iter().map(|i| OperationArg::Index(*i)).collect_vec();
        op_args.resize(BASE_PARAMS.max_operation_args, OperationArg::None);
        *self.op_mut(j) = mainpod::Operation(op, op_args, aux);
    }

    /// First universal row that the honest witness left as padding (`None <- None`).
    pub(crate) fn first_free(&self) -> usize {
        let first = Self::first_universal();
        (0..env().params.max_statements)
            .find(|j| {
                self.input.statements[first + j].is_none()
                    && self.input.operations[*j].0 == OperationType::Native(NativeOperation::None)
            })
            .expect("a free row")
    }

    /// Print the statement table (non-padding rows). A debugging aid for writing new attacks.
    #[allow(dead_code)]
    pub(crate) fn dump(&self) {
        let first = Self::first_universal();
        for (k, o) in self.opens.iter().enumerate() {
            println!(
                "  row {:02} open(pod {}, st {})",
                k + 1,
                o.pod_index.0,
                o.st_index.0
            );
        }
        for j in 0..env().params.max_statements {
            let st = &self.input.statements[first + j];
            let op = &self.input.operations[j];
            if st.is_none() && op.0 == OperationType::Native(NativeOperation::None) {
                continue;
            }
            println!(
                "  row {:02} (j={:02}) {} {}  <-  {}",
                first + j,
                j,
                if self.input.statements_is_pub[first + j] {
                    "pub"
                } else {
                    "prv"
                },
                st,
                op
            );
        }
    }

    // ---- raw overrides -------------------------------------------------------------------

    pub(crate) fn ov(&mut self, t: Target, v: F) {
        self.overrides.push((t, v));
    }
    pub(crate) fn ov_slice(&mut self, ts: &[Target], vs: &[F]) {
        for (t, v) in ts.iter().zip_eq(vs) {
            self.ov(*t, *v);
        }
    }
    /// Override the 6 operation-type elements of universal row `j`.
    pub(crate) fn ov_op_type(&mut self, j: usize, fields: [F; 6]) {
        self.ov_slice(&env().t.operations[j].op_type.elements, &fields);
    }
    /// Override op-arg `k` of universal row `j` with the index `(low, high)`.
    pub(crate) fn ov_op_arg(&mut self, j: usize, k: usize, low: F, high: F) {
        let t = &env().t.operations[j].args[k];
        self.ov(t.low, low);
        self.ov(t.high, high);
    }
    /// Override the row that `vec_ref_projected` materializes for op-arg `k` of row `j`.
    pub(crate) fn hint_op_arg_row(&mut self, j: usize, k: usize, st: &RawSt) {
        let low = env().t.operations[j].args[k].low;
        let revealed = env()
            .revealed_rows
            .get(&low)
            .expect("op arg has a revealed row");
        let flat = st.flatten();
        self.ov_slice(revealed, &flat);
    }
    pub(crate) fn ov_aux_index(&mut self, j: usize, low: F, high: F) {
        let t = &env().t.operations[j].aux_index;
        self.ov(t.low, low);
        self.ov(t.high, high);
    }
    /// Table row `r >= 1`.
    pub(crate) fn ov_is_pub(&mut self, r: usize, v: F) {
        self.ov(env().t.statements_is_pub[r - 1].target, v);
    }
    pub(crate) fn ov_pub_insert_idx(&mut self, r: usize, v: F) {
        self.ov(env().t.pub_insert_idx[r - 1], v);
    }

    // ---- proving -------------------------------------------------------------------------

    fn witness(&self) -> std::result::Result<PartialWitness<F>, String> {
        let e = env();
        let mut pw = PartialWitness::<F>::new();
        e.rec
            .innercircuit_targ
            .set_targets(&mut pw, &self.input)
            .map_err(|e| e.to_string())?;
        let err = |e: anyhow::Error| e.to_string();
        assert_eq!(self.opens.len(), e.t.open_input_statements.len());
        for (t, o) in e.t.open_input_statements.iter().zip(&self.opens) {
            pw.set_target(t.input_pod_table_index, o.pod_index)
                .map_err(err)?;
            pw.set_target(t.st_index, o.st_index).map_err(err)?;
            for (ts, s) in t.proof_siblings.iter().zip_eq(&o.siblings) {
                pw.set_target_arr(&ts.elements, &s.0).map_err(err)?;
            }
            let pred = t.raw_statement.pred().expect("open rows have a predicate");
            pw.set_target_arr(&pred.elements, &o.raw.pred)
                .map_err(err)?;
            for ((ta, a), k) in t
                .raw_statement
                .args
                .iter()
                .zip_eq(&o.raw.args)
                .zip_eq(&o.raw.kinds)
            {
                pw.set_target_arr(&ta.elements, a).map_err(err)?;
                pw.set_bool_target(ta.kind.present, k[0]).map_err(err)?;
                pw.set_bool_target(ta.kind.key, k[1]).map_err(err)?;
            }
        }
        assert_eq!(self.pods.len(), e.rec.proofs_targ.len());
        for (i, pod) in self.pods.iter().enumerate() {
            pw.set_verifier_data_target(&e.rec.verifier_datas_targ[i], &pod.vd)
                .map_err(err)?;
            pw.set_proof_with_pis_target(&e.rec.proofs_targ[i], &pod.proof_with_pis())
                .map_err(err)?;
        }
        for (t, v) in &self.overrides {
            pw.target_values.insert(*t, *v);
        }
        Ok(pw)
    }

    /// Real witness generation, real proving, real verification.
    pub(crate) fn prove(&self) -> Outcome {
        let e = env();
        let _guard = PROVE_LOCK.lock().unwrap_or_else(|p| p.into_inner());
        *HINTS.write().unwrap() = self.overrides.iter().copied().collect();
        let res = catch_unwind(AssertUnwindSafe(|| {
            let pw = match self.witness() {
                Ok(pw) => pw,
                Err(s) => return Outcome::Assign(s),
            };
            let partition = match generate_partial_witness(pw, &e.data.prover_only, &e.data.common)
            {
                Ok(w) => w,
                // An honest generator could not run (e.g. it panicked on an index it does not
                // expect): the attacker's value for its outputs is missing, nothing was tested.
                Err(err) if err.to_string().contains("weren't run") => {
                    return Outcome::Panic(err.to_string())
                }
                Err(err) => return Outcome::WitnessConflict(err.to_string()),
            };
            let mut timing = TimingTree::default();
            let proof = match prove_with_partition_witness(
                &e.data.prover_only,
                &e.data.common,
                partition,
                &mut timing,
            ) {
                Ok(p) => p,
                Err(err) => return Outcome::ProveError(err.to_string()),
            };
            match e.data.verify(proof.clone()) {
                Ok(()) => Outcome::Valid(proof),
                Err(err) => Outcome::InvalidProof(err.to_string()),
            }
        }));
        HINTS.write().unwrap().clear();
        res.unwrap_or_else(|p| {
            let msg = p
                .downcast_ref::<String>()
                .cloned()
                .or_else(|| p.downcast_ref::<&str>().map(|s| s.to_string()))
                .unwrap_or_else(|| "?".into());
            Outcome::Panic(msg)
        })
    }

    /// Wrap a valid proof of this job as an input pod whose tree holds `sts`.
    pub(crate) fn as_pod(&self, proof: &ProofWithPublicInputs, sts: Vec<RawSt>) -> InPod {
        InPod {
            proof: proof.proof.clone(),
            pis: proof.public_inputs.clone(),
            vd: env().data.verifier_only.clone(),
            raw_sts: sts,
        }
    }
}

// -------------------------------------------------------------------------------------------
// Frontend glue
// -------------------------------------------------------------------------------------------

/// A `MainPodProver` that assembles the witness exactly like `Prover::prove` and keeps it
/// instead of proving it.
pub(crate) struct HProver {
    pub captured: Mutex<Option<Job>>,
}

impl MainPodProver for HProver {
    fn prove(&self, params: &Params, inputs: MainPodInputs) -> Result<Box<dyn Pod>> {
        let job = Job::from_inputs(params, inputs)?;
        *self.captured.lock().unwrap() = Some(job);
        Err(Error::custom("captured"))
    }
}

/// The honest witness for what `builder` would prove.
pub(crate) fn job_from_builder(builder: &MainPodBuilder) -> Job {
    let prover = HProver {
        captured: Mutex::new(None),
    };
    match builder.prove(&prover) {
        Err(_) => {}
        Ok(_) => unreachable!(),
    }
    let job = prover.captured.lock().unwrap().take();
    job.expect("the frontend accepted the builder (it only builds honest pods)")
}

pub(crate) fn new_builder() -> MainPodBuilder {
    let e = env();
    MainPodBuilder::new(&e.params, &e.vd_set)
}

// -------------------------------------------------------------------------------------------
// Attack matrix bookkeeping
// -------------------------------------------------------------------------------------------

/// Result of one attack: the witness, what the attacker wants a verifier to believe, and what
/// happened.
pub(crate) struct Attack {
    pub name: String,
    pub outcome: Outcome,
    /// `Some(true)`: a valid proof exists AND the verifier's rebuilt public inputs match.
    pub accepted: bool,
}

/// Run `job` and check whether a verifier expecting `claimed` accepts.
pub(crate) fn attack(name: &str, job: &Job, claimed: &[RawSt]) -> Attack {
    let outcome = job.prove();
    let accepted = outcome
        .proof()
        .map(|p| accepts(p, claimed))
        .unwrap_or(false);
    let a = Attack {
        name: name.to_string(),
        outcome,
        accepted,
    };
    println!("{}", a.line());
    a
}

impl Attack {
    pub(crate) fn line(&self) -> String {
        let verdict = match (&self.outcome, self.accepted) {
            (Outcome::Valid(_), true) => "ACCEPTED by the verifier".to_string(),
            (Outcome::Valid(_), false) => {
                "REJECTED (valid proof, but for other public inputs than claimed)".to_string()
            }
            (o, _) => o.describe(),
        };
        format!("[attack] {:<72} {}", self.name, verdict)
    }
}

/// Assert that every attack was rejected; print the whole matrix first.
pub(crate) fn assert_all_rejected(attacks: &[Attack]) {
    let bad: Vec<_> = attacks.iter().filter(|a| a.accepted).collect();
    assert!(
        bad.is_empty(),
        "attacks accepted by the verifier:\n{}",
        bad.iter().map(|a| a.line()).join("\n")
    );
    // A panic in the harness or in an honest witness generator is not a constraint: such a run
    // says nothing, and must not count as a rejection.
    let inconclusive: Vec<_> = attacks
        .iter()
        .filter(|a| matches!(a.outcome, Outcome::Panic(_) | Outcome::Assign(_)))
        .collect();
    assert!(
        inconclusive.is_empty(),
        "attacks that did not reach the constraints:\n{}",
        inconclusive.iter().map(|a| a.line()).join("\n")
    );
}
