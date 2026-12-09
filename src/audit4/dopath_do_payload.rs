//! A copy of the Digital Objects code that runs on an untrusted blob, so it can be exercised
//! here (DO can't be built from this crate). Source: `digital-objects-network` at `d653e02`,
//! `libs/payload/src/payload.rs` (`Payload::{from_bytes, to_bytes, finalized_statement}`,
//! `PayloadProof::from_bytes`, `read_elems`, `read_hashes`) and `libs/payload/src/proof.rs`
//! (`ProofParser::{parse_blob, verify_shrunk_main_pod}`).
//!
//! The logic is copied line by line. The only differences:
//! - the wrapper's circuit data is the stand-in [`super::dopath_harness::Target`] instead of the cached
//!   `shrunk_main_pod_circuit_data`;
//! - `vds_root` is passed in instead of `DEFAULT_VD_SET.root()` (which would build the whole
//!   MainPod circuit);
//! - errors are strings.

use std::{collections::HashSet, io::Read};

use plonky2::{
    field::types::{Field, Field64, PrimeField64},
    plonk::proof::{CompressedProof, CompressedProofWithPublicInputs},
    util::serialization::Buffer,
};

use super::dopath_harness::Target;
use crate::{
    backends::plonky2::{
        basetypes::{C, D, F},
        mainpod::public_inputs,
    },
    middleware::{
        containers::{Array, Set},
        CustomPredicateRef, Hash, Statement, Value,
    },
};

pub(super) const PAYLOAD_MAGIC: u16 = 0xd10b;

#[derive(Clone, Debug, PartialEq)]
pub(super) struct Payload {
    pub proof: CompressedProof<F, C, D>,
    pub tx_final: Hash,
    pub state_root: Hash,
    pub nullifiers: Vec<Hash>,
    pub created: Vec<Hash>,
}

pub(super) fn write_elems<const N: usize>(bytes: &mut Vec<u8>, elems: &[F; N]) {
    for elem in elems {
        bytes.extend_from_slice(&elem.to_canonical_u64().to_le_bytes());
    }
}

fn read_elems<const N: usize>(bytes: &mut impl Read) -> Result<[F; N], String> {
    let mut elems = [F::ZERO; N];
    let mut elem_bytes = [0; 8];
    for elem in elems.iter_mut() {
        bytes
            .read_exact(&mut elem_bytes)
            .map_err(|e| e.to_string())?;
        let n = u64::from_le_bytes(elem_bytes);
        if n >= F::ORDER {
            return Err(format!("{n} >= F::ORDER"));
        }
        *elem = F::from_canonical_u64(n);
    }
    Ok(elems)
}

pub(super) fn write_hashes(buffer: &mut Vec<u8>, hashes: &[Hash]) {
    assert!(hashes.len() <= 255);
    buffer.push(hashes.len() as u8);
    for hash in hashes {
        write_elems(buffer, &hash.0);
    }
}

fn read_hashes(bytes: &mut &[u8]) -> Result<Vec<Hash>, String> {
    let len = {
        let mut buffer = [0; 1];
        bytes.read_exact(&mut buffer).map_err(|e| e.to_string())?;
        u8::from_le_bytes(buffer)
    };
    let mut hashes = Vec::with_capacity(len as usize);
    for _ in 0..len {
        hashes.push(Hash(read_elems(bytes)?));
    }
    Ok(hashes)
}

impl Payload {
    /// `Payload::finalized_statement`.
    pub(super) fn finalized_statement(&self, predicate: CustomPredicateRef) -> Statement {
        let hashes_to_set = |hashes: &[Hash]| {
            Set::new(
                hashes
                    .iter()
                    .map(|hash| Value::from(*hash))
                    .collect::<HashSet<_>>(),
            )
        };
        Statement::Custom(
            predicate,
            vec![
                Value::from(self.state_root).into(),
                Value::from(self.tx_final).into(),
                Value::from(hashes_to_set(&self.nullifiers)).into(),
                Value::from(hashes_to_set(&self.created)).into(),
            ],
        )
    }

    /// `Payload::to_bytes`, with the proof given as bytes so a test can supply any encoding.
    pub(super) fn to_bytes_with(&self, proof_bytes: &[u8]) -> Vec<u8> {
        let mut buffer = Vec::new();
        buffer.extend_from_slice(&PAYLOAD_MAGIC.to_le_bytes());
        buffer.push(0); // ProofType::Plonky2
        buffer.extend_from_slice(proof_bytes);
        write_elems(&mut buffer, &self.tx_final.0);
        write_elems(&mut buffer, &self.state_root.0);
        write_hashes(&mut buffer, &self.nullifiers);
        write_hashes(&mut buffer, &self.created);
        buffer
    }

    pub(super) fn to_bytes(&self) -> Vec<u8> {
        self.to_bytes_with(&super::dopath_harness::ser(&self.proof))
    }

    /// `Payload::from_bytes` (with `PayloadProof::from_bytes` inlined).
    pub(super) fn from_bytes(bytes: &[u8], t: &Target) -> Result<Self, String> {
        let mut bytes = bytes;
        let magic = {
            let mut buffer = [0; 2];
            bytes.read_exact(&mut buffer).map_err(|e| e.to_string())?;
            u16::from_le_bytes(buffer)
        };
        if magic != PAYLOAD_MAGIC {
            return Err(format!("Invalid payload magic: {magic:04x}"));
        }
        let (type_byte, rest) = bytes
            .split_first()
            .ok_or("payload is missing the proof type")?;
        if *type_byte != 0 {
            return Err(format!("unsupported PROOF_TYPE {type_byte}"));
        }
        let mut buffer = Buffer::new(rest);
        let proof = plonky2::util::serialization::Read::read_compressed_proof::<F, C, D>(
            &mut buffer,
            &t.data.common,
        )
        .map_err(|e| format!("read_compressed_proof: {e}"))?;
        let len = buffer.pos() + 1;
        bytes = &bytes[len..];
        let tx_final = Hash(read_elems(&mut bytes)?);
        let state_root = Hash(read_elems(&mut bytes)?);
        let nullifiers = read_hashes(&mut bytes)?;
        let created = read_hashes(&mut bytes)?;
        Ok(Self {
            proof,
            tx_final,
            state_root,
            nullifiers,
            created,
        })
    }
}

/// The 9 public inputs DO rebuilds for a statement: `ProofParser::verify_shrunk_main_pod`.
pub(super) fn expected_public_inputs(st: &Statement, vds_root: Hash) -> Vec<F> {
    let sts_root = Array::new(vec![Value::from(st.hash())]).commitment();
    public_inputs(sts_root, vds_root, true)
}

/// `ProofParser::parse_blob`: `Ok(None)` when the bytes don't decode, `Err` when the proof
/// doesn't verify, `Ok(Some(payload))` when it does.
pub(super) fn parse_blob(
    t: &Target,
    pred: &CustomPredicateRef,
    vds_root: Hash,
    blob_bytes: &[u8],
) -> Result<Option<Payload>, String> {
    let payload = match Payload::from_bytes(blob_bytes, t) {
        Ok(p) => p,
        Err(_) => return Ok(None),
    };
    let statement = payload.finalized_statement(pred.clone());
    let public_inputs = expected_public_inputs(&statement, vds_root);
    let proof_with_pis = CompressedProofWithPublicInputs {
        proof: payload.proof.clone(),
        public_inputs,
    };
    let proof = proof_with_pis
        .decompress(&t.data.verifier_only.circuit_digest, &t.data.common)
        .map_err(|e| format!("decompress proof: {e}"))?;
    t.data
        .verifier_data()
        .verify(proof)
        .map_err(|e| format!("proof verification failed: {e}"))?;
    Ok(Some(payload))
}

/// DO's `TxFinalized` predicate, compiled from the txlib sources copied in `src/audit3`
/// (`libs/txlib/src/predicates/mod.rs::module`).
pub(super) fn tx_finalized_pred() -> CustomPredicateRef {
    use crate::{lang::load_module, middleware::Params};
    let params = Params::default();
    let events = std::sync::Arc::new(
        load_module(
            include_str!("../audit3/do_tx_events.podlang"),
            "txev",
            &params,
            &[],
        )
        .unwrap(),
    );
    let h = format!("{:#}", events.batch.id());
    let txlib = load_module(
        &include_str!("../audit3/do_txlib.podlang").replace("0xTX_EVENTS_MODULE_HASH", &h),
        "tx",
        &params,
        std::slice::from_ref(&events),
    )
    .unwrap();
    txlib.predicate_ref_by_name("TxFinalized").unwrap()
}
