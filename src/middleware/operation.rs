use std::{fmt, iter};

use itertools::Itertools;
use log::error;
use plonky2::field::types::Field;
use serde::{Deserialize, Serialize};

use crate::{
    backends::plonky2::primitives::{
        ec::{curve::GROUP_ORDER, schnorr::Signature},
        merkletree::{self, MerkleProof, MerkleTreeOp, MerkleTreeStateTransitionProof},
    },
    middleware::{
        hash_values, normalize_statement, AnchoredKey, CustomPredicate, CustomPredicateRef, Error,
        Hash, Key, MiddlewareInnerError, NativePredicate, Params, Predicate, PredicateOrWildcard,
        Result, Statement, StatementArg, StatementTmpl, StatementTmplArg, ToFields, Value,
        ValueRef, Wildcard, BASE_PARAMS, F,
    },
};

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum OperationType {
    Native(NativeOperation),
    Custom(CustomPredicateRef),
}

#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct InputPodOpenStatement {
    pub pod_index: usize,
    pub vd_hash: Hash,
    pub sts_root: Hash,
    pub st_index: usize,
    pub proof: MerkleProof,
    pub raw_statement: Statement,
}

#[derive(Clone, Debug, PartialEq)]
pub enum OperationAux {
    None,
    MerkleProof(MerkleProof),
    MerkleTreeStateTransitionProof(MerkleTreeStateTransitionProof),
    OpenInputStatement(InputPodOpenStatement),
    Signature(Signature),
}

impl fmt::Display for OperationAux {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Self::None => write!(f, "<no aux>")?,
            Self::MerkleProof(pf) => write!(f, "merkle_proof({})", pf)?,
            // TODO: Make this look nicer.
            Self::MerkleTreeStateTransitionProof(pf) => {
                write!(f, "merkle_tree_state_transition_proof({:?})", pf)?
            }
            Self::OpenInputStatement(InputPodOpenStatement {
                pod_index,
                vd_hash,
                sts_root,
                st_index,
                proof,
                raw_statement,
            }) => write!(
                f,
                "pod_input_merkle_proof({}, {}, {}, {}, {:?}, {})",
                pod_index, vd_hash, sts_root, st_index, proof, raw_statement
            )?,
            Self::Signature(sig) => write!(f, "signature({:?})", sig)?,
        }
        Ok(())
    }
}

impl ToFields for OperationType {
    /// Encoding:
    /// - Native(native_op) => `[1, [native_op], 0, 0, 0, 0]`
    /// - Custom(batch, index) => `[3, [batch.id], index]`
    fn to_fields(&self) -> Vec<F> {
        let mut fields: Vec<F> = match self {
            Self::Native(p) => iter::once(F::from_canonical_u64(1))
                .chain(p.to_fields())
                .collect(),
            Self::Custom(CustomPredicateRef { batch, index }) => {
                iter::once(F::from_canonical_u64(3))
                    .chain(batch.id().0)
                    .chain(iter::once(F::from_canonical_usize(*index)))
                    .collect()
            }
        };
        fields.resize_with(Params::operation_type_size(), || F::from_canonical_u64(0));
        fields
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, std::hash::Hash, Serialize, Deserialize)]
pub enum NativeOperation {
    None = 0,
    EqualFromEntries = 2,
    NotEqualFromEntries = 3,
    LtEqFromEntries = 4,
    LtFromEntries = 5,
    TransitiveEqualFromStatements = 6,
    LtToNotEqual = 7,
    ContainsFromEntries = 8,
    NotContainsFromEntries = 9,
    SumFromEntries = 10,
    ProductFromEntries = 11,
    MaxFromEntries = 12,
    HashFromEntries = 13,
    PublicKeyFromEntries = 14,
    SignedByFromEntries = 15,
    ContainerInsertFromEntries = 16,
    ContainerUpdateFromEntries = 17,
    ContainerDeleteFromEntries = 18,
    ReplaceValueWithEntry = 19,
    OpenInputStatement = 20,

    // Syntactic sugar operations.  These operations are not supported by the backend.  The
    // frontend compiler is responsible of translating these operations into the operations above.
    DictContainsFromEntries = 1001,
    DictNotContainsFromEntries = 1002,
    SetContainsFromEntries = 1003,
    SetNotContainsFromEntries = 1004,
    ArrayContainsFromEntries = 1005,
    GtEqFromEntries = 1006,
    GtFromEntries = 1007,
    GtToNotEqual = 1008,
    DictInsertFromEntries = 1009,
    DictUpdateFromEntries = 1010,
    DictDeleteFromEntries = 1011,
    SetInsertFromEntries = 1012,
    SetDeleteFromEntries = 1013,
    ArrayUpdateFromEntries = 1014,
}

impl NativeOperation {
    pub fn is_syntactic_sugar(self) -> bool {
        (self as usize) >= 1000
    }
}

impl ToFields for NativeOperation {
    fn to_fields(&self) -> Vec<F> {
        vec![F::from_canonical_u64(*self as u64)]
    }
}

impl OperationType {
    /// Gives the type of predicate that the operation will output, if known.
    /// Some operations may output any predicate, so output_predicate returns None on those cases.
    pub fn output_predicate(&self) -> Option<Predicate> {
        match self {
            OperationType::Native(native_op) => match native_op {
                NativeOperation::None => Some(Predicate::Native(NativePredicate::None)),
                NativeOperation::OpenInputStatement => None,
                NativeOperation::EqualFromEntries => {
                    Some(Predicate::Native(NativePredicate::Equal))
                }
                NativeOperation::NotEqualFromEntries => {
                    Some(Predicate::Native(NativePredicate::NotEqual))
                }
                NativeOperation::LtEqFromEntries => Some(Predicate::Native(NativePredicate::LtEq)),
                NativeOperation::LtFromEntries => Some(Predicate::Native(NativePredicate::Lt)),
                NativeOperation::TransitiveEqualFromStatements => {
                    Some(Predicate::Native(NativePredicate::Equal))
                }
                NativeOperation::LtToNotEqual => Some(Predicate::Native(NativePredicate::NotEqual)),
                NativeOperation::ContainsFromEntries => {
                    Some(Predicate::Native(NativePredicate::Contains))
                }
                NativeOperation::NotContainsFromEntries => {
                    Some(Predicate::Native(NativePredicate::NotContains))
                }
                NativeOperation::SumFromEntries => Some(Predicate::Native(NativePredicate::Sum)),
                NativeOperation::ProductFromEntries => {
                    Some(Predicate::Native(NativePredicate::Product))
                }
                NativeOperation::MaxFromEntries => Some(Predicate::Native(NativePredicate::Max)),
                NativeOperation::HashFromEntries => Some(Predicate::Native(NativePredicate::Hash)),
                NativeOperation::PublicKeyFromEntries => {
                    Some(Predicate::Native(NativePredicate::PublicKey))
                }
                NativeOperation::SignedByFromEntries => {
                    Some(Predicate::Native(NativePredicate::SignedBy))
                }
                NativeOperation::ContainerInsertFromEntries => {
                    Some(Predicate::Native(NativePredicate::ContainerInsert))
                }
                NativeOperation::ContainerUpdateFromEntries => {
                    Some(Predicate::Native(NativePredicate::ContainerUpdate))
                }
                NativeOperation::ContainerDeleteFromEntries => {
                    Some(Predicate::Native(NativePredicate::ContainerDelete))
                }
                NativeOperation::ReplaceValueWithEntry => None,
                no => unreachable!("Unexpected syntactic sugar op {:?}", no),
            },
            OperationType::Custom(cpr) => Some(Predicate::Custom(cpr.clone())),
        }
    }
}

// TODO: Refine this enum.
#[derive(Clone, Debug, PartialEq)]
pub enum Operation {
    None,
    EqualFromEntries(Statement, Statement),
    NotEqualFromEntries(Statement, Statement),
    LtEqFromEntries(Statement, Statement),
    LtFromEntries(Statement, Statement),
    TransitiveEqualFromStatements(Statement, Statement),
    LtToNotEqual(Statement),
    ContainsFromEntries(
        /* root  */ Statement,
        /* key   */ Statement,
        /* value */ Statement,
        /* proof */ MerkleProof,
    ),
    NotContainsFromEntries(
        /* root  */ Statement,
        /* key   */ Statement,
        /* proof */ MerkleProof,
    ),
    SumFromEntries(Statement, Statement, Statement),
    ProductFromEntries(Statement, Statement, Statement),
    MaxFromEntries(Statement, Statement, Statement),
    HashFromEntries(Statement, Statement, Statement),
    PublicKeyFromEntries(Statement, Statement),
    SignedByFromEntries(Statement, Statement, Signature),
    ContainerInsertFromEntries(
        /* old_root */ Statement,
        /*  key    */ Statement,
        /*  value  */ Statement,
        /* new_root */ Statement,
        /*  proof  */ MerkleTreeStateTransitionProof,
    ),
    ContainerUpdateFromEntries(
        /* old_root */ Statement,
        /*  key    */ Statement,
        /*  value  */ Statement,
        /* new_root */ Statement,
        /*  proof  */ MerkleTreeStateTransitionProof,
    ),
    ContainerDeleteFromEntries(
        /* old_root */ Statement,
        /*  key    */ Statement,
        /* new_root */ Statement,
        /*  proof  */ MerkleTreeStateTransitionProof,
    ),
    ReplaceValueWithEntry(
        /* Contains/None len=max_statement_args */ Vec<Statement>,
        /* to copy */ Statement,
    ),
    OpenInputStatement(InputPodOpenStatement),
    Custom(CustomPredicateRef, Vec<Statement>),
}

pub(crate) fn sum_op(x: i64, y: i64) -> Result<i64> {
    x.checked_add(y)
        .ok_or_else(|| Error::custom("addition overflow".to_string()))
}

pub(crate) fn prod_op(x: i64, y: i64) -> Result<i64> {
    x.checked_mul(y)
        .ok_or_else(|| Error::custom("multiplication overflow".to_string()))
}

pub(crate) fn max_op(x: i64, y: i64) -> Result<i64> {
    Ok(x.max(y))
}

pub(crate) fn hash_op(x: Value, y: Value) -> Value {
    Value::from(hash_values(&[x, y]))
}

fn ok_or_type_err<T>(o: Option<T>, v: &Value, typ: &'static str) -> Result<T> {
    o.ok_or_else(|| Error::custom(format!("{v} type is not {typ}")))
}

impl Operation {
    pub(crate) fn as_open_input_statement(&self) -> Option<&InputPodOpenStatement> {
        match self {
            Self::OpenInputStatement(data) => Some(data),
            _ => None,
        }
    }

    pub(crate) fn is_open_input_statement(&self) -> bool {
        self.as_open_input_statement().is_some()
    }

    pub fn op_type(&self) -> OperationType {
        type OT = OperationType;
        use NativeOperation::*;
        match self {
            Self::None => OT::Native(None),
            Self::EqualFromEntries(_, _) => OT::Native(EqualFromEntries),
            Self::NotEqualFromEntries(_, _) => OT::Native(NotEqualFromEntries),
            Self::LtEqFromEntries(_, _) => OT::Native(LtEqFromEntries),
            Self::LtFromEntries(_, _) => OT::Native(LtFromEntries),
            Self::TransitiveEqualFromStatements(_, _) => OT::Native(TransitiveEqualFromStatements),
            Self::LtToNotEqual(_) => OT::Native(LtToNotEqual),
            Self::ContainsFromEntries(_, _, _, _) => OT::Native(ContainsFromEntries),
            Self::NotContainsFromEntries(_, _, _) => OT::Native(NotContainsFromEntries),
            Self::SumFromEntries(_, _, _) => OT::Native(SumFromEntries),
            Self::ProductFromEntries(_, _, _) => OT::Native(ProductFromEntries),
            Self::MaxFromEntries(_, _, _) => OT::Native(MaxFromEntries),
            Self::HashFromEntries(_, _, _) => OT::Native(HashFromEntries),
            Self::PublicKeyFromEntries(_, _) => OT::Native(PublicKeyFromEntries),
            Self::SignedByFromEntries(_, _, _) => OT::Native(SignedByFromEntries),
            Self::ContainerInsertFromEntries(_, _, _, _, _) => {
                OT::Native(ContainerInsertFromEntries)
            }
            Self::ContainerUpdateFromEntries(_, _, _, _, _) => {
                OT::Native(ContainerUpdateFromEntries)
            }
            Self::ContainerDeleteFromEntries(_, _, _, _) => OT::Native(ContainerDeleteFromEntries),
            Self::ReplaceValueWithEntry(_, _) => OT::Native(ReplaceValueWithEntry),
            Self::OpenInputStatement { .. } => OT::Native(OpenInputStatement),
            Self::Custom(cpr, _) => OT::Custom(cpr.clone()),
        }
    }

    pub fn args(&self) -> Vec<Statement> {
        match self.clone() {
            Self::None => vec![],
            Self::EqualFromEntries(s1, s2) => vec![s1, s2],
            Self::NotEqualFromEntries(s1, s2) => vec![s1, s2],
            Self::LtEqFromEntries(s1, s2) => vec![s1, s2],
            Self::LtFromEntries(s1, s2) => vec![s1, s2],
            Self::TransitiveEqualFromStatements(s1, s2) => vec![s1, s2],
            Self::LtToNotEqual(s) => vec![s],
            Self::ContainsFromEntries(s1, s2, s3, _pf) => vec![s1, s2, s3],
            Self::NotContainsFromEntries(s1, s2, _pf) => vec![s1, s2],
            Self::SumFromEntries(s1, s2, s3) => vec![s1, s2, s3],
            Self::ProductFromEntries(s1, s2, s3) => vec![s1, s2, s3],
            Self::MaxFromEntries(s1, s2, s3) => vec![s1, s2, s3],
            Self::HashFromEntries(s1, s2, s3) => vec![s1, s2, s3],
            Self::PublicKeyFromEntries(s1, s2) => vec![s1, s2],
            Self::SignedByFromEntries(s1, s2, _sig) => vec![s1, s2],
            Self::ContainerInsertFromEntries(s1, s2, s3, s4, _pf) => vec![s1, s2, s3, s4],
            Self::ContainerUpdateFromEntries(s1, s2, s3, s4, _pf) => vec![s1, s2, s3, s4],
            Self::ContainerDeleteFromEntries(s1, s2, s3, _pf) => vec![s1, s2, s3],
            Self::ReplaceValueWithEntry(args, s) => {
                let mut sts = args;
                sts.push(s);
                sts
            }
            Self::OpenInputStatement { .. } => vec![],
            Self::Custom(_, args) => args,
        }
    }

    /// Extracts auxiliary data from operation.
    pub fn aux(&self) -> OperationAux {
        match self {
            Self::ContainsFromEntries(_, _, _, mp) => OperationAux::MerkleProof(mp.clone()),
            Self::NotContainsFromEntries(_, _, mp) => OperationAux::MerkleProof(mp.clone()),
            _ => OperationAux::None,
        }
    }

    /// Forms operation from op-code and arguments.
    pub fn op(op_code: OperationType, args: &[Statement], aux: &OperationAux) -> Result<Self> {
        type OA = OperationAux;
        type NO = NativeOperation;
        Ok(match op_code {
            OperationType::Native(o) => match (o, &args, aux.clone()) {
                (NO::None, &[], OA::None) => Self::None,
                (NO::EqualFromEntries, &[s1, s2], OA::None) => {
                    Self::EqualFromEntries(s1.clone(), s2.clone())
                }
                (NO::NotEqualFromEntries, &[s1, s2], OA::None) => {
                    Self::NotEqualFromEntries(s1.clone(), s2.clone())
                }
                (NO::LtEqFromEntries, &[s1, s2], OA::None) => {
                    Self::LtEqFromEntries(s1.clone(), s2.clone())
                }
                (NO::LtFromEntries, &[s1, s2], OA::None) => {
                    Self::LtFromEntries(s1.clone(), s2.clone())
                }
                (NO::ContainsFromEntries, &[s1, s2, s3], OA::MerkleProof(pf)) => {
                    Self::ContainsFromEntries(s1.clone(), s2.clone(), s3.clone(), pf)
                }
                (NO::NotContainsFromEntries, &[s1, s2], OA::MerkleProof(pf)) => {
                    Self::NotContainsFromEntries(s1.clone(), s2.clone(), pf)
                }
                (NO::SumFromEntries, &[s1, s2, s3], OA::None) => {
                    Self::SumFromEntries(s1.clone(), s2.clone(), s3.clone())
                }
                (NO::ProductFromEntries, &[s1, s2, s3], OA::None) => {
                    Self::ProductFromEntries(s1.clone(), s2.clone(), s3.clone())
                }
                (NO::MaxFromEntries, &[s1, s2, s3], OA::None) => {
                    Self::MaxFromEntries(s1.clone(), s2.clone(), s3.clone())
                }
                (NO::HashFromEntries, &[s1, s2, s3], OA::None) => {
                    Self::HashFromEntries(s1.clone(), s2.clone(), s3.clone())
                }
                (NO::PublicKeyFromEntries, &[s1, s2], OA::None) => {
                    Self::PublicKeyFromEntries(s1.clone(), s2.clone())
                }
                (NO::SignedByFromEntries, &[s1, s2], OA::Signature(sig)) => {
                    Self::SignedByFromEntries(s1.clone(), s2.clone(), sig)
                }
                (
                    NO::ContainerInsertFromEntries,
                    &[s1, s2, s3, s4],
                    OA::MerkleTreeStateTransitionProof(pf),
                ) => Self::ContainerInsertFromEntries(
                    s1.clone(),
                    s2.clone(),
                    s3.clone(),
                    s4.clone(),
                    pf,
                ),
                (
                    NO::ContainerUpdateFromEntries,
                    &[s1, s2, s3, s4],
                    OA::MerkleTreeStateTransitionProof(pf),
                ) => Self::ContainerUpdateFromEntries(
                    s1.clone(),
                    s2.clone(),
                    s3.clone(),
                    s4.clone(),
                    pf,
                ),
                (
                    NO::ContainerDeleteFromEntries,
                    &[s1, s2, s3],
                    OA::MerkleTreeStateTransitionProof(pf),
                ) => Self::ContainerDeleteFromEntries(s1.clone(), s2.clone(), s3.clone(), pf),
                (NO::ReplaceValueWithEntry, args, OA::None) => {
                    let mut args = args.to_vec();
                    if args.len() != BASE_PARAMS.max_statement_args + 1 {
                        return Err(Error::custom(format!(
                            "ReplaceValueWithEntry requires exactly {} args but {} were found",
                            BASE_PARAMS.max_statement_args + 1,
                            args.len()
                        )));
                    }
                    let st = args.pop().expect("valid vec len");
                    Self::ReplaceValueWithEntry(args, st)
                }
                (NO::OpenInputStatement, &[], OA::OpenInputStatement(input_pod_open_statement)) => {
                    Self::OpenInputStatement(input_pod_open_statement)
                }
                _ => Err(Error::custom(format!(
                    "Ill-formed operation {:?} with {} arguments {:?} and aux {:?}.",
                    op_code,
                    args.len(),
                    args,
                    aux
                )))?,
            },
            OperationType::Custom(cpr) => Self::Custom(cpr, args.to_vec()),
        })
    }

    /// Checks the given operation against a statement, and prints information if the check does not pass
    pub fn check_and_log(&self, params: &Params, output_statement: &Statement) -> Result<bool> {
        let valid: bool = self.check(params, output_statement)?;
        if !valid {
            error!("Check failed on the following statement");
            error!("{}", output_statement);
        }
        Ok(valid)
    }

    pub(crate) fn check_int_fn(
        lhs: &Value,
        rhs: &Value,
        result: &Value,
        f: impl FnOnce(i64, i64) -> Result<i64>,
    ) -> Result<bool> {
        let ilhs = ok_or_type_err(lhs.as_int(), lhs, "Int")?;
        let irhs = ok_or_type_err(rhs.as_int(), rhs, "Int")?;
        let iresult = ok_or_type_err(result.as_int(), result, "Int")?;
        Ok(iresult == f(irhs, ilhs)?)
    }

    pub(crate) fn check_public_key(sk: &Value, pk: &Value) -> Result<bool> {
        let sk = ok_or_type_err(sk.as_secret_key(), sk, "SecretKey")?;
        let pk = ok_or_type_err(pk.as_public_key(), pk, "PublicKey")?;
        Ok(sk.0 < *GROUP_ORDER && pk == sk.public_key())
    }

    pub(crate) fn check_signed_by(msg: &Value, pk: &Value, sig: &Signature) -> Result<bool> {
        let pk = ok_or_type_err(pk.as_public_key(), pk, "PublicKey")?;
        Ok(sig.verify(pk, msg.raw()))
    }

    fn check_replace_value_with_entry(
        entries: &[Statement],
        st_in: &Statement,
        expected_st_out: &Statement,
    ) -> Result<bool> {
        if entries.len() != BASE_PARAMS.max_statement_args {
            return Ok(false);
        }
        let args = iter::zip(st_in.args(), entries)
            .map(|(arg_in, entry)| match (arg_in, entry) {
                (arg_in, Statement::None) => Ok(arg_in),
                (
                    StatementArg::Literal(v_in),
                    Statement::Contains(
                        ValueRef::Literal(root),
                        ValueRef::Literal(key),
                        ValueRef::Literal(v),
                    ),
                ) if v == &v_in => {
                    root_key_to_ak(root, key)
                        .map(StatementArg::Key)
                        .ok_or_else(|| {
                            Error::custom("ReplaceValueWithEntry: key must be a string or integer")
                        })
                }
                _ => Err(Error::custom(
                    "invalid statement argument in ReplaceValueWithEntry",
                )),
            })
            .collect::<Result<Vec<_>>>()?;

        let st_out = Statement::from_args(st_in.predicate(), args)?;
        Ok(&st_out == expected_st_out)
    }

    /// Checks the given operation against a statement.
    pub fn check(&self, params: &Params, output_statement: &Statement) -> Result<bool> {
        use Statement::*;
        let deduction_err = || Error::invalid_deduction(self.clone(), output_statement.clone());
        let val = |v, s| value_from_op(s, v).ok_or_else(deduction_err);
        let int_val = |v, s| {
            let v_op = value_from_op(s, v).ok_or_else(deduction_err)?;
            match v_op.as_int() {
                Some(i) => Ok(i),
                _ => Err(deduction_err()),
            }
        };
        let b = match (self, output_statement) {
            (Self::None, None) => true,
            (Self::EqualFromEntries(s1, s2), Equal(v3, v4)) => val(v3, s1)? == val(v4, s2)?,
            (Self::NotEqualFromEntries(s1, s2), NotEqual(v3, v4)) => val(v3, s1)? != val(v4, s2)?,
            (Self::LtEqFromEntries(s1, s2), LtEq(v3, v4)) => int_val(v3, s1)? <= int_val(v4, s2)?,
            (Self::LtFromEntries(s1, s2), Lt(v3, v4)) => int_val(v3, s1)? < int_val(v4, s2)?,
            (
                Self::ContainsFromEntries(root_s, key_s, val_s, pf),
                Contains(root_v, key_v, val_v),
            ) => {
                let root = val(root_v, root_s)?;
                let key = val(key_v, key_s)?;
                let value = val(val_v, val_s)?;
                merkletree::verify(root.raw().into(), pf, &key.raw(), &value.raw())?;
                true
            }
            (Self::NotContainsFromEntries(root_s, key_s, pf), NotContains(root_v, key_v)) => {
                let root = val(root_v, root_s)?;
                let key = val(key_v, key_s)?;
                merkletree::verify_nonexistence(root.raw().into(), pf, &key.raw())?;
                true
            }
            (
                Self::TransitiveEqualFromStatements(Equal(ak1, ak2), Equal(ak3, ak4)),
                Equal(ak5, ak6),
            ) => ak2 == ak3 && ak5 == ak1 && ak6 == ak4,
            (Self::LtToNotEqual(Lt(ak1, ak2)), NotEqual(ak3, ak4)) => ak1 == ak3 && ak2 == ak4,
            (Self::SumFromEntries(s1, s2, s3), Sum(v1, v2, v3)) => {
                Self::check_int_fn(&val(v1, s1)?, &val(v2, s2)?, &val(v3, s3)?, sum_op)?
            }
            (Self::ProductFromEntries(s1, s2, s3), Product(v1, v2, v3)) => {
                Self::check_int_fn(&val(v1, s1)?, &val(v2, s2)?, &val(v3, s3)?, prod_op)?
            }
            (Self::MaxFromEntries(s1, s2, s3), Max(v1, v2, v3)) => {
                Self::check_int_fn(&val(v1, s1)?, &val(v2, s2)?, &val(v3, s3)?, max_op)?
            }
            (Self::HashFromEntries(s1, s2, s3), Hash(v1, v2, v3)) => {
                val(v3, s3)? == hash_op(val(v1, s1)?, val(v2, s2)?)
            }
            (Self::PublicKeyFromEntries(s1, s2), PublicKey(v1, v2)) => {
                Self::check_public_key(&val(v1, s1)?, &val(v2, s2)?)?
            }
            (Self::SignedByFromEntries(msg_s, pk_s, sig), SignedBy(msg_v, pk_v)) => {
                Self::check_signed_by(&val(msg_v, msg_s)?, &val(pk_v, pk_s)?, sig)?
            }
            (
                Self::ContainerInsertFromEntries(old_root_s, key_s, val_s, new_root_s, pf),
                ContainerInsert(old_root_v, key_v, val_v, new_root_v),
            ) => {
                let old_root = val(old_root_v, old_root_s)?;
                let new_root = val(new_root_v, new_root_s)?;
                let key = val(key_v, key_s)?;
                let value = val(val_v, val_s)?;
                (pf.op == MerkleTreeOp::Insert
                    && Value::from(pf.old_root) == old_root
                    && Value::from(pf.new_root) == new_root
                    && pf.op_key == key.raw()
                    && pf.op_value == value.raw())
                .then_some(())
                .ok_or(Error::custom(
                    "The provided Merkle tree state transition proof does not match the claim.",
                ))?;
                merkletree::verify_state_transition(pf)?;
                true
            }
            (
                Self::ContainerUpdateFromEntries(old_root_s, key_s, val_s, new_root_s, pf),
                ContainerUpdate(old_root_v, key_v, val_v, new_root_v),
            ) => {
                let old_root = val(old_root_v, old_root_s)?;
                let new_root = val(new_root_v, new_root_s)?;
                let key = val(key_v, key_s)?;
                let value = val(val_v, val_s)?;
                (pf.op == MerkleTreeOp::Update
                    && Value::from(pf.old_root) == old_root
                    && Value::from(pf.new_root) == new_root
                    && pf.op_key == key.raw()
                    && pf.op_value == value.raw())
                .then_some(())
                .ok_or(Error::custom(
                    "The provided Merkle tree state transition proof does not match the claim.",
                ))?;
                merkletree::verify_state_transition(pf)?;
                true
            }
            (
                Self::ContainerDeleteFromEntries(old_root_s, key_s, new_root_s, pf),
                ContainerDelete(old_root_v, key_v, new_root_v),
            ) => {
                let old_root = val(old_root_v, old_root_s)?;
                let new_root = val(new_root_v, new_root_s)?;
                let key = val(key_v, key_s)?;
                (pf.op == MerkleTreeOp::Delete
                    && Value::from(pf.old_root) == old_root
                    && Value::from(pf.new_root) == new_root
                    && pf.op_key == key.raw())
                .then_some(())
                .ok_or(Error::custom(
                    "The provided Merkle tree state transition proof does not match the claim.",
                ))?;
                merkletree::verify_state_transition(pf)?;
                true
            }
            (Self::Custom(CustomPredicateRef { batch, index }, args), Custom(cpr, s_args))
                if batch == &cpr.batch && index == &cpr.index =>
            {
                // The custom operation outputs statements with literal arguments.  They can be
                // replaced by references later with ReplaceValueWithEntry.
                let s_args = s_args
                    .iter()
                    .map(|arg| match arg {
                        ValueRef::Literal(v) => Ok(v.clone()),
                        _ => Err(deduction_err()),
                    })
                    .collect::<Result<Vec<_>>>()?;
                check_custom_pred(params, cpr, args, &s_args).map(|_| true)?
            }
            (Self::ReplaceValueWithEntry(entries, st_in), st_out) => {
                Self::check_replace_value_with_entry(entries, st_in, st_out)?
            }
            (Self::OpenInputStatement(data), st) => {
                let st0 = normalize_statement(&data.raw_statement, data.vd_hash);
                if st != &st0 {
                    return Err(deduction_err());
                }
                let raw_st_hash = data.raw_statement.hash();
                merkletree::verify(
                    data.sts_root,
                    &data.proof,
                    &Value::from(data.st_index as i64).raw(),
                    &raw_st_hash.raw(),
                )
                .is_ok()
            }
            _ => return Err(deduction_err()),
        };
        Ok(b)
    }
}

// Check that the value `v` at wildcard `wc` exists in the map or set it.
fn wc_check_or_set(v: Value, wc: &Wildcard, wildcard_map: &mut [Option<Value>]) -> Result<()> {
    if wc.index >= wildcard_map.len() {
        return Err(Error::max_length(
            "wildcard index in template argument".to_string(),
            wc.index,
            wildcard_map.len().checked_sub(1).unwrap_or(0),
        ));
    }
    if let Some(prev) = &wildcard_map[wc.index] {
        if *prev != v {
            return Err(Error::invalid_wildcard_assignment(
                wc.clone(),
                v,
                prev.clone(),
            ));
        }
    } else {
        wildcard_map[wc.index] = Some(v);
    }
    Ok(())
}

/// Check that a StatementArg follows a StatementTmplArg based on the currently mapped wildcards.
/// Update the wildcard map with newly found wildcards.
pub fn check_st_tmpl(
    st_tmpl_arg: &StatementTmplArg,
    st_arg: &StatementArg,
    // Map from wildcards to values that we have seen so far.
    wildcard_map: &mut [Option<Value>],
) -> Result<()> {
    match (st_tmpl_arg, st_arg) {
        (StatementTmplArg::None, StatementArg::None) => Ok(()),
        (StatementTmplArg::Literal(lhs), StatementArg::Literal(rhs)) if lhs == rhs => Ok(()),
        (
            StatementTmplArg::AnchoredKey(root_wc, key_tmpl),
            StatementArg::Key(AnchoredKey { root, key }),
        ) => {
            let root_ok = wc_check_or_set(Value::from(*root), root_wc, wildcard_map);
            root_ok.and_then(|_| {
                (key_tmpl == key).then_some(()).ok_or(
                    Error::mismatched_anchored_key_in_statement_tmpl_arg(
                        root_wc.clone(),
                        *root,
                        key_tmpl.clone(),
                        key.clone(),
                    ),
                )
            })
        }
        (StatementTmplArg::Wildcard(wc), StatementArg::Literal(v)) => {
            wc_check_or_set(v.clone(), wc, wildcard_map)
        }
        (StatementTmplArg::SelfPredicateHash(_), _) => {
            unreachable!(
                "SelfPredicateHash should be normalized to Literal before template matching"
            )
        }
        _ => Err(Error::mismatched_statement_tmpl_arg(
            st_tmpl_arg.clone(),
            st_arg.clone(),
        )),
    }
}

pub fn fill_wildcard_values(
    pred: &CustomPredicate,
    args: &[Statement],
    wildcard_map: &mut [Option<Value>],
) -> Result<()> {
    for (st_tmpl, st) in pred.statements.iter().zip(args) {
        if let PredicateOrWildcard::Wildcard(wc) = &st_tmpl.pred_or_wc {
            wc_check_or_set(Value::from(st.predicate().hash()), wc, wildcard_map)?;
        }
        let st_args = st.args();

        for (st_tmpl_arg, st_arg) in st_tmpl.args.iter().zip(&st_args) {
            if let Err(st_tmpl_check_error) = check_st_tmpl(st_tmpl_arg, st_arg, wildcard_map) {
                return Err(Error::statements_dont_match(
                    st.clone(),
                    st_tmpl.clone(),
                    wildcard_map.to_vec(),
                    st_tmpl_check_error,
                ));
            }
        }
        let st_args = st.args();

        for (st_tmpl_arg, st_arg) in st_tmpl.args.iter().zip(&st_args) {
            if let Err(st_tmpl_check_error) = check_st_tmpl(st_tmpl_arg, st_arg, wildcard_map) {
                return Err(Error::statements_dont_match(
                    st.clone(),
                    st_tmpl.clone(),
                    wildcard_map.to_vec(),
                    st_tmpl_check_error,
                ));
            }
        }
    }
    Ok(())
}

pub fn wildcard_values_from_op_st(
    params: &Params,
    pred: &CustomPredicate,
    op_args: &[Statement],
    resolved_st_args: &[Value],
) -> Result<Vec<Value>> {
    let mut wildcard_map = resolved_st_args
        .iter()
        .map(|v| Some(v.clone()))
        .chain(core::iter::repeat(None))
        .take(params.max_custom_predicate_wildcards)
        .collect_vec();
    fill_wildcard_values(pred, op_args, &mut wildcard_map)?;
    // NOTE: We set unresolved wildcard slots with an empty value.  They can be unresolved because
    // they are beyond the number of used wildcards in this custom predicate, or they could be
    // private arguments that are unused in a particular disjunction.
    Ok(wildcard_map
        .into_iter()
        .map(|opt| opt.unwrap_or(Value::from(0)))
        .collect())
}

fn check_custom_pred_argument(
    custom_pred_ref: &CustomPredicateRef,
    template: &StatementTmpl,
    statement: &Statement,
    wc_values: &[Value],
) -> Result<()> {
    match &template.pred_or_wc {
        PredicateOrWildcard::Predicate(pred) => {
            let template_pred = match pred {
                &Predicate::BatchSelf(i) => Predicate::Custom(CustomPredicateRef {
                    batch: custom_pred_ref.batch.clone(),
                    index: i,
                }),
                p => p.clone(),
            };
            if template_pred != statement.predicate() {
                return Err(Error::mismatched_statement_type(
                    template_pred,
                    statement.predicate(),
                ));
            }
        }
        PredicateOrWildcard::Wildcard(wc) => {
            let pred_value = Value::from(statement.predicate());
            if wc_values[wc.index] != pred_value {
                return Err(Error::mismatched_statement_wc_pred(
                    wc_values[wc.index].clone(),
                    pred_value,
                    statement.predicate(),
                ));
            }
        }
    }
    let st_args_len = statement.args().len();
    if template.args.len() != st_args_len {
        return Err(Error::diff_amount(
            "statement template in custom predicate".to_string(),
            "arguments".to_string(),
            st_args_len,
            template.args.len(),
        ));
    }
    Ok(())
}

pub(crate) fn check_custom_pred(
    params: &Params,
    custom_pred_ref: &CustomPredicateRef,
    args: &[Statement],
    s_args: &[Value],
) -> Result<()> {
    let pred = custom_pred_ref.normalized_predicate();
    if pred.statements.len() != args.len() {
        return Err(Error::diff_amount(
            "custom predicate operation".to_string(),
            "statements".to_string(),
            pred.statements.len(),
            args.len(),
        ));
    }
    if pred.args_len != s_args.len() {
        return Err(Error::diff_amount(
            "custom predicate statement".to_string(),
            "args".to_string(),
            pred.args_len,
            s_args.len(),
        ));
    }

    // Check that the resolved wildcards match the statement arguments.
    let wc_values = match wildcard_values_from_op_st(params, &pred, args, s_args) {
        Ok(wc_values) => wc_values,
        Err(Error::Inner { inner, backtrace }) => match *inner {
            MiddlewareInnerError::InvalidWildcardAssignment(wc, v, prev)
                if wc.index <= s_args.len() =>
            {
                return Err(Error::mismatched_wildcard_value_and_statement_arg(
                    v,
                    prev,
                    wc.index,
                    pred.clone(),
                ))
            }
            _ => return Err(Error::Inner { inner, backtrace }),
        },
        _ => unreachable!(),
    };

    let mut match_exists = false;
    for (st_tmpl, st) in pred.statements.iter().zip(args) {
        // For `or` predicates, only one statement needs to match the template.
        // The rest of the statements can be `None`.
        if !pred.conjunction && matches!(st, Statement::None) {
            continue;
        }
        check_custom_pred_argument(custom_pred_ref, st_tmpl, st, &wc_values)?;
        match_exists = true;
    }

    if !pred.conjunction && !match_exists {
        return Err(Error::unsatisfied_custom_predicate_disjunction(
            pred.clone(),
        ));
    }
    Ok(())
}

impl ToFields for Operation {
    fn to_fields(&self) -> Vec<F> {
        todo!()
    }
}

impl fmt::Display for Operation {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        writeln!(f, "middleware::Operation:")?;
        writeln!(f, "  {:?} ", self.op_type())?;
        for arg in self.args().iter() {
            writeln!(f, "    {}", arg)?;
        }
        Ok(())
    }
}

pub(crate) fn root_key_to_ak(root: &Value, key: &Value) -> Option<AnchoredKey> {
    let root_hash = Hash::from(root.raw());
    if let Some(s) = key.as_str() {
        Some(AnchoredKey::new(root_hash, Key::from(s)))
    } else {
        key.as_int()
            .map(|i| AnchoredKey::new(root_hash, Key::from(i)))
    }
}

/// Returns the value associated with `output_ref`.
/// If `output_ref` is a concrete value, returns that value.
/// Otherwise, `output_ref` was constructed using a `Contains` statement, and `input_st`
/// must be that statement.
pub(crate) fn value_from_op(input_st: &Statement, output_ref: &ValueRef) -> Option<Value> {
    match (input_st, output_ref) {
        (Statement::None, ValueRef::Literal(v)) => Some(v.clone()),
        (
            Statement::Contains(
                ValueRef::Literal(root),
                ValueRef::Literal(key),
                ValueRef::Literal(v),
            ),
            ValueRef::Key(out_ak),
        ) => root_key_to_ak(root, key).and_then(|ak| (*out_ak == ak).then(|| v.clone())),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use std::collections::HashMap;

    use num::BigUint;

    use crate::{
        backends::plonky2::{
            primitives::{
                ec::{curve::GROUP_ORDER, schnorr::SecretKey},
                merkletree::MerkleTree,
            },
            signer::Signer,
        },
        middleware::{hash_value, Error, Operation, Params, Result, Signer as _, Statement, Value},
    };

    #[test]
    fn check_container_ops() -> Result<()> {
        let params = Params::default();
        // Form Merkle tree
        let kvs = (0..10)
            .map(|i| (hash_value(&i.into()).into(), i.into()))
            .collect::<HashMap<_, _>>();
        let mt = MerkleTree::new(&kvs);
        let root = mt.root();

        // Check existence proofs
        kvs.iter().try_for_each(|(k, v)| {
            let (_, pf) = mt.prove(k)?;

            // Form op
            let op = Operation::ContainsFromEntries(
                Statement::None,
                Statement::None,
                Statement::None,
                pf,
            );
            // Form output statement
            let st = Statement::Contains(root.into(), (*k).into(), (*v).into());

            // Check op against output statement
            op.check(&params, &st).and_then(|ind| {
                if ind {
                    Ok(())
                } else {
                    Err(Error::custom(format!(
                        "ContainedFromEntries check failed for pair ({},{})",
                        k, v
                    )))
                }
            })
        })?;

        // Check non-existence proofs similarly
        (50..60).try_for_each(|k| {
            let pf = mt.prove_nonexistence(&k.into())?;

            let op = Operation::NotContainsFromEntries(Statement::None, Statement::None, pf);
            let st = Statement::NotContains(root.into(), k.into());

            op.check(&params, &st).and_then(|ind| {
                if ind {
                    Ok(())
                } else {
                    Err(Error::custom(format!(
                        "NotContainedFromEntries check failed for key {}",
                        k
                    )))
                }
            })
        })
    }

    #[test]
    fn check_container_update_ops() -> Result<()> {
        let params = Params::default();

        // Form Merkle tree
        let kvs = (0..10)
            .map(|i| (hash_value(&i.into()).into(), i.into()))
            .collect::<HashMap<_, _>>();
        let mut mt = MerkleTree::new(&kvs);

        // Check insertion proofs
        (11..20)
            .map(|i| (hash_value(&i.into()).into(), i.into()))
            .try_for_each(|(k, v)| {
                let old_root = mt.root();
                let mtp = mt.insert(&k, &v)?;
                let new_root = mt.root();

                // Form op
                let op = Operation::ContainerInsertFromEntries(
                    Statement::None,
                    Statement::None,
                    Statement::None,
                    Statement::None,
                    mtp,
                );
                // Form output statement
                let st = Statement::ContainerInsert(
                    old_root.into(),
                    k.into(),
                    v.into(),
                    new_root.into(),
                );

                // Check op against output statement
                op.check(&params, &st).and_then(|ind| {
                    if ind {
                        Ok(())
                    } else {
                        Err(Error::custom(format!(
                            "Insertion op check failed for pair ({},{})",
                            k, v
                        )))
                    }
                })
            })?;

        // Check update proofs
        (11..20)
            .map(|i| (hash_value(&i.into()).into(), (i + 1).into()))
            .try_for_each(|(k, v)| {
                let old_root = mt.root();
                let mtp = mt.update(&k, &v)?;
                let new_root = mt.root();

                // Form op
                let op = Operation::ContainerUpdateFromEntries(
                    Statement::None,
                    Statement::None,
                    Statement::None,
                    Statement::None,
                    mtp,
                );
                // Form output statement
                let st = Statement::ContainerUpdate(
                    old_root.into(),
                    k.into(),
                    v.into(),
                    new_root.into(),
                );

                // Check op against output statement
                op.check(&params, &st).and_then(|ind| {
                    if ind {
                        Ok(())
                    } else {
                        Err(Error::custom(format!(
                            "Update op check failed for pair ({},{})",
                            k, v
                        )))
                    }
                })
            })?;

        // Check deletion proofs
        (11..20)
            .map(|i| hash_value(&i.into()).into())
            .try_for_each(|k| {
                let old_root = mt.root();
                let mtp = mt.delete(&k)?;
                let new_root = mt.root();

                // Form op
                let op = Operation::ContainerDeleteFromEntries(
                    Statement::None,
                    Statement::None,
                    Statement::None,
                    mtp,
                );
                // Form output statement
                let st = Statement::ContainerDelete(old_root.into(), k.into(), new_root.into());

                // Check op against output statement
                op.check(&params, &st).and_then(|ind| {
                    if ind {
                        Ok(())
                    } else {
                        Err(Error::custom(format!(
                            "Deletion op check failed for key {}",
                            k
                        )))
                    }
                })
            })
    }

    #[test]
    fn check_public_key_op() -> Result<()> {
        let fixed_sk = SecretKey(BigUint::from(0x1234567890abcdefu64));
        let fixed_pk = fixed_sk.public_key();
        let rand_sk = SecretKey::new_rand();
        let rand_pk = rand_sk.public_key();
        let small_sk = SecretKey(BigUint::from(0x1u32));
        let small_pk = small_sk.public_key();
        let too_large_sk = SecretKey(small_sk.0.clone() + GROUP_ORDER.clone());
        assert_eq!(small_pk, too_large_sk.public_key());

        let test_cases = [
            // Valid pairs
            (fixed_sk.clone(), fixed_pk, true),
            (rand_sk.clone(), rand_pk, true),
            // Mismatched pairs
            (rand_sk.clone(), fixed_pk, false),
            (fixed_sk.clone(), rand_pk, false),
            // Above group order
            (small_sk.clone(), small_pk, true),
            (too_large_sk.clone(), small_pk, false),
        ];

        let params = Params::default();

        test_cases.iter().try_for_each(|(sk, pk, expect_good)| {
            // Form op
            let op = Operation::PublicKeyFromEntries(Statement::None, Statement::None);

            // Form output statement
            let st = Statement::PublicKey(sk.clone().into(), (*pk).into());

            // Check
            op.check(&params, &st).map(|is_good| {
                assert_eq!(
                    is_good, *expect_good,
                    "PublicKeyOf({}, {}) => {}",
                    sk, pk, is_good
                );
            })
        })
    }

    #[test]
    fn check_public_key_op_arg_types() -> Result<()> {
        let fixed_sk = SecretKey(BigUint::from(0x1234567890abcdefu64));
        let fixed_pk = fixed_sk.public_key();

        let params = Params::default();

        // Bad op and statement with bad first args
        let op = Operation::PublicKeyFromEntries(Statement::None, Statement::None);
        let st = Statement::PublicKey(fixed_pk.into(), fixed_pk.into());

        // Check
        assert!(op.check(&params, &st).is_err());

        // Bad op and statement with bad second args
        let op = Operation::PublicKeyFromEntries(Statement::None, Statement::None);
        let st = Statement::PublicKey(fixed_sk.clone().into(), fixed_sk.clone().into());

        // Check
        assert!(op.check(&params, &st).is_err());

        Ok(())
    }

    #[test]
    fn check_signed_by_op() -> Result<()> {
        let params = Params::default();

        let sk = SecretKey(BigUint::from(0x1234567890abcdefu64));
        let pk = sk.public_key();
        let msg = Value::from("hello");
        let sig = Signer(sk).sign(msg.raw());

        let op = Operation::SignedByFromEntries(Statement::None, Statement::None, sig);
        let st = Statement::SignedBy(msg.into(), pk.into());
        op.check(&params, &st)?;

        Ok(())
    }
}
