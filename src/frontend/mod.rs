//! The frontend includes the user-level abstractions and user-friendly types to define and work
//! with Pods.

use std::{
    collections::{HashMap, HashSet},
    convert::From,
    fmt, iter,
};

use itertools::Itertools;
use schemars::JsonSchema;
use serde::{Deserialize, Serialize};
pub use serialization::SerializedMainPod;

use crate::middleware::{
    self, check_custom_pred,
    containers::{Container, Dictionary},
    fill_wildcard_values, hash_op, max_op, prod_op, root_key_to_ak, sum_op, AnchoredKey, Hash,
    InputPodOpenStatement, MainPodInputs, MainPodProver, NativeOperation, OperationAux,
    OperationType, Params, PublicKey, RawValue, Signature, Signer, Statement, StatementArg, StrKey,
    VDSet, Value, ValueRef, BASE_PARAMS, EMPTY_VALUE,
};

mod custom;
mod error;
mod multi_pod;
mod operation;
mod pod_request;
mod serialization;
pub use custom::*;
pub use error::*;
pub use multi_pod::{
    AbstractDep, Error as MultiPodError, MultiPodBuilder, MultiPodResult, SolvedMultiPod,
};
pub use operation::*;
pub use pod_request::*;

#[derive(Clone, Debug)]
pub struct SignedDictBuilder {
    pub params: Params,
    pub kvs: HashMap<StrKey, Value>,
}

impl fmt::Display for SignedDictBuilder {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(f, "SignedDictBuilder:")?;
        for (k, v) in self.kvs.iter().sorted_by_key(|kv| kv.0.hash()) {
            writeln!(f, "  - {}: {}", k, v)?;
        }
        Ok(())
    }
}

impl SignedDictBuilder {
    pub fn new(params: &Params) -> Self {
        Self {
            params: params.clone(),
            kvs: HashMap::new(),
        }
    }

    pub fn insert(&mut self, key: impl Into<StrKey>, value: impl Into<Value>) {
        self.kvs.insert(key.into(), value.into());
    }

    pub fn sign<S: Signer>(&self, signer: &S) -> Result<SignedDict> {
        // Sign committed KV store.
        let dict = Dictionary::new(self.kvs.clone());
        // NOTE: This is the same way that `TypedValue::Dictionary` computes the `RawValue`
        let msg_raw = RawValue::from(dict.commitment());
        let signature = signer.sign(msg_raw);

        Ok(SignedDict {
            dict,
            public_key: signer.public_key(),
            signature,
        })
    }
}

#[derive(Debug, Clone, Serialize, Deserialize, JsonSchema)]
// #[serde(try_from = "SerializedSignedDict", into = "SerializedSignedDict")]
pub struct SignedDict {
    pub dict: Dictionary,
    pub public_key: PublicKey,
    pub signature: Signature,
}

impl fmt::Display for SignedDict {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(f, "SignedDict (raw:{}):", self.dict.commitment())?;
        // Note: current version iterates sorting by keys of the kvs, but the merkletree defined at
        // https://0xparc.github.io/pod2/merkletree.html will not need it since it will be
        // deterministic based on the keys values not on the order of the keys when added into the
        // tree.
        for kv in self.dict.iter() {
            match kv {
                Ok((k, v)) => writeln!(f, "  - {} = {}", k, v)?,
                Err(e) => writeln!(f, "  - ERR: {}", e)?,
            }
        }
        Ok(())
    }
}

impl SignedDict {
    pub fn verify(&self) -> Result<()> {
        self.signature
            .verify(self.public_key, RawValue::from(self.dict.commitment()))
            .then_some(())
            .ok_or(Error::custom("Invalid signature!"))
    }
    pub fn get(&self, key: impl Into<StrKey>) -> Result<Option<Value>> {
        self.dict.get(&key.into()).map_err(Into::into)
    }
    // Returns the Contains statement that defines key if it exists.
    pub fn get_statement(&self, key: impl Into<StrKey>) -> Result<Option<Statement>> {
        let key: StrKey = key.into();
        Ok(self.dict.get(&key)?.map(|value| {
            Statement::Contains(
                ValueRef::Literal(Value::from(self.dict.clone())),
                ValueRef::Literal(Value::from(key.name())),
                ValueRef::Literal(value.clone()),
            )
        }))
    }
}

/// The MainPodBuilder allows interactive creation of a MainPod by applying operations and creating
/// the corresponding statements.
#[derive(Debug)]
pub struct MainPodBuilder {
    pub params: Params,
    pub vd_set: VDSet,
    pub input_pods: Vec<MainPod>,
    pub extend_input_pod0_public_statements: bool,
    /// Vec of (is_public, statement)
    pub statements: Vec<(bool, Statement)>,
    pub operations: Vec<Operation>,
    // Internal state
    contains: Vec<(RawValue, RawValue)>, // (root, key)
}

#[derive(Clone, Debug)]
struct OperationPlan {
    statements: Vec<(bool, Statement)>,
    operations: Vec<Operation>,
    contains: Vec<(RawValue, RawValue)>,
}

impl From<&MainPodBuilder> for OperationPlan {
    fn from(builder: &MainPodBuilder) -> Self {
        Self {
            statements: builder.statements.clone(),
            operations: builder.operations.clone(),
            contains: builder.contains.clone(),
        }
    }
}

impl fmt::Display for MainPodBuilder {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(f, "MainPod:")?;
        writeln!(f, "  input_main_pods:")?;
        for in_pod in &self.input_pods {
            writeln!(f, "    - {}", in_pod.statements_hash())?;
        }
        writeln!(f, "  statements:")?;
        for (st, op) in self.statements.iter().zip_eq(self.operations.iter()) {
            write!(f, "    - {} {} <- ", if st.0 { "pub" } else { "prv" }, st.1)?;
            write!(f, "{}", op)?;
            writeln!(f)?;
        }
        Ok(())
    }
}

fn as_container_or_err(v: &Value) -> Result<Container> {
    v.as_container()
        .ok_or_else(|| Error::custom(format!("{v} not a container")))
}

impl MainPodBuilder {
    pub fn new(params: &Params, vd_set: &VDSet) -> Self {
        Self {
            params: params.clone(),
            vd_set: vd_set.clone(),
            input_pods: Vec::new(),
            extend_input_pod0_public_statements: false,
            statements: Vec::new(),
            operations: Vec::new(),
            contains: Vec::new(),
        }
    }
    pub fn stmt_len(&self) -> usize {
        self.statements.len()
    }
    pub fn add_pod(&mut self, pod: MainPod) -> Result<()> {
        let new_len = self.input_pods.len() + 1;
        if new_len > self.params.max_input_pods {
            return Err(Error::too_many_input_pods(
                new_len,
                self.params.max_input_pods,
            ));
        }
        for st in &pod.public_statements {
            self.track_contains(st);
        }
        self.input_pods.push(pod);
        Ok(())
    }
    pub fn extend_input_pod0_public_statements(&mut self) -> Result<()> {
        if self.input_pods.is_empty() {
            return Err(Error::custom(
                "Requested extend_input_pod0_public_statements with no input pods",
            ));
        }
        self.validate_public_statement_count(self.new_public_statement_count(), true)?;
        self.extend_input_pod0_public_statements = true;
        Ok(())
    }

    fn new_public_statement_count(&self) -> usize {
        self.statements.iter().filter(|(public, _)| *public).count()
    }

    fn validate_public_statement_count(
        &self,
        new_public_count: usize,
        extend_input_pod0: bool,
    ) -> Result<()> {
        if new_public_count > self.params.max_public_statements {
            return Err(Error::too_many_public_statements(
                new_public_count,
                self.params.max_public_statements,
            ));
        }

        let inherited_public_count = if extend_input_pod0 {
            self.input_pods
                .first()
                .map_or(0, |pod| pod.public_statements.len())
        } else {
            0
        };
        let extended_public_count = inherited_public_count + new_public_count;
        let extended_capacity = 2usize.pow(BASE_PARAMS.max_depth_public_statements_mt as u32);
        if extended_public_count > extended_capacity {
            return Err(Error::too_many_extended_public_statements(
                extended_public_count,
                extended_capacity,
            ));
        }

        Ok(())
    }

    // If we're adding a Contains statement with literal arguments (an Entry), track it in
    // `dict_contains` to avoid adding it again via `Self::add_entries_contains`.
    fn track_contains(&mut self, st: &Statement) {
        Self::track_contains_in(&mut self.contains, st);
    }

    fn track_contains_in(contains: &mut Vec<(RawValue, RawValue)>, st: &Statement) {
        if let Statement::Contains(
            ValueRef::Literal(dict),
            ValueRef::Literal(key),
            ValueRef::Literal(_),
        ) = &st
        {
            let root_key = (dict.raw(), key.raw());
            contains.push(root_key);
        }
    }

    // Imports have a separate capacity limit for input statement rows.
    fn check_statement_capacity(&self, operations: &[Operation], op: &Operation) -> Result<()> {
        let num_imports = operations
            .iter()
            .chain(std::iter::once(op))
            .filter(|op| op.is_open_input_statement())
            .count();
        let num_locals = operations.len() + 1 - num_imports;
        if num_imports > self.params.max_open_input_statement_ops {
            return Err(Error::too_many_input_statements(
                num_imports,
                self.params.max_open_input_statement_ops,
            ));
        }
        if num_locals > self.params.max_statements {
            return Err(Error::too_many_statements(
                num_locals,
                self.params.max_statements,
            ));
        }
        Ok(())
    }

    pub fn insert(&mut self, public: bool, st_op: (Statement, Operation)) -> Result<()> {
        let (st, op) = st_op;
        self.check_statement_capacity(&self.operations, &op)?;
        self.validate_public_statement_count(
            self.new_public_statement_count() + usize::from(public),
            self.extend_input_pod0_public_statements,
        )?;
        self.track_contains(&st);

        self.statements.push((public, st));
        self.operations.push(op);
        Ok(())
    }

    pub fn pub_op(&mut self, op: Operation) -> Result<Statement> {
        self.op(true, vec![], op)
    }

    pub fn priv_op(&mut self, op: Operation) -> Result<Statement> {
        self.op(false, vec![], op)
    }

    /// Lower syntactic sugar operation into backend compatible operation.
    /// - {Dict,Array,Set}Contains/NotContains becomes Contains/NotContains.
    /// - GtEqFromEntries/GtFromEntries/GtToNotEqual becomes
    ///   LtEqFromEntries/LtFromEntries/LtToNotEqual.
    fn lower_op(op: Operation) -> Result<Operation> {
        use NativeOperation::*;
        use OperationType::*;
        let op_type = op.0.clone();
        match op.0 {
            Native(DictContainsFromEntries) => <[_; 3]>::try_from(op.1).map(|[dict, key, value]| {
                Operation(Native(ContainsFromEntries), vec![dict, key, value], op.2)
            }),
            Native(DictNotContainsFromEntries) => <[_; 2]>::try_from(op.1).map(|[dict, key]| {
                Operation(Native(NotContainsFromEntries), vec![dict, key], op.2)
            }),
            Native(SetContainsFromEntries) => <[_; 2]>::try_from(op.1).map(|[set, value]| {
                Operation(
                    Native(ContainsFromEntries),
                    vec![set, value.clone(), value],
                    op.2,
                )
            }),
            Native(SetNotContainsFromEntries) => <[_; 2]>::try_from(op.1).map(|[set, value]| {
                Operation(Native(NotContainsFromEntries), vec![set, value], op.2)
            }),
            Native(ArrayContainsFromEntries) => {
                <[_; 3]>::try_from(op.1).map(|[array, index, value]| {
                    Operation(Native(ContainsFromEntries), vec![array, index, value], op.2)
                })
            }
            Native(GtEqFromEntries) => <[_; 2]>::try_from(op.1).map(|[entry1, entry2]| {
                Operation(Native(LtEqFromEntries), vec![entry2, entry1], op.2)
            }),
            Native(GtFromEntries) => <[_; 2]>::try_from(op.1).map(|[entry1, entry2]| {
                Operation(Native(LtFromEntries), vec![entry2, entry1], op.2)
            }),
            Native(GtToNotEqual) => Ok(Operation(Native(LtToNotEqual), op.1, op.2)),
            Native(DictInsertFromEntries) => {
                <[_; 4]>::try_from(op.1).map(|[old_dict, key, value, new_dict]| {
                    Operation(
                        Native(ContainerInsertFromEntries),
                        vec![old_dict, key, value, new_dict],
                        op.2,
                    )
                })
            }
            Native(DictUpdateFromEntries) => {
                <[_; 4]>::try_from(op.1).map(|[old_dict, key, value, new_dict]| {
                    Operation(
                        Native(ContainerUpdateFromEntries),
                        vec![old_dict, key, value, new_dict],
                        op.2,
                    )
                })
            }
            Native(DictDeleteFromEntries) => {
                <[_; 3]>::try_from(op.1).map(|[old_dict, key, new_dict]| {
                    Operation(
                        Native(ContainerDeleteFromEntries),
                        vec![old_dict, key, new_dict],
                        op.2,
                    )
                })
            }
            Native(SetInsertFromEntries) => {
                <[_; 3]>::try_from(op.1).map(|[old_set, value, new_set]| {
                    Operation(
                        Native(ContainerInsertFromEntries),
                        vec![old_set, value.clone(), value, new_set],
                        op.2,
                    )
                })
            }
            Native(SetDeleteFromEntries) => {
                <[_; 3]>::try_from(op.1).map(|[old_set, value, new_set]| {
                    Operation(
                        Native(ContainerDeleteFromEntries),
                        vec![old_set, value, new_set],
                        op.2,
                    )
                })
            }
            Native(ArrayUpdateFromEntries) => {
                <[_; 4]>::try_from(op.1).map(|[old_arr, i, value, new_arr]| {
                    Operation(
                        Native(ContainerUpdateFromEntries),
                        vec![old_arr, i, value, new_arr],
                        op.2,
                    )
                })
            }
            _ => Ok(op),
        }
        .map_err(|_| {
            Error::op_invalid_args(format!("Invalid arg count in operation {:?}", op_type))
        })
    }

    /// Fills in auxiliary data if necessary/possible.
    fn fill_in_aux(op: Operation) -> Result<Operation> {
        use NativeOperation::{
            ContainerDeleteFromEntries, ContainerInsertFromEntries, ContainerUpdateFromEntries,
            ContainsFromEntries, NotContainsFromEntries,
        };
        use OperationAux as OpAux;
        use OperationType::Native;

        let op_type = &op.0;

        match (op_type, &op.2) {
            (Native(ContainsFromEntries), OpAux::None)
            | (Native(NotContainsFromEntries), OpAux::None) => {
                let container =
                    op.1.get(0)
                        .and_then(|arg| arg.value())
                        .ok_or(Error::custom(format!(
                            "Invalid container argument for op {}.",
                            op
                        )))?;
                let key =
                    op.1.get(1)
                        .and_then(|arg| arg.value())
                        .ok_or(Error::custom(format!(
                            "Invalid key argument for op {}.",
                            op
                        )))?
                        .raw();
                let proof = if op_type == &Native(ContainsFromEntries) {
                    as_container_or_err(container)?.prove(key)?.1
                } else {
                    as_container_or_err(container)?.prove_nonexistence(key)?
                };
                Ok(Operation(op_type.clone(), op.1, OpAux::MerkleProof(proof)))
            }
            (Native(ContainerInsertFromEntries), OpAux::None)
            | (Native(ContainerUpdateFromEntries), OpAux::None)
            | (Native(ContainerDeleteFromEntries), OpAux::None) => {
                let old_container =
                    op.1.get(0)
                        .and_then(|arg| arg.value())
                        .ok_or(Error::custom(format!(
                            "Invalid container argument for op {}.",
                            op
                        )))?;
                let key =
                    op.1.get(1)
                        .and_then(|arg| arg.value())
                        .ok_or(Error::custom(format!(
                            "Invalid key argument for op {}.",
                            op
                        )))?;
                let value =
                    op.1.get(2)
                        .and_then(|arg| arg.value())
                        .cloned()
                        .unwrap_or(Value::from(EMPTY_VALUE));
                let proof = match op_type {
                    Native(ContainerInsertFromEntries) => {
                        as_container_or_err(old_container)?.insert_proof(key.clone(), value)?
                    }
                    Native(ContainerUpdateFromEntries) => {
                        as_container_or_err(old_container)?.update_proof(key.raw(), value)?
                    }
                    _ => as_container_or_err(old_container)?.delete_proof(key.raw())?,
                };
                Ok(Operation(
                    op_type.clone(),
                    op.1,
                    OpAux::MerkleTreeStateTransitionProof(proof),
                ))
            }
            _ => Ok(op),
        }
    }

    fn op_statement(
        &self,
        wildcard_values: Vec<(usize, Value)>,
        op: Operation,
    ) -> Result<Statement> {
        // Check for duplicate wildcard value assignments
        let mut uniq = HashSet::new();
        if !wildcard_values.iter().all(|(index, _)| uniq.insert(*index)) {
            return Err(Error::custom("duplicate wildcard value assignments"));
        }

        use NativeOperation::*;
        let st = match op.0 {
            OperationType::Native(o) => {
                let native_arg_error = move || Error::op_invalid_args(format!("{o:?}"));
                match (o, &op.1.as_slice(), &op.2) {
                    (None, &[], _) => Statement::None,
                    (EqualFromEntries, &[a1, a2], _) => {
                        let (r1, v1) = a1.value_and_ref().ok_or_else(native_arg_error)?;
                        let (r2, v2) = a2.value_and_ref().ok_or_else(native_arg_error)?;
                        if v1 == v2 {
                            Statement::equal(r1, r2)
                        } else {
                            return Err(native_arg_error());
                        }
                    }
                    (NotEqualFromEntries, &[a1, a2], _) => {
                        let (r1, v1) = a1.value_and_ref().ok_or_else(native_arg_error)?;
                        let (r2, v2) = a2.value_and_ref().ok_or_else(native_arg_error)?;
                        if v1 != v2 {
                            Statement::not_equal(r1, r2)
                        } else {
                            return Err(native_arg_error());
                        }
                    }
                    (LtFromEntries, &[a1, a2], _) => {
                        let (r1, v1) = a1.int_value_and_ref().ok_or_else(native_arg_error)?;
                        let (r2, v2) = a2.int_value_and_ref().ok_or_else(native_arg_error)?;
                        if v1 < v2 {
                            Statement::lt(r1, r2)
                        } else {
                            return Err(native_arg_error());
                        }
                    }
                    (LtEqFromEntries, &[a1, a2], _) => {
                        let (r1, v1) = a1.int_value_and_ref().ok_or_else(native_arg_error)?;
                        let (r2, v2) = a2.int_value_and_ref().ok_or_else(native_arg_error)?;
                        if v1 <= v2 {
                            Statement::lt_eq(r1, r2)
                        } else {
                            return Err(native_arg_error());
                        }
                    }
                    (
                        TransitiveEqualFromStatements,
                        &[OperationArg::Statement(Statement::Equal(r1, r2)), OperationArg::Statement(Statement::Equal(r3, r4))],
                        _,
                    ) => {
                        if r2 == r3 {
                            Statement::Equal(r1.clone(), r4.clone())
                        } else {
                            return Err(native_arg_error());
                        }
                    }
                    (LtToNotEqual, &[OperationArg::Statement(Statement::Lt(r1, r2))], _) => {
                        Statement::NotEqual(r1.clone(), r2.clone())
                    }
                    (SumFromEntries, &[a1, a2, a3], _) => {
                        let (r1, v1) = a1.value_and_ref().ok_or_else(native_arg_error)?;
                        let (r2, v2) = a2.value_and_ref().ok_or_else(native_arg_error)?;
                        let (r3, v3) = a3.value_and_ref().ok_or_else(native_arg_error)?;
                        if middleware::Operation::check_int_fn(v1, v2, v3, sum_op)? {
                            Statement::Sum(r1, r2, r3)
                        } else {
                            return Err(native_arg_error());
                        }
                    }
                    (ProductFromEntries, &[a1, a2, a3], _) => {
                        let (r1, v1) = a1.value_and_ref().ok_or_else(native_arg_error)?;
                        let (r2, v2) = a2.value_and_ref().ok_or_else(native_arg_error)?;
                        let (r3, v3) = a3.value_and_ref().ok_or_else(native_arg_error)?;
                        if middleware::Operation::check_int_fn(v1, v2, v3, prod_op)? {
                            Statement::Product(r1, r2, r3)
                        } else {
                            return Err(native_arg_error());
                        }
                    }
                    (MaxFromEntries, &[a1, a2, a3], _) => {
                        let (r1, v1) = a1.value_and_ref().ok_or_else(native_arg_error)?;
                        let (r2, v2) = a2.value_and_ref().ok_or_else(native_arg_error)?;
                        let (r3, v3) = a3.value_and_ref().ok_or_else(native_arg_error)?;
                        if middleware::Operation::check_int_fn(v1, v2, v3, max_op)? {
                            Statement::Max(r1, r2, r3)
                        } else {
                            return Err(native_arg_error());
                        }
                    }
                    (HashFromEntries, &[a1, a2, a3], _) => {
                        let (r1, v1) = a1.value_and_ref().ok_or_else(native_arg_error)?;
                        let (r2, v2) = a2.value_and_ref().ok_or_else(native_arg_error)?;
                        let (r3, v3) = a3.value_and_ref().ok_or_else(native_arg_error)?;
                        if v3 == &hash_op(v1.clone(), v2.clone()) {
                            Statement::Hash(r1, r2, r3)
                        } else {
                            return Err(native_arg_error());
                        }
                    }
                    (ContainsFromEntries, &[a1, a2, a3], _) => {
                        let (r1, _v1) = a1.value_and_ref().ok_or_else(native_arg_error)?;
                        let (r2, _v2) = a2.value_and_ref().ok_or_else(native_arg_error)?;
                        let (r3, _v3) = a3.value_and_ref().ok_or_else(native_arg_error)?;
                        // TODO: validate proof
                        Statement::Contains(r1, r2, r3)
                    }
                    (NotContainsFromEntries, &[a1, a2], _) => {
                        let (r1, _v1) = a1.value_and_ref().ok_or_else(native_arg_error)?;
                        let (r2, _v2) = a2.value_and_ref().ok_or_else(native_arg_error)?;
                        // TODO: validate proof
                        Statement::NotContains(r1, r2)
                    }
                    (PublicKeyFromEntries, &[a1, a2], _) => {
                        let (r1, v1) = a1.value_and_ref().ok_or_else(native_arg_error)?;
                        let (r2, v2) = a2.value_and_ref().ok_or_else(native_arg_error)?;
                        if middleware::Operation::check_public_key(v1, v2)? {
                            Statement::PublicKey(r1, r2)
                        } else {
                            return Err(native_arg_error());
                        }
                    }
                    (SignedByFromEntries, &[a1, a2], OperationAux::Signature(sig)) => {
                        let (r1, v1) = a1.value_and_ref().ok_or_else(native_arg_error)?;
                        let (r2, v2) = a2.value_and_ref().ok_or_else(native_arg_error)?;
                        if middleware::Operation::check_signed_by(v1, v2, sig)? {
                            Statement::SignedBy(r1, r2)
                        } else {
                            return Err(native_arg_error());
                        }
                    }
                    (ContainerInsertFromEntries, &[a1, a2, a3, a4], _) => {
                        let (r1, _v1) = a1.value_and_ref().ok_or_else(native_arg_error)?;
                        let (r2, _v2) = a2.value_and_ref().ok_or_else(native_arg_error)?;
                        let (r3, _v3) = a3.value_and_ref().ok_or_else(native_arg_error)?;
                        let (r4, _v4) = a4.value_and_ref().ok_or_else(native_arg_error)?;
                        // TODO: validate proof
                        Statement::ContainerInsert(r1, r2, r3, r4)
                    }
                    (ContainerUpdateFromEntries, &[a1, a2, a3, a4], _) => {
                        let (r1, _v1) = a1.value_and_ref().ok_or_else(native_arg_error)?;
                        let (r2, _v2) = a2.value_and_ref().ok_or_else(native_arg_error)?;
                        let (r3, _v3) = a3.value_and_ref().ok_or_else(native_arg_error)?;
                        let (r4, _v4) = a4.value_and_ref().ok_or_else(native_arg_error)?;
                        // TODO: validate proof
                        Statement::ContainerUpdate(r1, r2, r3, r4)
                    }
                    (ContainerDeleteFromEntries, &[a1, a2, a3], _) => {
                        let (r1, _v1) = a1.value_and_ref().ok_or_else(native_arg_error)?;
                        let (r2, _v2) = a2.value_and_ref().ok_or_else(native_arg_error)?;
                        let (r3, _v3) = a3.value_and_ref().ok_or_else(native_arg_error)?;
                        // TODO: validate proof
                        Statement::ContainerDelete(r1, r2, r3)
                    }
                    (ReplaceValueWithEntry, &args, _) => {
                        let mut args = args.to_vec();
                        if args.len() != BASE_PARAMS.max_statement_args + 1 {
                            return Err(Error::custom(format!(
                                "ReplaceValueWithEntry requires exactly {} args but {} were found",
                                BASE_PARAMS.max_statement_args + 1,
                                args.len()
                            )));
                        }
                        let st = match args.pop().expect("valid vec len") {
                            OperationArg::Statement(st) => st,
                            _ => return Err(Error::custom("expected statement")),
                        };
                        let new_st_args = iter::zip(st.args(), args)
                            .map(|(st_arg, arg)| match (st_arg, arg) {
                                (st_arg, OperationArg::Statement(Statement::None)) => Ok(st_arg),
                                (
                                    StatementArg::Literal(st_arg_v),
                                    OperationArg::Statement(Statement::Contains(
                                        ValueRef::Literal(root),
                                        ValueRef::Literal(key),
                                        ValueRef::Literal(v),
                                    )),
                                ) if st_arg_v == v => root_key_to_ak(&root, &key)
                                    .map(StatementArg::Key)
                                    .ok_or_else(native_arg_error),
                                _ => Err(Error::custom("unexpected operation argument")),
                            })
                            .collect::<Result<Vec<_>>>()?;
                        Statement::from_args(st.predicate(), new_st_args)?
                    }
                    (
                        OpenInputStatement,
                        &[],
                        OperationAux::OpenInputStatement(InputPodOpenStatement {
                            pod_index,
                            st_index: index,
                            ..
                        }),
                        // TODO: validate proof
                    ) => self
                        .input_pods
                        .get(*pod_index)
                        .and_then(|pod| pod.public_statements.get(*index).cloned())
                        .ok_or_else(native_arg_error)?,
                    (t, _, _) => {
                        if t.is_syntactic_sugar() {
                            return Err(Error::custom(format!(
                                "Unexpected syntactic sugar: {:?}",
                                t
                            )));
                        } else {
                            return Err(native_arg_error());
                        }
                    }
                }
            }
            OperationType::Custom(cpr) => {
                let pred = cpr.normalized_predicate();
                if pred.statements.len() != op.1.len() {
                    return Err(Error::custom(format!(
                        "Custom predicate operation needs {} statements but has {}.",
                        pred.statements.len(),
                        op.1.len()
                    )));
                }
                // All args should be statements to be pattern matched against statement templates.
                let args = op.1.iter().map(
                    |a| match a {
                        OperationArg::Statement(s) => Ok(s.clone()),
                        _ => Err(Error::custom(format!("Invalid argument {} to operation corresponding to custom predicate {:?}.", a, cpr)))
                    }
                ).collect::<Result<Vec<_>>>()?;

                let mut wildcard_map =
                    vec![Option::None; self.params.max_custom_predicate_wildcards];
                for (index, value) in wildcard_values.into_iter() {
                    if index >= wildcard_map.len() {
                        return Err(Error::custom(format!(
                            "wildcard index {} greater-equal than max {}",
                            index,
                            wildcard_map.len() - 1,
                        )));
                    }
                    wildcard_map[index] = Some(value);
                }
                fill_wildcard_values(&pred, &args, &mut wildcard_map)?;
                let v_default = Value::from(0);
                let st_args: Vec<_> = wildcard_map
                    .into_iter()
                    .take(pred.args_len)
                    .map(|v| v.unwrap_or_else(|| v_default.clone()))
                    .collect();
                check_custom_pred(&self.params, &cpr, &args, &st_args)?;
                Statement::Custom(cpr, st_args.into_iter().map(ValueRef::Literal).collect())
            }
        };
        Ok(st)
    }

    /// For every operation that has Entry statements as arguments we add a Contains statement to
    /// open the dictionary (unless such Contains already exists).
    fn add_entries_contains(&self, plan: &mut OperationPlan, op: &Operation) -> Result<()> {
        for arg in &op.1 {
            if let OperationArg::Statement(Statement::Contains(
                ValueRef::Literal(dict),
                ValueRef::Literal(key),
                ValueRef::Literal(v),
            )) = arg
            {
                let root_key = (dict.raw(), key.raw());
                if !plan.contains.contains(&root_key) {
                    self.apply_op(
                        plan,
                        false,
                        Vec::new(),
                        Operation::dict_contains(dict, key, v),
                    )?;
                }
            }
        }
        Ok(())
    }

    fn op_input_st(&self, pod_index: usize, st_index: usize) -> Result<Operation> {
        let pod = self.input_pods.get(pod_index).ok_or_else(|| {
            Error::custom(format!("input POD index {pod_index} is out of bounds"))
        })?;
        let raw_statement = pod
            .pod
            .pub_raw_statements()
            .get(st_index)
            .cloned()
            .ok_or_else(|| {
                Error::custom(format!(
                    "statement index {st_index} is out of bounds for input POD {pod_index}"
                ))
            })?;
        let sts_mt = pod.pod.pub_raw_statements_mt();
        let (_, mt_proof) = sts_mt.prove(st_index)?;
        Ok(Operation(
            OperationType::Native(NativeOperation::OpenInputStatement),
            vec![],
            OperationAux::OpenInputStatement(InputPodOpenStatement {
                pod_index,
                vd_hash: pod.pod.verifier_data_hash(),
                sts_root: sts_mt.commitment(),
                st_index,
                proof: mt_proof,
                raw_statement,
            }),
        ))
    }

    pub fn open_input_st(
        &mut self,
        public: bool,
        pod_index: usize,
        st: &Statement,
    ) -> Result<Statement> {
        let pod = self.input_pods.get(pod_index).ok_or_else(|| {
            Error::custom(format!("input POD index {pod_index} is out of bounds"))
        })?;
        if let Some(st_index) = pod.public_statements.iter().position(|st0| st0 == st) {
            let op = self.op_input_st(pod_index, st_index)?;
            self.op(public, Vec::new(), op)
        } else {
            Err(Error::custom(format!(
                "statement {} not found in pod {}",
                st, pod_index
            )))
        }
    }

    /// Ensure that the statement exists in the pod.  First search among loaded statements.  If not
    /// found, search among public statements from input pods and if found, load the statement via
    /// the OpenInputStatement operation.
    fn ensure_statement(&self, plan: &mut OperationPlan, st: &Statement) -> Result<()> {
        if matches!(st, Statement::None) {
            // An implicit None always exists at index 0
            return Ok(());
        }
        if plan.statements.iter().any(|(_, st0)| st0 == st) {
            return Ok(());
        }
        for (pod_index, pod) in self.input_pods.iter().enumerate() {
            if let Some(st_index) = pod.public_statements.iter().position(|st0| st0 == st) {
                let op = self.op_input_st(pod_index, st_index)?;
                self.apply_op(plan, false, Vec::new(), op)?;
                return Ok(());
            }
        }
        Err(Error::custom(format!("statement {} not found", st)))
    }

    /// `wildcard_values`: wildcard values to use instead of EMPTY_VALUE for unresolved wildcards
    pub fn op(
        &mut self,
        public: bool,
        wildcard_values: Vec<(usize, Value)>,
        op: Operation,
    ) -> Result<Statement> {
        // Stage generated and requested operations so validation is atomic.
        let mut plan = OperationPlan::from(&*self);
        let statement = self.apply_op(&mut plan, public, wildcard_values, op)?;
        self.statements = plan.statements;
        self.operations = plan.operations;
        self.contains = plan.contains;
        Ok(statement)
    }

    fn apply_op(
        &self,
        plan: &mut OperationPlan,
        public: bool,
        wildcard_values: Vec<(usize, Value)>,
        op: Operation,
    ) -> Result<Statement> {
        self.add_entries_contains(plan, &op)?;
        let op = Self::fill_in_aux(Self::lower_op(op)?)?;
        for arg in &op.1 {
            if let OperationArg::Statement(st) = arg {
                self.ensure_statement(plan, st)?;
            }
        }
        let st = self.op_statement(wildcard_values, op.clone())?;
        // Skip adding the statement and operation if it already exists
        if let Some((public0, _st0)) = plan
            .statements
            .iter_mut()
            .find(|(_public0, st0)| st0 == &st)
        {
            // If the statement already exists, only update it to make it public, never to make it
            // private, so that making a statement public can't be undone.
            if public && !*public0 {
                *public0 = true;
            }
        } else {
            self.check_statement_capacity(&plan.operations, &op)?;
            Self::track_contains_in(&mut plan.contains, &st);
            plan.statements.push((public, st.clone()));
            plan.operations.push(op);
        }

        self.validate_public_statement_count(
            plan.statements.iter().filter(|(public, _)| *public).count(),
            self.extend_input_pod0_public_statements,
        )?;

        Ok(st)
    }

    pub fn reveal(&mut self, st: &Statement) -> Result<()> {
        let index = self
            .statements
            .iter()
            .position(|(_, st0)| st0 == st)
            .ok_or_else(|| Error::custom(format!("statement {} not found", st)))?;

        if self.statements[index].0 {
            return Ok(());
        }

        self.validate_public_statement_count(
            self.new_public_statement_count() + 1,
            self.extend_input_pod0_public_statements,
        )?;
        self.statements[index].0 = true;
        Ok(())
    }

    pub fn prove(&self, prover: &dyn MainPodProver) -> Result<MainPod> {
        let compiler = MainPodCompiler::new(&self.params);
        let inputs = MainPodCompilerInputs {
            statements: &self.statements,
            operations: &self.operations,
        };

        let (statements, operations) = compiler.compile(inputs, &self.params)?;

        let inputs = MainPodInputs {
            pods: &self.input_pods.iter().map(|p| p.pod.as_ref()).collect_vec(),
            extend_pod0_pub_statements: self.extend_input_pod0_public_statements,
            statements: &statements,
            operations: &operations,
            vd_set: self.vd_set.clone(),
        };
        let pod = prover.prove(&self.params, inputs)?;
        let public_statements = pod.pub_statements();

        Ok(MainPod {
            pod,
            params: self.params.clone(),
            public_statements,
        })
    }
}

#[derive(Debug, Clone, Serialize, Deserialize)]
#[serde(try_from = "SerializedMainPod", into = "SerializedMainPod")]
pub struct MainPod {
    pub pod: Box<dyn middleware::Pod>,
    /// In the order of the POD's public statements tree, which `op_input_st` indexes into:
    /// statements inherited from input POD 0, then imports, then statements deduced in this POD.
    pub public_statements: Vec<Statement>,
    pub params: Params,
}

impl fmt::Display for MainPod {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        writeln!(f, "MainPod: {}", self.pod.statements_root())?;
        writeln!(f, "  valid?  {}", self.pod.verify().is_ok())?;
        writeln!(f, "  statements:")?;
        for st in &self.pod.pub_statements() {
            writeln!(f, "    - {}", st)?;
        }
        Ok(())
    }
}

impl MainPod {
    pub fn statements_hash(&self) -> Hash {
        self.pod.statements_root()
    }
}

struct MainPodCompilerInputs<'a> {
    pub statements: &'a [(bool, Statement)],
    pub operations: &'a [Operation],
}

/// The compiler converts frontend::Operation into middleware::Operation
struct MainPodCompiler {
    params: Params,
    // Output
    statements: Vec<(bool, Statement)>, // Vec of (is_public, statement)
    operations: Vec<middleware::Operation>,
}

impl MainPodCompiler {
    fn new(params: &Params) -> Self {
        Self {
            params: params.clone(),
            statements: Vec::new(),
            operations: Vec::new(),
        }
    }

    fn push_st_op(&mut self, public: bool, st: Statement, op: middleware::Operation) {
        self.statements.push((public, st));
        self.operations.push(op);
        // Imports have a separate capacity limit for input statement rows.
        let num_imports = self
            .operations
            .iter()
            .filter(|op| op.is_open_input_statement())
            .count();
        if num_imports > self.params.max_open_input_statement_ops {
            panic!("too many open input statement operations");
        }
        if self.statements.len() - num_imports > self.params.max_statements {
            panic!("too many statements");
        }
    }

    fn compile_op_arg(&self, op_arg: &OperationArg) -> Option<Statement> {
        match op_arg {
            OperationArg::Statement(s) => Some(s.clone()),
            OperationArg::Literal(_v) => Some(Statement::None),
            OperationArg::Entry(_k, _v) => {
                // OperationArg::Entry is only used in the frontend.  The (key, value) will only
                // appear in the ValueOf statement in the backend.  This is because a new ValueOf
                // statement doesn't have any requirement on the key and value.
                None
            }
        }
    }

    fn compile_op(&self, op: &Operation) -> Result<middleware::Operation> {
        // TODO: Take Merkle proof into account.
        let mop_args =
            op.1.iter()
                .flat_map(|arg| self.compile_op_arg(arg))
                .collect_vec();
        Ok(middleware::Operation::op(op.0.clone(), &mop_args, &op.2)?)
    }

    fn compile_st_op(
        &mut self,
        public: bool,
        st: &Statement,
        op: &Operation,
        params: &Params,
    ) -> Result<()> {
        let middle_op = self.compile_op(op)?;
        let is_correct = middle_op.check(params, st)?;
        if !is_correct {
            // todo: improve error handling
            Err(Error::custom(format!(
                "Compile failed due to invalid deduction:\n {} ⇏ {}",
                middle_op, st
            )))
        } else {
            self.push_st_op(public, st.clone(), middle_op);
            Ok(())
        }
    }

    #[allow(clippy::type_complexity)]
    pub fn compile(
        mut self,
        inputs: MainPodCompilerInputs<'_>,
        params: &Params,
    ) -> Result<(
        Vec<(bool, Statement)>, // Vec of (is_public, statement)
        Vec<middleware::Operation>,
    )> {
        let MainPodCompilerInputs {
            statements,
            operations,
        } = inputs;
        for ((public, st), op) in statements.iter().zip_eq(operations.iter()) {
            self.compile_st_op(*public, st, op, params)?;
        }
        Ok((self.statements, self.operations))
    }
}

#[cfg(test)]
pub mod tests {
    use num::BigUint;

    use super::*;
    use crate::{
        backends::plonky2::{
            basetypes::DEFAULT_VD_SET, mainpod::Prover, mock::mainpod::MockProver,
            primitives::ec::schnorr::SecretKey, signer::Signer,
        },
        dict,
        examples::{
            attest_eth_friend, custom::eth_dos_request, great_boy_pod_full_flow,
            tickets_pod_full_flow, zu_kyc_pod_builder, zu_kyc_pod_request,
            zu_kyc_sign_dict_builders, EthDosHelper, MOCK_VD_SET,
        },
        lang::{load_module, SplitInfo},
        middleware::{
            containers::{Array, Set},
            register_mock_deserializers, AnchoredKey, Signer as _, Value,
        },
    };

    // Check that frontend public statements agree with those
    // embedded in a MainPod.
    fn check_public_statements(pod: &MainPod) -> Result<()> {
        std::iter::zip(pod.public_statements.clone(), pod.pod.pub_statements())
            .for_each(|(fes, s)| assert_eq!(fes, s));
        Ok(())
    }

    #[test]
    fn test_front_zu_kyc() -> Result<()> {
        let params = Params::default();
        let vd_set = &*MOCK_VD_SET;
        let (gov_id, pay_stub) = zu_kyc_sign_dict_builders(&params);

        println!("{}", gov_id);
        println!("{}", pay_stub);

        let gov_id_signer = Signer(SecretKey(1u32.into()));
        let gov_id = gov_id.sign(&gov_id_signer)?;
        println!("{}", gov_id);

        let pay_stub_signer = Signer(SecretKey(2u32.into()));
        let pay_stub = pay_stub.sign(&pay_stub_signer)?;
        println!("{}", pay_stub);

        let kyc_builder = zu_kyc_pod_builder(&params, vd_set, &gov_id, &pay_stub)?;
        println!("{}", kyc_builder);

        // prove kyc with MockProver and print it
        let prover = MockProver {};
        let kyc = kyc_builder.prove(&prover)?;

        println!("{}", kyc);

        kyc.pod.verify()?;

        let request = zu_kyc_pod_request(
            &Value::from(gov_id_signer.public_key()),
            &Value::from(pay_stub_signer.public_key()),
        )?;
        // Check the bindings of the "gov" and "pay" wildcards from the PodRequest
        let bindings = request.exact_match_pod(&*kyc.pod).unwrap();
        assert_eq!(
            *bindings.get("gov").unwrap(),
            gov_id.dict.commitment().into()
        );
        assert_eq!(
            *bindings.get("pay").unwrap(),
            pay_stub.dict.commitment().into()
        );

        check_public_statements(&kyc)
    }

    #[test]
    fn test_ethdos_recursive() -> Result<()> {
        let params = Params {
            max_statements: 24,
            max_open_input_statement_ops: 8,
            ..Default::default()
        };
        let vd_set = &*MOCK_VD_SET;

        let alice = Signer(SecretKey(1u32.into()));
        let bob = Signer(SecretKey(2u32.into()));
        let charlie = Signer(SecretKey(3u32.into()));
        let david = Signer(SecretKey(4u32.into()));

        let helper = EthDosHelper::new(&params, vd_set, alice.public_key())?;

        let prover = MockProver {};

        let alice_attestation = attest_eth_friend(&params, &alice, bob.public_key());
        let dist_1 = helper.dist_1(&alice_attestation)?.prove(&prover)?;
        dist_1.pod.verify()?;
        let request = eth_dos_request()?;
        assert!(request.exact_match_pod(&*dist_1.pod).is_ok());
        let bindings = request.exact_match_pod(&*dist_1.pod).unwrap();
        assert_eq!(*bindings.get("src").unwrap(), alice.public_key().into());
        assert_eq!(*bindings.get("dst").unwrap(), bob.public_key().into());
        assert_eq!(*bindings.get("distance").unwrap(), 1.into());

        let bob_attestation = attest_eth_friend(&params, &bob, charlie.public_key());
        let dist_2 = helper
            .dist_n_plus_1(&dist_1, &bob_attestation)?
            .prove(&prover)?;
        dist_2.pod.verify()?;
        assert!(request.exact_match_pod(&*dist_2.pod).is_ok());
        let bindings = request.exact_match_pod(&*dist_2.pod).unwrap();
        assert_eq!(*bindings.get("src").unwrap(), alice.public_key().into());
        assert_eq!(*bindings.get("dst").unwrap(), charlie.public_key().into());
        assert_eq!(*bindings.get("distance").unwrap(), 2.into());

        let charlie_attestation = attest_eth_friend(&params, &charlie, david.public_key());
        let dist_3 = helper
            .dist_n_plus_1(&dist_2, &charlie_attestation)?
            .prove(&prover)?;
        dist_3.pod.verify()?;
        assert!(request.exact_match_pod(&*dist_3.pod).is_ok());
        let bindings = request.exact_match_pod(&*dist_3.pod).unwrap();
        assert_eq!(*bindings.get("src").unwrap(), alice.public_key().into());
        assert_eq!(*bindings.get("dst").unwrap(), david.public_key().into());
        assert_eq!(*bindings.get("distance").unwrap(), 3.into());

        Ok(())
    }

    #[test]
    fn test_front_great_boy() -> Result<()> {
        let great_boy = great_boy_pod_full_flow()?;
        println!("{}", great_boy);

        // TODO: prove great_boy with MockProver and print it

        Ok(())
    }

    #[test]
    fn test_front_tickets() -> Result<()> {
        let builder = tickets_pod_full_flow(&Params::default(), &MOCK_VD_SET)?;
        println!("{}", builder);

        Ok(())
    }

    #[test]
    // Transitive equality not implemented yet
    #[should_panic]
    fn test_equal() {
        let params = Params::default();
        let vd_set = &*MOCK_VD_SET;

        let mut signed_builder = SignedDictBuilder::new(&params);
        signed_builder.insert("a", 1);
        signed_builder.insert("b", 1);
        let signer = Signer(SecretKey(1u32.into()));
        let signed_dict = signed_builder.sign(&signer).unwrap();

        let mut builder = MainPodBuilder::new(&params, vd_set);
        builder
            .pub_op(Operation::dict_signed_by(&signed_dict))
            .unwrap();

        let op_eq1 = Operation(
            OperationType::Native(NativeOperation::EqualFromEntries),
            vec![
                entry(&signed_dict, "a").unwrap(),
                entry(&signed_dict, "b").unwrap(),
            ],
            OperationAux::None,
        );
        let st1 = builder.op(true, vec![], op_eq1).unwrap();
        let op_eq2 = Operation(
            OperationType::Native(NativeOperation::EqualFromEntries),
            vec![
                entry(&signed_dict, "b").unwrap(),
                entry(&signed_dict, "a").unwrap(),
            ],
            OperationAux::None,
        );
        let st2 = builder.op(true, vec![], op_eq2).unwrap();

        let op_eq3 = Operation(
            OperationType::Native(NativeOperation::TransitiveEqualFromStatements),
            vec![OperationArg::Statement(st1), OperationArg::Statement(st2)],
            OperationAux::None,
        );
        builder.op(true, vec![], op_eq3).unwrap();

        let prover = MockProver {};
        let pod = builder.prove(&prover).unwrap();

        println!("{}", pod);
    }

    #[test]
    fn rejected_false_operation_preserves_builder() {
        let params = Params::default();
        let vd_set = &*MOCK_VD_SET;
        let mut builder = SignedDictBuilder::new(&params);

        builder.insert("num", 2);
        let signer = Signer(SecretKey(1u32.into()));
        let signed_dict = builder.sign(&signer).unwrap();

        let mut builder = MainPodBuilder::new(&params, vd_set);
        builder
            .pub_op(Operation::dict_signed_by(&signed_dict))
            .unwrap();
        let statements = builder.statements.clone();
        let operations = builder.operations.clone();
        let contains = builder.contains.clone();

        let error = builder
            .pub_op(Operation::gt(entry(&signed_dict, "num").unwrap(), 5))
            .expect_err("2 is not greater than 5");

        assert!(matches!(
            error,
            Error::Inner { inner, .. } if matches!(*inner, InnerError::OpInvalidArgs(_))
        ));
        assert_eq!(builder.statements, statements);
        assert_eq!(builder.operations, operations);
        assert_eq!(builder.contains, contains);
    }

    #[test]
    fn rejected_add_pod_preserves_builder() {
        let vd_set = &*MOCK_VD_SET;
        let mut input_builder = MainPodBuilder::new(&Params::default(), vd_set);
        input_builder.pub_op(Operation::eq(1, 1)).unwrap();
        let input_pod = input_builder.prove(&MockProver {}).unwrap();
        let mut builder = MainPodBuilder::new(
            &Params {
                max_input_pods: 0,
                ..Params::default()
            },
            vd_set,
        );

        builder
            .add_pod(input_pod)
            .expect_err("the input POD limit is zero");

        assert!(builder.input_pods.is_empty());
        assert!(builder.contains.is_empty());
    }

    #[test]
    fn invalid_open_input_index_returns_error() {
        let mut builder = MainPodBuilder::new(&Params::default(), &MOCK_VD_SET);

        builder
            .open_input_st(false, 0, &Statement::None)
            .expect_err("there are no input PODs");

        assert!(builder.statements.is_empty());
        assert!(builder.operations.is_empty());
    }

    #[test]
    fn public_statement_order_preserves_import_leaf_indices() {
        register_mock_deserializers();
        let params = Params::default();
        let mut source = MainPodBuilder::new(&params, &MOCK_VD_SET);
        let imported = source.pub_op(Operation::lt(1, 2)).unwrap();
        let source = source.prove(&MockProver {}).unwrap();

        let mut builder = MainPodBuilder::new(&params, &MOCK_VD_SET);
        builder.add_pod(source).unwrap();
        let local = builder.pub_op(Operation::eq(42, 42)).unwrap();
        builder.open_input_st(true, 0, &imported).unwrap();
        let pod = builder.prove(&MockProver {}).unwrap();
        pod.pod.verify().unwrap();
        assert_eq!(pod.public_statements, pod.pod.pub_statements());
        assert_eq!(pod.public_statements, vec![imported.clone(), local.clone()]);

        let restored: MainPod =
            serde_json::from_value(serde_json::to_value(&pod).unwrap()).unwrap();
        assert_eq!(restored.public_statements, pod.public_statements);
        restored.pod.verify().unwrap();

        // Open in the opposite order to the source's leaf order, including after serialization.
        for input in [pod, restored] {
            let mut consumer = MainPodBuilder::new(&params, &MOCK_VD_SET);
            consumer.add_pod(input).unwrap();
            consumer.open_input_st(true, 0, &local).unwrap();
            consumer.open_input_st(true, 0, &imported).unwrap();
            let output = consumer.prove(&MockProver {}).unwrap();
            output.pod.verify().unwrap();
            assert_eq!(
                output.public_statements,
                vec![local.clone(), imported.clone()]
            );
        }
    }

    #[test]
    fn missing_signed_dict_entry_returns_none() -> Result<()> {
        let signed =
            SignedDictBuilder::new(&Params::default()).sign(&Signer(SecretKey(1u32.into())))?;

        assert_eq!(signed.get("missing")?, None);
        assert_eq!(signed.get_statement("missing")?, None);
        Ok(())
    }

    #[test]
    fn rejected_insert_preserves_builder() {
        let mut builder = MainPodBuilder::new(
            &Params {
                max_statements: 0,
                ..Params::default()
            },
            &MOCK_VD_SET,
        );
        let statement = Statement::Contains(
            ValueRef::Literal(Value::from(1)),
            ValueRef::Literal(Value::from(2)),
            ValueRef::Literal(Value::from(3)),
        );
        let operation = Operation(
            OperationType::Native(NativeOperation::None),
            vec![],
            OperationAux::None,
        );

        builder
            .insert(false, (statement, operation))
            .expect_err("the statement limit is zero");

        assert!(builder.statements.is_empty());
        assert!(builder.operations.is_empty());
        assert!(builder.contains.is_empty());
    }

    #[test]
    fn public_insert_enforces_per_pod_limit_atomically() {
        let mut builder = MainPodBuilder::new(
            &Params {
                max_public_statements: 0,
                ..Params::default()
            },
            &MOCK_VD_SET,
        );
        let statement = Statement::equal(1, 1);

        builder
            .insert(true, (statement, Operation::eq(1, 1)))
            .expect_err("this POD cannot publish statements");

        assert!(builder.statements.is_empty());
        assert!(builder.operations.is_empty());
        assert!(builder.contains.is_empty());
    }

    #[test]
    fn public_op_enforces_per_pod_limit_atomically() {
        let mut builder = MainPodBuilder::new(
            &Params {
                max_public_statements: 1,
                ..Params::default()
            },
            &MOCK_VD_SET,
        );
        builder.pub_op(Operation::eq(1, 1)).unwrap();
        let statements = builder.statements.clone();
        let operations = builder.operations.clone();
        let contains = builder.contains.clone();

        builder
            .pub_op(Operation::eq(2, 2))
            .expect_err("the per-POD publication limit is full");

        assert_eq!(builder.statements, statements);
        assert_eq!(builder.operations, operations);
        assert_eq!(builder.contains, contains);
    }

    #[test]
    fn failed_public_op_does_not_promote_existing_statement() {
        let mut builder = MainPodBuilder::new(
            &Params {
                max_public_statements: 0,
                ..Params::default()
            },
            &MOCK_VD_SET,
        );
        let statement = builder.priv_op(Operation::eq(1, 1)).unwrap();

        builder
            .pub_op(Operation::eq(1, 1))
            .expect_err("this POD cannot promote the private statement");

        assert_eq!(builder.statements, vec![(false, statement)]);
        assert_eq!(builder.operations.len(), 1);
    }

    #[test]
    fn reveal_enforces_per_pod_limit_atomically() {
        let mut builder = MainPodBuilder::new(
            &Params {
                max_public_statements: 0,
                ..Params::default()
            },
            &MOCK_VD_SET,
        );
        let statement = builder.priv_op(Operation::eq(1, 1)).unwrap();

        let error = builder
            .reveal(&statement)
            .expect_err("this POD cannot publish statements");

        assert!(matches!(
            error,
            Error::Inner { inner, .. }
                if matches!(*inner, InnerError::TooManyPublicStatements(1, 0))
        ));
        assert_eq!(builder.statements, vec![(false, statement)]);
        assert_eq!(builder.operations.len(), 1);
    }

    #[test]
    fn public_input_statement_limits_preserve_builder() {
        let dict = dict!({"balance" => 10});
        let mut input_builder = MainPodBuilder::new(&Params::default(), &MOCK_VD_SET);
        let imported = input_builder
            .pub_op(Operation::dict_contains(dict.clone(), "balance", 10))
            .unwrap();
        let input_pod = input_builder.prove(&MockProver {}).unwrap();
        let params = Params {
            max_statements: 2,
            max_open_input_statement_ops: 1,
            max_public_statements: 1,
            ..Params::default()
        };
        let mut builder = MainPodBuilder::new(&params, &MOCK_VD_SET);
        builder.add_pod(input_pod).unwrap();
        builder.pub_op(Operation::eq(1, 1)).unwrap();
        let statements = builder.statements.clone();
        let operations = builder.operations.clone();
        let contains = builder.contains.clone();

        // Publication failure must discard the generated import as well as the local deduction.
        let error = builder
            .pub_op(Operation::eq(entry(&dict, "balance").unwrap(), 10))
            .expect_err("the publication limit is full even though both regions have space");
        assert!(matches!(
            error,
            Error::Inner { inner, .. }
                if matches!(*inner, InnerError::TooManyPublicStatements(2, 1))
        ));
        let import_op = builder.op_input_st(0, 0).unwrap();
        let error = builder
            .insert(true, (imported.clone(), import_op.clone()))
            .expect_err("input statements share the publication limit with local statements");
        assert!(matches!(
            error,
            Error::Inner { inner, .. }
                if matches!(*inner, InnerError::TooManyPublicStatements(2, 1))
        ));
        assert_eq!(builder.statements, statements);
        assert_eq!(builder.operations, operations);
        assert_eq!(builder.contains, contains);

        builder
            .insert(false, (imported.clone(), import_op))
            .unwrap();
        let statements = builder.statements.clone();
        let operations = builder.operations.clone();
        let contains = builder.contains.clone();
        builder
            .open_input_st(true, 0, &imported)
            .expect_err("the existing private input statement cannot be promoted");
        builder
            .reveal(&imported)
            .expect_err("the existing private input statement cannot be revealed");
        assert_eq!(builder.statements, statements);
        assert_eq!(builder.operations, operations);
        assert_eq!(builder.contains, contains);
        builder.prove(&MockProver {}).unwrap().pod.verify().unwrap();
    }

    #[test]
    fn inherited_public_statements_do_not_use_per_pod_allowance() {
        let mut input_builder = MainPodBuilder::new(&Params::default(), &MOCK_VD_SET);
        input_builder.pub_op(Operation::eq(10, 10)).unwrap();
        input_builder.pub_op(Operation::eq(11, 11)).unwrap();
        let input_pod = input_builder.prove(&MockProver {}).unwrap();

        let mut builder = MainPodBuilder::new(
            &Params {
                max_public_statements: 1,
                ..Params::default()
            },
            &MOCK_VD_SET,
        );
        builder.add_pod(input_pod).unwrap();
        builder.extend_input_pod0_public_statements().unwrap();
        builder.pub_op(Operation::eq(12, 12)).unwrap();

        let pod = builder.prove(&MockProver {}).unwrap();
        assert_eq!(pod.public_statements.len(), 3);
    }

    #[test]
    fn input_statement_row_limits_preserve_insert_state() {
        let params = Params {
            max_statements: 1,
            max_open_input_statement_ops: 1,
            ..Params::default()
        };
        let mut input_builder = MainPodBuilder::new(&Params::default(), &MOCK_VD_SET);
        let imported = input_builder.pub_op(Operation::lt(1, 2)).unwrap();
        let excess_import = input_builder.pub_op(Operation::lt(2, 3)).unwrap();
        let input_pod = input_builder.prove(&MockProver {}).unwrap();
        let mut builder = MainPodBuilder::new(&params, &MOCK_VD_SET);
        builder.add_pod(input_pod).unwrap();
        builder
            .insert(true, (Statement::equal(3, 3), Operation::eq(3, 3)))
            .unwrap();
        let import_op = builder.op_input_st(0, 0).unwrap();
        builder.insert(true, (imported, import_op)).unwrap();
        let statements = builder.statements.clone();
        let operations = builder.operations.clone();
        let contains = builder.contains.clone();

        let import_op = builder.op_input_st(0, 1).unwrap();
        let error = builder
            .insert(false, (excess_import, import_op))
            .expect_err("the input statement region is full");
        assert!(error.to_string().contains("input statement limit is 1"));
        assert!(matches!(
            error,
            Error::Inner { inner, .. }
                if matches!(*inner, InnerError::TooManyInputStatements(2, 1))
        ));
        let error = builder
            .insert(false, (Statement::equal(4, 4), Operation::eq(4, 4)))
            .expect_err("the universal statement region is full");
        assert!(matches!(
            error,
            Error::Inner { inner, .. }
                if matches!(*inner, InnerError::TooManyStatements(2, 1))
        ));

        assert_eq!(builder.statements, statements);
        assert_eq!(builder.operations, operations);
        assert_eq!(builder.contains, contains);
        builder.prove(&MockProver {}).unwrap().pod.verify().unwrap();
    }

    #[test]
    fn input_statement_row_limits_preserve_operation_plan() {
        let params = Params {
            max_statements: 1,
            max_open_input_statement_ops: 2,
            ..Params::default()
        };
        let mut input_builder = MainPodBuilder::new(&Params::default(), &MOCK_VD_SET);
        let dict = dict!({"a" => 1, "b" => 2, "c" => 3});
        input_builder
            .pub_op(Operation::dict_contains(dict.clone(), "a", 1))
            .unwrap();
        let second_import = input_builder
            .pub_op(Operation::dict_contains(dict.clone(), "b", 2))
            .unwrap();
        let third_import = input_builder
            .pub_op(Operation::dict_contains(dict.clone(), "c", 3))
            .unwrap();
        let input_pod = input_builder.prove(&MockProver {}).unwrap();
        let mut builder = MainPodBuilder::new(&params, &MOCK_VD_SET);
        builder.add_pod(input_pod).unwrap();
        builder
            .pub_op(Operation::eq(entry(&dict, "a").unwrap(), 1))
            .unwrap();
        let statements = builder.statements.clone();
        let operations = builder.operations.clone();
        let contains = builder.contains.clone();

        // The generated import must also be discarded when its dependent local statement fails.
        builder
            .pub_op(Operation::eq(entry(&dict, "b").unwrap(), 2))
            .expect_err("the universal statement region is full");
        assert_eq!(builder.statements, statements);
        assert_eq!(builder.operations, operations);
        assert_eq!(builder.contains, contains);

        builder.open_input_st(true, 0, &second_import).unwrap();
        let statements = builder.statements.clone();
        let operations = builder.operations.clone();
        let contains = builder.contains.clone();
        let error = builder
            .open_input_st(true, 0, &third_import)
            .expect_err("the input statement region is full");
        assert!(matches!(
            error,
            Error::Inner { inner, .. }
                if matches!(*inner, InnerError::TooManyInputStatements(3, 2))
        ));
        assert_eq!(builder.statements, statements);
        assert_eq!(builder.operations, operations);
        assert_eq!(builder.contains, contains);
        builder.prove(&MockProver {}).unwrap().pod.verify().unwrap();
    }

    #[test]
    fn rejected_reveal_preserves_builder() {
        let capacity = 2usize.pow(BASE_PARAMS.max_depth_public_statements_mt as u32);
        let mut input_builder = MainPodBuilder::new(&Params::default(), &MOCK_VD_SET);
        input_builder.pub_op(Operation::eq(-1, -1)).unwrap();
        let input_pod = input_builder.prove(&MockProver {}).unwrap();
        let params = Params {
            max_statements: capacity,
            max_public_statements: capacity,
            ..Params::default()
        };
        let mut builder = MainPodBuilder::new(&params, &MOCK_VD_SET);
        builder.add_pod(input_pod).unwrap();
        builder.extend_input_pod0_public_statements().unwrap();
        let mut statements = Vec::new();
        for value in 0..capacity {
            let statement = Statement::equal(value as i64, value as i64);
            builder
                .insert(
                    false,
                    (statement.clone(), Operation::eq(value as i64, value as i64)),
                )
                .unwrap();
            statements.push(statement);
        }
        for statement in &statements[..capacity - 1] {
            builder.reveal(statement).unwrap();
        }

        let error = builder
            .reveal(&statements[capacity - 1])
            .expect_err("the extended public tree is full");

        assert!(matches!(
            error,
            Error::Inner { inner, .. }
                if matches!(
                    *inner,
                    InnerError::TooManyExtendedPublicStatements(found, max)
                        if found == capacity + 1 && max == capacity
                )
        ));
        assert!(!builder.statements[capacity - 1].0);
        assert_eq!(
            builder
                .statements
                .iter()
                .filter(|(public, _)| *public)
                .count(),
            capacity - 1
        );
    }

    #[test]
    fn test_dictionaries() -> Result<()> {
        let params = Params::default();
        let vd_set = &*MOCK_VD_SET;
        let mut builder = SignedDictBuilder::new(&params);

        let dict = dict!({
            "a" => 1,
            "b" => 2,
            "c" => 3,
        });
        let dict_root = Value::from(dict.clone());
        builder.insert("dict", dict_root);

        let signer = Signer(SecretKey(1u32.into()));
        let signed_dict = builder.sign(&signer).unwrap();

        let mut builder = MainPodBuilder::new(&params, vd_set);
        builder
            .pub_op(Operation::dict_signed_by(&signed_dict))
            .unwrap();
        let st0 = signed_dict
            .get_statement("dict")?
            .expect("signed dictionary contains dict");
        let local = dict!({"key" => "a"});
        let st1 = builder
            .op(true, vec![], Operation::dict_contains(local, "key", "a"))
            .unwrap();

        builder.pub_op(Operation(
            // OperationType
            OperationType::Native(NativeOperation::DictContainsFromEntries),
            // Vec<OperationArg>
            vec![
                OperationArg::Statement(st0.clone()),
                OperationArg::Statement(st1),
                OperationArg::Literal(Value::from(1)),
            ],
            OperationAux::MerkleProof(dict.prove(&StrKey::from("a")).unwrap().1),
        ))?;

        let mut new_dict = dict.clone();
        new_dict.insert(&StrKey::from("d"), &Value::from(4))?;

        builder.pub_op(Operation(
            OperationType::Native(NativeOperation::DictInsertFromEntries),
            vec![
                OperationArg::Statement(st0.clone()),
                "d".into(),
                4.into(),
                Value::from(new_dict.clone()).into(),
            ],
            OperationAux::None,
        ))?;

        let mut new_old_dict = new_dict.clone();
        new_old_dict.delete(&StrKey::from("d"))?;

        assert_eq!(new_old_dict, dict);

        builder.pub_op(Operation(
            OperationType::Native(NativeOperation::DictDeleteFromEntries),
            vec![
                Value::from(new_dict).into(),
                "d".into(),
                OperationArg::Statement(st0.clone()),
            ],
            OperationAux::None,
        ))?;

        new_old_dict.update(&StrKey::from("c"), &55.into())?;

        builder.pub_op(Operation(
            OperationType::Native(NativeOperation::DictUpdateFromEntries),
            vec![
                OperationArg::Statement(st0.clone()),
                "c".into(),
                55.into(),
                Value::from(new_old_dict).into(),
            ],
            OperationAux::None,
        ))?;

        let main_prover = MockProver {};
        let main_pod = builder.prove(&main_prover).unwrap();

        println!("{}", main_pod);

        Ok(())
    }

    #[test]
    fn test_sets() -> Result<()> {
        let params = Params::default();
        let vd_set = &*MOCK_VD_SET;
        let mut builder = MainPodBuilder::new(&params, vd_set);

        let empty_set = Set::new([].into());

        let mut set1 = empty_set.clone();
        set1.insert(&1.into())?;

        let mut set2 = set1.clone();
        set2.delete(&1.into())?;

        assert_eq!(set2, empty_set);

        builder.pub_op(Operation(
            // OperationType
            OperationType::Native(NativeOperation::SetInsertFromEntries),
            // Vec<OperationArg>
            vec![
                Value::from(empty_set.clone()).into(),
                1.into(),
                Value::from(set1.clone()).into(),
            ],
            OperationAux::None,
        ))?;

        builder.pub_op(Operation(
            // OperationType
            OperationType::Native(NativeOperation::SetDeleteFromEntries),
            // Vec<OperationArg>
            vec![
                Value::from(set1.clone()).into(),
                1.into(),
                Value::from(empty_set.clone()).into(),
            ],
            OperationAux::None,
        ))?;

        let main_prover = MockProver {};
        let main_pod = builder.prove(&main_prover).unwrap();

        println!("{}", main_pod);

        Ok(())
    }

    #[test]
    fn test_arrays() -> Result<()> {
        let params = Params::default();
        let vd_set = &*MOCK_VD_SET;
        let mut builder = MainPodBuilder::new(&params, vd_set);

        let array1 = Array::new([1.into()].into());

        let mut array2 = array1.clone();
        array2.update(0, &5.into())?;

        builder.pub_op(Operation(
            // OperationType
            OperationType::Native(NativeOperation::ArrayUpdateFromEntries),
            // Vec<OperationArg>
            vec![
                Value::from(array1.clone()).into(),
                0.into(),
                5.into(),
                Value::from(array2.clone()).into(),
            ],
            OperationAux::None,
        ))?;

        let main_prover = MockProver {};
        let main_pod = builder.prove(&main_prover).unwrap();

        println!("{}", main_pod);

        Ok(())
    }

    #[test]
    fn test_public_key() -> Result<()> {
        let params = Params::default();
        let vd_set = &*MOCK_VD_SET;

        let sk = SecretKey::new_rand();
        let pk = sk.public_key();

        // Signed Dict contains public key as owner
        let mut builder = SignedDictBuilder::new(&params);
        builder.insert("owner", Value::from(pk));
        builder.insert("other_data", Value::from(123));
        let signer = Signer(SecretKey(1u32.into()));
        let signed_dict = builder.sign(&signer).unwrap();

        // Main POD proves ownership of the owner's secret key.
        let mut builder = MainPodBuilder::new(&params, vd_set);
        builder.pub_op(Operation::signed_by(
            Value::from(signed_dict.dict.clone()),
            Value::from(signed_dict.public_key),
            signed_dict.signature.clone(),
        ))?;

        let local = dict!({ "known_secret" => sk.clone() });
        let st0 = builder.priv_op(Operation::dict_contains(
            local,
            "known_secret",
            Value::from(sk),
        ))?;
        let st1 = builder.priv_op(Operation::dict_contains(
            signed_dict.dict,
            "owner",
            Value::from(pk),
        ))?;
        builder
            .pub_op(Operation(
                OperationType::Native(NativeOperation::PublicKeyFromEntries),
                vec![OperationArg::Statement(st0), OperationArg::Statement(st1)],
                OperationAux::None,
            ))
            .unwrap();

        // Prove Main POD to check.
        let main_prover = MockProver {};
        let main_pod = builder.prove(&main_prover).unwrap();

        println!("{}", main_pod);

        Ok(())
    }

    #[test]
    fn test_public_key_wrong_key() -> Result<()> {
        let params = Params::default();
        let vd_set = &*MOCK_VD_SET;

        let sk = SecretKey::new_rand();
        let pk = sk.public_key();

        // Signed POD contains public key as owner
        let mut builder = SignedDictBuilder::new(&params);
        builder.insert("owner", Value::from(pk));
        builder.insert("other_data", Value::from(123));
        let signer = Signer(SecretKey(1u32.into()));
        let signed_dict = builder.sign(&signer).unwrap();

        // Try to build with the wrong secret key.  The pre-proving checks
        // will catch this.
        let mut builder = MainPodBuilder::new(&params, vd_set);
        builder
            .pub_op(Operation::dict_signed_by(&signed_dict))
            .unwrap();
        let local = dict!({"known_secret" => SecretKey(BigUint::from(123u32))});
        let st0 = builder
            .op(
                true,
                vec![],
                Operation::dict_contains(local, "known_secret", SecretKey(BigUint::from(123u32))),
            )
            .unwrap();
        let st1 = signed_dict
            .get_statement("owner")?
            .expect("signed dictionary contains owner");
        assert!(builder
            .pub_op(Operation(
                // OperationType
                OperationType::Native(NativeOperation::PublicKeyFromEntries),
                // Vec<OperationArg>
                vec![OperationArg::Statement(st0), OperationArg::Statement(st1)],
                OperationAux::None,
            ))
            .is_err());

        Ok(())
    }

    #[test]
    fn test_public_key_wrong_type() -> Result<()> {
        let params = Params::default();
        let vd_set = &*MOCK_VD_SET;

        let sk = SecretKey::new_rand();
        let pk = sk.public_key();

        // Try to build with wrong type in 1st arg
        let mut builder = MainPodBuilder::new(&params, vd_set);
        let int2 = Value::from(123);
        let sk = Value::from(sk);
        assert!(builder
            .pub_op(Operation(
                // OperationType
                OperationType::Native(NativeOperation::PublicKeyFromEntries),
                // Vec<OperationArg>
                vec![OperationArg::Literal(sk), OperationArg::Literal(int2),],
                OperationAux::None,
            ))
            .is_err());

        // Try to build with wrong type in 2nd arg
        let mut builder = MainPodBuilder::new(&params, vd_set);
        let pk = Value::from(pk);
        let int1 = Value::from(123);
        assert!(builder
            .pub_op(Operation(
                // OperationType
                OperationType::Native(NativeOperation::PublicKeyFromEntries),
                // Vec<OperationArg>
                vec![
                    OperationArg::Literal(int1),
                    OperationArg::Literal(pk.clone()),
                ],
                OperationAux::None,
            ))
            .is_err());

        Ok(())
    }

    #[test]
    fn test_reject_unsound_statement() {
        let params = Params::default();
        let vd_set = &*MOCK_VD_SET;
        let mut builder = MainPodBuilder::new(&params, vd_set);
        let local = dict!({"a" => 3, "b" => 27});
        let value_of_a = builder
            .priv_op(Operation::dict_contains(local.clone(), "a", 3))
            .unwrap();
        let value_of_b = builder
            .priv_op(Operation::dict_contains(local.clone(), "b", 27))
            .unwrap();
        let st = Statement::equal(
            AnchoredKey::from((&local, "a")),
            AnchoredKey::from((&local, "b")),
        );
        let op = Operation(
            OperationType::Native(NativeOperation::EqualFromEntries),
            vec![
                OperationArg::Statement(value_of_a),
                OperationArg::Statement(value_of_b),
            ],
            OperationAux::None,
        );
        builder.insert(false, (st, op)).unwrap();

        let error = builder
            .prove(&MockProver {})
            .expect_err("the claimed equality does not follow from the operation");
        assert!(matches!(
            error,
            Error::Inner { inner, .. }
                if matches!(
                    *inner,
                    InnerError::Custom(ref message)
                        if message.contains("Compile failed due to invalid deduction")
                )
        ));
        assert_eq!(builder.statements.len(), 3);
        assert_eq!(builder.operations.len(), 3);
    }

    #[test]
    fn test_wildcard_values() -> Result<()> {
        let params = Params::default();
        let vd_set = &*MOCK_VD_SET;

        let input = r#"
        Test(a, b) = OR(
            Equal(a, 5)
            Equal(b, 5)
        )
        "#;
        let module = load_module(input, "test", &params, &[]).unwrap();
        let batch = module.batch.clone();
        let pred_test = batch.predicate_ref_by_name("Test").unwrap();

        // Try to build with wrong type in 1st arg
        let mut builder = MainPodBuilder::new(&params, vd_set);
        let st0 = builder.priv_op(Operation::eq(5, 5)).unwrap();
        let wildcard_values = vec![(1, Value::from(42))];
        let st = builder
            .op(
                true,
                wildcard_values,
                Operation::custom(pred_test, [st0, Statement::None]),
            )
            .unwrap();
        let st_args = st.args();
        assert_eq!(StatementArg::Literal(Value::from(5)), st_args[0]);
        assert_eq!(StatementArg::Literal(Value::from(42)), st_args[1]);

        let prover = MockProver {};
        let pod = builder.prove(&prover).unwrap();
        pod.pod.verify().unwrap();

        Ok(())
    }

    #[test]
    fn test_wildcard_predicate() -> Result<()> {
        let mock = true;
        let params = Params::default();

        let mock_prover = MockProver {};
        let real_prover = Prover {};
        let (vd_set, prover): (_, &dyn MainPodProver) = if mock {
            (&VDSet::new(&[]), &mock_prover)
        } else {
            println!("Prebuilding circuits to calculate vd_set...");
            let vd_set = &*DEFAULT_VD_SET;
            println!("vd_set calculation complete");
            (vd_set, &real_prover)
        };

        let input = r#"
        Test(a, b, private: c) = AND(
            Equal(a, 5)
            b(1, 5)
            c(6, 3)
        )
        "#;
        let module = load_module(input, "test", &params, &[]).unwrap();
        let batch = module.batch.clone();
        let pred_test = batch.predicate_ref_by_name("Test").unwrap();

        let mut builder = MainPodBuilder::new(&params, vd_set);
        let st0 = builder.priv_op(Operation::eq(5, 5)).unwrap();
        let st1 = builder.priv_op(Operation::lt(1, 5)).unwrap();
        let st2 = builder.priv_op(Operation::ne(6, 3)).unwrap();
        let _st = builder
            .op(true, vec![], Operation::custom(pred_test, [st0, st1, st2]))
            .unwrap();

        let pod = builder.prove(prover).unwrap();
        pod.pod.verify().unwrap();

        let input = r#"
        Test(a, b, private: c) = OR(
            Equal(a, 5)
            b(1, 5)
            c(6, 3)
        )
        "#;
        let module = load_module(input, "test", &params, &[]).unwrap();
        let batch = module.batch.clone();
        let pred_test = batch.predicate_ref_by_name("Test").unwrap();

        let mut builder = MainPodBuilder::new(&params, vd_set);
        let st0 = Statement::None;
        let st1 = builder.priv_op(Operation::lt(1, 5)).unwrap();
        let st2 = Statement::None;
        let _st = builder
            .op(true, vec![], Operation::custom(pred_test, [st0, st1, st2]))
            .unwrap();

        let pod = builder.prove(prover).unwrap();
        pod.pod.verify().unwrap();

        Ok(())
    }

    /// Build the signed dictionary used by split-predicate tests.
    fn signed_dict_a_to_f(params: &Params) -> Result<SignedDict> {
        let mut builder = SignedDictBuilder::new(params);
        for (index, key) in ["a", "b", "c", "d", "e", "f"].iter().enumerate() {
            builder.insert(*key, index as i64 + 1);
        }
        builder.sign(&Signer(SecretKey(1u32.into())))
    }

    #[test]
    fn test_apply_predicate_e2e() -> Result<()> {
        // End-to-end test of apply_predicate with MockProver
        // Tests a split predicate being applied through the full pipeline
        let params = Params::default();
        let vd_set = &*MOCK_VD_SET;

        // Create a predicate that will split (6 Equal statements)
        // The predicate checks that values at different keys are equal to specific literals
        let input = r#"
            large_pred(A) = AND(
                Equal(A["a"], 1)
                Equal(A["b"], 2)
                Equal(A["c"], 3)
                Equal(A["d"], 4)
                Equal(A["e"], 5)
                Equal(A["f"], 6)
            )
        "#;

        // Parse and batch the predicate (this handles splitting internally)
        let module = load_module(input, "test", &params, &[])?;

        // Verify it was split
        let Some(SplitInfo::Chain(chain_info)) = module.splits.get("large_pred") else {
            panic!("expected a chain split for large_pred");
        };
        assert_eq!(chain_info.chain_pieces.len(), 2);
        assert_eq!(chain_info.real_statement_count, 6);

        let signed_dict = signed_dict_a_to_f(&params)?;

        // Build the main pod
        let mut builder = MainPodBuilder::new(&params, vd_set);
        builder.pub_op(Operation::dict_signed_by(&signed_dict))?;

        // Create 6 Equal statements (one for each predicate constraint) in original order
        // Each proves that signed_dict["x"] = n, matching the Equal(A["x"], n) template
        let st_a = builder.priv_op(Operation::eq(entry(&signed_dict, "a")?, 1))?;
        let st_b = builder.priv_op(Operation::eq(entry(&signed_dict, "b")?, 2))?;
        let st_c = builder.priv_op(Operation::eq(entry(&signed_dict, "c")?, 3))?;
        let st_d = builder.priv_op(Operation::eq(entry(&signed_dict, "d")?, 4))?;
        let st_e = builder.priv_op(Operation::eq(entry(&signed_dict, "e")?, 5))?;
        let st_f = builder.priv_op(Operation::eq(entry(&signed_dict, "f")?, 6))?;

        // Pass statements in original declaration order
        let statements = vec![st_a, st_b, st_c, st_d, st_e, st_f];

        // Use apply_predicate (primary API) to automatically wire the split chain
        let result = module.apply_predicate(&mut builder, "large_pred", statements, true)?;

        // The result should be a valid statement
        let predicate = module.predicate_ref_by_name("large_pred").unwrap();
        match &result {
            Statement::Custom(pred_ref, _) => {
                assert_eq!(pred_ref, &predicate);
            }
            _ => panic!("Expected Statement::Custom, got {:?}", result),
        }

        // Prove with MockProver
        let prover = MockProver {};
        let pod = builder.prove(&prover)?;

        // Verify the pod
        pod.pod.verify()?;

        Ok(())
    }

    #[test]
    fn test_apply_predicate_with_shadowed_continuation_name_e2e() -> Result<()> {
        // Force the generated continuation to avoid an existing source name.
        let params = Params::default();
        let vd_set = &*MOCK_VD_SET;

        let input = r#"
            large_pred_1(A) = AND(
                Equal(A["a"], 1)
            )

            large_pred(A) = AND(
                Equal(A["a"], 1)
                Equal(A["b"], 2)
                Equal(A["c"], 3)
                Equal(A["d"], 4)
                Equal(A["e"], 5)
                Equal(A["f"], 6)
            )
        "#;

        let module = load_module(input, "test", &params, &[])?;

        let Some(SplitInfo::Chain(chain_info)) = module.splits.get("large_pred") else {
            panic!("expected a chain split for large_pred");
        };
        assert_eq!(
            chain_info
                .chain_pieces
                .iter()
                .map(|piece| piece.name.as_str())
                .collect::<Vec<_>>(),
            vec!["large_pred_1_", "large_pred"]
        );

        let signed_dict = signed_dict_a_to_f(&params)?;

        let mut builder = MainPodBuilder::new(&params, vd_set);
        builder.pub_op(Operation::dict_signed_by(&signed_dict))?;

        let statements = vec![
            builder.priv_op(Operation::eq(entry(&signed_dict, "a")?, 1))?,
            builder.priv_op(Operation::eq(entry(&signed_dict, "b")?, 2))?,
            builder.priv_op(Operation::eq(entry(&signed_dict, "c")?, 3))?,
            builder.priv_op(Operation::eq(entry(&signed_dict, "d")?, 4))?,
            builder.priv_op(Operation::eq(entry(&signed_dict, "e")?, 5))?,
            builder.priv_op(Operation::eq(entry(&signed_dict, "f")?, 6))?,
        ];

        module.apply_predicate(&mut builder, "large_pred", statements, true)?;

        let prover = MockProver {};
        let pod = builder.prove(&prover)?;
        pod.pod.verify()?;

        Ok(())
    }

    #[test]
    fn test_apply_predicate_with_higher_order_call_e2e() -> Result<()> {
        // Exercise predicate wildcard promotion across split links.
        let params = Params::default();
        let vd_set = &*MOCK_VD_SET;

        let input = r#"
            holder(A, private: P) = AND(
                P(A["a"], 7)
                Equal(A["b"], 2)
                Equal(A["c"], 3)
                Lt(A["b"], A["c"])
                P(A["d"], 8)
                Equal(A["e"], 5)
                Equal(A["f"], 6)
            )
        "#;

        let module = load_module(input, "test", &params, &[])?;

        let Some(SplitInfo::Chain(chain_info)) = module.splits.get("holder") else {
            panic!("expected a chain split for holder");
        };
        assert_eq!(chain_info.chain_pieces.len(), 2);

        // The continuation takes the predicate-valued wildcard as a public arg.
        let continuation = module
            .predicate_ref_by_name(&chain_info.chain_pieces[0].name)
            .expect("continuation is in the batch")
            .predicate()
            .clone();
        assert!(
            continuation.wildcard_names()[..continuation.args_len()]
                .iter()
                .any(|name| name == "P"),
            "expected P among the continuation's public args: {:?}",
            continuation.wildcard_names()
        );

        let signed_dict = signed_dict_a_to_f(&params)?;

        let mut builder = MainPodBuilder::new(&params, vd_set);
        builder.pub_op(Operation::dict_signed_by(&signed_dict))?;

        // Source order; `apply_predicate` reorders into split order.
        let statements = vec![
            builder.priv_op(Operation::ne(entry(&signed_dict, "a")?, 7))?,
            builder.priv_op(Operation::eq(entry(&signed_dict, "b")?, 2))?,
            builder.priv_op(Operation::eq(entry(&signed_dict, "c")?, 3))?,
            builder.priv_op(Operation::lt(
                entry(&signed_dict, "b")?,
                entry(&signed_dict, "c")?,
            ))?,
            builder.priv_op(Operation::ne(entry(&signed_dict, "d")?, 8))?,
            builder.priv_op(Operation::eq(entry(&signed_dict, "e")?, 5))?,
            builder.priv_op(Operation::eq(entry(&signed_dict, "f")?, 6))?,
        ];

        module.apply_predicate(&mut builder, "holder", statements, true)?;

        let prover = MockProver {};
        let pod = builder.prove(&prover)?;
        pod.pod.verify()?;

        Ok(())
    }

    #[test]
    fn test_apply_tree_split_disjunction_e2e() -> Result<()> {
        // A 30-branch disjunction splits into a tree (6 leaves, 2 internal
        // nodes, root); discharging one branch costs 3 operations instead of
        // walking a chain to the branch's position.
        let params = Params::default();
        let vd_set = &*MOCK_VD_SET;

        let branches: String = (0..30)
            .map(|i| format!("Equal(A[\"k{}\"], {})\n", i, i))
            .collect();
        let input = format!("big_or(A) = OR(\n{})", branches);

        let module = load_module(&input, "test", &params, &[])?;

        let Some(SplitInfo::Tree(tree_info)) = module.splits.get("big_or") else {
            panic!("expected a tree split for big_or");
        };
        assert_eq!(tree_info.nodes.len(), 9);
        assert_eq!(tree_info.real_statement_count(), 30);

        // Prove branch 17 only.
        let mut signed_builder = SignedDictBuilder::new(&params);
        signed_builder.insert("k17", 17);
        let signer = Signer(SecretKey(1u32.into()));
        let signed_dict = signed_builder.sign(&signer)?;

        let mut builder = MainPodBuilder::new(&params, vd_set);
        builder.pub_op(Operation::dict_signed_by(&signed_dict))?;
        let st_branch = builder.priv_op(Operation::eq(entry(&signed_dict, "k17")?, 17))?;

        let mut statements = vec![Statement::None; 30];
        statements[17] = st_branch;

        let mut op_count = 0;
        let result = module.apply_predicate_with(
            "big_or",
            statements,
            true,
            |is_public, op| -> Result<Statement> {
                op_count += 1;
                if is_public {
                    builder.pub_op(op)
                } else {
                    builder.priv_op(op)
                }
            },
        )?;
        assert_eq!(op_count, 3);

        let predicate = module.predicate_ref_by_name("big_or").unwrap();
        match &result {
            Statement::Custom(pred_ref, _) => assert_eq!(pred_ref, &predicate),
            _ => panic!("Expected Statement::Custom, got {:?}", result),
        }

        let prover = MockProver {};
        let pod = builder.prove(&prover)?;
        pod.pod.verify()?;

        Ok(())
    }
}
