use std::{
    fmt::{self, Display},
    iter,
    str::FromStr,
};

use plonky2::field::types::Field;
use schemars::JsonSchema;
use serde::{Deserialize, Serialize};
use strum_macros::FromRepr;

use crate::middleware::{
    self, hash_tagged, AnchoredKey, CustomPredicateRef, Error, Hash, HashDomain, Params, Result,
    ToFields, Value, F, VALUE_SIZE,
};

pub const STATEMENT_ARG_F_LEN: usize = 8;

/// Number of bits used to encode the kind of one statement argument.
pub const STATEMENT_ARG_KIND_BITS: usize = 2;

/// Packs the kinds of the statement arguments into one field element.
///
/// Argument `i` contributes two bits: `present` at bit `2i` and `key` at bit `2i + 1`:
/// - `None` => `(0, 0)`
/// - `Literal` => `(1, 0)`
/// - `Key` => `(1, 1)`
///
/// Missing trailing arguments (up to `max_statement_args`) are `None`. The kinds are what
/// distinguishes `None` from `Literal(0)` and `Key(root, 0)` from `Literal(root)`, which share
/// their 8-element encodings.
pub fn statement_arg_kinds_field<'a>(args: impl IntoIterator<Item = &'a StatementArg>) -> F {
    let mut kinds: u64 = 0;
    for (i, arg) in args
        .into_iter()
        .chain(iter::repeat(&StatementArg::None))
        .take(Params::max_statement_args())
        .enumerate()
    {
        let (present, key) = arg.kind_bits();
        kinds |= (present as u64) << (STATEMENT_ARG_KIND_BITS * i);
        kinds |= (key as u64) << (STATEMENT_ARG_KIND_BITS * i + 1);
    }
    F::from_canonical_u64(kinds)
}

#[derive(Clone, Copy, Debug, FromRepr, PartialEq, Eq, Hash, Serialize, Deserialize, JsonSchema)]
pub enum NativePredicate {
    None = 0,  // Always true
    False = 1, // Always false
    Equal = 2,
    NotEqual = 3,
    LtEq = 4,
    Lt = 5,
    Contains = 6,
    NotContains = 7,
    Sum = 8,
    Product = 9,
    Max = 10,
    Hash = 11,
    PublicKey = 12,
    SignedBy = 13,
    ContainerInsert = 14,
    ContainerUpdate = 15,
    ContainerDelete = 16,

    // Syntactic sugar predicates.  These predicates are not supported by the backend.  The
    // frontend compiler is responsible of translating these predicates into the predicates above.
    DictContains = 1000,
    DictNotContains = 1001,
    SetContains = 1002,
    SetNotContains = 1003,
    ArrayContains = 1004, // there is no ArrayNotContains
    GtEq = 1005,
    Gt = 1006,
    DictInsert = 1009,
    DictUpdate = 1010,
    DictDelete = 1011,
    SetInsert = 1012,
    SetDelete = 1013,
    ArrayUpdate = 1014,
}

impl NativePredicate {
    pub fn arity(&self) -> usize {
        match self {
            NativePredicate::None | NativePredicate::False => 0,
            NativePredicate::Equal
            | NativePredicate::NotEqual
            | NativePredicate::Lt
            | NativePredicate::Gt
            | NativePredicate::GtEq
            | NativePredicate::LtEq
            | NativePredicate::NotContains
            | NativePredicate::SetNotContains
            | NativePredicate::DictNotContains
            | NativePredicate::PublicKey
            | NativePredicate::SignedBy
            | NativePredicate::SetContains => 2,
            NativePredicate::Contains
            | NativePredicate::DictContains
            | NativePredicate::ArrayContains
            | NativePredicate::Sum
            | NativePredicate::Product
            | NativePredicate::Max
            | NativePredicate::Hash
            | NativePredicate::SetInsert
            | NativePredicate::SetDelete
            | NativePredicate::DictDelete
            | NativePredicate::ContainerDelete => 3,
            NativePredicate::DictInsert
            | NativePredicate::DictUpdate
            | NativePredicate::ArrayUpdate
            | NativePredicate::ContainerInsert
            | NativePredicate::ContainerUpdate => 4,
        }
    }
}

impl Display for NativePredicate {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let s = match self {
            NativePredicate::None => "None",
            NativePredicate::False => "False",
            NativePredicate::Equal => "Equal",
            NativePredicate::NotEqual => "NotEqual",
            NativePredicate::Lt => "Lt",
            NativePredicate::LtEq => "LtEq",
            NativePredicate::Gt => "Gt",
            NativePredicate::GtEq => "GtEq",
            NativePredicate::Contains => "Contains",
            NativePredicate::NotContains => "NotContains",
            NativePredicate::Sum => "Sum",
            NativePredicate::Product => "Product",
            NativePredicate::Max => "Max",
            NativePredicate::Hash => "Hash",
            NativePredicate::PublicKey => "PublicKey",
            NativePredicate::SignedBy => "SignedBy",
            NativePredicate::ContainerInsert => "ContainerInsert",
            NativePredicate::ContainerUpdate => "ContainerUpdate",
            NativePredicate::ContainerDelete => "ContainerDelete",
            NativePredicate::DictContains => "DictContains",
            NativePredicate::DictNotContains => "DictNotContains",
            NativePredicate::ArrayContains => "ArrayContains",
            NativePredicate::SetContains => "SetContains",
            NativePredicate::SetNotContains => "SetNotContains",
            NativePredicate::DictInsert => "DictInsert",
            NativePredicate::DictUpdate => "DictUpdate",
            NativePredicate::DictDelete => "DictDelete",
            NativePredicate::SetInsert => "SetInsert",
            NativePredicate::SetDelete => "SetDelete",
            NativePredicate::ArrayUpdate => "ArrayUpdate",
        };
        write!(f, "{}", s)
    }
}

impl ToFields for NativePredicate {
    fn to_fields(&self) -> Vec<F> {
        vec![F::from_canonical_u64(*self as u64)]
    }
}

impl FromStr for NativePredicate {
    type Err = Error;
    fn from_str(s: &str) -> Result<Self> {
        match s {
            "Equal" => Ok(NativePredicate::Equal),
            "NotEqual" => Ok(NativePredicate::NotEqual),
            "Gt" => Ok(NativePredicate::Gt),
            "GtEq" => Ok(NativePredicate::GtEq),
            "Lt" => Ok(NativePredicate::Lt),
            "LtEq" => Ok(NativePredicate::LtEq),
            "Contains" => Ok(NativePredicate::Contains),
            "NotContains" => Ok(NativePredicate::NotContains),
            "Sum" => Ok(NativePredicate::Sum),
            "Product" => Ok(NativePredicate::Product),
            "Max" => Ok(NativePredicate::Max),
            "Hash" => Ok(NativePredicate::Hash),
            "PublicKey" => Ok(NativePredicate::PublicKey),
            "SignedBy" => Ok(NativePredicate::SignedBy),
            "ContainerInsert" => Ok(NativePredicate::ContainerInsert),
            "ContainerUpdate" => Ok(NativePredicate::ContainerUpdate),
            "ContainerDelete" => Ok(NativePredicate::ContainerDelete),
            "DictContains" => Ok(NativePredicate::DictContains),
            "DictNotContains" => Ok(NativePredicate::DictNotContains),
            "ArrayContains" => Ok(NativePredicate::ArrayContains),
            "SetContains" => Ok(NativePredicate::SetContains),
            "SetNotContains" => Ok(NativePredicate::SetNotContains),
            "DictInsert" => Ok(NativePredicate::DictInsert),
            "DictUpdate" => Ok(NativePredicate::DictUpdate),
            "DictDelete" => Ok(NativePredicate::DictDelete),
            "SetInsert" => Ok(NativePredicate::SetInsert),
            "SetDelete" => Ok(NativePredicate::SetDelete),
            "ArrayUpdate" => Ok(NativePredicate::ArrayUpdate),
            "None" => Ok(NativePredicate::None),
            "False" => Ok(NativePredicate::False),
            _ => Err(Error::custom(format!("Invalid native predicate: {}", s))),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize, JsonSchema)]
pub struct IntroPredicateRef {
    pub name: String,
    pub args_len: usize,
    pub verifier_data_hash: middleware::Hash,
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize, JsonSchema)]
#[serde(tag = "type", content = "value")]
pub enum Predicate {
    Native(NativePredicate),
    BatchSelf(usize),
    Custom(CustomPredicateRef),
    Intro(IntroPredicateRef),
}

impl From<NativePredicate> for Predicate {
    fn from(v: NativePredicate) -> Self {
        Self::Native(v)
    }
}

#[derive(Clone, Copy)]
pub enum PredicatePrefix {
    Native = 1,
    BatchSelf = 2,
    Custom = 3,
    Intro = 4,
}

impl From<PredicatePrefix> for F {
    fn from(prefix: PredicatePrefix) -> Self {
        Self::from_canonical_usize(prefix as usize)
    }
}

impl ToFields for Predicate {
    fn to_fields(&self) -> Vec<F> {
        // serialize:
        // NativePredicate(id) as (1, id, 0...) -- id: usize
        // BatchSelf(i) as (2, i, 0...) -- i: usize
        // CustomPredicateRef(pb, i) as
        // (3, [hash of pb], i, 0...) -- pb hashes to 4 field elements
        //                            -- i: usize
        // IntroPredicateRef(vd_hash) as
        // (4, [vd_hash], 0...)

        // in every case: pad to `Params::predicate_size()` field elements
        let mut fields: Vec<F> = match self {
            Self::Native(p) => iter::once(F::from(PredicatePrefix::Native))
                .chain(p.to_fields())
                .collect(),
            Self::BatchSelf(i) => iter::once(F::from(PredicatePrefix::BatchSelf))
                .chain(iter::once(F::from_canonical_usize(*i)))
                .collect(),
            Self::Custom(CustomPredicateRef { batch, index }) => {
                iter::once(F::from(PredicatePrefix::Custom))
                    .chain(batch.id().0)
                    .chain(iter::once(F::from_canonical_usize(*index)))
                    .collect()
            }
            Self::Intro(IntroPredicateRef {
                verifier_data_hash, ..
            }) => iter::once(F::from(PredicatePrefix::Intro))
                .chain(verifier_data_hash.0)
                .collect(),
        };
        fields.resize_with(Params::predicate_size(), || F::from_canonical_u64(0));
        fields
    }
}

impl Predicate {
    pub fn hash(&self) -> middleware::Hash {
        hash_tagged(HashDomain::Predicate, &self.to_fields())
    }
}

impl fmt::Display for Predicate {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            Self::Native(p) => write!(f, "{:?}", p),
            Self::BatchSelf(i) => write!(f, "self.{}", i),
            Self::Custom(CustomPredicateRef { batch, index }) => {
                if f.alternate() {
                    write!(
                        f,
                        "{}.{}:{}",
                        batch.name,
                        index,
                        batch.predicates()[*index].name
                    )
                } else {
                    write!(f, "{}", batch.predicates()[*index].name)
                }
            }
            Self::Intro(IntroPredicateRef { name, .. }) => write!(f, "{}", name),
        }
    }
}

/// Type encapsulating statements with their associated arguments.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize, JsonSchema)]
#[serde(tag = "predicate", content = "args")]
pub enum Statement {
    None,
    Equal(ValueRef, ValueRef),
    NotEqual(ValueRef, ValueRef),
    LtEq(ValueRef, ValueRef),
    Lt(ValueRef, ValueRef),
    Contains(
        /* root  */ ValueRef,
        /* key   */ ValueRef,
        /* value */ ValueRef,
    ),
    NotContains(/* root  */ ValueRef, /* key   */ ValueRef),
    Sum(ValueRef, ValueRef, ValueRef),
    Product(ValueRef, ValueRef, ValueRef),
    Max(ValueRef, ValueRef, ValueRef),
    Hash(ValueRef, ValueRef, ValueRef),
    PublicKey(ValueRef, ValueRef),
    SignedBy(ValueRef, ValueRef),
    ContainerInsert(
        /* old_root */ ValueRef,
        /*   key    */ ValueRef,
        /*  value   */ ValueRef,
        /* new_root */ ValueRef,
    ),
    ContainerUpdate(
        /* old_root */ ValueRef,
        /*   key    */ ValueRef,
        /*  value   */ ValueRef,
        /* new_root */ ValueRef,
    ),
    ContainerDelete(
        /* old_root */ ValueRef,
        /*   key    */ ValueRef,
        /* new_root */ ValueRef,
    ),
    Custom(CustomPredicateRef, Vec<ValueRef>),
    Intro(IntroPredicateRef, Vec<ValueRef>),
}

macro_rules! statement_constructor {
    ($var_name: ident, $cons_name: ident, 2) => {
        pub fn $var_name(v1: impl Into<ValueRef>, v2: impl Into<ValueRef>) -> Self {
            Self::$cons_name(v1.into(), v2.into())
        }
    };
    ($var_name: ident, $cons_name: ident, 3) => {
        pub fn $var_name(
            v1: impl Into<ValueRef>,
            v2: impl Into<ValueRef>,
            v3: impl Into<ValueRef>,
        ) -> Self {
            Self::$cons_name(v1.into(), v2.into(), v3.into())
        }
    };
    ($var_name: ident, $cons_name: ident, 4) => {
        pub fn $var_name(
            v1: impl Into<ValueRef>,
            v2: impl Into<ValueRef>,
            v3: impl Into<ValueRef>,
            v4: impl Into<ValueRef>,
        ) -> Self {
            Self::$cons_name(v1.into(), v2.into(), v3.into(), v4.into())
        }
    };
}

impl Statement {
    pub fn is_none(&self) -> bool {
        self == &Self::None
    }
    statement_constructor!(equal, Equal, 2);
    statement_constructor!(not_equal, NotEqual, 2);
    statement_constructor!(lt_eq, LtEq, 2);
    statement_constructor!(lt, Lt, 2);
    statement_constructor!(contains, Contains, 3);
    statement_constructor!(not_contains, NotContains, 2);
    statement_constructor!(sum, Sum, 3);
    statement_constructor!(product, Product, 3);
    statement_constructor!(max, Max, 3);
    statement_constructor!(_hash, Hash, 3);
    statement_constructor!(public_key, PublicKey, 2);
    statement_constructor!(signed_by, SignedBy, 2);
    statement_constructor!(insert, ContainerInsert, 4);
    statement_constructor!(update, ContainerUpdate, 4);
    statement_constructor!(delete, ContainerDelete, 3);
    pub fn predicate(&self) -> Predicate {
        use Predicate::*;
        match self {
            Self::None => Native(NativePredicate::None),
            Self::Equal(_, _) => Native(NativePredicate::Equal),
            Self::NotEqual(_, _) => Native(NativePredicate::NotEqual),
            Self::LtEq(_, _) => Native(NativePredicate::LtEq),
            Self::Lt(_, _) => Native(NativePredicate::Lt),
            Self::Contains(_, _, _) => Native(NativePredicate::Contains),
            Self::NotContains(_, _) => Native(NativePredicate::NotContains),
            Self::Sum(_, _, _) => Native(NativePredicate::Sum),
            Self::Product(_, _, _) => Native(NativePredicate::Product),
            Self::Max(_, _, _) => Native(NativePredicate::Max),
            Self::Hash(_, _, _) => Native(NativePredicate::Hash),
            Self::PublicKey(_, _) => Native(NativePredicate::PublicKey),
            Self::SignedBy(_, _) => Native(NativePredicate::SignedBy),
            Self::ContainerInsert(_, _, _, _) => Native(NativePredicate::ContainerInsert),
            Self::ContainerUpdate(_, _, _, _) => Native(NativePredicate::ContainerUpdate),
            Self::ContainerDelete(_, _, _) => Native(NativePredicate::ContainerDelete),
            Self::Custom(cpr, _) => Custom(cpr.clone()),
            Self::Intro(ir, _) => Intro(ir.clone()),
        }
    }
    pub fn args(&self) -> Vec<StatementArg> {
        match self.clone() {
            Self::None => vec![],
            Self::Equal(ak1, ak2) => vec![ak1.into(), ak2.into()],
            Self::NotEqual(ak1, ak2) => vec![ak1.into(), ak2.into()],
            Self::LtEq(ak1, ak2) => vec![ak1.into(), ak2.into()],
            Self::Lt(ak1, ak2) => vec![ak1.into(), ak2.into()],
            Self::Contains(ak1, ak2, ak3) => vec![ak1.into(), ak2.into(), ak3.into()],
            Self::NotContains(ak1, ak2) => vec![ak1.into(), ak2.into()],
            Self::Sum(ak1, ak2, ak3) => vec![ak1.into(), ak2.into(), ak3.into()],
            Self::Product(ak1, ak2, ak3) => vec![ak1.into(), ak2.into(), ak3.into()],
            Self::Max(ak1, ak2, ak3) => vec![ak1.into(), ak2.into(), ak3.into()],
            Self::Hash(ak1, ak2, ak3) => vec![ak1.into(), ak2.into(), ak3.into()],
            Self::PublicKey(ak1, ak2) => vec![ak1.into(), ak2.into()],
            Self::SignedBy(ak1, ak2) => vec![ak1.into(), ak2.into()],
            Self::ContainerInsert(ak1, ak2, ak3, ak4) => {
                vec![ak1.into(), ak2.into(), ak3.into(), ak4.into()]
            }
            Self::ContainerUpdate(ak1, ak2, ak3, ak4) => {
                vec![ak1.into(), ak2.into(), ak3.into(), ak4.into()]
            }
            Self::ContainerDelete(ak1, ak2, ak3) => vec![ak1.into(), ak2.into(), ak3.into()],
            Self::Custom(_, args) => Vec::from_iter(args.into_iter().map(StatementArg::from)),
            Self::Intro(_, args) => Vec::from_iter(args.into_iter().map(StatementArg::from)),
        }
    }

    pub fn as_entry(&self) -> Option<(&AnchoredKey, &Value)> {
        if let Self::Equal(ValueRef::Key(k), ValueRef::Literal(v)) = self {
            Some((k, v))
        } else {
            None
        }
    }

    pub fn from_args(pred: Predicate, args: Vec<StatementArg>) -> Result<Self> {
        use Predicate::*;
        let st = match (pred, &args.as_slice()) {
            (Native(NativePredicate::None), &[]) => Self::None,
            (Native(NativePredicate::Equal), &[a1, a2]) => {
                Self::Equal(a1.try_into()?, a2.try_into()?)
            }
            (Native(NativePredicate::NotEqual), &[a1, a2]) => {
                Self::NotEqual(a1.try_into()?, a2.try_into()?)
            }
            (Native(NativePredicate::LtEq), &[a1, a2]) => {
                Self::LtEq(a1.try_into()?, a2.try_into()?)
            }
            (Native(NativePredicate::Lt), &[a1, a2]) => Self::Lt(a1.try_into()?, a2.try_into()?),
            (Native(NativePredicate::Contains), &[a1, a2, a3]) => {
                Self::Contains(a1.try_into()?, a2.try_into()?, a3.try_into()?)
            }
            (Native(NativePredicate::NotContains), &[a1, a2]) => {
                Self::NotContains(a1.try_into()?, a2.try_into()?)
            }
            (Native(NativePredicate::Sum), &[a1, a2, a3]) => {
                Self::Sum(a1.try_into()?, a2.try_into()?, a3.try_into()?)
            }
            (Native(NativePredicate::Product), &[a1, a2, a3]) => {
                Self::Product(a1.try_into()?, a2.try_into()?, a3.try_into()?)
            }
            (Native(NativePredicate::Max), &[a1, a2, a3]) => {
                Self::Max(a1.try_into()?, a2.try_into()?, a3.try_into()?)
            }
            (Native(NativePredicate::Hash), &[a1, a2, a3]) => {
                Self::Hash(a1.try_into()?, a2.try_into()?, a3.try_into()?)
            }
            (Native(NativePredicate::PublicKey), &[a1, a2]) => {
                Self::PublicKey(a1.try_into()?, a2.try_into()?)
            }
            (Native(NativePredicate::SignedBy), &[a1, a2]) => {
                Self::SignedBy(a1.try_into()?, a2.try_into()?)
            }
            (Native(NativePredicate::ContainerInsert), &[a1, a2, a3, a4]) => Self::ContainerInsert(
                a1.try_into()?,
                a2.try_into()?,
                a3.try_into()?,
                a4.try_into()?,
            ),
            (Native(NativePredicate::ContainerUpdate), &[a1, a2, a3, a4]) => Self::ContainerUpdate(
                a1.try_into()?,
                a2.try_into()?,
                a3.try_into()?,
                a4.try_into()?,
            ),
            (Native(NativePredicate::ContainerDelete), &[a1, a2, a3]) => {
                Self::ContainerDelete(a1.try_into()?, a2.try_into()?, a3.try_into()?)
            }
            (Native(np), _) => {
                return Err(Error::custom(format!("Predicate {:?} is syntax sugar", np)))
            }
            (BatchSelf(_), _) => unreachable!(),
            (Custom(cpr), _) => {
                let v_args = args
                    .iter()
                    .map(|x| x.try_into())
                    .collect::<Result<Vec<ValueRef>>>()?;
                Self::Custom(cpr, v_args)
            }
            (Intro(ir), _) => {
                let v_args = args
                    .iter()
                    .map(|x| x.try_into())
                    .collect::<Result<Vec<ValueRef>>>()?;
                Self::Intro(ir, v_args)
            }
        };
        Ok(st)
    }
    pub fn hash(&self) -> Hash {
        hash_tagged(HashDomain::Statement, &self.to_fields())
    }
}

impl ToFields for Statement {
    /// Encoding: `[pred_hash] ‖ [arg_0] ‖ … ‖ [arg_{n-1}] ‖ kinds`, with the args padded with
    /// `None` up to `max_statement_args` and `kinds` from [`statement_arg_kinds_field`].
    fn to_fields(&self) -> Vec<F> {
        let args = self.args();
        let predicate_hash = self.predicate().hash();
        let mut fields = predicate_hash.0.to_vec();
        fields.extend(args.iter().flat_map(|arg| arg.to_fields()));
        fields.resize_with(Params::statement_size() - 1, || F::ZERO);
        fields.push(statement_arg_kinds_field(&args));
        fields
    }
}

impl fmt::Display for Statement {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{}(", self.predicate())?;
        for (i, arg) in self.args().iter().enumerate() {
            if i != 0 {
                write!(f, ", ")?;
            }
            write!(f, "{}", arg)?;
        }
        write!(f, ")")
    }
}

/// Statement argument type. Useful for statement decompositions.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub enum StatementArg {
    None,
    Literal(Value),
    Key(AnchoredKey),
}

impl fmt::Display for StatementArg {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        match self {
            StatementArg::None => write!(f, "none"),
            StatementArg::Literal(v) => v.fmt(f),
            StatementArg::Key(r) => r.fmt(f),
        }
    }
}

impl StatementArg {
    pub fn is_none(&self) -> bool {
        matches!(self, Self::None)
    }
    /// The `(present, key)` kind bits of this argument; see [`statement_arg_kinds_field`].
    pub fn kind_bits(&self) -> (bool, bool) {
        match self {
            Self::None => (false, false),
            Self::Literal(_) => (true, false),
            Self::Key(_) => (true, true),
        }
    }
    pub fn literal(&self) -> Result<Value> {
        match self {
            Self::Literal(value) => Ok(value.clone()),
            _ => Err(Error::invalid_statement_arg(
                self.clone(),
                "literal".to_string(),
            )),
        }
    }
    pub fn key(&self) -> Result<AnchoredKey> {
        match self {
            Self::Key(ak) => Ok(ak.clone()),
            _ => Err(Error::invalid_statement_arg(
                self.clone(),
                "key".to_string(),
            )),
        }
    }
}

impl ToFields for StatementArg {
    /// Encoding (the argument kind is encoded separately, in the statement's kinds element):
    /// - None => `[0, 0, 0, 0, 0, 0, 0, 0]`
    /// - Literal(v) => `[[v], 0, 0, 0, 0]`
    /// - Key(root, key) => `[[root], [key]]`
    /// - WildcardLiteral(v) => `[[v], 0, 0, 0, 0]`
    fn to_fields(&self) -> Vec<F> {
        // NOTE for @ax0: I removed the old comment because may `to_fields` implementations do
        // padding and we need fixed output length for the circuits.
        let f = match self {
            StatementArg::None => vec![F::ZERO; STATEMENT_ARG_F_LEN],
            StatementArg::Literal(v) => v
                .raw()
                .0
                .into_iter()
                .chain(iter::repeat(F::ZERO).take(STATEMENT_ARG_F_LEN - VALUE_SIZE))
                .collect(),
            StatementArg::Key(ak) => {
                let mut fields = ak.root.to_fields();
                fields.extend(ak.key.to_fields());
                fields
            }
        };
        assert_eq!(f.len(), STATEMENT_ARG_F_LEN); // sanity check
        f
    }
}

#[derive(Clone, Debug, PartialEq, Eq, Hash, Serialize, Deserialize, JsonSchema)]
#[serde(tag = "type", content = "value")]
pub enum ValueRef {
    Literal(Value),
    Key(AnchoredKey),
}

impl From<ValueRef> for StatementArg {
    fn from(value: ValueRef) -> Self {
        match value {
            ValueRef::Literal(v) => StatementArg::Literal(v),
            ValueRef::Key(v) => StatementArg::Key(v),
        }
    }
}

impl TryFrom<StatementArg> for ValueRef {
    type Error = crate::middleware::Error;
    fn try_from(value: StatementArg) -> std::result::Result<Self, Self::Error> {
        match value {
            StatementArg::Literal(v) => Ok(Self::Literal(v)),
            StatementArg::Key(k) => Ok(Self::Key(k)),
            _ => Err(Self::Error::invalid_statement_arg(
                value,
                "literal or key".to_string(),
            )),
        }
    }
}

impl TryFrom<&StatementArg> for ValueRef {
    type Error = crate::middleware::Error;
    fn try_from(value: &StatementArg) -> std::result::Result<Self, Self::Error> {
        value.clone().try_into()
    }
}

impl From<AnchoredKey> for ValueRef {
    fn from(value: AnchoredKey) -> Self {
        Self::Key(value)
    }
}

impl<T> From<T> for ValueRef
where
    T: Into<Value>,
{
    fn from(value: T) -> Self {
        Self::Literal(value.into())
    }
}

#[cfg(test)]
pub mod tests {
    use super::*;

    #[test]
    fn test_statement_arg_no_collision() {
        let none = StatementArg::None;
        let zero = StatementArg::Literal(0.into());
        // [0, 0, 0, 0, 0, 0, 0, 0] != [0, 0, 0, VALUE_INT_TAG, 0, 0, 0, 0]
        assert_ne!(none.to_fields(), zero.to_fields());

        let root = Hash([F(1), F(2), F(3), F(4)]);
        let one = StatementArg::Literal(root.into());
        let ak = StatementArg::Key((root, 0i64).into());
        // [1, 2, 3, 4, 0, 0, 0, 0] != [1, 2, 3, 4, 0, 0, 0, VALUE_INT_TAG]
        assert_ne!(one.to_fields(), ak.to_fields());
    }
}
