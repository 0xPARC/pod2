//! This file exposes the imported backend dependent basetypes as middleware types, taking them
//! from the feature-enabled backend.
//!
//! This is done in order to avoid inconsistencies where a type or parameter is defined in the
//! middleware to have certain characteristic and later in the backend it gets used differently.
//! The idea is that those types and parameters (eg. lengths) have a single source of truth in the
//! code; and in the case of the "base types" this is determined by the backend being used under
//! the hood, not by a choice of the middleware parameters.
//!
//! The idea with this approach, is that the frontend & middleware should not need to import the
//! proving library used by the backend (eg. plonky2, plonky3, etc).
//!
//! For example, the `Hash` and `Value` types are types belonging at the middleware, and is the
//! middleware who reasons about them, but depending on the backend being used, the `Hash` and
//! `Value` types will have different sizes. So it's the backend being used who actually defines
//! their nature under the hood. For example with a plonky2 backend, these types will have a length
//! of 4 field elements, whereas with a plonky3 backend they will have a length of 8 field
//! eleements.
//!
//! Note that his approach does not introduce new traits or abstract code, just makes use of rust
//! features to define 'base types' that are being used in the middleware.
//!
//!
//! NOTE (TMP): current implementation still uses plonky2 in the middleware for u64/i64 to F
//! conversion. Eventually we will do those conversions through the approach described in this
//! file, removing the imports of plonky2 in the middleware.

use std::{
    cmp::{Ord, Ordering},
    fmt,
    fmt::Write,
};

use hex::{FromHex, FromHexError, ToHex};
use plonky2::{
    field::types::{Field, PrimeField64},
    hash::{
        hashing::PlonkyPermutation,
        poseidon::{PoseidonHash, PoseidonPermutation},
    },
    plonk::config::Hasher,
};
use schemars::JsonSchema;
use serde::{Deserialize, Serialize};

use super::serialization::*;
// Plonky2 specific types.
// Value, Hash, F and other types are imported based on 'features'. For example by default we use
// theg'plonky2' feature, but it could be used a 'plonky3' feature, so then the Value, Hash and F
// types would come from the plonky3 backend.
#[cfg(feature = "backend_plonky2")]
pub use crate::backends::plonky2::basetypes::*;
#[cfg(feature = "backend_plonky2")]
pub use crate::backends::plonky2::{Error as BackendError, Result as BackendResult};
use crate::middleware::{ToFields, Value};

pub const HASH_SIZE: usize = 4;
pub const VALUE_SIZE: usize = 4;

pub const EMPTY_VALUE: RawValue = RawValue([F::ZERO, F::ZERO, F::ZERO, F::ZERO]);
pub const SELF_ID_HASH: Hash = Hash([F(0x5), F(0xe), F(0x1), F(0xf)]);
pub const EMPTY_HASH: Hash = Hash([F::ZERO, F::ZERO, F::ZERO, F::ZERO]);

#[derive(Clone, Copy, Debug, Default, Hash, PartialEq, Eq, Serialize, Deserialize, JsonSchema)]
pub struct RawValue(
    #[serde(
        serialize_with = "serialize_value_tuple",
        deserialize_with = "deserialize_value_tuple"
    )]
    // We know that Serde will serialize and deserialize this as a string, so we can
    // use the JsonSchema to validate the format.
    #[schemars(with = "String", regex(pattern = r"^[0-9a-fA-F]{64}$"))]
    pub [F; VALUE_SIZE],
);

impl ToFields for RawValue {
    fn to_fields(&self) -> Vec<F> {
        self.0.to_vec()
    }
}

impl RawValue {
    pub fn to_bytes(self) -> Vec<u8> {
        self.0
            .iter()
            .flat_map(|e| e.to_canonical_u64().to_le_bytes())
            .collect()
    }
}

impl Ord for RawValue {
    fn cmp(&self, other: &Self) -> Ordering {
        for (lhs, rhs) in self.0.iter().zip(other.0.iter()).rev() {
            let (lhs, rhs) = (lhs.to_canonical_u64(), rhs.to_canonical_u64());
            match lhs.cmp(&rhs) {
                Ordering::Less => return Ordering::Less,
                Ordering::Greater => return Ordering::Greater,
                _ => {}
            }
        }
        Ordering::Equal
    }
}

impl PartialOrd for RawValue {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

pub const VALUE_INT_TAG: F = F::NEG_ONE;

impl From<i64> for RawValue {
    fn from(v: i64) -> Self {
        let lo = F::from_canonical_u64((v as u64) & 0xffffffff);
        let hi = F::from_canonical_u64((v as u64) >> 32);
        RawValue([lo, hi, F::ZERO, VALUE_INT_TAG])
    }
}

impl From<Hash> for RawValue {
    fn from(h: Hash) -> Self {
        RawValue(h.0)
    }
}

impl fmt::Display for RawValue {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        Hash(self.0).fmt(f)
    }
}

impl ToHex for RawValue {
    fn encode_hex<T: std::iter::FromIterator<char>>(&self) -> T {
        self.0
            .iter()
            .rev()
            .fold(String::with_capacity(64), |mut s, limb| {
                write!(s, "{:016x}", limb.0).unwrap();
                s
            })
            .chars()
            .collect()
    }

    fn encode_hex_upper<T: std::iter::FromIterator<char>>(&self) -> T {
        self.0
            .iter()
            .rev()
            .fold(String::with_capacity(64), |mut s, limb| {
                write!(s, "{:016X}", limb.0).unwrap();
                s
            })
            .chars()
            .collect()
    }
}

impl FromHex for RawValue {
    type Error = FromHexError;

    fn from_hex<T: AsRef<[u8]>>(hex: T) -> Result<Self, Self::Error> {
        Hash::from_hex(hex).map(|h| RawValue(h.0))
    }
}

#[derive(Clone, Copy, Debug, Default, Hash, Eq, PartialEq, Serialize, Deserialize, JsonSchema)]
pub struct Hash(
    #[serde(
        serialize_with = "serialize_hash_tuple",
        deserialize_with = "deserialize_hash_tuple"
    )]
    #[schemars(with = "String", regex(pattern = r"^[0-9a-fA-F]{64}$"))]
    pub [F; HASH_SIZE],
);

impl Hash {
    pub fn raw(self) -> RawValue {
        RawValue::from(self)
    }
}

impl From<Hash> for HashOut {
    fn from(hash: Hash) -> HashOut {
        HashOut { elements: hash.0 }
    }
}

impl ToHex for Hash {
    fn encode_hex<T: std::iter::FromIterator<char>>(&self) -> T {
        self.0
            .iter()
            .rev()
            .fold(String::with_capacity(64), |mut s, limb| {
                write!(s, "{:016x}", limb.0).unwrap();
                s
            })
            .chars()
            .collect()
    }

    fn encode_hex_upper<T: std::iter::FromIterator<char>>(&self) -> T {
        self.0
            .iter()
            .rev()
            .fold(String::with_capacity(64), |mut s, limb| {
                write!(s, "{:016X}", limb.0).unwrap();
                s
            })
            .chars()
            .collect()
    }
}

/// The domains of the hashes pod2 computes. Each hash puts its domain's tag and its input length
/// in the sponge capacity (see [`hash_tagged`]), so hashes of different domains or of different
/// lengths are independent functions.
///
/// Tag 0 is not a domain: it is the capacity of the untagged [`hash_fields`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
#[repr(u64)]
pub enum HashDomain {
    /// A Merkle tree leaf: `key ‖ value`.
    MerkleLeaf = 1,
    /// A Merkle tree intermediate node: `left ‖ right`.
    MerkleNode = 2,
    /// The raw value of a string, and the hash of a string key ([`hash_str`]).
    String = 3,
    /// The raw value of a public key: the point's `x ‖ u` coordinates.
    PublicKey = 4,
    /// The raw value of a secret key: its 32-bit limbs.
    SecretKey = 5,
    /// The `Hash` operation, `hash(a, b)` ([`hash_values`]).
    HashOp = 6,
    /// A predicate hash: the predicate's field encoding.
    Predicate = 7,
    /// A custom predicate definition, the value of its entry in the batch Merkle tree.
    CustomPredicate = 8,
    /// A statement hash: the statement's field encoding.
    Statement = 9,
    /// The hash of a circuit's verifier data (the vd hash of a pod).
    VerifierData = 10,
    /// MainPod circuit internal: a custom predicate table entry.
    CustomPredicateEntry = 11,
    /// MainPod circuit internal: an operation auxiliary query.
    OperationAuxQuery = 12,
}

impl HashDomain {
    pub fn tag(self) -> F {
        F::from_canonical_u64(self as u64)
    }
}

/// Number of state elements absorbed per permutation.
pub const HASH_RATE: usize = <PoseidonPermutation<F> as PlonkyPermutation<F>>::RATE;

/// The initial Poseidon state of a hash of `domain` with an input of `len` elements: zero rate,
/// capacity `[tag, len, 0, 0]`.
pub fn hash_tagged_initial_state(domain: HashDomain, len: usize) -> [F; 12] {
    let mut state = [F::ZERO; 12];
    state[HASH_RATE] = domain.tag();
    state[HASH_RATE + 1] = F::from_canonical_usize(len);
    state
}

/// Poseidon hash of `input` in `domain`.
///
/// A sponge in overwrite mode (as plonky2's `hash_no_pad`) whose capacity starts as
/// `[domain tag, input length, 0, 0]`. The input never writes the capacity, so each
/// `(domain, length)` pair is a separate function: unlike `hash_no_pad`, an input can't collide
/// with a zero-extended or state-extended version of itself, nor with an input of another
/// domain. Every input, including an empty one, takes at least one permutation.
pub fn hash_tagged(domain: HashDomain, input: &[F]) -> Hash {
    let mut perm = PoseidonPermutation::<F>::new(hash_tagged_initial_state(domain, input.len()));
    let mut chunks = input.chunks(HASH_RATE).peekable();
    if chunks.peek().is_none() {
        perm.permute();
    }
    for chunk in chunks {
        perm.set_from_slice(chunk, 0);
        perm.permute();
    }
    Hash(
        perm.squeeze()[..HASH_SIZE]
            .try_into()
            .expect("HASH_SIZE <= rate"),
    )
}

/// `hash(v)`, the `Hash` operation's function applied to one value.
pub fn hash_value(input: &RawValue) -> Hash {
    hash_tagged(HashDomain::HashOp, &input.0)
}

/// Untagged Poseidon hash (plonky2's `hash_no_pad`). pod2 doesn't use it for any of its own
/// encodings; use [`hash_tagged`]. Beware: for an input whose last block is partial it gives
/// the same digest as for that input extended with the state elements the block doesn't
/// overwrite (zeros for a single block), so it is only collision resistant for inputs of a
/// fixed length.
pub fn hash_fields(input: &[F]) -> Hash {
    Hash(PoseidonHash::hash_no_pad(input).elements)
}

/// The function of the `Hash` operation: `hash(a, b)` is `hash_values(&[a, b])`.
pub fn hash_values(input: &[Value]) -> Hash {
    hash_tagged(
        HashDomain::HashOp,
        &input.iter().flat_map(|v| v.raw().0).collect::<Vec<_>>(),
    )
}

impl From<RawValue> for Hash {
    fn from(v: RawValue) -> Self {
        Hash(v.0)
    }
}

impl ToFields for Hash {
    fn to_fields(&self) -> Vec<F> {
        self.0.to_vec()
    }
}

impl PartialOrd for Hash {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Hash {
    fn cmp(&self, other: &Self) -> Ordering {
        RawValue(self.0).cmp(&RawValue(other.0))
    }
}

impl fmt::Display for Hash {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if f.alternate() {
            write!(f, "0x{}", self.encode_hex::<String>())
        } else {
            // display the least significant field element in big endian
            write!(f, "0x…")?;
            let v0 = self.0[0].to_canonical_u64();
            for i in (0..4).rev() {
                write!(f, "{:02x}", (v0 >> (i * 8)) & 0xff)?;
            }
            Ok(())
        }
    }
}

impl FromHex for Hash {
    type Error = FromHexError;

    fn from_hex<T: AsRef<[u8]>>(hex: T) -> Result<Self, Self::Error> {
        // The input `hex` is a big-endian hex string.
        let bytes = <[u8; 32]>::from_hex(hex)?;
        let mut inner = [F::ZERO; HASH_SIZE];

        for i in 0..HASH_SIZE {
            let start = i * 8;
            let end = start + 8;
            let chunk: [u8; 8] = bytes[start..end]
                .try_into()
                .expect("slice with incorrect length");

            // We read big-endian chunks from a big-endian string,
            // and place them into a little-endian limb array.
            let u64_val = u64::from_be_bytes(chunk);
            inner[HASH_SIZE - 1 - i] = F::from_canonical_u64(u64_val);
        }
        Ok(Self(inner))
    }
}

/// The raw value of a string (and the hash of a string key): the UTF-8 bytes and a `0x01`
/// terminator, packed 7 bytes per element (little-endian), hashed in [`HashDomain::String`].
pub fn hash_str(s: &str) -> Hash {
    let mut input = s.as_bytes().to_vec();
    input.push(1); // terminator: makes the packing injective

    // Merge 7 bytes into 1 field, because the field is slightly below 64 bits
    let input: Vec<F> = input
        .chunks(7)
        .map(|bytes| {
            let mut v: u64 = 0;
            for b in bytes.iter().rev() {
                v <<= 8;
                v += *b as u64;
            }
            F::from_canonical_u64(v)
        })
        .collect();
    hash_tagged(HashDomain::String, &input)
}
