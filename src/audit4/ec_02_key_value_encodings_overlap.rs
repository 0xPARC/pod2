//! # Finding ec-2 (Info): the raw `Value` of a secret key isn't domain-separated from other values
//!
//! ## Where
//!
//! `src/middleware/mod.rs` ~L183, `impl From<&TypedValue> for RawValue`:
//! - `PublicKey(p)` is `hash_fields(x ‖ u)`, 10 field elements;
//! - `SecretKey(sk)` is `hash_fields(limbs)`, 10 field elements (32-bit limbs);
//! - `String(s)` is `hash_fields` of the bytes packed 7 per element, with a `0x01` byte appended.
//!
//! All three are the same unpadded Poseidon over a bare element list, with no type tag. The
//! circuit side is the same (`circuits/mainpod/mod.rs` ~L656: `sk_hash` and `pk_hash`).
//!
//! ## What follows
//!
//! Statements only carry raw values, so these are the same statement argument:
//!
//! 1. The secret key 0 and its public key (the identity point): both are `H(0^10)`. So
//!    `PublicKey(X, X)` and `Equal(sk, pk)` are true for `X = H(0^10)`. Every MainPod has this
//!    row in its aux table, because the PublicKey padding rows use `sk = 0`.
//! 2. A secret key and a 66-byte string whose 7-byte chunks each fit 32 bits (4 text bytes and
//!    3 NUL bytes). So a prover can prove `PublicKey("abcd\0\0\0…", pk)` for a string argument.
//!
//! No invariant in `pod2.md` breaks: `PublicKey sk pk iff pk = pub_key(sk)` is about raw
//! values, and in both cases the prover knows the scalar. It matters only to an application
//! that reads "the first argument of PublicKey is a secret" or "this field is a string" as a
//! type guarantee. A public key can't be made to collide this way (its 10 coordinates would
//! have to be small, which is a 2^-80 event at best).
//!
//! A third, unrelated encoding note: `Point::from_str` (`ec/curve.rs` ~L79,
//! `ec_field_from_bytes`) feeds each 8-byte chunk to `from_canonical_u64` without checking it
//! is below the field order. In release builds a chunk `v ≥ p` is an alias of `v − p`, so one
//! public key has several base58 encodings; in debug builds the `debug_assert` panics (f10
//! class). pod2's JSON only.
//!
//! ## Does it affect DO?
//!
//! No: DO doesn't use `PublicKey` / `SignedBy` and doesn't parse pod2 JSON. Same code on
//! `331a1145`.
//!
//! ## Suggested fix
//!
//! Prefix the hashed lists with a per-type tag (as the aux query hashes already do), and
//! reject non-canonical chunks in `ec_field_from_bytes`.

// Most PoCs here are release-only (debug builds panic first), so some imports and helpers
// are unused in debug builds.
#![cfg_attr(debug_assertions, allow(unused_imports, dead_code))]

use num::BigUint;

use crate::{
    backends::plonky2::primitives::ec::{
        curve::{Point, GROUP_ORDER},
        schnorr::SecretKey,
    },
    middleware::{hash_fields, Operation, Params, Statement, ToFields, Value, F},
};

#[test]
#[should_panic(expected = "assertion `left == right` failed")]
fn poc_secret_key_zero_and_its_public_key_have_the_same_value() {
    let sk = SecretKey(BigUint::ZERO);
    let pk = sk.public_key();
    assert!(pk.is_zero());

    let sk_value = Value::from(sk);
    let pk_value = Value::from(pk);
    assert_eq!(sk_value.raw(), pk_value.raw());
    assert_eq!(sk_value.raw().0, hash_fields(&[F(0); 10]).0);

    // The native checker agrees that PublicKey(sk, pk) holds, and both arguments are one
    // raw value.
    let st = Statement::PublicKey(sk_value.clone().into(), pk_value.clone().into());
    let op = Operation::PublicKeyFromEntries(Statement::None, Statement::None);
    assert!(op.check(&Params::default(), &st).unwrap());
    let st = Statement::Equal(sk_value.into(), pk_value.into());
    let op = Operation::EqualFromEntries(Statement::None, Statement::None);
    assert!(op.check(&Params::default(), &st).unwrap());
}

#[test]
#[should_panic(expected = "assertion `left == right` failed")]
fn poc_string_and_secret_key_have_the_same_value() {
    // 9 chunks of "4 text bytes + 3 NUL bytes", then 3 text bytes. `hash_str` appends 0x01.
    let chunks = [
        "abcd", "efgh", "ijkl", "mnop", "qrst", "uvwx", "yzAB", "CDEF", "GHIJ",
    ];
    let tail = "KLM";
    let mut s = String::new();
    for c in chunks {
        s.push_str(c);
        s.push_str("\0\0\0");
    }
    s.push_str(tail);
    assert_eq!(s.len(), 66);

    // The same bytes read as ten 32-bit limbs.
    let mut limbs: Vec<u32> = chunks
        .iter()
        .map(|c| u32::from_le_bytes(c.as_bytes().try_into().unwrap()))
        .collect();
    let t = tail.as_bytes();
    limbs.push(u32::from_le_bytes([t[0], t[1], t[2], 1]));
    let sk = SecretKey(BigUint::from_slice(&limbs));
    assert!(sk.0 < *GROUP_ORDER);

    let string_value = Value::from(s);
    let sk_value = Value::from(sk.clone());
    assert_eq!(string_value.raw(), sk_value.raw());

    // So PublicKey(<that string>, pk) is the statement PublicKey(sk, pk).
    let pk_value = Value::from(sk.public_key());
    let as_key = Statement::PublicKey(sk_value.into(), pk_value.clone().into());
    let as_string = Statement::PublicKey(string_value.into(), pk_value.into());
    assert_eq!(as_key.to_fields(), as_string.to_fields());
}

// In debug builds `from_canonical_u64` panics on these bytes instead.
#[cfg(not(debug_assertions))]
#[test]
fn poc_public_key_has_several_byte_encodings() {
    use plonky2::field::types::Field64;

    // The public key of sk = 1 (also the MainPod's SignedBy padding key). Its u coordinate
    // lies in the base field, so chunks 1..5 are zero and can be replaced by the field order.
    let p = SecretKey(BigUint::from(1u32)).public_key();
    assert!(p.u.0[1..].iter().all(|c| c.0 == 0));
    let canonical = p.as_bytes_from_subgroup().unwrap();
    let mut alias = canonical.clone();
    alias[8..16].copy_from_slice(&F::ORDER.to_le_bytes());
    assert_ne!(alias, canonical);

    let s1 = bs58::encode(&canonical).into_string();
    let s2 = bs58::encode(&alias).into_string();
    assert_ne!(s1, s2);
    let p1: Point = s1.parse().unwrap();
    let p2: Point = s2.parse().unwrap();
    assert_eq!(p1, p);
    assert_eq!(p2, p);
    assert_eq!(Value::from(p1).raw(), Value::from(p2).raw());
}
