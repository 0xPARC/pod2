//! # arith-1 (Info): hex and JSON decoding of values accept field limbs `>= p`
//!
//! ## Where
//!
//! - `src/middleware/basetypes.rs`: `Hash::from_hex` (~L264) and, through it,
//!   `RawValue::from_hex` (~L156) build each limb with `F::from_canonical_u64(u64)` without
//!   checking `u64 < p`.
//! - `src/middleware/serialization.rs`: `deserialize_field_tuple` (~L27), the serde
//!   deserializer of every `Hash` and `RawValue`, does the same.
//! - The encoders (`encode_hex` in `basetypes.rs` ~L131/~L187, `serialize_field_tuple` in
//!   `serialization.rs` ~L7) print the limb's internal `u64` (`limb.0`), not its canonical
//!   value.
//!
//! plonky2's `GoldilocksField` stores whatever `u64` it is given, and compares and hashes the
//! canonical value. `from_canonical_u64` only has a `debug_assert!`.
//!
//! ## Impact
//!
//! In release builds, a limb `x < 2^32 - 1` can also be written as `x + p`. The decoded
//! `Hash` / `RawValue` / `Value` is **equal** to the canonical one (same `==`, same std hash,
//! same Poseidon hash, same Int meaning in the circuit), but it **prints and re-serializes
//! differently**. So:
//!
//! - one value has two hex / JSON encodings (malleable serialized pods and statements);
//! - anything keyed by the hex string instead of by the `Hash` (file names, caches, logs, API
//!   ids) sees two keys for one value;
//! - `Display` of two equal values differs.
//!
//! In debug builds the same input panics in `from_canonical_u64` (a native panic like f10).
//!
//! No circuit is involved and nothing false becomes provable: a witness target always holds a
//! field element, and the circuit's Int check (`assert_i64`) is on field elements.
//!
//! ## Does it affect DO
//!
//! Not the verification path: `ProofParser::parse_blob` doesn't use these decoders (its own
//! reader has the same gap, known as H1). DO does use them at the edges:
//! `libs/payload/src/lib.rs` `decode_hash_hex` / `encode_hash_hex` wrap `Hash::from_hex` /
//! `encode_hex`, and the driver uses the hex string as a file name
//! (`libs/driver/src/transactions.rs`) and for display. A `Hash` that reached DO in
//! non-canonical form (H1) is printed non-canonically by `encode_hash_hex`.
//! `hash_to_db_bytes` goes through `RawValue::to_bytes`, which is canonical.
//!
//! The pin `331a1145` has the same code (`basetypes.rs` and `serialization.rs` are unchanged).
//!
//! ## Suggested fix
//!
//! Reject limbs `>= p` in `Hash::from_hex` and `deserialize_field_tuple`
//! (`if u64_val >= F::ORDER { return Err(..) }`), and print `limb.to_canonical_u64()` in the
//! encoders.
//!
//! ```text
//! cargo test --release --features mock --lib audit4::arith_01 -- --test-threads=2
//! ```

// Most PoCs here are release-only (debug builds panic first), so some imports and helpers
// are unused in debug builds.
#![cfg_attr(debug_assertions, allow(unused_imports, dead_code))]

use std::collections::HashSet;

use hex::{FromHex, ToHex};
use plonky2::field::types::Field;

use crate::middleware::{hash_fields, Hash, RawValue, Value, F};

/// The three high limbs (big-endian hex, as pod2 prints a hash).
const HIGH_LIMBS: &str = "000000000000000400000000000000030000000000000002";

/// Limb 0 is `5`, written canonically.
fn canonical_hex() -> String {
    format!("{HIGH_LIMBS}0000000000000005")
}

/// Limb 0 is `5`, written as `5 + p = 0xffffffff00000006`.
fn shifted_hex() -> String {
    format!("{HIGH_LIMBS}ffffffff00000006")
}

/// PoC (release): two different hex strings decode to equal hashes that print differently.
#[cfg(not(debug_assertions))]
#[test]
fn poc_hex_limb_above_modulus_is_accepted() {
    let shifted = shifted_hex();
    assert_eq!(shifted.len(), 64);

    let a = Hash::from_hex(canonical_hex()).unwrap();
    let b = Hash::from_hex(&shifted).unwrap();

    // Equal as values: `==`, std hash, Poseidon.
    assert_eq!(a, b);
    assert_eq!(HashSet::from([a, b]).len(), 1);
    assert_eq!(hash_fields(&a.0), hash_fields(&b.0));
    assert_eq!(b.0[0], F::from_canonical_u64(5));

    // But not as strings.
    assert_ne!(a.encode_hex::<String>(), b.encode_hex::<String>());
    assert_ne!(format!("{a:#}"), format!("{b:#}"));
    assert_eq!(b.encode_hex::<String>(), shifted);
}

/// PoC (release): the same through serde, for a `RawValue` and for a `Value`. The Int `5`
/// written with a shifted limb is still equal to the Int 5 and re-serializes in the shifted
/// form.
#[cfg(not(debug_assertions))]
#[test]
fn poc_json_limb_above_modulus_is_accepted() {
    let canonical: RawValue = serde_json::from_str(&format!("\"{}\"", canonical_hex())).unwrap();
    let shifted: RawValue = serde_json::from_str(&format!("\"{}\"", shifted_hex())).unwrap();
    assert_eq!(canonical, shifted);
    assert_ne!(
        serde_json::to_string(&canonical).unwrap(),
        serde_json::to_string(&shifted).unwrap()
    );

    // [5 + p, 0, 0, p - 1] is the Int 5 with a non-canonical low limb.
    let int5_shifted = "ffffffff0000000000000000000000000000000000000000ffffffff00000006";
    let v: Value = serde_json::from_str(&format!("{{\"Untyped\":\"{int5_shifted}\"}}")).unwrap();
    assert_eq!(v, Value::from(5i64));
    assert_eq!(v.raw(), RawValue::from(5i64));
    assert!(serde_json::to_string(&v).unwrap().contains(int5_shifted));
}

/// In debug builds the same input panics instead.
#[cfg(debug_assertions)]
#[test]
#[should_panic]
fn poc_hex_limb_above_modulus_panics_in_debug() {
    let _ = Hash::from_hex(shifted_hex());
}
