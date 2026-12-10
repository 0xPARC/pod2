//! # arith-2 (Info): `Hash(a, b, c)`, predicate hashes and short strings share one hash domain
//!
//! ## Where
//!
//! - `src/backends/plonky2/circuits/common.rs` `hash_values` (~L1723) and
//!   `src/middleware/basetypes.rs` `hash_values` (~L220): `c = Poseidon(a ‖ b)`, 8 field
//!   elements, no padding, no domain tag.
//! - `PredicateTarget::hash` (`common.rs` ~L440) / `Predicate::hash`: Poseidon of the 8
//!   predicate elements `[prefix, ...]`, no padding, no domain tag.
//! - `hash_str` (`basetypes.rs` ~L288): Poseidon of the string's 7-byte chunks, no padding.
//!
//! plonky2's `hash_no_pad` gives the same digest to an input shorter than 8 elements and to
//! the same input extended with zeros to 8 elements.
//!
//! ## What follows
//!
//! With no hash collision at all:
//!
//! - `Hash(a, b, c)` is provable where `c` is the hash of **any predicate**: split the 8
//!   predicate elements into `a` and `b`. For a custom predicate,
//!   `a = [3, id0, id1, id2]`, `b = [id3, index, 0, 0]`.
//! - A string of at most 55 bytes has the raw value `Hash(a, b)` of its chunks, and some
//!   strings have the raw value of a predicate: `"\x01\0\0\0\0\0\0"` is `Native(False)`.
//!
//! Merkle leaf and node hashes are **not** in this domain (`hash_with_flag` puts 1 or 2 in the
//! capacity), so `Hash` can never produce a container root, a batch id or a statements root.
//! Statement hashes take 44 elements and aux query hashes start with a kind tag and are 9
//! elements or more, so `Hash` can't produce those either.
//!
//! ## Impact
//!
//! None found: no invariant of `pod2.md` breaks. `Hash a b c iff c = hash(a, b)` still holds;
//! the statement only reveals a preimage. Values are untyped at the circuit level except for
//! Ints, so "this value is a predicate" was never something a statement could assert.
//!
//! It matters to predicate authors: a wildcard that is used both as a predicate (a
//! wildcard-predicate call, as txlib does with the object's `type` field) and as the result of
//! a `Hash` statement can be pinned to a predicate the prover assembles from parts. txlib
//! doesn't do that.
//!
//! The pin `331a1145` has the same code.
//!
//! ## Suggested fix
//!
//! If typed hashes should be distinguishable, give each use its own domain tag (as the Merkle
//! tree already does with the capacity flag): e.g. hash predicates and `Hash` operands with
//! different capacity values.
//!
//! ```text
//! cargo test --release --features mock --lib audit4::arith_02 -- --test-threads=2
//! ```

use plonky2::field::types::Field;

use crate::middleware::{
    hash_str, hash_values, CustomPredicate, CustomPredicateBatch, NativePredicate, Predicate,
    RawValue, ToFields, Value, F,
};

fn raw(e: [F; 4]) -> Value {
    Value::from(RawValue(e))
}

/// The two operands of a `Hash` statement whose result is `pred`'s hash.
fn split(pred: &Predicate) -> (Value, Value) {
    let f = pred.to_fields();
    assert_eq!(f.len(), 8);
    (raw([f[0], f[1], f[2], f[3]]), raw([f[4], f[5], f[6], f[7]]))
}

/// PoC: `Hash(a, b, c)` holds (natively and so in the circuit, which computes the same
/// Poseidon) with `c` the hash of a native predicate and of a custom predicate.
#[test]
#[should_panic(expected = "assertion `left == right` failed")]
fn poc_hash_statement_opens_predicate_hashes() {
    let batch = CustomPredicateBatch::new("b".to_string(), vec![CustomPredicate::empty()]);
    let custom = Predicate::Custom(batch.predicate_ref_by_index(0).unwrap());
    for pred in [Predicate::Native(NativePredicate::Equal), custom] {
        let (a, b) = split(&pred);
        // The value a podlang literal of this predicate has.
        let c = Value::from(pred.clone());
        assert_eq!(c.raw(), RawValue::from(pred.hash()));
        assert_eq!(RawValue::from(hash_values(&[a, b])), c.raw());
    }
}

/// PoC: a 7-byte string and `Native(False)` are the same value.
#[test]
#[should_panic(expected = "assertion `left == right` failed")]
fn poc_string_equals_predicate_value() {
    let s = "\u{1}\0\0\0\0\0\0";
    let pred = Predicate::Native(NativePredicate::False);
    assert_eq!(Value::from(s), Value::from(pred.clone()));
    assert_eq!(hash_str(s), pred.hash());
    // And both are `Hash([1, 1, 0, 0], [0, 0, 0, 0])`.
    let (a, b) = split(&pred);
    assert_eq!(a.raw(), RawValue([F::ONE, F::ONE, F::ZERO, F::ZERO]));
    assert_eq!(hash_values(&[a, b]), pred.hash());
}
