//! # table-1 (Info): the empty string and the `None` predicate have the same raw value
//!
//! ## Where
//!
//! - `hash_fields` (`src/middleware/basetypes.rs` L216) is Poseidon `hash_no_pad`: no length
//!   prefix, no domain tag. In overwrite mode an input shorter than one rate block (8 elements)
//!   hashes like the same input padded with zeros: `H([1]) == H([1, 0, 0, 0, 0, 0, 0, 0])`.
//! - `hash_str` (`basetypes.rs` L288-305) appends a `1` byte and packs 7 bytes per element, so
//!   the empty string hashes the single element `[1]`.
//! - `Predicate::to_fields` (`src/middleware/statement.rs` L211-242) encodes `Native(None)` as
//!   `[1, 0, 0, 0, 0, 0, 0, 0]` (prefix `Native = 1`, id `None = 0`, zero padding).
//!
//! So `Value::from("").raw() == Predicate::Native(None).hash()`, without any hash collision in
//! the usual sense: it is the same permutation input. In the same way the 7-byte string
//! `"\x01\0\0\0\0\0\0"` is `[1, 1]`, the raw value of `Predicate::Native(False)`.
//!
//! ## Impact
//!
//! A predicate hash is used as a value in exactly one place: a statement template whose
//! predicate is a wildcard (`?p(args…)`, `make_predicate_from_template_circuit`,
//! `circuits/mainpod/mod.rs` L1430-1448). The circuit takes the wildcard's raw value as the
//! predicate hash. With the collision, a wildcard bound to the **empty string** is a wildcard
//! bound to the `None` predicate: the template is then met by a `None(args…)` row, which any
//! prover gets from an introduction pod (known: f07), or by the constant `None` row when the
//! args are all zero. The PoC below shows it in the circuit.
//!
//! This doesn't break a `pod2.md` invariant by itself (a `None` statement is true). It widens
//! f07: a predicate author who dispatches on a wildcard has to exclude not only the `None`
//! predicate hash but also an innocent-looking `""` (and reason about raw values, not types).
//! More generally, raw values of different types are not domain-separated, although
//! `pod2.md`'s "no hash collisions" assumption reads as if equal raw values meant equal data.
//!
//! **Digital Objects:** not affected. txlib binds the wildcard to `obj["type"]`, which the SDK
//! and txlib always set to a predicate hash (`libs/txlib/src/lib.rs` L1323, `libs/sdk/src/lib.rs`
//! L831), never to a string, and an object whose type is the `None` predicate is unguarded by
//! f07 already. `331a1145` has the same encodings.
//!
//! ## Suggested fix
//!
//! Give `hash_fields` users a domain tag or a length (for example hash strings as
//! `[len, chunks…]`, or start the predicate prefix at a value no string chunk sequence can
//! produce), and/or reject the `None` / `False` predicate hashes for wildcard predicates in the
//! circuit (the f07 fix). Changing an encoding changes the vd set.

use num::BigUint;
use plonky2::{
    iop::witness::{PartialWitness, WitnessWrite},
    plonk::{circuit_builder::CircuitBuilder, circuit_data::CircuitConfig},
};

use crate::{
    backends::plonky2::{
        basetypes::{C, D},
        circuits::{
            common::{CircuitBuilderPod, Flattenable, StatementTarget},
            mainpod::make_custom_statement_circuit,
        },
        mainpod as backend,
        primitives::ec::schnorr::SecretKey,
    },
    middleware::{
        hash_fields, hash_str, CustomPredicate, CustomPredicateBatch, CustomPredicateRef,
        NativePredicate, Params, Predicate, PredicateOrWildcard, StatementArg, StatementTmpl,
        StatementTmplArg, ToFields, Value, Wildcard, BASE_PARAMS, F,
    },
};

/// PoC, native side: the three raw values are equal.
#[test]
#[should_panic(expected = "assertion `left == right` failed")]
fn poc_empty_string_raw_value_is_the_none_predicate_hash() {
    let none = Predicate::Native(NativePredicate::None);
    assert_eq!(none.to_fields()[..2], [F(1), F(0)]);
    assert_eq!(hash_str(""), hash_fields(&[F(1)]));
    assert_eq!(hash_str(""), none.hash());
    assert_eq!(Value::from("").raw(), Value::from(none.clone()).raw());
    // Same for `False` and a 7-byte string.
    assert_eq!(
        hash_str("\u{1}\0\0\0\0\0\0"),
        Predicate::Native(NativePredicate::False).hash()
    );
    // Control: no other short string does this, e.g. "a" is `[0x0161]`.
    assert_ne!(hash_str("a"), none.hash());
    // Same family (EC area, noted only): the secret key 0 and its public key, the identity
    // point, are both ten zero elements, so `PublicKey(X, X)` is provable for that X.
    let sk0 = SecretKey(BigUint::ZERO);
    assert_eq!(
        Value::from(sk0.clone()).raw(),
        Value::from(sk0.public_key()).raw()
    );
}

/// PoC, circuit side: `pred(p, x) = AND(?p(?x))` with `p = ""` is satisfied by `None(x)`.
#[test]
#[should_panic(expected = "the custom predicate is satisfied")]
fn poc_wildcard_predicate_bound_to_empty_string_accepts_none() {
    let params = Params::default();
    let wc = |i: usize, name: &str| Wildcard::new(name.to_string(), i);
    let pred = CustomPredicate::and(
        &params,
        "dispatch".into(),
        vec![StatementTmpl {
            pred_or_wc: PredicateOrWildcard::Wildcard(wc(0, "p")),
            args: vec![StatementTmplArg::Wildcard(wc(1, "x"))],
        }],
        2,
        vec!["p".into(), "x".into()],
    )
    .unwrap();
    let batch = CustomPredicateBatch::new("b".into(), vec![pred]);
    let cpr = CustomPredicateRef::new(batch, 0);

    let p = Value::from(""); // an empty string, not a predicate
    let x = Value::from(42);
    // The op arg: `None(42)`, what an intro pod can hand to any MainPod (f07).
    let none_42 = backend::Statement(
        Predicate::Native(NativePredicate::None),
        vec![StatementArg::Literal(x.clone())],
    );

    let mut builder = CircuitBuilder::<F, D>::new(CircuitConfig::standard_recursion_config());
    let cp_target = builder.add_virtual_custom_predicate_entry();
    let op_args: Vec<StatementTarget> = (0..BASE_PARAMS.max_operation_args)
        .map(|_| builder.add_virtual_statement(false))
        .collect();
    let args: Vec<_> = (0..params.max_custom_predicate_wildcards)
        .map(|_| builder.add_virtual_value())
        .collect();
    let (st, _op_type) =
        make_custom_statement_circuit(&params, &mut builder, &cp_target, &op_args, &args).unwrap();
    let st_fields = st.pack(&mut builder).flatten();
    builder.register_public_inputs(&st_fields);

    let mut pw = PartialWitness::<F>::new();
    cp_target.set_targets(&mut pw, &cpr).unwrap();
    for (i, t) in op_args.iter().enumerate() {
        let st = if i == 0 {
            none_42.clone()
        } else {
            backend::Statement::none()
        };
        t.set_targets(&mut pw, &st).unwrap();
    }
    for (i, t) in args.iter().enumerate() {
        let v = match i {
            0 => p.raw(),
            1 => x.raw(),
            _ => Value::from(0).raw(),
        };
        pw.set_target_arr(&t.elements, &v.0).unwrap();
    }
    let data = builder.build::<C>();
    let proof = data.prove(pw).expect("the custom predicate is satisfied");
    // The statement produced is `dispatch("", 42)`.
    let expected = backend::Statement(
        Predicate::Custom(cpr),
        vec![StatementArg::Literal(p), StatementArg::Literal(x)],
    );
    assert_eq!(proof.public_inputs, expected.to_fields());
    data.verify(proof).unwrap();
}
