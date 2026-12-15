//! # Finding 14 (Info, doesn't affect Digital Objects): the MainPod doesn't force intro statement args to be values
//!
//! ## Where
//!
//! `build_input_statement_region_circuit` / `normalize_statement_circuit`
//! (`src/backends/plonky2/circuits/mainpod/mod.rs`) replace an intro statement's predicate with
//! `Intro(vd_hash)` but pass its args through unchanged. A statement arg is 8 field elements:
//! `Literal(v)` is `[v, 0, 0, 0, 0]` and an anchored key `Key(root, key)` is `[root, key]`.
//! So an intro circuit can commit a statement whose args are shaped like anchored keys.
//!
//! ## Impact
//!
//! The pod2 entries invariant says a statement with an anchored-key arg needs a proof in the
//! chain that has the dictionary witness. Inside the MainPod that witness is a `Contains`
//! statement, required by `ReplaceValueWithEntry` (which also rejects a zero key). An intro
//! statement skips that: a custom predicate template such as `SomeIntro(x.field)` matches an
//! intro statement whose arg is `[R, hash("field")]`, with no `Contains(R, "field", _)` anywhere.
//!
//! Only the intro circuit whose vd hash appears in the template matters (any other intro pod
//! has a different predicate), so this holds only if that circuit lets the prover choose the
//! key half of an arg. It is a property each intro circuit must uphold, not something the
//! MainPod checks.
//!
//! **Digital Objects:** not affected. Both DO intro circuits build their args with
//! `StatementArgTarget::literal`, which fixes the key half to zero:
//! - `libs/intro-pods/lt-eq-u256-pod/src/lib.rs` ~L328;
//! - `libs/intro-pods/vdfpod/src/lib.rs` ~L448.
//!
//! ## Suggested fix
//!
//! Either document "intro statement args must be values" as a requirement on intro circuits,
//! or enforce it in `normalize_statement_circuit`: for intro pods, require
//! `statement_arg_is_value` on every arg. The same place can close finding 7's `None(args…)`
//! injection by also requiring every arg of an intro `None` statement to be zero. Either check
//! changes the MainPod circuit, so the vd set must be regenerated.

use plonky2::{
    iop::witness::PartialWitness,
    plonk::{circuit_builder::CircuitBuilder, circuit_data::CircuitConfig},
};

use crate::{
    backends::plonky2::{
        basetypes::{C, F},
        circuits::mainpod::tests::OpenedInputStatement,
        mainpod, Result,
    },
    middleware::{
        AnchoredKey, Hash, IntroPredicateRef, Key, Predicate, StatementArg, Value, EMPTY_HASH,
    },
};

/// Opens the statement `SomeIntro(args)` from an input pod with the circuit that the MainPod uses.
fn open_statement(is_main: bool, args: Vec<StatementArg>) -> Result<()> {
    let raw = mainpod::Statement(
        Predicate::Intro(IntroPredicateRef {
            name: "SomeIntro".to_string(),
            args_len: args.len(),
            verifier_data_hash: EMPTY_HASH,
        }),
        args,
    );
    let mut builder = CircuitBuilder::new(CircuitConfig::standard_recursion_config());
    let opened = OpenedInputStatement::new(&mut builder);
    let mut pw = PartialWitness::<F>::new();
    let vd_hash = Hash([F(1), F(2), F(3), F(4)]);
    opened.set_targets(&mut pw, is_main, vd_hash, &raw)?;
    let data = builder.build::<C>();
    let proof = data.prove(pw)?;
    Ok(data.verify(proof)?)
}

fn literal(v: i64) -> StatementArg {
    StatementArg::Literal(Value::from(v))
}

/// PoC: an intro pod outputs `SomeIntro(R["field"], 3)` and the MainPod accepts it, without any
/// `Contains(R, "field", _)`.
#[test]
#[should_panic(expected = "intro statement with an anchored key is accepted")]
fn poc_intro_statement_with_anchored_key() {
    let root = Hash([F(5), F(6), F(7), F(8)]);
    let key_arg = StatementArg::Key(AnchoredKey::new(root, Key::from("field")));

    // Controls: an intro statement can have values, and a statement from a main pod can have
    // anchored keys (that pod has already checked the `Contains`).
    open_statement(false, vec![literal(2), literal(3)]).expect("intro with values");
    open_statement(true, vec![key_arg.clone(), literal(3)]).expect("main with anchored key");

    open_statement(false, vec![key_arg, literal(3)])
        .expect("intro statement with an anchored key is accepted");
}

/// PoC: an intro pod outputs `SomeIntro(None, 3)`, a statement with a gap in its args, which no
/// honest statement has.
#[test]
#[should_panic(expected = "intro statement with a gap in its args is accepted")]
fn poc_intro_statement_with_args_gap() {
    open_statement(false, vec![literal(3)]).expect("intro with one value");

    open_statement(false, vec![StatementArg::None, literal(3)])
        .expect("intro statement with a gap in its args is accepted");
}
