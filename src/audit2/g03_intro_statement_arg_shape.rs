//! # Finding G3 (Info, doesn't affect Digital Objects): the MainPod doesn't force intro statement args to be values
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
//! `statement_arg_is_value` on every arg. The same place can close audit1 f07's `None(args…)`
//! injection by also requiring every arg of an intro `None` statement to be zero. Either check
//! changes the MainPod circuit, so the vd set must be regenerated.
