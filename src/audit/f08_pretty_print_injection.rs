//! # Finding 8 (Low): the pretty-printer doesn't escape anchored keys, so printed podlang can differ from the batch
//!
//! ## Where
//!
//! - `StrKey`'s `Display` (`src/middleware/mod.rs` ~L574-577) writes `"{name}"` without
//!   escaping.
//! - `StatementTmplArg`'s `Display` (`src/middleware/custom.rs` ~L121-126) uses it.
//! - `src/lang/pretty_print.rs` (~L127) falls back to that `Display` for anchored-key args.
//!
//! ## Impact
//!
//! A module author can write the anchored key `k"], 1)\n    Equal(B["z`. The batch contains a
//! single statement `Equal(A[<that key>], 2)`, but `to_podlang_string()` renders it as two
//! innocent-looking statements:
//!
//! ```text
//! Equal(A["k"], 1)
//! Equal(B["z"], 2)
//! ```
//!
//! Re-parsing the rendering gives a different batch id. Anyone auditing generated podlang by
//! reading its printed form (a suggested mitigation for scenario 17, "audit the generated podlang
//! for each pexe") can be misled. Note also that predicate names in the printout are
//! unauthenticated metadata (finding 3).
//!
//! Related (informational): integer keys print as `A[1]`, which the grammar can't parse, so
//! typed-record predicates don't round-trip.
//!
//! ## Suggested fix
//!
//! Escape keys the way string literal values already are. Add a round-trip test
//! (`parse(print(batch)).id() == batch.id()`).

use crate::{
    lang::{load_module, PrettyPrint},
    middleware::Params,
};

/// PoC: one statement prints and re-parses as two.
#[test]
fn poc_pretty_print_key_injection() {
    let params = Params::default();
    // One statement whose key is `k"], 1)\n    Equal(B["z`.
    let src = "foo(A, B) = AND(\n    Equal(A[\"k\\\"], 1)\\n    Equal(B[\\\"z\"], 2)\n)\n";
    let m = load_module(src, "m", &params, &[]).unwrap();
    assert_eq!(m.batch.predicates()[0].statements().len(), 1);
    let printed = m.batch.to_podlang_string();
    let m2 = load_module(&printed, "m", &params, &[]).unwrap();
    // The rendering looks like (and re-parses as) two benign statements.
    assert_eq!(m2.batch.predicates()[0].statements().len(), 2);
    assert_ne!(m.id(), m2.id());
}
