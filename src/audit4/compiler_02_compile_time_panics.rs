//! # compiler-2 (Low): podlang source can panic the compiler and its error reporting
//!
//! ## Where
//!
//! (a) A statement whose predicate is a wildcard (`g(a, b, …)`), or an intro predicate declared
//!     with `use intro ip(a, b, c, d, e, f) from 0x…`, with more than `max_statement_args` (5)
//!     arguments.
//!     - `src/lang/frontend_ast_validate.rs` checks the argument count of a call against the
//!       callee's declaration. A wildcard-predicate call has no declaration and an intro
//!       declaration may list any number of args; nothing checks the count against
//!       `Params::max_statement_args()`.
//!     - `CustomPredicate::new` (`src/middleware/custom.rs:309-365`) checks the number of
//!       statements, public args and wildcards, not the number of args per statement.
//!     - `StatementTmpl::to_fields` (`src/middleware/custom.rs:235-241`) then panics while the
//!       batch id is hashed: "Statement template has too many arguments 6 > 5".
//!     This is the panic site of the known f10c (reached there by deserialization); the podlang
//!     entry point is new. The splitter doesn't help: it never splits a single statement.
//!
//! (b) `Display` of a `LangError` for a parse error located at a multi-byte character.
//!     - `span_from_pest_location` (`src/lang/diagnostics.rs:450-455`) turns pest's `Pos(pos)`
//!       into the byte span `pos..pos + 1`, which ends inside the character.
//!     - `clamped_range` (`src/lang/diagnostics.rs:57-70`) clamps to the source length but not to
//!       a char boundary, and `annotate-snippets` slices the source with it and panics
//!       ("byte index … is not a char boundary").
//!     So the error for a file that starts with a UTF-8 byte order mark, or contains typographic
//!     quotes or a no-break space outside a string, can't be printed with `{}`.
//!
//! ## Impact
//!
//! A process that compiles podlang it didn't write (or prints the compile error of such podlang)
//! aborts instead of getting an `Err`. No soundness impact: nothing is compiled.
//!
//! ## Does it affect DO
//!
//! Only tooling that compiles third-party podlang or plugin scripts (driver, `pexe`, MCP server):
//! a crafted plugin crashes it instead of being rejected. The synchronizer never compiles podlang.
//! (a) needs a wildcard-predicate or intro call with six arguments; the SDK's `guard(...)`
//! dispatch and DO's intro predicates have fewer. All three files involved are identical at DO's pin `331a1145`.
//!
//! ## Suggested fix
//!
//! (a) In validation, reject any statement with more than `params.max_statement_args` arguments
//!     (after desugaring), and make `CustomPredicate::new` check it too so `to_fields` can't be
//!     reached with an oversized template (this also closes f10c for constructed predicates).
//! (b) In `clamped_range`, move `start` down and `end` up to the nearest char boundaries.

use std::panic::{catch_unwind, AssertUnwindSafe};

use crate::{lang::load_module, middleware::Params};

/// PoC (a): a wildcard-predicate call, or a call to an intro predicate declared with six args,
/// panics the compiler.
#[test]
fn poc_statement_with_six_args_panics() {
    let params = Params::default();
    // Five arguments compile.
    load_module(
        "P(a, private: g) = AND(g(a, a, a, a, a))",
        "m",
        &params,
        &[],
    )
    .unwrap();
    // Six arguments: neither an error from validation nor from `CustomPredicate::new`.
    for src in [
        "P(a, private: g) = AND(g(a, a, a, a, a, a))",
        "use intro ip(a, b, c, d, e, f) from \
         0x0000000000000000000000000000000000000000000000000000000000000001\n\
         P(a) = AND(ip(a, a, a, a, a, a))",
    ] {
        let r = catch_unwind(|| {
            let params = Params::default();
            load_module(src, "m", &params, &[]).map(|m| m.id())
        });
        let payload = r.expect_err("load_module panics");
        let msg = payload
            .downcast_ref::<String>()
            .cloned()
            .unwrap_or_default();
        assert!(
            msg.contains("Statement template has too many arguments 6 > 5"),
            "unexpected panic message: {msg}"
        );
    }
}

/// PoC (b): a parse error located at a multi-byte character can't be displayed. A UTF-8 byte order
/// mark at the start of the file, typographic quotes and a no-break space are enough.
#[test]
fn poc_parse_error_at_multibyte_char_panics_on_display() {
    let params = Params::default();
    for src in [
        // File saved with a UTF-8 BOM.
        "\u{feff}P(a) = AND(\n  Equal(a, 1)\n)\n",
        // Typographic quotes around a string literal.
        "P(a) = AND(\n  Equal(a, \u{201c}x\u{201d})\n)\n",
        // A no-break space between two statements.
        "P(a) = OR(\n  Equal(a, 1)\u{a0}None()\n)\n",
    ] {
        let err = load_module(src, "m", &params, &[]).unwrap_err();
        // The error itself is fine...
        let kind = format!("{}", err.kind);
        assert!(!kind.is_empty());
        // ...but rendering it with its source snippet panics.
        let shown = catch_unwind(AssertUnwindSafe(|| format!("{err}")));
        assert!(shown.is_err(), "Display of the parse error panics");
    }

    // Control: the same kind of error at an ASCII character renders.
    let err = load_module("P(a) = AND(\n  Equal(a, $x)\n)\n", "m", &params, &[]).unwrap_err();
    assert!(!format!("{err}").is_empty());
}
