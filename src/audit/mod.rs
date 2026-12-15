//! # pod2 security audit findings
//!
//! Audit results performed by Claude.
//!
//! Once a finding is fixed, its PoC is kept unchanged and marked `#[should_panic(expected = "<the
//! PoC's final expect message>")]`, which turns it into a regression test.

mod f006_statement_reencoding;
mod f007_wildcard_predicate_arity;
mod f016_replace_value_fills_padding_args;
