//! # pod2 security audit findings
//!
//! Audit results performed by Claude.
//!
//! The findings found in this module have been found by an audit performed by Claude, which was
//! instructed to create one file per finding with a docstring explaining the security issue and
//! tests that exploit it.
//!
//! Once a finding is fixed, its PoC test is kept unchanged and marked `#[should_panic(expected =
//! "<the PoC's final expect message>")]`, which shows how the exploit no longer works and turns it
//! into a regression test.  The docstring of each finding is kept as original and it explains the
//! state of the project before the fix was applied.

mod f001_mock_pod_forgery;
mod f002_verifier_data_not_bound;
mod f006_statement_reencoding;
mod f007_wildcard_predicate_arity;
mod f009_native_arith_overflow;
mod f014_intro_statement_arg_shape;
mod f016_replace_value_fills_padding_args;
mod f022_arith_hash_domain_overlap;
mod f030_ec_key_value_encodings_overlap;
mod f031_hash_long_string_collision;
mod f037_table_empty_string_is_none_predicate;
