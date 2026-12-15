//! # pod2 security audit findings
//!
//! Audit results performed by Claude.
//!
//! The findings found in this module have been found by an audit performed by Claude, which was
//! instructed to create one file per finding with a docstring explaining the security issue and
//! tests that exploit it.
//!
//! Once a finding is fixed, its PoC test is kept unchanged and marked `#[should_panic(expected =
//! "<the PoC's final expect message>")]`, which shows how the exploit no longer works and turns
//! the it into a regression test.  The docstring of each finding is keept as original and it
//! explains the state of the project before the fix was applied.

mod f001_mock_pod_forgery;
mod f002_verifier_data_not_bound;
mod f005_int_ops_missing_type_check;
mod f009_native_arith_overflow;
