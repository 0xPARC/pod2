//! # pod2 security audit findings
//!
//! Audit results performed by Claude.
//!
//! Once a finding is fixed, its PoC is kept unchanged and marked `#[should_panic(expected = "<the
//! PoC's final expect message>")]`, which turns it into a regression test.

mod f001_mock_pod_forgery;
mod f002_verifier_data_not_bound;
mod f009_native_arith_overflow;
mod f010_native_panics;
