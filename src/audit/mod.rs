//! # pod2 security audit findings
//!
//! Audit results performed by Claude.
//!
//! Once a finding is fixed, its PoC is kept unchanged and marked `#[should_panic(expected = "<the
//! PoC's final expect message>")]`, which turns it into a regression test.

mod f001_mock_pod_forgery;
mod f005_int_ops_missing_type_check;
