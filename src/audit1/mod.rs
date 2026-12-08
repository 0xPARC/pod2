//! # pod2 security audit findings
//!
//! First-pass audit of the pod2 layer, done on 2026-12-04 against commit `5ac6675b`.
//!
//! **Scope** (from the Bitcraft security documentation):
//! - The pod2 invariants:
//!   - every statement a pod outputs follows a truthful derivation;
//!   - a statement that hides data needs some proof in the recursive chain that had that data as
//!     witness;
//!   - an unbounded custom predicate means the same thing as the predicate chain the compiler
//!     generates for it.
//! - Scenario 15: the MainPod circuit proves a false statement.
//! - Scenario 16: the MainPod compiler generates chains that miss statements.
//! - The parts of scenario 20 that come from how pod2 uses plonky2 recursion.
//!
//! **Attacker model:** a malicious prover who controls every witness value. Untrusted serialized
//! pods are also in scope, because the relayer, synchronizer and archiver deserialize them.
//!
//! Each `fNN_*.rs` file documents one finding in its module docstring. When a PoC exists, the file
//! also has a test that passes when the issue is present: the test asserts the buggy behaviour,
//! so a fix makes it fail. Once a finding is fixed, its PoC is kept unchanged and marked
//! `#[should_panic(expected = "<the PoC's final expect message>")]`, which turns it into a
//! regression test.
//!
//! Run all PoCs (some need release builds to finish in reasonable time):
//!
//! ```text
//! cargo test --release --lib audit::
//! ```
//!
//! | #   | Severity   | File                                    | Title                                                                  | Status |
//! |-----|------------|-----------------------------------------|------------------------------------------------------------------------|---|
//! | 1   | High       | [`f01_mock_pod_forgery`]                | Mock pods are accepted by the default deserializer and verify with arbitrary public statements | fixed |
//! | 2   | Medium     | [`f02_verifier_data_not_bound`]         | Native `MainPod::verify` checks vd-set membership of attacker-supplied verifier data | fixed |
//! | 3   | Medium     | [`f03_module_names_unauthenticated`]    | `use module 0x<hash>` doesn't authenticate predicate names or record layout | - |
//! | 4   | Medium     | [`f04_deserialization_dos`]             | DoS from untrusted serialized pods (params-driven circuit build, panics) | - |
//! | 5   | Low–Medium | [`f05_int_ops_missing_type_check`]      | Sum, Product and Max circuits don't check that operands are Ints        | fixed |
//! | 6   | Low–Medium | [`f06_statement_reencoding`]            | Public statements can be re-encoded without changing their hash        | fixed |
//! | 7   | Low        | [`f07_wildcard_predicate_arity`]        | Wildcard-predicate templates skip the arity check; intro pods can inject `None(args…)` | - |
//! | 8   | Low        | [`f08_pretty_print_injection`]          | The pretty-printer doesn't escape anchored keys, so printed podlang can differ from the batch | - |
//! | 9   | Low        | [`f09_native_arith_overflow`]           | Native Sum and Product wrap on overflow in release builds              | fixed |
//! | 10  | Low        | [`f10_native_panics`]                   | Native panics: merkle underflow, wildcard index, oversized batch       | fixed: 10a |
//! | 11  | Info       | [`f11_informational`]                   | Informational notes (no PoC)                                           | - |
//! | –   | Evidence   | [`evidence_split_equivalence`]          | Property test supporting "the predicate splitter is sound" (scenario 16) | - |
//!
//! ## Reviewed and found sound
//!
//! - **Recursion:**
//!   - `is_main` is a boolean;
//!   - each input's vd Merkle proof is tied to `vds_root`;
//!   - each input's vds root must equal the pod's own;
//!   - `extend_pod0` is only allowed when pod0 is main;
//!   - common data is fixed by the circuit;
//!   - intro statements are renamed to `Intro(vd_hash)`, except `None` (see finding 7);
//!   - padding is harmless.
//! - **Operation-argument resolution:** an operation can only reference statements before its
//!   own index.
//! - **The aux table:** each query kind has its own domain prefix, and row 0 is a sentinel.
//! - **Native operations on canonical Ints:**
//!   - Eq/NotEq, and Lt/LtEq (range-checked, signs handled correctly);
//!   - Hash, PublicKey, and SignedBy (the public key is subgroup-checked);
//!   - TransitiveEq and LtToNeq;
//!   - the carry and overflow logic in Sum, Product and Max.
//! - **Custom predicates:**
//!   - AND requires every template;
//!   - OR requires at least one real match, and `False` padding can't be satisfied;
//!   - each wildcard has one shared value;
//!   - the batch id commits to `conjunction`, `args_len` and the templates;
//!   - `BatchSelf` recursion can only use earlier statements.
//! - **Merkle trees:**
//!   - inclusion and non-inclusion, with a full `other_key != key` check;
//!   - leaf, intermediate and empty node hashes can't collide;
//!   - the canonical key path;
//!   - insert, update and delete transitions, including the 5ac6675b delete fix.
//! - **Compiler:** the split pieces are equivalent to the source predicate (see
//!   [`evidence_split_equivalence`]), and desugaring, validation and lowering hold up.
//!
//! ## Not covered yet
//!
//! - The plonky2 fork's changes and its soundness parameters (scenarios 20 and 21).
//! - Differential fuzzing between the circuit and the native checks: findings 5, 7 and 9 are
//!   this kind of mismatch.
//! - Fuzzing the deserialization paths.

mod evidence_split_equivalence;
mod f01_mock_pod_forgery;
mod f02_verifier_data_not_bound;
mod f03_module_names_unauthenticated;
mod f04_deserialization_dos;
mod f05_int_ops_missing_type_check;
mod f06_statement_reencoding;
mod f07_wildcard_predicate_arity;
mod f08_pretty_print_injection;
mod f09_native_arith_overflow;
mod f10_native_panics;
mod f11_informational;
