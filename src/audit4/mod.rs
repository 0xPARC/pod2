//! # pod2 security audit, fourth pass: an independent from-scratch audit
//!
//! Done on 2026-12-08 against this branch (`e1f6ddb6`). Every conclusion was also checked
//! against the revs Digital Objects (DO) pins: pod2 `331a1145`, plonky2 `60e32369`.
//!
//! Same goal as [`crate::audit3`]: every invariant in `Invariants/pod2.md`, under the DO
//! verification model described in [`crate::audit2`]. This pass did not rely on the earlier
//! passes' "verified sound" claims. It was split into eight areas and three methods, each
//! reviewed independently.
//!
//! Areas:
//! 1. statement table, operation gating and entries (`table`);
//! 2. arithmetic and comparison operations (`arith`);
//! 3. Merkle trees and containers (`merkle`);
//! 4. custom predicates in the circuit (`custom`);
//! 5. recursion and intro pods (`recursion`);
//! 6. curve, Schnorr and PublicKey (`ec`);
//! 7. the compiler (`compiler`);
//! 8. DO's verification path and the plonky2 fork (`dopath`).
//!
//! Methods, new in this pass:
//! - `sweep`: every place a free witness enters a circuit, with the constraint that binds it;
//! - `fullcircuit`: tampered witnesses against the real `Params::default()` recursive MainPod
//!   circuit, with real proving and verification (the earlier passes only had gadget-level
//!   PoCs);
//! - `doimpact`: each compiled txlib template mapped to the pod2 invariant it relies on, and
//!   to the known gaps at DO's pin.
//!
//! The full report of each area is in `src/audit4/reports/<area>.md`: the constraints behind
//! every "holds" below (`path:line` at `e1f6ddb6`), and what each area did not cover. The
//! reports name files in the auditors' scratch worktrees; the same files are in this directory
//! (`harness.rs` and `do_payload.rs` of `dopath` are `dopath_harness.rs` and
//! `dopath_do_payload.rs` here).
//!
//! Conventions are the same as in [`crate::audit1`]: a PoC test passes while its issue is
//! present. `evidence_*` files are not findings: their tests pass while the property they
//! check holds. Finding ids are `<area>-<n>` and match the file names.
//!
//! ```text
//! # everything except the full-circuit tests (97 tests, about 7 minutes)
//! cargo test --release --features mock --lib audit4:: -- --skip fullcircuit --test-threads=2
//! # the full-circuit tests (25 tests, about 7 minutes, peak 9 GB of RAM)
//! cargo test --release --features mock --lib fullcircuit -- --test-threads=1
//! ```
//!
//! ## Result
//!
//! **No soundness break found in the MainPod circuit, the recursion, the compiler or DO's
//! verification procedure**, on HEAD or on DO's pin, beyond what is already known (DO's pin
//! lacks the f05 and #577 fixes; f07, G3 and H2 are open). 344 tampered witnesses against the
//! real default-params MainPod circuit were all rejected, except the known f07, G3 and H2 and
//! two harmless witness-malleability cases.
//!
//! Two invariants do not hold as written:
//! - `pod2.md`, "Any Dict: Value → Value has a single merkle tree representation": false for
//!   roots the prover picks freely (`merkle-2`). Lookups and transitions stay deterministic.
//! - `Invariants.md`, plonky2 "at least 100 bits": the permutation argument gives 81 to 89
//!   bits with plonky2's standard config (`dopath-2`).
//!
//! | id | Severity | Affects DO | File | Title |
//! |----|----------|------------|------|-------|
//! | merkle-1 | Low (native only) | no | [`merkle_01_native_nonexistence_wrong_path`] | Native `verify_nonexistence` walks the other leaf's path, so `NotContains` verifies natively (and in mock pods) for a key that is present. The circuit is right |
//! | merkle-2 | Low | no exploit found | [`merkle_02_noncanonical_roots`] | A Dict has many provable roots: for a prover-chosen root the circuit accepts non-canonical trees, which can be frozen for inserts or hold an undeletable entry |
//! | dopath-1 | Low | yes (DO only) | [`dopath_01_set_build_before_verification`] | `parse_blob` builds two attacker-shaped Merkle trees before verifying the proof: about 16x the work of an honest request, with no valid proof needed |
//! | compiler-1 | Low | no (plugin review) | [`compiler_01_comment_line_terminators`] | A lone CR ends a `//` comment and Unicode line separators don't, so compiled podlang can differ from what a viewer shows |
//! | compiler-2 | Low | tooling only | [`compiler_02_compile_time_panics`] | Podlang source can panic the compiler (six-arg statement) and its error printing (multi-byte char) |
//! | dopath-2 | Info | yes (parameters) | [`dopath_02_plonk_two_challenges_below_100_bits`] | Two 64-bit challenges give the PLONK permutation argument 81.4 bits (MainPod on HEAD), 83.4 (pin), 89.4 (wrapper) |
//! | hash-1 | Low | no (applications with long strings: maybe) | [`hash_01_long_string_collision`] | Found after this pass (2026-12-10): `hash_str` doesn't absorb the length, so two different strings of 104 bytes or more can have the same raw value, found in about 2^22 Poseidon calls |
//! | table-1 | Info | no | [`table_01_empty_string_is_none_predicate`] | The empty string has the raw value of the `None` predicate hash; a wildcard predicate bound to `""` accepts `None(args…)` (widens f07) |
//! | arith-2 | Info | no | [`arith_02_hash_domain_overlap`] | `Hash(a, b, c)`, predicate hashes and short strings share one unpadded hash domain |
//! | ec-2 | Info | no | [`ec_02_key_value_encodings_overlap`] | Secret keys, public keys and strings have no type tag: a crafted string has a secret key's raw value; `PublicKey(X, X)` holds for `X = H(0^10)` |
//! | custom-1 | Info | no | [`custom_01_guard_template_arity_via_entries`] | f07 with H2 reaches txlib's entry-form guard template (three of the four dispatch sites); harmless there for other reasons. Corrects the H2 note in `audit3` |
//! | custom-2 | Info | no | [`custom_02_wildcard_index_aliasing`] | With a wildcard count that isn't a power of two, an out-of-range predicate-wildcard index aliases the last wildcard in the circuit |
//! | ec-1 / sweep-1 | Info (latent) | no | [`ec_01_xu_gate_needs_subgroup_points`], [`sweep_01_ecaddxu_free_output_on_zero_denominator`] | `ECAddXuGate` leaves an output free for a point outside the subgroup, and `linear_combination_point_gen` doesn't assert the precondition. Both current callers pass subgroup points |
//! | sweep-2 | Info (latent) | no | [`sweep_02_biguint_single_element_bits`] | `field_elements_to_biguint` returns all-zero `bits` for a one-element input. The only caller passes five and reads the limbs |
//! | arith-1 | Info | no | [`arith_01_noncanonical_hex_limbs`] | `Hash::from_hex` and the serde decoder accept limbs `>= p`: several hex spellings of one hash |
//! | merkle-3 | Info | no | [`evidence_merkle_native_vs_circuit`] | Native verifier and circuit disagree on proofs padded with `EMPTY` siblings; neither accepts anything false |
//! | – | Known, confirmed | – | [`fullcircuit_01_known_issues`] | f07, G3 and H2 on the real recursive circuit, combined and across recursion: no new consequence |
//!
//! Fixed since: table-1, arith-2, ec-2 and hash-1 by domain-tagged hashing (every hash has its
//! domain and input length in the Poseidon capacity, `middleware::hash_tagged`); their PoCs are
//! `should_panic`.
//!
//! Info notes without a PoC:
//! - **Disk cache as trust anchor** (`recursion-1`, `dopath-3`). `src/cache/disk.rs` keys the
//!   cached circuit data on `VERGEN_GIT_SHA` plus params. `build.rs` doesn't fail when git
//!   metadata is missing, and vergen then emits the constant `VERGEN_IDEMPOTENT_OUTPUT`, so a
//!   vendored build keeps loading the old verifier data after a pod2 upgrade. The key also
//!   omits cargo features (`zk`), a dirty tree, DO's `shrink.rs` and the plonky2 rev. Fix:
//!   `fail_on_error()` in `build.rs`, and have DO check the loaded wrapper `circuit_digest`
//!   against a compiled-in constant.
//! - **Public statements tree** (`sweep-4`). The prover picks the key and the kind (insert,
//!   update, delete) of each public-statement transition. Only verified statement hashes can
//!   be written, so it can only drop or misplace its own statements.
//! - **Schnorr `s`** isn't reduced modulo the group order (`sweep-5`): `s + n` verifies too.
//!   The signature is a private witness.
//! - **Native op type**: only elements 0 and 1 of a native operation type are compared. The op
//!   type is private.
//! - **txlib batch id**: DO pins the compiled ids of `tx_events` and `tx_rekey` in a test but,
//!   as far as the compiler area could see, not the `txlib` id.
//!
//! ## Known items: what this pass adds
//!
//! - **G1** (decompress panic) is still reachable at plonky2 `60e32369`, and needs neither a
//!   valid proof nor proof of work: an all-zero proof with the right 28 query indices and empty
//!   sibling lists panics ([`evidence_dopath_g1_without_valid_proof`]). The fork's
//!   "fix: decompress panic (#4)" fixed a different site (`get_challenges.rs:224`). It is the
//!   only panic site about 384,000 structured mutants found
//!   ([`evidence_dopath_fuzz_compressed_proof`]).
//! - **H1** (malleability): the unbound bytes are exactly extra siblings, the order of the
//!   stored indices, free index slots when indices repeat, trailing bytes, the `x + p` encoding
//!   of a small field element inside the proof, and list order and duplicates. No consequence
//!   beyond malleability: every change of `tx_final`, `state_root` or either set is rejected
//!   ([`evidence_dopath_payload_binding`]).
//! - **G2** said `tx_final` is malleable at the pin through the pre-#577 delete. It is not:
//!   `TxFinalBindings` opens `tx_final["created"]`, and the `created` leaf happens to be the
//!   Merkle sibling of the `inputs` leaf, so only the canonical `tx_final` satisfies it. That
//!   depends on the hashes of the five tx-dict key names
//!   ([`evidence_doimpact_txlib_templates`], which is also a regression guard for it).
//! - **H2**'s note said txlib's guard template has four wildcard-literal args. That is true
//!   only for `ReplayActionInsert`; `ReplayInsert`, `ReplayMutate` and `ReplayDelete` pass
//!   `before_tx["chain_start"]` and `before_tx["chain_end"]`. They are still safe: where they
//!   run those values are `Hash` outputs, never raw zero, and `guard` is bound to the object's
//!   `type` (`custom-1`).
//! - **f07** characterised: a wildcard-predicate template is met by a native or custom
//!   statement of that predicate (lower arity only if the extra wildcards are raw zero), by any
//!   `Intro(vd)` statement, and by `None(args…)` from an intro pod. `False`, `BatchSelf` and
//!   arbitrary hashes never appear in a row.
//! - **f05 fix**: complete (operands from entries, gated-off rows, result operand).
//!
//! ## txlib at DO's pin
//!
//! All five txlib-level properties hold at `331a1145`: created at most once, spent at most
//! once, spent only if created, changed only through the type guard, spent only by the holder.
//! None of f05, f07, #577, G3, H2, H4 or H5 breaks one. For an object whose `type` is the hash
//! of an existing class guard, every path (insert, action-insert, mutate, delete, rekey) needs
//! a real statement of that guard. txlib uses no Sum, Product, Max, Lt, NotContains, SignedBy
//! or PublicKey. This is reasoning over the compiled templates; the pin was not built or run.
//!
//! ## The invariants in `pod2.md`
//!
//! Each was re-derived from the code. Where nothing is noted, the verdict is the same as in
//! `audit3` and the constraints are named in the area reports (`reports/`).
//!
//! - **Entries:** hold; H2 covers the padding slots.
//! - **None, Equal, NotEqual, Lt, LtEq, TransitiveEq, LtToNotEqual, Sum, Product, Max, Hash:**
//!   hold on HEAD ([`evidence_arith_differential`], [`evidence_arith_witness_faults`],
//!   [`evidence_table_op_machinery`], [`evidence_fullcircuit_native_ops`]). DO's pin lacks f05.
//! - **Contains / NotContains:** hold in the circuit for every root, canonical or not. The
//!   native checker is wrong for NotContains (`merkle-1`).
//! - **ContainerInsert / Update / Delete:** hold on HEAD; one new root per
//!   `(old root, op, key, value)` ([`evidence_merkle_gadget_matrix`],
//!   [`evidence_merkle_op_binding`]). DO's pin lacks #577.
//! - **PublicKey, SignedBy:** hold ([`evidence_ec_curve_and_gates`]); H3 is unchanged.
//! - **ReplaceValueWithEntry, OpenInputStatement:** hold; H2.
//! - **Syntactic sugar:** holds ([`evidence_compiler_model_check`]).
//! - **Custom predicates:** hold ([`evidence_custom_template_matching`],
//!   [`evidence_custom_mainpod_link`], [`evidence_fullcircuit_custom`]); f07 is open.
//! - **Merkle trees:** contains and not-contains agree with the Dict; insert, update and delete
//!   are deterministic. "A single merkle tree representation" holds only for roots reached from
//!   a literal through transitions (`merkle-2`). H4 is a liveness limit.
//! - **Introduction pods:** holds ([`evidence_recursion_input_pods`],
//!   [`evidence_fullcircuit_recursion`]); f07, G3 and H5 are the known caveats.
//! - **Layer invariants:** truthful derivation, hidden data and compiler equivalence hold
//!   ([`evidence_fullcircuit_do_shape`], [`evidence_recursion_verifier_data`],
//!   [`evidence_recursion_gate_evals`], [`evidence_compiler_split_structure`]).
//! - **Under-constrained witnesses:** none found; the site table is in `reports/sweep.md`
//!   ([`evidence_sweep_index_aliasing`], [`evidence_sweep_lt_mask`],
//!   [`evidence_sweep_ec_formulas`], [`evidence_table_index_resolution`]).
//!
//! ## Not covered
//!
//! - DO was not built or run. Its payload decoding is a line-by-line copy
//!   ([`dopath_do_payload`]), and the wrapper is a stand-in with the real wrapper's shape, not
//!   the real wrapper around a real MainPod proof.
//! - DO's intro circuits (VDF, EthereumState); `LtEqU256` was only read.
//! - SDK-generated class predicates: whether they admit non-canonical object roots
//!   (`merkle-2`), and whether any guard relies on Sum, Product or Max alone to type a value at
//!   the pin (f05).
//! - plonky2's FRI verifier, challenger and recursive verifier gadgets beyond how pod2 uses
//!   them. The FRI figure of 100 bits is the conjectured one.
//! - `SignedBy` and `PublicKey` on the full circuit (gadget level only); other `Params` and
//!   vd sets with several entries on the full circuit.
//! - Completeness of the ecGFp5 formulas on the real curve rests on the curve's design plus
//!   exhaustive toy-curve checks and sampling.
//! - How a particular editor or diff tool renders the characters of `compiler-1`.
//!
//! One change outside this directory: two fields of the `Aux` test helper in
//! `src/backends/plonky2/circuits/mainpod/tests.rs` are `pub(crate)`
//! ([`evidence_merkle_op_binding`] needs them).

// Test harness code: these style lints add nothing here.
#![allow(
    clippy::type_complexity,
    clippy::vec_init_then_push,
    clippy::explicit_counter_loop
)]

mod arith_01_noncanonical_hex_limbs;
mod arith_02_hash_domain_overlap;
mod compiler_01_comment_line_terminators;
mod compiler_02_compile_time_panics;
mod custom_01_guard_template_arity_via_entries;
mod custom_02_wildcard_index_aliasing;
mod dopath_01_set_build_before_verification;
mod dopath_02_plonk_two_challenges_below_100_bits;
mod dopath_do_payload;
mod dopath_harness;
mod ec_01_xu_gate_needs_subgroup_points;
mod ec_02_key_value_encodings_overlap;
mod evidence_arith_differential;
mod evidence_arith_witness_faults;
mod evidence_compiler_model_check;
mod evidence_compiler_split_structure;
mod evidence_custom_mainpod_link;
mod evidence_custom_template_matching;
mod evidence_doimpact_txlib_templates;
mod evidence_dopath_fuzz_compressed_proof;
mod evidence_dopath_g1_without_valid_proof;
mod evidence_dopath_payload_binding;
mod evidence_ec_curve_and_gates;
mod evidence_fullcircuit_baseline;
mod evidence_fullcircuit_custom;
mod evidence_fullcircuit_do_shape;
mod evidence_fullcircuit_merkle_entries;
mod evidence_fullcircuit_native_ops;
mod evidence_fullcircuit_public;
mod evidence_fullcircuit_recursion;
mod evidence_merkle_gadget_matrix;
mod evidence_merkle_native_vs_circuit;
mod evidence_merkle_op_binding;
mod evidence_recursion_gate_evals;
mod evidence_recursion_input_pods;
mod evidence_recursion_verifier_data;
mod evidence_sweep_ec_formulas;
mod evidence_sweep_index_aliasing;
mod evidence_sweep_lt_mask;
mod evidence_table_index_resolution;
mod evidence_table_op_machinery;
mod evidence_table_rows_and_public_root;
mod fullcircuit_01_known_issues;
mod fullcircuit_harness;
mod hash_01_long_string_collision;
mod merkle_01_native_nonexistence_wrong_path;
mod merkle_02_noncanonical_roots;
mod merkle_common;
mod sweep_01_ecaddxu_free_output_on_zero_denominator;
mod sweep_02_biguint_single_element_bits;
mod table_01_empty_string_is_none_predicate;
mod table_harness;

pub(crate) mod util {
    use plonky2::iop::witness::PartialWitness;

    use crate::{backends::plonky2::basetypes::CircuitData, middleware::F};

    /// True iff the witness yields a proof that verifies. A generator panic, a witness
    /// generation error and a proof that fails verification all count as rejection.
    pub(crate) fn proves(data: &CircuitData, pw: PartialWitness<F>) -> bool {
        let res = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| data.prove(pw)));
        match res {
            Ok(Ok(proof)) => data.verify(proof).is_ok(),
            _ => false,
        }
    }
}
