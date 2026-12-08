//! # pod2 security audit, third pass: every invariant in `Invariants/pod2.md`
//!
//! Done on 2026-12-08 against this branch (`4f28729a`). Every conclusion was also checked
//! against the revs Digital Objects (DO) pins: pod2 `331a1145`, plonky2 `60e32369`.
//!
//! The audit was split into seven areas, each reviewed independently:
//! 1. value operations;
//! 2. Merkle trees and containers;
//! 3. PublicKey / SignedBy;
//! 4. recursion, entries and intro pods;
//! 5. custom predicates in the circuit;
//! 6. the compiler;
//! 7. DO's verification path and plonky2.
//!
//! The DO verification model is described in [`crate::audit2`]: DO only checks a shrunk
//! wrapper proof against public inputs it rebuilds itself, for a single `TxFinalized`
//! statement. The attacker controls every witness value and can write arbitrary intro
//! circuits. No hash collisions are assumed, as in `pod2.md`.
//!
//! Conventions are the same as in [`crate::audit1`]: a PoC test passes while its issue is
//! present. `evidence_*` files are not findings: their tests pass while the property they
//! check holds, and they are kept as regression evidence.
//!
//! ```text
//! cargo test --release --features mock --lib audit3:: -- --test-threads=2
//! ```
//!
//! [`evidence_fuzz_compressed_proof`] runs about 16k mutations (~30 s in release). While it
//! runs it installs a process-wide panic hook, so other tests' panic messages may be hidden
//! during that time.
//!
//! ## Result
//!
//! **No soundness break found in the MainPod circuit, the recursion, or the compiler**, on
//! HEAD or on DO's pin. Beyond what is already known:
//! - DO's pin lacks the f05 and #577 circuit fixes (see `audit2` G2);
//! - f07 (wildcard-predicate arity / intro `None(args…)`) is still open.
//!
//! The new findings are Low or Info.
//!
//! | #  | Severity | Affects DO | File | Title |
//! |----|----------|------------|------|-------|
//! | H1 | Low      | yes (DO only) | [`h01_payload_proof_malleability`] | A payload has many byte encodings that all verify (junk siblings, permuted query indices, trailing bytes, list order) |
//! | H2 | Low      | no | [`h02_replace_value_fills_padding_args`] | `ReplaceValueWithEntry` can write anchored keys into padding arg slots (`Lt(5,42)` becomes a 3-arg `Lt`) |
//! | H3 | Low      | no (no SignedBy in DO) | [`h03_schnorr_related_key`] | The Schnorr challenge doesn't bind the public key: a signature under `pk` also holds under `pk + δ·G` |
//! | H4 | Low (liveness) | no | [`h04_int_key_path_truncation`] | Int keys equal modulo 2^32 can't share a provable container (32-bit circuit paths) |
//! | H5 | Info     | no | [`h05_intro_vd_hash_not_unique`] | An intro circuit's vd hash isn't unique (unbound `circuit_digest`), so a prover can relabel it |
//! | H6 | Info     | no | [`h06_native_signed_by_panic`] | Native `SignedBy` check panics on a non-subgroup public key (f10 class) |
//! | –  | Evidence | – | [`evidence_value_ops`] | ~150 adversarial cases for the native value ops, all matching the spec |
//! | –  | Evidence | – | [`evidence_compiler_equivalence`] | Property test: compiled chains and trees equal the source predicate; DO's txlib modules compile to the pinned batch ids |
//! | –  | Evidence | – | [`evidence_fuzz_compressed_proof`] | Fuzzing DO's proof-decoding path: the only panic is G1 and the only accepted mutations are H1 |
//!
//! Two Info notes without a file:
//! - **Relayer:** `submit_proof` verifies proofs synchronously inside an async handler, so each
//!   request ties up a tokio worker. Use `spawn_blocking` and a rate limit.
//! - **Disk cache:** the key for `shrunk_main_pod_circuit_data` is pod2's git SHA plus params.
//!   It covers neither DO's `shrink.rs` nor the plonky2 rev, so a wrapper or plonky2 change
//!   without a pod2 bump silently reuses stale verifier data.
//!
//! ## The invariants in `pod2.md`, one by one
//!
//! "Holds" means the circuit enforces it on HEAD; the constraints named are where.
//!
//! ### Entries
//!
//! - *A statement with entries as args is only true if the resolved statement is true*:
//!   **holds**, except for H2's padding slots.
//!   - In `StatementCache`, a reference operand needs a `Contains` op-arg with all-value args
//!     and a nonzero key (`key_is_nonempty`).
//!   - `ReplaceValueWithEntry` requires the replaced literal to equal the `Contains` value.
//! - *An entry arg needs a witness in the chain*: **holds** for every path that can create an
//!   anchored-key-shaped arg:
//!   - custom outputs use `wildcard_literal`, whose key half is a constant zero;
//!   - TransitiveEq and LtToNotEqual only copy verified args;
//!   - an intro pod can never yield a `Contains`.
//!
//!   The exception is intro statement args (audit2 G3, by each intro circuit's design).
//!
//! ### Native operations
//!
//! - **None:** **holds.** It needs predicate None and all args None.
//! - **Equal / NotEqual:** **hold** on raw values.
//!   - Resolved values are compared on all 4 elements.
//!   - `NotEqual(AK→5, 5)` is rejected.
//! - **Lt / LtEq:** **hold** as i64.
//!   - `assert_i64` runs on both operands.
//!   - `assert_i64_less_if` is a strict unsigned compare within one sign; for mixed signs it
//!     swaps the operands.
//! - **TransitiveEq / LtToNotEqual:** **hold.** They check the operand predicates and compare
//!   full 8-element arg encodings.
//! - **Sum / Product / Max:** **hold on HEAD**: operands are range-checked and `c` must be the
//!   canonical i64 result; overflow is rejected. DO's pin lacks this (f05).
//! - **Hash:** **holds.** In-circuit `hash_no_pad(a ‖ b)` equals native `hash_values`.
//! - **Contains / NotContains:** **hold**: the terminal on a key's path is unique.
//!   - The `existence` / `case_ii` flags are safe bools.
//!   - Case ii checks `other_key != key` on all 4 elements.
//!   - Leaf, intermediate and empty nodes are domain-separated.
//! - **ContainerInsert / Update / Delete:** **hold on HEAD.**
//!   - `existence == is_update`;
//!   - old and new siblings are equal except at the divergence level;
//!   - the divergence level is tied to the deepest non-empty sibling;
//!   - the #577 last-sibling opening makes delete canonical (missing on DO's pin, G2).
//! - **PublicKey:** **holds.** `sk < n` is range-checked and `pk = sk·(−G)` uses a constant
//!   generator.
//! - **SignedBy:** **holds as specified** ("iff verify_sig"):
//!   - pk is subgroup-checked;
//!   - `e = H(R.u ‖ msg)` is recomputed in-circuit.
//!
//!   But see H3: "signed by the holder of pk" is a stronger reading that doesn't hold.
//! - **ReplaceValueWithEntry:** **holds** for real args; H2 covers the padding slots.
//! - **OpenInputStatement:** **holds.**
//!   - It is a Merkle existence proof of `(st_index, hash(raw_st))` against the input pod's
//!     `sts_root`.
//!   - Every leaf of a main pod's statements tree is the hash of a statement that some main
//!     pod verified.
//! - **Syntactic-sugar aliases:** **hold.**
//!   - `GtEq(a,b)` → `LtEq(b,a)`, `Gt(a,b)` → `Lt(b,a)`, and `GtToNotEqual` → `LtToNotEqual`
//!     (frontend `lower_op` and `custom.rs` desugar).
//!   - The Set/Dict/Array aliases are lowered in the frontend with the spec's key encodings.
//!     In the circuit they are plain container ops, as the spec states.
//!
//! ### Custom predicates
//!
//! - *All (AND) / at least one (OR) template must match*: **holds.**
//!   - AND requires `all(is_equal)` over the 5 template slots.
//!   - Padding templates are `None()` for AND and `False()` for OR, and they're committed in the
//!     batch id. No circuit path can put a `False` statement in the table.
//!   - Op args resolve only against earlier rows (`vec_ref_projected` over `[..i]`; an
//!     out-of-range index falls back to row `i-1`), so recursion is well-founded.
//!   - Known gap: f07 (`?P` templates have no arity check).
//! - *The prover knows all the wildcards*: **holds.** There is one shared 8-value wildcard
//!   vector, and output args are exactly `args[0..args_len]` via `lt_mask`.
//! - **Batch binding:** each `(id, index, predicate)` is a Merkle leaf of the batch.
//!   - The output predicate is `Custom(id, index)`.
//!   - The op type `[3, id, index]` and the statement hash are bound in the aux query.
//!   - `BatchSelf` and `SelfPredicateHash` normalize exactly as natively.
//!
//! ### Merkle trees
//!
//! - **One-to-one Dict ↔ root, deterministic operations:** **hold on HEAD.** The construction
//!   is canonical and the transitions preserve canonicity; DO's pin lacks #577 (G2).
//! - **H4 (liveness):** the circuit reaches depth 32 only, so a Dict with two keys sharing a
//!   32-bit path prefix has a root but no provable operations.
//!
//! ### Introduction pods
//!
//! - *An intro pod can't add non-intro statements except None*: **holds.**
//!   - `normalize_statement_circuit` rewrites every non-None predicate to `Intro(vd_hash)`.
//!   - `is_main` is `assert_bool`'d; when it's 1, the vd hash must be in the vd set.
//!   - The vd hash is computed from the verifier data actually passed to `verify_proof`.
//!   - Caveats:
//!     - the `None` it can add may carry args (f07);
//!     - intro args may be anchored-key-shaped (G3);
//!     - the `Intro(vd)` label isn't unique per circuit (H5), so a vd hash is only a positive
//!       identifier.
//!
//! ### Layer invariants
//!
//! - **1. Truthful derivation:** **holds.**
//!   - Every table row is the constant None, a verified opening, or passes
//!     `verify_operation_circuit` (`assert_one(any(checks))`).
//!   - The public root only ever gets verified statement hashes.
//!   - DO's `Array([hash(TxFinalized)])` is only reachable by proving `TxFinalized`.
//! - **2. Hidden data needs a witness in the chain:** **holds.** No statement could be created
//!   without its witness somewhere in the chain: wildcards, Merkle proofs, keys and signatures
//!   are all witnessed in some pod.
//! - **3. Unbounded predicate = compiled chain:** **holds**
//!   ([`evidence_compiler_equivalence`] and `audit1::evidence_split_equivalence`). DO's
//!   txlib modules don't split at all.
//!
//! ## Not covered
//!
//! - DO's intro circuits (VDF, LtEqU256, EthereumState): scenarios 13, 14 and 22.
//! - The plonky2 fork's own changes and soundness parameters (scenarios 20 and 21). The
//!   recursion verifier and the custom gates were only checked as pod2 uses them.
//! - A full-size wrapper fuzz: the fuzz harness uses a 2^11-degree stand-in with the same
//!   reader and decompress code.
//! - The synchronizer, relayer, txlib and SDK beyond how they use pod2.
//! - No full recursive MainPod was proved in this pass: all PoCs are at gadget level.

mod evidence_compiler_equivalence;
mod evidence_fuzz_compressed_proof;
mod evidence_value_ops;
mod h01_payload_proof_malleability;
mod h02_replace_value_fills_padding_args;
mod h03_schnorr_related_key;
mod h04_int_key_path_truncation;
mod h05_intro_vd_hash_not_unique;
mod h06_native_signed_by_panic;
