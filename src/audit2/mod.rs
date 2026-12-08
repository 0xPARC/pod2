//! # pod2 security audit, second pass
//!
//! Done on 2026-12-08 against this branch (`5413e240`, which includes the audit1 fixes), and
//! against the pod2 / plonky2 revs that digital-objects-network (DO) pins:
//! - pod2 `331a1145`;
//! - plonky2 `60e32369` (the same rev pod2 uses).
//!
//! **Scope:** the pod2 layer, now checked against the extended invariants in
//! `Security/Invariants/pod2.md`:
//! - the semantics of each native operation;
//! - entries (anchored keys);
//! - custom predicates;
//! - Merkle trees as dictionaries;
//! - "an introduction pod can't add non-introduction statements to a MainPod except `None`".
//!
//! Scenarios: 15, 16, the pod2 part of 20, and scenario 5 where pod2 or plonky2 code runs
//! on untrusted input in the synchronizer.
//!
//! Conventions are the same as in [`crate::audit1`]: one file per finding; a PoC test passes
//! while the issue is present.
//!
//! ```text
//! cargo test --release --features mock --lib audit2::
//! ```
//!
//! ## How Digital Objects verifies a pod2 proof
//!
//! `ProofParser::parse_blob` (`libs/payload/src/proof.rs`) is the only place where DO accepts a
//! pod2 proof from an untrusted party. It is used by the relayer and the synchronizer.
//! 1. It decodes the blob with DO's own binary format (`Payload::from_bytes`), not pod2's JSON
//!    deserializer. The proof is a plonky2 `CompressedProof` of the *shrunk* MainPod circuit,
//!    read with the locally built common circuit data.
//! 2. It rebuilds the only statement it accepts,
//!    `TxFinalized(state_root, tx_final, Set(nullifiers), Set(created))`, from the payload
//!    fields and the locally compiled txlib module.
//! 3. It rebuilds the public inputs itself:
//!    `[Array([st.hash()]).commitment(), DEFAULT_VD_SET.root(), is_main = true]`.
//! 4. It decompresses the proof and verifies it against the locally built shrunk-circuit
//!    verifier data.
//!
//! The shrunk circuit (`libs/payload/src/shrink.rs`) verifies one MainPod proof against the
//! MainPod verifier data embedded as a **constant**, built from `Params::default()`, and
//! re-exposes its public inputs.
//!
//! Consequences:
//! - params, the vd set root, the circuit and the statement are all fixed by the verifier;
//! - the MainPod must have exactly one public statement;
//! - nothing from pod2's `Pod` trait, deserializer registry or `MainPod::verify` is used.
//!
//! ## Findings in this pass
//!
//! | #  | Severity | Affects DO | File | Title |
//! |----|----------|------------|------|-------|
//! | G1 | Medium   | yes (DO only) | [`g01_compressed_proof_decompress_panic`] | Decompressing an attacker's compressed plonky2 proof panics; the synchronizer stalls |
//! | G2 | Medium   | yes (DO only) | [`g02_do_pod2_pin_predates_fixes`] | DO pins a pod2 rev without the merkle-delete fix (#577) or any audit fix |
//! | G3 | Info     | no         | [`g03_intro_statement_arg_shape`] | The MainPod doesn't force intro statement args to be values |
//!
//! ## audit1 findings under the DO verification model
//!
//! "Fixed" in [`crate::audit1`] means fixed on this branch. DO runs pod2 `331a1145`, which has
//! none of these fixes (see G2).
//!
//! | audit1 | Affects DO? | Why |
//! |--------|-------------|-----|
//! | f01 mock pod forgery | no | DO never deserializes pods; the public inputs and the verifier data are built locally. |
//! | f02 verifier data not bound | no | The MainPod verifier data is a constant in the shrunk circuit, and the shrunk verifier data is built locally. |
//! | f03 module names unauthenticated | no | `TxFinalized` is resolved by name in the locally compiled txlib module. Applies only to code that imports module objects from untrusted sources. |
//! | f04 deserialization DoS | no | No JSON; params are fixed; circuits are built once at startup. The DO counterpart on the binary path is G1. |
//! | f05 Sum/Product/Max type checks | **yes**, until DO bumps pod2 | Circuit-level. The SDK compiles Rhai arithmetic to these ops. |
//! | f06 statement re-encoding | no | DO rebuilds the statement from payload fields; only its hash enters the public inputs. |
//! | f07 wildcard predicate arity / intro `None(args…)` | **yes**, low | Not fixed. See below. |
//! | f08 pretty-printer injection | no | Display only. |
//! | f09 native overflow | no | Native code, prover side only. |
//! | f10 native panics | no | Native code, prover side only. |
//! | f11 informational | – | – |
//!
//! **f07 in DO.** txlib dispatches every type guard through a wildcard predicate:
//! `guard(new, state_header, chain_start, chain_end)` in `ReplayInsert`, `ReplayMutate`,
//! `ReplayDelete` and `ReplayActionInsert`, with `guard` bound to the object's `type` field by
//! `TxInsert` / `TxMutate` / `TxDelete`. With f07's intro-injected `None(new, sh, cs, ce)`, an
//! attacker can create objects whose type is `hash(Predicate::None)` and whose guard is
//! vacuous.
//!
//! This adds nothing an attacker couldn't already do: intro pods are not checked against the
//! vd set, so anyone can already make a class whose guard is `Intro(own_vd)` and always holds.
//! Objects of existing classes still need their own guard, because `TxMutate` pins
//! `old.type == new.type`. It becomes relevant only if some class or app treats
//! `hash(None)`-typed objects specially. The arity-mismatch half of f07 needs a class
//! predicate with fewer than 4 args and a zero `chain_end`, which doesn't happen in txlib.
//!
//! ## Reviewed in this pass and found sound
//!
//! - **The DO verification path:**
//!   - the shrunk circuit verifies with constant MainPod verifier data and forwards the 9
//!     public inputs unchanged;
//!   - `is_main = true` is forced by the public inputs;
//!   - `DEFAULT_VD_SET` contains only the default-params MainPod;
//!   - the MainPod public statements root is an Array that each step updates with the hash of a
//!     verified statement (the base is empty or a MainPod's root). So
//!     `Array([hash(TxFinalized(..))])` can only be produced by proving that statement.
//! - **Operation arguments:** every lookup indexes only the earlier rows of the statement
//!   table. An out-of-range index resolves to the last element of that same slice, so it can't
//!   reach a later statement. When the table fits in one 64-row chunk, the unconstrained high
//!   index has no effect.
//! - **Entries:**
//!   - `ReplaceValueWithEntry` requires a `Contains(root, key, value)` per replaced arg, with
//!     the value equal to the original literal;
//!   - `Key(root, key)` with a zero key would encode as `Literal(root)`, but the cache requires
//!     a nonzero key (`key_is_nonempty`), so that collision can't be produced.
//! - **The audit1 f05 fix:** Sum and Product range-check both operands and compare the result
//!   against canonical limbs; Max range-checks all three values, including the all-equal case.
//!   The gating value is `Int(0)`, so non-Max operations still pass `assert_i64`.
//! - **Intro pods:**
//!   - a non-`None` raw predicate always becomes `Intro(own vd_hash)`, whatever it was;
//!   - `is_main = 1` from a non-vd-set circuit fails the vd-set check;
//!   - `EmptyPod` commits `Intro(EMPTY_HASH)()`, not `None`.
//! - **Native operation semantics vs. circuit:**
//!   - TransitiveEq and LtToNotEqual compare encoded args;
//!   - Max now matches `c = max(a, b)` over i64.
//!
//! ## Not covered
//!
//! - DO's intro circuits (VDF, LtEqU256, EthereumState): scenarios 13, 14 and 22.
//! - The bytes after the proof in `Payload::from_bytes`, and how the synchronizer handles
//!   duplicate hashes in the lists: txlib / synchronizer layer.
//! - Other panics in plonky2's compressed-proof path beyond G1. Fuzzing
//!   `read_compressed_proof` + `decompress` with the shrunk circuit's common data is the
//!   natural next step.
//! - The plonky2 fork's changes and soundness parameters (scenarios 20 and 21).

mod g01_compressed_proof_decompress_panic;
mod g02_do_pod2_pin_predates_fixes;
mod g03_intro_statement_arg_shape;
