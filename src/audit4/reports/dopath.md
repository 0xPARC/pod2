# Audit 4, area `dopath`: the untrusted-bytes path of Digital Objects and the plonky2 fork

Worktree: `/tmp/claude-1024/s/117719052484/scratchpad/audit4/wt-dopath` (detached `e1f6ddb6`, nothing committed).
Changes: `src/lib.rs` gains `#[cfg(test)] mod audit4;`; new directory `src/audit4/` (8 files). **No non-audit source was changed and no visibility was widened.**

Run everything (10 tests, about 70-80 s):

```
cd /tmp/claude-1024/s/117719052484/scratchpad/audit4/wt-dopath
CARGO_TARGET_DIR=/home/user/git/pod2/target CARGO_BUILD_JOBS=6 cargo test --release --features mock --lib audit4:: -- --test-threads=2 --nocapture
```

Last run: `test result: ok. 10 passed; 0 failed` (log: `/tmp/claude-1024/s/117719052484/scratchpad/audit4/dopath-final.log`).

**Bottom line.** I found no way to make DO accept a proof for a statement that was not proven: the public-input binding, the Fiat-Shamir transcript of the compressed path and the shape checks hold, on reading and on about 384,000 structured mutants. The known panic G1 is still reachable, and an all-zero "proof" is enough to trigger it. Two new items are below the Medium line: a pre-verification work amplifier in `parse_blob` (Low) and the security-bit numbers, where the permutation argument gives 81-89 bits against the 100-bit layer invariant (Info). A third item, the disk cache as trust anchor, is PLAUSIBLE only.

Limits that apply to everything below: DO was not built or run. The DO logic is a line-by-line copy (`src/audit4/do_payload.rs`), and the "wrapper" target is a stand-in built with the wrapper's construction and padded to its real degree 2^13, not DO's real wrapper around a real MainPod proof.

---

## 1. Findings

### dopath-1 (Low): `parse_blob` builds two attacker-shaped Merkle trees before it verifies anything

- **Invariant.** No `pod2.md` invariant is broken (nothing false is accepted). This is a liveness/resource issue on the path of `Scenarios.md` scenario 5 ("A user sends a malicious blob that makes the synchronizer panic"): here the service does not crash, it does about 16x the work of an honest request before any check.
- **Location.**
  - DO `libs/payload/src/proof.rs:157` (`payload.finalized_statement(..)`) runs before `:160` (`verify_shrunk_main_pod`).
  - DO `libs/payload/src/payload.rs:97-109`: `Set::new(..)` for `nullifiers` and for `created`, up to 255 hashes each (`u8` count).
  - pod2 `src/middleware/containers.rs:719` (`Set::new`) and `src/backends/plonky2/primitives/merkletree/mod.rs:121` (`insert_tx`), a sparse tree with `MAX_DEPTH = 256`.
- **Mechanism.** A set element's key is its raw value, i.e. the 32 payload bytes; the path is their bits, LSB first. A leaf sits at the first depth where its path differs from every other key.
  - Random hashes: leaves at depth 8-18 (mean 9.5).
  - 127 pairs of hashes with the same first three limbs and a fourth limb differing only in bit 62: every leaf at depth 255, so every insertion re-hashes about 255 levels.
  - The "proof" in the payload never has to verify. It only has to parse, and any bytes of the right length do.
- **Concrete numbers** (release build, shared machine):

  | | random hashes | adversarial hashes |
  |---|---|---|
  | `Set::new`, 254 elements | 2.7-2.8 ms | 43-50 ms |
  | copied `parse_blob`, payload that is then rejected | 5.6-6.3 ms | 88-98 ms |

  The adversarial payload is 66-74 kB with the stand-in proof, and the lists themselves are 16 kB, well under the relayer cap `MAX_SIMPLE_BLOB_PAYLOAD_BYTES = 126945`. For scale, decompressing and verifying an honest wrapper-shaped proof takes 5-10 ms.
- **PoC.** `src/audit4/dopath_01_set_build_before_verification.rs`, test `adversarial_lists_make_the_pre_verification_work_16x_larger`.
  - Command: `... cargo test --release --features mock --lib audit4::dopath_01 -- --test-threads=2 --nocapture`
  - Result: passes. It asserts leaf depth `== 255` for the adversarial list and `<= 40` for random (deterministic), plus loose timing ratios (`> 4x` for the set, `> 3x` for the whole `parse_blob`). The timing asserts could flake on a very noisy machine; the depth assert cannot.
- **DO impact.**
  - Relayer: `services/relayer/src/api.rs:160` calls `parse_blob` synchronously inside the async `submit_proof` handler. A grep of `services/relayer/src` found no `spawn_blocking`, concurrency limit or rate limit. Each unauthenticated POST costs about 0.1 s of CPU on a tokio worker, with no valid proof needed. I did not run the relayer; a reverse proxy in front may rate-limit.
  - Synchronizer (`services/synchronizer/src/state_machine.rs:119`): same cost per blob, but each blob costs the attacker blob gas. Negligible.
- **Pin `331a1145`.** Has it: the `Set::new` / `insert_tx` insertion path is the same.
- **Suggested fix** (in DO): run `parse_blob` under `spawn_blocking` with a concurrency limit on the route; bound the two counts by what a transaction can produce; or have the payload carry the two set roots, verify the proof against them, and build the sets only for proofs that verified.
- **Confidence.** High on the mechanism and the ratio; medium on real-world relayer impact.

### dopath-2 (Info): the PLONK permutation argument gives 81-89 bits, below the 100-bit layer invariant

- **Invariant.** `Invariants.md`, plonky2: "The security of the proofs is at least 100 bits: it takes at least 2^100 steps to make a proof that passes verification without having a valid witness."
- **Location.**
  - plonky2 `plonky2/src/plonk/circuit_data.rs:107-116` (`standard_recursion_config`: `security_bits: 100`, `num_challenges: 2`, `rate_bits: 3`, `cap_height: 4`, `proof_of_work_bits: 16`, `ConstantArityBits(4, 5)`, `num_query_rounds: 28`).
  - plonky2 `plonk/circuit_builder.rs:255` (the only check: `num_query_rounds * rate_bits + proof_of_work_bits >= security_bits`).
  - pod2 `src/backends/plonky2/recursion/circuit.rs:213` (MainPod uses `standard_recursion_zk_config`) and `:542` (arities forced to `[4, 4, 4]`).
  - DO `libs/payload/src/shrink.rs` (wrapper: `standard_recursion_config`, not zk).
- **Numbers.**

  | quantity | MainPod HEAD (2^17 rows) | MainPod at pin `331a1145` (2^16) | DO wrapper (2^13) | rests on |
  |---|---|---|---|---|
  | FRI, conjectured | 100 | 100 | 100 | `28*3 + 16`, one query worth `rate_bits` bits (proximity gaps up to capacity); plonky2's own figure |
  | FRI, proven to the Johnson bound | <= 58 | <= 58 | <= 58 | `28*1.5 + 16`; about 52 with a concrete proximity parameter |
  | FRI, proven in unique decoding | 39.2 | 39.2 | 39.2 | `28 * -log2((1+1/8)/2) + 16` |
  | **permutation argument** | **81.4** | **83.4** | **89.4** | no conjecture: `2 * (64 - log2(n * 80))` |
  | constraint combination (alpha) | ~113.7 | ~113.7 | ~113.7 | `2 * (64 - log2(#terms))` |
  | opening point zeta | ~108 | ~109 | ~112 | `128 - log2(8n)` |

  - Degrees: HEAD measured with `common_data_for_recursion::<MainPodVerifyTarget>(..)`; the pin and the wrapper decoded from DO's cache under `~/.cache/pod2/331a1145.../`.
  - Per the brief, the FRI rows are numbers, not a bug. The permutation row is the finding: it is below 100 and needs no conjecture.
- **Mechanism.** Per challenge round plonky2 checks `L_0(x)(Z(x) - 1) = 0` and, chunk by chunk, `next_acc * prod(den) = prev_acc * prod(num)` (`plonk/vanishing_poly.rs:102`, `:124-143`; `util/partial_products.rs:52-76`), with `num = w + beta*id + gamma` and `den = w + beta*sigma + gamma`. There is no division.
  - If a numerator is zero the accumulator becomes 0; where a denominator is zero it is free again.
  - So for wires that violate a copy constraint, a valid `Z` exists whenever `gamma = -(w_q + beta*id_q)` for a position `q` that is a fixed point of sigma (an unconnected routed wire).
  - A padded circuit has close to `n * 80` such positions (all routed wires of `NoopGate` rows). Each round passes with probability about `n*80 / 2^64`, and the two rounds are independent.
  - The challenges come from hashing the wires cap, with no grinding in front (the 16 PoW bits protect only FRI queries). In the zk MainPod, changing one salt re-randomizes the cap for one leaf hash plus one Merkle path.
- **Concrete scenario.** Forge a MainPod proof of any statement by violating one copy constraint and retrying about 2^81.4 transcripts (HEAD) or 2^83.4 (pin), a few dozen Poseidon permutations each: on the order of 2^87 hash evaluations rather than 2^100. The forged MainPod proof is then wrapped honestly, so the wrapper does not help. Not a practical attack.
- **PoC.** `src/audit4/dopath_02_plonk_two_challenges_below_100_bits.rs`.
  - `security_bits_of_both_circuits` computes the table from the real configs and asserts `permutation < 100`, `fri_conjectured == 100`, and that `num_challenges = 3` gives `> 120`.
  - `model_zero_factor_resets_grand_product` runs plonky2's accumulator equations over Goldilocks on a 16x8 instance with one violated copy constraint: 200 random challenges all reject, and each of the 126 fixed-point gammas admits a valid `Z`.
  - Command: `... --lib audit4::dopath_02 -- --test-threads=2 --nocapture`. Result: both pass.
  - The PoC is a calculation and a model. No proof is forged, and the model has one chunk per row rather than plonky2's exact chunking.
- **DO impact.** The parameters do not meet the stated 100-bit invariant on either pin; no practical consequence. Upgrading DO from `331a1145` to HEAD grows the MainPod from 2^16 to 2^17 rows, which costs 2 bits here and roughly doubles proving work.
- **Suggested fix.** `num_challenges: 3` for the MainPod, intro-pod circuits and the wrapper (about 122 bits at 2^17 rows), and state in the docs that the FRI figure is the conjectured one.
- **Confidence.** High on the arithmetic and the mechanism; this is an upstream plonky2 parameter choice, not a fork regression.

### dopath-3 (Info, PLAUSIBLE): the verifier's trust anchor is an unauthenticated disk-cache file with an under-specified key

- **Why PLAUSIBLE.** `src/cache/disk.rs` is compiled only with the `disk_cache` feature, which the mandated test build (`--features mock`, default `mem_cache`) does not enable. I did not run it; this is from reading.
- **Invariant.** `Invariants.md`, pod2: "All statements that a pod2 outputs follow a truthful derivation assuming that the verifier data set used in the proof only contains circuits that also fulfill this invariant." DO's verifier takes both the wrapper verifier data and the vd-set root from this cache.
- **Location.** pod2 `src/cache/disk.rs:85-90` (key), `:129-160` (read and CBOR-decode, no integrity check); `build.rs:17-18` (vergen with default error handling); DO `libs/payload/src/proof.rs:102-104` and `libs/payload/src/shrink.rs` (cache name `shrunk_main_pod_circuit_data`).
- **Mechanism.** The key is `VERGEN_GIT_SHA` of the pod2 build / sha256(params JSON)[..32] / name. It omits:
  1. cargo features: `zk` on or off changes the MainPod config (`recursion/circuit.rs:210-213`, `:543-547`) under the same key;
  2. a dirty pod2 working tree;
  3. DO's own `shrink.rs` and the plonky2 rev (known: audit3 Info note);
  4. the git SHA itself when pod2 is built without git metadata (vendored or tarball): vergen then emits the constant `VERGEN_IDEMPOTENT_OUTPUT` (checked in `vergen-lib-9.1.0/src/constants.rs:12`), so the key never changes across pod2 versions.
- **Concrete scenario.** A host with a persistent `~/.cache/pod2` and case 4 (or 1-3) upgrades pod2 to a version with a circuit soundness fix. The verifier silently keeps loading the old `shrunk_main_pod_circuit_data.cbor` and `rec_main_pod_verifier_circuit_data.cbor`, and keeps accepting proofs of the old circuit. Separately, anyone who can write that directory replaces the verifier key.
- **DO impact.** Low as deployed, from reading `Dockerfile` and `deploy/compose.yaml`: the cache directory is not a volume, so circuits are rebuilt at each container start, and the files are owned by the service user. On this machine the cache files are 0644 and user-owned, and the key directory is the real SHA, so vergen works for cargo git dependencies. Same code at the pin (`git diff 331a1145 HEAD -- src/cache build.rs` is empty).
- **Suggested fix.** Make the build fail when the SHA is unavailable (`fail_on_error`), add the enabled features and the plonky2 version to the key, and have DO pin the expected wrapper `circuit_digest` (or hash of the verifier data) as a constant checked after loading.
- **Confidence.** Medium (read, not run).

### known: G1, confirmed still reachable, with two clarifications (no new id)

- **Still reachable.** `plonky2/src/hash/path_compression.rs:87` (`*p.next().unwrap()`) is hit at plonky2 `60e32369`, which is the rev of both the pin and HEAD. In the fuzzer every sibling-list `pop` / `clear` / `del_first`, most entry swaps and some sibling deletions end there. It is the **only** panic site found.
- **What fork commit `109d517d` "fix: decompress panic (#4)" fixed.** A different site: the `HashMap` index `initial_trees_proofs[&x_index]` in `get_inferred_elements`, now `Err("fri_query_index missing from initial_trees_proofs")` at `plonk/get_challenges.rs:224`. It does not touch `decompress_merkle_proofs`.
- **New precondition fact.** No valid proof and no PoW are needed. `decompress` runs before `verify`, and the Fiat-Shamir indices are a public function of the (unchecked) proof fields and the public inputs. An **all-zero** proof with the right 28 indices and empty sibling lists panics.
- **PoC.** `src/audit4/evidence_dopath_g1_without_valid_proof.rs`, tests `all_zero_proof_reaches_g1` and `wrong_indices_are_a_clean_error`; command `... --lib audit4::evidence_dopath_g1 ...`; both pass. Run on a small stand-in circuit (degree 2^7), not the wrapper shape.
- **DO consequence** (from reading, not run): `parse_blobs` (`services/synchronizer/src/state_machine.rs:119`) has no `catch_unwind`; the sync task's panic ends the process; compose restarts it (`restart: unless-stopped`); the blob is still on chain, so it crash-loops on the same slot, rebuilding circuits at each start. The relayer only loses the request task.
- **Fix.** Replace the `unwrap` with an error (`decompress_merkle_proofs` returning `Result`), or wrap `parse_blob` in `catch_unwind` in DO as a stopgap.

### known: H1, exact extent, and no consequence beyond malleability (no new id)

The fuzzer's oracle is semantic: a mutant is accepted if and only if it equals the honest proof up to the slack below, and every accepted mutant decompresses to the identical uncompressed proof. The unbound bytes are exactly:

1. extra Merkle siblings after the ones decompression consumes (`read_merkle_proof`, `util/serialization/mod.rs:405`, `u8` count, so up to 255 per opening);
2. the order of the 28 stored query indices (`:1053-1058` sorts and dedups);
3. when Fiat-Shamir indices repeat, the free index slots: any junk index, even outside the LDE domain, with a full junk opening. Seen only in the small targets; in the wrapper shape (LDE 2^16) repeats are rare;
4. trailing bytes after the proof and after the payload;
5. the second encoding `x + p` of a field element `x < 2^32 - 1` inside the proof (`read_field`, `:162`, uses `from_canonical_u64` with no range check). Value-preserving in release; in a build with debug assertions `from_canonical_u64` would panic (`field/src/goldilocks_field.rs:155`). DO has no profile override, so release is unaffected;
6. list order and duplicates in the payload hash lists. Payload hash limbs themselves must be canonical (`read_elems` rejects `n >= ORDER`).

Consequences checked and not found:
- every change of `tx_final`, `state_root`, the nullifier set or the created set is rejected, including swapping the two hashes, swapping the two lists, moving an element between lists, emptying a list, and pairing one payload's proof with another's fields;
- `Set::new` is canonical: same root for any insertion order, equal to a tree with `(key, value) = (raw(h), raw(h))`, which is what in-circuit `SetInsert` proves (`src/frontend/custom.rs:119`); the empty list gives `EMPTY_HASH`;
- `Statement::hash` uses raw values only, so `Value::from(Hash)` versus `Value::from(Set)` carries no typing into the public inputs, and `finalized_statement`'s argument order matches `TxFinalized(state_header, tx_final, nullifiers, created)` in `txlib.podlang`;
- the synchronizer rejects a payload with duplicate nullifiers without mutating state (`state_machine.rs:200-204`), so a duplicated-list variant is a no-op.

PoC: `src/audit4/evidence_dopath_payload_binding.rs` (2 tests, pass) and the fuzzer below.

---

## 2. Verified sound

Each item is from my own reading plus the evidence tests, not from earlier passes.

**Q1. DO's verification procedure and public-input binding in the compressed path.**
- The public inputs are never in the proof bytes. `parse_blob` rebuilds them from the payload (`proof.rs:127-128`) and attaches them to the attacker's `CompressedProof`.
- `CompressedProofWithPublicInputs::decompress` (`plonk/proof.rs:188-204`) uses them only to derive challenges, and so query indices and inferred evaluations.
- `verify` (`plonk/verifier.rs:17-38`) then re-validates the shape (`plonk/validate_shape.rs:9-70`, including public-input count), recomputes `hash_no_pad(public_inputs)` and all challenges from the decompressed proof, and checks the `PublicInputGate` constraint `wires - public_inputs_hash` (`gates/public_input.rs:49`).
- Decompression cannot affect soundness: its output goes through the full standard verifier, with every Merkle path and evaluation re-verified (`fri/verifier.rs:62-240`).
- `is_main = 1` and the vds root are enforced by DO supplying them natively.

**Q1. Shape validation.**
- The reader takes every count from `common_data` (`util/serialization/mod.rs:1044-1143`): always 28 indices, fixed opening lengths. No zero-query-round or empty-opening path exists.
- `validate_fri_proof_shape` (`fri/validate_shape.rs:44-82`) enforces `merkle_proof.len() + cap_height == lde_bits`, `evals.len() == arity`, `final_poly.len()`. It does not check `commit_phase_merkle_caps.len()`; that is unreachable through the readers, which fix it.

**Q2. Fiat-Shamir for compressed proofs.**
- `get_challenges` (`plonk/get_challenges.rs:40-60`, compressed entry at `:152`) absorbs the FRI params, circuit digest, public-inputs hash, the three caps, openings, commit caps, final polynomial and PoW witness: the same inputs as the uncompressed path, so the two transcripts are identical.
- FRI query proofs are not absorbed in either path; they are fully checked instead.
- `get_inferred_elements` (`:187-240`) and `CompressedFriProof::decompress` (`fri/proof.rs:240`) are consistent on counts; `steps[i][&coset_index]` is safe because the reader derives step keys from the stored indices.

**Q1/Q2/Q4 empirically** (`src/audit4/evidence_dopath_fuzz_compressed_proof.rs`, tests `fuzz_tiny_targets` and `fuzz_wrapper_target`, pass).

| target | mutants in the last run |
|---|---|
| wrapper shape (degree 2^13, FRI `[4, 4]`) | 59,903 |
| degree 2^3, no FRI step | 87,625 |
| degree 2^7, one FRI step (two proofs) | 118,491 + 118,211 |

- Mutations: every `u64` of the proof (xor / zero / max / non-canonical), every sibling list, every index, entry swaps and replacements, every field span zeroed / 0xff / deleted / duplicated, truncation at every boundary, splices from a second valid proof, verifier-side public-input changes.
- Asserted: accepted if and only if slack-equivalent; an accepted mutant always decompresses to the identical proof; every truncation is a clean read error; every splice and every public-input change is rejected; every panic is at G1.

**Q4. Resource exhaustion.** No attacker-driven large allocation: counts are `u8` or come from circuit data, and the payload is at most 126,945 bytes. The division in `fri_combine_initial` would need zeta inside the LDE coset (infeasible). The one amplifier found is dopath-1.

**Q6. Wrapper circuit** (`shrink.rs`, read; shape confirmed from the cached data).
- Constant: the MainPod `verifier_only` (digest and sigma cap) via `constant_verifier_data`.
- Witness: the MainPod proof. Public inputs: the 9 MainPod public inputs re-registered.
- Non-zk is fine, since the witness is itself a zk proof.
- The verifier data is a deterministic function of the MainPod circuit data.
- Cached shapes at the pin: wrapper degree 2^13, non-zk, FRI `[4, 4]`, 13 gates; MainPod degree 2^16, zk, FRI `[4, 4, 4]`, 9 public inputs, no lookups.

**Q7. Fork serialization extensions.**
- `git diff 5d9da5a6 60e32369 --stat`: 43 files, +114/-81. The changes are serde derives and `Clone`, a `from_bytes(&[u8])` signature, the #4 fix, and lint edits (`chunks_exact` to `as_chunks`). No verifier or gate logic changed.
- DO deserializes circuit and verifier data only from the disk cache (grep of DO found no other site), never from a blob or request. pod2's JSON pod deserialization is not on DO's service path.

---

## 3. Not covered / open questions

- **DO not built or run.** The crash-loop, relayer-blocking and Docker-rebuild statements are from reading `main.rs`, `node.rs`, `state_machine.rs`, `api.rs`, `Dockerfile` and `compose.yaml`.
- **No real wrapper proof.** A full default-params MainPod proof plus wrapper was avoided for memory. The wrapper-shaped stand-in has the same FRI shape but a tiny inner circuit.
- **dopath-3** has no PoC (feature not in the mandated build).
- **dopath-2**: Johnson-regime FRI figures are estimates from the standard bounds, not a full soundness calculation; I did not check whether upstream documents the two-challenge figure.
- **Not reviewed:** plonky2's in-circuit recursive verifier gadgets and gate constraints (beyond the fork diff showing them unchanged), zero-knowledge/privacy of the plonky2 zk config, DO intro circuits, synchronizer state logic beyond the `parse_blob` call sites, arch-specific Poseidon paths other than this machine's x86_64, and `decode_simple_blob` slack beyond noting it exists.
- **Other notes, not findings:**
  - HEAD's MainPod is at 2^17 rows and `blinding_gates` (`recursion/circuit.rs:467-477`) panics "not supported" above 17, so further circuit growth fails at build time (not attacker-reachable).
  - `coset_interpolation_gate` (`recursion/circuit.rs:361`) uses `transmute` on a mirror struct and relies on unspecified layout.
  - `pow_witness` is not necessarily small, so it cannot be used as a canonical-form check.
