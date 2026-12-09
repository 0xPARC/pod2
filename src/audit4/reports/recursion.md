# Area `recursion`: the recursion boundary

Audited on `e1f6ddb6` (worktree `/tmp/claude-1024/s/117719052484/scratchpad/audit4/wt-recursion`).

**Result: no new soundness finding.** The three invariants I own hold on HEAD and on DO's pin
`331a1145`. I found one Info item (an extension of the known disk-cache note) and wrote three
evidence files, 10 tests, all passing:

```
cd /tmp/claude-1024/s/117719052484/scratchpad/audit4/wt-recursion
CARGO_TARGET_DIR=/home/user/git/pod2/target CARGO_BUILD_JOBS=6 \
  cargo test --release --features mock --lib audit4:: -- --test-threads=2
# test result: ok. 10 passed; 0 failed (6 s)
```

Files added: `src/audit4/mod.rs`, `src/audit4/evidence_recursion_input_pods.rs`,
`src/audit4/evidence_recursion_verifier_data.rs`, `src/audit4/evidence_recursion_gate_evals.rs`,
and 3 lines in `src/lib.rs` (`#[cfg(test)] mod audit4;`). No non-audit source was changed and
no visibility change was needed.

Pin comparison: `git diff 331a1145 HEAD` shows no change in `recursion/circuit.rs`,
`emptypod.rs`, `basetypes.rs` or `circuits/common.rs`. In `circuits/mainpod/mod.rs` the only
changes are the f05 range checks and two `pub(crate)`. So everything below applies to the pin
too. The one gadget in my path that differs is the Merkle transition circuit (G2, #577); it
doesn't change my conclusions (see "Public statements root").

## 1. Findings

### recursion-1 (Info): the verifier's circuit artifacts are cached under a build-time git SHA that can silently become a constant

- **Status:** PLAUSIBLE, no PoC. A PoC needs a `disk_cache` build (the brief fixes the feature
  set to `mock`, which uses `mem_cache`) and a build environment without git metadata.
- **Relation to known items:** extends the audit3 Info note "Disk cache: the key is pod2's git
  SHA plus params". It is not a circuit bug.
- **Invariant:** none of `pod2.md` directly. It concerns which circuit a verifier checks
  against, i.e. the premise of layer invariant 1 ("assuming that the verifier data set used in
  the proof only contains circuits that also fulfill this invariant").
- **Location:** `src/cache/disk.rs:85-97` (`env!("VERGEN_GIT_SHA")` is the cache directory),
  `build.rs` (`Emitter::default().add_instructions(&gitcl)?.emit()?`, no `fail_on_error()`).
- **Mechanism:**
  - With `disk_cache` (which DO enables), `rec_main_pod_circuit_data`,
    `standard_rec_main_pod_common_circuit_data` and DO's `shrunk_main_pod_circuit_data` are
    read from `~/.cache/pod2/<VERGEN_GIT_SHA>/<params hash>/`. `DEFAULT_VD_SET` and the
    wrapper's constant verifier data are derived from them.
  - vergen-gitcl 1.0.8 does not fail when git is unavailable: it sets `VERGEN_GIT_SHA` to the
    literal `VERGEN_IDEMPOTENT_OUTPUT` and prints a warning (`vergen-lib-0.1.6/src/utils.rs:24-36`).
    An environment variable `VERGEN_GIT_SHA` also overrides the value.
  - With a path dependency (`[patch] pod2 = { path = "../pod2" }`, present as a comment in DO's
    `Cargo.toml`), the SHA is the checkout's `HEAD`, so uncommitted circuit changes reuse the
    old artifacts.
- **Failure scenario:** a node is built from vendored sources (`cargo vendor` drops `.git`).
  It is later rebuilt with a pod2 that has the f05 and #577 circuit fixes. Both builds use
  `~/.cache/pod2/VERGEN_IDEMPOTENT_OUTPUT/`, so the node keeps verifying against the old
  MainPod circuit and the old `DEFAULT_VD_SET` root. It then accepts proofs that fixed nodes
  reject and rejects theirs.
- **DO:** not affected in the normal build. A cargo git dependency is a real checkout, and this
  machine's cache directory is `~/.cache/pod2/331a1145a8a5…`. It would be affected by a
  vendored or path-dependency build. Same code on `331a1145`.
- **Suggested fix:** call `.fail_on_error()` in `build.rs`, or refuse to use the disk cache
  when the SHA is the placeholder. Better: key the cache on a hash of the circuit-defining
  inputs, or store and check the artifact's `circuit_digest` against a value compiled into the
  binary.
- **Confidence:** high for the mechanism (read in vergen's source), low for it ever happening.

### Rediscovered, no new consequence found

- **known: f07.** An intro pod can add `None(args…)`. Confirmed by test
  (`intro_pod_none_statement_passes`). At the boundary nothing reads a `None` row's args: a
  `None` op-arg makes `StatementCache` take the value from the *output* statement
  (`circuits/mainpod/mod.rs:140-156`). The only consumers are templates (f07 itself).
- **known: G3.** Intro args pass through unchanged (`normalize_statement_circuit` only
  replaces the predicate hash, L1541-1557).
- **known: H5.** `circuit_digest` is a free witness. I looked for an `is_main = 1` or vd-set
  impact and found none (section 2, "What the vd hash commits to").
  - One more fact in the same class: Fiat–Shamir absorbs `circuit_digest` but not
    `constants_sigmas_cap` (`get_challenges.rs:45-50`). So for an input proof with an unpinned
    digest, the cap is not bound into the transcript.
  - This has no effect: every consumer of a vd hash (the vd set, or a template naming
    `Intro(vd)`) pins digest and cap together through `hash(digest ‖ cap)`.

## 2. Verified sound

Line numbers are HEAD. `M` = `src/backends/plonky2/circuits/mainpod/mod.rs`,
`R` = `src/backends/plonky2/recursion/circuit.rs`, `P` = the plonky2 checkout
(`…/60e3236/plonky2/src`).

### Which verifier data each input slot is verified against, and how it is bound

- Every slot `0..max_input_pods` is verified unconditionally: `R:245-253` calls
  `builder.verify_proof` with **constant** `common_data` and a **witness**
  `VerifierCircuitTarget`. pod2 has no conditional verification, no dummy-proof path and no
  selection between verifier datas. (`dummy()` at `R:626` is only used by tests.)
- The slot's `verifier_data_hash` is computed in-circuit from the same targets passed to
  `verify_proof`: `hash_n_to_hash_no_pad(circuit_digest ‖ cap)` (`R:269`, `R:593-608`). The
  input is fixed-length (4 + 16·4 elements), so the no-pad sponge is not ambiguous.
- `is_main` is public input 8 of the verified proof and `assert_bool`'d (`M:1730-1731`).
- When `is_main = 1`, the vd hash must be the value of a Merkle existence proof whose root is
  this pod's public `vds_root` (`M:1738-1750`). The proof is verified for every slot; the value
  is only tied to the vd hash under `is_main`.
- The input pod's own `vds_root` (public inputs 4..8) is connected to this pod's `vds_root`
  for **every** slot, intro pods included (`M:1755-1759`).
- A MainPod's own `is_main` output is the constant 1 (`M:2242-2243`); the EmptyPod's is the
  constant 0 (`emptypod.rs:75-76`). So a MainPod proof can't be used as an intro pod, and an
  `is_main = 1` input is always a circuit of the vd set.
- **Tests:** `is_main_needs_vd_set_membership_and_is_boolean` (fake main pod, `is_main` in
  {2, 3, p−1, (p+1)/2} with either vd hash, all rejected),
  `every_input_pod_must_use_this_pods_vds_root` (wrong root in either slot, main or intro,
  rejected even when nothing is opened from that slot).

### What the vd hash commits to; can an arbitrary circuit pass as a MainPod?

No.

- plonky2's `circuit_digest = H(constants_sigmas_cap ‖ domain_separator ‖ degree_bits)`
  (`P/plonk/circuit_builder.rs:1253-1265`, with a TODO about gate constraints). It does **not**
  commit to the gate set, selector layout, number of public inputs, `k_is`, quotient degree or
  FRI parameters, and the recursive verifier doesn't recompute it.
- This is safe because the common data is a circuit constant in every recursive verifier, and
  it is the same object everywhere:
  - `target_and_circuit_data` asserts the built MainPod has exactly the common data it verifies
    its inputs with (`R:311`);
  - MainPods of other `Params`, the EmptyPod and DO's intro pods are padded to it and assert
    equality (`R:335`, `mainpod/mod.rs:733-746`, `emptypod.rs:119-123`).
- Constant common data plus a pinned `constants_sigmas_cap` is a fully specified circuit. A vd
  hash in the vd set pins both the cap and the digest, so the verified circuit is the member.
- **Test:** `vd_hash_and_constant_common_data_pin_the_circuit`, two circuits A and B with equal
  common data and an outer circuit that mirrors one slot:
  - B is accepted, under its own hash;
  - B's proof with A's verifier data, with (A's digest, B's cap) or with (B's digest, A's cap)
    is rejected;
  - B re-proved with A's digest (H5) is accepted with a hash that equals neither A's nor B's;
  - A's proof with a changed public input is rejected.
- **H5 for `is_main = 1` and the vd-set check:** no impact. A relabelled digest gives a hash
  outside the set.

### The recursive verifier enforces the same gate constraints as the native one

This matters at the boundary because MainPod and intro proofs are only ever checked
recursively (by an outer MainPod, or by DO's wrapper).

- Recursive verifiers evaluate gates with `eval_unfiltered_circuit`; the prover uses the native
  functions.
- `eval_filtered_circuit` zips the gate's constraints with a vector of length
  `num_gate_constraints` (`P/gates/gate.rs:209`), so surplus constraints would be dropped
  silently. plonky2's `test_eval_fns` does not check counts.
- **Test:** `in_circuit_gate_constraints_equal_native_ones`. For every gate of the default
  MainPod gate set (from `common_data_for_recursion`, which `R:311` asserts equal to the final
  circuit's) at a random extension point:
  - the in-circuit evaluation equals the native one, proved in a circuit and verified;
  - both return exactly `num_constraints()` values, never more than `num_gate_constraints`;
  - a corrupted expectation fails, so the comparison is live.
- pod2's three own gates (`NNFMulGate`, `ECAddXuGate`, `ECAddHomogOffsetGate`) are included.
- The fork's own commits (`git diff 5d9da5a6 HEAD` in the plonky2 checkout) only add serde
  derives, `Clone`, the decompress fix and lint fixes. No verifier logic changed.

### Public-input layout and count

- `verify_proof` asserts `public_inputs.len() == common.num_public_inputs` at build time and
  hashes exactly those targets (`P/recursion/recursive_verifier.rs:28-33`). `pad_circuit`
  asserts every padded circuit has 9 (`R:554`).
- The MainPod registers public inputs only in `M:2240-2243`, in the order
  `sts_root(4), vds_root(4), is_main(1)`. No gadget it calls registers any (grep over `src`).
  The harness asserts `num_public_inputs == 9`.
- For a pinned circuit the 9 values are bound through its `PublicInputGate`. An attacker's
  intro circuit may leave them unbound, which gives it nothing beyond what an intro pod already
  is.

### Introduction pods: "can't add non-introduction statements to a MainPod except for the None statement"

Holds (with the known f07 and G3 caveats).

- A statement enters from an input pod only through an input statement row (`M:527-574`).
  There is no copy operation and no other path from `input_pod_table` to the statement table.
- Each row takes the slot entry `(sts_root, vd_hash, is_main)` as one unit from the table
  (`M:544`, `InputPodEntryTarget`). So root, label and flag always belong to the same slot.
- The row's statement is `normalize_statement_circuit(raw, not(is_main), vd_hash)`
  (`M:558-565`): unless the raw predicate hash equals `hash(Native(None))`, the predicate hash
  becomes `hash([4, vd_hash, 0, 0, 0])` (`M:1548-1556`, `common.rs:422-429`).
- Prefix 4 can't collide with a native (1) or custom (3) predicate encoding, so the row can't
  match `has_native_type`, a custom predicate hash, or a `Contains` reference in
  `StatementCache`.
- `not(is_main)` is a real boolean: every table entry's flag is `assert_bool`'d and the lookup
  returns a table entry.
- **Tests:** `intro_pod_statement_is_always_relabelled` (raw `Equal(1,2)`, `Intro(vd_main)`,
  blank intro: the row is always `Intro(vd_intro)(1,2)`; publishing the raw statement or
  another label is rejected) and the "demoted" case in
  `is_main_needs_vd_set_membership_and_is_boolean`.

### OpenInputStatement: "st iff proof is a witness that pod outputs st"

Holds.

- The row checks a Merkle existence proof of `(Int(st_index), hash(raw_statement))` against
  the slot's `sts_root` (`M:545-557`), depth `BASE_PARAMS.max_depth_public_statements_mt` = 10.
- `raw_statement` has its predicate hash constrained to `hash(pred)` (`common.rs:1384-1389`).
- **Slot index:** `vec_ref_small` → plonky2 `random_access` (`P/gadgets/random_access.rs:17-31`):
  - the table is padded to a power of two with its last entry;
  - the gate bit-decomposes the index;
  - a 1-entry table ignores the index.
  An out-of-range index therefore yields a real table entry or no proof.
- **Statement index:** `st_index` is an unconstrained field element used as a key. That is
  harmless: the key is hashed into the leaf, and for a main pod every leaf value is a verified
  statement hash whatever its key.
- **Same statement at several indices or rows:** possible and harmless.
- **Unused rows:** the honest prover pads with a real opening of pod 0's statement 0
  (`mainpod/mod.rs:604-618`). There is no disabled row: every row is a verified opening.
- **Tests:** `opening_is_bound_to_one_input_slot` (intro tree opened as slot 0 rejected; slot
  indices 2, 3, 4, 2^32, p−1 rejected), `opening_index_is_bound` (sparse array with indices 5
  and 700; wrong statement or wrong index rejected).

### Dummy and padding input pods

- An unused slot holds an EmptyPod proof: a real intro pod, `is_main = 0`, with one statement
  `Intro(blank)()` (`emptypod.rs:34-77`).
- The circuit has no notion of "unused". The slot is verified like any other, and anything
  opened from it is relabelled `Intro(vd_empty)`.
- So the padding path gives an attacker nothing beyond an intro pod of their own.

### This pod's public statements root

Holds: a root can't contain a statement hash that no pod in the chain verified.

- **Start:** `EMPTY`, or pod 0's root if `extend_pod0_pub_statements`. The flag is a safe
  boolean (`M:2149`) and forces `pod0.is_main == 1` (`M:1778-1792`), which in turn forces vd-set
  membership and the same `vds_root`. With no input pods the flag is asserted zero (`M:1794`).
- **Changes:** only in `verify_public_statement_insertion_circuit` (`M:1696-1713`). When
  `is_pub` (safe boolean, `M:2151-2153`), the selected transition must have `old_root` equal to
  the current root and `st_hash` equal to this row's hash.
  - Rows are the constant `None`, verified openings, or universal rows that passed
    `verify_operation_circuit`.
  - The comment at `M:1822-1826` is right: insert and update add `(key, st_hash)`; delete needs
    `(key, st_hash)` to exist in the old root and removes it.
- **DO's expected root** `Array([h]).commitment() = H_leaf(Int(0), h)`: leaf, node and
  statement hashes are domain-separated (capacity initialised to 1, 2 and 0). So it is only
  reachable with a row whose hash is `h`, or by inheriting it from a main pod (induction).
- **On the pin:** the transition circuit lacks #577's last-sibling opening. A delete can then
  leave a non-canonical tree with the same leaf set, which can't equal a canonical root. No
  effect on this invariant.
- **Tests:** `inherited_root_needs_a_main_pod` (intro root, fake main pod, selector 2 and p−1
  all rejected), `public_root_only_gets_verified_statement_hashes` (insert, update and delete
  accepted only with the hash of the row being published; non-boolean `is_pub` rejected).

### Layer invariant 1: the induction goes through

- **Final verifier (DO):** the wrapper verifies one proof against the constant default-params
  MainPod verifier data and forwards all 9 public inputs
  (`libs/payload/src/shrink.rs:84-92`). DO fixes them to
  `[Array([st.hash()]).commitment(), DEFAULT_VD_SET.root(), 1]` (`proof.rs:127-128`).
- **Step:** a MainPod proof with `vds_root = R` implies every `is_main = 1` input is a proof of
  a circuit in `R` with the same `R`. Every row is `None`, an intro-labelled statement, a
  statement from such an input (induction hypothesis), or a locally verified operation.
- **Vd set:** `DEFAULT_VD_SET` has exactly one member, the default-params MainPod
  (`basetypes.rs:57-70`), so the hypothesis "the vd set only contains circuits that fulfil
  this" is about that circuit alone. The EmptyPod is not in the set and doesn't need to be.
- **Self-reference:** the MainPod's verifier data does not depend on the vd root, which is a
  public input, so there is no circular definition.

### DO's wrapper

- Constant verifier data and constant common data; nothing is left unconstrained. The proof
  target's public inputs are both hashed into the inner verification and registered.
- `Payload::from_bytes` and `decompress` use the wrapper's own common data, which is the one
  `verify` uses.
- The wrapper is built with `standard_recursion_config` (not zk). It only reveals information
  about the MainPod proof, which is itself zero-knowledge. Not a soundness matter.

### Mixed params

- A MainPod of other `Params` has a different `constants_sigmas_cap`, hence a different vd
  hash. It is not in `DEFAULT_VD_SET` and not accepted by the wrapper's constant.
- In a custom vd set, MainPods of different `Params` can be mixed by design. All sizes that
  affect encodings are in `BASE_PARAMS`.

## 3. Not covered / open questions

- **No full recursive MainPod proof was made.** The input-pod tests run the real inner circuit
  with free targets in place of verified proofs. The step from "proof verified" to those
  targets is `R:245-271`, which I read and mirrored in the verifier-data test, but the two were
  not exercised together.
- **plonky2's FRI verifier, challenger and Merkle-cap gadgets** were only read as far as pod2
  uses them, not audited (scenario 20).
  - The "at least 100 bits" claim for `standard_recursion_config` (28 queries, rate 1/8, 16 PoW
    bits) rests on the FRI conjecture, not on a proven bound. I did not assess it.
- **The Merkle gadgets** (`verify_merkle_proof_existence_circuit`,
  `verify_merkle_state_transition_circuit`) are assumed sound here. The vd-set check, openings
  and the public root all rest on them. They belong to the merkle area.
- **Custom gates:** I checked that the in-circuit and native evaluations agree, not that the
  constraints are the right ones (EC area).
- **DO's intro circuits:**
  - `LtEqU256`: quick read only. Canonical limb decomposition, literal args, constant
    `is_main = 0`, root computed in-circuit. Nothing found.
  - `vdfpod`: not read.
- **Upgrade question for DO, not a pod2 bug:** when DO moves off `331a1145` to get the f05 and
  #577 fixes, `DEFAULT_VD_SET` changes. If old pods are kept valid by putting the old MainPod
  verifier data in the vd set, or by accepting both wrappers, every statement provable with
  the old circuit's bugs stays provable in new chains: statement encodings are shared and the
  vd set is all-or-nothing.
- **f07 / G3 / H2 consequences in txlib** (a `guard` wildcard bound to `Intro(vd)` or to
  `None`) were only reasoned about. An attacker-chosen `type` already allows a trivially true
  custom guard, so I see no extra power, but I did not test it against txlib.
