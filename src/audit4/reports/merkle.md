# Area `merkle`: Merkle trees as dictionaries

Audited at `HEAD` `e1f6ddb6`, worktree
`/tmp/claude-1024/s/117719052484/scratchpad/audit4/wt-merkle`. Every finding was also checked
against DO's pin `331a1145`.

**Result: no soundness break in the circuit.** No witness makes the Merkle gadgets or the MainPod
container operations accept a false `Contains`, `NotContains`, `ContainerInsert`,
`ContainerUpdate` or `ContainerDelete`. Lookups and transitions are deterministic for every root,
including roots the prover picks freely. Two Low findings and one Info:

| id | Severity | DO affected | Title |
|----|----------|-------------|-------|
| merkle-1 | Low (native only) | no | Native `verify_nonexistence` walks the other leaf's path: `NotContains` verifies natively for a key that is present |
| merkle-2 | Low | no exploit found | A Dict has many provable roots: the circuit accepts non-canonical trees for prover-chosen roots; such containers can be frozen for inserts/deletes |
| merkle-3 | Info | no | Native existence verifier hashes trailing `EMPTY` siblings, the circuit skips them |

Files (all under `src/audit4/` in the worktree):

- `merkle_01_native_nonexistence_wrong_path.rs` (3 tests)
- `merkle_02_noncanonical_roots.rs` (3 tests)
- `evidence_merkle_gadget_matrix.rs` (2 tests)
- `evidence_merkle_native_vs_circuit.rs` (2 tests, the second one documents merkle-3)
- `evidence_merkle_op_binding.rs` (1 test)
- `merkle_common.rs` (raw-witness circuit harnesses, tree model; 2 self-tests)
- `mod.rs`

Non-audit changes:
- `src/lib.rs`: `#[cfg(test)] mod audit4;`
- `src/backends/plonky2/circuits/mainpod/tests.rs`: the `Aux` fields `merkle_proofs` and
  `merkle_transition_proofs` are now `pub(crate)` (needed by `evidence_merkle_op_binding`).

Run everything (13 tests, about 3 minutes, the two matrix tests dominate):

```
cd /tmp/claude-1024/s/117719052484/scratchpad/audit4/wt-merkle
CARGO_TARGET_DIR=/home/user/git/pod2/target CARGO_BUILD_JOBS=6 \
  cargo test --release --features mock --lib audit4:: -- --test-threads=2
```

Last run: `13 passed; 0 failed`.

Build note for the coordinator: all worktrees produce the same test-binary path in the shared
target directory (`.../build/pod2/a569d1a8fc61d1a9/out/pod2-a569d1a8fc61d1a9`), so another
agent's build can replace the binary between your build and your run. I ran my final results
from a copy (`audit4/merkle-bin/pod2-test`, with `LD_LIBRARY_PATH` pointing at the `scip-sys`
output directory).

---

## 1. Findings

### merkle-1: native `verify_nonexistence` walks the other leaf's path (Low, native only)

- **Invariant broken (pod2.md):** "NotContains root key proof iif proof is a witness that
  mt(root).get(key) = None"; "contains / not contains behave equally in the merkle tree and the
  corresponding Dict mapping".
- **Location:** `src/backends/plonky2/primitives/merkletree/mod.rs:374-389`
  (`verify_nonexistence`), reached from `src/middleware/operation.rs:555-560`
  (`Operation::check`, `NotContainsFromEntries`) and from `src/middleware/containers.rs:548`,
  `:680`, `:762` (`Container` / `Dictionary` / `Set::verify_nonexistence`).
- **Mechanism:** for a case-ii proof (the terminal on the key's path is a leaf with another
  key), the code does

  ```
  let k = proof.other_leaf.map(|(k, _)| k).unwrap_or(*key);
  let h = proof.compute_root_from_leaf(&k, v)?;   // path = keypath(k): the OTHER key's path
  ```

  so it only checks that some other leaf exists somewhere in the tree, never that it sits on
  the queried key's path.
- **Concrete case:** tree `{k1: 100, k2: 200}` with `k1 = [0,7,0,0]` (path bit 0 = 0) and
  `k2 = [1,8,0,0]` (bit 0 = 1). Take `k2`'s existence proof (`siblings = [H1(k1,100)]`) and
  present it as `MerkleProof { existence: false, siblings, other_leaf: Some((k2, 200)) }` for
  key `k1`. `verify_nonexistence(root, proof, k1)` returns `Ok`, although `get(k1) = 100`.
- **Which side is wrong:** the native checker. The circuit uses the queried key's path for all
  three terminal cases (`circuit.rs:120`), and rejects this witness. A real verifier relies on
  the circuit, so real MainPods aren't affected. Affected: `MockMainPod` (the PoC builds a mock
  pod with public statement `NotContains(set, member)` that passes `verify()`), tests written
  against the mock backend, and any application that checks a non-membership proof natively
  through the container API.
- **Not affected:** the native state-transition verifier also calls `verify_nonexistence`
  (`mod.rs:457`), but its divergence-level and expected-siblings checks force the other leaf to
  share the key's path prefix. The property test below found no false transition accepted
  natively.
- **PoC:** `src/audit4/merkle_01_native_nonexistence_wrong_path.rs`

  ```
  CARGO_TARGET_DIR=/home/user/git/pod2/target CARGO_BUILD_JOBS=6 \
    cargo test --release --features mock --lib audit4::merkle_01 -- --test-threads=2
  ```

  Result: 3 passed (`poc_native_nonexistence_accepts_present_key`,
  `poc_native_set_nonmembership_of_a_member`, `poc_mock_pod_proves_nonmembership_of_a_member`).
  The first one also shows the circuit (depth 32, full prove + verify) rejecting the forged
  witness and accepting the honest ones.
- **DO:** not affected. DO verifies only the wrapped MainPod proof; its native code calls
  `Array::verify` (existence, `libs/driver/src/creation_proof.rs:146`) and never
  `verify_nonexistence`. `331a1145` has the same code.
- **Suggested fix:** take the path from the queried key and only the terminal hash from the
  other leaf:
  `proof.compute_root_from_node(&kv_hash(&other_k, Some(other_v)), keypath(*key))`.
- **Confidence:** high (passing PoC, three entry points).

### merkle-2: a Dict has many provable roots (Low)

- **Invariant broken (pod2.md, "Merkle trees"):** "there's a one to one mapping between a Dict:
  Value → Value and a merkle tree identified by a root"; "Any Dict: Value → Value has a single
  merkle tree representation".
- **Location:** `src/backends/plonky2/primitives/merkletree/circuit.rs:59-133`
  (`verify_merkle_proof_circuit`) and `:210-235` (`verify_merkle_proof_existence_circuit`). They
  check that a terminal hashes up to the root along the queried key's path, and nothing about
  the shape of the rest of the tree. In case ii (`:94-98`) the other leaf must have a different
  key, but its own path needn't lead to where it was found. Canonical shape is enforced only by
  transitions (`:445-593`), and a prover-chosen root never has to come from one.
- **Mechanism:** park a leaf where its key's path doesn't lead. It is never returned by a
  lookup, but it is a valid "other leaf" terminal for every key whose path does lead there.
  With `k1 = [0,1,0,0]`, blocker `kb = [0,2,0,0]` (both paths go left), `kr = [1,3,0,0]` (path
  goes right):

  ```
  R1 = H1(k1, v1)                      canonical root of {k1: v1}
  R2 = H2(H1(k1, v1), H1(kb, vb))      blocker parked on the right branch
  R3 = H2(H1(kr, vr), H1(kb, vb))      both leaves on the wrong branch
  ```

  - `R1 != R2`, yet both answer every query alike: `Contains(R, k1, v1)` is provable, and
    `NotContains(R, q)` is provable for every other key `q`, `kb` included.
  - `R3 != EMPTY`, yet `NotContains(R3, q)` is provable for every key: a non-empty root of the
    empty Dict.
  - The roots differ in what can happen next:

    | root | Dict | insert a key on the right branch | delete `k1` |
    |------|------|----------------------------------|-------------|
    | `R1` | `{k1: v1}` | provable | provable |
    | `R2` | `{k1: v1}` | no witness, although `NotContains(R2, q)` holds | no witness, although `Contains(R2, k1, v1)` holds |
    | `R3` | `{}` | no witness for any key | – |

- **What does not break:** lookups and transitions stay sound and deterministic for every root.
  With `get(root, key)` defined as "the walk along the key's path ends in a leaf with that key",
  every accepted claim and transition is true (see the evidence below). So this never yields a
  false `Contains`/`NotContains`/transition; it only breaks uniqueness of the root and what
  follows from it ("equal Dicts have equal roots", "an absent key can be inserted", "a present
  key can be deleted", "a non-empty root has an entry").
- **Impact:** a prover can mint, at no cost, a container that passes every
  `Contains`/`NotContains` check a counterparty makes but is frozen for inserts in whole key
  ranges or holds an entry that can never be deleted. Predicates that compare prover-chosen
  roots to decide whether two containers are the same get "sufficient but not necessary".
- **PoC:** `src/audit4/merkle_02_noncanonical_roots.rs`

  ```
  CARGO_TARGET_DIR=/home/user/git/pod2/target CARGO_BUILD_JOBS=6 \
    cargo test --release --features mock --lib audit4::merkle_02 -- --test-threads=2
  ```

  Result: 3 passed (`poc_one_dict_two_roots`, `poc_nonempty_root_of_the_empty_dict`,
  `poc_frozen_inserts_and_undeletable_entry`). The claims are fully proved and verified at
  depth 32. "No witness" is shown over a family of about 20k candidate witnesses per transition
  (both terminal cases, every divergence level, sibling substitutions), with canonical
  controls that are accepted.
- **DO:** I found no exploit. Every container txlib reasons about is either rebuilt natively by
  the verifier (`Set(nullifiers)`, `Set(created)`, the state header) or derived in-circuit from
  literals (`{}`, the `before_tx` schema) through transitions, which keep trees canonical on
  HEAD. Objects (`new`, `old`, `initial`) are prover-chosen Dict roots: a class whose action
  predicates only inspect fields with `Contains` admits non-canonical objects, which could then
  be handed to someone who can't insert or delete a field. I didn't audit the SDK-generated
  class predicates for that. `331a1145` behaves the same, and there a delete can also produce a
  non-canonical root from a canonical one (known: G2).
- **Suggested fix:** document that root → Dict is a function but not injective for
  prover-chosen roots (canonical only for roots reached from a literal through transitions).
  Optionally, in case ii require the other key's path to agree with the queried key's path down
  to the terminal depth (about `max_depth` extra constraints): misplaced leaves then stop being
  usable terminals, so `R2`/`R3` lose their `NotContains` proofs.
- **Confidence:** high for the behaviour (passing PoC); the severity depends on applications.

### merkle-3: trailing `EMPTY` siblings, native vs circuit (Info)

- **Location:** `merkletree/mod.rs:973-988` (`compute_root_from_node` hashes every sibling given)
  vs `circuit.rs:291-311` (the terminal sits right below the deepest non-empty sibling).
- **Effect:** natively, `Contains(H2(leaf, EMPTY), k, v)` verifies with `siblings = [EMPTY]`,
  and even `H2(H2(EMPTY, EMPTY), EMPTY)` verifies as an empty-terminal root; the circuit has no
  witness for either. Conversely the circuit accepts a true claim padded with empty siblings,
  which the native verifier rejects. No false statement on either side; natively it is one more
  source of non-canonical roots.
- **PoC / evidence:** `evidence_merkle_native_vs_circuit.rs`,
  `native_and_circuit_disagree_on_trailing_empty_siblings` (passes).
- **DO:** not affected. Same at `331a1145`.
- **Suggested fix:** make the native verifier reject a proof whose last sibling is `EMPTY`.

### Notes (no finding)

- `mainpod/mod.rs:475` says the small transition slots are "only update", but the gadget there
  accepts any op. An insert proved in a small slot yields a valid insert row; a delete yields a
  row no operation can match. Harmless.
- `mainpod/mod.rs:1822-1827`: the public-statements tree accepts update and delete transitions
  as well as inserts, and doesn't check the key. As the comment there says, this is sound: every
  transition's `op_value` is tied to a verified statement hash, so a leaf of a MainPod's
  statements tree is always a verified statement.
- H4 (known): I confirm it is liveness only. The matrix includes two keys with identical
  32-bit paths; no insert of the second one is accepted, and nothing false is.

---

## 2. Verified sound

Method: I read every constraint, then tested the conclusions three ways (details under
"Evidence"). `path:line` is HEAD.

### Contains / NotContains ("mt::get is deterministic")

- The terminal of a key's walk is unique for any root. `compute_root_from_leaf`
  (`circuit.rs:277-333`) hashes `H2` at levels `0..=deepest non-empty sibling` and nothing
  below. Leaf `H1` (capacity flag 1), intermediate `H2` (flag 2) and `EMPTY` (constant zero)
  are domain-separated (`:365-419`), so the node at each level of the path is exactly one of
  the three, and the depth of the terminal is forced.
- The path comes from the queried key in all cases (`:120`, `:221`). `keypath_target`
  (`:339-361`) splits element 0 into 64 constrained bits and rejects the second decomposition
  `x + p` (`:358`: high word `0xffffffff` forces low word 0). The native `keypath` reads the
  same bits.
- `existence` and `case_ii` are safe bools and not both set (`:84-86`); the leaf is
  `H1(key, value)` for existence, `EMPTY` for case i, `H1(other_key, other_value)` for case ii
  (`:101-118`); case ii requires `other_key != key` on all 4 elements (`:96-98`).
- Hence `Contains(R,k,v)` excludes `NotContains(R,k)` and `Contains(R,k,v')`, for canonical and
  non-canonical roots, and for the depth-8 and depth-32 gadgets together (both use prefixes of
  the same bits).
- Other hashes in pod2 use capacity 0; reaching a capacity of `(1,1,1,1)` or `(2,2,2,2)` after
  a first block would need a 256-bit partial preimage, so no multi-block input "parses" as a
  Merkle node.

### ContainerInsert / Update / Delete ("deterministic", new root = old Dict with one change)

`verify_merkle_state_transition_circuit` (`circuit.rs:445-593`):

- `op ∈ {0,1,2}` (`:465`); the op-proof is an existence proof iff update (`:497`), on the old
  root (new root for delete) and for `op_key` (`:505-516`); `(op_key, op_value)` is proved to
  exist in the new root (old root for delete) (`:478-491`).
- Old and new siblings are equal at every level except, for a different-key terminal, the
  divergence level, where the old one is `EMPTY` and the new one is the old leaf's hash
  (`:552-558`). The divergence level must be the deepest non-empty new sibling (`:569`), the two
  key paths must agree above it and differ at it (`:561-562`), and it exists iff case ii
  (`:570-573`). So the moved leaf lands on its own path and the level is not a free choice.
- Update: case ii is impossible with existence, so all siblings are preserved.
- Delete is the mirror image, plus `:578-590`: if the slot stays empty and the leaf wasn't at
  the root, the last sibling must open as an `H2` node, so a sibling leaf has to move up (the
  #577 class). A sibling can't be both a leaf and an intermediate node, so exactly one of the
  two cases applies: the new root is unique at every depth, including the two-leaf case and
  the last-leaf case (new root `EMPTY`).
- Insert has no analogous freedom: the terminal of the key's walk in the old root is unique,
  and each terminal kind determines the new siblings.
- From a canonical old root every op yields the canonical new root; from any old root the
  abstract Dict changes at `op_key` only.

### How the MainPod selects proofs (`mainpod/mod.rs`)

- Every slot is verified unconditionally (`:442-519`); there is no enable flag. Unused slots
  hold a valid padding proof (`Contains(H1(0,0), 0, 0)` / a no-op update), which are true
  claims.
- Each slot contributes `H(kind, claim…)` to the aux table, with distinct kinds for Contains,
  NotContains, transition (with `op` hashed in) and delete (`:255-333`). A claim slot picks
  Contains vs NotContains by its `existence` bit (`:461-470`); a non-existence slot's unused
  `value` isn't hashed.
- An operation looks up one row and compares it with the hash recomputed from its own op code
  and the statement's resolved args (`:841-978`); the output statement must have the matching
  predicate and exactly those args (`output_statement_ok`). Row 0 is a zero sentinel. An
  out-of-range index still selects a real row (plonky2 `random_access` pads with the last
  element).
- So a proof justifies only its own statement kind with its exact
  `(root, key, value[, new_root])`.

### Other users of the gadgets (read only)

- `OpenInputStatement` (`:550-557`), vd-set membership (`:1738`) and custom-predicate batch
  membership (`circuits/common.rs:698-722`) are plain existence proofs with the key built from a
  free index. They inherit lookup determinism: one value per `(root, key)`.

### Container aliases

- `src/frontend/mod.rs:325-417` (`lower_op`) lowers Set ops with key = value, and Dict/Array ops with the key
  as given, as pod2.md states. In the circuit they are plain container ops on raw values.
- Raw keys: String = Poseidon hash (`basetypes.rs:288-305`), Int = `[lo, hi, 0, p-1]`
  (`basetypes.rs:110-116`), container = root. A String key equal to an Int key would need a
  hash preimage. `Dict{"a": "a"} = Set{"a"}` and `Array[x] = {Int(0): x}` are aliases by design;
  in txlib no root is read through two different container kinds.

### Evidence

- `evidence_merkle_gadget_matrix` (depth 3; canonical and non-canonical trees: misplaced
  leaves, leaf next to `EMPTY`, `H2(EMPTY, EMPTY)`, opaque subtrees, leaf roots, two keys with
  identical paths; 158 trees by default). Ground truth is an abstract dictionary model.
  - Claims: 610,990 witnesses tried, 934 accepted, all true; something is accepted for a
    `(tree, key)` exactly when the terminal is openable.
  - Transitions: 2,106,544 witnesses tried, 3,259 accepted. Each one has the right
    precondition, changes the dictionary at `op_key` only, gives one new root per
    `(old root, op, key, value)`, and gives the canonical root when the old tree is canonical
    (2,584 such checks).
  - Acceptance is decided by plonky2 witness generation over the prover's inputs. That is
    exact for these gadgets: every assertion is a copy constraint, and every gate output is a
    function of its inputs (the one gate with two valid outputs, the 64-bit split, is closed by
    the canonical check at `circuit.rs:358`). 158 witnesses were cross-checked with the full
    prover.
  - A larger sweep (`MERKLE_EVIDENCE_TREES=120`, 258 trees) passed too: 1,074,694 claims
    (1,465 accepted) and 2,979,240 transitions (4,673 accepted).
- `evidence_merkle_native_vs_circuit` (depth 32, random Int / hash-like / shared-prefix keys,
  random op sequences, `HashMap` ground truth). Last default run: 254,428 mutated claims,
  12,496 accepted by the circuit, all true; 1,294 false ones accepted natively, all of the
  merkle-1 class. 139 honest ops, 9,057 mutated transitions, 2,155 accepted by the circuit, all
  true; none false accepted natively. The counts move a little between runs because the test
  walks `HashMap`s. A 40-round run (904,404 claims, 35,471 transition mutations) gave the same
  picture.
- `evidence_merkle_op_binding`: one aux table with an existence proof, a non-existence proof,
  an insert, an update and a delete; 27 statements × 6 rows, plus 4 op-code mismatches, through
  `verify_operation_circuit` (166 full proofs). Each statement is accepted only with its own row
  and exact args.

---

## 3. Not covered / open questions

- No full recursive MainPod was proved; the MainPod wiring was tested at the operation level
  (`verify_operation_circuit` plus the aux table) and otherwise by reading.
- `vec_ref` / `random_access_long` / `MuxTableTarget` were only read, not tested adversarially
  (they belong to the table area).
- The matrix prefilters transition candidates: only op-proofs that the claim gadget accepts and
  sibling arrays that differ from them in one slot. Multi-slot differences rely on the
  reasoning that each level is constrained independently.
- Native code outside the verifiers: the tree DB (`merkletree/db.rs`), iteration, and container
  JSON (de)serialization were not audited (DO doesn't run them on untrusted bytes).
- SDK-generated class predicates were not checked for whether they admit non-canonical object
  roots (the condition under which merkle-2 would matter in DO).
- plonky2 gate soundness (Poseidon, BaseSum, RandomAccess) is assumed.
