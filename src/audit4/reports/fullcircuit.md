# fullcircuit: malicious-prover tests on the real recursive MainPod circuit

**No new finding.** I ran 358 witnesses against the real `Params::default()` recursive MainPod
circuit, with real plonky2 witness generation, proving and verification: 14 honest controls
and 344 deviations. 333 deviations were rejected by a constraint or by the public inputs a
verifier rebuilds. The 11 that were accepted are 2 harmless malleability cases and 9 instances
of the known f07, G3 and H2. No run was inconclusive.

f07, G3 and H2 are confirmed on the full circuit, combined with each other and across
recursion. None of them gave a false native statement or a false statement of a custom
predicate whose templates have literal predicates. The one DO-shaped statement that is accepted
without its guard is f07 on a predicate whose wildcard predicate nothing else binds, which is
the consequence already reported.

Everything is in the worktree `/tmp/claude-1024/s/117719052484/scratchpad/audit4/wt-fullcircuit`
(not committed). The only change outside `src/audit4/` is `#[cfg(test)] mod audit4;` in
`src/lib.rs`. No visibility change to non-audit code was needed.

## How to run

```text
cd /tmp/claude-1024/s/117719052484/scratchpad/audit4/wt-fullcircuit
CARGO_TARGET_DIR=/home/user/git/pod2/target CARGO_BUILD_JOBS=6 \
  cargo test --release --features mock --lib audit4:: -- --test-threads=1 --nocapture
```

- 25 tests, all pass. The whole module takes 7 minutes (419 s) in one process and peaks at
  8.6 GB of RAM. No test is `#[ignore]`d: none takes more than about 2 minutes.
- Building the circuit takes about 40 s once per process. A real proof plus verification takes
  about 5 s. A witness rejected during witness generation takes well under a second.
- Use `--test-threads=1`. Proving is serialized anyway, and one copy of the circuit is 8 GB.
- Nothing is written to `~/.cache/pod2` (default features use the in-memory cache).
- Each attack prints one `[attack] <name> <verdict>` line.
- Every worktree builds the same test binary path in the shared target directory. So I built
  with the command above plus `--no-run`, copied the binary and ran the copy with
  `audit4:: --test-threads=1 --nocapture`. If another agent builds between your build and your
  run, rebuild.
- The log of the final run, with all 358 verdict lines, is
  `/tmp/claude-1024/s/117719052484/scratchpad/audit4/fc-bin/full2.log`. That directory is my
  scratch space (build and run scripts, the binary copy, logs), outside the worktree.

## The harness (`src/audit4/fullcircuit_harness.rs`)

- `env()` builds the real circuit once with `rec_main_pod_circuit_data(&Params::default())`
  and checks that its vd set root equals `DEFAULT_VD_SET`'s. So this is the circuit DO embeds.
- `Job` is one complete witness: the typed `MainPodVerifyInput` (assembled by a copy of
  `Prover::prove`'s logic), the two input proofs with their verifier data, the 24 open-input
  rows as raw field elements, and a list of raw overrides `(Target, F)` applied last.
- Raw overrides reach every private target. I get the targets by serializing
  `RecursiveCircuitTarget<MainPodVerifyTarget>` to JSON and reading it back into mirror
  structs with public fields.
- Every witness generator of the circuit is wrapped (`HintGen`), so values a generator would
  compute can be replaced too, for example the statement row `vec_ref_projected` materializes
  for a forward or out-of-range operand index.
- `IntroCircuit` is the attacker's own circuit: 9 free public inputs, no constraints, padded
  to the standard recursion shape. It gives arbitrary `(statements root, vd-set root,
  is_main)` and arbitrary raw statements.
- `Job::prove()` runs real `generate_partial_witness`, `prove_with_partition_witness` and
  `verify`. `accepts(proof, statements)` then verifies the proof against the public inputs a
  verifier rebuilds: `[Array([st.hash()…]).commitment(), vd-set root, 1]`.
- An attack counts as rejected only when a constraint rejects it: a copy constraint during
  witness generation, a gate constraint at verification, or public inputs that differ from the
  rebuilt ones. A panic in the harness or in an honest generator is reported as inconclusive
  and fails the test.

## 1. Findings

None new. Known issues confirmed on the full circuit, in
`src/audit4/fullcircuit_01_known_issues.rs` (4 tests, they pass while the issues are present):

| id | what proves and is accepted by the rebuilt-public-inputs verifier |
|---|---|
| known: H2 | `Lt(1,2,d.e)` and `Lt(1,2,d.e,d.e,d.e)` from `Lt(1,2)` + `Contains(d,"e",{})`; `None(d.e)` from the constant None row; `both(5,9,d.e)` from the custom statement `both(5,9)` |
| known: f07 | `wc(None,0,0)` from the constant None row, with `wc(p,a,b) = AND(p(a,b))`; `wc(None,1337,4242)` from an intro pod's raw `None(1337,4242)` |
| known: f07, DO shape | `fin(2,3,1,9)` with `fin(a,b,c,d, private: g) = AND(g(a,b,c,d) Lt(c,d))`, `g = None` and an intro pod's raw `None(2,3,1,9)`. No `allow(2,3,1,9)` holds |
| known: f07 + G3 | a MainPod publishes the injected `None(1337,4242)` and `Intro(vd)(fake["k"], 3)` (anchored-key-shaped arg); the next MainPod opens both unchanged |

The DO-shaped f07 case needs a wildcard predicate that nothing else in the predicate binds.
In txlib `guard` is also an arg of `TxInsert` / `TxMutate` / `TxDelete`, which pin it to the
object's `type` field, so the result is an object of type `hash(Predicate::None)` with a
vacuous guard. That is the consequence already written up for f07 in `src/audit2/mod.rs`
(L77-89). I found no new consequence. DO's pin `331a1145` has the same
`normalize_statement_circuit`, `make_custom_statement_circuit` and
`verify_replace_value_with_entry_circuit` logic, so all three are present there.

Two observations, not vulnerabilities:

- **Operation type tail is ignored for native ops.** `Equal(4,4)` with op type
  `[1, 2, 9, 9, 9, 9]` proves and is accepted
  (`evidence_fullcircuit_native_ops.rs::fullcircuit_native_ops_op_type_tail_is_ignored`). Only
  elements 0 and 1 are compared for a native op. The op type is private, so this is witness
  malleability only.
- **A public statement can be written with an update transition.** `Equal(1,1)` inserted at
  key 0, then `Lt(1,2)` written over it, gives a pod whose tree is `Array([Lt(1,2)])`
  (`evidence_fullcircuit_public.rs::fullcircuit_public_update_transition_is_harmless`). The code
  comment at `circuits/mainpod/mod.rs:1822-1826` says this is intended. It is harmless: the
  value written is always the hash of a verified row.

## 2. Verified sound

Paths are relative to `src/backends/plonky2/`, lines at `e1f6ddb6`. "Rejected by" names the
constraint I attribute the rejection to. I attributed it from which deviations trigger the same
failing wire and from reading the code. I did not trace wires back to builder calls.

### 2.1 Native operations

Invariant (pod2.md, native operations): each operation gives the condition for its statement,
for example "Lt a b iff (a as i64) < (b as i64)", "Sum a b c iff c = (a as i64) + (b as i64)",
"Eq a c iff (st1 = Eq a b) ^ (st2 = Eq b c)". A statement is in the table only if the
condition of its operation holds.

`evidence_fullcircuit_native_ops.rs` (5 tests). Controls: 15 true statements accepted.

| attacks | result | rejected by |
|---|---|---|
| False `Equal`, `NotEqual`, `Hash`, `Sum`, `Product`, `Max` (wrong result), on literals and on entries; false `TransitiveEq`, `LtToNotEqual` (wrong operand predicate or args) | rejected | the row's `assert_one(any(op_checks))`, `circuits/mainpod/mod.rs:830-831` |
| False `Lt`, `LtEq` (incl. signed, `i64::MAX` vs `i64::MIN`), `Max` with the wrong maximum | rejected | the range check of `assert_i64_less_if`, `circuits/common.rs:1548` |
| `Lt` on strings, on untagged raw values; `Sum` with an untagged operand | rejected | `assert_i64` tag check, `circuits/common.rs:1530` |
| `Sum(i64::MAX,1,i64::MIN)`, `Product(2^32,2^32,0)`, `Product(-1,i64::MIN,i64::MIN)` | rejected | overflow checks of Sum and Product (`mod.rs:1162`, `:1193`) |
| Op code that doesn't match the predicate (13 pairs, e.g. `NotEqual(3,3) <- EqualFromEntries`, `Equal(1,2) <- None`, `Contains <- EqualFromEntries`) | rejected | row assert, `mod.rs:831` |
| Op type outside the defined set, each with 5 aux indices: native code 1, 20 (OpenInputStatement), 21, 1006 (frontend sugar), `p-1`; prefix 0, 2, `p-1`; custom prefix with no entry or a junk batch | rejected | row assert, `mod.rs:831` |
| Anchored key with no `Contains` row; `Contains` for another key or value; operand row that is `Equal`, `Lt`, an input-region row, a padding row | rejected | `StatementCache` (`mod.rs:140-175`) via the row assert or the int checks |
| Operand index pointing forward, at the row itself, past the table (89, 127, 128, 255, `high = p-1`), each with a forged row hint | rejected | hash connect of `vec_ref_projected`, `circuits/common.rs:1800`. Row `i` only sees rows `< i` (`mod.rs:1897-1899`) |
| Operand index `low = 64`, `2^32`, `p-1` | rejected at verification | index decomposition of plonky2's `RandomAccessGate` (`random_access_long`, `circuits/common.rs:1731`) |

### 2.2 Entries and Merkle operations

Invariants (pod2.md): "Arguments to statements can be literals or references to a dictionary
entry (backed by a merkle tree)"; "contains / not contains behave equally in the merkle tree
and the corresponding Dict mapping"; "Insert, Update and Delete are deterministic operations
(defined by the Dict mapping)"; `ReplaceValueWithEntry`: the output arg is "(root, key) if
(entry = Contains root key value) ^ arg_in = value".

`evidence_fullcircuit_merkle_entries.rs` (4 tests). Controls accepted: `Contains`,
`NotContains`, `ContainerInsert`, `ContainerUpdate`, `ContainerDelete`, set membership.

| attacks | result | rejected by |
|---|---|---|
| `Contains` with another value, key or root than the proof's; `Contains` from a non-existence proof; `NotContains` from an existence proof or for another key; `Contains <- NotContainsFromEntries` | rejected | row assert `mod.rs:831`: the aux entry is the hash of `(kind, root, key, value)` (`mod.rs:274-300`, `:450-473`), the op recomputes it from the statement (`:841`, `:868`) |
| `ContainerInsert`/`Update`/`Delete` with a wrong new root, value or key; insert of an existing key with an update proof and vice versa; roots swapped; the reverse fact from a delete or insert proof; `Contains` from a transition entry and `ContainerInsert` from an existence entry | rejected | same, with `mod.rs:303-340`, `:890-978`; transition proofs are verified in `primitives/merkletree/circuit.rs:445`, op in {0,1,2} at `:458-465` |
| A false `Contains(d,a,6)` pointed at each of the 96 indices 0..=95 of the aux table (sentinel, used and padding Merkle slots, transitions, custom checks, public keys, signatures, first index past the table) | rejected | row assert. There is no "disabled" Merkle slot at HEAD: every slot is verified unconditionally (`mod.rs:450-514`), and the sentinel is the constant zero hash (`circuits/mux_table.rs:37-42`) |
| `Literal(set)` read as `set[0]` (key 0) in `EqualFromEntries` / `NotEqualFromEntries` | rejected | `key_is_nonempty`, `mod.rs:151-152` |
| `ReplaceValueWithEntry` with a `Contains` whose value differs from the arg, with a non-`Contains` row or the None row as the entry, with a zero-key `Contains` in a padding slot, with args reordered or changed | rejected | `mod.rs:1268-1307` (`is_reference`, `value_eq`, `st_ok`) |
| A `Contains(d, a, d.a)` (anchored key as value) used as an entry | rejected | `ref_is_value`, `mod.rs:144-152` |

The known key-0 encoding issue is closed for `ReplaceValueWithEntry` too: the output arg
must not be a value (`key_is_nonempty` uses the output statement's arg), so a zero-key
reference can't be written.

### 2.3 Custom predicates

Invariant (pod2.md, "Custom Predicates"): "A statement from a custom predicate can only be
created by having all (conjunction) or at least one (disjunction) statement(s) that match the
predicates."

`evidence_fullcircuit_custom.rs` (2 tests), predicates `both`, `either`, `hid` (private
wildcard), `outer` (uses `both`), `wc` (wildcard predicate). Controls accepted.

| attacks | result | rejected by |
|---|---|---|
| AND with one template unsatisfied: by another statement, by the constant None row, by an input-region padding row; OR with none satisfied | rejected | `assert_one(is_op_args_ok)`, `mod.rs:1535` (asserted for every verification entry, used or not) |
| Private wildcard taking two values (`hid(15)` from `Lt(15,20)` and `Lt(7,10)`) | rejected | `mod.rs:1535` |
| Statement args differ from the wildcards, swapped, one extra, one dropped; statement names another predicate of the batch than the one verified | rejected | row assert `mod.rs:831`: `verify_custom_circuit` (`:980`) compares the hash of (statement hash, op type, operand hashes) with the entry's (`:359`, `:626-633`) |
| Entry tampered: AND flag forced to OR, `args_len` forced to 1, a template replaced by `None()` | rejected | the entry must hash to a row of the predicate table, `mod.rs:619-624` |
| The table entry of `either` relabelled with the index of `both`; the attacker's predicate body with the real batch id forced into its table entry | rejected | predicate-in-batch Merkle proof: existence forced, key = index, root = id (`circuits/common.rs:698-722`) |
| Operand that is a later row, with the row hint forged (one false, one valid there) | rejected | `circuits/common.rs:1800` |
| `outer(5,9)` fed the H2-padded `both(5,9,d.e)` | rejected | `mod.rs:1535`: templates compare all 5 arg slots |

### 2.4 Public statements

Invariant: pod2.md has no sentence for this. It is the premise of the brief's DO verification
model: the statements a verifier is told are public are statements the pod proved.

`evidence_fullcircuit_public.rs` (3 tests).

| attacks | result | rejected by |
|---|---|---|
| A verified row, a padding row, an input-region row published with the hash of `Lt(9,1)` | rejected | `st_hash` equality, `mod.rs:1707-1711` |
| Insertion into a tree that already holds `Lt(9,1)` | rejected | `old_root` equals the running root, which starts empty, `mod.rs:1706`, `:1775-1792` |
| `is_pub = 2` | rejected | `add_virtual_bool_target_safe`, `mod.rs:2151` |
| Two public rows with swapped transitions; a second row reusing the first transition; a second row pointing at unused transitions 1, 5, 23 and at 24, 30, 31 (past the 24) | rejected | `mod.rs:1706-1711` |
| An extra valid transition inserting `Lt(9,1)` that no row picks | valid proof, other public inputs | a transition only moves the root when a flagged row picks it (`mod.rs:1712`) |
| Honest two-statement pod, verifier told a prefix, a suffix, nothing, the other order, one more statement, another statement | not accepted | public input mismatch |

### 2.5 Recursion and intro pods

Invariant (pod2.md, "Introduction pods"): "An introduction pod can't add non-introduction
statements to a MainPod except for the None statement." From the brief's model, not from
pod2.md: an input flagged as a MainPod must have its verifier data in the vd set, and every
pod of a chain uses the same vd set.

`evidence_fullcircuit_recursion.rs` (3 tests). Controls accepted: B opens both statements of
honest A; C opens from B in slot 1 (three pods deep); D inherits A's statements
(`extend_pod0_pub_statements`) and adds one; E opens an intro pod's raw `Lt(9,1)` and gets
`Intro(vd)(9,1)`; G opens E's statements unchanged. E's and G's proofs are not accepted for
`Lt(9,1)`.

| attacks | result | rejected by |
|---|---|---|
| A's statement opened at another index, with other content, with one arg changed | rejected | Merkle existence proof against the input's statements root, `mod.rs:545-557` |
| A's statement (slot 1) opened as if from slot 0; an intro pod's `Lt(9,1)` opened as if from the MainPod's slot | rejected | same: the root comes from the indexed slot (`mod.rs:544`) |
| Attacker circuit with `is_main = 1` | rejected | vd membership, `mod.rs:1738-1750` |
| Attacker circuit with `is_main = 2`, `p-1` | rejected | `assert_bool(is_main)`, `mod.rs:1731` |
| Intro pod's `Lt(9,1)` published with the hash of the native `Lt(9,1)` | rejected | relabelling `mod.rs:1541-1556`, then `:1707-1711` |
| Intro pod with another vd-set root | rejected | `connect_hashes(vds_root, …)`, `mod.rs:1759` |
| `extend_pod0` with an intro pod whose tree holds `Lt(9,1)`; `extend_pod0 = 2` | rejected | `mod.rs:1780-1785`; safe bool `:2149` |
| Slot holding A's proof with the attacker circuit's verifier data | rejected | the in-circuit plonky2 verifier |
| `Lt(9,1)` in a MainPod proven under the attacker's vd set (which contains the attacker's circuit) | valid proof, other public inputs | the vd-set root is public input 4..8 |
| That pod as an input of a MainPod of the real vd set | rejected | `mod.rs:1759` |
| Injected `Intro(vd)(args)` / `None(args)` rows as operands: `TransitiveEq`, `LtToNotEqual`, as the entry of `LtFromEntries` / `EqualFromEntries` (`Contains`-shaped args), `ReplaceValueWithEntry` claiming another predicate, `LtFromEntries` with `None(5,3)` rows, `Lt(5,3) <- None` | rejected | predicate checks of each op (`mod.rs:1319-1320`, `:1369`, `:143`, `:1302`), row assert |
| Injected rows as operands of `both` (literal templates) and of `wc` with the wildcard bound to `Lt`; `wc(Lt,5,3)` claimed while the entry binds `None` | rejected | `mod.rs:1535`; row assert |

What an attacker-written intro pod can put in a MainPod's table, exactly: for each open-input
row, a statement `Intro(vd_hash of its circuit)(any 5 args, any shape)`, or
`None(any 5 args)`. Nothing else: the predicate is replaced unless the raw predicate is None
(`mod.rs:1541-1556`), and `is_main` can't be 1 without vd membership. What later rows can do
with them: publish them, pad them with `ReplaceValueWithEntry` (H2), and satisfy a
wildcard-predicate template whose predicate wildcard is bound to `None` or to
`Intro(vd_hash)` (f07 for `None`; `Intro` is by design). No native operation and no template
with a literal predicate accepts them. A MainPod's own `is_main` public input is the constant
1 (`mod.rs:2242`).

### 2.6 DO's shape

`evidence_fullcircuit_do_shape.rs` (2 tests): one public statement `fin(a,b,c,d)` with
`allow(a,b,c,d) = AND(Equal(a,b) Lt(c,d))` and
`fin(a,b,c,d, private: g) = AND(g(a,b,c,d) Lt(c,d))`.

- The honest proof for `fin(1,1,3,4)` is accepted for that statement and for none of:
  `fin(1,1,3,5)`, `fin(2,2,3,4)`, `fin(1,1,4,3)`, `fin(0,0,0,0)`, `allow(1,1,3,4)`, the same
  with a fifth arg, the statement twice.
- Rejected: the row published with the hash of `fin(2,3,9,1)`; `fin(1,2,3,4)`,
  `fin(1,1,4,3)`, `fin(1,1,3,9)` on the operands of `fin(1,1,3,4)` (wildcards equal to the
  statement's args or to the operands' args); `g = Lt` with `fin(3,4,0,0)` (the arity gap of
  f07 alone: the second template `Lt(0,0)` fails) and with `fin(3,4,1,9)`; the attacker's
  predicate body with the real batch id forced into its table entry.
- Valid proof but other public inputs: `fin(1,1,3,4,d.e)` (H2) when the verifier is told
  `fin(1,1,3,4)`; two public statements when the verifier is told one; the attacker's own
  `fin(2,3,9,1)` from another batch (same name, arity and index) when the verifier is told the
  real one.

So `Array([st.hash()]).commitment()` as a verifier rebuilds it matches only when exactly that
statement (that batch id and index, those four literal args, alone in the tree) is a verified
row. The remaining way to a `fin` statement without `allow` is f07 (section 1).

## 3. Not covered, open questions

- **Wire attribution.** The "rejected by" columns are my attribution, not a trace.
- **Indices past the last random-access chunk.** An aux index of 96 or more, a
  `pub_insert_idx` of 32 or more, an input-pod index of 2 or more: the honest plonky2
  generator panics, and I did not override the gate's own wires, so the harness reports these
  as inconclusive and I left them out. By reading, `RandomAccessGate` constrains the index to
  its bit decomposition. The same gate was exercised conclusively for operand indices
  (`low = 64`, `2^32`, `p-1`: invalid proof).
- **`SignedBy` and `PublicKeyOf`** were only targets of the "every aux row" test. I did not
  attack the signature or key derivation themselves (H3 and H6 are in that area).
- **Merkle proof internals** (depth limits, node/leaf separation, H4) are another area's. I
  used the proofs as black boxes and only varied what the statements claim about them.
- **Other `Params`** and vd sets with several entries were not tested. The harness is fixed to
  `Params::default()` and `DEFAULT_VD_SET`, which is DO's configuration.
- **The frontend and native verification** are not in scope here. The harness bypasses them.
- **f07 + G3 in the real txlib** was not re-derived on the real module. I relied on the
  earlier analysis that `guard` is bound by `TxInsert` / `TxMutate` / `TxDelete`, and on my
  model predicate `fin`, where the wildcard is deliberately unbound.
- Public tree keys are unconstrained (acknowledged at `mod.rs:1824-1825`), so a MainPod can
  publish a tree that is not `Array([…])`. A verifier that rebuilds the array rejects it. A
  consumer that only checks membership by key would accept verified statements at odd keys. I
  did not look for such a consumer.
