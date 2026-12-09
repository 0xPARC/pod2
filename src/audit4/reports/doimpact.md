# doimpact: which pod2 guarantees txlib relies on, and which known gaps at the pin touch them

Area `doimpact`, fourth pass. Worktree `/tmp/claude-1024/s/117719052484/scratchpad/audit4/wt-doexploit`
(pod2 `e1f6ddb6`); pin read from `/tmp/claude-1024/s/117719052484/scratchpad/audit4/wt-pin` (`331a1145`).
DO sources read at `d653e02`.

## Summary

All five txlib-level properties hold at the pinned pod2 rev. None of the known gaps (f05, f07,
missing #577, G3, H2, H4, H5) breaks one. I agree with the earlier "low impact for DO"
conclusions, but two of the earlier justifications are wrong and one protection turns out to be
accidental:

- **`tx_final` is not malleable at the pin** (audit2 G2 said it is). It stays unique only
  because `TxFinalBindings` opens `tx_final["created"]` and the `created` leaf happens to be the
  Merkle sibling of the `inputs` leaf. That depends on the hashes of the five tx-dict key names.
- **audit3 H2's reason for "DO not affected" is wrong for three of the four guard dispatch
  sites**: their scope arguments are anchored keys, not wildcard literals. The sites are safe
  for other reasons (below).
- G2's "membership is unaffected" by the pre-#577 delete is not exact: in the non-canonical
  root the deleted leaf's sibling key can no longer be opened at all.

What was run and what was only read:

- Run: the template dump, the tx-dict shape check with the Merkle existence gadget (that gadget
  is identical on the pin and HEAD), and an insert from a non-canonical root on HEAD.
- Read only: that the pin's state-transition circuit accepts the non-canonical delete. I did
  not build or run the pin.
- Everything else is reasoning from the circuit code. The MainPod circuit differs between the
  pin and HEAD only in the f05 range checks and the #577 delete opening
  (`git diff 331a1145 HEAD -- src/backends/plonky2/circuits src/backends/plonky2/primitives/merkletree/circuit.rs`),
  and the compiler only in a duplicate-name check, so the compiled batches are the same on both.

Evidence file: `src/audit4/evidence_doimpact_txlib_templates.rs` (wired through
`src/audit4/mod.rs` and `#[cfg(test)] mod audit4;` in `src/lib.rs`; no non-audit source changed).

```
cd /tmp/claude-1024/s/117719052484/scratchpad/audit4/wt-doexploit
CARGO_TARGET_DIR=/home/user/git/pod2/target CARGO_BUILD_JOBS=6 \
  cargo test --release --features mock --lib doimpact_ -- --test-threads=2 --nocapture
```

Result: 3 passed.

## 1. Findings

No new soundness finding. Three Info items; the first two correct earlier passes.

### doimpact-1 (Info): `tx_final` is unique at the pin, but only because of `Contains(tx_final, "created", created)`

- **Invariant involved:** "Insert, Update and Delete are deterministic operations" and "Any
  Dict: Value → Value has a single merkle tree representation" (known gap at the pin: missing
  #577).
- **Location:** `txlib.podlang` `TxFinalBindings` (`DictDelete(after_tx, "inputs", tx_final)`);
  pin `src/backends/plonky2/primitives/merkletree/circuit.rs`
  `verify_merkle_state_transition_circuit`; HEAD `circuit.rs:277` (`compute_root_from_leaf`),
  `:583-590` (the #577 check).
- **Mechanism.** By reading the pin's circuit: a delete has at most two accepted results. Case
  ii moves the sibling leaf up (canonical). Case i keeps all siblings and leaves an empty node,
  which is canonical only when the last sibling is an intermediate node; when it is a leaf, the
  result is a second, non-canonical root. `compute_root_from_leaf` places a leaf directly below
  its deepest non-empty sibling, so in that second root the sibling leaf sits next to an empty
  node and no existence or non-existence proof for its key can be formed.
- **For the tx dict:** the key paths (first 8 bits) are `inputs 01111111`, `created 01111000`,
  `nullifiers 00101000`, `chain_start 10101111`, `chain_end 10100001`. The `inputs` leaf is at
  depth 6 and its last sibling is the `created` leaf. The test shows the existence gadget
  accepts `nullifiers`, `chain_start` and `chain_end` under the non-canonical root and rejects
  `created`. `TxFinalBindings` needs `Contains(tx_final, "created", created)`, so only the
  canonical `tx_final` satisfies it.
- **PoC:** `doimpact_tx_final_delete_shape` (command above), passes.
- **DO impact:** none today. It is fragile: renaming a tx-dict key, adding a key, or dropping
  the `created` opening can make `tx_final` two-valued at the pin without any test failing
  (other than this one). Even then `nullifiers` and `created` would still be the true values,
  so the effect would be limited to `tx_final` as an identifier (dobjd records, synchronizer
  status).
- **Fix:** bump pod2 past #577. Until then keep the shape test as a regression guard.
- **Confidence:** high for the shape and the gadget result; medium-high for "the pin accepts
  exactly these two results" (read, not run).

### doimpact-2 (Info): audit3 H2's "not affected" rationale does not cover three dispatch sites

- **Invariant involved:** `ReplaceValueWithEntry`: "args_out = for each (arg_in, entry) in
  zip([args_in], [entries])" (H2), and f07.
- **Location:** `txlib.podlang` `ReplayInsert`, `ReplayMutate`, `ReplayDelete`; HEAD
  `src/backends/plonky2/circuits/mainpod/mod.rs:1268` (`verify_replace_value_with_entry_circuit`),
  `:1430` (`make_predicate_from_template_circuit`).
- **Mechanism.** H2 states txlib's guard template "has 4 wildcard-literal args, which never
  equal a `Key(R, K)`". As compiled, that is true only for `ReplayActionInsert`. The other
  three are `?guard(obj, state_header, before_tx["chain_start"], before_tx["chain_end"])`. With
  H2 and f07 together, a 2-arg statement `P(obj, state_header)` of any predicate `P` could be
  padded into that shape if `before_tx.chain_start` and `before_tx.chain_end` were raw zero.
- **Why it is still harmless:**
  1. These three predicates are only consumed inside `ReplayAction`, which sets the scope to
     `(before_chain, after_chain)`. Both are outputs of `Hash` (the seed `H(inputs, {})` or a
     chain step), so they are never raw zero. The top-level tx dict does have
     `chain_start = chain_end = {}` = raw zero, but only `ReplayAction` / `ReplayActionInsert`
     are reachable there.
  2. Independently, `guard` equals the object's `type`, so the padded statement would have to
     carry the class guard's own predicate. That would be a real `IsC(obj, sh, 0, 0)`, which
     needs a chain step hashing to zero.
- **PoC:** the dump test asserts the argument kinds at the four sites. No combined gadget test
  was written; H2's own PoC shows the padding step.
- **DO impact:** none. If a future txlib change lets a bare event be replayed against the
  top-level tx dict, point 1 goes away and only point 2 remains.
- **Fix:** the H2 circuit fix (require a `None` entry wherever `arg_in` is all zeros).
- **Confidence:** high.

### doimpact-3 (Info): an insert accepts a non-canonical old root, on the pin and on HEAD

- **Invariant involved:** "Any Dict: Value → Value has a single merkle tree representation".
- **Location:** HEAD `circuit.rs:445` (`verify_merkle_state_transition_circuit`); the #577
  opening check at `:583` is gated on deletes.
- **Mechanism.** The root with an empty node next to a leaf is a valid old root for inserting
  the missing key: `ContainerInsert(U, "inputs", v, after_tx)` holds for the non-canonical `U`
  as well as for the canonical root. Insert stays deterministic forwards; it is not injective
  backwards.
- **PoC:** `doimpact_insert_accepts_uncollapsed_old_root`, passes on HEAD (native verifier and
  circuit).
- **DO impact:** none in txlib. Every container txlib inserts into is a literal, is built from
  a literal by inserts, or (in `TxInsert`) is also stored as the inserted value. It matters for
  the choice of hardening: rewriting the delete as `DictInsert(tx_final, "inputs", ..,
  after_tx)` would not make `tx_final` unique.
- This may overlap with the Merkle-area auditor's report; I did not look further than txlib.
- **Confidence:** high.

## 2. Template table (step 1)

Compiled with `load_module` exactly as `libs/txlib/src/predicates/mod.rs` does. Batch ids:
`tx_events 0xc2b9…ce65` and `tx_rekey 0xe128…2077` (both equal the ids DO pins), `txlib
0xe291…b1e1`. No predicate is split. `"k"` is a string key; `x["k"]` is an anchored key.

`TxFinalized` reaches every predicate below except `Nullify` (unused helper) and `Rekey`
(referenced by class guards, not by txlib).

| Predicate | Kind | Public | Private | Templates |
|---|---|---|---|---|
| `TxFinalized` | AND | state_header, tx_final, nullifiers, created | before_tx, after_tx, chain_start, chain_final | `InputsGrounded(before_tx["inputs"], state_header[3])`; `Hash(before_tx["inputs"], {}, chain_start)`; `ContainerInsert({created:{}, nullifiers:{}, chain_start:{}, chain_end:{}}, "inputs", before_tx["inputs"], before_tx)`; `TxFinalBindings(after_tx, tx_final, nullifiers, created)`; `ReplayActions(state_header, before_tx, after_tx, chain_start, chain_final)` |
| `TxFinalBindings` | AND | after_tx, tx_final, nullifiers, created | – | `ContainerDelete(after_tx, "inputs", tx_final)`; `Contains(tx_final, "nullifiers", nullifiers)`; `Contains(tx_final, "created", created)` |
| `InputsGrounded` | OR | inputs, created | – | `Equal(inputs, {})`; `InputsGroundedSingle`; `InputsGroundedPair`; `InputsGroundedRecursive` (same args) |
| `InputsGroundedSingle` | AND | inputs, created | input, index | `Contains(created, index, input)`; `ContainerInsert({}, input, input, inputs)` |
| `InputsGroundedPair` | AND | inputs, created | first_input, second_input, set_first, first_index, second_index | `Contains(created, first_index, first_input)`; `ContainerInsert({}, first_input, first_input, set_first)`; `Contains(created, second_index, second_input)`; `ContainerInsert(set_first, second_input, second_input, inputs)` |
| `InputsGroundedRecursive` | AND | inputs, created | first_input, second_input, mid, prev_inputs, first_index, second_index | two `Contains(created, idx, input)`; `ContainerInsert(prev_inputs, first, first, mid)`; `ContainerInsert(mid, second, second, inputs)`; `InputsGrounded(prev_inputs, created)` |
| `ReplayActions` | OR | state_header, before_tx, after_tx, before_chain, after_chain | – | `ReplayAction`; `ReplayActionsStep`; `ReplayActionInsert` (same args) |
| `ReplayActionsStep` | AND | same five | mid_tx, mid_chain | `ReplayAction(sh, before_tx, mid_tx, before_chain, mid_chain)`; `ReplayActions(sh, mid_tx, after_tx, mid_chain, after_chain)` |
| `ReplayAction` | AND | same five | pair, inner_tx, end_tx | `ContainerUpdate(before_tx, "chain_start", before_chain, pair["scope_mid"])`; `ContainerUpdate(pair["scope_mid"], "chain_end", after_chain, inner_tx)`; `ReplayContents(sh, inner_tx, end_tx, before_chain, after_chain)`; `ContainerUpdate(before_tx, "created", end_tx["created"], pair["mid"])`; `ContainerUpdate(pair["mid"], "nullifiers", end_tx["nullifiers"], after_tx)` |
| `ReplayActionInsert` | AND | same five | new, pair, guard | `TxInsert(before_chain, after_chain, pair["initial"], new, guard)`; `ContainerInsert(before_tx["created"], new, new, pair["new_created"])`; `ContainerUpdate(before_tx, "created", pair["new_created"], after_tx)`; `?guard(new, sh, before_chain, after_chain)` |
| `ReplayContents` | OR | same five | – | `ReplayElement`; `ReplayContentsStepInsert`; `…StepMutate`; `…StepDelete`; `…StepAction` (same args) |
| `ReplayContentsStep{Insert,Mutate,Delete,Action}` | AND | same five | mid_tx, mid_chain | `Replay{Insert,Mutate,Delete,Action}(sh, before_tx, mid_tx, before_chain, mid_chain)`; `ReplayContents(sh, mid_tx, after_tx, mid_chain, after_chain)` |
| `ReplayElement` | OR | same five | – | `ReplayInsert`; `ReplayMutate`; `ReplayDelete`; `ReplayAction` (same args) |
| `ReplayInsert` | AND | same five | new, pair, guard | `TxInsert(before_chain, after_chain, pair["initial"], new, guard)`; `ContainerInsert(before_tx["created"], new, new, pair["new_created"])`; `ContainerUpdate(before_tx, "created", pair["new_created"], after_tx)`; `?guard(new, sh, before_tx["chain_start"], before_tx["chain_end"])` |
| `ReplayMutate` | AND | same five | old, new, guard | `TxMutate(before_chain, after_chain, old, new, guard)`; `ReplayMutateEvent(before_tx, after_tx, old, new)`; `?guard(new, sh, before_tx["chain_start"], before_tx["chain_end"])` |
| `ReplayMutateEvent` | AND | before_tx, after_tx, old, new | new_created, mid_tx, source_key, source | `Contains(#["created","inputs"], source_key, source_key)`; `Contains(before_tx, source_key, source)`; `ContainerInsert(before_tx["created"], new, new, new_created)`; `ContainerUpdate(before_tx, "created", new_created, mid_tx)`; `ReplayNullify(mid_tx, after_tx, old, source)` |
| `ReplayDelete` | AND | same five | old, guard, pair | `TxDelete(before_chain, after_chain, old, guard)`; `Contains(#["created","inputs"], pair["source_key"], pair["source_key"])`; `Contains(before_tx, pair["source_key"], pair["source"])`; `ReplayNullify(before_tx, after_tx, old, pair["source"])`; `?guard(old, sh, before_tx["chain_start"], before_tx["chain_end"])` |
| `ReplayNullify` | AND | mid_tx, after_tx, old, source | obj_key_hash, nullifier, new_nullifiers | `Contains(source, old, old)`; `Hash(old, old["key"], obj_key_hash)`; `Hash(obj_key_hash, "txlib-nullifier-v1", nullifier)`; `ContainerInsert(mid_tx["nullifiers"], nullifier, nullifier, new_nullifiers)`; `ContainerUpdate(mid_tx, "nullifiers", new_nullifiers, after_tx)` |
| `tx::TxInsert` | AND | prev_chain, chain, initial, new, type | event_hash | `Contains(new, "type", type)`; `ContainerInsert(initial, "stable_identifier", initial, new)`; `Hash({}, new, event_hash)`; `Hash(prev_chain, event_hash, chain)` |
| `tx::TxMutate` | AND | prev_chain, chain, old, new, type | event_hash | `Contains(new, "type", type)`; `Contains(old, "type", type)`; `Equal(old["stable_identifier"], new["stable_identifier"])`; `Hash(old, new, event_hash)`; `Hash(prev_chain, event_hash, chain)` |
| `tx::TxDelete` | AND | prev_chain, chain, old, type | event_hash | `Contains(old, "type", type)`; `Hash(old, {}, event_hash)`; `Hash(prev_chain, event_hash, chain)` |
| `rk::Rekey` | AND | new, chain_start, chain_end, type | old, mid, new_key | `ContainerUpdate(old, "key", {}, mid)`; `ContainerUpdate(mid, "key", new_key, new)`; `TxMutate(chain_start, chain_end, old, new, type)` |

Native predicates used across the three modules: Contains, ContainerInsert, ContainerUpdate,
ContainerDelete (once), Hash, Equal. No Sum/Product/Max, no Lt/LtEq, no NotContains, no
SignedBy/PublicKey, no intro predicate.

## 3. Dependency table (step 2)

pod2 invariants, named as used below:

- **I-custom**: a custom statement needs all (AND) / one (OR) of its templates; OR padding is
  `False()`, which no row can carry (`custom.rs:366`, `mainpod/mod.rs:1526`).
- **I-pred**: a wildcard-predicate template matches only a statement whose predicate hash
  equals the wildcard's value, and all five arg slots are compared (`mainpod/mod.rs:1430`).
- **I-intro**: an intro pod can only add `Intro(vd)` statements or `None` (`mainpod/mod.rs:1541`).
- **I-entry**: an anchored-key arg resolves to the value of a `Contains` statement with literal
  args and a nonzero key (`mainpod/mod.rs:151`; `ReplaceValueWithEntry` at `:1268`).
- **I-contains**: for one root and key at most one value can be opened. This holds for any
  root, canonical or not: leaf, node and empty hashes are domain-separated and the leaf depth
  is fixed by the siblings.
- **I-ins / I-upd**: insert and update are sound and deterministic forwards (insert also proves
  prior absence).
- **I-del**: delete is deterministic (**known gap at the pin: #577**).
- **I-canon**: a root built from a literal by inserts/updates is the canonical tree of its
  Dict, so a natively rebuilt container with the same content has the same root.
- **I-hash**: `Hash(a, b, c)` iff `c = hash(a, b)`, plus no collisions.

| Template(s) | txlib property served | pod2 invariants relied on |
|---|---|---|
| `Tx{Insert,Mutate,Delete}`: `Contains(obj, "type", type)` | type guard: binds `guard` to the object's `type`; in `TxMutate` also old.type == new.type | I-contains, I-custom |
| `?guard(obj, sh, scope…)` at the four sites | type guard: every event needs a statement of the predicate named by `type` | I-pred, I-intro, I-entry (scope args), I-custom |
| `ReplayAction`: two scope `ContainerUpdate`s; all later updates only touch `created` / `nullifiers` | type guard: the guard sees the true enclosing action range | I-upd, I-entry |
| `Tx*`: `Hash(old/{}, new/{}, event_hash)`, `Hash(prev_chain, event_hash, chain)` | type guard: the events in a scope are fixed by its two chain values, so the guard and the replay talk about the same events | I-hash; I-contains (an object root is never `{}`, so event kinds are disjoint) |
| `TxMutate`: `Equal(old["stable_identifier"], new["stable_identifier"])`; `TxInsert`: `ContainerInsert(initial, "stable_identifier", initial, new)` | identity survives mutation (supports the type-guard property) | I-entry, I-contains, I-ins |
| `Rekey`: two `ContainerUpdate`s on `"key"`, `TxMutate(.., type)` | type guard and holder: only `key` changes; type pinned by the class's `@self_predicate` | I-upd, I-contains |
| `ContainerInsert(before_tx["created"], new, new, …)` in `ReplayInsert`, `ReplayActionInsert`, `ReplayMutateEvent` | created at most once (inside a tx) | I-ins (prior absence), I-entry |
| `ReplayNullify`: both `Hash` templates | spent at most once: one nullifier per object commitment; only the holder: needs an opening of `old["key"]` | I-hash, I-entry, I-contains |
| `ReplayNullify`: `ContainerInsert(mid_tx["nullifiers"], nullifier, …)` | spent at most once (inside a tx) | I-ins |
| `Contains(#["created","inputs"], source_key, …)`, `Contains(before_tx, source_key, source)`, `Contains(source, old, old)` | spent only if created | I-contains, I-entry |
| `InputsGrounded*`: `Contains(created, index, input)`, `ContainerInsert(…, inputs)`, `Equal(inputs, {})` | spent only if created: `inputs` is exactly a set of members of the global created array | I-contains, I-ins, I-canon |
| `TxFinalized`: `ContainerInsert(literal, "inputs", before_tx["inputs"], before_tx)` | created/spent at most once: the tx starts with empty `created` and `nullifiers` and zero scope | I-ins, I-entry |
| `TxFinalized`: `InputsGrounded(before_tx["inputs"], state_header[3])` | spent only if created: grounding is against the public state root | I-entry, I-contains |
| `ReplayAction`: copy-back `ContainerUpdate`s | created/spent at most once: inner sets reach the outer tx | I-upd, I-entry |
| `TxFinalBindings`: `ContainerDelete`, two `Contains` | all: the public `nullifiers` / `created` are the final sets | I-contains, I-canon; I-del only for uniqueness of `tx_final` |
| step and OR predicates | all: every event of the chain is replayed by exactly one of the event predicates | I-custom |

What the predicate does not establish and the synchronizer checks itself
(`services/synchronizer/src/state_machine.rs:168-236`): `state_root` is a recent root; created
commitments do not collide with the global created array or within the slot; nullifiers are not
already spent. The proof binds the *sets* (`Set::new(list)`), not the lists; the synchronizer
rejects duplicate list entries itself and makes no uniqueness assumption the proof would have
to supply. List order is free (known: H1) and only decides array indices, which are private
witnesses in grounding.

## 4. Known gaps at the pin against these templates (step 3)

| Gap | Templates that depend on the affected invariant | Effect on txlib |
|---|---|---|
| f05 (Sum/Product/Max typing) | none | none. Agree with earlier passes. Relevant to SDK plugins only. |
| missing #577 (delete) | `TxFinalBindings`: `ContainerDelete(after_tx, "inputs", tx_final)` | none: see doimpact-1. Disagree with G2's "`tx_final` is malleable". |
| f07 (arity; intro `None(args…)`) | the four `?guard(…)` templates | adds statements with predicate `None` (or zero-padded shorter statements) as guard candidates. They only match when the object's `type` is the hash of that predicate, so they define new, guard-free "classes" and never touch an existing class. Agree: low. |
| G3 (intro args shaped as anchored keys) | `?guard(…)` in `ReplayInsert` / `ReplayMutate` / `ReplayDelete` | an intro statement can match directly, but only for `type = hash(Intro(vd))` or `hash(None)`. Native templates with anchored-key args (`Hash(old, old["key"], …)`, the `Equal`, the updates) cannot be met by intro statements (I-intro). Agree: none. |
| H2 (padding slots in `ReplaceValueWithEntry`) | same three `?guard(…)` templates | none, for the reasons in doimpact-2. Agree with the conclusion, not with the stated reason. |
| H4 (32-bit paths) | every Set/Dict template; `Contains(created, index, input)` | liveness only. The global created array has dense Int keys (fine up to 2^32 entries); the global nullifier set is never opened in txlib. Per-tx sets are keyed by commitments: two objects whose commitments share the low 32 path bits cannot be co-inputs of one tx, and a party can grind such an object against a known commitment in about 2^32 hashes. That is a small addition to audit3's "only the prover's own tx". Info. |
| H5 (intro vd hash not unique) | none (no intro predicate; `?guard` only for intro-typed classes) | none. Agree. |

On the guard dispatch specifically: nothing but `Contains(obj, "type", type)` constrains `type`,
so anyone can create objects of a type whose guard they can satisfy (their own predicate, their
own intro circuit, or, via f07, `None`). For an object whose `type` is the hash of an existing
class guard `IsC`, every path requires a real `IsC` statement:

- insert and action-insert: `TxInsert` binds `guard = new.type`;
- mutate: `TxMutate` binds `guard = old.type = new.type`;
- delete: `TxDelete` binds `guard = old.type`;
- rekey: `TxMutate(.., old, new, type)` with `type` fixed by the class's own
  `@self_predicate`, and the two updates change only `key`;
- events: the three `tx_events` predicates are the only place `type` is read, and the chain
  hashes tie them to the replayed event.

A statement with predicate `Custom(batch, index)` can only come from the custom-predicate
operation on that batch or from a MainPod in the vd set; an intro pod cannot produce one.

## 5. Conclusions per property (step 4)

| Property | Conclusion | Justification |
|---|---|---|
| An object can only be created at most once | **holds at the pin** | Inside a tx by the `ContainerInsert` into `created` (I-ins, no gap). Across txs by the synchronizer's collision check, which the predicate does not need to help. |
| An object can only be spent at most once | **holds at the pin** | One nullifier per commitment (I-hash, I-entry, I-contains); insert into `nullifiers` proves absence; the public set is the canonical root of the true set (I-canon); the synchronizer checks freshness. |
| An object can only be spent if it was created | **holds at the pin** | `old` must be in `before_tx.inputs` (members of the global created array at a recent root) or in the tx's own `created` so far. |
| Created/mutated/deleted only through its type guard | **holds at the pin** | `type` pins the full predicate identity on every path. f07, G3 and H2 reach the dispatch templates but only yield statements of other predicates. |
| Only the holder can spend | **holds at the pin** | `Hash(old, old["key"], …)` needs a `Contains(old, "key", k)` opening; no gap lets a native template skip it. |
| (not in the list) `tx_final` is a unique id of a tx | **holds at the pin only because of `Contains(tx_final, "created", created)`** | doimpact-1. Depends on I-del, which has the #577 gap at the pin. |

## 6. Recommendations

1. **Bump pod2 past #577** before relying on `tx_final` uniqueness or on any plugin that uses
   container deletes. For txlib this removes an accidental dependency, not a live break.
2. Until the bump, keep `doimpact_tx_final_delete_shape` (or an equivalent in DO) so a renamed
   or added tx-dict key cannot silently change the picture.
3. txlib-side alternative that removes the delete dependency altogether: build `tx_final`
   forwards from the four-key literal with two `DictUpdate`s (`created`, `nullifiers`) and read
   those two values from `after_tx`. Do not swap the delete for an insert in the other
   direction (doimpact-3).
4. f05 matters for SDK arithmetic, not for txlib. Prioritise it by SDK/plugin exposure.
5. f07, G3 and H2 need no txlib change. Their circuit fixes are worth bundling into the same vd
   set regeneration as #577, since any one of them forces it. If txlib ever replays a bare event
   against the top-level tx dict (scope fields zero), revisit doimpact-2 first.

## 7. Not covered / open questions

- The SDK and plugins. In particular: SDK-generated actions take an object's base dict as a
  free private wildcard (e.g. `DictUpdate(wood0, "key", key, initials.wood)`), so object
  commitments are not canonical by construction at that level regardless of #577. Whether
  Bitcraft's "PoW/VDF used at most once" relies on commitment uniqueness (G2's second bullet)
  was not analysed.
- Guards that use intro predicates (VDF, LtEqU256, EthereumState) and how G3/H5 apply to them.
- The contract between a class guard and the replay (a guard attests a whole scope; scopes are
  chosen by the prover and not committed in the chain) was checked only as far as the hash
  chain makes the events of a scope unique. Class-level consequences are SDK territory.
- The pin was not built or run; its delete behaviour is from reading the circuit.
- doimpact-3 was checked only for the insert case and only for its txlib relevance.
- Relayer and dobjd handling of `tx_final`, and the payload decoder, beyond what is cited.
