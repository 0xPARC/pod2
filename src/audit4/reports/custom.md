# Area `custom`: custom predicates in the MainPod circuit

Audited at `HEAD` `e1f6ddb6`, worktree
`/tmp/claude-1024/s/117719052484/scratchpad/audit4/wt-custom`.

**Result: no new soundness break.** I could not derive a `Custom(batch_id, index)(args)`
statement in the circuit other than from the exact predicate at that index of that batch, with
all (AND) or at least one real (OR) instantiated template present in earlier rows. The two
findings below are Info: one is a new, DO-relevant consequence of known f07 × H2 (it corrects a
claim in the H2 note), the other is a native/circuit mismatch under non-default params.

The custom-predicate circuit code is the same at DO's pin: `git diff 331a1145 HEAD` on
`circuits/mainpod/mod.rs` only changes Sum/Product/Max and two visibilities, and
`circuits/common.rs` is identical. Everything below applies to `331a1145` too.

All tests (7, about 3 s after build):

```
cd /tmp/claude-1024/s/117719052484/scratchpad/audit4/wt-custom
CARGO_TARGET_DIR=/home/user/git/pod2/target CARGO_BUILD_JOBS=6 \
  cargo test --release --features mock --lib audit4:: -- --test-threads=2
```

Result: `7 passed; 0 failed`. No non-audit source was changed apart from the
`#[cfg(test)] mod audit4;` line in `src/lib.rs`; no visibility changes were needed.

## 1. Findings

### custom-1 (Info): txlib's entry-form guard template is reachable by the f07 × H2 arity gap

Known: f07 + H2. New: the H2 note's reason why DO is unaffected is wrong, and no intro pod is
needed.

- **Invariant:** "A statement from a custom predicate can only be created by having all
  (conjunction) or at least one (disjunction) statement(s) that match the predicates."
- **Location:** `src/backends/plonky2/circuits/mainpod/mod.rs:1430` (wildcard predicate),
  `:1477` (`make_custom_statement_circuit`), `:1268` (`ReplaceValueWithEntry`); txlib
  `libs/txlib/src/predicates/txlib.podlang` (`ReplayInsert`, `ReplayMutate`, `ReplayDelete`).
- **Mechanism:** H2's note says txlib's guard template "has 4 wildcard-literal args, which never
  equal a `Key(R, K)`". That holds only for `ReplayActionInsert`. The other three dispatches are
  `guard(obj, state_header, before_tx.chain_start, before_tx.chain_end)`, with two anchored-key
  args. With H2, a statement `G(obj, state_header)` of any 2-arg predicate becomes
  `G(obj, state_header, tx["chain_start"], tx["chain_end"])` when both entries hold `{}` (raw 0).
  That statement satisfies the 4-arg wildcard template with `guard = hash(G)`.
- **Concrete values:** `tx = {"created": {}, "nullifiers": {}, "chain_start": {}, "chain_end": {}}`
  (txlib's initial transaction dict), rows `two_arg(obj, sh)`, `Contains(tx, "chain_start", {})`,
  `Contains(tx, "chain_end", {})`. The circuit proves
  `dispatch_entries(obj, sh, tx)` for `dispatch_entries = AND(guard(obj, sh, tx.chain_start, tx.chain_end))`.
  The native checker rejects the `ReplaceValueWithEntry` step.
- **PoC:** `src/audit4/custom_01_guard_template_arity_via_entries.rs`, passes:
  `cargo test --release --features mock --lib audit4::custom_01 -- --test-threads=2`.
  A second test bounds the literal form: a 2-arg statement meets `guard(obj, sh, cs, ce)` only
  with `cs = ce = {}`; a real chain value or Int 0 is rejected.
- **DO impact:** none found, for two independent reasons.
  1. `guard` is bound to `obj.type` (`DictContains(obj, "type", type)` in `tx::TxInsert/TxMutate/TxDelete`).
     The trick only helps for objects whose type is the hash of a predicate with fewer than
     4 public args. SDK class guards `IsX(state, state_header, chain0, chain)` have exactly 4.
     A type the attacker picks is the attacker's own class.
  2. The three entry-form dispatches run on `ReplayAction`'s `inner_tx`, whose `chain_start` /
     `chain_end` are Poseidon outputs. They are `{}` only in `TxFinalized`'s initial `before_tx`,
     which never reaches these predicates directly.
  `331a1145` has the same code.
- **Fix:** the f07 / H2 fixes (explicit arity or a `None` arg distinguishable from the empty
  value; `ReplaceValueWithEntry` must leave `None` slots alone).
- **Confidence:** high for the mechanism (PoC); medium-high for "no DO impact" (read of txlib and
  SDK output, not a proof over every SDK-generated module).

### custom-2 (Info): out-of-range wildcard indices alias the last wildcard under non-power-of-two params

- **Invariant:** same bullet; this is a native/circuit disagreement about what a predicate means.
- **Location:** `circuits/mainpod/mod.rs:1396-1448` (`vec_ref_small` over the wildcard list);
  plonky2 `gadgets/random_access.rs:17-26` (pads with the last element);
  `src/middleware/custom.rs:340-356` (`CustomPredicate::new` range-checks arg wildcards, not
  predicate-position wildcards; `Deserialize` is derived and skips `new`).
- **Mechanism:** with `max_custom_predicate_wildcards = 6`, the template `?7(a, b)` resolves to
  wildcard 5 in the circuit. The native checker rejects every use (at `331a1145` it panics,
  known f10). A predicate that looks dead natively is live in the circuit with another meaning.
- **PoC:** `src/audit4/custom_02_wildcard_index_aliasing.rs`, passes:
  `cargo test --release --features mock --lib audit4::custom_02 -- --test-threads=2`.
- **DO impact:** none. `Params::default()` has 8 wildcards; an index >= 8 can't satisfy the
  3-bit `RandomAccessGate`. Only attacker-written predicates are affected.
- **Fix:** range-check predicate-position wildcards in `CustomPredicate::new` and on
  deserialization; require a power-of-two wildcard count or pad with an unmatchable value.
- **Confidence:** high.

### Characterization of f07 (known, open)

A wildcard-predicate template `?g(A, B, C, D)` is satisfied by any earlier row whose 44-element
encoding equals `(g, (A,0), (B,0), (C,0), (D,0), (0,0))`. The rows a MainPod can hold have these
predicate hashes only:

| Row predicate | How it gets there | When it matches |
|---|---|---|
| `Native(P)`, P an output of a native op | native op checks (`has_native_type`) | `P(A,B,C,D)` holds with exact arity, or lower arity and the remaining wildcards are the empty value (raw 0) |
| `Custom(B, i)`, any batch | custom op, hash-bound to the batch | that predicate holds on its `args_len` args, remaining wildcards raw 0 |
| `Intro(vd)`, any circuit | intro pod, predicate overwritten by `normalize_statement_circuit` | always (the intro circuit is the attacker's) |
| `None` with args | intro pod only (`mod.rs:1548-1550` keeps `None`) | always: this is f07 |
| `None` without args | row 0 | `A = B = C = D` = raw 0 |

`False`, `BatchSelf` and arbitrary hashes never appear in a row. So f07's `None(args…)` adds
nothing beyond what `Intro(own_vd)` or an own custom predicate already gives: an unconstrained
predicate wildcard is vacuous by design, and soundness rests on binding it elsewhere (txlib binds
it to `obj.type`). The arity gap is real only through the empty value: Int 0 is tagged and does
not match (`custom_01` second test).

## 2. Verified sound

Paths are under `src/backends/plonky2/circuits/` unless noted.

**Predicate definition is bound to `(batch_id, index)`.**
`CustomPredicateInBatchTarget::new_virtual` (`common.rs:698-716`) fixes `existence = 1`,
`key = [index, 0, 0, INT_TAG]` and `id = mtp.root`; `verify_circuit` (`:718-722`) connects the
Merkle value to the hash of `self_predicate.flatten()` and verifies the proof unconditionally.
The flattening (`common.rs:1133-1198`) is fixed-size, 252 elements: conjunction, `args_len`, then
5 templates of (prefix, 4 data, 5 args × 9). It equals native `to_fields`
(`src/middleware/custom.rs:393-421`, `:226-251`), which pads missing templates with `None()`
(AND) or `False()` (OR) and missing args with zeros. There is no length ambiguity. Names and
wildcard names are not hashed (known f03); they don't affect semantics. The leaf hash covers the
full key, so index `i` can't present predicate `j`.
Test: `evidence_custom_predicate_definition_is_bound_to_batch_id_and_index` (other predicate of
the batch, other proof index, flipped conjunction with either padding, other `args_len`, changed
template arg, dropped template: all rejected).

**`BatchSelf` and `SelfPredicateHash` resolve to the batch being verified.**
`normalize_st_tmpl_circuit` (`mainpod/mod.rs:1561-1624`) uses `cp.id` of the same table row. The
predicate preimage is tied to the committed hash only when the template holds a predicate
(`common.rs:1440-1454`), and the BatchSelf rewrite is gated by `is_pred AND is_batch_self`
(`:1579-1580`), so a wildcard template can't smuggle a preimage. Normalization happens after the
Merkle check on the un-normalized definition.

**Verified entry is bound to a table row.**
`build_operation_aux_table_circuit` (`mainpod/mod.rs:617-624`) connects
`hash(id, index, normalized predicate)` of the entry to the row selected by
`custom_predicate_table_index` (5-bit random access over 20 rows, padded with the last row).

**Template instantiation and AND/OR.**
`make_custom_statement_circuit` (`mainpod/mod.rs:1477-1538`): each of the 5 templates is
instantiated (`:1396-1470`) and compared on all 44 elements with op args 0..5; AND needs all,
OR needs any (`:1521-1535`). The conjunction flag is boolean-constrained (`common.rs:1470`).
All templates share one wildcard vector, so private wildcards are free but consistent. The
output is `Custom(id, index)` on the first `args_len` wildcards, `None` after; `lt_mask`
(`common.rs:1873-1897`) forces a monotone mask whose sum is `args_len`, hence `args_len <= 5`.
OR padding is `False()`, and no row can carry `False` (see the table above), so "at least one"
is always a real template. AND padding is `None()` with no args and needs an exactly matching
row. The 6th op arg is not checked by the gadget and can be any earlier row; harmless.
Test: `evidence_custom_gadget_matches_reference_model`: 260 random raw-field cases (153 accepted,
106 rejected, 1 skipped) agree with a reference model, including unknown prefixes, junk in
unused fields, zero anchored keys and `None` versus empty value.
`evidence_custom_gadget_rejects_malformed_header`: non-boolean conjunction and `args_len > 5`.

**Row ↔ entry link.**
The entry pushes `H(6 ‖ statement hash ‖ op type ‖ 6 op-arg hashes)` (`mainpod/mod.rs:359-376`,
`:626-634`); the row recomputes it from its own statement hash, op type and the hashes of the
rows its args point to (`:980-993`). Kind prefix 6 separates it from the other aux kinds, and
all query preimages start with a distinct constant. So one entry justifies only that exact
statement with those exact op-arg statements. Op args index `statement_hashes[..i]`
(`:1896-1908`); `random_access` padding repeats the last earlier row, so no forward or self
reference exists. `vec_ref_projected` (`common.rs:1788-1808`) binds the materialized row by
hash, not only by generator.
Test: `evidence_custom_statement_is_bound_to_its_verified_entry` on the real MainPod inner
circuit (small params, 2^12 rows): the honest derivation gives exactly the public inputs DO
rebuilds, and 22 forged derivations are rejected (wrong args, dropped/added arg, wrong op-arg
rows, wrong aux entry, sentinel aux row, wrong table row, predicate missing from the table,
wrong Merkle proof index, OR with no branch, statement in the wrong branch slot, non-`None` in
an AND padding slot, native op on a custom statement, unjustified self-reference, `None(1)`).

**Recursion boundary.**
Predicate hashes are Poseidon over 8 elements with first element 1 (Native), 2 (BatchSelf),
3 (Custom), 4 (Intro) (`src/middleware/statement.rs:222-256`). An intro pod's statement gets
`Intro(vd_hash)` unless it is `None` (`mainpod/mod.rs:1541-1557`), so an intro pod can't emit a
Custom or native-predicate statement. A MainPod input keeps `(batch id, index, args)` unchanged.

**Layer invariant 2 (private wildcards).**
Every wildcard value is a witness of the entry (`common.rs:886-888`); the output statement is a
function of the first `args_len` of them. Anchored-key args in templates need a row with that
exact `(root, key)` arg, which only `…FromEntries`, `ReplaceValueWithEntry` (both need a
`Contains` row) or an intro pod (known G3) can produce. DO's intro pods build args with
`StatementArgTarget::literal`.

**Native checker vs circuit.**
The native checker is stricter on arity (f07) and on `ReplaceValueWithEntry` (H2). It is looser
nowhere I could find. DO's verifier relies on the circuit only.

## 3. Not covered / open questions

- Forward or self reference of op args is argued from code, not tested: any out-of-range index
  panics in plonky2's witness generators before constraints are evaluated.
- Merkle proof soundness (batch tree), the vd set contents, intro-pod verification and public
  statement insertion were treated as given; they belong to other areas.
- The compiler (splitting, `resolve_wildcard` taking the first of duplicate names, forward
  `@self_predicate` placeholders) was read only where it defines template semantics.
- "No DO impact" for custom-1 rests on txlib and the SDK test fixtures I read, not on every
  module the SDK can generate.
- Native-only completeness quirk, not a soundness issue: `fill_wildcard_values`
  (`src/middleware/operation.rs:749-752`) binds a predicate wildcard to `hash(None)` from the
  `None` placeholder of an unused OR branch. An OR with a wildcard-predicate branch can then be
  refused natively. txlib has no such OR.
- Poseidon `hash_n_to_hash_no_pad` is used for inputs of different lengths (predicate 8,
  `Hash(a,b)` 8, queries 9-35, statement 44, predicate definition 252). Inside this area every
  comparison is between equal-length, prefix-separated preimages. I did not audit value hashing
  (strings) for the trailing-zero equivalence of no-pad hashing.
