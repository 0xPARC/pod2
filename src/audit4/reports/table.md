# Area `table`: the MainPod statement table, generic operation verification, Entries, simple native ops

Audited: pod2 `e1f6ddb6` (worktree `/tmp/claude-1024/s/117719052484/scratchpad/audit4/wt-table`).
Compared with DO's pin `331a1145`: for this area the circuit differs only by the f05 `assert_i64`
additions in Sum/Product/Max and three `pub(crate)` visibility changes. `circuits/common.rs`,
`circuits/mux_table.rs`, `middleware/basetypes.rs` and `middleware/statement.rs` are identical.

**Result: no new soundness break found** in the statement table, operation gating, argument
resolution, the Entries rules, None / Equal / NotEqual / TransitiveEqualFromStatements /
LtToNotEqual / ReplaceValueWithEntry, the table side of OpenInputStatement, or the public
statements root. This holds on HEAD and on DO's pin (same code). One Info finding (table-1).
I ran into H2, f07, G3 and the `AK(root, key=0)` item again; none has a new consequence in this
area.

Limits of the evidence, stated up front: the differential test and the op-type sweep run on the
real MainPod inner circuit but with small params that **switch off** custom predicates,
container transitions, PublicKey and SignedBy (their `op_checks` branches are not built). Those
branches were read, not tested, by me. See section 3.

Files, all under `src/audit4/` in the worktree:

| File | What |
|---|---|
| `table_01_empty_string_is_none_predicate.rs` | PoC, table-1 |
| `evidence_table_op_machinery.rs` | differential test of `verify_operation_circuit` against a from-scratch spec model (2 x 4000 cases), and a sweep of every op type |
| `evidence_table_rows_and_public_root.rs` | adversarial witnesses for OpenInputStatement, intro normalization, vd checks, the public root |
| `evidence_table_index_resolution.rs` | every `(low, high)` index of `random_access_long` reads inside the slice |
| `table_harness.rs` | helper: whole MainPod inner circuit, small params, fully raw witness |

Run everything (8 tests pass, about 3 to 5 minutes):

```
cd /tmp/claude-1024/s/117719052484/scratchpad/audit4/wt-table
CARGO_TARGET_DIR=/home/user/git/pod2/target CARGO_BUILD_JOBS=6 \
  cargo test --release --features mock --lib audit4:: -- --test-threads=2
```

Non-audit source changed: only the `#[cfg(test)] mod audit4;` line in `src/lib.rs`. No
visibility changes. Nothing committed.

Line numbers below are for `src/backends/plonky2/circuits/mainpod/mod.rs` (`M:`) and
`src/backends/plonky2/circuits/common.rs` (`C:`) at `e1f6ddb6`.

## 1. Findings

### table-1 (Info): the empty string has the raw value of the `None` predicate hash; a wildcard predicate bound to `""` accepts `None(args…)`

- **Invariant**: none of `pod2.md` breaks by itself (a `None` statement is true). It bears on the
  general assumption "No hash collisions are used in the construction of pod2 proofs": here two
  different pieces of data have the same hash input, so no collision is needed. It widens f07
  (custom predicates: "A statement from a custom predicate can only be created by having all
  ... statement(s) that match the predicates").
- **Location**: `src/middleware/basetypes.rs:216` (`hash_fields`, plain Poseidon `hash_no_pad`),
  `src/middleware/basetypes.rs:288` (`hash_str`), `src/middleware/statement.rs:211`
  (`Predicate::to_fields`), `M:1430` (`make_predicate_from_template_circuit`, which uses a
  wildcard's raw value as the predicate hash).
- **Mechanism**: `hash_no_pad` has no length or domain tag, and an input shorter than 8
  elements hashes like its zero-extension. `hash_str("")` hashes `[1]` (only the padding byte).
  `Predicate::Native(None)` hashes `[1, 0, 0, 0, 0, 0, 0, 0]` (prefix `Native = 1`, id `None = 0`).
  So `Value::from("").raw() == Predicate::Native(None).hash()`. In the same way the 7-byte string
  `"\x01\0\0\0\0\0\0"` has the raw value of `Predicate::Native(False)`.
- **Scenario**: a predicate dispatches on a wildcard, `dispatch(p, x) = AND(?p(?x))`, and `p`
  comes from data, for example `obj["type"]`. If that value is the empty string, the template
  `?p(?x)` is met by any `None(x)` row. A prover gets `None(args…)` rows from an introduction
  pod (known: f07), so `dispatch("", 42)` is provable without any statement about 42. Before
  this, only a value that is literally a predicate hash looked dangerous to a predicate author;
  an empty string does not.
- **PoC**: `src/audit4/table_01_empty_string_is_none_predicate.rs`, two tests, both **pass**:
  `poc_empty_string_raw_value_is_the_none_predicate_hash` (the equalities, a control with `"a"`)
  and `poc_wildcard_predicate_bound_to_empty_string_accepts_none` (gadget level:
  `make_custom_statement_circuit` accepts `dispatch("", 42)` from the row `None(42)`).
  ```
  cd /tmp/claude-1024/s/117719052484/scratchpad/audit4/wt-table
  CARGO_TARGET_DIR=/home/user/git/pod2/target CARGO_BUILD_JOBS=6 \
    cargo test --release --features mock --lib audit4::table_01 -- --test-threads=2
  ```
- **DO impact**: not affected. txlib binds the predicate wildcard to `obj["type"]`, and the SDK
  and txlib always set that to a predicate hash, never to a string
  (`libs/txlib/src/lib.rs:1323`, `libs/sdk/src/lib.rs:831`). An object whose type is the `None`
  predicate hash is already the f07 case. `331a1145` has the same encodings, so the collision
  exists there too.
- **Suggested fix**: domain-separate `hash_fields` users (a length or a type tag for strings, or
  a predicate prefix no string chunk can produce), and reject the `None` and `False` predicate
  hashes for wildcard predicates in the circuit (the f07 fix closes the scenario). An encoding
  change changes the vd set.
- **Confidence**: high (PoC passes).
- **Overlap**: same root cause as `arith-2` (which lists the `False` string). New here: the
  empty-string case and the circuit-level consequence for wildcard predicates. The same PoC file
  also asserts that `SecretKey(0)` and its public key have one raw value; the `ec` report covers
  that.

### Known items met again (not new)

- **known: H2.** `ReplaceValueWithEntry` treats a padding slot as the literal 0
  (`M:1294-1296`: `arg_in_is_value` is true for a `None` arg), so `Lt(5, 7)` becomes
  `Lt(5, 7, d["e"])` when `d["e"]` has raw value 0. The same looseness on the reading side:
  `TransitiveEqualFromStatements` and `LtToNotEqual` read `args[0..2]` of the source row and
  ignore the rest (`M:1323-1326`, `M:1371-1372`), and `StatementCache` checks only the predicate
  of a `None` operand row (`M:140`) and only `args[0..3]` of a `Contains` row (`M:144-147`). I
  looked for a false statement through these and found none: the derived statement is rebuilt
  with `None` padding and full equality (`M:1330-1336`, `M:1374-1380`), and a row with extra args
  never equals a padded template row. In the differential test 1 to 2% of the cases are accepted
  only through H2 and are counted separately.
- **known: f07.** `normalize_statement_circuit` keeps the `None` predicate of an intro statement
  (`M:1548-1550`), so `None(7, 8)` enters the table. Checked in
  `evidence_open_input_statement`. In this area such a row only acts like row 0 (operand
  marker), can be rewritten by `ReplaceValueWithEntry`, and can be made public.
- **known: G3.** Intro statement args can be anchored-key-shaped without a `Contains`. They stay
  under an `Intro(vd)` predicate: no native operation in this area copies an arg out of a row
  with another predicate (`TransitiveEq` needs `Equal` rows, `LtToNotEqual` an `Lt` row,
  `ReplaceValueWithEntry` keeps the predicate).
- **known: `AK(root, key=0)` is `Literal(root)`.** `key_is_nonempty` (`M:151-152`) closes it for
  every reference operand. The differential fixture has a `Contains(d, <zero key>, 9)` row; every
  attempt to use it as an entry is rejected.
- **known: f06.** `None` arg and `Literal(raw 0)` (for example an empty container) encode alike;
  the circuit treats both as the value 0 consistently.

### Quirks that are not findings

All are private-witness malleability or prover-side behaviour; none changes what can be proved.

1. An operation's arg and aux indices are `(low, high)` pairs. `high` is unconstrained while
   the slice has at most 64 rows, `low` is unconstrained for a 1-row slice, and plonky2's
   `random_access` pads to a power of two with the last element, so several pairs read the same
   row (`C:1731-1762`). Every accepted pair reads a row **inside** the slice (evidence below).
2. `has_native` reads only `op_type[0..2]` (`C:317-324`); the other 4 elements of a native op
   type are free.
3. `TableGetGenerator` panics on an out-of-range index. It is a generator, so this only stops
   the prover.
4. Public-statement transitions may be Update or Delete, with any key (`M:1822-1826`). Only
   verified row hashes can be written (`M:1706-1711`), so a root can lose or replace statements,
   never gain an unverified one. A root with gaps is rejected by the native verifier, which
   rebuilds it from the statement list (not my area).

## 2. Verified sound

"Evidence" names a test in `src/audit4/`. Numbers are from the last run.

### Layer invariant 1 at table level, per-row justification and op gating

> All statements that a pod2 outputs follow a truthful derivation ...

- Row 0 is the constant `None()` (`M:1839`). Input rows only come from
  `build_input_statement_region_circuit` (`M:1810-1815`, `M:527-574`). Every universal row goes
  through `verify_operation_circuit` (`M:1900-1908`), which ends in
  `assert_one(any(op_checks))` (`M:830-831`).
- Each check carries its own op-code test and its own output-predicate test, so no branch can
  justify a row for another operation: `M:1350` + `M:1352` (None), `M:1005-1012` (Equal /
  NotEqual), `M:1317` + `M:1330-1336` (TransitiveEq), `M:1367` + `M:1374-1380` (LtToNotEqual),
  `M:1276` + `M:1301-1302` (ReplaceValueWithEntry). The custom check binds the op type inside
  the aux query hash (`M:359-376`, `M:990`); aux row 0 is a zero sentinel
  (`circuits/mux_table.rs:37-42`).
- There is no "skip" flag: an unused universal row must be `None()` with op `None`
  (`M:1352`, shape `args_shape_ok[0]` = all five args zero, `M:195-206`).
- Evidence `evidence_op_type_gating_sweep`: op types `(prefix, code)` with prefix `0..=5` and
  code `0..=24` or `1001..=1014`, against 9 statements and 3 index sets, each case compared
  with the model and each acceptance proved: 6 accepted, 6312 rejected. The accepting op types
  are exactly `(1,0)` None, `(1,2)` EqualFromEntries, `(1,6)` TransitiveEq and `(1,19)`
  ReplaceValueWithEntry.
- Evidence `evidence_op_machinery_matches_spec_model_seed_1/2`: 2 x 4000 random and perturbed
  `(statement, operation)` pairs on row 12, after 11 honestly justified rows, compared with an
  independent model of the spec. No case where the circuit accepts and the model rejects, and
  none the other way round. Seed 1: 702 valid and accepted, 75 accepted only through H2, 3223
  invalid and rejected. Seed 2: 665 / 53 / 3282. Almost every rejection happens at witness
  generation (the `assert_one` copy constraint fails). When witness
  generation succeeds and the model says invalid or H2, a real prove + verify decides (164 and
  147 proofs, which include one in eight of the valid cases). The test varies the inputs a
  prover chooses (statement, op type, indices); that generator-filled values have no second
  valid assignment rests on reading (`C:1800`), not on this test.

### Operation argument resolution

- Row `i` resolves against `statement_flatteneds[..i]` and `statement_hashes[..i]`
  (`M:1896-1898`): never itself, never a later row.
- `vec_ref_projected` (`C:1788-1808`): the resolved statement is a set of free targets whose
  Poseidon hash is connected (`C:1800`) to the hash selected from the earlier rows' hashes
  (`C:1796`). Row hashes are over the fixed 44-element flattening (`M:1846-1858`, input rows
  `M:566`), so there is no length ambiguity; the generator (`C:1802-1806`) is not relied on.
- Index range: `random_access_long` (`C:1731-1762`). Evidence
  `evidence_index_always_resolves_inside_the_slice`: 23 slice lengths (1 to 256), `low` in
  `0..=66, 127, 128, 2^32, p-1`, `high` in `0..=5, 64, p-1`, each proved or rejected:
  5418 accepted (3068 of them aliases of another index), 7646 rejected. No accepted index
  reads outside the slice.
- Duplicate indices are allowed and harmless (the same true row twice).
- Wrong-kind rows: every consumer checks the predicate of the row it reads: `M:140`, `M:143`
  (operand rows must be `None` or `Contains`), `M:1319-1320` (`Equal`), `M:1369` (`Lt`).
  Covered by the differential test (indices are drawn over all rows).

### Entries

> A statement with entries as arguments is only true if the corresponding statement with the
> resolved entries (the values in the dictionary) is also true

> A statement with entries as arguments can only be created if a proof in the chain contains
> the witness that shows the value in the dictionary at the corresponding key

- An operand is either a literal or a reference (`M:139-173`). Literal: the operand row has the
  `None` predicate and the output arg has a zero second half (`M:140-142`). Reference: the row
  is `Contains` (`M:143`) with three literal args (`M:144-147`), the output arg is not a value,
  so the key is nonzero (`M:151-152`), the output arg equals `(root, key)` of that row
  (`M:158-163`, `M:186-188`, folded into `args_shape_ok`, `M:199-206`), and the value used is
  the row's third arg (`M:155-156`). All comparisons are over full 4-element values or
  8-element args.
- Every user of `first_n_args_as_values::<N>` also requires `args_shape_ok[N]`, directly
  (`M:1021`, `M:1074`) or through `output_statement_ok` with a predicate of arity `N` (`M:861`,
  `M:883`, `M:914`, `M:945`, `M:973`, `M:1096`, `M:1125`, `M:1155`, `M:1186`, `M:1217`,
  `M:1261`). So no operand's value is used without its arg being bound.
- Places where an anchored-key-shaped arg can appear in a row, all checked: (a) a reference
  operand, backed as above; (b) `ReplaceValueWithEntry`, backed by `is_reference` and
  `value_eq` (`M:1293-1297`); (c) a copy from an earlier row by TransitiveEq / LtToNotEqual
  (backed by induction); (d) an input row of a main pod (induction over the recursion); (e) an
  input row of an intro pod (known: G3, stays under `Intro(vd)`); (f) custom statements, whose
  args are wildcard values (custom area).
- A `Contains` row with a replaced `root`, `key` or `value` arg can no longer serve as a
  reference (`M:144-147`), so references do not chain.

### None

> None: True statement

`M:1343-1357`: op code `None` and the statement is exactly `None` with five zero args. A
prover cannot make `None(args…)` in a universal row except by `ReplaceValueWithEntry` on an
imported one (known: f07).

### Equal / NotEqual

> Equal a b iff a = b; NotEqual a b iff a != b

`M:997-1026`: one equality test over all 4 elements of both values (`M:1018`); the result must
be 1 for `Equal` and 0 for `NotEqual` (`M:1019`); op code and predicate are paired
(`M:1004-1014`); both operands valid (`M:1016`) and the output is exactly two bound args plus
`None` padding (`M:1021`). The differential test perturbs single field elements of each value.

### TransitiveEqualFromStatements

> Eq a c iff (st1 = Eq a b) ^ (st2 = Eq b c)

`M:1309-1341`: both rows are `Equal` (`M:1319-1320`), the middle args agree over all 8 elements
(`M:1328`), so a literal never matches an entry with the same first half, and the output is
exactly `Equal(a, c)` with `None` padding (`M:1330-1336`).

### LtToNotEqual

> NotEqual a b iff (st = Lt a b)

`M:1359-1385`: the row is `Lt` (`M:1369`; `LtEq` is rejected, checked in the differential
test), and the output is exactly `NotEqual(a, b)` with the two args copied whole
(`M:1371-1380`).

### ReplaceValueWithEntry

> args_out = arg_in if entry = None; (root, key) if (entry = Contains root key value) ^ arg_in = value

`M:1268-1307`: `st_in` is op arg 5 (`M:1278`); per position, either the operand row is `None`
and the arg is kept, or the operand is a valid reference, `arg_in` is a literal and equals the
`Contains` value over 4 elements (`M:1293-1298`); the output equals `pred_in` with the new args
over all 44 elements (`M:1301-1302`). The predicate is never changed, so the operation applies
to any statement kind but cannot move args across predicates. Padding slots: known H2.

### OpenInputStatement, table side

> st iff proof is a witness that pod outputs st

- `M:544-557`: the row's raw statement hash must be at key `Int(st_index)` in the `sts_root`
  public input of the selected verified proof. The pod index goes through `vec_ref_small`
  (`C:1810-1821`), which stays inside the table.
- `M:558-565`, `M:1541-1557`: for a pod with `is_main = 0` the predicate is replaced by
  `Intro(vd_hash)` unless it is `None`; the args are kept. `is_main` is boolean (`M:1730-1731`),
  a main pod's vd must be in the vd set (`M:1738-1750`), and every input pod must expose the
  same `vds_root` (`M:1755-1759`).
- Evidence `evidence_open_input_statement`: an intro pod's native `Equal(1, 2)` enters only as
  `Intro(vd)(1, 2)`; a main pod's statement enters bit-identical, and each of 48 single-element
  changes to it is rejected; the pod index, the key and the Merkle proof are bound; `is_main = 1`
  needs the vd in the set, `is_main = 2` is rejected; a `vds_root` mismatch is rejected.

### Public statements root

- The root starts empty, or as pod 0's root only if pod 0 is a main pod (`M:1775-1796`).
- Each public row consumes one verified Merkle transition whose `old_root` is the running root
  and whose value is that row's hash (`M:1696-1713`); row and hash are paired at `M:1861-1864`.
  Input rows first (`M:1868-1884`), then universal rows, after their operation check
  (`M:1900-1919`).
- Evidence `evidence_public_root`: a transition with another value is rejected; an unconsumed
  transition leaves the root unchanged; chaining out of order, reusing an index and an
  out-of-range index are rejected; a non-boolean `is_pub` is rejected; Update / Delete only drop
  a statement or replace it with a verified row hash; inheritance from an intro pod is rejected.

### Encoding collisions and the recursion boundary

- A statement is always 4 + 5 x 8 elements; predicates are 8 elements with a kind prefix in
  1..4, hashed. Structural overlaps found: table-1 only (plus the known f06 and `key = 0`
  items).
- A statement crosses the recursion boundary as its hash in the public root and is re-opened
  bit-identical (main pod) or under `Intro(vd)` (intro pod). `BatchSelf` predicate hashes cannot
  reach a row: no operation creates one, and an intro pod's are rewritten. Row and op-arg
  indices are private and local to a pod. Custom predicate identity is the batch hash, the same
  in every pod.

## 3. Not covered, open questions

- **Disabled branches in my harness.** Custom predicate ops, container Insert / Update / Delete,
  PublicKey and SignedBy have `max = 0` in the test params, so their `op_checks` branches are
  absent from the circuits I tested. The sweep result "only four op types accept" is for that
  reduced circuit. I read those branches for op-code and shape checks (`M:841-993`,
  `M:1103-1160`) and found nothing, but that is reading, not a test; the `custom`, `ec` and
  Merkle areas own them.
- **Default params.** No test here builds the `Params::default()` circuit or a recursive proof.
  The table there has 1 + 24 + 64 = 89 rows, more than one 64-row chunk; that case is covered only at gadget level
  (`evidence_table_index_resolution`), not inside the whole circuit.
- **Not attempted:** a patched-generator test that feeds an out-of-range row index to the whole
  circuit (the gadget test covers the constraint).
- **Left to other areas:** Merkle existence and transition gadgets (leaf versus node separation,
  the empty root, 32-bit paths), value-level Lt / Sum / Hash, custom predicate tables, the
  recursive verifier and `MainPod::verify`. I relied on their interfaces only.
- **Open question for the spec owners:** `ReplaceValueWithEntry` applies to every predicate,
  including `Contains`, `None` and `Intro`. `pod2.md` allows that as written; if only
  value-level predicates were meant, the circuit is wider than the intent.
