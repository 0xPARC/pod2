# Area `arith`: value-level native operations and their gadgets

Audited: pod2 `e1f6ddb6` (worktree `/tmp/claude-1024/s/117719052484/scratchpad/audit4/wt-arith`),
plonky2 `60e32369`, plonky2-u32 `0e1346c`. Compared with DO's pin `331a1145` where relevant.

**Result: no soundness break found in Equal, NotEqual, Lt, LtEq, Sum, Product, Max or Hash on
HEAD.** The f05 fix is complete. Two Info-level findings, neither of which makes a false
statement provable. DO's pin still has f05 (known: f05 / G2); `circuits/common.rs` is
byte-identical between the pin and HEAD.

Files, all under `src/audit4/` in the worktree:

| File | What |
|---|---|
| `arith_01_noncanonical_hex_limbs.rs` | PoC, arith-1 |
| `arith_02_hash_domain_overlap.rs` | PoC, arith-2 |
| `evidence_arith_differential.rs` | circuit accepts iff spec true, about 3,900 proved cases |
| `evidence_arith_witness_faults.rs` | witness-generator fault injection on the i64 gadgets |

Run everything (9 tests pass, about 2 minutes, the differential test uses many cores):

```
cd /tmp/claude-1024/s/117719052484/scratchpad/audit4/wt-arith
CARGO_TARGET_DIR=/home/user/git/pod2/target CARGO_BUILD_JOBS=6 \
  cargo test --release --features mock --lib audit4:: -- --test-threads=2
```

Non-audit source changed: only the `#[cfg(test)] mod audit4;` line in `src/lib.rs`. No
visibility changes.

## 1. Findings

### arith-1 (Info): hex and JSON decoding of `Hash` / `RawValue` accept limbs `>= p`

- **Invariant**: none of `pod2.md` breaks. It is an encoding-uniqueness issue in the native
  layer, the same class as H1 but in pod2's own decoders.
- **Location**: `src/middleware/basetypes.rs:264` (`Hash::from_hex`, used by
  `RawValue::from_hex` at `:156`), `src/middleware/serialization.rs:27`
  (`deserialize_field_tuple`, the serde decoder of every `Hash` and `RawValue`). Encoders
  print the internal `u64`: `basetypes.rs:131`, `:187`, `serialization.rs:7`.
- **Mechanism**: each limb is built with `F::from_canonical_u64(u64)` with no `< p` check.
  plonky2 only `debug_assert!`s, stores the `u64` as given, and compares and hashes the
  canonical value. The encoders print `limb.0`.
- **Concrete case**: limb 0 = 5 written as `0000000000000005` or as `ffffffff00000006`
  (`5 + p`). Both decode to equal `Hash`es (same `==`, same std hash, same Poseidon hash) that
  re-encode to different strings. `{"Untyped":"ffffffff00000000…ffffffff00000006"}` decodes to
  a `Value` equal to the Int 5 and serializes back in the shifted form. In debug builds the
  same input panics.
- **PoC**: `src/audit4/arith_01_noncanonical_hex_limbs.rs`,
  `cargo test --release --features mock --lib audit4::arith_01 -- --test-threads=2`: 2 passed.
- **DO**: not on the verification path (`parse_blob` has its own reader, whose equivalent gap
  is H1). DO wraps these functions in `libs/payload/src/lib.rs` (`decode_hash_hex`,
  `encode_hash_hex`) and uses the hex string as a file name
  (`libs/driver/src/transactions.rs`) and for display, so a hash that arrives non-canonical
  prints non-canonically. `hash_to_db_bytes` is canonical. Same code at `331a1145`.
- **Fix**: reject limbs `>= F::ORDER` in both decoders; print `to_canonical_u64()`.
- **Confidence**: high (tested). Impact is low.

### arith-2 (Info): `Hash(a, b, c)`, predicate hashes and short strings share one hash domain

- **Invariant**: "Hash a b c iff c = hash(a, b)" still holds. This answers the brief's
  question on domain separation; nothing breaks.
- **Location**: `src/backends/plonky2/circuits/common.rs:1723` (`hash_values`),
  `src/middleware/basetypes.rs:220`; `common.rs:440` (`PredicateTarget::hash`);
  `basetypes.rs:288` (`hash_str`). All are plain `hash_no_pad`, which also gives one digest to
  an input shorter than 8 elements and to its zero-extension.
- **Mechanism and cases**:
  - `Hash(a, b, c)` is provable with `c` = the hash of any predicate, by splitting the
    predicate's 8 elements: for a custom predicate `a = [3, id0, id1, id2]`,
    `b = [id3, index, 0, 0]`; for `Native(Equal)` `a = [1, 2, 0, 0]`, `b = 0`.
  - The string `"\x01\0\0\0\0\0\0"` has the same raw value as `Predicate::Native(False)`.
  - **Not** reachable: Merkle leaf and node hashes use `hash_with_flag` (capacity 1 or 2,
    `primitives/merkletree/mod.rs:797-809`), so `Hash` can't produce a container root, a batch
    id or a statements root. Statement hashes take 44 elements; aux query hashes start with a
    kind tag and are at least 9 elements.
- **PoC**: `src/audit4/arith_02_hash_domain_overlap.rs`,
  `cargo test --release --features mock --lib audit4::arith_02 -- --test-threads=2`: 2 passed.
- **DO**: no impact found. txlib binds a wildcard predicate to an object's `type` field but
  never constrains that value with `Hash`. It would matter to a predicate author who uses
  one wildcard both as a called predicate and as a `Hash` result. Same code at `331a1145`.
- **Fix** (optional): give predicate hashes and the `Hash` operation distinct domain tags, as
  the Merkle tree does.
- **Confidence**: high (tested).

### Known items seen again

- **known: f05 / G2**. At `331a1145` Sum, Product and Max don't call `assert_i64`. I
  confirmed this is what my differential test catches: with the five `assert_i64` lines of
  the fix removed from HEAD, `circuit_accepts_iff_spec_true` fails at once with cases such as
  `Sum(EMPTY, 3, 3)` and `Sum([5, 0, 0, 1], -3, 2)`. In `Sum(dur, 1, old.durability)` (the
  SDK's decrement pattern, `libs/sdk/src/tests.rs:557`) elements 2 and 3 of `dur` are free at
  the pin, so a prover can write a non-Int value into the new state. Later `Gt`/`Lt` on it
  fail (those always had `assert_i64`), so I see self-bricking, not a false `TxFinalized`. No
  new consequence found.

## 2. Verified sound (HEAD)

Notation: a value is 4 field elements. Int = `[lo, hi, 0, p-1]`, `lo, hi < 2^32`
(`basetypes.rs:109-117`). Paths are under `src/backends/plonky2/`.

**Operand resolution** (`circuits/mainpod/mod.rs:139-173`, shared by all eight operations).
Operand `i` is a literal iff the op argument is the `None` statement and the statement arg's
upper 4 elements are zero; it is an entry iff the op argument is a `Contains` whose three args
are values and the statement arg's upper half is nonzero. The value is the statement arg's
lower half, or the `Contains` value. `args_shape_ok[k]` (`:186-206`) forces each output arg to
equal the literal or `(root, key)`, and every arg from `k` on to be `None`. So `Literal(root)`
can't pass for `AnchoredKey(root, 0)`, and no extra args survive. Tested in
`malformed_operand_shapes_are_rejected`.

**Equal / NotEqual** (`mainpod/mod.rs:997-1026`). `is_equal_slice` over all 4 elements
(`common.rs:1514`); `op_args_ok = (equal == eq_op)`. plonky2 `is_equal`
(`gadgets/arithmetic.rs:364`) constrains `equal * diff = 0` and `diff * inv = 1 - equal`, so
`equal` is forced both ways. Each op code is tied to its own predicate (`:1004-1013`).
NotEqual(a, a) and Equal(a, b), a != b, are unprovable for any encoding and through entries.

**Lt / LtEq** (`mainpod/mod.rs:1030-1079`). Operands are replaced by 0 and 1 when the op and
predicate don't match, then `assert_i64` runs unconditionally on both (`:1060-1061`,
`common.rs:1530`: element 2 = 0, element 3 = tag, both limbs 32-bit range-checked). In
`assert_i64_less_if` (`common.rs:1548`): the sign is bit 31 of a 32-bit `split_le` of `hi`;
operands are swapped when signs differ; then it compares `hi` if they differ, else `lo`, by
range-checking `y - 1 - x` to 32 bits. With limbs below 2^32 a negative difference is at least
`p - 2^32`, so it fails. LtEq skips the comparison only when the two values are equal.

**Sum** (`mainpod/mod.rs:1162-1191`). `assert_i64` on both summands (`:1179-1180`).
`i64_wrapping_add` (`common.rs:1579`) splits each limb sum, below 2^33, with
`split_low_high(_, 32, 33)`: low is 32 bits, carry 1 bit, recomposition is connected, so the
split is unique. `i64_add` (`:1601`) forbids same-sign operands with a different-sign result.
The result arg must equal `[r0, r1, 0, tag]` on all 4 elements, so it is an Int. Overflow is
unprovable, like the native `checked_add`.

**Product** (`mainpod/mod.rs:1193-1222`, `common.rs:1626`). `assert_i64` on both factors.
Absolute values come from the two's-complement negation (unique splits as above). The three
limb products are below `p` as integers and are split with `split_32_bit`
(`primitives/ec/bits.rs:218`: 32+32 bits, and `low = 0` when `high = 2^32-1`, so the split is
canonical). `x0*y1` and `x1*y0` must be below 2^32, `x1*y1 = 0`, and the upper limb is
range-checked: the magnitude is exact and below 2^64. It must be below 2^63, or equal 2^63
with a negative sign. `MIN * 1`, `-2^62 * 2`, `2^32 * -2^31` are provable; `MIN * -1` is not.

**Max** (`mainpod/mod.rs:1224-1266`). `assert_i64` on all three (`:1240-1242`), including the
all-equal case. `c` must equal `a` or `b`; unless all are equal, the other one must be `< c`.

**Hash** (`mainpod/mod.rs:1081-1101`). `c` is compared on 4 elements with
`hash_n_to_hash_no_pad(a ‖ b)`, the same permutation call as the native `hash_values`.

**f05 fix completeness.** Entries: the asserts are on the resolved values, whatever their
source. Gated off: the operands are replaced by constants before the unconditional asserts,
so other rows are unaffected. Result operand: constrained to a well-formed Int in Sum and
Product, asserted in Max.

**No range check rests on a generator.** `range_check` is `split_le` on `BaseSumGate<2>`
(63 limbs with this config, each constrained to {0, 1}, the sum copy-constrained, unused
limbs connected to zero). `split_low_high` connects the recomposition. Every `BoolTarget` in
these gadgets comes from `is_equal`, a gate limb, or and/or/not of those. `lt_mask`
(`common.rs:1873`) uses safe bools, sum = n, non-increasing.

**Evidence.**
- `evidence_arith_differential.rs`: 400 cases per predicate. A quarter or more of the
  operands are malformed (limbs `>= 2^32` or "negative", regrouped `(lo + 2^32, hi - 1)`,
  wrong tag, nonzero third element, empty value, random). Results include the wrapped overflow, limb-wise field
  arithmetic and malformed encodings. A quarter of the operands go through entries. Zero
  disagreements with an oracle written from the spec. A second test crosses 9 op codes with 8
  predicates: a statement is accepted only through its own operation.
- `evidence_arith_witness_faults.rs`: for `assert_i64_less_if`, `i64_add`, `i64_mul` and
  `lt_mask`, each witness generator is wrapped to return a wrong value (`±1`, `±2^32`,
  regrouped limbs, the split of `value + p`), later generators run on top of it, and the
  witness is checked against every gate constraint. 541,487 faulted runs; no false claim is
  ever satisfied. 2,564 of the runs were also proved and verified, agreeing with the
  evaluator. Faults accepted on true claims are only `is_equal`'s inverse and plonky2's
  random filler wires. Check of the harness itself: changing the carry split back to 64 bits
  makes the addition and multiplication tests fail (`0 + 0 = 2^32` style claims).

**Completeness.** I found no true statement the circuit rejects (the differential test checks
that direction too, including MIN/MAX boundaries), so no liveness issue from this area.

## 3. Not covered / open questions

- The fault injection covers the gadgets, not the whole operation row: the glue in
  `verify_*_from_entries_circuit` and `StatementCache` was reviewed by hand and tested only
  with honest generators. Running it on `verify_operation_circuit` needs that function and
  `StatementWithHash` to be `pub(crate)`; I didn't change non-audit source. It also faults
  one generator at a time.
- `vec_ref_projected` / `TableGetGenerator`, `random_access_long` and `MuxTableTarget`: read,
  nothing found (out-of-range indices alias the last element or fail; the projected row is
  bound by its hash), but not tested here; I assumed area `table` owns them.
- plonky2-u32 `list_le_circuit` / `ComparisonGate` (used only for `sk < group order`,
  `mainpod/mod.rs:645`): not audited beyond reading the wrapper.
- DO's `LtEqU256` intro pod (`libs/intro-pods/lt-eq-u256-pod`): I read `assert_lt_eq` and
  `value_to_32b_limbs`; the 64-bit split is made canonical by comparing with `p - 1` and the
  comparison looks sound. No test written; `vdfpod` not read.
- I did not check whether any deployed SDK (Rhai) guard relies on Sum/Product/Max alone to
  type a prover-chosen value at the pin; that is where f05 would become an application bug.
- The native layer was checked only for agreement with the circuit on the eight operations.
