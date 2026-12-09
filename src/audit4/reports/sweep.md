# Audit 4, area `sweep`: under-constrained witness sweep

Scope: every circuit-building file under `src/backends/plonky2/` at HEAD `e1f6ddb6`
(`circuits/{common,mux_table,utils}.rs`, `circuits/mainpod/mod.rs`, `recursion/circuit.rs`,
`primitives/merkletree/circuit.rs`, `primitives/signature/circuit.rs`,
`primitives/ec/{field,curve,bits,schnorr}.rs`, `primitives/ec/gates/*.rs`, `emptypod.rs`,
`mainpod/mod.rs`). Method: enumerate every place a free witness enters a circuit, and for each
one name the constraint that pins it or build a witness that exploits it.

**Result: I found no exploitable under-constrained witness at HEAD.** Every free value in the
MainPod, recursion, Merkle, signature and EC circuits is pinned by a constraint I could name
(site table in section 2). The sweep produced five Info items: two latent gaps in EC helper
gadgets that no current caller can reach (with PoCs), and three places where a witness is
deliberately loose and the looseness can't be used. Nothing here changes what a verifier accepts
for pod2 or for Digital Objects.

All paths are relative to the worktree
`/tmp/claude-1024/s/117719052484/scratchpad/audit4/wt-sweep`. Test command for everything below:

```
cd /tmp/claude-1024/s/117719052484/scratchpad/audit4/wt-sweep
CARGO_TARGET_DIR=/home/user/git/pod2/target CARGO_BUILD_JOBS=6 \
  cargo test --release --features mock --lib audit4:: -- --test-threads=2
```

Result: `test result: ok. 12 passed; 0 failed; 0 ignored; 0 measured; 525 filtered out`.

Files added (no non-audit source was changed apart from the `mod audit4;` line in `src/lib.rs`;
no visibility changes):

- `src/audit4/mod.rs`
- `src/audit4/sweep_01_ecaddxu_free_output_on_zero_denominator.rs`
- `src/audit4/sweep_02_biguint_single_element_bits.rs`
- `src/audit4/evidence_sweep_index_aliasing.rs`
- `src/audit4/evidence_sweep_lt_mask.rs`
- `src/audit4/evidence_sweep_ec_formulas.rs`

---

## 1. Findings

### sweep-1: `ECAddXuGate` leaves its output free when an addition denominator is zero; `linear_combination_point_gen` doesn't require a subgroup point

- **Severity:** Info (latent; not reachable from any current caller).
- **Invariant:** none broken today. If it were reachable it would break pod2.md's `PublicKeyOf`
  and `SignedBy` (both compute their point with this gadget).
- **Location:** `src/backends/plonky2/primitives/ec/gates/curve.rs:483-568`
  (`ECAddXuGate::eval_unfiltered`, same in `eval_unfiltered_circuit` L570) and
  `src/backends/plonky2/primitives/ec/curve.rs:580-635` (`linear_combination_point_gen`).
- **Mechanism.** Each of the gate's nine sub-steps (3 × double, +G, +p) is constrained in
  cross-multiplied form: `x3*z = sel*x + (1-sel)*x1*z` and `u3*t = sel*u + (1-sel)*u1*t`, where
  `[x, z, u, t] = add_homog(acc, addend)` is computed whether or not the selector bit is set.
  Nothing forces `z` or `t` to be invertible (every other division in the code base, `nnf_div`
  and `add_point`, does, with an inverse witness). Two addends give a zero:
  - `addend = (b/acc.x, acc.u)`: the sum is the point at infinity, `z = 0`, the first equation
    reads `0 = sel*x` and holds for any `x3` when `sel = 0`;
  - `addend = (b/acc.x, -acc.u)`: the `u` formula degenerates to `0/0` (`u = t = 0`), the second
    equation reads `0 = 0` and holds for any `u3`, **whatever the selector is**.

  Both addends are on the curve and outside the prime-order subgroup whenever `acc` is inside
  (`b` is a non-square, subgroup points have a non-square or zero `x`, so `x1*x2 = b` is
  impossible for two subgroup points). `linear_combination_point_gen` takes any `PointTarget`,
  doesn't assert `p.checked_in_subgroup` (it only copies the flag to the result) and marks the
  result `checked_on_curve: true`.
- **Concrete scenarios (PoC).**
  1. Circuit `r = 1*G + 0*p` with `p = (b/G.x, G.u)`. Honest witness generation gives `r = G`.
     Replacing the witness of the last gate row so that its final "+p" step outputs
     `x = [1,2,3,4,5]`, `u = G.u` gives a proof that verifies with public inputs
     `r = ([1,2,3,4,5], G.u)`.
  2. Circuit `r = 1*G + 1*p` with `p = (b/G.x, -G.u)`. A proof verifies with `r.u = [5,4,3,2,1]`,
     and another with `r.u = 7`, for the same `r.x`.
  3. Control: for `p ∈ {G, 2G, -G, 3G}` the same forged rows (either coordinate) are rejected,
     while the honest values written through the same forging path are accepted.
- **Why it isn't exploitable today.** Both callers pass a subgroup point: the constant `-G`
  (`circuits/mainpod/mod.rs:655`, `PublicKeyOf`) and a `pk` created by
  `add_virtual_point_target`, which runs `check_point_in_subgroup`
  (`circuits/mainpod/mod.rs:396`, `primitives/ec/curve.rs:672-676`, used at
  `primitives/ec/schnorr.rs:160`). The accumulator starts at the identity and the ecGFp5
  addition law has no zero denominator on the subgroup, so by induction every sub-step output
  is uniquely determined. `evidence_sweep_ec_formulas` samples the facts this relies on
  (no zero `z`/`t` and no `x1*x2 = b` on the subgroup, including `N+N`, `N+P`, `P+P`, `P+(-P)`;
  the two degenerate addends are outside the subgroup).
- **PoC:** `src/audit4/sweep_01_ecaddxu_free_output_on_zero_denominator.rs`, tests
  `poc_ecaddxu_output_is_free_when_denominator_is_zero`,
  `poc_ecaddxu_u_is_free_for_a_selected_step` and
  `control_forged_row_is_rejected_for_subgroup_point`. Result: all three pass.
- **DO affected:** no. **Pin `331a1145`:** same code (`primitives/ec/` is unchanged between the
  pin and HEAD), same latent gap, also unreachable.
- **Suggested fix:** `assert!(p.checked_in_subgroup)` at the top of
  `linear_combination_point_gen` and a doc comment on `ECAddXuGate` saying it is only sound
  for subgroup inputs. A constraint-level fix (inverse witnesses for `z`, `t`) isn't needed once
  the precondition is enforced.
- **Confidence:** high that the gap exists (PoC) and high that it is unreachable (two call
  sites, both checked).

### sweep-2: `field_elements_to_biguint` returns all-zero `bits` for a one-element input

- **Severity:** Info (latent; unreachable).
- **Invariant:** none broken today.
- **Location:** `src/backends/plonky2/primitives/ec/bits.rs:136-216`.
- **Mechanism.** The bit decomposition of the result is produced only inside the Horner
  `reduce` closure (by `normalize_biguint_limbs`). `Iterator::reduce` doesn't call the closure
  for a single-element iterator, so for `arr.len() == 1` the function returns the two limbs of
  `split_32_bit(x)` together with an empty bit vector that is then padded with constant
  `false`. The returned `BigUInt320Target` has `limbs = [lo, hi, 0, …]` and `bits = 0`.
- **Concrete scenario (PoC).** `field_elements_to_biguint(&[x])` with `x = 0x123456789abcdef0`:
  the circuit asserting all 320 bits are zero verifies, with public limbs
  `[0x9abcdef0, 0x12345678]`. A caller that used `.bits` of such a value as a scalar would
  multiply by zero.
- **Why it isn't exploitable today.** The only caller is `SignatureTarget::verify`
  (`primitives/ec/schnorr.rs:164`) with the 5-element hash output, and it only reads `.limbs`.
- **PoC:** `src/audit4/sweep_02_biguint_single_element_bits.rs`, tests
  `poc_single_element_biguint_has_zero_bits` and `control_two_element_biguint_bits_match_limbs`.
  Result: both pass.
- **DO affected:** no. **Pin `331a1145`:** same code, also unreachable.
- **Suggested fix:** derive `bits` from the final limbs in every case, or
  `assert!(arr.len() >= 2)`.
- **Confidence:** high.

### sweep-3: table indices are not range-checked against the array length (aliasing only)

- **Severity:** Info (gap exists, not exploitable).
- **Invariant:** none broken. Relevant one: "operations take earlier statements as arguments".
- **Location:** `src/backends/plonky2/circuits/common.rs:1731-1762` (`random_access_long`),
  `:1229-1241` (`IndexTarget::new_virtual`), used by `vec_ref` `:1764`, `vec_ref_projected`
  `:1788`, `vec_ref_small` `:1810`.
- **Mechanism.** `low + 64*high < len` is not enforced. plonky2's `random_access` pads a vector
  to a power of two with its **last element** and uses no gate at all for a 1-element vector.
  So: an index in `len..next_power_of_two(len)` reads the last element of its chunk; `high` is
  completely free when the array fits in one chunk but the `IndexTarget` was made for a longer
  table (the case for the first 64 rows of the statement table, `max_array_len = 89`); `low` is
  free for a 1-element last chunk (e.g. a 65-row prefix).
- **Why it isn't exploitable.** The value of an index is never used for anything except the
  lookup (I checked every use of `.low`, `.high`, `aux_index`, `input_pod_table_index`,
  `pub_insert_idx`, `custom_predicate_table_index` and the wildcard index). What soundness needs
  is "the returned row is an element of the slice that was passed", and that holds: callers pass
  the prefix `[..i]` of the statement table (`circuits/mainpod/mod.rs:1896-1898`), so an alias is
  still an earlier, verified row; the aux table, custom predicate table, input pod table and
  public-statement-root table contain only verified rows (padding rows are valid facts too).
- **Evidence:** `src/audit4/evidence_sweep_index_aliasing.rs` checks the circuit against an
  independent model for 19 `(len, max_array_len)` shapes (including the default-params tables:
  2, 8, 20, 24, 88/89, 95) and in-range, out-of-range and `p-1` values of `(low, high)`: every
  accepted pair returns the element the model predicts, always inside the array; every in-range
  index returns its own element. Result: passes; 654 `(low, high)` pairs were accepted, 376 of them out of range, and every
  pair the model rejects was rejected by the circuit.
- **DO affected:** no. **Pin `331a1145`:** same code, same conclusion.
- **Suggested fix:** none needed. A comment on `random_access_long` stating that out-of-range
  indices alias to in-range elements (and that callers must not give meaning to the index
  value) would keep future callers safe.
- **Confidence:** high.

### sweep-4: public-statement tree transitions don't constrain the key or the operation kind

- **Severity:** Info (documented in the code; not exploitable).
- **Location:** `src/backends/plonky2/circuits/mainpod/mod.rs:1820-1835` and
  `verify_public_statement_insertion_circuit` `:1696-1713`.
- **Mechanism.** Each public statement is added with a free `MerkleTreeStateTransitionProofTarget`
  whose `op` (insert/update/delete) and `op_key` are chosen by the prover; only
  `old_root == current sts_root` and `op_value == st_hash` are bound, and only when `is_pub`.
  A prover can therefore use arbitrary keys, overwrite an earlier public statement or delete
  one (including one inherited from pod 0).
- **Why it isn't exploitable.** Every value written into the tree is the hash of a statement
  verified in this pod (or already in pod 0's tree when it is extended, and then pod 0 must be
  a MainPod: `:1782-1786`). Update/delete can only remove statements. The Merkle transition
  circuit is deterministic for a given (old root, op, key, value), so no entry can appear that
  wasn't written. A consumer opens entries with an existence proof at key `[st_index,0,0,TAG]`
  (`:545-555`), so entries under other keys are merely unusable.
- **DO affected:** no. **Pin `331a1145`:** same structure.
- **Suggested fix:** none required; if a canonical layout is wanted, constrain `op == Insert`.
- **Confidence:** high.

### sweep-5: Schnorr `s` and `e` are not reduced modulo the group order

- **Severity:** Info (not exploitable).
- **Location:** `src/backends/plonky2/primitives/ec/bits.rs:272-275`
  (`add_virtual_biguint320_target`), `primitives/ec/schnorr.rs:152-167`.
- **Mechanism.** `s` and `e` are free 320-bit integers (ten 32-bit limbs, each `split_le(…, 32)`),
  not reduced modulo the group order `n`. `(s + n, e)` verifies whenever `(s, e)` does, and
  `e` is compared limb-by-limb with the canonical 320-bit encoding of the hash, so `e` itself is
  unique.
- **Why it isn't exploitable.** The signature is not part of the `SignedBy(msg, pk)` statement or
  of the aux query hash (`circuits/mainpod/mod.rs:685-699` hashes only `msg` and `pk`), so the
  extra freedom in `s` only makes the private witness malleable. For `PublicKeyOf` the secret
  key is range-checked: `sk <= n-1` (`circuits/mainpod/mod.rs:645-651`), so `sk` is unique.
- **DO affected:** no. **Pin `331a1145`:** same code.
- **Confidence:** high.

Known items rediscovered while sweeping (not re-reported): f06 (None vs Literal(0) / empty
container root), f07, G3, H2, H3, H4, H5.

---

## 2. Verified sound: the site table

"Free" means the value comes from `add_virtual_*`, a generator, or a gate output wire. For each
site: what the value has to be, and the constraint that makes it so.

### 2.1 plonky2 APIs with soundness contracts (read in the plonky2 checkout, rev `60e3236`)

| API | Contract | How pod2 meets it |
|---|---|---|
| `split_le(x, 64)` | Uses `BaseSumGate<2>` with 63 limbs per gate, so 64 bits also admit `x + p` | Only 64-bit use is `keypath_target` (`primitives/merkletree/circuit.rs:351`), followed by the canonicity check `high == 2^32-1 ⇒ low == 0` (`:354-358`) |
| `split_le(x, n)`, `range_check(x, n)`, `n ≤ 33` | Unique | All other uses are 32 or 33 bits (`common.rs:1537-1538,1544,1561,1593,1662`; `ec/bits.rs:242-243,301,311`) |
| `split_low_high(x, 32, 64)` | Two 32-bit halves, admits `x + p` | `split_32_bit` adds `(high - (2^32-1)) * quot == low` (`ec/bits.rs:218-224`), which forces `low == 0` when `high == 2^32-1` |
| `random_access(i, v)` | Index range-checked to the padded length; padding is the last element; no check for `len == 1` | See sweep-3; index values carry no meaning |
| `is_equal(a, b)` | Output fully determined (inverse-or-zero gadget) | Used as is |
| `BoolTarget::new_unsafe` | No constraint | Every use listed below |
| `conditional_assert_eq(c, a, b)` | `c*(a-b) == 0`; only meaningful if `c` is constrained | Every condition is a constrained boolean (table below) |
| `add_virtual_bool_target_safe` | Boolean-constrained | Used for `conjunction`, `existence`, `case_ii_selector`, `is_pub`, `extend_pod0_pub_statements`, `enabled`, `lt_mask` |
| `verify_proof` | Verifier data target is free | Hashed to `vd_hash` and bound by Merkle membership / intro normalization (2.6) |
| `add_simple_generator` | A generator constrains nothing | Every generator output listed below |
| `list_le_circuit(a, b, 32)` (plonky2-u32 `ComparisonGate`) | Range-checks both inputs chunk-wise, output determined | `sk` limbs are also 32-bit by `split_le`. The gate is not in `standard_gates`; it enters the recursion common data because the sizing circuit builds the inner circuit (`recursion/circuit.rs:495-499`) |

### 2.2 `src/backends/plonky2/circuits/common.rs`

| Site | Must be | Binding constraint |
|---|---|---|
| `CustomPredicateInBatchTarget::new_virtual` L698-716: free `index`, `self_predicate`, Merkle proof | `self_predicate` is the predicate at `index` of batch `id` | `verify_circuit` L718-722: key connected to `[index,0,0,TAG]`, `existence` connected to true, value connected to `H(self_predicate.flatten())`, `id = mtp.root` computed by `verify_merkle_proof_circuit`. The batch id is the Merkle root, so the entry is bound by collision resistance |
| `InputPodEntryTarget::from_flattened` L767: `new_unsafe(is_main)` | boolean | Only produced by `vec_ref_small` over entries whose `is_main` was `assert_bool`'d (`mainpod/mod.rs:1730-1731`); a random access returns one of them |
| `CustomPredicateVerifyEntryTarget::new_virtual` L879-893: free table index, `custom_predicate` entry, `args`, `op_args` | entry is a row of the custom predicate table; `op_args` are the statements the op references | `mainpod/mod.rs:618-624`: 4-element hash of the entry (id, index, predicate) connected to the table row read by `vec_ref`. `op_args` and the output statement are bound through the query hash (`:626-634`) that the operation recomputes from its own resolved args (`verify_custom_circuit` L980-996). `args` (wildcard values) are existential witnesses: free by design, the first `args_len` are published in the statement |
| `MerkleClaimTarget::from_flattened` L1044: `new_unsafe(existence)` | boolean | Not used in any circuit (claims are built with `From`, never read back from a table) |
| `CustomPredicateTarget::from_flattened` L1145: `new_unsafe(conjunction)` | boolean | Not reached with a free vector: predicates are created by `add_virtual_custom_predicate` (L1465-1474, `conjunction` safe bool) and compared by hash |
| `IndexTarget::new_virtual` L1229-1241 | an index | sweep-3 |
| `add_virtual_statement(with_pred = true)` L1384-1400: free `pred` and `pred_hash` | `pred_hash == H(pred)` | `pred_hash` is computed, not free, when `with_pred` (L1386-1389). With `false` the 4-element `pred_hash` is free and is the predicate identity itself; checkers compare it with constants or with computed hashes |
| `add_virtual_statement_tmpl` L1440-1462: free tag + data, free `pred` | if the tag says "predicate", `data == H(pred)` | `conditional_assert_eq(is_pred, data[i], pred_hash[i])` L1449; `is_pred` is `is_equal(tag, const)`. Whole template is bound by the predicate hash anyway |
| `add_virtual_custom_predicate` L1465-1474: `conjunction`, `args_len`, templates | the predicate in the batch | Bound by the entry hash against the batch Merkle root; `conjunction` is a safe bool; `args_len` only feeds `lt_mask` (length `max_statement_args` = 5), which rejects `args_len > 5` |
| `add_virtual_custom_predicate_entry` L1477-1483: free `id`, `index`, predicate | a table row | Hash-connected to the table (`mainpod/mod.rs:624`) |
| `select_bool` L1503: `new_unsafe(select(b, x, y))` | boolean | Select of two booleans by a boolean |
| `assert_i64` L1530-1539 | `[lo, hi, 0, INT_TAG]`, limbs < 2^32 | connects elements 2, 3; `range_check(·, 32)` on both limbs |
| `i64_is_negative` L1541-1546: `split_le(hi, 32)` | sign bit | Unique because callers `assert_i64` first (`mainpod/mod.rs:1060-1061, 1240-1242`) |
| `assert_i64_less_if` L1548-1577 | `x < y` as i64 when `b` | Dummy `(0, 1)` when `!b`; sign-aware swap; `range_check(y-1-x, 32)` on the deciding limb, exact for 32-bit limbs |
| `i64_wrapping_add` L1579-1599: `split_low_high(sum, 32, 33)` | limb and carry | 33-bit split of a value < 2^33: unique |
| `i64_add` L1601-1624 | sum without overflow | Overflow flag computed from the three sign bits and connected to zero inside the gadget (L1621) |
| `i64_mul` L1626-1700: `split_32_bit` of partial products, `range_check` L1662, `assert_one(no_overflow)` L1694 | product without overflow | Canonical splits (2.1): a product of 32-bit limbs is below 2^64 < 2p and the canonical split removes the `+p` alternative; the no-overflow flag is asserted inside the gadget |
| `random_access_long` L1731-1762 | element of `array` | sweep-3, `evidence_sweep_index_aliasing` |
| `vec_ref_projected` L1788-1808: free row L1797 filled by `TableGetGenerator` | the row whose hash is at index `i` | `H(row)` connected to the hash read by `vec_ref` (L1796-1800). Rows are fixed-length (statement: 44 elements), so no length ambiguity |
| `conditional_assert_eq_flattenable` L1850-1859 | — | Conditions passed are `is_pub` (safe bool), `split_leaf`/`preserve_sibling`/`check_opening` (computed booleans) |
| `lt_mask` L1873-1897: free mask filled by `LtMaskGenerator` | `mask[i] = (i < n)` | Safe bools, `sum == n`, `mask[i] - mask[i+1]` boolean (L1893): only the prefix mask of `n` satisfies them, and nothing does for `n > len`. `evidence_sweep_lt_mask` tries all 32 masks × `n ∈ 0..=6` plus non-boolean entries: passes |

### 2.3 `src/backends/plonky2/circuits/mainpod/mod.rs`

| Site | Must be | Binding constraint |
|---|---|---|
| `StatementCache::new` L100-215: op args via `vec_ref_projected` (L129) | earlier statements | Prefix slice `[..i]` (L1896-1898); row bound by hash. Every derived flag (`valid`, `is_reference`, `args_shape_ok[k]`) is computed with `is_equal`/`and`/`or`/`select`, no free value |
| Aux query hashes L265-376 | one hash per verified fact | Each starts with a distinct constant kind (1, 2, 3, 4, 6, 7, 8) and has a fixed length per kind (9, 13, 18, 35 elements), so a row of one kind can't satisfy a checker of another. Row 0 is the constant zero hash (`mux_table.rs:37-41`) |
| `SignedByTarget::new_virtual` L393-399: free `msg`, `pk`, `sig` | a valid signature | `verify_signature_circuit` with `enabled = true` (L676-682); `pk` is subgroup-checked (`ec/curve.rs:672-676`) |
| `OpenInputStatementTarget::new_virtual` L430-439: free pod index, siblings, `st_index`, `raw_statement` | a public statement of an input pod | `build_input_statement_region_circuit` L527-574: existence proof of `H(raw_statement)` at key `[st_index,0,0,TAG]` in the `sts_root` of the pod read by `vec_ref_small` (L544); then normalized with that pod's `is_main`/`vd_hash` (L559-565). `st_index` unranged: only selects the key |
| `append_container_proofs_…` L442-515 | each row is a verified Merkle fact | Proof circuits run unconditionally on every row; medium rows pick the Contains or NotContains hash by `existence` (safe bool, and the proof circuit binds it), transition rows pick the delete hash by `is_equal(op, 2)` |
| Custom predicate verify rows L606-636 | output statement of a satisfied predicate | `make_custom_statement_circuit` (below) + entry hash connected to the batch table (L624) |
| `PublicKeyOf` rows L639-670: free `sk` (320-bit) | `pk = sk * (-G)`, `sk < n` | `list_le_circuit(sk, n-1)` + `assert_one` L645-651; `linear_combination_point_gen` with a constant subgroup point (sweep-1 precondition holds); hash of `(pk, sk)` under kind 7 |
| `SignedBy` rows L673-703 | valid signature for `(msg, pk)` | `verify_signature_circuit`: `enabled*verified - enabled == 0` with `enabled = true` (`signature/circuit.rs:62-67`) |
| `verify_operation_circuit` L719-835 | the op proves the statement | `any(op_checks)` asserted to 1 (L830-831). Each checker ANDs `op_type == its code`, `output_statement_ok` and its relation, so a checker can only fire for its own op code. Aux lookups (L753) return a table row hash that the checker compares with its own recomputation |
| Native op checkers L841-1385 | pod2.md semantics | Value args come from `first_n_args_as_values::<N>` with `N = NativePredicate::arity()`; Int ops `assert_i64` every operand at HEAD (L1060-1061, 1179-1180, 1210-1211, 1240-1242; results are computed by gadgets that output `[lo, hi, 0, TAG]` or asserted). The asserts are unconditional, but the operands are `select`ed to dummies when the op code doesn't match. Pin `331a1145` lacks the Sum/Product/Max asserts (known: f05) |
| `make_statement_arg_from_template_circuit` L1396-1428: `vec_ref_small(args, first_index)` | wildcard value | Index forced to 0 unless the template arg is a wildcard kind (L1413-1415); aliasing reads an in-range wildcard (8 wildcards = power of two, so no padding either) |
| `make_predicate_from_template_circuit` L1430-1448 | predicate hash or wildcard value | Same lookup; BatchSelf / self-hash normalized against the entry's batch id |
| `make_custom_statement_circuit` L1477-1538: `lt_mask(args_len)`; `new_unsafe(select(…))` L1529; `assert_one` L1535 | AND: every template matches its op arg; OR: at least one does | Select of two computed booleans by `conjunction` (safe bool); asserted. Unused template slots are `None` (AND, matches the None row) or `False` (OR, no op can produce it). Output args are `mask[i] ? wildcard[i] : None`. Only the first 5 of the 6 op args are compared with templates (`max_custom_predicate_arity` = 5); the sixth is an unused reference to an earlier statement |
| `normalize_statement_circuit` L1541-1557 | intro pods contribute only `Intro(vd_hash)` or `None` | `is_intro = !is_main`; non-None statements get the predicate replaced by `Intro(vd_hash of that pod)`. Args pass through (known: G3, f07) |
| `normalize_st_tmpl_circuit` L1561-1624 | BatchSelf resolved to the batch id | Computed with `is_equal`/`select` only |
| `build_custom_predicate_table_circuit` L1629-1663 | table of `H(id, index, predicate)` | Each row from `CustomPredicateInBatchTarget::verify_circuit` (2.2). Padding rows must also be valid batch members |
| `verify_public_statement_insertion_circuit` L1696-1713 | root chain | `vec_ref_small` over verified transitions; `is_pub ⇒ old_root == sts_root ∧ st_hash == entry.st_hash`; new root selected by `is_pub`. See sweep-4 |
| Input pods L1725-1771: `new_unsafe(is_main)` L1730 | boolean from the inner proof's public input | `assert_bool` L1731. `vd_mt_proof.root` connected to `vds_root` (L1742); `is_main ⇒ vd_hash == vd_mt_proof.value` (L1744-1750), existence proof unconditional; inner `vds_root` connected to ours (L1759) |
| `extend_pod0_pub_statements` L1778-1796 | only a MainPod's tree may be inherited | `conditional_assert_eq(extend, pod0.is_main, 1)`; safe bool |
| `MainPodVerifyTarget::new_virtual` L2128-2193 | — | All free members are covered above: `vds_root` (connected to every input pod and every vd proof, and pinned by the verifier as a public input), `statements` (each verified by its op), `operations`, `statements_is_pub` (safe bools), `pub_insert_idx`, `sts_mt_proofs`, `custom_predicates`, `open_input_statements`, `aux_table_input` |
| Public inputs L2240-2243 | `[sts_root(4), vds_root(4), is_main(1)]` in this order | `sts_root` is the computed end of the root chain; `vds_root` free but tied as above; `is_main` is the constant `true`. Offsets match `PI_OFFSET_*` used when reading inner proofs (L1730, 1755-1765) |

### 2.4 `src/backends/plonky2/primitives/merkletree/circuit.rs`

| Site | Must be | Binding constraint |
|---|---|---|
| `MerkleClaimAndProofTarget::new_virtual` L136-150: root, key, value, `existence`, siblings, `case_ii_selector`, other leaf | a (non-)membership proof | `verify_merkle_proof_circuit` L58-134: `existence + case_ii` boolean (L86, so not both); case ii needs `other_key != key` (L96-98) and the other leaf on the same path; leaf hash uses flag 1, inner nodes flag 2, empty = 0; computed root connected to `root` (L130). Existence and non-existence for one key can't both verify against one root without a hash collision |
| `MerkleProofExistenceTarget::new_virtual` L237-246 | membership proof | `verify_merkle_proof_existence_circuit` L212-234, root connected L229 |
| `compute_root_from_leaf` L275-334: `new_unsafe(cur_selector)` L302 | "below the deepest non-empty sibling" | Running `select` of constants 0/1 by `is_equal`-derived booleans: boolean by construction, no free value |
| `keypath_target` L338-362: `split_le(element, 64)` | bits of the canonical key | Canonicity check L354-358 (2.1). Path bits are unique per key |
| `MerkleTreeStateTransitionProofTarget::new_virtual` L596-612: `op`, roots, `op_proof`, key, value, new siblings, `divergence_level`, `last_sibling_children` | a valid insert / update / delete | `verify_merkle_state_transition_circuit` L445-593: `op ∈ {0,1,2}` (L458-465); `op_proof.existence` connected to the proof type required by the op (L497); `op_proof.root` connected to the old or new root as the op requires (L513) and its key to `op_key` (L515); sibling arrays equal except at the split level (L552-558); split level needs equal path prefix and differing bit (L560-562); `divergence_level` connected to the computed deepest sibling (L569); deletion that lifts a leaf opens the last sibling with `last_sibling_children` (L579-590, the #577 fix; pin `331a1145` lacks it: known G2) |

### 2.5 `src/backends/plonky2/primitives/ec/` and `primitives/signature/circuit.rs`

| Site | Must be | Binding constraint |
|---|---|---|
| `conditional_zero` (`bits.rs:124-134`): free `quot` (generator) | `if_zero == 0 ⇒ then_zero == 0` | `if_zero * quot == then_zero`; `quot` is otherwise meaningless and unused |
| `field_elements_to_biguint` (`bits.rs:136-216`) | integer value of 5 field elements | Each element canonically split (`split_32_bit`), Horner with carries normalized by `normalize_biguint_limbs` (L286-304; carry splits are < 64 bits and unique). One-element case: sweep-2 |
| `split_low_high_with_bits` (`bits.rs:226-250`): free `low`, `high` (generator) | limbs of `x` | `split_le` on both + `x == low + 2^n * high`; total width ≤ 63 bits at every call site |
| `add_virtual_biguint320_target` (`bits.rs:272-275`): 10 free limbs | 320-bit integer | Each limb `split_le(·, 32)` (`biguint_limbs_to_bits` L306-313); see sweep-5 |
| `nnf_mul` (`field.rs:~214-245`), `NNFMulGate` (`gates/field.rs:188-310`) | product in GF(p^5) | 5 constraints `out - a*b = 0` (degree 2), output wires fully determined |
| `nnf_div` (`field.rs:247-261`): free `y_inv` (generator) | `x / y` | `y * y_inv == 1` enforced, so `y != 0` and the inverse is unique |
| `add_virtual_point_target_unsafe` (`curve.rs:669-671`) | — | Only used inside `add_virtual_point_target` (L672-676) and for the square-root witness (L802), both followed by checks |
| `check_point_on_curve` (`curve.rs:784-794`) | curve equation | `x == u^2 * (x*(x+2) + b)` connected |
| `check_point_in_subgroup` (`curve.rs:796-816`): free `sqrt` point (generator) | `p` in the prime-order subgroup | `sqrt` on curve; `add_point(sqrt, sqrt)` connected to `p` on **both** coordinates. A double of any curve point is in the subgroup (`evidence_doubles_are_in_subgroup`) |
| `add_point` (`curve.rs:690-719`), `ECAddHomogOffsetGate` (`gates/curve.rs:105-212`) | group addition | Asserts `checked_on_curve` at build time; gate outputs the homogeneous `[x, z, u, t]` (determined), then `nnf_div` forces `z`, `t` invertible |
| `linear_combination_point_gen` (`curve.rs:580-635`), `ECAddXuGate` (`gates/curve.rs:457-702`) | `a*G + b*p` | Determined for subgroup `p`; sweep-1 otherwise. Selector wires are `BoolTarget`s from `split_le` or constants; the top window pads with constant zero |
| `SignatureTarget::verify` (`schnorr.rs:152-167`) | Schnorr check | `r = s*G + e*pk`; `e' = H(r.u ‖ msg)` (5 outputs) → `field_elements_to_biguint`; all 10 limbs compared with `is_equal_slice`. `r.u` alone identifies a subgroup point. Missing pk in the hash: known H3 |
| `verify_signature_circuit` (`signature/circuit.rs:53-69`): `enabled` | signature valid if enabled | `enabled*verified - enabled == 0`; `enabled` is a safe bool (L74) or the constant true in the MainPod |

### 2.6 `recursion/circuit.rs`, `emptypod.rs`, `circuits/mux_table.rs`, `circuits/utils.rs`, `mainpod/mod.rs`

| Site | Must be | Binding constraint |
|---|---|---|
| `build_targets` (`recursion/circuit.rs:234-280`): free verifier data L243, free proofs L248 | proofs of circuits in the vd set (or intro pods) | `verify_proof` L249 against the free verifier data; `hash_verifier_data_gadget` (L593-604) hashes the whole verifier data (cap + circuit digest, fixed length) into `verifier_data_hash`, which the MainPod binds by vd-set membership when `is_main` and by `Intro(vd_hash)` normalization otherwise. The common data is a build-time constant |
| `VerifiedProofTarget::add_virtual` (`recursion/circuit.rs:57-65`) | — | Used only in the build-time dummy/sizing circuit (L495), not in a proving circuit path with meaning |
| Recursive public inputs | inner circuit's only | The recursion wrapper registers none of its own; the inner circuit's 9 are the proof's public inputs |
| `EmptyPodVerifyTarget::new_virtual` (`emptypod.rs:55-59`): free `vds_root` | any | Public input; a consumer connects it to its own `vds_root`. `sts_root` constant, `is_main` constant false (L66-76) |
| `MuxTableTarget::get` (`mux_table.rs:53-58`) | a table row | `vec_ref` (sweep-3). `TableGetGenerator` is only a generator; its output is bound by hash in `vec_ref_projected` |
| `circuits/utils.rs`, `mainpod/mod.rs` | — | No witness-introducing code (gate measuring helpers; native prover / witness assignment) |

Custom gates: `NNFMulGate`, `ECAddHomogOffsetGate` and `ECAddXuGate` each have matching
`eval_unfiltered` / `eval_unfiltered_circuit` (the crate's own `test_eval_fns` / `test_low_degree`
tests cover this), their declared degrees (3, 4, 6) bound the constraint degrees I derived by
hand, and all three are listed in `standard_gates`, so they are part of the recursion common
data.

---

## 3. Not covered / open questions

- **plonky2 internals.** I read the gadget code for the APIs in 2.1, not the verifier, FRI, or
  the recursive verifier gadget. `ComparisonGate` (plonky2-u32) I read at the level of its
  constraints, without re-deriving `eval_unfiltered_circuit`.
- **Full-circuit proving.** No default-params MainPod proof was run (memory budget). All PoCs
  and evidence are gadget-level. The claims in 2.3 about the full circuit come from reading.
- **ecGFp5 completeness** is taken from the curve's design and sampled
  (`evidence_sweep_ec_formulas`, about 2,000 point pairs), not proven here.
- **Native code, the compiler / frontend, serialization and the DO wrapper** are outside this
  sweep. Statements such as "the verifier recomputes `sts_root` from the claimed public
  statements" are assumptions about native code owned by other areas.
- **Open question for the fix list:** sweep-1 is one `assert!` away from being closed for good;
  I'd add it even though nothing reaches the gap today.
