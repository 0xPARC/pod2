# Area `ec`: elliptic-curve and signature primitives

Worktree: `/tmp/claude-1024/s/117719052484/scratchpad/audit4/wt-ec` (HEAD `e1f6ddb6`).

**Result: no way found to prove a false `PublicKey` or `SignedBy` statement in the MainPod**, on
HEAD or on DO's pin `331a1145`. The files under `primitives/ec/` and `primitives/signature/` are
byte-identical between the two (`git diff 331a1145 HEAD` is empty for them), and the
PublicKey / SignedBy parts of `circuits/mainpod/mod.rs` are unchanged.

Two Info findings, both with PoCs, and one evidence file. None affects DO: no txlib or SDK
predicate uses `SignedBy` or `PublicKey`. The custom gates are still part of the MainPod
circuit DO verifies (default params have 3 PublicKey and 5 SignedBy rows), so their
base-versus-recursive evaluation was checked too.

Run everything with:

```
cd /tmp/claude-1024/s/117719052484/scratchpad/audit4/wt-ec
CARGO_TARGET_DIR=/home/user/git/pod2/target CARGO_BUILD_JOBS=6 \
  cargo test --release --features mock --lib audit4:: -- --test-threads=2
```

Result: 12 tests pass (3 in `ec_01`, 3 in `ec_02`, 6 in `evidence_ec`).

No non-audit source was changed, apart from the `#[cfg(test)] mod audit4;` line in `src/lib.rs`.

## 1. Findings

### ec-1 (Info, hardening): `ECAddXuGate` leaves an output coordinate free for a point outside the subgroup, and nothing asserts the precondition

- **Invariant at stake:** "SignedBy msg pk iff verify_sig(msg, pk, sig)". It holds in the
  MainPod today; this finding is about what keeps it true.
- **Location:**
  - `src/backends/plonky2/primitives/ec/gates/curve.rs:509` (`select_and_add_constraint`) and
    `:610` (its recursive version);
  - `src/backends/plonky2/primitives/ec/curve.rs:580` (`linear_combination_point_gen`);
  - `src/backends/plonky2/primitives/ec/schnorr.rs:152` (`SignatureTarget::verify`).
- **Mechanism:**
  - The gate constrains each step as `x3·Z = sel·X + (1−sel)·x1·Z` and
    `u3·T = sel·U + (1−sel)·u1·T`, with no inverse witness for `Z` or `T`.
  - The (x, u) formulas are complete on the subgroup `G`, but not on the whole curve. For a
    curve point `P` and `Q = P + N = (b/x, −u)` (on the curve, in the other coset), `T = U = 0`.
    The `u3` constraint becomes `u3·0 = 0` whatever the selector is, so `u3` is free even when
    the addition isn't selected.
  - `linear_combination_point_gen` accepts any `PointTarget`. It doesn't assert
    `checked_in_subgroup` or `checked_on_curve` (`add_point` and `connect_point` do assert
    theirs), and it marks its result `checked_on_curve: true`.
- **Concrete scenario** (a caller that only does `check_point_on_curve` on the key):
  - public key `y = G + N`, i.e. `(b/G.x, −G.u)`;
  - pick any `u*`, set `e = H(u* ‖ msg)`, retry until `e` is even; set `s = 1 − e mod n`;
  - before the last "add y" step the accumulator is `G`, the degenerate partner of `y`. The step
    isn't selected, `x3` stays `G.x`, and the prover sets `u3 = u*`;
  - the circuit sees `R.u = u*` and `e == H(R.u ‖ msg)`, so `verify` returns true for a
    signature the native verifier rejects.
- **PoC:** `src/audit4/ec_01_xu_gate_needs_subgroup_points.rs`
  - `poc_gate_row_accepts_any_u_for_non_subgroup_point`: one gate row, all 90 constraints hold
    for five different output `u` values.
  - `poc_forged_signature_verifies_with_on_curve_only_public_key`: a full proof. The verifier
    circuit is built with the library's `SignatureTarget::verify`; the prover's circuit has
    identical `verifier_only` and `common` data and differs in one witness generator. The forged
    proof is accepted by the unmodified circuit's verifier data.
  - `control_subgroup_point_row_rejects_a_changed_u`: the same row with a subgroup point is
    rejected.
  - Command: `cargo test --release --features mock --lib audit4::ec_01 -- --test-threads=2`,
    3 passed.
- **Reachability:** none in pod2. The only callers pass subgroup points:
  `SignedByTarget::new_virtual` (`circuits/mainpod/mod.rs:396`) uses `add_virtual_point_target`,
  and PublicKey (`:655`) uses a constant. Even if reached, the forgeable keys are ones the
  attacker builds (`t·G + N` with `t` known), so the gain would be limited.
- **DO:** not affected. `331a1145` has the same code.
- **Suggested fix:** `assert!(p.checked_in_subgroup)` in `linear_combination_point_gen`, derive
  the result's `checked_on_curve` from the input, and document on `ECAddXuGate` that it is only
  sound for subgroup points.
- **Confidence:** high (proof-level PoC; exhaustive toy-curve check of which pairs degenerate).

### ec-2 (Info): the raw `Value` of a secret key isn't domain-separated from other values

- **Invariant at stake:** none broken. "PublicKey sk pk iff pk = pub_key(sk)" is about raw
  values and still holds.
- **Location:** `src/middleware/mod.rs:183-184` (`RawValue::from(&TypedValue)`),
  `src/backends/plonky2/circuits/mainpod/mod.rs:656-659` (`sk_hash`, `pk_hash`),
  `src/backends/plonky2/primitives/ec/curve.rs:79` (`ec_field_from_bytes`).
- **Mechanism:** a public key is `H(x ‖ u)`, a secret key is `H(10 limbs)`, a string is `H` of
  its bytes packed 7 per element. All are the same unpadded Poseidon over a bare list, with no
  type tag.
  - `SecretKey(0)` and its public key (the identity) are both `H(0^10)`. So `PublicKey(X, X)` and
    `Equal(sk, pk)` are true for `X = H(0^10)`. Every MainPod's aux table has that row, because
    the PublicKey padding uses `sk = 0`.
  - A 66-byte string made of "4 text bytes + 3 NUL bytes" chunks has the same raw value as the
    secret key with those limbs, so `PublicKey("abcd\0\0\0…", pk)` is provable.
  - Separately, `Point::from_str` doesn't reject 8-byte chunks `≥ p`. In release builds a public
    key has several base58 encodings; in debug builds the `debug_assert` in
    `from_canonical_u64` panics (f10 class).
- **Impact:** only for an application that reads a type guarantee into a PublicKey argument. A
  public key can't be made to collide this way: its 10 coordinates would all have to be small.
- **PoC:** `src/audit4/ec_02_key_value_encodings_overlap.rs`,
  `cargo test --release --features mock --lib audit4::ec_02 -- --test-threads=2`, 3 passed.
- **DO:** not affected (no PublicKey / SignedBy, no pod2 JSON). Same on `331a1145`.
- **Suggested fix:** prefix the hashed lists with a per-type tag, as the aux query hashes already
  do; reject non-canonical chunks in `ec_field_from_bytes`.
- **Confidence:** high.

### Rediscovered

- known: H3. The challenge is `H(R.u ‖ msg)` with no public key (`schnorr.rs:162`, `:291`). The
  subgroup has prime order, so the identity is the only structurally weak key. Keys with a
  public discrete log are weak in the obvious way; note that `SignedBy::dummy()` and the
  examples use `sk = 1`, and that padding puts `SignedBy(0, pub_key(1))` in every MainPod.
- known: H6 and f11. Native `Signature::verify` panics or misbehaves on keys outside the
  subgroup, and `s` isn't reduced. `s` and `e` are 320-bit witnesses and `n` has 319 bits, so
  `s + n` also verifies, natively and in-circuit. It is witness-only.
- A native/circuit difference in the harmless direction: native `verify` can return true for a
  key `pk + N` outside the subgroup when `e` is even; the circuit can't prove it.

## 2. Verified sound

Evidence file: `src/audit4/evidence_ec_curve_and_gates.rs`
(`cargo test --release --features mock --lib audit4::evidence_ec -- --test-threads=2`, 6 passed).

### Custom gates (`gates/field.rs`, `gates/curve.rs`)

- **Base versus recursive evaluation:** read side by side for all three gates; they build the
  same polynomials in the same order.
  - `NNFMulGate`: `eval_unfiltered` (`gates/field.rs:216`) versus `nnf_mul_ext` (`:387`), with
    `W = 3` on the wrap-around terms.
  - `ECAddHomogOffsetGate`: `add_homog_offset` (`curve.rs:321`) versus
    `ec_target_add_homog_offset` (`gates/curve.rs:850`).
  - `ECAddXuGate`: 9 blocks of 10 constraints in both (`:555-565` and `:661-671`), same wire
    offsets, same selector indices, generator constants embedded the same way.
  - The repo's `test_eval_fns` / `test_low_degree` tests for the three gates pass (6 tests,
    `--lib primitives::ec::gates`).
- **Counts and degrees:** `num_constraints` matches what both evaluators return (5·ops, 20·ops,
  90), so no constraint is dropped by the `zip` in `eval_filtered_circuit`. Declared degrees
  (3, 4, 6) match the formulas.
- **Wires:**
  - `NNFMulGate` has 5 ops × 15 wires and `ECAddHomogOffsetGate` 2 ops × 40 wires, all routed,
    no wire shared between slots. An all-zero unused slot satisfies the constraints.
  - `ECAddXuGate` has one op per row: inputs 0..26 and outputs 26..36 are routed, the 80
    intermediate wires don't overlap.
  - Every wire the gadget code reads is an output constrained by the gate.
- **Third-party `ComparisonGate`** (plonky2-u32 `0e1346c`, used by `list_le_circuit` for
  `sk ≤ n−1`): base and recursive evaluators match; chunks are range-checked; `chunks_equal` is
  forced to the right boolean.

### Field gadgets (`field.rs`)

- `nnf_mul` connects both operands and returns the gate output (`:218`).
- `nnf_div` (`:247`) constrains `y_inv·y = 1`, so a zero denominator is unprovable, then returns
  `x·y_inv`. There is no square-root or is-square gadget.
- Limbs are plain field elements; nothing depends on a limb's integer range.

### Curve gadgets (`curve.rs`)

- **Representation:** affine `(x, u = x/y)`, identity `N = (0,0)`.
- **On-curve check** (`:787`): `x = u²(x(x+2) + b)`. Its solutions are exactly the affine curve
  points (toy curves, exhaustive).
- **Subgroup check** (`:799`): `p = S ⊞ S` for a witness `S` on the curve, with invertible
  denominators. The formulas compute `P1 + P2 + N` wherever the denominators are nonzero
  (toy curves exhaustively; real curve against an independent Weierstrass implementation). So
  `p = 2S + N`, which is in `G` for every `S`.
- **Completeness:** the only pairs with a zero denominator are `(P, P+N)` and `(P, N−P)`, both
  across cosets (toy curves, exhaustive over 100+ curves; both shapes confirmed on the real
  curve). On `G × G`, `P+P`, `P+(−P)` and identity operands are all regular.
- **Uniqueness:** subgroup elements have distinct `u` (toy, exhaustive), so hashing only `R.u`
  and `connect_point` on `u` are fine.
- **Public key as a `Value`:** `H(x ‖ u)` over all 10 coordinates (`mainpod/mod.rs:685`,
  `middleware/mod.rs:183`). One `Value` is one subgroup point and vice versa, short of a hash
  collision.

### Scalar multiplication (`curve.rs:580`, `ECAddXuGate`)

- 107 rows × 3 bits = 321 bits, top bit a constant zero; bit indices checked.
- Selectors are the `split_le` bits of 32-bit limbs (`bits.rs:272`, `:308`), hence boolean.
- With subgroup inputs every denominator is nonzero, including those of additions that aren't
  selected, so each output coordinate is unique. `xu_gate_row_is_determined_for_subgroup_inputs`
  checks this on 40 rows (special and random points): the honest row satisfies the gate, all 18
  denominators are nonzero, and changing any of the 90 output wires breaks it.
- `circuit_linear_combination_matches_native_on_edge_cases`: `a·G + b·P` in-circuit equals
  native for scalars 0, 1, n−1, n, n+5, 2^320−1 and points identity, `G`, `−G`.

### PublicKey ("PublicKey sk pk iff pk = pub_key(sk)")

- `mainpod/mod.rs:638-669`: `sk` is 10 range-checked limbs; `sk ≤ n−1` by `list_le_circuit`
  (little-endian limbs, matches native `sk < n`); `pk = sk·(−G)` with a constant point;
  the table row is `H(7, H(pk.x ‖ pk.u), H(limbs))`.
- `:1103`: the op recomputes that hash from the statement's two resolved values.
- The bits driving the multiplication and the limbs that are hashed are the same targets, so one
  `sk` value gives one `pk`.

### SignedBy ("SignedBy msg pk iff verify_sig(msg, pk, sig)")

- `mainpod/mod.rs:672-700` and `schnorr.rs:152`: `pk` is subgroup-checked;
  `R = s·G + e·pk`; `e' = H(R.u ‖ msg)`; `e'` as an integer equals `e` limb by limb. This is the
  native equation (`schnorr.rs:58`).
- `field_elements_to_biguint` (`bits.rs:136`) is injective: each hash element is split
  canonically (`split_32_bit`, `:218`: if `high = 2^32−1` then `low = 0`), every Horner limb is
  forced to its unique `low + 2^32·high` split with `high < 4`, and the top limb is range-checked.
  `circuit_hash_to_biguint_matches_native_on_edge_cases` checks boundary patterns.
- `p^5 < 2^320`, so `e` fits; `e` may exceed `n`, on both sides.
- The table row is `H(8, msg, H(pk.x ‖ pk.u))`; the kind prefix separates it from PublicKey rows.
- The signature is a witness only.

### Native code on untrusted data

Nothing new beyond H6/f10: `decompress_into_subgroup` can't divide by zero (`d = 0` would need
`b` to be a square), the byte parsers check lengths, and the non-canonical chunk case is in ec-2.

## 3. Not covered / open questions

- **Completeness of the formulas on the real curve is not proved here.** It rests on Pornin's
  ecGFp5 result plus the exhaustive toy-curve check and spot checks on the real curve. I did
  confirm that `b` and `a² − 4b` are non-squares in GF(p^5), which is the hypothesis.
- **Op-level adversarial tests** for PublicKey / SignedBy (wrong aux row, swapped arguments,
  wrong message) were not added: the `Aux` constructors in `circuits/mainpod/tests.rs` are
  private and I didn't change non-audit code. The repo's own tests cover the valid case, a wrong
  key, a wrong type and `sk = n`. The aux-table lookup itself belongs to the table area.
- **No full MainPod proof** was generated; everything is at gadget level.
- **plonky2 internals** (selector grouping, `BaseSumGate`, Poseidon gate) were taken as given;
  `split_le` and `split_low_high` were read in the fork.
- **Zero-knowledge** of the gadgets (does a proof leak `sk` or the signature) is out of scope.
