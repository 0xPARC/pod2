# Area `compiler`: podlang source to custom predicate batches

Audited at `HEAD` `e1f6ddb6`, worktree
`/tmp/claude-1024/s/117719052484/scratchpad/audit4/wt-compiler`.

**Result: no soundness break in the compiler.** I could not make the splitter drop, weaken,
decouple or redirect a statement, and every sugar form lowers to the backend op and argument
order pod2.md states. Two Low findings, both about what happens around the compiler rather than
in the chains it emits: a reviewed podlang file can compile to something other than what a
viewer shows (comment termination), and podlang input can panic the compiler or its error
printing.

Everything in my area is the same at DO's pin: `git diff 331a1145 HEAD -- src/lang
src/frontend/custom.rs src/middleware/custom.rs src/frontend/mod.rs src/frontend/operation.rs`
only adds the duplicate-predicate-name rejection (`Module::with_records`, batch deserialization)
and test changes. `grammar.pest`, `frontend_ast_split.rs`, `frontend_ast_lower.rs`,
`diagnostics.rs` and `src/frontend/custom.rs` are byte-identical. Both findings and all
"verified sound" conclusions apply to `331a1145`.

All tests (11, about 25 s after build):

```
cd /tmp/claude-1024/s/117719052484/scratchpad/audit4/wt-compiler
CARGO_TARGET_DIR=/home/user/git/pod2/target CARGO_BUILD_JOBS=6 \
  cargo test --release --features mock --lib audit4:: -- --test-threads=2
```

Result: `11 passed; 0 failed`. The only non-audit change is the wiring in `src/lib.rs`
(`#[cfg(test)] mod audit4;`, 3 lines). No visibility changes. Files, all under `src/audit4/`:
`mod.rs`, `compiler_01_comment_line_terminators.rs`, `compiler_02_compile_time_panics.rs`,
`evidence_compiler_model_check.rs`, `evidence_compiler_split_structure.rs`. Nothing committed.

## 1. Findings

### compiler-1 (Low): a `//` comment ends where pod2 says, not where the reviewer's viewer says

- **Invariant:** scenario 16, "The compiler generates chains that miss statements", and its
  mitigation of reviewing the podlang (scenario 17: "audit the generated podlang for each
  pexe"). The compiled batch is faithful to the token stream; the token stream is not what a
  reader sees.
- **Location:** `src/lang/grammar.pest:9` and `:12`:
  `WHITESPACE = _{ (" " | "\t" | NEWLINE)+ }`,
  `COMMENT = _{ ("//" ~ (!NEWLINE ~ ANY)* | "/*" ~ (!"*/" ~ ANY)* ~ "*/" ) }`.
  pest's `NEWLINE` is `"\n" | "\r\n" | "\r"`.
- **Mechanism:**
  - A lone CR **ends** a line comment, so text after it is compiled. Viewers that don't break
    lines at a lone CR show that text as the tail of the comment.
  - U+2028, U+2029, U+0085 (NEL) and U+000C (FF) do **not** end a line comment, so a statement
    after one of them is swallowed. Viewers that break lines there show it as code on its own
    line.
  - Bidi controls (U+202E, U+2066..U+2069) are accepted in comments and string literals (the
    "Trojan Source" pattern).
- **Failure scenario:**
  `Authorised(msg, issuer) = OR(\n  SignedBy(msg, issuer) // only the issuer may authorise\r  Equal(msg, msg)\n)`
  compiles to `OR(SignedBy(msg, issuer), Equal(msg, msg))`; the PoC builds and verifies a (mock)
  pod for `Authorised` with no signature. In the other direction,
  `AND(\n  Equal(obj["kind"], "ticket") // the holder must sign<U+2028>  SignedBy(obj, holder)\n)`
  compiles to `AND(Equal(...))` only.
- **PoC:** `src/audit4/compiler_01_comment_line_terminators.rs`, 3 tests
  (`poc_lone_cr_ends_line_comment_and_adds_or_branch`,
  `poc_unicode_line_breaks_do_not_end_line_comment`, `poc_bidi_controls_accepted`).
  `… cargo test --release --features mock --lib audit4::compiler_01 -- --test-threads=2`:
  3 passed.
  What the tests pin is what pod2 compiles. Which viewer renders which character how is **not**
  verified here; that part rests on general knowledge of editors and diff tools.
- **DO impact:** none today. DO's `libs/txlib/src/predicates/*.podlang` are pure ASCII with LF
  line ends (grep for CR, control and non-ASCII bytes: no hits), and the compiled batch id is
  what the protocol pins. It matters for the plugin model, where a third party publishes podlang
  (hand-written, or SDK-generated from a Rhai script and printed by `pexe inspect`) and users or
  auditors read it. Same at `331a1145`.
- **Suggested fix:** at the start of `parse_podlang`, reject a CR not followed by LF, U+000B,
  U+000C, U+0085, U+2028, U+2029, and the bidi controls U+202A..U+202E and U+2066..U+2069 (or
  allow them only as escapes inside string literals).
- **Confidence:** high on the compiler behaviour (tested); medium on real-world exploitability
  (needs a malicious author and a reviewer using a particular viewer).

### compiler-2 (Low): podlang source can panic the compiler and its error reporting

- **Invariant:** none of pod2.md's soundness invariants; robustness, same class as known f10.
  Part (a) reaches the panic site of known f10c through a new entry point (podlang source instead
  of deserialization).
- **Location:**
  - (a) `src/middleware/custom.rs:235-241` (`StatementTmpl::to_fields` panics: "Statement
    template has too many arguments 6 > 5"). Not prevented by
    `src/lang/frontend_ast_validate.rs:644-668` (arity is only checked against a callee's
    declaration; a wildcard-predicate call has none, and `use intro ip(a, b, c, d, e, f) from 0x…`
    may declare any number) nor by `CustomPredicate::new` (`src/middleware/custom.rs:311`, checks
    statement, public-arg and wildcard counts, not args per statement).
  - (b) `src/lang/diagnostics.rs:450-455` (`span_from_pest_location` makes the byte span
    `pos..pos + 1`) with `clamped_range` (`:57-70`, clamps to the source length, not to a char
    boundary); `annotate-snippets` then slices inside a multi-byte char and panics.
- **Mechanism / scenario:**
  - (a) `P(a, private: g) = AND(g(a, a, a, a, a, a))`, or a six-arg intro declaration and call,
    panics inside `load_module`. The splitter never splits a single statement, so it doesn't help.
  - (b) `format!("{err}")` panics for a parse error located at a multi-byte char: a file that
    starts with a UTF-8 BOM, typographic quotes around a string, or a no-break space between
    statements. `format!("{}", err.kind)` works.
- **PoC:** `src/audit4/compiler_02_compile_time_panics.rs`, 2 tests
  (`poc_statement_with_six_args_panics`, `poc_parse_error_at_multibyte_char_panics_on_display`).
  `… cargo test --release --features mock --lib audit4::compiler_02 -- --test-threads=2`:
  2 passed.
- **DO impact:** only tooling that compiles third-party podlang or plugin scripts (driver,
  `pexe`, MCP server): a crafted plugin aborts the process instead of being rejected. The
  synchronizer doesn't compile podlang. DO's own sources don't trigger either case (guard
  dispatch and intro predicates have fewer than six args; sources are ASCII). Same at `331a1145`.
- **Suggested fix:** (a) reject in validation any statement with more than
  `Params::max_statement_args()` args, and check it in `CustomPredicate::new` so `to_fields`
  can't be reached with an oversized template; (b) in `clamped_range`, move `start` down and
  `end` up to char boundaries.
- **Confidence:** high (tested).

### Informational notes (no PoC, no action needed unless stated)

- **known: f07 family.** A wildcard-predicate statement is compiled with whatever number of args
  the source gives (0..=5 accepted); the compiler has no arity to check. This is the source-level
  face of f07, no new consequence found in my area.
- **known: f06 family.** An empty container literal (`{}`, `#[]`, `[]`) has raw value
  `[0,0,0,0]`. I found no compiler-level consequence: a named predicate fixes the arity, so a
  zero-valued literal can't be confused with a missing arg except behind a wildcard predicate
  (f07).
- **known: f08.** The pretty-printer also prints imported predicates unqualified and integer keys
  as `a[3]`, which doesn't parse. DO's `pexe inspect` recompiles from the script and only prints
  locally built batches, so nothing is round-tripped.
- **Completeness only.** For an `OR`, the native checker skips `Statement::None` args, and
  `fill_wildcard_values` binds a predicate wildcard of a skipped branch to the hash of `None`;
  I found no soundness effect.
- **DO side, out of scope for pod2.** `libs/sdk/src/fmt_podlang.rs` writes Rhai-provided keys into
  podlang without escaping. The script author controls the whole predicate anyway, so it is not
  a privilege gain, but combined with compiler-1 it means SDK-generated podlang is not safe to
  review by eye.

## 2. Verified sound

**Layer invariant 3, "the semantics of an unbounded custom predicate are equal to the predicate
chain generated by the compiler" / scenario 16.** Holds, by reading and by two independent
tests.

- *Code.* `split_predicate_if_needed` (`src/lang/frontend_ast_split.rs:241`) splits when a
  predicate exceeds 5 statements or 8 wildcards (`needs_split`, `:271`); `OR` with 10 or more
  branches becomes a balanced tree (`needs_tree_split`, `:280`; `split_into_tree`, `:1469`),
  everything else a chain (`split_into_chain`, `:1258`). `try_partition` (`:741`) only assigns
  statements to links, each exactly once. `build_chain_links_from_assignment` (`:938`) makes every
  wildcard that is used in a link and in a later link a public arg of the continuation
  (promotions sorted, `:973`), then prunes public args no later link uses (`:1000-1006`); the
  head keeps the source signature, so public arg order is preserved. A boundary that would need
  more than 5 public args is an error (`TooManyPublicArgsAtSplit`), never a truncation.
  `generate_chain_predicates` (`:1387`) gives every piece the source's connective, so `OR` stays
  a disjunction, and calls the next piece with `PredicateRef::Generated`.
  `validate_generated_predicates` (`:1435`) re-asserts the caps.
- *References can't be redirected.* A module is one batch (`build_single_batch`,
  `src/lang/module.rs:429`); intra-module calls compile to `BatchSelf(index)`. Piece names come
  from `piece_name` (`frontend_ast_split.rs:372`: `<orig>_<i>` plus `_` until it differs from
  every source name). Two different (predicate, index) pairs can't get the same name (strip the
  trailing underscores; the rest splits uniquely at its last `_`), source code can't name a
  generated piece (validation runs before splitting: "Undefined predicate"), and HEAD also
  rejects duplicate names (`module.rs:82-90`). A module over the batch size is an error
  (`src/frontend/custom.rs:248`).
- *Determinism / order dependence.* Orderings come from a seeded ChaCha RNG, sorted promotions
  and privates, and order-preserving rayon collects. Recompiling gives the same batch id (asserted
  for all 500 random modules and 540 structured ones). Statement order in the source changes the
  batch id, as expected, never the meaning. The MILP splitter is `#[cfg(test)]` only.
- *Test 1, model checking:* `src/audit4/evidence_compiler_model_check.rs`. 500 random modules
  (983 predicates: 690 chains, 177 trees, 11 split on the wildcard cap alone, up to 7 links).
  The source is kept as an independent data model with its own desugar table and evaluated
  against 34,975 random finite structures (14,516 true, 20,459 false), including adversarial ones
  (all statements but one; "torn" witnesses that satisfy two links with different values of a
  shared wildcard). The compiled batch is evaluated recursively with fresh existentials per
  piece. Zero disagreements. Covered beyond audits 1 and 3: `OR` chains and trees, wildcard
  predicates, wildcards only in anchored keys or only as predicate, typed records and
  `R::field`, every literal type (ints incl. `i64::MIN/MAX`, bools, strings with escapes, sets,
  dicts, sparse arrays, nested, public keys, `@native_predicate`, `@external_predicate`,
  `@self_predicate`), duplicates, recursion, imports of a split module, intro predicates, names
  that collide with piece names, and a non-default wildcard cap. A mutation self-test
  (`model_check_has_teeth`) shows the oracle catches a dropped statement (91/101), a retargeted
  statement arg (51/62), a decoupled wildcard (46/50), a retargeted call arg (62/63) and a flipped
  connective (124/124); the misses I inspected were mutations that don't change the meaning.
- *Test 2, structure:* `src/audit4/evidence_compiler_split_structure.rs`. For 6 families × sizes
  1..=45 × AND/OR (540 predicates, 488 split, none refused) it checks by name that every source
  statement occurs exactly once over the pieces, every call passes exactly the callee's public
  args in order, and (AND) a wildcard is private in at most one piece and never mentioned outside
  that piece's subtree. Also: K8 over 8 private wildcards and 6 public args are refused; exactly
  5 statements / 5 public / 8 wildcards isn't split; user predicates named `P_1` and `P_1_` keep
  their meaning next to a split `P`; and with the frontend builder, a split `AND` can't be
  satisfied with different values of a crossing wildcard in its two links
  (`torn_witness_is_rejected`).

**"Syntactic sugar operations" (pod2.md table).** `StatementTmplBuilder::desugar`
(`src/frontend/custom.rs:85-135`, predicates in templates) and `MainPodBuilder::lower_op`
(`src/frontend/mod.rs:325`, operations) agree with the spec: `Gt(a,b)`→`Lt(b,a)`, `GtEq`→`LtEq`
swapped, `DictContains`/`ArrayContains`→`Contains(root,key,value)`,
`SetContains(s,v)`→`Contains(s,v,v)`, `DictNotContains`/`SetNotContains`→`NotContains`,
`DictInsert`→`ContainerInsert(old,key,value,new)` with the args in the same order,
`SetInsert(old,v,new)`→`ContainerInsert(old,v,v,new)`, `DictUpdate`/`ArrayUpdate`→`ContainerUpdate`,
`DictDelete`/`SetDelete`→`ContainerDelete`. `GtToNotEqual` exists only as an operation and lowers
to `LtToNotEqual` in `lower_op` (`src/frontend/mod.rs:357`). The model checker uses its own copy
of the predicate table, so a wrong reorder would have shown as a disagreement.

**Key and literal encoding.** `lower_statement_arg` (`src/lang/frontend_ast_lower.rs:298`,
`:318`): `a.k` and `a["k"]` both give `Key::new("k")` (`hash_str`), record fields give the integer
index key, whose raw value carries the Int tag, so index 0 is not the zero value.
`rewrite_typed_dot_access` (`:558`) runs before splitting, so pieces see the lowered form.
Literals lower through `lower_literal` (`:148`, `:209`) to the same `Value`s the container API
produces.

**Name resolution.** Order is native, then module symbols, then wildcard
(`src/lang/frontend_ast_validate.rs:588-672`). Native names can't be used for predicates,
intro predicates or wildcards (`reject_native_predicate_name`, `:94`;
`validate_wildcard_names`, `:578`), and duplicate predicate, wildcard and import names are
errors, so nothing in a reviewed file can shadow a native or an earlier definition.
`@self_predicate(X)` resolves by name to the head's index, forward references included
(`src/frontend/custom.rs:292-351`).

**DO's txlib.** I compiled `tx_events`, `tx_rekey` and `txlib` at HEAD and compared every
compiled predicate with its source by hand: every statement is present, wildcards are shared as
written, and nothing is auto-split (the files are budgeted by hand). The compiled ids of
`tx_events` (`0xc2b96ca2…ce65`) and `tx_rekey` (`0xe128a297…2077`) equal the constants DO pins;
`txlib` compiles to `0xe2917373…b1e1`. `TxFinalized` and what it references compile to the
statements in the source, with `state_header.created` as record index 3. The SDK's generated
action predicates do rely on auto-splitting (AND chains, OR chains, OR trees); those shapes are
what the two evidence tests cover.

## 3. Not covered / open questions

- **Circuit side.** That the circuit enforces a batch as compiled (`BatchSelf` normalization,
  wildcard binding across statements) is the `custom` area's. My `torn_witness_is_rejected` only
  exercises the native checker with the mock prover. No real proofs were generated.
- **Real SDK output.** I didn't build DO or run the SDK (brief). I read `fmt_podlang.rs` and the
  expected podlang in the SDK tests and made the generators produce the same shapes; I did not
  compile a real SDK-generated module.
- **Viewer behaviour for compiler-1** is not tested (see the finding).
- **Search quality of the splitter.** I checked that a refusal is an error and that every
  accepted split is sound, not that the splitter finds a split whenever one exists
  (completeness; a plugin that fails to compile is the author's problem).
- **Request side.** `parse_request` and `PodRequest` matching were only read as far as they share
  lowering with predicates.
- **Non-default `Params`.** Only a larger wildcard cap was exercised (every 7th random module).
- **txlib id.** As far as I could see DO pins the `tx_events` and `tx_rekey` ids in a test but not
  the `txlib` id; worth confirming and pinning, so that a toolchain change that alters the
  compiled txlib can't go unnoticed.
