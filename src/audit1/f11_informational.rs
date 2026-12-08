//! # Finding 11 (Informational): notes without a PoC
//!
//! None of these are soundness bugs. They are recorded so they can be triaged.
//!
//! ## Merkle trees and containers
//!
//! - **Depth-limit griefing (liveness).** Keys are used as raw paths, and circuits only use the
//!   first `max_depth_medium` (32) path bits.
//!   - An attacker who knows a victim's future key `K` can grind about 2^32 Poseidon hashes for
//!     a key `K'` that shares `K`'s first 32 path bits, and insert `K'` first. After that,
//!     inserting `K` can never be proven, because no divergence level below 32 exists.
//!     `NotContains(K)` still works.
//!   - For integer keys, `RawValue` is `[lo32, hi32, 0, 0]`, so `i` and `i + 2^32` share 64 path
//!     bits and can't both be in a tree that circuits can handle.
//!   - **Recommendation:** txlib should derive keys with a salt the attacker can't predict when
//!     third parties can pick keys inserted next to a victim's keys (e.g. by front-running object
//!     ids).
//! - **The container kind isn't part of the root.** A Set, Dictionary or Array with the same raw
//!   key/value pairs has the same root: `Set{Int(0)}` and `Array[Int(0)]` are both leaf `(0, 0)`,
//!   and all empty containers share one root. `Contains` and `NotContains` carry no type
//!   information; downstream code must not treat a root as proof of what kind of container it is.
//! - **Native and circuit proofs differ slightly in shape.**
//!   - The native `MerkleProof::compute_root_from_node` hashes every sibling, including trailing
//!     empty ones.
//!   - The circuit's `compute_root_from_leaf` skips empty siblings below the deepest non-empty
//!     one.
//!   - On trees built by the code both agree, so this isn't exploitable. Aligning them would make
//!     mock and real pods accept exactly the same proofs.
//! - **Stale comment.** `circuits/mainpod/mod.rs` ~L476 says small transitions are "only
//!   update", but the circuit accepts any op there. It's harmless: a Delete placed there gets the
//!   general transition hash with op=2, which no verify circuit ever looks for, and the prover
//!   only puts updates in the small table.
//!
//! ## Custom predicates
//!
//! - **Native OR can reject valid proofs.** In `fill_wildcard_values` (`operation.rs` ~L741), an
//!   OR's `None` branches still bind wildcard predicates (`?P := hash(None)`). This is a
//!   completeness issue, not a soundness one. The same function also runs the same arg-checking
//!   loop twice.
//! - **Template encodings aren't checked for well-formedness in the circuit**: arg prefix in 0..4,
//!   predicate-or-wildcard prefix in {0, 1}, `args_len` ≤ 5, wildcard index range. Unknown arg
//!   prefixes are treated as `None`. Only the batch author can create such encodings, because the
//!   batch id commits to the exact field encoding, but hand-crafted batches can have meanings
//!   their native form can't express.
//! - **Opaque batches.** `predicates()` and `mt()` panic during native checks.
//! - **Batch equality includes the name.** `CustomPredicateBatch` derives `PartialEq`, so the
//!   native check `batch == &cpr.batch` (`operation.rs` ~L641) can reject the same id under a
//!   different name. This is a correctness issue only (cf. finding 3).
//!
//! ## Native operations
//!
//! - **ReplaceValueWithEntry and anchored-key references accept any non-zero key type in the
//!   circuit**, while native `root_key_to_ak` requires a String or an Int. Harmless, because the
//!   `Contains` statement still proves the anchored key's value.
//!
//! ## Recursion, verifier data, signatures
//!
//! - **`circuit_digest` isn't tied to `constants_sigmas_cap` in-circuit.** This is mitigated: the
//!   vd hash is `Poseidon(circuit_digest ‖ cap)` (`recursion/circuit.rs` ~L593-623), and
//!   plonky2's recursive verifier uses both (the digest is observed in the challenger, the cap in
//!   FRI). As a result one intro circuit can produce many vd hashes, so consumers must pin the
//!   exact hash.
//! - **Schnorr.**
//!   - `s` isn't reduced mod n, so signatures are malleable. This has no effect on statements.
//!   - Native `Point::from_str` accepts 80-byte uncompressed points with no on-curve or subgroup
//!     check (`ec/curve.rs` ~L144-150). The circuit rejects them, so this is completeness only.
//!   - The challenge doesn't include the public key, which is standard and not a problem.
//!
//! ## Requests and the compiler
//!
//! - **`PodRequest::exact_match_pod`** (`src/frontend/pod_request.rs` ~L28) only compares
//!   statements. It doesn't verify the pod or check its vd set; callers must do that. Predicates
//!   are compared by batch id plus index, which is correct.
//! - **Generated split pieces can be imported by name.** For example `m::foo_1` is a partial
//!   conjunction, and a request that names it gets weaker semantics. Piece names can't collide
//!   with source names (`piece_name` in `frontend_ast_split.rs` ~L337-344).
//! - **The arity of higher-order wildcard calls `P(...)`** isn't checked at compile time. The
//!   middleware checks it at proof time, so this is usability only (but see finding 7 for the
//!   circuit side).
//! - **Docs.** `book/src/podlang.md` should say that a module imported by id is trusted for names
//!   and records only if the module object itself comes from a trusted source (finding 3).
