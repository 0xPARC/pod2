//! # Finding G2 (Medium, deployment, affects Digital Objects): DO pins a pod2 rev without the merkle-delete fix or any audit fix
//!
//! No PoC in this branch: the branch already contains the fixes. The issue is which pod2 the
//! deployed system runs.
//!
//! ## Where
//!
//! `digital-objects-network/Cargo.toml` pins
//! `pod2 = { git = "https://github.com/0xPARC/pod2", rev = "331a1145…" }`
//! ("container: dont load internal mt node as full mt (#568)"). That rev predates:
//! - `5ac6675b` "Fix merkle delete non-determinism (#577)": a MainPod **circuit** fix;
//! - every fix on this audit branch (audit1 f01, f02, f05, f06, f09, f10a, and the
//!   duplicate-name check).
//!
//! The vd set root that DO verifies against (`DEFAULT_VD_SET.root()`) is computed from the
//! pinned pod2, so the deployed MainPod circuit is the pre-#577 circuit.
//!
//! ## Impact
//!
//! **#577 (merkle delete).** Before the fix, a `ContainerDelete` / `DictDelete` / `SetDelete`
//! could produce a non-canonical root: the deleted leaf is replaced by an empty node instead of
//! its sibling leaf moving up. This breaks the pod2 invariant "any Dict has a single Merkle tree
//! representation". Membership is unaffected (`Contains`/`NotContains` still give the same
//! answers), only root uniqueness is. In DO:
//! - `TxFinalBindings` uses `DictDelete(after_tx, "inputs", tx_final)`, so `tx_final` (a public
//!   arg of `TxFinalized`) is malleable: the prover can publish two different `tx_final` values
//!   for the same transaction. Impact is low: the synchronizer still rejects the second copy
//!   because its nullifiers / created commitments collide. Anything that uses `tx_final` as a
//!   unique id (relayer jobs, client records) sees two ids.
//! - The SDK can emit `ContainerDelete` / `SetDelete` / `DictDelete` from plugin scripts
//!   (`libs/sdk/src/lib.rs` ~L1921). No current example plugin uses them. **If a no-input
//!   (mining) action ever creates an object whose content comes from a delete, the same
//!   action result could be published under several commitments.** The synchronizer's replay
//!   protection for no-input txs is created-commitment uniqueness, so this would let a PoW be
//!   reused (scenario 2, high).
//!
//! **audit1 f05 (Sum/Product/Max type checks).** The deployed circuit accepts these statements
//! with non-Int operands. The SDK compiles Rhai arithmetic to `Sum`/`Product`/`Max`, so the
//! audit1 f05 caveat applies to every plugin that relies on them to type a value.
//!
//! The other audit1 fixes don't matter for DO's verification path (see the applicability table
//! in `mod.rs`).
//!
//! ## Suggested fix
//!
//! Bump DO to a pod2 rev that includes #577 and the circuit fixes from this audit, then
//! regenerate everything derived from the MainPod circuit: the vd set, the shrunk circuit data,
//! and any in-flight proofs. DO uses `pod2::backends::plonky2::mock` outside tests
//! (`libs/sdk/src/lib.rs`, `libs/driver`), so after the bump DO needs `features = ["mock"]`.
//! That doesn't re-enable mock deserialization: mock deserializers are now registered only
//! explicitly.
