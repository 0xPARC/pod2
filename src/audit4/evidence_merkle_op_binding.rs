//! # Evidence (not a finding): a verified Merkle proof only justifies its own statement
//!
//! How the MainPod ties a container statement to a proof
//! (`src/backends/plonky2/circuits/mainpod/mod.rs`):
//! - every proof slot is always verified (`append_container_proofs_operation_aux_table_circuit`,
//!   L442-519); there is no enable flag, unused slots hold a valid padding proof;
//! - each slot pushes one *query hash* into the aux table: `H(kind, claim...)` with
//!   `kind = MerkleContains(1) | MerkleNotContains(2) | MerkleTransition(3) | MerkleDelete(4)`;
//!   a claim slot picks Contains vs NotContains by its `existence` bit, a transition slot hashes
//!   its `op` (insert 0 / update 1) or uses the Delete kind;
//! - an operation looks one row up by `aux_index` and compares it with the hash it recomputes
//!   from its **own** op code and its statement's resolved args
//!   (`verify_contains_from_entries_circuit` ... `verify_merkle_delete_circuit`, L841-978).
//!
//! This test runs `verify_operation_circuit` (through the crate's `operation_verify` helper) on
//! one table holding five verified proofs — an existence proof, a non-existence proof, an
//! insert, an update and a delete — and checks that each statement kind is accepted with the
//! matching row and exact arguments only. Rejected: any other row, any changed root / key /
//! value / new root, swapped roots, a Contains row for NotContains (and back), an insert row for
//! an update (and back), a delete row for the time-reversed insert, and the sentinel row 0.
//!
//! Needs `Aux::merkle_proofs` / `Aux::merkle_transition_proofs` to be `pub(crate)` in
//! `src/backends/plonky2/circuits/mainpod/tests.rs` (the only non-audit change of this area).

use std::collections::HashMap;

use crate::{
    backends::plonky2::{
        circuits::mainpod::tests::{operation_verify, Aux},
        mainpod::{self, OperationArg, OperationAux, Size},
        primitives::merkletree::{MerkleClaimAndProof, MerkleTree},
    },
    middleware::{NativeOperation, OperationType, RawValue, Statement, Value},
};

/// Table rows (after the sentinel row 0): claims `[existence, non-existence]`, transitions
/// `[insert, update, delete]`.
const EXISTENCE: OperationAux = OperationAux::MerkleProofIndex(Size::Medium, 0);
const NON_EXISTENCE: OperationAux = OperationAux::MerkleProofIndex(Size::Medium, 1);
const INSERT: OperationAux = OperationAux::MerkleTransitionProofIndex(Size::Medium, 0);
const UPDATE: OperationAux = OperationAux::MerkleTransitionProofIndex(Size::Medium, 1);
const DELETE: OperationAux = OperationAux::MerkleTransitionProofIndex(Size::Medium, 2);
const ROWS: [OperationAux; 6] = [
    OperationAux::None,
    EXISTENCE,
    NON_EXISTENCE,
    INSERT,
    UPDATE,
    DELETE,
];

#[test]
fn each_statement_needs_its_own_verified_row() {
    let int = |i: i64| Value::from(i);
    let entries: HashMap<RawValue, RawValue> = (1..=6)
        .map(|i| (int(i).raw(), int(100 + i).raw()))
        .collect();
    let tree = MerkleTree::new(&entries);
    let root = tree.root();
    let (k, v) = (int(3), int(103));
    let (k_other, v_other) = (int(4), int(104));
    let k_absent = int(77);
    let (k_new, v_new) = (int(9), int(109));

    let existence = MerkleClaimAndProof::new(
        root,
        k.raw(),
        Some(v.raw()),
        tree.prove(&k.raw()).unwrap().1,
    );
    let non_existence = MerkleClaimAndProof::new(
        root,
        k_absent.raw(),
        None,
        tree.prove_nonexistence(&k_absent.raw()).unwrap(),
    );
    let insert = tree.clone().insert(&k_new.raw(), &v_new.raw()).unwrap();
    let update = tree.clone().update(&k.raw(), &v_new.raw()).unwrap();
    let delete = tree.clone().delete(&k.raw()).unwrap();
    let (r_ins, r_upd, r_del) = (insert.new_root, update.new_root, delete.new_root);

    let aux = || {
        let mut aux = Aux::default();
        aux.merkle_proofs = vec![existence.clone(), non_existence.clone()];
        aux.merkle_transition_proofs = vec![insert.clone(), update.clone(), delete.clone()];
        aux
    };
    let run = |st: Statement, op: NativeOperation, row: OperationAux| -> bool {
        let arity = st.args().len();
        let op = mainpod::Operation(
            OperationType::Native(op),
            vec![OperationArg::Index(0); arity],
            row,
        );
        operation_verify(st.into(), op, vec![Statement::None.into()], aux()).is_ok()
    };
    // `st` via `op` must be accepted with `good_row` only.
    let only_row = |st: Statement, op: NativeOperation, good_row: Option<OperationAux>| {
        for row in ROWS {
            assert_eq!(
                run(st.clone(), op, row),
                Some(row) == good_row,
                "{st} via {op:?} with row {row:?}"
            );
        }
    };

    use NativeOperation::{
        ContainerDeleteFromEntries as Del, ContainerInsertFromEntries as Ins,
        ContainerUpdateFromEntries as Upd, ContainsFromEntries as Con,
        NotContainsFromEntries as NotCon,
    };

    // --- Contains / NotContains ---
    only_row(
        Statement::contains(root, k.clone(), v.clone()),
        Con,
        Some(EXISTENCE),
    );
    only_row(
        Statement::not_contains(root, k_absent.clone()),
        NotCon,
        Some(NON_EXISTENCE),
    );
    // The existence proof of (k, v) justifies nothing else.
    only_row(
        Statement::contains(root, k.clone(), v_other.clone()),
        Con,
        None,
    );
    only_row(
        Statement::contains(root, k_other.clone(), v.clone()),
        Con,
        None,
    );
    only_row(Statement::contains(r_ins, k.clone(), v.clone()), Con, None);
    only_row(Statement::not_contains(root, k.clone()), NotCon, None);
    // The non-existence proof of k_absent justifies nothing else. Its unused `value` target
    // (zero here) is not a contained value.
    only_row(Statement::not_contains(root, k_other.clone()), NotCon, None);
    only_row(
        Statement::not_contains(r_ins, k_absent.clone()),
        NotCon,
        None,
    );
    only_row(
        Statement::contains(root, k_absent.clone(), int(0)),
        Con,
        None,
    );
    only_row(
        Statement::contains(root, k_absent.clone(), Value::from(RawValue::default())),
        Con,
        None,
    );
    // Op code and statement predicate must agree.
    assert!(!run(
        Statement::contains(root, k.clone(), v.clone()),
        NotCon,
        EXISTENCE
    ));
    assert!(!run(
        Statement::not_contains(root, k_absent.clone()),
        Con,
        NON_EXISTENCE
    ));

    // --- Insert ---
    let ins = |old, key: &Value, value: &Value, new| {
        Statement::insert(old, key.clone(), value.clone(), new)
    };
    let upd = |old, key: &Value, value: &Value, new| {
        Statement::update(old, key.clone(), value.clone(), new)
    };
    let del = |old, key: &Value, new| Statement::delete(old, key.clone(), new);
    only_row(ins(root, &k_new, &v_new, r_ins), Ins, Some(INSERT));
    only_row(ins(r_ins, &k_new, &v_new, root), Ins, None); // swapped roots
    only_row(ins(root, &k_new, &v, r_ins), Ins, None); // other value
    only_row(ins(root, &k_other, &v_new, r_ins), Ins, None); // other key
    only_row(ins(root, &k_new, &v_new, r_upd), Ins, None); // other new root
    only_row(ins(root, &k, &v_new, r_upd), Ins, None); // the update, claimed as an insert
                                                       // --- Update ---
    only_row(upd(root, &k, &v_new, r_upd), Upd, Some(UPDATE));
    only_row(upd(r_upd, &k, &v_new, root), Upd, None);
    only_row(upd(root, &k, &v, r_upd), Upd, None);
    only_row(upd(root, &k_new, &v_new, r_ins), Upd, None); // the insert, claimed as an update
                                                           // --- Delete ---
    only_row(del(root, &k, r_del), Del, Some(DELETE));
    only_row(del(r_del, &k, root), Del, None);
    only_row(del(root, &k_other, r_del), Del, None);
    only_row(del(root, &k, r_upd), Del, None);
    only_row(del(r_ins, &k_new, root), Del, None); // the insert, time-reversed (true, but no row)
    only_row(ins(r_del, &k, &v, root), Ins, None); // the delete, time-reversed (true, but no row)
    only_row(upd(root, &k, &v, r_del), Upd, None);
    // Op code and statement predicate must agree.
    assert!(!run(ins(root, &k_new, &v_new, r_ins), Upd, INSERT));
    assert!(!run(upd(root, &k, &v_new, r_upd), Ins, UPDATE));
}
