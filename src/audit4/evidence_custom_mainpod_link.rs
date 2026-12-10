//! # Evidence (area `custom`): a custom statement row is bound to one verified predicate entry
//!
//! ## What is checked
//!
//! The tests build the **real MainPod inner circuit** (`MainPodVerifyTarget::build`, the circuit
//! that DO's verifier data commits to), with small params and no input pods so that no recursion
//! is needed, and prove it with hand-written witnesses (`MainPodVerifyInput`). Nothing of the
//! prover's own checks (`middleware::Operation::check`, `MainPodBuilder`) runs: the witness is the
//! attacker's.
//!
//! The batch under test:
//!
//! ```text
//! 0: eq_pair(a, b)            = AND( Equal(a, b) )
//! 1: either(a, b, private: c) = OR( Equal(a, c), eq_pair(a, b) )
//! 2: loop_(a)                 = AND( loop_(a) )
//! ```
//!
//! An honest derivation of the public statement `either(5, 5)` proves, and the circuit's public
//! inputs are the root of the one-statement array, the vd set root and `is_main = 1`: exactly
//! what DO rebuilds. Then each link of the chain is broken in turn and the circuit must reject:
//!
//! - the statement row differs from the entry's output (other args, fewer args, more args);
//! - the entry's wildcard values don't instantiate the templates to the op-arg statements;
//! - the op-arg statements in the entry aren't the statements at the rows the operation points to;
//! - the operation points to another verified entry (`aux` index);
//! - the entry carries one predicate and points to the table row of another;
//! - the table row carries a predicate with the Merkle proof of another index of the batch;
//! - an OR is "satisfied" with no matching branch (padding templates are `False()`, which the
//!   `None` row doesn't match);
//! - an AND's padding template (`None()`) is paired with a non-`None` statement;
//! - a custom statement is paired with a `None` operation;
//! - the conjunction flag / `args_len` / one template of the predicate presented in the table row
//!   differ from the batch (`CustomPredicateInBatchTarget`, driven directly).
//!
//! A positive case with a private wildcard (`either(5, 9)` through `Equal(5, c)` with `c = 5`)
//! shows that the OR really is "at least one", with existential private wildcards.
//!
//! ## What is argued from the code instead of tested
//!
//! An operation can only point to earlier rows: `verify_main_pod_circuit` passes
//! `&statement_hashes[..i]` to row `i`, and `random_access` pads to a power of two by repeating
//! the last (earlier) row. This can't be driven from a test without a panic in plonky2's witness
//! generators, so `loop_` (a predicate with no base case) is only used to show that a self
//! justification through an **earlier** row with the same content needs that earlier row to be
//! justified first.

use plonky2::{iop::witness::PartialWitness, plonk::circuit_data::CircuitConfig};

use crate::{
    backends::plonky2::{
        basetypes::{CircuitBuilder, CircuitData, C, F},
        circuits::{
            common::CustomPredicateInBatchTarget,
            mainpod::{
                AuxTableInput, CustomPredicateVerification, MainPodVerifyInput, MainPodVerifyTarget,
            },
        },
        mainpod::{
            self, process_public_statements, MerkleProofs, MerkleTransitionProofs, OperationArg,
            OperationAux,
        },
        primitives::merkletree::MerkleProof,
        recursion::InnerCircuit,
    },
    frontend::{CustomPredicateBatchBuilder, StatementTmplBuilder as STB},
    middleware::{
        self, CustomPredicateBatch, CustomPredicateRef, NativeOperation, NativePredicate,
        OperationType, Params, Predicate, Statement, StatementArg, VDSet, Value, ValueRef,
    },
};

fn small_params() -> Params {
    Params {
        max_input_pods: 0,
        max_statements: 6,
        max_public_statements: 2,
        max_open_input_statement_ops: 0,
        max_custom_predicates: 3,
        max_custom_predicate_verification_ops: 3,
        max_custom_predicate_wildcards: 8,
        containers: middleware::ParamsContainers {
            state_ops: middleware::ParamsMerkleProofs {
                max_small: 0,
                max_medium: 0,
            },
            transition_ops: middleware::ParamsMerkleProofs {
                max_small: 0,
                max_medium: 0,
            },
            max_depth_small: 8,
            max_depth_medium: 32,
        },
        max_depth_mt_vds: 6,
        max_public_key_ops: 0,
        max_signed_by_ops: 0,
    }
}

fn batch(params: &Params) -> std::sync::Arc<CustomPredicateBatch> {
    let mut b = CustomPredicateBatchBuilder::new(params.clone(), "audit4_custom".into());
    b.predicate_and(
        "eq_pair",
        &["a", "b"],
        &[],
        &[STB::new_from_pred(NativePredicate::Equal).arg("a").arg("b")],
    )
    .unwrap();
    b.predicate_or(
        "either",
        &["a", "b"],
        &["c"],
        &[
            STB::new_from_pred(NativePredicate::Equal).arg("a").arg("c"),
            STB::new_from_pred(Predicate::BatchSelf(0))
                .arg("a")
                .arg("b"),
        ],
    )
    .unwrap();
    b.predicate_and(
        "loop_",
        &["a"],
        &[],
        &[STB::new_from_pred(Predicate::BatchSelf(2)).arg("a")],
    )
    .unwrap();
    b.finish().unwrap()
}

/// One verified custom predicate entry of the aux table, in a cloneable form.
#[derive(Clone)]
struct Entry {
    table_index: usize,
    pred: CustomPredicateRef,
    wildcards: Vec<Value>,
    op_args: Vec<mainpod::Statement>,
}

/// A full witness of the MainPod circuit, in a form that is easy to mutate.
#[derive(Clone)]
struct Witness {
    /// Universal rows `1..=max_statements` of the statement table (row 0 is the `None` row).
    rows: Vec<(mainpod::Statement, mainpod::Operation)>,
    /// Table index of the row to publish.
    public_row: usize,
    /// Custom predicate table rows: the predicate and the index whose Merkle proof is given.
    table: Vec<(CustomPredicateRef, usize)>,
    entries: Vec<Entry>,
}

struct Harness {
    params: Params,
    target: MainPodVerifyTarget,
    data: CircuitData,
    vd_set: VDSet,
}

fn lit(v: i64) -> ValueRef {
    ValueRef::Literal(Value::from(v))
}

fn custom_st(pred: &CustomPredicateRef, args: &[i64]) -> mainpod::Statement {
    Statement::Custom(pred.clone(), args.iter().map(|v| lit(*v)).collect()).into()
}

fn none_op() -> mainpod::Operation {
    mainpod::Operation(
        OperationType::Native(NativeOperation::None),
        vec![],
        OperationAux::None,
    )
}

fn custom_op(pred: &CustomPredicateRef, args: &[usize], entry: usize) -> mainpod::Operation {
    mainpod::Operation(
        OperationType::Custom(pred.clone()),
        args.iter().map(|i| OperationArg::Index(*i)).collect(),
        OperationAux::CustomPredVerifyIndex(entry),
    )
}

fn mtp(batch: &CustomPredicateBatch, index: usize) -> MerkleProof {
    batch
        .mt()
        .prove(&Value::from(index as i64).raw())
        .expect("index exists")
        .1
}

impl Harness {
    fn new() -> Self {
        let params = small_params();
        let mut builder = CircuitBuilder::new(CircuitConfig::standard_recursion_config());
        let target = MainPodVerifyTarget::build(&mut builder, &params, &[]).unwrap();
        let data = builder.build::<C>();
        Self {
            params,
            target,
            data,
            vd_set: VDSet::new(&[]),
        }
    }

    /// Proves and verifies; returns the public inputs on success.
    fn run(&self, w: &Witness) -> Option<Vec<F>> {
        let params = &self.params;
        let mut statements = vec![mainpod::Statement::none()];
        let mut operations = Vec::new();
        for (st, op) in &w.rows {
            statements.push(st.clone());
            operations.push(op.clone());
        }
        while operations.len() < params.max_statements {
            statements.push(mainpod::Statement::none());
            operations.push(none_op());
        }
        let mut statements_is_pub = vec![false; statements.len()];
        statements_is_pub[w.public_row] = true;
        let (_, sts_mt_proofs, _) =
            process_public_statements(params, false, &[], &statements_is_pub, &statements).unwrap();
        let input = MainPodVerifyInput {
            vds_set: self.vd_set.clone(),
            vd_mt_proofs: vec![],
            extend_pod0_pub_statements: false,
            statements_is_pub,
            sts_mt_proofs,
            statements,
            operations,
            custom_predicates_with_mpt_proofs: w
                .table
                .iter()
                .map(|(cpr, proof_index)| (cpr.clone(), mtp(&cpr.batch, *proof_index)))
                .collect(),
            open_input_statements: vec![],
            pad_open_input_statement: None,
            aux_table_input: AuxTableInput {
                merkle_proofs: MerkleProofs {
                    small: vec![],
                    medium: vec![],
                },
                merkle_transition_proofs: MerkleTransitionProofs {
                    small: vec![],
                    medium: vec![],
                },
                public_key_sks: vec![],
                signed_bys: vec![],
                custom_predicate_verifications: w
                    .entries
                    .iter()
                    .map(|e| CustomPredicateVerification {
                        custom_predicate_table_index: e.table_index,
                        custom_predicate: e.pred.clone(),
                        args: e.wildcards.clone(),
                        op_args: e.op_args.clone(),
                    })
                    .collect(),
            },
        };
        let mut pw = PartialWitness::<F>::new();
        self.target.set_targets(&mut pw, &input).unwrap();
        let proof = self.data.prove(pw).ok()?;
        let public_inputs = proof.public_inputs.clone();
        self.data.verify(proof).ok()?;
        Some(public_inputs)
    }
}

struct Preds {
    eq_pair: CustomPredicateRef,
    either: CustomPredicateRef,
    loop_: CustomPredicateRef,
}

fn preds(params: &Params) -> Preds {
    let batch = batch(params);
    Preds {
        eq_pair: CustomPredicateRef::new(batch.clone(), 0),
        either: CustomPredicateRef::new(batch.clone(), 1),
        loop_: CustomPredicateRef::new(batch, 2),
    }
}

fn equal_op() -> mainpod::Operation {
    mainpod::Operation(
        OperationType::Native(NativeOperation::EqualFromEntries),
        vec![OperationArg::None, OperationArg::None],
        OperationAux::None,
    )
}

/// Honest derivation of the public statement `either(5, 5)`:
///
/// ```text
/// row 1: Equal(5, 5)     EqualFromEntries
/// row 2: eq_pair(5, 5)   Custom(eq_pair)[row 1]           entry 0
/// row 3: either(5, 5)    Custom(either)[None, row 2]      entry 1
/// ```
fn honest(p: &Preds) -> Witness {
    let equal: mainpod::Statement = Statement::equal(5, 5).into();
    Witness {
        rows: vec![
            (equal.clone(), equal_op()),
            (
                custom_st(&p.eq_pair, &[5, 5]),
                custom_op(&p.eq_pair, &[1], 0),
            ),
            (
                custom_st(&p.either, &[5, 5]),
                custom_op(&p.either, &[0, 2], 1),
            ),
        ],
        public_row: 3,
        table: vec![(p.eq_pair.clone(), 0), (p.either.clone(), 1)],
        entries: vec![
            Entry {
                table_index: 0,
                pred: p.eq_pair.clone(),
                wildcards: vec![Value::from(5), Value::from(5)],
                op_args: vec![equal],
            },
            Entry {
                table_index: 1,
                pred: p.either.clone(),
                wildcards: vec![Value::from(5), Value::from(5), Value::from(0)],
                op_args: vec![mainpod::Statement::none(), custom_st(&p.eq_pair, &[5, 5])],
            },
        ],
    }
}

fn expected_public_inputs(h: &Harness, st: &mainpod::Statement) -> Vec<F> {
    let root = mainpod::statements_mt(std::slice::from_ref(st)).commitment();
    mainpod::public_inputs(root, h.vd_set.root(), true)
}

#[test]
fn evidence_custom_statement_is_bound_to_its_verified_entry() {
    let h = Harness::new();
    let p = preds(&h.params);
    let base = honest(&p);

    // Positive: the honest derivation proves, with the public inputs DO would rebuild.
    let public_inputs = h.run(&base).expect("honest derivation must prove");
    assert_eq!(
        public_inputs,
        expected_public_inputs(&h, &custom_st(&p.either, &[5, 5]))
    );

    // Positive: the OR's first branch with a private wildcard: `either(5, 9)` holds because
    // there is a `c` (= 5) with `Equal(5, c)`. `b = 9` is unconstrained in that branch.
    let mut w = base.clone();
    w.rows[2] = (custom_st(&p.either, &[5, 9]), custom_op(&p.either, &[1], 1));
    w.entries[1].wildcards = vec![Value::from(5), Value::from(9), Value::from(5)];
    w.entries[1].op_args = vec![Statement::equal(5, 5).into()];
    assert_eq!(
        h.run(&w).expect("first OR branch must prove"),
        expected_public_inputs(&h, &custom_st(&p.either, &[5, 9]))
    );

    let mut rejected = Vec::new();
    let mut reject = |name: &'static str, w: Witness| {
        assert!(h.run(&w).is_none(), "the circuit accepted: {name}");
        rejected.push(name);
    };

    // 1. The statement row isn't the entry's output statement.
    let mut w = base.clone();
    w.rows[1].0 = custom_st(&p.eq_pair, &[5, 6]);
    w.rows[2].0 = custom_st(&p.either, &[5, 5]);
    reject("row says eq_pair(5, 6), the entry derives eq_pair(5, 5)", w);

    let mut w = base.clone();
    w.rows[2].0 = custom_st(&p.either, &[5, 6]);
    reject(
        "public row says either(5, 6), the entry derives either(5, 5)",
        w,
    );

    let mut w = base.clone();
    w.rows[2].0 = custom_st(&p.either, &[5]);
    reject("public row drops the second public arg", w);

    let mut w = base.clone();
    w.rows[2].0 = custom_st(&p.either, &[5, 5, 5]);
    reject("public row adds a third arg", w);

    let mut w = base.clone();
    w.rows[2].0 = custom_st(&p.eq_pair, &[5, 5]);
    reject(
        "public row says eq_pair, the operation and the entry say either",
        w,
    );

    // 2. The wildcards don't instantiate the templates to the op-arg statements.
    let mut w = base.clone();
    w.rows[1].0 = custom_st(&p.eq_pair, &[5, 6]);
    w.entries[0].wildcards = vec![Value::from(5), Value::from(6)];
    reject("eq_pair(5, 6) from Equal(5, 5)", w);

    // 3. The entry's op-arg statements aren't the statements at the rows pointed to.
    let mut w = base.clone();
    w.rows[1].0 = custom_st(&p.eq_pair, &[5, 6]);
    w.entries[0].wildcards = vec![Value::from(5), Value::from(6)];
    w.entries[0].op_args = vec![Statement::equal(5, 6).into()];
    reject("the entry uses Equal(5, 6), which is in no row", w);

    let mut w = base.clone();
    w.rows[2].1 = custom_op(&p.either, &[0, 1], 1);
    reject(
        "the operation points to row 1, the entry used row 2's statement",
        w,
    );

    // 4. The operation points to another verified entry.
    let mut w = base.clone();
    w.rows[1].1 = custom_op(&p.eq_pair, &[1], 1);
    reject("eq_pair row points to the entry of either", w);

    let mut w = base.clone();
    w.rows[1].1 = mainpod::Operation(
        OperationType::Custom(p.eq_pair.clone()),
        vec![OperationArg::Index(1)],
        OperationAux::None,
    );
    reject("eq_pair row points to the sentinel aux row", w);

    // 5. The entry carries one predicate and points to the table row of another.
    let mut w = base.clone();
    w.entries[0].table_index = 1;
    reject("entry with eq_pair points to the table row of either", w);

    let mut w = base.clone();
    w.table = vec![(p.either.clone(), 1), (p.either.clone(), 1)];
    reject("eq_pair isn't in the custom predicate table", w);

    // 6. The table row carries a predicate with the Merkle proof of another index.
    let mut w = base.clone();
    w.table[0] = (p.eq_pair.clone(), 1);
    reject("table row eq_pair with the Merkle proof of index 1", w);

    // 7. OR with no matching branch. Unused branches (and the three padding templates, which are
    //    `False()`) get the None row, which matches none of them.
    let mut w = base.clone();
    w.rows[2].1 = custom_op(&p.either, &[0, 0], 1);
    w.entries[1].op_args = vec![mainpod::Statement::none(), mainpod::Statement::none()];
    reject("either(5, 5) with every op arg None", w);

    let mut w = base.clone();
    w.rows[2] = (
        custom_st(&p.either, &[5, 9]),
        custom_op(&p.either, &[0, 2], 1),
    );
    w.entries[1].wildcards = vec![Value::from(5), Value::from(9), Value::from(7)];
    reject(
        "either(5, 9) from eq_pair(5, 5) and no c with Equal(5, c)",
        w,
    );

    // The second branch's statement in the first branch's slot.
    let mut w = base.clone();
    w.rows[2].1 = custom_op(&p.either, &[2, 0], 1);
    w.entries[1].op_args = vec![custom_st(&p.eq_pair, &[5, 5]), mainpod::Statement::none()];
    reject(
        "either: eq_pair(5, 5) offered for the template Equal(a, c)",
        w,
    );

    // 8. AND: a padding template (`None()`) paired with a non-None statement.
    let mut w = base.clone();
    w.rows[1].1 = custom_op(&p.eq_pair, &[1, 1], 0);
    w.entries[0].op_args = vec![Statement::equal(5, 5).into(), Statement::equal(5, 5).into()];
    reject("eq_pair with Equal(5, 5) in a padding slot", w);

    // AND with its only real template unmatched.
    let mut w = base.clone();
    w.rows[1].1 = custom_op(&p.eq_pair, &[0], 0);
    w.entries[0].op_args = vec![mainpod::Statement::none()];
    reject("eq_pair(5, 5) with the None row for Equal(a, b)", w);

    // 9. A custom statement with a native operation.
    let mut w = base.clone();
    w.rows[1].1 = none_op();
    reject("eq_pair(5, 5) with operation None", w);

    let mut w = base.clone();
    w.rows[1].1 = equal_op();
    reject("eq_pair(5, 5) with operation EqualFromEntries", w);

    // 10. A predicate with no base case can't justify itself: `loop_(7)` at row 2 needs an
    //     earlier `loop_(7)`, and row 1 can't be one.
    let mut w = base.clone();
    w.rows[0] = (custom_st(&p.loop_, &[7]), none_op());
    w.rows[1] = (custom_st(&p.loop_, &[7]), custom_op(&p.loop_, &[1], 0));
    w.rows[2] = (mainpod::Statement::none(), none_op());
    w.public_row = 2;
    w.table = vec![(p.loop_.clone(), 2)];
    w.entries = vec![Entry {
        table_index: 0,
        pred: p.loop_.clone(),
        wildcards: vec![Value::from(7)],
        op_args: vec![custom_st(&p.loop_, &[7])],
    }];
    reject("loop_(7) justified by an unjustified earlier loop_(7)", w);

    // 11. A `None`-predicate statement with args can't be made in a universal row (it can only
    //     come from an intro pod: known f07).
    let mut w = base.clone();
    w.rows[0] = (
        mainpod::Statement(
            Predicate::Native(NativePredicate::None),
            vec![StatementArg::Literal(Value::from(1))],
        ),
        none_op(),
    );
    w.rows[1] = (mainpod::Statement::none(), none_op());
    w.rows[2] = (mainpod::Statement::none(), none_op());
    w.public_row = 1;
    w.entries.clear();
    reject("None(1) with operation None", w);

    println!(
        "MainPod inner circuit with 2^{} rows; rejected {} forged derivations:",
        h.data.common.degree_bits(),
        rejected.len()
    );
    for name in rejected {
        println!("  - {name}");
    }
}

/// The table row's predicate is bound to `(batch id, index)`: any change in the flattened
/// predicate (conjunction flag, `args_len`, one template) breaks the Merkle membership proof.
#[test]
fn evidence_custom_predicate_definition_is_bound_to_batch_id_and_index() {
    let params = small_params();
    let p = preds(&params);
    let mut builder = CircuitBuilder::new(CircuitConfig::standard_recursion_config());
    let target = CustomPredicateInBatchTarget::new_virtual(&mut builder);
    target.verify_circuit(&mut builder);
    let data = builder.build::<C>();

    // `content`'s definition is presented as `(claimed.batch.id(), claimed.index)`.
    let run = |claimed: &CustomPredicateRef,
               content: &middleware::CustomPredicate,
               proof_index: usize| {
        let mut pw = PartialWitness::<F>::new();
        // Fills id, index, the predicate of `claimed` and the Merkle claim...
        target
            .set_targets(&mut pw, claimed, &mtp(&claimed.batch, proof_index))
            .unwrap();
        // ...then swaps in the predicate definition under test (and its hash as the Merkle
        // claim's value, which `verify_circuit` connects to the hash of the definition).
        let mut pw2 = PartialWitness::<F>::new();
        target
            .self_predicate
            .set_targets(&mut pw2, content)
            .unwrap();
        for (t, v) in pw2.target_values {
            pw.target_values.insert(t, v);
        }
        use crate::middleware::ToFields;
        let value = middleware::hash_tagged(
            middleware::HashDomain::CustomPredicate,
            &content.to_fields(),
        );
        for (t, v) in target.mtp.value.elements.iter().zip(value.0) {
            pw.target_values.insert(*t, v);
        }
        data.prove(pw).is_ok_and(|proof| data.verify(proof).is_ok())
    };

    let eq_pair = p.eq_pair.predicate().clone();
    let either = p.either.predicate().clone();

    // Positive: each predicate at its own index.
    assert!(run(&p.eq_pair, &eq_pair, 0));
    assert!(run(&p.either, &either, 1));

    // Another predicate of the same batch under this index.
    assert!(!run(&p.eq_pair, &either, 0));
    assert!(!run(&p.either, &eq_pair, 1));
    // The right predicate with the proof of another index.
    assert!(!run(&p.eq_pair, &eq_pair, 1));

    // Same templates, other conjunction flag. (The padding templates change too: `None()` for
    // AND, `False()` for OR. Both variants are tried: with native padding and with the original
    // padding kept.)
    let flipped = middleware::CustomPredicate::new(
        &params,
        "x".into(),
        false,
        eq_pair.statements().to_vec(),
        eq_pair.args_len(),
        eq_pair.wildcard_names().to_vec(),
    )
    .unwrap();
    assert!(!run(&p.eq_pair, &flipped, 0));
    let mut padded_statements = eq_pair.statements().to_vec();
    while padded_statements.len() < middleware::Params::max_custom_predicate_arity() {
        padded_statements.push(eq_pair.pad_statement_tmpl());
    }
    let flipped_same_padding = middleware::CustomPredicate::new(
        &params,
        "x".into(),
        false,
        padded_statements,
        eq_pair.args_len(),
        eq_pair.wildcard_names().to_vec(),
    )
    .unwrap();
    assert!(!run(&p.eq_pair, &flipped_same_padding, 0));

    // Other args_len (more or fewer public args).
    for args_len in [0, 1, 3] {
        let other = middleware::CustomPredicate::new(
            &params,
            "x".into(),
            true,
            eq_pair.statements().to_vec(),
            args_len,
            eq_pair.wildcard_names().to_vec(),
        )
        .unwrap();
        assert!(!run(&p.eq_pair, &other, 0), "args_len = {args_len}");
    }

    // One template arg changed: Equal(a, b) -> Equal(a, a).
    let mut statements = eq_pair.statements().to_vec();
    statements[0].args[1] = statements[0].args[0].clone();
    let other = middleware::CustomPredicate::new(
        &params,
        "x".into(),
        true,
        statements,
        eq_pair.args_len(),
        eq_pair.wildcard_names().to_vec(),
    )
    .unwrap();
    assert!(!run(&p.eq_pair, &other, 0));

    // One template dropped: eq_pair = AND() would be trivially true.
    let other = middleware::CustomPredicate::new(
        &params,
        "x".into(),
        true,
        vec![],
        eq_pair.args_len(),
        eq_pair.wildcard_names().to_vec(),
    )
    .unwrap();
    assert!(!run(&p.eq_pair, &other, 0));
}
