//! Podlang Module: definition, construction, and predicate application.
//!
//! A [`Module`] wraps a middleware `CustomPredicateBatch` with name resolution
//! and split chain metadata. Use [`build_module`] to construct a Module from
//! validated and split predicates.

use std::{collections::HashMap, sync::Arc};

use crate::{
    frontend::{CustomPredicateBatchBuilder, Operation, OperationArg, StatementTmplBuilder},
    lang::{
        error::BatchingError,
        frontend_ast::{ConjunctionType, CustomPredicateDef},
        frontend_ast_lower::{
            lower_statement_arg_with_context, resolve_predicate_ref, ResolutionContext,
        },
        frontend_ast_split::{SplitInfo, SplitResult, SplitTreeInfo},
        frontend_ast_validate::SymbolTable,
    },
    middleware::{CustomPredicateBatch, CustomPredicateRef, Hash, Params, Statement},
};

/// Errors that can occur when applying predicates
#[derive(Debug, Clone, thiserror::Error)]
pub enum MultiOperationError {
    #[error("Predicate not found: {0}")]
    PredicateNotFound(String),

    #[error("Split predicate piece not found: {0}")]
    ChainPieceNotFound(String),

    #[error(
        "Split disjunction '{predicate}' takes exactly one non-None statement, got {provided}"
    )]
    DisjunctionBranchCount { predicate: String, provided: usize },

    #[error(
        "Wrong statement count for predicate '{predicate}': expected {expected}, got {actual}"
    )]
    WrongStatementCount {
        predicate: String,
        expected: usize,
        actual: usize,
    },

    #[error("No operation steps to apply")]
    NoSteps,
}

/// A Podlang module wrapping a middleware CustomPredicateBatch with name resolution info.
#[derive(Debug, Clone)]
pub struct Module {
    /// The middleware representation (CustomPredicateBatch)
    pub batch: Arc<CustomPredicateBatch>,

    /// Map from predicate name to index in batch
    pub predicate_index: HashMap<String, usize>,

    /// Split metadata (chain or tree) for predicates that were split
    pub splits: HashMap<String, SplitInfo>,

    /// Records declared locally in this module's source: name → ordered entry
    /// list. Frontend metadata only — the middleware batch knows nothing
    /// about records. No transitive re-export: a downstream importer
    /// inherits only the records declared in this module's own source.
    pub records: HashMap<String, Vec<String>>,
}

impl Module {
    /// Create a new Module from a batch, building the predicate_index automatically.
    ///
    /// Fails if two predicates in the batch share a name: names are not committed by the batch
    /// id, so an ambiguous name → index mapping must be rejected rather than resolved silently.
    pub fn new(
        batch: Arc<CustomPredicateBatch>,
        splits: HashMap<String, SplitInfo>,
    ) -> Result<Self, BatchingError> {
        Self::with_records(batch, splits, HashMap::new())
    }

    /// Like `new`, but seeds the module's locally-declared records.
    pub fn with_records(
        batch: Arc<CustomPredicateBatch>,
        splits: HashMap<String, SplitInfo>,
        records: HashMap<String, Vec<String>>,
    ) -> Result<Self, BatchingError> {
        let mut predicate_index = HashMap::new();
        for (i, p) in batch.predicates().iter().enumerate() {
            if predicate_index.insert(p.name.clone(), i).is_some() {
                return Err(BatchingError::DuplicatePredicateName {
                    name: p.name.clone(),
                });
            }
        }
        Ok(Self {
            batch,
            predicate_index,
            splits,
            records,
        })
    }

    /// Root hash of the module's Merkle tree
    pub fn id(&self) -> Hash {
        self.batch.id()
    }

    /// Get a reference to a predicate by name
    pub fn predicate_ref_by_name(&self, name: &str) -> Option<CustomPredicateRef> {
        let idx = self.predicate_index.get(name)?;
        Some(CustomPredicateRef::new(self.batch.clone(), *idx))
    }

    /// Check if the module contains any predicates
    pub fn is_empty(&self) -> bool {
        self.batch.predicates().is_empty()
    }

    /// Apply a predicate directly into a `MainPodBuilder` (common case).
    ///
    /// For split predicates, earlier chain links are applied as private, and only the final
    /// piece is applied as public when `public` is true. For non-split predicates, the single
    /// operation is applied with the provided `public` flag.
    ///
    /// Arguments:
    /// - `builder`: target builder to receive operations
    /// - `name`: predicate name
    /// - `statements`: user statements in original declaration order
    /// - `public`: whether the final result should be public
    pub fn apply_predicate(
        &self,
        builder: &mut crate::frontend::MainPodBuilder,
        name: &str,
        statements: Vec<Statement>,
        public: bool,
    ) -> crate::frontend::Result<Statement> {
        self.apply_predicate_with(name, statements, public, |is_public, op| {
            if is_public {
                builder.pub_op(op)
            } else {
                builder.priv_op(op)
            }
        })
    }

    /// Advanced variant: apply using a custom closure.
    ///
    /// Prefer `apply_predicate` for common usage. This method allows callers to intercept each
    /// operation (with its `public` flag) and decide how to execute it.
    ///
    /// Arguments:
    /// - `name`: predicate name
    /// - `statements`: user statements in original declaration order
    /// - `public`: whether the final result should be public
    /// - `apply_op`: closure `(is_public, operation) -> Result<Statement>` used to execute each step
    pub fn apply_predicate_with<F, E>(
        &self,
        name: &str,
        statements: Vec<Statement>,
        public: bool,
        mut apply_op: F,
    ) -> Result<Statement, E>
    where
        F: FnMut(bool, Operation) -> Result<Statement, E>,
        E: From<MultiOperationError>,
    {
        let steps = self.build_steps(name, statements, public)?;

        if steps.is_empty() {
            return Err(MultiOperationError::NoSteps.into());
        }

        let mut prev_result: Option<Statement> = None;

        for step in steps {
            let op = if let Some(prev) = prev_result {
                // Replace the placeholder arg with the previous result.
                let slot = step
                    .prev_result_slot
                    .expect("non-first step should have a placeholder slot");
                let mut args = step.operation.1;
                assert!(
                    matches!(args[slot], OperationArg::Statement(Statement::None)),
                    "expected a Statement::None placeholder at the linked slot"
                );
                args[slot] = OperationArg::Statement(prev);
                Operation(step.operation.0, args, step.operation.2)
            } else {
                step.operation
            };

            prev_result = Some(apply_op(step.public, op)?);
        }

        Ok(prev_result.unwrap())
    }

    /// Build operation steps for a predicate (internal helper)
    fn build_steps(
        &self,
        predicate_name: &str,
        statements: Vec<Statement>,
        public: bool,
    ) -> Result<Vec<OperationStep>, MultiOperationError> {
        let chain_info = match self.splits.get(predicate_name) {
            Some(SplitInfo::Tree(tree_info)) => {
                return self.build_tree_steps(tree_info, statements, public);
            }
            Some(SplitInfo::Chain(chain_info)) => chain_info,
            None => {
                // Not split - single operation with all statements
                let pred_ref = self.predicate_ref_by_name(predicate_name).ok_or_else(|| {
                    MultiOperationError::PredicateNotFound(predicate_name.to_string())
                })?;

                return Ok(vec![OperationStep {
                    operation: Operation::custom(pred_ref, statements),
                    public,
                    prev_result_slot: None,
                }]);
            }
        };

        // Validate statement count
        if statements.len() != chain_info.real_statement_count {
            return Err(MultiOperationError::WrongStatementCount {
                predicate: predicate_name.to_string(),
                expected: chain_info.real_statement_count,
                actual: statements.len(),
            });
        }

        // A split disjunction discharges through exactly one branch,
        // whichever topology it lowered to.
        if self
            .split_piece_ref(&chain_info.chain_pieces[0].name)?
            .predicate()
            .is_disjunction()
        {
            let provided = statements.iter().filter(|s| !s.is_none()).count();
            if provided != 1 {
                return Err(MultiOperationError::DisjunctionBranchCount {
                    predicate: predicate_name.to_string(),
                    provided,
                });
            }
        }

        // Reorder statements from original order to split order
        let mut reordered = vec![Statement::None; statements.len()];
        for (original_idx, stmt) in statements.into_iter().enumerate() {
            let split_idx = chain_info.reorder_map[original_idx];
            reordered[split_idx] = stmt;
        }

        // Build operations for each piece in execution order
        let num_pieces = chain_info.chain_pieces.len();

        // Compute the starting offset for each piece
        let mut piece_offsets = vec![0usize; num_pieces];
        let mut offset = 0;
        for i in (0..num_pieces).rev() {
            piece_offsets[i] = offset;
            offset += chain_info.chain_pieces[i].real_statement_count;
        }

        let mut steps = Vec::new();
        for (piece_idx, piece) in chain_info.chain_pieces.iter().enumerate() {
            let is_final = piece_idx == num_pieces - 1;

            let piece_ref = self.split_piece_ref(&piece.name)?;

            let start = piece_offsets[piece_idx];
            let end = start + piece.real_statement_count;
            let real_args = &reordered[start..end];

            // OR validation skips Statement::None args, so leading pieces with no
            // real statements are dead; the chain rewires from the first kept piece.
            if steps.is_empty()
                && !is_final
                && piece_ref.predicate().is_disjunction()
                && real_args.iter().all(Statement::is_none)
            {
                continue;
            }

            let mut args: Vec<Statement> = real_args.to_vec();
            let mut prev_result_slot = None;
            if piece.has_chain_call {
                prev_result_slot = Some(args.len());
                args.push(Statement::None);
            }

            steps.push(OperationStep {
                operation: Operation::custom(piece_ref, args),
                public: public && is_final,
                prev_result_slot,
            });
        }

        Ok(steps)
    }

    /// Build operation steps for a split disjunction tree: the leaf holding
    /// the provided branch, then each ancestor up to the root, each step
    /// linking the previous statement into the matching disjunct slot.
    fn build_tree_steps(
        &self,
        tree_info: &SplitTreeInfo,
        statements: Vec<Statement>,
        public: bool,
    ) -> Result<Vec<OperationStep>, MultiOperationError> {
        if statements.len() != tree_info.real_statement_count() {
            return Err(MultiOperationError::WrongStatementCount {
                predicate: tree_info.original_name.clone(),
                expected: tree_info.real_statement_count(),
                actual: statements.len(),
            });
        }

        let mut provided = statements
            .into_iter()
            .enumerate()
            .filter(|(_, statement)| !statement.is_none());
        let branch = provided.next();
        let extra_branches = provided.count();
        let Some((statement_index, branch_statement)) = branch else {
            return Err(MultiOperationError::DisjunctionBranchCount {
                predicate: tree_info.original_name.clone(),
                provided: 0,
            });
        };
        if extra_branches > 0 {
            return Err(MultiOperationError::DisjunctionBranchCount {
                predicate: tree_info.original_name.clone(),
                provided: 1 + extra_branches,
            });
        }

        let leaf_slot = tree_info.statement_slot[statement_index];
        let leaf = &tree_info.nodes[leaf_slot.node_index];
        let mut args = vec![Statement::None; leaf.statement_count];
        args[leaf_slot.slot] = branch_statement;
        let mut steps = vec![OperationStep {
            operation: Operation::custom(self.split_piece_ref(&leaf.name)?, args),
            public: public && leaf.parent.is_none(),
            prev_result_slot: None,
        }];

        let mut node = leaf;
        while let Some(parent_slot) = node.parent {
            let parent = &tree_info.nodes[parent_slot.parent_index];
            let args = vec![Statement::None; parent.statement_count];
            steps.push(OperationStep {
                operation: Operation::custom(self.split_piece_ref(&parent.name)?, args),
                public: public && parent.parent.is_none(),
                prev_result_slot: Some(parent_slot.slot),
            });
            node = parent;
        }

        Ok(steps)
    }

    /// Look up a generated split piece (chain link or tree node) by name.
    fn split_piece_ref(&self, name: &str) -> Result<CustomPredicateRef, MultiOperationError> {
        self.predicate_ref_by_name(name)
            .ok_or_else(|| MultiOperationError::ChainPieceNotFound(name.to_string()))
    }
}

/// A single step in a multi-operation sequence for split predicates
struct OperationStep {
    operation: Operation,
    public: bool,
    /// Arg slot where the previous step's statement gets linked in: the
    /// tail chain call for chain pieces, the matching disjunct slot for
    /// tree nodes. None on steps that stand alone.
    prev_result_slot: Option<usize>,
}

/// Build a single Module from split predicate results.
///
/// Takes a list of split results (containing predicates and optional split
/// metadata) and builds a single Module. With Merkle tree backing supporting
/// up to 65536 predicates, all predicates from a document fit in one module.
///
/// `symbols` provides the symbol table for resolving predicate references,
/// including imported predicates from other modules and intro predicates.
pub fn build_module(
    split_results: Vec<SplitResult>,
    params: &Params,
    module_name: &str,
    symbols: &SymbolTable,
    records: HashMap<String, Vec<String>>,
) -> Result<Module, BatchingError> {
    // Extract predicates and collect split metadata
    let mut predicates = Vec::new();
    let mut splits = HashMap::new();

    for result in split_results {
        if let Some(split) = result.split {
            splits.insert(split.original_name().to_string(), split);
        }
        // Flatten predicates
        predicates.extend(result.predicates);
    }

    if predicates.is_empty() {
        // Return an empty module
        let empty_batch = CustomPredicateBatch::new(module_name.to_string(), vec![]);
        return Module::with_records(empty_batch, splits, records);
    }

    // Build reference map: name -> index
    let reference_map: HashMap<String, usize> = predicates
        .iter()
        .enumerate()
        .map(|(idx, pred)| (pred.name.name.clone(), idx))
        .collect();

    // Build the batch
    let batch = build_single_batch(&predicates, &reference_map, symbols, params, module_name)?;

    Module::with_records(batch, splits, records)
}

/// Build a batch with properly resolved references
fn build_single_batch(
    predicates: &[CustomPredicateDef],
    reference_map: &HashMap<String, usize>,
    symbols: &SymbolTable,
    params: &Params,
    batch_name: &str,
) -> Result<Arc<CustomPredicateBatch>, BatchingError> {
    use rayon::prelude::*;

    let mut builder = CustomPredicateBatchBuilder::new(params.clone(), batch_name.to_string());

    // Statement-template construction is a pure function of the symbol table
    // and reference map, so it runs in parallel; only the batch insertion
    // below stays sequential. Errors resolve in the sequential loop so the
    // first predicate in declaration order gets blamed, whatever the thread
    // scheduling.
    let prepared: Vec<Result<Vec<StatementTmplBuilder>, BatchingError>> = predicates
        .par_iter()
        .map(|pred| {
            pred.statements
                .iter()
                .map(|stmt| build_statement_with_resolved_refs(stmt, reference_map, symbols))
                .collect::<Result<_, _>>()
        })
        .collect();

    for (pred, statement_builders) in predicates.iter().zip(prepared) {
        let statement_builders = statement_builders?;
        let name = &pred.name.name;

        // Collect argument names
        let public_args: Vec<&str> = pred
            .args
            .public_args
            .iter()
            .map(|a| a.name.as_str())
            .collect();

        let private_args: Vec<&str> = pred
            .args
            .private_args
            .as_ref()
            .map(|args| args.iter().map(|a| a.name.as_str()).collect())
            .unwrap_or_default();

        let conjunction = pred.conjunction_type == ConjunctionType::And;

        builder
            .predicate(
                name,
                conjunction,
                &public_args,
                &private_args,
                &statement_builders,
            )
            .map_err(|e| BatchingError::Internal {
                message: format!("Failed to add predicate '{}': {}", name, e),
            })?;
    }

    builder.finish().map_err(|e| BatchingError::Internal {
        message: format!("Failed to finalize batch '{}': {}", batch_name, e),
    })
}

/// Build a statement template with properly resolved predicate references
fn build_statement_with_resolved_refs(
    stmt: &crate::lang::frontend_ast::StatementTmpl,
    reference_map: &HashMap<String, usize>,
    symbols: &SymbolTable,
) -> Result<StatementTmplBuilder, BatchingError> {
    // Resolve the predicate using the unified resolution function
    let context = ResolutionContext::Module { reference_map };

    let pred_or_wc =
        resolve_predicate_ref(&stmt.predicate, symbols, &context).ok_or_else(|| {
            BatchingError::Internal {
                message: format!("Unknown predicate reference: '{}'", stmt.predicate),
            }
        })?;

    // Build the statement template
    let mut builder = StatementTmplBuilder::new(pred_or_wc);

    for arg in &stmt.args {
        let builder_arg =
            lower_statement_arg_with_context(arg, symbols, &context).map_err(|e| {
                BatchingError::Internal {
                    message: format!("Failed to lower argument: {}", e),
                }
            })?;
        builder = builder.arg(builder_arg);
    }

    Ok(builder)
}

#[cfg(test)]
mod tests {
    use std::collections::HashSet;

    use super::*;
    use crate::{
        lang::{
            frontend_ast::parse::parse_document,
            frontend_ast_split,
            frontend_ast_split::{split_predicate_if_needed, SplitSearchCache},
            frontend_ast_validate::{validate, ParseMode, ValidatedAST},
            load_module,
            parser::parse_podlang,
        },
        middleware::{CustomPredicateRef, Predicate, PredicateOrWildcard, Value},
    };

    /// Helper: parse and validate input, returning predicates and symbol table
    fn parse_and_validate(input: &str) -> (Vec<CustomPredicateDef>, ValidatedAST) {
        let parsed = parse_podlang(input).expect("Failed to parse");
        let document = parse_document(parsed.into_iter().next().unwrap()).expect("Failed to parse");
        let params = Params::default();
        let validated = validate(document, &HashMap::new(), &params, ParseMode::Module)
            .expect("Failed to validate");

        // Use validated predicates so wildcard calls carry their AST tags.
        let predicates = validated
            .document()
            .items
            .iter()
            .filter_map(|item| match item {
                crate::lang::frontend_ast::DocumentItem::CustomPredicateDef(pred) => {
                    Some(pred.clone())
                }
                _ => None,
            })
            .collect();

        (predicates, validated)
    }

    /// Helper: wrap predicates into SplitResult (without actually splitting)
    fn preds_to_split_results(predicates: Vec<CustomPredicateDef>) -> Vec<SplitResult> {
        predicates
            .into_iter()
            .map(|pred| SplitResult {
                predicates: vec![pred],
                split: None,
            })
            .collect()
    }

    #[test]
    fn test_single_predicate() {
        let input = r#"
            my_pred(A, B) = AND(
                Equal(A["x"], B["y"])
            )
        "#;

        let (predicates, validated) = parse_and_validate(input);
        let params = Params::default();

        let result = build_module(
            preds_to_split_results(predicates),
            &params,
            "TestModule",
            validated.symbols(),
            HashMap::new(),
        );
        assert!(result.is_ok());

        let module = result.unwrap();
        assert_eq!(module.batch.predicates().len(), 1);
    }

    #[test]
    fn test_multiple_predicates() {
        let input = r#"
            pred1(A) = AND(Equal(A["x"], 1))
            pred2(B) = AND(Equal(B["y"], 2))
            pred3(C) = AND(Equal(C["z"], 3))
        "#;

        let (predicates, validated) = parse_and_validate(input);
        let params = Params::default();

        let result = build_module(
            preds_to_split_results(predicates),
            &params,
            "TestModule",
            validated.symbols(),
            HashMap::new(),
        );
        assert!(result.is_ok());

        let module = result.unwrap();
        assert_eq!(module.batch.predicates().len(), 3);
    }

    #[test]
    fn test_intra_batch_forward_reference() {
        // pred2 calls pred1, but pred2 is declared first
        // This should work because they're in the same batch
        let input = r#"
            pred2(B) = AND(pred1(B))
            pred1(A) = AND(Equal(A["x"], 1))
        "#;

        let (predicates, validated) = parse_and_validate(input);
        let params = Params::default();

        let result = build_module(
            preds_to_split_results(predicates),
            &params,
            "TestModule",
            validated.symbols(),
            HashMap::new(),
        );
        assert!(result.is_ok());

        let module = result.unwrap();
        assert_eq!(module.batch.predicates().len(), 2);

        // pred2 should reference pred1 via BatchSelf
        let pred2 = &module.batch.predicates()[0];
        let stmt = &pred2.statements[0];
        assert!(matches!(
            stmt.pred_or_wc(),
            PredicateOrWildcard::Predicate(Predicate::BatchSelf(1))
        )); // pred1 is at index 1
    }

    #[test]
    fn test_mutual_recursion() {
        // pred1 calls pred2, pred2 calls pred1 - mutual recursion
        // This should work because they're in the same batch
        let input = r#"
            pred1(A) = AND(pred2(A))
            pred2(B) = AND(pred1(B))
        "#;

        let (predicates, validated) = parse_and_validate(input);
        let params = Params::default();

        let result = build_module(
            preds_to_split_results(predicates),
            &params,
            "TestModule",
            validated.symbols(),
            HashMap::new(),
        );
        assert!(result.is_ok());

        let module = result.unwrap();
        assert_eq!(module.batch.predicates().len(), 2);

        // Both should use BatchSelf references
        let pred1 = &module.batch.predicates()[0];
        let pred2 = &module.batch.predicates()[1];
        assert!(matches!(
            pred1.statements[0].pred_or_wc(),
            PredicateOrWildcard::Predicate(Predicate::BatchSelf(1))
        )); // calls pred2
        assert!(matches!(
            pred2.statements[0].pred_or_wc(),
            PredicateOrWildcard::Predicate(Predicate::BatchSelf(0))
        )); // calls pred1
    }

    #[test]
    fn test_predicate_ref_by_name() {
        let input = r#"
            pred1(A) = AND(Equal(A["x"], 1))
            pred2(B) = AND(Equal(B["y"], 2))
        "#;

        let (predicates, validated) = parse_and_validate(input);
        let params = Params::default();

        let module = build_module(
            preds_to_split_results(predicates),
            &params,
            "TestModule",
            validated.symbols(),
            HashMap::new(),
        )
        .unwrap();

        // Should be able to look up both predicates
        assert!(module.predicate_ref_by_name("pred1").is_some());
        assert!(module.predicate_ref_by_name("pred2").is_some());
        assert!(module.predicate_ref_by_name("nonexistent").is_none());
    }

    #[test]
    fn test_split_predicate() {
        // A predicate that will split into 2 pieces
        let input = r#"
            large_pred(A) = AND(
                Equal(A["a"], 1)
                Equal(A["b"], 2)
                Equal(A["c"], 3)
                Equal(A["d"], 4)
                Equal(A["e"], 5)
                Equal(A["f"], 6)
            )
        "#;

        let (predicates, validated) = parse_and_validate(input);
        let params = Params::default();

        // Split the predicate
        let mut split_results = Vec::new();
        for pred in predicates {
            let result = split_predicate_if_needed(
                pred,
                &params,
                &mut SplitSearchCache::default(),
                &HashSet::new(),
            )
            .expect("Split failed");
            split_results.push(result);
        }

        // Should split into 2 pieces
        assert_eq!(split_results.len(), 1);
        assert_eq!(split_results[0].predicates.len(), 2);
        assert!(split_results[0].chain_info().is_some());

        let module = build_module(
            split_results,
            &params,
            "TestModule",
            validated.symbols(),
            HashMap::new(),
        )
        .unwrap();

        // Verify chain info is preserved
        let Some(SplitInfo::Chain(chain_info)) = module.splits.get("large_pred") else {
            panic!("expected a chain split for large_pred");
        };
        assert_eq!(chain_info.chain_pieces.len(), 2);
        assert_eq!(chain_info.real_statement_count, 6);
    }

    #[test]
    fn test_tree_split_predicate_steps() {
        // 30 disjuncts split into a tree: 6 leaves, 2 internal nodes, root.
        let branches: String = (0..30)
            .map(|i| format!("Equal(A[\"k{}\"], {})\n", i, i))
            .collect();
        let input = format!("big_or(A) = OR(\n{})", branches);

        let (predicates, validated) = parse_and_validate(&input);
        let params = Params::default();

        let split_results =
            frontend_ast_split::split_predicates_if_needed(predicates, &params).unwrap();
        let module = build_module(
            split_results,
            &params,
            "TestModule",
            validated.symbols(),
            HashMap::new(),
        )
        .unwrap();

        let Some(SplitInfo::Tree(tree_info)) = module.splits.get("big_or") else {
            panic!("expected a tree split for big_or");
        };
        assert_eq!(tree_info.nodes.len(), 9);
        assert_eq!(tree_info.real_statement_count(), 30);
        assert_eq!(module.batch.predicates().len(), 9);

        // Discharging one branch walks leaf -> internal -> root, with only
        // the root public.
        let branch = Statement::equal(Value::from(17), Value::from(17));
        let mut statements = vec![Statement::None; 30];
        statements[17] = branch;
        let mut public_flags = Vec::new();
        module
            .apply_predicate_with(
                "big_or",
                statements,
                true,
                |is_public, _op| -> Result<Statement, MultiOperationError> {
                    public_flags.push(is_public);
                    Ok(Statement::None)
                },
            )
            .unwrap();
        assert_eq!(public_flags, [false, false, true]);

        // A split disjunction takes exactly one branch statement.
        let err = module
            .apply_predicate_with(
                "big_or",
                vec![Statement::None; 30],
                true,
                |_, _| -> Result<Statement, MultiOperationError> { Ok(Statement::None) },
            )
            .unwrap_err();
        assert!(matches!(
            err,
            MultiOperationError::DisjunctionBranchCount { provided: 0, .. }
        ));

        let mut two_branches = vec![Statement::None; 30];
        two_branches[3] = Statement::equal(Value::from(3), Value::from(3));
        two_branches[21] = Statement::equal(Value::from(21), Value::from(21));
        let err = module
            .apply_predicate_with(
                "big_or",
                two_branches,
                true,
                |_, _| -> Result<Statement, MultiOperationError> { Ok(Statement::None) },
            )
            .unwrap_err();
        assert!(matches!(
            err,
            MultiOperationError::DisjunctionBranchCount { provided: 2, .. }
        ));
    }

    #[test]
    fn test_load_module_importing_two_modules() {
        use hex::ToHex;

        let params = Params::default();

        // Module "checks": defines is_equal
        let checks = Arc::new(
            load_module(
                r#"is_equal(X, Y) = AND(Equal(X["val"], Y["val"]))"#,
                "checks",
                &params,
                &[],
            )
            .unwrap(),
        );

        // Module "ordering": defines is_less
        let ordering = Arc::new(
            load_module(
                r#"is_less(X, Y) = AND(Lt(X["val"], Y["val"]))"#,
                "ordering",
                &params,
                &[],
            )
            .unwrap(),
        );

        let checks_hash = checks.id().encode_hex::<String>();
        let ordering_hash = ordering.id().encode_hex::<String>();

        // Module "combined": imports both, uses predicates from each
        let combined = load_module(
            &format!(
                r#"
                use module 0x{} as checks
                use module 0x{} as ordering

                equal_and_ordered(A, B, C) = AND(
                    checks::is_equal(A, B)
                    ordering::is_less(B, C)
                )
            "#,
                checks_hash, ordering_hash
            ),
            "combined",
            &params,
            &[checks.clone(), ordering.clone()],
        )
        .unwrap();

        assert_eq!(combined.batch.predicates().len(), 1);
        let pred = &combined.batch.predicates()[0];
        assert_eq!(pred.name, "equal_and_ordered");
        assert_eq!(pred.statements.len(), 2);

        // First statement references checks::is_equal (external Custom ref, not BatchSelf)
        let checks_ref = CustomPredicateRef::new(checks.batch.clone(), 0);
        assert_eq!(
            *pred.statements[0].pred_or_wc(),
            PredicateOrWildcard::Predicate(Predicate::Custom(checks_ref))
        );

        // Second statement references ordering::is_less (external Custom ref, not BatchSelf)
        let ordering_ref = CustomPredicateRef::new(ordering.batch.clone(), 0);
        assert_eq!(
            *pred.statements[1].pred_or_wc(),
            PredicateOrWildcard::Predicate(Predicate::Custom(ordering_ref))
        );
    }

    #[test]
    fn test_self_predicate_hash_podlang() {
        let params = Params::default();
        let module = load_module(
            r#"
            pred_A(x, y) = AND(
                Equal(x, y)
            )

            pred_B(x) = AND(
                Equal(x, @self_predicate(pred_A))
            )
            "#,
            "test",
            &params,
            &[],
        )
        .unwrap();

        let batch = &module.batch;

        // pred_B is at index 1, its template should have SelfPredicateHash(0) resolved
        // to a Literal containing pred_A's hash after normalization
        let pred_a_ref = CustomPredicateRef::new(batch.clone(), 0);
        let pred_a_hash = crate::middleware::Value::from(Predicate::Custom(pred_a_ref).hash());

        // Use normalized_predicate to resolve
        let pred_b_ref = CustomPredicateRef::new(batch.clone(), 1);
        let normalized = pred_b_ref.normalized_predicate();
        assert_eq!(
            normalized.statements[0].args[1],
            crate::middleware::StatementTmplArg::Literal(pred_a_hash)
        );
    }

    #[test]
    fn test_self_predicate_hash_podlang_cyclic() {
        let params = Params::default();
        let module = load_module(
            r#"
            pred_A(x) = AND(
                Equal(x, @self_predicate(pred_B))
            )

            pred_B(x) = AND(
                Equal(x, @self_predicate(pred_A))
            )
            "#,
            "test",
            &params,
            &[],
        )
        .unwrap();

        let batch = &module.batch;
        let pred_a_ref = CustomPredicateRef::new(batch.clone(), 0);
        let pred_b_ref = CustomPredicateRef::new(batch.clone(), 1);
        let pred_a_hash =
            crate::middleware::Value::from(Predicate::Custom(pred_a_ref.clone()).hash());
        let pred_b_hash =
            crate::middleware::Value::from(Predicate::Custom(pred_b_ref.clone()).hash());

        // pred_A's normalized form should contain pred_B's hash
        let norm_a = pred_a_ref.normalized_predicate();
        assert_eq!(
            norm_a.statements[0].args[1],
            crate::middleware::StatementTmplArg::Literal(pred_b_hash)
        );

        // pred_B's normalized form should contain pred_A's hash
        let norm_b = pred_b_ref.normalized_predicate();
        assert_eq!(
            norm_b.statements[0].args[1],
            crate::middleware::StatementTmplArg::Literal(pred_a_hash)
        );
    }

    #[test]
    fn test_native_predicate_hash_podlang() {
        let params = Params::default();
        let module = load_module(
            r#"
            pred_C(x) = AND(
                Equal(x, @native_predicate(Equal))
            )
            "#,
            "test",
            &params,
            &[],
        )
        .unwrap();

        let batch = &module.batch;
        let pred_c_ref = CustomPredicateRef::new(batch.clone(), 0);
        let pred_c = pred_c_ref.predicate();

        // The second arg should be a Literal containing Equal's predicate hash
        let equal_hash = crate::middleware::Value::from(
            Predicate::Native(crate::middleware::NativePredicate::Equal).hash(),
        );
        assert_eq!(
            pred_c.statements[0].args[1],
            crate::middleware::StatementTmplArg::Literal(equal_hash)
        );
    }

    #[test]
    fn module_rejects_duplicate_predicate_names() {
        let params = Params::default();
        let pred = |name: &str| {
            crate::middleware::CustomPredicate::new(&params, name.into(), true, vec![], 0, vec![])
                .unwrap()
        };
        let batch = CustomPredicateBatch::new("m".into(), vec![pred("p"), pred("p")]);
        let err = Module::new(batch, HashMap::new()).unwrap_err();
        assert!(matches!(err, BatchingError::DuplicatePredicateName { ref name } if name == "p"));

        let batch = CustomPredicateBatch::new("m".into(), vec![pred("p"), pred("q")]);
        assert!(Module::new(batch, HashMap::new()).is_ok());
    }
}
