//! # Evidence (not a finding): the recursive verifier enforces the native gate constraints
//!
//! Area: recursion boundary (`standard_gates`, `src/backends/plonky2/recursion/circuit.rs`
//! L367-431, and plonky2's `evaluate_gate_constraints_circuit`).
//!
//! Every MainPod and intro pod proof in a chain is only ever checked by a *recursive*
//! verifier: an outer MainPod, or (for Digital Objects) the shrink wrapper. A recursive
//! verifier evaluates gate constraints with `Gate::eval_unfiltered_circuit`, while the prover
//! and the native verifier use `eval_unfiltered` / `eval_unfiltered_base_batch`. If the
//! in-circuit version of some gate were weaker than the native one, a malicious prover could
//! make a MainPod proof that only the recursive verifiers accept. Two ways that could happen:
//!
//! - the two functions compute different polynomials (pod2 adds three gates of its own:
//!   `NNFMulGate`, `ECAddXuGate`, `ECAddHomogOffsetGate`);
//! - a gate returns more constraints than the common data's `num_gate_constraints`:
//!   `eval_filtered_circuit` zips with a vector of that length, so the surplus would be
//!   dropped silently (plonky2 `gates/gate.rs` L209), and `test_eval_fns` doesn't check counts.
//!
//! The test takes the gate set of the recursive MainPod common data
//! (`common_data_for_recursion` with the default params: `standard_gates` plus every gate the
//! MainPod logic uses; `target_and_circuit_data` asserts the final circuit has exactly this
//! common data) and checks for every gate, at a random point of the extension field:
//!
//! - `eval_unfiltered_circuit` returns the same values as `eval_unfiltered` (proved in a
//!   circuit and verified);
//! - both return exactly `num_constraints()` values, and never more than
//!   `num_gate_constraints`.
//!
//! It passes while that holds.
//!
//! ```text
//! cargo test --release --features mock --lib audit4::evidence_recursion_gate_evals -- --test-threads=2
//! ```

use plonky2::{
    field::types::Sample,
    hash::hash_types::HashOut,
    iop::witness::{PartialWitness, WitnessWrite},
    plonk::{
        circuit_builder::CircuitBuilder,
        circuit_data::CircuitConfig,
        vars::{EvaluationTargets, EvaluationVars},
    },
};

use crate::{
    backends::plonky2::{
        basetypes::{C, D, FE},
        circuits::mainpod::{MainPodVerifyTarget, NUM_PUBLIC_INPUTS},
        recursion::circuit::common_data_for_recursion,
    },
    middleware::{Params, F},
};

/// Builds one circuit that evaluates every gate of the MainPod gate set in-circuit at a random
/// point and compares with the native evaluation. `corrupt` flips one expected value, as a
/// check that the comparison can fail.
fn check_gate_set(corrupt: bool) -> Result<usize, String> {
    let params = Params::default();
    let common = common_data_for_recursion::<MainPodVerifyTarget>(
        params.max_input_pods,
        NUM_PUBLIC_INPUTS,
        &params,
    )
    .expect("common data");

    let mut builder = CircuitBuilder::<F, D>::new(CircuitConfig::standard_recursion_config());
    let mut pw = PartialWitness::<F>::new();
    let public_inputs_hash = HashOut::<F>::rand();
    let public_inputs_hash_t = builder.constant_hash(public_inputs_hash);

    for (i, gate) in common.gates.iter().enumerate() {
        let gate = &gate.0;
        let wires = FE::rand_vec(gate.num_wires());
        let constants = FE::rand_vec(gate.num_constants());
        let evals = gate.eval_unfiltered(EvaluationVars {
            local_constants: &constants,
            local_wires: &wires,
            public_inputs_hash: &public_inputs_hash,
        });
        assert_eq!(
            evals.len(),
            gate.num_constraints(),
            "{}: native constraint count",
            gate.id()
        );
        assert!(
            evals.len() <= common.num_gate_constraints,
            "{}: more constraints than num_gate_constraints",
            gate.id()
        );
        // A random point must not satisfy a real constraint by accident.
        assert!(
            evals.iter().any(|e| *e != FE::default()) || evals.is_empty(),
            "{}: all constraints vanish at a random point",
            gate.id()
        );

        let wires_t = builder.add_virtual_extension_targets(wires.len());
        let constants_t = builder.add_virtual_extension_targets(constants.len());
        pw.set_extension_targets(&wires_t, &wires).unwrap();
        pw.set_extension_targets(&constants_t, &constants).unwrap();
        let evals_t = gate.eval_unfiltered_circuit(
            &mut builder,
            EvaluationTargets {
                local_constants: &constants_t,
                local_wires: &wires_t,
                public_inputs_hash: &public_inputs_hash_t,
            },
        );
        assert_eq!(
            evals_t.len(),
            evals.len(),
            "{}: in-circuit constraint count",
            gate.id()
        );
        for (j, (eval_t, eval)) in evals_t.into_iter().zip(evals).enumerate() {
            let expected = if corrupt && i == common.gates.len() - 1 && j == 0 {
                eval + FE::from(F(1))
            } else {
                eval
            };
            let expected_t = builder.constant_extension(expected);
            builder.connect_extension(eval_t, expected_t);
        }
    }

    let data = builder.build::<C>();
    let proof = data.prove(pw).map_err(|e| format!("prove: {e}"))?;
    data.verify(proof).map_err(|e| format!("verify: {e}"))?;
    Ok(common.gates.len())
}

#[test]
fn in_circuit_gate_constraints_equal_native_ones() {
    let num_gates = check_gate_set(false).expect("in-circuit and native evaluations agree");
    // `standard_gates` has 22 entries; the MainPod logic must not need more than those (if it
    // did, they would be here too and still be checked).
    assert!(num_gates >= 22, "gate set has {num_gates} gates");
    assert!(check_gate_set(true).is_err(), "the comparison can fail");
}
