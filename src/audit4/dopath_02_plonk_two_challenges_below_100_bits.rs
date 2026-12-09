//! # Finding dopath-2 (Info): the PLONK permutation argument gives ~81-89 bits, not 100
//!
//! This is a statement of numbers and assumptions, not a broken constraint. It is listed as a
//! finding because one of the numbers doesn't depend on any conjecture and is below the layer
//! invariant.
//!
//! ## Invariant
//!
//! `Invariants.md`, plonky2: "The security of the proofs is at least 100 bits: it takes at
//! least 2^100 steps to make a proof that passes verification without having a valid witness."
//!
//! ## Where
//!
//! plonky2 `60e32369`, `plonk/circuit_data.rs:101` (`standard_recursion_config`):
//! `num_challenges: 2`, `security_bits: 100`, FRI `rate_bits: 3`, `num_query_rounds: 28`,
//! `proof_of_work_bits: 16`, `cap_height: 4`, `ConstantArityBits(4, 5)`; base field of 64 bits,
//! challenges `beta`, `gamma`, `alpha` in the base field, `zeta` and the FRI challenges in the
//! quadratic extension. Both circuits use it:
//! - the MainPod (`recursion/circuit.rs:213`, `standard_recursion_zk_config`, with
//!   `fri_params.reduction_arity_bits = [4, 4, 4]` forced at `recursion/circuit.rs:542`):
//!   degree 2^17 on HEAD (measured by the test below), 2^16 on DO's pin `331a1145` (read from
//!   DO's cached `rec_main_pod_common_circuit_data`);
//! - DO's shrunk wrapper (`libs/payload/src/shrink.rs`, `standard_recursion_config`, not zk):
//!   degree 2^13, arities `[4, 4]` (from DO's cached `shrunk_main_pod_circuit_data`).
//!
//! ## The numbers
//!
//! | quantity | MainPod HEAD (2^17) | MainPod DO pin (2^16) | wrapper (2^13) | assumption |
//! |---|---|---|---|---|
//! | FRI, conjectured | 100 | 100 | 100 | `28 * 3 + 16`: one query gives `rate_bits` bits, i.e. Reed-Solomon proximity gaps up to capacity. This is plonky2's own figure (`circuit_builder.rs:255`). |
//! | FRI, proven up to the Johnson bound | <= 58 | <= 58 | <= 58 | `28 * 1.5 + 16`; a concrete proximity parameter loses a few more bits (about 52 with BCIKS20 `m = 3`) |
//! | FRI, proven in the unique-decoding radius | 39.2 | 39.2 | 39.2 | `28 * -log2((1 + 1/8) / 2) + 16` |
//! | permutation argument, 2 challenges in a 64-bit field | **81.4** | **83.4** | **89.4** | none (it is tight, see below) |
//! | constraint combination (`alpha`, 2 challenges) | ~113 | ~113 | ~113 | `2 * (64 - log2(#terms ~ 150))` |
//! | opening point `zeta` (128-bit field) | ~108 | ~109 | ~112 | `128 - log2(8 n)` |
//!
//! The 16 bits of grinding only protect the FRI query phase. The permutation argument's
//! challenges come from hashing the wires commitment, with no grinding in front of them.
//!
//! ## Why the permutation bound is tight
//!
//! For each of the `num_challenges` rounds, plonky2 checks (`plonk/vanishing_poly.rs:102-150`,
//! `util/partial_products.rs:52`) `L_0(x) (Z(x) - 1) = 0` and, chunk by chunk,
//! `next_acc * prod(den) = prev_acc * prod(num)` with `num = w + beta * id + gamma` and
//! `den = w + beta * sigma + gamma`. There is no division: if some `num` is zero the accumulator
//! becomes 0, and at a later (or the same) step where some `den` is zero it is *free* again. So
//! for a wire assignment that violates copy constraints, a valid `Z` still exists whenever
//! `gamma = -(w_q + beta * id_q)` for a position `q` that is a fixed point of `sigma` (an
//! unconnected routed wire: `num` and `den` of the same chunk vanish together). A padded
//! circuit has a number of such positions `M` close to `n * 80`: every routed wire of every
//! `NoopGate` row, and the prover chooses their values. Each round is passed with probability
//! `M / |F|`, both rounds with `(M / |F|)^2 ~ 2^-81.4` for `n = 2^17`.
//!
//! A cheating prover re-randomizes the wires commitment and retries. In the zk MainPod circuit
//! that costs one leaf hash and one Merkle path (change one salt), so a forged MainPod proof of
//! *any* statement costs about `2^81` Fiat-Shamir attempts of a few dozen Poseidon permutations
//! each: about `2^87` hash evaluations instead of `2^100`. The forged proof is then wrapped
//! honestly, so DO's wrapper doesn't help.
//!
//! [`model_zero_factor_resets_grand_product`] shows the mechanism on plonky2's accumulator
//! equations over the Goldilocks field: with a violated copy constraint, *every* one of the `M`
//! values of `gamma` above yields a satisfying `Z`, and random challenges don't.
//! [`security_bits_of_both_circuits`] computes the table from the real configs.
//!
//! No PoC forges a proof: at `2^-81` that is the point.
//!
//! ## Does it affect DO
//!
//! Yes, in the sense that the layer invariant "at least 100 bits" is not met by the parameters
//! on either pin; no practical attack. Note that moving DO from `331a1145` to HEAD grows the
//! MainPod from 2^16 to 2^17 rows (the audit fixes added gates), which costs two more bits here
//! and doubles proving time.
//!
//! ## Suggested fix
//!
//! `num_challenges: 3` in the config of the MainPod, of every intro-pod circuit and of the
//! wrapper (about 122 bits for 2^17 rows), at the cost of one more `Z` and its partial products
//! per proof. State in the docs which FRI figure the project relies on (conjectured 100 bits).

use plonky2::{
    field::types::{Field, Sample},
    plonk::circuit_data::CircuitConfig,
};

use crate::backends::plonky2::{
    basetypes::F,
    circuits::mainpod::{MainPodVerifyTarget, NUM_PUBLIC_INPUTS},
    recursion::circuit::common_data_for_recursion,
};

#[derive(Debug)]
struct Bits {
    fri_conjectured: f64,
    fri_johnson_upper: f64,
    fri_unique_decoding: f64,
    permutation: f64,
    alpha: f64,
    zeta: f64,
}

/// Soundness bits of a circuit with `2^degree_bits` rows under `config`.
fn bits(config: &CircuitConfig, degree_bits: usize, num_constraint_terms: usize) -> Bits {
    const FIELD_BITS: f64 = 64.0;
    let fri = &config.fri_config;
    let (q, r, pow) = (
        fri.num_query_rounds as f64,
        fri.rate_bits as f64,
        fri.proof_of_work_bits as f64,
    );
    let rho = 0.5f64.powf(r);
    let ch = config.num_challenges as f64;
    Bits {
        fri_conjectured: q * r + pow,
        fri_johnson_upper: q * r / 2.0 + pow,
        fri_unique_decoding: q * -((1.0 + rho) / 2.0).log2() + pow,
        permutation: ch
            * (FIELD_BITS - degree_bits as f64 - (config.num_routed_wires as f64).log2()),
        alpha: ch * (FIELD_BITS - (num_constraint_terms as f64).log2()),
        zeta: 2.0 * FIELD_BITS
            - (degree_bits as f64 + (config.max_quotient_degree_factor as f64).log2()),
    }
}

#[test]
fn security_bits_of_both_circuits() {
    // The MainPod on HEAD: the real common data (the degree is found by
    // `common_data_for_recursion`, the same call the MainPod build uses).
    let params = crate::middleware::Params::default();
    let main = common_data_for_recursion::<MainPodVerifyTarget>(
        params.max_input_pods,
        NUM_PUBLIC_INPUTS,
        &params,
    )
    .unwrap();
    assert_eq!(main.config, CircuitConfig::standard_recursion_zk_config());
    assert_eq!(main.fri_params.reduction_arity_bits, vec![4, 4, 4]);
    assert!(main.fri_params.hiding);
    let head_degree_bits = main.degree_bits();
    assert_eq!(
        head_degree_bits, 17,
        "the MainPod degree changed: update the report"
    );

    let terms = main.num_gate_constraints + 2 * (1 + main.num_partial_products);
    let wrapper_config = CircuitConfig::standard_recursion_config();
    let rows = [
        ("MainPod HEAD", &main.config, head_degree_bits),
        // Degrees read from DO's cache at `~/.cache/pod2/331a1145.../`.
        ("MainPod DO pin 331a1145", &main.config, 16),
        ("DO shrunk wrapper", &wrapper_config, 13),
    ];
    for (name, config, degree_bits) in rows {
        let b = bits(config, degree_bits, terms);
        println!("{name} (2^{degree_bits} rows): {b:.1?}");
        // plonky2's own figure, which `CircuitBuilder::new` checks against `security_bits`.
        assert_eq!(b.fri_conjectured, 100.0);
        assert_eq!(config.security_bits, 100);
        assert_eq!(b.fri_johnson_upper, 58.0);
        assert!((b.fri_unique_decoding - 39.24).abs() < 0.01);
        // The finding: below the 100-bit invariant, with no conjecture involved.
        assert!(b.permutation < 100.0);
        assert!(b.alpha > 100.0 && b.zeta > 100.0);
    }
    assert!((bits(&main.config, 17, terms).permutation - 81.36).abs() < 0.01);
    assert!((bits(&main.config, 16, terms).permutation - 83.36).abs() < 0.01);
    assert!((bits(&wrapper_config, 13, terms).permutation - 89.36).abs() < 0.01);
    // With three challenges the bound would clear 100 bits.
    let mut three = main.config.clone();
    three.num_challenges = 3;
    assert!(bits(&three, 17, terms).permutation > 120.0);
}

// ---------------------------------------------------------------------------------------------
// The mechanism, on plonky2's accumulator equations.
// ---------------------------------------------------------------------------------------------

/// A permutation instance: `rows x cols` routed wires, position `p = r * cols + c`.
struct Instance {
    rows: usize,
    cols: usize,
    /// Distinct identifiers, standing for `k_c * g^r`.
    id: Vec<F>,
    /// `sigma[p]` is the position whose identifier the denominator of `p` uses.
    sigma: Vec<usize>,
}

/// Whether accumulators `Z_0 = 1, Z_1, ..., Z_rows = Z_0` exist with
/// `Z_{r+1} * prod_c den = Z_r * prod_c num` on every row: the equations of
/// `check_partial_products` plus `L_0 (Z - 1)`, with one chunk per row.
fn z_exists(inst: &Instance, w: &[F], beta: F, gamma: F) -> bool {
    // The accumulator is either a known value or `c * z` for a free `z` picked at the end.
    enum Acc {
        Known(F),
        Free(F),
    }
    let mut acc = Acc::Known(F::ONE);
    for r in 0..inst.rows {
        let (mut num, mut den) = (F::ONE, F::ONE);
        for c in 0..inst.cols {
            let p = r * inst.cols + c;
            num *= w[p] + beta * inst.id[p] + gamma;
            den *= w[p] + beta * inst.id[inst.sigma[p]] + gamma;
        }
        acc = if den != F::ZERO {
            let f = num / den;
            match acc {
                Acc::Known(v) => Acc::Known(v * f),
                Acc::Free(c) => Acc::Free(c * f),
            }
        } else {
            // `next * 0 = prev * num`: `prev * num` must vanish, and `next` is unconstrained.
            match acc {
                Acc::Known(v) if v * num != F::ZERO => return false,
                // An earlier free value would have to be 0 if `c * num != 0`; nothing after
                // this row depends on it.
                _ => Acc::Free(F::ONE),
            }
        };
    }
    match acc {
        Acc::Known(v) => v == F::ONE,
        Acc::Free(c) => c != F::ZERO,
    }
}

#[test]
fn model_zero_factor_resets_grand_product() {
    let (rows, cols) = (16, 8);
    let n = rows * cols;
    let id: Vec<F> = (0..n)
        .map(|p| F::from_canonical_u64(1_000_003 * (p as u64 + 1)))
        .collect();
    // One copy constraint between positions 3 and 77; every other wire is unconnected.
    let mut sigma: Vec<usize> = (0..n).collect();
    sigma.swap(3, 77);
    let inst = Instance {
        rows,
        cols,
        id,
        sigma,
    };
    let fixed_points: Vec<usize> = (0..n).filter(|p| inst.sigma[*p] == *p).collect();
    assert_eq!(fixed_points.len(), n - 2);

    // Honest wires (w[3] == w[77]): Z exists for any challenge.
    let mut w: Vec<F> = (0..n).map(|_| F::rand()).collect();
    w[77] = w[3];
    for _ in 0..50 {
        assert!(z_exists(&inst, &w, F::rand(), F::rand()));
    }

    // Cheating wires: the copy constraint is violated.
    w[77] = w[3] + F::ONE;
    // Random challenges catch it...
    for _ in 0..200 {
        assert!(!z_exists(&inst, &w, F::rand(), F::rand()));
    }
    // ...but for every beta, each unconnected wire gives one gamma that doesn't.
    for _ in 0..5 {
        let beta = F::rand();
        let bad_gammas: std::collections::HashSet<u64> = fixed_points
            .iter()
            .map(|q| -(w[*q] + beta * inst.id[*q]))
            .filter(|gamma| z_exists(&inst, &w, beta, *gamma))
            .map(|g| plonky2::field::types::PrimeField64::to_canonical_u64(&g))
            .collect();
        // All M of them work and they are distinct: a round is passed with probability M / |F|.
        assert_eq!(bad_gammas.len(), fixed_points.len());
    }
}
