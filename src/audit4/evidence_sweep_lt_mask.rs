//! # Evidence (not a finding): `lt_mask` pins its generator-provided mask
//!
//! `CircuitBuilderPod::lt_mask` (`src/backends/plonky2/circuits/common.rs` ~L1873) creates the
//! mask as free booleans filled by `LtMaskGenerator`. The custom-predicate circuit uses it to
//! decide how many wildcard values become arguments of the output statement
//! (`make_custom_statement_circuit`), so a mask that is not exactly `1^n 0^(len-n)` would let a
//! prover publish a custom statement with holes or with private wildcards.
//!
//! The test replaces the generator with one that writes an arbitrary mask and tries **every**
//! mask in `{0,1}^5` (plus non-boolean entries) for every `n` in `0..=6`. The circuit accepts
//! exactly the prefix masks, and nothing for `n > len`.

use plonky2::{
    field::types::{Field, Field64},
    iop::{
        generator::{GeneratedValues, SimpleGenerator, WitnessGeneratorRef},
        target::Target,
        witness::{PartialWitness, PartitionWitness, WitnessWrite},
    },
    plonk::circuit_data::CircuitConfig,
    util::serialization::{Buffer, IoResult},
};

use crate::{
    audit4::util::proves,
    backends::plonky2::{
        basetypes::{CircuitBuilder, CircuitData, CommonCircuitData, C, D},
        circuits::common::CircuitBuilderPod,
    },
    middleware::F,
};

const LEN: usize = 5;

#[derive(Clone, Debug)]
struct FixedMaskGenerator {
    mask: Vec<Target>,
    values: Vec<F>,
}

impl SimpleGenerator<F, D> for FixedMaskGenerator {
    fn id(&self) -> String {
        "FixedMaskGenerator".into()
    }
    fn dependencies(&self) -> Vec<Target> {
        vec![]
    }
    fn run_once(
        &self,
        _witness: &PartitionWitness<F>,
        out: &mut GeneratedValues<F>,
    ) -> anyhow::Result<()> {
        for (t, v) in self.mask.iter().zip(&self.values) {
            out.set_target(*t, *v)?;
        }
        Ok(())
    }
    fn serialize(&self, _: &mut Vec<u8>, _: &CommonCircuitData) -> IoResult<()> {
        unreachable!("adversarial generator, only used in this test")
    }
    fn deserialize(_: &mut Buffer, _: &CommonCircuitData) -> IoResult<Self> {
        unreachable!("adversarial generator, only used in this test")
    }
}

fn build(values: Vec<F>) -> (CircuitData, Target) {
    let mut builder = CircuitBuilder::new(CircuitConfig::standard_recursion_config());
    let n = builder.add_virtual_target();
    let mask = builder.lt_mask(LEN, n);
    let mask: Vec<Target> = mask.iter().map(|b| b.target).collect();
    builder.register_public_inputs(&mask);
    let mut data = builder.build::<C>();
    let generator = data
        .prover_only
        .generators
        .iter_mut()
        .find(|generator| generator.0.id() == "LtMaskGenerator")
        .expect("lt_mask registers its generator");
    *generator = WitnessGeneratorRef::new(FixedMaskGenerator { mask, values }.adapter());
    (data, n)
}

#[test]
fn evidence_lt_mask_accepts_only_prefix_masks() {
    let mut accepted = 0;
    for bits in 0u32..(1 << LEN) {
        let values: Vec<F> = (0..LEN)
            .map(|i| F::from_canonical_u32((bits >> i) & 1))
            .collect();
        let (data, n_target) = build(values);
        for n in 0..=(LEN as u64 + 1) {
            let mut pw = PartialWitness::new();
            pw.set_target(n_target, F::from_canonical_u64(n)).unwrap();
            let is_prefix = n <= LEN as u64 && bits == (1u32 << n) - 1;
            assert_eq!(proves(&data, pw), is_prefix, "mask {bits:05b}, n = {n}");
            accepted += is_prefix as usize;
        }
    }
    assert_eq!(accepted, LEN + 1);
}

#[test]
fn evidence_lt_mask_rejects_non_boolean_entries() {
    // Entries that sum to n and keep "differences boolean", but aren't bits.
    for (values, n) in [
        (vec![2, 1, 0, 0, 0], 3u64),
        (vec![2, 2, 1, 0, 0], 5),
        (vec![0, 0, 0, 0, F::ORDER - 1], F::ORDER - 1),
        (vec![1, 1, 1, 1, 2], 6),
    ] {
        let values = values.into_iter().map(F::from_canonical_u64).collect();
        let (data, n_target) = build(values);
        let mut pw = PartialWitness::new();
        pw.set_target(n_target, F::from_canonical_u64(n)).unwrap();
        assert!(!proves(&data, pw));
    }
}
