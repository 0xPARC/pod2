//! # Finding sweep-2 (Info, latent): `field_elements_to_biguint` returns all-zero bits for a
//! single-element input
//!
//! ## Where
//!
//! `CircuitBuilderBits::field_elements_to_biguint`
//! (`src/backends/plonky2/primitives/ec/bits.rs` ~L136-216). The bit decomposition of the result
//! is produced only by `normalize_biguint_limbs`, which runs inside the Horner `reduce` step.
//! `Iterator::reduce` doesn't call its closure for a one-element iterator, so for
//! `arr.len() == 1` the function returns the two limbs from `split_32_bit` together with an
//! **empty** bit vector, which is then padded with constant `false`. The returned
//! `BigUInt320Target` has `limbs != 0` and `bits == 0`: its two views disagree.
//!
//! ## Impact
//!
//! None today. The only caller is `SignatureTarget::verify`, with the 5-element hash output,
//! and it only uses `.limbs` of the result. A future caller that feeds a single element and
//! uses `.bits` (e.g. as a scalar for `linear_combination_point_gen` / `multiply_point`) would
//! silently multiply by zero.
//!
//! **Digital Objects:** not affected. Same code at the pinned `331a1145`.
//!
//! ## Suggested fix
//!
//! Derive the bits from the final limbs in all cases (`biguint_limbs_to_bits`), or
//! `assert!(arr.len() >= 2)`.

use plonky2::{
    field::types::Field,
    iop::witness::{PartialWitness, WitnessWrite},
    plonk::circuit_data::CircuitConfig,
};

use crate::{
    backends::plonky2::{
        basetypes::{CircuitBuilder, C},
        primitives::ec::bits::CircuitBuilderBits,
    },
    middleware::F,
};

/// PoC: for a one-element input the circuit accepts `limbs = [lo, hi, 0, ...]` together with
/// 320 zero bits.
#[test]
fn poc_single_element_biguint_has_zero_bits() {
    let mut builder = CircuitBuilder::new(CircuitConfig::standard_recursion_config());
    let x = builder.add_virtual_target();
    let big = builder.field_elements_to_biguint(&[x]);
    // Every bit of the "decomposition" is zero, whatever x is.
    for bit in big.bits {
        builder.assert_zero(bit.target);
    }
    builder.register_public_inputs(&big.limbs);
    let data = builder.build::<C>();

    let v = 0x1234_5678_9abc_def0u64;
    let mut pw = PartialWitness::new();
    pw.set_target(x, F::from_canonical_u64(v)).unwrap();
    let proof = data.prove(pw).unwrap();
    assert_eq!(
        proof.public_inputs[0],
        F::from_canonical_u64(v & 0xffff_ffff)
    );
    assert_eq!(proof.public_inputs[1], F::from_canonical_u64(v >> 32));
    data.verify(proof).unwrap();
}

/// Control: with two or more elements the bits do recompose to the limbs.
#[test]
fn control_two_element_biguint_bits_match_limbs() {
    let mut builder = CircuitBuilder::new(CircuitConfig::standard_recursion_config());
    let xs = builder.add_virtual_targets(2);
    let big = builder.field_elements_to_biguint(&xs);
    for (i, limb) in big.limbs.iter().enumerate() {
        let from_bits = builder.le_sum(big.bits[32 * i..32 * (i + 1)].iter());
        builder.connect(*limb, from_bits);
    }
    let data = builder.build::<C>();

    let mut pw = PartialWitness::new();
    pw.set_target(xs[0], F::from_canonical_u64(0x1234_5678_9abc_def0))
        .unwrap();
    pw.set_target(xs[1], F::NEG_ONE).unwrap();
    let proof = data.prove(pw).unwrap();
    data.verify(proof).unwrap();
}
