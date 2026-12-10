use plonky2::{
    hash::{
        hash_types::{HashOutTarget, RichField, NUM_HASH_OUT_ELTS},
        hashing::PlonkyPermutation,
        poseidon::PoseidonHash,
    },
    iop::target::Target,
    plonk::config::AlgebraicHasher,
};

use crate::{
    backends::plonky2::basetypes::CircuitBuilder,
    middleware::{hash_tagged_initial_state, HashDomain, F},
};

/// Precompute the hash state by absorbing all full chunks from `inputs` and return the reminder
/// elements that didn't fit into a chunk.
pub fn precompute_hash_state<F: RichField, P: PlonkyPermutation<F>>(inputs: &[F]) -> (P, &[F]) {
    let (inputs, inputs_rem) = inputs.split_at((inputs.len() / P::RATE) * P::RATE);
    let mut perm = P::new(core::iter::repeat(F::ZERO));

    // Absorb all inputs up to the biggest multiple of RATE.
    for input_chunk in inputs.chunks(P::RATE) {
        perm.set_from_slice(input_chunk, 0);
        perm.permute();
    }

    (perm, inputs_rem)
}

/// Hash `inputs` starting from a circuit-constant `perm` state.
pub fn hash_from_state_circuit<H: AlgebraicHasher<F>, P: PlonkyPermutation<F>>(
    builder: &mut CircuitBuilder,
    perm: P,
    inputs: &[Target],
) -> HashOutTarget {
    let mut state =
        H::AlgebraicPermutation::new(perm.as_ref().iter().map(|v| builder.constant(*v)));

    // Absorb all input chunks.
    for input_chunk in inputs.chunks(H::AlgebraicPermutation::RATE) {
        // Overwrite the first r elements with the inputs. This differs from a standard sponge,
        // where we would xor or add in the inputs. This is a well-known variant, though,
        // sometimes called "overwrite mode".
        state.set_from_slice(input_chunk, 0);
        state = builder.permute::<H>(state);
    }

    let num_outputs = NUM_HASH_OUT_ELTS;
    // Squeeze until we have the desired number of outputs.
    let mut outputs = Vec::with_capacity(num_outputs);
    loop {
        for &s in state.squeeze() {
            outputs.push(s);
            if outputs.len() == num_outputs {
                return HashOutTarget::from_vec(outputs);
            }
        }
        state = builder.permute::<H>(state);
    }
}

/// Circuit version of [`crate::middleware::hash_tagged`]: Poseidon hash of `inputs` in
/// `domain`, with capacity `[domain tag, inputs.len(), 0, 0]`.
pub fn hash_tagged_target(
    builder: &mut CircuitBuilder,
    domain: HashDomain,
    inputs: &[Target],
) -> HashOutTarget {
    type P = <PoseidonHash as AlgebraicHasher<F>>::AlgebraicPermutation;
    let initial = hash_tagged_initial_state(domain, inputs.len());
    let mut state = P::new(initial.iter().map(|v| builder.constant(*v)));
    let mut chunks = inputs.chunks(P::RATE).peekable();
    if chunks.peek().is_none() {
        state = builder.permute::<PoseidonHash>(state);
    }
    for chunk in chunks {
        state.set_from_slice(chunk, 0);
        state = builder.permute::<PoseidonHash>(state);
    }
    HashOutTarget::from_vec(state.squeeze()[..NUM_HASH_OUT_ELTS].to_vec())
}

#[cfg(test)]
mod tests {
    use plonky2::{
        field::types::Field,
        iop::witness::{PartialWitness, WitnessWrite},
        plonk::circuit_data::CircuitConfig,
    };

    use super::*;
    use crate::{
        backends::plonky2::basetypes::C,
        middleware::{hash_fields, hash_tagged, Hash},
    };

    const DOMAINS: [HashDomain; 3] = [
        HashDomain::MerkleLeaf,
        HashDomain::String,
        HashDomain::Statement,
    ];

    fn input(len: usize) -> Vec<F> {
        (0..len)
            .map(|i| F::from_canonical_usize(i * 7 + 3))
            .collect()
    }

    /// The circuit matches the native hash, for every length class (empty, partial block, full
    /// block, several blocks).
    #[test]
    fn test_hash_tagged_circuit() -> anyhow::Result<()> {
        let mut builder = CircuitBuilder::new(CircuitConfig::standard_recursion_config());
        let mut pw = PartialWitness::<F>::new();
        for domain in DOMAINS {
            for len in [0, 1, 7, 8, 9, 16, 45] {
                let values = input(len);
                let targets = builder.add_virtual_targets(len);
                pw.set_target_arr(&targets, &values)?;
                let h = hash_tagged_target(&mut builder, domain, &targets);
                let expected = builder.constant_hash(hash_tagged(domain, &values).into());
                builder.connect_hashes(h, expected);
            }
        }
        let data = builder.build::<C>();
        let proof = data.prove(pw)?;
        data.verify(proof)
    }

    /// Different domains, zero-extended and state-extended inputs all hash differently.
    #[test]
    fn test_hash_tagged_separation() {
        let mut seen = std::collections::HashSet::<Hash>::new();
        for domain in DOMAINS {
            for len in 0..20 {
                assert!(
                    seen.insert(hash_tagged(domain, &input(len))),
                    "{domain:?} {len}"
                );
            }
        }
        // Zero extension: `hash_no_pad` collides, `hash_tagged` doesn't.
        let x = [F::ONE];
        let x0 = [F::ONE, F::ZERO];
        assert_eq!(hash_fields(&x), hash_fields(&x0));
        assert_ne!(
            hash_tagged(HashDomain::String, &x),
            hash_tagged(HashDomain::String, &x0)
        );
        // The empty input isn't the all-zero hash.
        assert_ne!(hash_tagged(HashDomain::String, &[]), Hash([F::ZERO; 4]));
    }
}
