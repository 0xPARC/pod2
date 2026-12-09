//! # Evidence (not a finding): what `random_access_long` / `IndexTarget` accept
//!
//! Every table lookup of the MainPod circuit (`vec_ref`, `vec_ref_projected`, `vec_ref_small`)
//! ends in `CircuitBuilderPod::random_access_long`
//! (`src/backends/plonky2/circuits/common.rs` ~L1731), with a prover-chosen
//! `IndexTarget { low, high }`. The index is **not** constrained to `low + 64 * high < len`:
//!
//! - plonky2's `random_access` pads a vector to a power of two with its last element, so an
//!   index in `len..next_power_of_two(len)` reads the last element;
//! - a vector of length 1 isn't constrained at all (`random_access` returns `v[0]`), so `high` is
//!   free whenever the array fits in one chunk while `max_array_len > 64` (this is the case for
//!   the first 64 statements of the statement table), and `low` is free for a 1-element last
//!   chunk;
//! - for a last chunk of at most 32 elements the low index is forced to 0 unless `high` selects
//!   that chunk.
//!
//! None of this is exploitable: the claim that matters for soundness is "the returned value is
//! an element of the array that was passed in", because the callers pass a prefix slice of the
//! table (no forward references) and every element of a table is a statement / fact that was
//! itself verified. The test checks that claim against an independent model for the array
//! lengths that occur in the circuit (and the chunking edge cases), with in-range,
//! out-of-range and huge `(low, high)` pairs: every accepted pair returns the element the model
//! predicts, which is always an element of the array, and every in-range index returns exactly
//! its element.

use plonky2::{
    field::types::{Field, Field64, PrimeField64},
    iop::witness::{PartialWitness, WitnessWrite},
    plonk::circuit_data::CircuitConfig,
};

use crate::{
    audit4::util::proves,
    backends::plonky2::{
        basetypes::{CircuitBuilder, C},
        circuits::common::{CircuitBuilderPod, IndexTarget},
    },
    middleware::F,
};

const CHUNK: usize = 64;

/// Independent model of the constraints: the position of the returned element, or `None` if no
/// witness exists.
fn model(len: usize, low: u64, high: u64) -> Option<usize> {
    let num_chunks = len.div_ceil(CHUNK);
    let mut chunk_res = Vec::new();
    for c in 0..num_chunks {
        let size = (len - c * CHUNK).min(CHUNK);
        let index = if size <= CHUNK / 2 && num_chunks > 1 && high != (num_chunks - 1) as u64 {
            0
        } else {
            low
        };
        let padded = size.next_power_of_two() as u64;
        // A `RandomAccessGate` range-checks its index; a 1-element vector uses no gate.
        if padded > 1 && index >= padded {
            return None;
        }
        chunk_res.push(c * CHUNK + (index.min(size as u64 - 1) as usize));
    }
    let padded = num_chunks.next_power_of_two() as u64;
    if padded > 1 && high >= padded {
        return None;
    }
    Some(chunk_res[high.min(num_chunks as u64 - 1) as usize])
}

fn check(len: usize, max_array_len: usize) -> (usize, usize) {
    let mut builder = CircuitBuilder::new(CircuitConfig::standard_recursion_config());
    let array: Vec<_> = (0..len)
        .map(|j| builder.constant(F::from_canonical_usize(1000 + j)))
        .collect();
    let index = IndexTarget::new_virtual(max_array_len, &mut builder);
    let res = builder.random_access_long(&index, &array);
    builder.register_public_input(res);
    let data = builder.build::<C>();

    let last = (len - 1) as u64;
    let big = F::ORDER - 1;
    let mut lows = vec![0, 1, 2, 3, 7, 8, 23, 24, 31, 32, 33, 63, 64, 65, 128, big];
    lows.extend([last % 64, last % 64 + 1, last]);
    lows.sort();
    lows.dedup();
    let highs: Vec<u64> = if max_array_len > CHUNK {
        vec![0, 1, 2, 3, 4, 5, big]
    } else {
        // `high` is the constant zero.
        vec![0]
    };

    let (mut accepted, mut aliased) = (0, 0);
    for &low in &lows {
        for &high in &highs {
            let mut pw = PartialWitness::new();
            pw.set_target(index.low, F::from_canonical_u64(low))
                .unwrap();
            if max_array_len > CHUNK {
                pw.set_target(index.high, F::from_canonical_u64(high))
                    .unwrap();
            }
            let expected = model(len, low, high);
            let ctx = format!("len = {len}, max = {max_array_len}, low = {low}, high = {high}");
            match expected {
                None => assert!(!proves(&data, pw), "{ctx}: must be rejected"),
                Some(pos) => {
                    assert!(pos < len);
                    let proof = data.prove(pw).unwrap_or_else(|e| panic!("{ctx}: {e}"));
                    assert_eq!(
                        proof.public_inputs[0].to_canonical_u64(),
                        1000 + pos as u64,
                        "{ctx}"
                    );
                    data.verify(proof).unwrap();
                    accepted += 1;
                    // An honest index reads its own element.
                    let honest = low < CHUNK as u64 && high < 4 && (low + 64 * high) < len as u64;
                    if honest {
                        assert_eq!(pos as u64, low + 64 * high, "{ctx}");
                    } else {
                        aliased += 1;
                    }
                }
            }
        }
    }
    (accepted, aliased)
}

/// Array lengths of the MainPod tables with default params and the chunking edge cases. The
/// statement table is read through prefix slices `[..i]` with `max_array_len = 89`, so short
/// arrays with a free `high` occur too.
#[test]
fn evidence_random_access_long_returns_an_array_element() {
    let cases = [
        // (len, max_array_len)
        (1, 1),
        (1, 89),
        (2, 2),   // input pods
        (3, 8),   // wildcards
        (5, 89),  // statement table prefix
        (20, 20), // custom predicates
        (24, 24), // public statement roots
        (33, 89),
        (64, 64),
        (64, 89),
        (65, 89),
        (66, 89),
        (88, 89), // longest statement table prefix
        (95, 95), // aux table
        (96, 96),
        (97, 128),
        (129, 256),
        (161, 256),
        (256, 256),
    ];
    let (mut accepted, mut aliased) = (0, 0);
    for (len, max_array_len) in cases {
        let (a, b) = check(len, max_array_len);
        accepted += a;
        aliased += b;
    }
    println!("accepted (low, high) pairs: {accepted}, of which out of range (aliased): {aliased}");
    // The aliasing is real (this is what the Info note in the report describes) ...
    assert!(aliased > 0);
}
