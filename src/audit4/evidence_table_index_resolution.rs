//! # Evidence (table): an operation-argument index always resolves to a row of the table slice
//!
//! Not a finding. Operation arguments, aux-table lookups, the input-pod table and the
//! statements-root transition table are all read with `random_access_long` / `vec_ref`
//! (`src/backends/plonky2/circuits/common.rs` L1731-1808). The index is a pair `(low, high)`
//! of **unconstrained witness targets**; the slice has any length from 1 to 256 (row `i` of the
//! MainPod reads from the `i` rows before it), which is rarely a power of two.
//!
//! This test takes the gadget alone and, for 23 slice lengths around every boundary (1, 2, 3,
//! 31..33, 63..66, 96, 97, 127..129, 160, 161, 191..193, 255, 256), tries **every** `low` in
//! `0..=66` with every `high` in `0..=5`, plus a few huge values. It compares the circuit with
//! a model of the gadget and asserts the property the table relies on:
//!
//! > whenever the index is accepted, the value read is an element of the slice.
//!
//! So an out-of-range index is never a way to read a zero row, a later row or the row itself:
//! it is either unsatisfiable or it aliases another row of the same slice (the last one of a
//! chunk). With `prev_statement_*[..i]` as the slice (mainpod/mod.rs L1896-1898), an op arg of
//! row `i` can only be a row `< i`. Two quirks, both harmless:
//!
//! - `high` is completely unconstrained when the slice has at most 64 elements, and `low` too
//!   when it has one element (plonky2's `random_access` returns `v[0]` without a gate);
//! - indices are malleable: several `(low, high)` pairs read the same row.
//!
//! ```text
//! cargo test --release --features mock --lib audit4::evidence_table_index -- --test-threads=2
//! ```

use plonky2::{
    field::types::Field,
    iop::witness::{PartialWitness, WitnessWrite},
    plonk::{circuit_builder::CircuitBuilder, circuit_data::CircuitConfig},
};

use crate::{
    backends::plonky2::{
        basetypes::{C, D},
        circuits::common::{CircuitBuilderPod, IndexTarget},
    },
    middleware::F,
};

/// What `random_access_long` does with a slice of `len` elements, as positions in the slice.
/// `None` = unsatisfiable.
fn model(len: usize, low: u64, high: u64) -> Option<usize> {
    let pow2 = |n: usize| n.next_power_of_two() as u64;
    // plonky2 `random_access`: pads to a power of two with the last element; no gate (and so no
    // constraint on the index) for a single element.
    let ra = |n: usize, idx: u64| -> Option<usize> {
        if n == 1 {
            Some(0)
        } else {
            (idx < pow2(n)).then(|| (idx as usize).min(n - 1))
        }
    };
    let num_chunks = len.div_ceil(64);
    let last_len = len - 64 * (num_chunks - 1);
    let mut chunk_pos = Vec::new();
    for c in 0..num_chunks {
        let n = if c == num_chunks - 1 { last_len } else { 64 };
        let idx = if n <= 32 && num_chunks > 1 {
            if high == (num_chunks - 1) as u64 {
                low
            } else {
                0
            }
        } else {
            low
        };
        chunk_pos.push(64 * c + ra(n, idx)?);
    }
    ra(num_chunks, high).map(|c| chunk_pos[c])
}

#[test]
fn evidence_index_always_resolves_inside_the_slice() {
    let lens = [
        1, 2, 3, 5, 31, 32, 33, 63, 64, 65, 66, 96, 97, 127, 128, 129, 160, 161, 191, 192, 193,
        255, 256,
    ];
    let p_minus_1 = F::NEG_ONE.0;
    let lows: Vec<u64> = (0..=66).chain([127, 128, 1 << 32, p_minus_1]).collect();
    let highs: Vec<u64> = (0..=5).chain([64, p_minus_1]).collect();
    let (mut accepted, mut rejected, mut aliased) = (0, 0, 0);
    // plonky2's RandomAccess generator panics on a huge index before the prover gets to fail:
    // keep the output readable. (Process-wide: other tests' panic messages are hidden meanwhile.)
    let hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(|_| {}));
    for len in lens {
        let mut builder = CircuitBuilder::<F, D>::new(CircuitConfig::standard_recursion_config());
        let index = IndexTarget {
            max_array_len: 256,
            low: builder.add_virtual_target(),
            high: builder.add_virtual_target(),
        };
        // Distinct nonzero elements, so the value read identifies the position.
        let array: Vec<_> = (0..len)
            .map(|i| builder.constant(F::from_canonical_usize(1000 + i)))
            .collect();
        let out = builder.random_access_long(&index, &array);
        builder.register_public_input(out);
        let data = builder.build::<C>();
        for &low in &lows {
            for &high in &highs {
                let mut pw = PartialWitness::<F>::new();
                pw.set_target(index.low, F::from_canonical_u64(low))
                    .unwrap();
                pw.set_target(index.high, F::from_canonical_u64(high))
                    .unwrap();
                let got = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    let proof = data.prove(pw).ok()?;
                    let v = proof.public_inputs[0];
                    data.verify(proof).ok()?;
                    Some(v)
                }))
                .unwrap_or(None);
                let expected = model(len, low, high);
                assert_eq!(
                    got,
                    expected.map(|pos| F::from_canonical_usize(1000 + pos)),
                    "len {len}, low {low}, high {high}"
                );
                match expected {
                    Some(pos) => {
                        // The property the statement table relies on.
                        assert!(pos < len);
                        accepted += 1;
                        if (pos as u64) != low.wrapping_add(high.wrapping_mul(64)) {
                            aliased += 1;
                        }
                    }
                    None => rejected += 1,
                }
            }
        }
    }
    std::panic::set_hook(hook);
    println!(
        "{accepted} indices accepted (all inside the slice, {aliased} of them aliases of \
         another index), {rejected} rejected"
    );
    assert!(accepted > 1000 && rejected > 1000 && aliased > 100);
}
