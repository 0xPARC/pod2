//! # Area `arith`: no i64 gadget relies on a witness generator (no finding)
//!
//! This is not a PoC. The tests **pass while no injected witness fault makes a false claim
//! satisfy the constraints**.
//!
//! A plonky2 `SimpleGenerator` is not a constraint. The i64 gadgets in `circuits/common.rs`
//! (`assert_i64`, `assert_i64_less_if`, `i64_add`, `i64_mul` with its `split_32_bit`, and
//! `lt_mask`) get limb splits, carries, comparison bits, inverses and quotients from
//! generators (`LowHighGenerator`, `WireSplitGenerator`, `BaseSplitGenerator`,
//! `EqualityGenerator`, `ConditionalZeroGenerator`, `LtMaskGenerator`, the arithmetic gates'
//! own generators). If one of those values were not pinned by gates and copy constraints, a
//! prover could replace it and "prove" a false comparison, sum or product.
//!
//! The differential test in `evidence_arith_differential.rs` only ever runs the honest
//! generators. Here the generators are attacked instead. For each gadget circuit and each
//! **false** claim (near misses: a result off by one or by 2^32, the wrapped result of an
//! overflow, a wrong sign, equal operands for `<`, ...), every generator of the circuit is
//! wrapped, one at a time, so that it returns a wrong value, and all later generators run on
//! top of that wrong value. The faults are:
//!
//! - one output shifted by `+1`, `-1`, `+2^32` or `-2^32` (this flips every bit and Boolean);
//! - for limb splits, the joint faults `(low ± 2^32, high ∓ 1)` and the decomposition of
//!   `value + p` (the non-canonical split behind the carry bugs fixed before `331a1145`).
//!
//! The resulting witness is then checked against **every gate constraint of the circuit**
//! with an evaluator written for this test ([`Checker`]): it reads the gate of each row from
//! the selector polynomials and calls the gate's `eval_unfiltered`. Copy constraints hold by
//! construction of plonky2's `PartitionWitness` (a conflicting value makes witness generation
//! fail, which counts as a rejection). [`Checker`] is cross-checked against real
//! `prove` + `verify` on a sample of the faulted witnesses and on all the honest ones.
//!
//! A fault that is accepted on a **true** claim is harmless (the claim is true), and is only
//! counted: those are the free values, such as the inverse in `is_equal` when the operands
//! are equal.
//!
//! Limits: one generator is faulted at a time, so this doesn't search for witnesses that need
//! two coordinated wrong values in different generators. The argument for those is by hand,
//! in the report (`reports/arith.md`, "Verified sound").
//!
//! ```text
//! cargo test --release --features mock --lib audit4::evidence_arith_witness_faults -- --test-threads=2
//! ```

use std::panic::{catch_unwind, AssertUnwindSafe};

use plonky2::{
    field::{
        extension::{Extendable, FieldExtension},
        types::{Field, PrimeField64},
    },
    hash::poseidon::PoseidonHash,
    iop::{
        generator::{
            generate_partial_witness, GeneratedValues, WitnessGenerator, WitnessGeneratorRef,
        },
        target::Target,
        witness::{PartialWitness, PartitionWitness, Witness, WitnessWrite},
    },
    plonk::{
        circuit_data::CircuitConfig, config::Hasher, prover::prove_with_partition_witness,
        vars::EvaluationVars,
    },
    util::{
        serialization::{Buffer, IoResult},
        timing::TimingTree,
    },
};

use crate::{
    backends::plonky2::{
        basetypes::{CircuitBuilder, CircuitData, CommonCircuitData, C, D},
        circuits::common::{CircuitBuilderPod, ValueTarget},
    },
    middleware::{RawValue, F},
};

type Ext = <F as Extendable<D>>::Extension;

/// Goldilocks modulus.
const P: u64 = 0xFFFF_FFFF_0000_0001;
const TAG: u64 = P - 1;
const B32: u64 = 1 << 32;

fn int(v: i64) -> [u64; 4] {
    [(v as u64) & 0xffff_ffff, (v as u64) >> 32, 0, TAG]
}

//
// Fault injection
//

#[derive(Clone, Copy, Debug)]
enum Fault {
    /// Add `delta` to output number `out`.
    Shift { out: usize, delta: F },
    /// `LowHighGenerator` only: `(low + k * 2^32, high - k)`.
    Regroup { k: i64 },
    /// `LowHighGenerator` only: the 32-bit split of `low + 2^32 * high + p`.
    PlusP,
}

/// Runs the wrapped generator, then corrupts what it returns.
#[derive(Clone, Debug)]
struct Faulty {
    inner: WitnessGeneratorRef<F, D>,
    fault: Fault,
}

impl WitnessGenerator<F, D> for Faulty {
    fn id(&self) -> String {
        format!("Faulty({})", self.inner.0.id())
    }

    fn watch_list(&self) -> Vec<Target> {
        self.inner.0.watch_list()
    }

    fn run(&self, witness: &PartitionWitness<F>, out_buffer: &mut GeneratedValues<F>) -> bool {
        let mut buf = GeneratedValues::empty();
        let done = self.inner.0.run(witness, &mut buf);
        if done {
            let vals = &mut buf.target_values;
            match self.fault {
                Fault::Shift { out, delta } => {
                    if let Some(tv) = vals.get_mut(out) {
                        tv.1 += delta;
                    }
                }
                Fault::Regroup { k } => {
                    let d = F::from_canonical_u64(B32);
                    let k_abs = F::from_canonical_u64(k.unsigned_abs());
                    let k_f = if k < 0 { -k_abs } else { k_abs };
                    vals[0].1 += k_f * d;
                    vals[1].1 -= k_f;
                }
                Fault::PlusP => {
                    let alt = vals[0].1.to_canonical_u64() as u128
                        + ((vals[1].1.to_canonical_u64() as u128) << 32)
                        + P as u128;
                    vals[0].1 = F::from_canonical_u64((alt as u64) & (B32 - 1));
                    vals[1].1 = F::from_canonical_u64((alt >> 32) as u64);
                }
            }
        }
        out_buffer.target_values.extend(buf.target_values);
        done
    }

    fn serialize(&self, _: &mut Vec<u8>, _: &CommonCircuitData) -> IoResult<()> {
        unreachable!("test-only generator")
    }

    fn deserialize(_: &mut Buffer, _: &CommonCircuitData) -> IoResult<Self> {
        unreachable!("test-only generator")
    }
}

//
// Constraint evaluation
//

/// Evaluates every gate constraint of a built circuit on a witness, without proving.
struct Checker {
    data: CircuitData,
    /// `constants[row]`: selectors first, then the gate's own constants.
    constants: Vec<Vec<F>>,
    /// `gate_of_row[row]`: index into `common.gates`.
    gate_of_row: Vec<usize>,
}

impl Checker {
    fn new(data: CircuitData) -> Self {
        let common = &data.common;
        assert_eq!(common.num_lookup_selectors, 0);
        let degree = common.degree();
        let polys = &data.prover_only.constants_sigmas_commitment.polynomials;
        let columns: Vec<Vec<F>> = polys[..common.num_constants]
            .iter()
            .map(|p| {
                assert_eq!(p.len(), degree);
                p.clone().fft().values
            })
            .collect();
        let constants: Vec<Vec<F>> = (0..degree)
            .map(|row| columns.iter().map(|col| col[row]).collect())
            .collect();
        // In each row exactly one selector polynomial holds the index of the row's gate; the
        // others hold the "unused" marker.
        let unused = u32::MAX as u64;
        let num_selectors = common.selectors_info.num_selectors();
        let gate_of_row = constants
            .iter()
            .map(|c| {
                let used: Vec<u64> = c[..num_selectors]
                    .iter()
                    .map(|s| s.to_canonical_u64())
                    .filter(|s| *s != unused)
                    .collect();
                assert_eq!(used.len(), 1);
                assert!((used[0] as usize) < common.gates.len());
                used[0] as usize
            })
            .collect();
        Self {
            data,
            constants,
            gate_of_row,
        }
    }

    /// Whether the witness satisfies every gate constraint.
    fn gates_ok(&self, witness: &PartitionWitness<F>) -> bool {
        let common = &self.data.common;
        let num_selectors = common.selectors_info.num_selectors();
        let public_inputs = witness.get_targets(&self.data.prover_only.public_inputs);
        let public_inputs_hash = PoseidonHash::hash_no_pad(&public_inputs);
        (0..common.degree()).all(|row| {
            let local_constants: Vec<Ext> = self.constants[row][num_selectors..]
                .iter()
                .map(|c| <Ext as FieldExtension<D>>::from_basefield(*c))
                .collect();
            // Like plonky2's `full_witness`: a wire nobody set is zero.
            let local_wires: Vec<Ext> = (0..common.config.num_wires)
                .map(|col| {
                    let v = witness.try_get_target(Target::wire(row, col));
                    <Ext as FieldExtension<D>>::from_basefield(v.unwrap_or(F::ZERO))
                })
                .collect();
            let vars = EvaluationVars {
                local_constants: &local_constants,
                local_wires: &local_wires,
                public_inputs_hash: &public_inputs_hash,
            };
            common.gates[self.gate_of_row[row]]
                .0
                .eval_unfiltered(vars)
                .iter()
                .all(|c| *c == Ext::ZERO)
        })
    }

    /// Generates the witness with the circuit's current generators and checks it. With
    /// `prove`, also checks that real proving and verification agree with [`Self::gates_ok`].
    fn accepts(&self, pw: &PartialWitness<F>, prove: bool) -> bool {
        let out = catch_unwind(AssertUnwindSafe(|| {
            let Ok(witness) =
                generate_partial_witness(pw.clone(), &self.data.prover_only, &self.data.common)
            else {
                return false;
            };
            let ok = self.gates_ok(&witness);
            if prove {
                let proved = prove_with_partition_witness(
                    &self.data.prover_only,
                    &self.data.common,
                    witness,
                    &mut TimingTree::default(),
                )
                .is_ok_and(|proof| self.data.verify(proof).is_ok());
                assert_eq!(ok, proved, "Checker disagrees with prove + verify");
            }
            ok
        }));
        match out {
            Ok(ok) => ok,
            // A generator panicked on the corrupted witness: no witness, no proof. But don't
            // swallow the cross-check assertion.
            Err(e) => {
                let msg = e.downcast_ref::<String>().map(|s| s.as_str()).unwrap_or("");
                assert!(!msg.contains("Checker disagrees"), "{msg}");
                false
            }
        }
    }

    /// Number of outputs of each generator, read from an honest, complete witness.
    fn generator_outputs(&self, pw: &PartialWitness<F>) -> Vec<usize> {
        let witness =
            generate_partial_witness(pw.clone(), &self.data.prover_only, &self.data.common)
                .expect("honest witness");
        self.data
            .prover_only
            .generators
            .iter()
            .map(|g| {
                let mut buf = GeneratedValues::empty();
                assert!(g.0.run(&witness, &mut buf));
                buf.target_values.len()
            })
            .collect()
    }
}

struct Stats {
    name: &'static str,
    generators: usize,
    trials: usize,
    proved: usize,
    harmless: usize,
    harmless_ids: Vec<String>,
}

/// Faults every generator of `checker`'s circuit, one at a time, for each claim.
/// `claims`: `(witness, is_true)`. Panics if a false claim is accepted, honestly or faulted.
fn attack(
    name: &'static str,
    checker: &mut Checker,
    claims: &[(PartialWitness<F>, bool)],
) -> Stats {
    let honest_true = claims
        .iter()
        .find(|(_, t)| *t)
        .expect("at least one true claim");
    let outputs = checker.generator_outputs(&honest_true.0);
    let mut stats = Stats {
        name,
        generators: outputs.len(),
        trials: 0,
        proved: 0,
        harmless: 0,
        harmless_ids: Vec::new(),
    };

    // The honest generators accept exactly the true claims.
    for (i, (pw, is_true)) in claims.iter().enumerate() {
        assert_eq!(
            checker.accepts(pw, true),
            *is_true,
            "{name}: honest run of claim {i}"
        );
    }

    let shifts = [
        F::ONE,
        F::NEG_ONE,
        F::from_canonical_u64(B32),
        -F::from_canonical_u64(B32),
    ];
    for g in 0..outputs.len() {
        let original = checker.data.prover_only.generators[g].clone();
        let id = original.0.id();
        let mut faults: Vec<Fault> = (0..outputs[g])
            .flat_map(|out| {
                shifts
                    .iter()
                    .map(move |delta| Fault::Shift { out, delta: *delta })
            })
            .collect();
        if id == "LowHighGenerator" {
            assert_eq!(outputs[g], 2);
            faults.extend([
                Fault::Regroup { k: 1 },
                Fault::Regroup { k: -1 },
                Fault::PlusP,
            ]);
        }
        for fault in faults {
            checker.data.prover_only.generators[g] = WitnessGeneratorRef::new(Faulty {
                inner: original.clone(),
                fault,
            });
            for (i, (pw, is_true)) in claims.iter().enumerate() {
                stats.trials += 1;
                // Cross-check the evaluator with a real proof on a sample.
                let prove = stats.trials.is_multiple_of(211);
                stats.proved += prove as usize;
                let ok = checker.accepts(pw, prove);
                if !ok {
                    continue;
                }
                assert!(
                    *is_true,
                    "{name}: false claim {i} satisfies all constraints with {fault:?} in \
                     generator {g} ({id})"
                );
                stats.harmless += 1;
                if !stats.harmless_ids.contains(&id) {
                    stats.harmless_ids.push(id.clone());
                }
            }
        }
        checker.data.prover_only.generators[g] = original;
    }
    stats
}

fn report(stats: &Stats) {
    println!(
        "{}: {} generators, {} faulted runs ({} also proved and verified); {} faults accepted \
         on true claims, all in {:?}",
        stats.name,
        stats.generators,
        stats.trials,
        stats.proved,
        stats.harmless,
        stats.harmless_ids
    );
    assert!(stats.trials > 1000);
}

fn set_value(pw: &mut PartialWitness<F>, t: &ValueTarget, raw: [u64; 4]) {
    pw.set_target_arr(&t.elements, &RawValue(raw.map(F::from_canonical_u64)).0)
        .unwrap();
}

fn new_builder() -> CircuitBuilder {
    CircuitBuilder::new(CircuitConfig::standard_recursion_config())
}

/// `assert_i64(x); assert_i64(y); assert_i64_less_if(true, x, y)`: the comparison behind Lt,
/// LtEq and Max.
#[test]
fn less_than_does_not_rely_on_generators() {
    let mut builder = new_builder();
    let x = builder.add_virtual_value();
    let y = builder.add_virtual_value();
    builder.assert_i64(x);
    builder.assert_i64(y);
    let t = builder._true();
    builder.assert_i64_less_if(t, x, y);
    builder.register_public_inputs(&x.elements);
    builder.register_public_inputs(&y.elements);
    let mut checker = Checker::new(builder.build::<C>());

    let claim = |a: [u64; 4], b: [u64; 4], is_true: bool| {
        let mut pw = PartialWitness::new();
        set_value(&mut pw, &x, a);
        set_value(&mut pw, &y, b);
        (pw, is_true)
    };
    let (min, max) = (i64::MIN, i64::MAX);
    let mut claims = vec![];
    for (a, b) in [
        (0, 1),
        (-1, 0),
        (min, max),
        ((1 << 32) - 1, 1 << 32),
        (-(1 << 32) - 1, -(1 << 32)),
        (5, 1 << 40),
    ] {
        claims.push(claim(int(a), int(b), true));
    }
    for (a, b) in [
        (0, 0),
        (1, 0),
        (5, 5),
        (0, -1),
        (max, min),
        (max, max),
        (min, min),
        (1 << 32, (1 << 32) - 1),
        (1 << 32, 1),
        (-1, -2),
        (1, -(1 << 32)),
        (-(1 << 32), -(1 << 32) - 1),
        (1 << 31, 0),
        (1 << 62, 1 << 31),
    ] {
        claims.push(claim(int(a), int(b), false));
    }
    // Operands that are not Ints.
    claims.push(claim([P - 1, 0, 0, TAG], int(0), false));
    claims.push(claim(int(0), [B32, 0, 0, TAG], false));
    claims.push(claim(int(0), [0, B32, 0, TAG], false));
    claims.push(claim(int(0), [1, 0, 0, 0], false));
    claims.push(claim(int(0), [1, 0, 1, TAG], false));
    claims.push(claim([P - 1, P - 1, 0, TAG], int(0), false));

    report(&attack("less-than", &mut checker, &claims));
}

/// `c = i64_add(x, y)` with `x`, `y` asserted to be i64: the circuit of Sum.
#[test]
fn addition_does_not_rely_on_generators() {
    let mut builder = new_builder();
    let x = builder.add_virtual_value();
    let y = builder.add_virtual_value();
    let c = builder.add_virtual_value();
    builder.assert_i64(x);
    builder.assert_i64(y);
    let sum = builder.i64_add(x, y);
    builder.connect_values(sum, c);
    for v in [x, y, c] {
        builder.register_public_inputs(&v.elements);
    }
    let mut checker = Checker::new(builder.build::<C>());

    let claim = |a: [u64; 4], b: [u64; 4], r: [u64; 4], is_true: bool| {
        let mut pw = PartialWitness::new();
        set_value(&mut pw, &x, a);
        set_value(&mut pw, &y, b);
        set_value(&mut pw, &c, r);
        (pw, is_true)
    };
    let (min, max) = (i64::MIN, i64::MAX);
    let mut claims = vec![];
    for (a, b) in [
        (0, 0),
        (1, 2),
        (-1, 1),
        (max, min),
        ((1 << 32) - 1, 1),
        (max - 1, 1),
        (min + 1, -1),
        (-(1 << 32), -1),
    ] {
        claims.push(claim(int(a), int(b), int(a + b), true));
    }
    for (a, b, r) in [
        // Off by one and by a limb.
        (0, 0, 1),
        (0, 0, 1 << 32),
        (0, 0, -1),
        (1, 2, 4),
        ((1 << 32) - 1, 1, 0),
        ((1 << 32) - 1, 1, 1 << 33),
        (-1, 1, 1 << 32),
        (5, -5, -(1 << 32)),
        // Overflow, with the wrapped result.
        (max, 1, min),
        (min, -1, max),
        (max, max, -2),
        (min, min, 0),
        (1 << 62, 1 << 62, min),
    ] {
        assert_ne!(a.checked_add(b), Some(r));
        claims.push(claim(int(a), int(b), int(r), false));
    }
    // Non-Int operands or result.
    claims.push(claim([P - 5, 0, 0, TAG], int(10), int(5), false));
    claims.push(claim([3, 0, 123, 456], int(4), int(7), false));
    claims.push(claim(int(3), int(4), [7, 0, 0, 0], false));
    claims.push(claim(int(3), int(4), [7 + B32, P - 1, 0, TAG], false));
    claims.push(claim([B32, 0, 0, TAG], int(0), int(1 << 32), false));

    report(&attack("addition", &mut checker, &claims));
}

/// `c = i64_mul(x, y)` with `x`, `y` asserted to be i64: the circuit of Product.
#[test]
fn multiplication_does_not_rely_on_generators() {
    let mut builder = new_builder();
    let x = builder.add_virtual_value();
    let y = builder.add_virtual_value();
    let c = builder.add_virtual_value();
    builder.assert_i64(x);
    builder.assert_i64(y);
    let prod = builder.i64_mul(x, y);
    builder.connect_values(prod, c);
    for v in [x, y, c] {
        builder.register_public_inputs(&v.elements);
    }
    let mut checker = Checker::new(builder.build::<C>());

    let claim = |a: [u64; 4], b: [u64; 4], r: [u64; 4], is_true: bool| {
        let mut pw = PartialWitness::new();
        set_value(&mut pw, &x, a);
        set_value(&mut pw, &y, b);
        set_value(&mut pw, &c, r);
        (pw, is_true)
    };
    let (min, max) = (i64::MIN, i64::MAX);
    let mut claims = vec![];
    for (a, b) in [
        (0, 0),
        (2, 3),
        (-2, 3),
        (-2, -3),
        (min, 1),
        (-(1 << 62), 2),
        (1 << 32, -(1 << 31)),
        (3037000499, 3037000499),
        ((1 << 32) + 1, (1 << 31) - 1),
        (max, -1),
        (0, min),
    ] {
        claims.push(claim(int(a), int(b), int(a * b), true));
    }
    for (a, b, r) in [
        // Off by one, by a limb, wrong sign.
        (2, 3, 7),
        (2, 3, -6),
        (-2, 3, 6),
        (0, 5, 1),
        (1 << 32, 1, 1),
        (-1, 1, -((1 << 32) + 1)),
        (1, 1, 1 + (1 << 32)),
        (3, 1 << 31, 1 << 31),
        // Overflow, with the wrapped result.
        (1 << 32, 1 << 32, 0),
        (1 << 31, 1 << 33, 0),
        (min, -1, min),
        (min, min, 0),
        (min, 2, 0),
        (1 << 62, 2, min),
        (
            3037000500,
            3037000500,
            3037000500i64.wrapping_mul(3037000500),
        ),
        (
            4294967295,
            4294967298,
            4294967295i64.wrapping_mul(4294967298),
        ),
        (max, max, 1),
        (max, 2, -2),
    ] {
        assert_ne!(a.checked_mul(b), Some(r));
        claims.push(claim(int(a), int(b), int(r), false));
    }
    // Non-Int operands or result. `(p + 1) / 2` is the field inverse of 2.
    claims.push(claim([P.div_ceil(2), 0, 0, TAG], int(2), int(1), false));
    claims.push(claim([3, 0, 123, 456], int(2), int(6), false));
    claims.push(claim(int(2), int(3), [6, 0, 0, 0], false));
    claims.push(claim(int(2), int(3), [6 + B32, P - 1, 0, TAG], false));

    report(&attack("multiplication", &mut checker, &claims));
}

/// `lt_mask(8, n)`: the mask must be `n` ones followed by zeros.
#[test]
fn lt_mask_does_not_rely_on_generators() {
    const LEN: usize = 8;
    let mut builder = new_builder();
    let n = builder.add_virtual_target();
    let claimed: Vec<Target> = builder.add_virtual_targets(LEN);
    let mask = builder.lt_mask(LEN, n);
    for (m, c) in mask.iter().zip(&claimed) {
        builder.connect(m.target, *c);
    }
    builder.register_public_input(n);
    builder.register_public_inputs(&claimed);
    let mut checker = Checker::new(builder.build::<C>());

    let claim = |n_val: u64, bits: [u64; LEN], is_true: bool| {
        let mut pw = PartialWitness::new();
        pw.set_target(n, F::from_canonical_u64(n_val)).unwrap();
        for (t, b) in claimed.iter().zip(bits) {
            pw.set_target(*t, F::from_canonical_u64(b)).unwrap();
        }
        (pw, is_true)
    };
    let ones = |k: usize| -> [u64; LEN] { std::array::from_fn(|i| (i < k) as u64) };
    let mut claims = vec![];
    for k in 0..=LEN {
        claims.push(claim(k as u64, ones(k), true));
    }
    for k in 0..LEN {
        // One position too many, one too few, the right count in the wrong place.
        claims.push(claim(k as u64, ones(k + 1), false));
        claims.push(claim(k as u64 + 1, ones(k), false));
        let mut shifted = ones(k + 1);
        shifted[0] = 0;
        claims.push(claim(k as u64, shifted, k == 0));
    }
    claims.push(claim(LEN as u64 + 1, ones(LEN), false));
    claims.push(claim(P - 1, ones(0), false));
    claims.push(claim(2, [2, 0, 0, 0, 0, 0, 0, 0], false));
    claims.push(claim(1, [0, 0, 0, 0, 0, 0, 0, 1], false));

    report(&attack("lt_mask", &mut checker, &claims));
}
