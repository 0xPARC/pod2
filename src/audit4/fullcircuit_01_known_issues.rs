//! # Known issues f07, G3 and H2, confirmed on the full circuit (no new finding)
//!
//! Earlier passes showed these on isolated gadgets. Here each one is a real proof of the real
//! recursive MainPod circuit (`Params::default()`), verified with the public inputs a verifier
//! rebuilds from the statement list. The tests pass while the issues are present.
//!
//! ## Where
//!
//! `src/backends/plonky2/circuits/mainpod/mod.rs` at `e1f6ddb6`:
//! - H2: `verify_replace_value_with_entry_circuit` (L1268). A `Contains(d, k, v)` whose value
//!   has raw value 0 can be "substituted" into a padding arg (`None` encodes as the literal 0),
//!   so `P(a, b)` becomes `P(a, b, d.k)`.
//! - f07: `normalize_statement_circuit` (L1541) keeps a raw `None(args…)` of an intro pod as
//!   is; `make_custom_statement_circuit` (L1470) lets a wildcard predicate be bound to `None`.
//! - G3: `build_input_statement_region_circuit` (L520) doesn't require the args of an intro
//!   statement to be values.
//!
//! ## Impact
//!
//! As already reported. What the full circuit adds:
//! - The three compose as expected and survive recursion (a MainPod republishes the injected
//!   `None(args)`; the next MainPod opens it unchanged).
//! - f07 on a DO-shaped predicate `fin(a, b, c, d, private: g) = AND(g(a, b, c, d) Lt(c, d))`:
//!   with an intro pod stating `None(2, 3, 1, 9)`, `fin(2, 3, 1, 9)` is proven and the
//!   DO-style verifier accepts it, although no `allow`-like predicate holds. This needs `g` to
//!   be constrained by nothing else in the predicate. It is the documented f07 consequence,
//!   not a new one.
//! - None of them yields a false *native* statement or a false custom statement whose
//!   templates all have literal predicates: see the rejected attacks in
//!   [`super::evidence_fullcircuit_recursion`], [`super::evidence_fullcircuit_custom`] and
//!   [`super::evidence_fullcircuit_do_shape`].
//!
//! ## Does it affect DO
//!
//! Only if a predicate reachable from `TxFinalized` has a wildcard predicate that nothing else
//! binds. In txlib the `guard` wildcard also appears as an arg of `tx::TxInsert(…, guard)` /
//! `TxMutate` / `TxDelete`, which binds it (as analysed for f07). DO's pin `331a1145` has the
//! same circuit code for f07 and G3; H2 is also present there.
//!
//! ## Suggested fix
//!
//! As for f07, G3 and H2: relabel or reject an intro pod's `None` statement with args; require
//! intro statement args to be values; in `ReplaceValueWithEntry` only substitute args below
//! the statement's arity (or reject a substitution into a `None` arg); reject a wildcard
//! predicate bound to `None`.
//!
//! ```text
//! cargo test --release --features mock --lib audit4::fullcircuit_01_known_issues -- --test-threads=1 --nocapture
//! ```

use std::collections::HashMap;

use super::{
    evidence_fullcircuit_custom::{cu, v, J_BOTH, J_CONTAINS_E, J_FREE},
    evidence_fullcircuit_do_shape::{self as doshape, do_pod, fin_statement},
    evidence_fullcircuit_native_ops::scratch,
    evidence_fullcircuit_recursion::{
        base, cu_with_intro, intro_statements, open, opened_intro, set_pods, I_LT_AK, I_NONE_2391,
        I_NONE_ARGS, POD_I,
    },
    fullcircuit_harness::*,
};
use crate::{
    backends::plonky2::mainpod::{self, OperationAux},
    middleware::{
        containers::Dictionary, NativeOperation as NO, NativePredicate as NP, Predicate, Value,
    },
};

fn must_accept(name: &str, job: &Job, claimed: &[RawSt]) -> Attack {
    let a = attack(name, job, claimed);
    assert!(a.accepted, "the issue is no longer present: {}", a.line());
    a
}

/// known: H2. `ReplaceValueWithEntry` writes an anchored key into a padding arg.
#[test]
#[should_panic(expected = "the issue is no longer present")]
fn fullcircuit_known_h2_replace_fills_padding_args() {
    let fu = Job::first_universal();
    // Native statement: Lt(1,2) becomes Lt(1,2,d.e).
    let mut s = scratch();
    let st = nst(NP::Lt, vec![l(1), l(2), key(s.d, "e")]);
    s.job.set_row(
        s.j,
        st.clone(),
        NO::ReplaceValueWithEntry,
        &[0, 0, s.c_e, 0, 0, s.lt12],
        OperationAux::None,
    );
    s.job.publish(&[fu + s.j]);
    must_accept(
        "H2: Lt(1,2,d.e) <- Replace(Lt(1,2), Contains(d,e,{}))",
        &s.job,
        &[RawSt::from(&st)],
    );

    // All padding slots at once.
    let mut s = scratch();
    let k = key(s.d, "e");
    let st = nst(NP::Lt, vec![l(1), l(2), k.clone(), k.clone(), k]);
    s.job.set_row(
        s.j,
        st.clone(),
        NO::ReplaceValueWithEntry,
        &[0, 0, s.c_e, s.c_e, s.c_e, s.lt12],
        OperationAux::None,
    );
    s.job.publish(&[fu + s.j]);
    must_accept("H2: Lt(1,2,d.e,d.e,d.e)", &s.job, &[RawSt::from(&st)]);

    // The constant None row: None(d.e).
    let mut s = scratch();
    let st = nst(NP::None, vec![key(s.d, "e")]);
    s.job.set_row(
        s.j,
        st.clone(),
        NO::ReplaceValueWithEntry,
        &[s.c_e, 0, 0, 0, 0, 0],
        OperationAux::None,
    );
    s.job.publish(&[fu + s.j]);
    must_accept(
        "H2: None(d.e) <- Replace(None, Contains(d,e,{}))",
        &s.job,
        &[RawSt::from(&st)],
    );

    // A custom statement: both(5,9) becomes both(5,9,d.e).
    let mut s = cu();
    let st = mainpod::Statement(
        Predicate::Custom(s.both.clone()),
        vec![l(5), l(9), key(s.d, "e")],
    );
    s.job.set_row(
        J_FREE,
        st.clone(),
        NO::ReplaceValueWithEntry,
        &[0, 0, fu + J_CONTAINS_E, 0, 0, fu + J_BOTH],
        OperationAux::None,
    );
    s.job.publish(&[fu + J_FREE]);
    must_accept(
        "H2: both(5,9,d.e) <- Replace(both(5,9), Contains(d,e,{}))",
        &s.job,
        &[RawSt::from(&st)],
    );
}

/// known: f07. A wildcard predicate bound to `None`.
#[test]
#[should_panic(expected = "the issue is no longer present")]
fn fullcircuit_known_f07_wildcard_predicate_bound_to_none() {
    let fu = Job::first_universal();
    let none = Value::from(Predicate::Native(NP::None));
    let zero = Value::from(Dictionary::new(HashMap::new())); // raw value 0

    // The constant None row satisfies p(a, b) with p = None, a = b = 0.
    let mut s = cu();
    let wc = s.wc.clone();
    let st = s.set_custom(
        J_FREE,
        &wc,
        vec![l(none.clone()), l(zero.clone()), l(zero.clone())],
        &wc,
        vec![none.clone(), zero.clone(), zero],
        &[0],
    );
    s.job.publish(&[fu + J_FREE]);
    must_accept(
        "f07: wc(None, 0, 0) from the constant None row",
        &s.job,
        &[RawSt::from(&st)],
    );

    // An intro pod's None(1337, 4242) gives wc(None, 1337, 4242).
    let mut s = cu_with_intro();
    let st = s.set_custom(
        J_FREE,
        &wc,
        vec![l(none.clone()), l(1337), l(4242)],
        &wc,
        vec![none.clone(), v(1337), v(4242)],
        &[I_NONE_ARGS + 1],
    );
    s.job.publish(&[fu + J_FREE]);
    must_accept(
        "f07: wc(None, 1337, 4242) from an intro pod's None(1337,4242)",
        &s.job,
        &[RawSt::from(&st)],
    );
}

/// known: f07, on the DO shape. `fin(2,3,1,9)` with `g = None` and an injected
/// `None(2,3,1,9)`; no `allow(2,3,1,9)` exists (2 != 3).
#[test]
#[should_panic(expected = "the issue is no longer present")]
fn fullcircuit_known_f07_do_shaped_statement() {
    let fu = Job::first_universal();
    let e = env();
    let none = Value::from(Predicate::Native(NP::None));
    let mut s = do_pod();
    set_pods(&mut s.job, [&POD_I, &e.pad_pod]);
    let none_row = open(&mut s.job, 0, 0, I_NONE_2391);
    let w = vec![v(2), v(3), v(1), v(9), none];
    let st = s.write_fin(
        vec![l(2), l(3), l(1), l(9)],
        w,
        &[none_row, fu + doshape::J_LT19],
    );
    assert_eq!(st, fin_statement(&s.fin, [2, 3, 1, 9]));
    s.job.publish(&[fu + doshape::J_FREE]);
    must_accept(
        "f07: fin(2,3,1,9) with g = None and an intro pod's None(2,3,1,9)",
        &s.job,
        &[RawSt::from(&st)],
    );
}

/// known: f07 / G3. Injected statements go through recursion unchanged, anchored-key-shaped
/// args included.
#[test]
#[should_panic(expected = "the issue is no longer present")]
fn fullcircuit_known_g3_f07_injected_statements_survive_recursion() {
    let e = env();
    // P opens the intro pod's None(1337,4242) and Lt(fake.k, 3) (relabelled Intro(vd)).
    let mut p = base();
    set_pods(&mut p, [&POD_I, &e.pad_pod]);
    let r0 = open(&mut p, 0, 0, I_NONE_ARGS);
    let r1 = open(&mut p, 1, 0, I_LT_AK);
    p.publish(&[r0, r1]);
    let claimed = vec![opened_intro(I_NONE_ARGS), opened_intro(I_LT_AK)];
    assert_eq!(claimed[0], intro_statements()[I_NONE_ARGS]);
    assert_ne!(
        claimed[1].args[0][4..],
        [crate::middleware::F::default(); 4],
        "an anchored key arg"
    );
    let a = must_accept(
        "G3/f07: a MainPod publishes None(1337,4242) and Intro(vd)(fake.k, 3)",
        &p,
        &claimed,
    );
    let pod_p = p.as_pod(a.outcome.proof().unwrap(), claimed.clone());

    // Q opens them from the MainPod P.
    let mut q = base();
    set_pods(&mut q, [&pod_p, &e.pad_pod]);
    let r0 = open(&mut q, 0, 0, 0);
    let r1 = open(&mut q, 1, 0, 1);
    q.publish(&[r0, r1]);
    must_accept(
        "G3/f07: the next MainPod opens both unchanged",
        &q,
        &claimed,
    );
}
