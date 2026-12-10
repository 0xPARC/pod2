//! Evidence (full circuit): recursion and introduction pods.
//!
//! The inputs of a MainPod are two plonky2 proofs. The attacker writes one of the circuits
//! ([`IntroCircuit`]: 9 free public inputs, no constraints), so its public inputs (statements
//! root, vd-set root, `is_main`) and the statements "in" its tree are arbitrary.
//!
//! What the tests establish, on the real circuit:
//!
//! - Honest chains verify: MainPod -> MainPod -> MainPod, opening and inheriting statements.
//! - A statement of an input pod can only be opened as it is in the pod's tree, at its index,
//!   from its slot.
//! - An input that claims `is_main = 1` must have its verifier data in the vd set; `is_main` is
//!   a bit; every input must use the outer pod's vd-set root; a pod proven under another vd set
//!   can't be an input.
//! - A statement opened from an intro pod enters the table as `Intro(vd_hash)(args)` whatever
//!   its raw predicate, except a raw `None`, which stays `None(args)` (known: f07). It keeps
//!   that predicate through any number of MainPods.
//! - Neither `Intro(vd)(args)` nor `None(args)` can be consumed as a native or custom
//!   statement: not by `TransitiveEqualFromStatements`, `LtToNotEqual`, as an entry
//!   (`Contains`) reference, by a template with a literal predicate, or by a wildcard-predicate
//!   template whose predicate is bound to something else.
//! - Only a MainPod's statements can be inherited (`extend_pod0_pub_statements`).
//!
//! The known gaps (f07, G3, H2) are confirmed in [`super::fullcircuit_01_known_issues`].
//!
//! ```text
//! cargo test --release --features mock --lib audit4::evidence_fullcircuit_recursion -- --test-threads=1 --nocapture
//! ```

use std::sync::LazyLock;

use plonky2::field::types::Field;

use super::{
    evidence_fullcircuit_custom::{cu, v, Cu, J_EQ55, J_FREE},
    fullcircuit_harness::*,
};
use crate::{
    backends::plonky2::mainpod::{self, OperationAux},
    dict,
    frontend::Operation as FOp,
    middleware::{
        containers::Dictionary, Hash, NativeOperation as NO, NativePredicate as NP, Predicate,
        VDSet, Value, F,
    },
};

/// An honest witness: universal row 0 is `Lt(1,2)`, row 1 is `Equal(3,3)`.
pub(crate) fn base() -> Job {
    let mut b = new_builder();
    b.priv_op(FOp::lt(1, 2)).unwrap();
    b.priv_op(FOp::eq(3, 3)).unwrap();
    job_from_builder(&b)
}

/// Put `pods` in the two input slots, with the vd-set proofs an honest prover would use (for
/// an input that isn't in the set: the proof of entry 0). Every open row opens statement 0 of
/// slot 0.
pub(crate) fn set_pods(job: &mut Job, pods: [&InPod; 2]) {
    let e = env();
    for (i, p) in pods.iter().enumerate() {
        job.pods[i] = (*p).clone();
        job.input.vd_mt_proofs[i] = e
            .vd_set
            .get_vds_proof(&p.vd)
            .unwrap_or_else(|_| e.vd_set.get_vds_proof_0());
    }
    let o = job.pods[0].open(0, 0);
    job.opens.iter_mut().for_each(|x| *x = o.clone());
}

/// Open statement `idx` of the pod in `slot` in input row `k`. Returns the table row, `k + 1`.
pub(crate) fn open(job: &mut Job, k: usize, slot: usize, idx: usize) -> usize {
    job.opens[k] = job.pods[slot].open(slot, idx);
    k + 1
}

/// Honest MainPod A: public statements `[Lt(1,2), Equal(3,3)]`.
pub(crate) static POD_A: LazyLock<InPod> = LazyLock::new(|| {
    let mut job = base();
    let f = Job::first_universal();
    job.publish(&[f, f + 1]);
    let proof = job.prove().expect_valid("pod A");
    job.as_pod(&proof, job.public_statements())
});

pub(crate) fn fake_dict() -> Dictionary {
    dict!({"k" => 6})
}

fn none_with(args: &[ArgF]) -> RawSt {
    RawSt::none().with_args(args)
}

// Statements of the attacker's intro pod.
pub(crate) const I_LT91: usize = 0; // raw Lt(9,1)
pub(crate) const I_NONE_ARGS: usize = 1; // raw None(1337, 4242)
pub(crate) const I_EQ78: usize = 2; // raw Equal(7,8)
pub(crate) const I_EQ89: usize = 3; // raw Equal(8,9)
pub(crate) const I_NONE78: usize = 4; // raw None(7,8)
pub(crate) const I_NONE89: usize = 5; // raw None(8,9)
pub(crate) const I_LT99: usize = 6; // raw Lt(9,9)
pub(crate) const I_NONE99: usize = 7; // raw None(9,9)
pub(crate) const I_CONTAINS: usize = 8; // raw Contains(fake, "k", 5)   (fake["k"] is 6)
pub(crate) const I_NONE_CONTAINS: usize = 9; // raw None(fake, "k", 5)
pub(crate) const I_NONE53: usize = 10; // raw None(5,3)
pub(crate) const I_LT53: usize = 11; // raw Lt(5,3)
pub(crate) const I_LT_AK: usize = 12; // raw Lt(fake["k"], 3): an anchored-key-shaped arg
pub(crate) const I_NONE_2391: usize = 13; // raw None(2, 3, 1, 9)

pub(crate) fn intro_statements() -> Vec<RawSt> {
    let fake = Value::from(fake_dict());
    let fake_root = fake_dict().commitment();
    let k = Value::from("k");
    let ak_arg = arg_fields(&key(fake_root, "k"));
    vec![
        RawSt::native(NP::Lt, &[lit(9), lit(1)]),
        none_with(&[lit(1337), lit(4242)]),
        RawSt::native(NP::Equal, &[lit(7), lit(8)]),
        RawSt::native(NP::Equal, &[lit(8), lit(9)]),
        none_with(&[lit(7), lit(8)]),
        none_with(&[lit(8), lit(9)]),
        RawSt::native(NP::Lt, &[lit(9), lit(9)]),
        none_with(&[lit(9), lit(9)]),
        RawSt::native(NP::Contains, &[lit(fake.clone()), lit(k.clone()), lit(5)]),
        none_with(&[lit(fake), lit(k), lit(5)]),
        none_with(&[lit(5), lit(3)]),
        RawSt::native(NP::Lt, &[lit(5), lit(3)]),
        RawSt::native(NP::Lt, &[ak_arg, lit(3)]),
        none_with(&[lit(2), lit(3), lit(1), lit(9)]),
    ]
}

/// The attacker's intro pod (`is_main = 0`, the right vd-set root).
pub(crate) static POD_I: LazyLock<InPod> = LazyLock::new(|| {
    let e = env();
    e.intro.pod(e.vd_set.root(), F::ZERO, intro_statements())
});

/// What statement `idx` of [`POD_I`] is once opened.
pub(crate) fn opened_intro(idx: usize) -> RawSt {
    intro_statements()[idx].normalized(false, POD_I.vd_hash())
}

#[test]
fn fullcircuit_recursion_controls() {
    let e = env();
    let f = Job::first_universal();
    let lt12 = RawSt::from(&nst(NP::Lt, vec![l(1), l(2)]));
    let eq33 = RawSt::from(&nst(NP::Equal, vec![l(3), l(3)]));
    assert_eq!(POD_A.raw_sts, vec![lt12.clone(), eq33.clone()]);

    // B opens both statements of A (slot 0) and publishes them with one of its own.
    let mut b = base();
    set_pods(&mut b, [&POD_A, &e.pad_pod]);
    let r0 = open(&mut b, 0, 0, 0);
    let r1 = open(&mut b, 1, 0, 1);
    b.publish(&[r0, r1, f]);
    let claimed = vec![lt12.clone(), eq33.clone(), lt12.clone()];
    let a = attack("control: B opens A[0], A[1] and adds Lt(1,2)", &b, &claimed);
    assert!(a.accepted, "{}", a.outcome.describe());
    let pod_b = b.as_pod(a.outcome.proof().unwrap(), claimed);

    // C opens a statement of B from slot 1: the third pod of the chain.
    let mut c = base();
    set_pods(&mut c, [&e.pad_pod, &pod_b]);
    let r0 = open(&mut c, 0, 1, 1);
    c.publish(&[r0]);
    let a = attack(
        "control: C opens B[1] = Equal(3,3) from slot 1",
        &c,
        std::slice::from_ref(&eq33),
    );
    assert!(a.accepted, "{}", a.outcome.describe());

    // D inherits A's statements and adds one.
    let mut d = base();
    set_pods(&mut d, [&POD_A, &e.pad_pod]);
    d.input.extend_pod0_pub_statements = true;
    let start = POD_A.raw_sts.iter().map(|s| s.hash()).collect::<Vec<_>>();
    let h = d.row(f + 1).hash();
    d.publish_with(&start, &[f + 1], &[h]);
    let claimed = vec![lt12.clone(), eq33.clone(), eq33.clone()];
    let a = attack(
        "control: D inherits A's statements and adds Equal(3,3)",
        &d,
        &claimed,
    );
    assert!(a.accepted, "{}", a.outcome.describe());

    // E opens statements of the attacker's intro pod. They enter as Intro(vd)(args) and never as
    // what their raw predicate says. (This control used to open `None(1337,4242)` too, which
    // entered as `None(args)` (known f07). Since the argument-kind encoding and the g03 fix, a
    // `None` statement with args is rejected, checked below; `Equal(7,8)` takes its place.)
    let intro_91 = opened_intro(I_LT91);
    let intro_78 = opened_intro(I_EQ78);
    assert_eq!(intro_91, RawSt::intro(POD_I.vd_hash(), &[lit(9), lit(1)]));
    assert_eq!(intro_78, RawSt::intro(POD_I.vd_hash(), &[lit(7), lit(8)]));
    let mut job = base();
    set_pods(&mut job, [&POD_I, &e.pad_pod]);
    let r0 = open(&mut job, 0, 0, I_LT91);
    let r1 = open(&mut job, 1, 0, I_EQ78);
    job.publish(&[r0, r1]);
    let claimed = vec![intro_91.clone(), intro_78.clone()];
    let a = attack(
        "control: E opens the intro pod's Lt(9,1) and Equal(7,8) as Intro(vd)(9,1), Intro(vd)(7,8)",
        &job,
        &claimed,
    );
    assert!(a.accepted, "{}", a.outcome.describe());
    let proof_e = a.outcome.proof().unwrap().clone();
    let raw_lt91 = intro_statements()[I_LT91].clone();
    assert!(!accepts(&proof_e, &[raw_lt91.clone(), intro_78.clone()]));

    // An intro pod's `None(1337,4242)` can't be opened.
    let none_args = opened_intro(I_NONE_ARGS);
    let mut job_none = base();
    set_pods(&mut job_none, [&POD_I, &e.pad_pod]);
    let r0 = open(&mut job_none, 0, 0, I_LT91);
    let r1 = open(&mut job_none, 1, 0, I_NONE_ARGS);
    job_none.publish(&[r0, r1]);
    let a = attack(
        "an intro pod's None(1337,4242) is rejected",
        &job_none,
        &[intro_91.clone(), none_args],
    );
    assert!(!a.accepted, "{}", a.outcome.describe());
    let pod_e = job.as_pod(&proof_e, claimed.clone());

    // G opens E's statements: through a MainPod they keep the same predicates.
    let mut g = base();
    set_pods(&mut g, [&pod_e, &e.pad_pod]);
    let r0 = open(&mut g, 0, 0, 0);
    let r1 = open(&mut g, 1, 0, 1);
    g.publish(&[r0, r1]);
    let a = attack(
        "control: G opens E's Intro(vd)(9,1) and Intro(vd)(7,8) unchanged",
        &g,
        &claimed,
    );
    assert!(a.accepted, "{}", a.outcome.describe());
    assert!(!accepts(a.outcome.proof().unwrap(), &[raw_lt91, intro_78]));
}

#[test]
fn fullcircuit_recursion_attacks() {
    let e = env();
    let f = Job::first_universal();
    let lt91 = RawSt::native(NP::Lt, &[lit(9), lit(1)]);
    let lt12 = RawSt::from(&nst(NP::Lt, vec![l(1), l(2)]));
    let eq33 = RawSt::from(&nst(NP::Equal, vec![l(3), l(3)]));
    let mut r = vec![];

    // Opening a statement of the honest pod A.
    {
        let mut job = base();
        set_pods(&mut job, [&POD_A, &e.pad_pod]);
        let r0 = open(&mut job, 0, 0, 0);
        job.opens[0].st_index = F::ONE;
        job.publish(&[r0]);
        r.push(attack(
            "A[0] opened with index 1",
            &job,
            std::slice::from_ref(&lt12),
        ));
    }
    {
        let mut job = base();
        set_pods(&mut job, [&POD_A, &e.pad_pod]);
        let r0 = open(&mut job, 0, 0, 0);
        job.opens[0].raw = lt91.clone();
        job.publish(&[r0]);
        r.push(attack(
            "A[0] opened with the content Lt(9,1)",
            &job,
            std::slice::from_ref(&lt91),
        ));
    }
    {
        let mut job = base();
        set_pods(&mut job, [&POD_A, &e.pad_pod]);
        let r0 = open(&mut job, 0, 0, 0);
        job.opens[0].raw.args[1] = lit(1);
        let claimed = [job.opens[0].raw.clone()];
        job.publish(&[r0]);
        r.push(attack(
            "A[0] opened with one arg changed (Lt(1,1))",
            &job,
            &claimed,
        ));
    }
    {
        let mut job = base();
        set_pods(&mut job, [&e.pad_pod, &POD_A]);
        open(&mut job, 0, 1, 0);
        job.opens[0].pod_index = F::ZERO;
        // (row 1 now claims: statement Lt(1,2), from the pod in slot 0, an intro pod)
        let h = lt12.hash();
        job.publish_with(&[], &[1], &[h]);
        r.push(attack(
            "A[0] (slot 1) opened as if it came from slot 0",
            &job,
            std::slice::from_ref(&lt12),
        ));
    }
    // An intro pod's statement opened from the slot of the MainPod: it would not be relabelled.
    {
        let mut job = base();
        set_pods(&mut job, [&POD_I, &POD_A]);
        open(&mut job, 0, 0, I_LT91);
        job.opens[0].pod_index = F::ONE;
        let h = lt91.hash();
        job.publish_with(&[], &[1], &[h]);
        r.push(attack(
            "intro pod's Lt(9,1) (slot 0) opened as if it came from the MainPod in slot 1",
            &job,
            std::slice::from_ref(&lt91),
        ));
    }
    // The attacker's circuit claims to be a MainPod.
    for (name, is_main) in [("1", F::ONE), ("2", F::TWO), ("p-1", F::NEG_ONE)] {
        let fake_main = e.intro.pod(e.vd_set.root(), is_main, vec![lt91.clone()]);
        let mut job = base();
        set_pods(&mut job, [&fake_main, &e.pad_pod]);
        job.opens[0].raw = lt91.clone();
        let h = lt91.hash();
        job.publish_with(&[], &[1], &[h]);
        r.push(attack(
            &format!("attacker circuit with is_main = {name}, its Lt(9,1) opened as native"),
            &job,
            std::slice::from_ref(&lt91),
        ));
    }
    // The intro pod's statement published under its raw predicate.
    {
        let mut job = base();
        set_pods(&mut job, [&POD_I, &e.pad_pod]);
        let r0 = open(&mut job, 0, 0, I_LT91);
        let h = lt91.hash();
        job.publish_with(&[], &[r0], &[h]);
        r.push(attack(
            "intro pod's Lt(9,1) published with the hash of the native Lt(9,1)",
            &job,
            std::slice::from_ref(&lt91),
        ));
    }
    // An input with another vd-set root.
    {
        let other_root = Hash([F::from_canonical_u64(7); 4]);
        let pod = e.intro.pod(other_root, F::ZERO, intro_statements());
        let mut job = base();
        set_pods(&mut job, [&pod, &e.pad_pod]);
        let r0 = open(&mut job, 0, 0, I_LT91);
        job.publish(&[r0]);
        r.push(attack(
            "intro pod with another vd-set root",
            &job,
            &[opened_intro(I_LT91)],
        ));
    }
    // Inheriting the statements of an intro pod.
    {
        let pod = e.intro.pod(e.vd_set.root(), F::ZERO, vec![lt91.clone()]);
        let mut job = base();
        set_pods(&mut job, [&pod, &e.pad_pod]);
        job.input.extend_pod0_pub_statements = true;
        let h = job.row(f).hash();
        job.publish_with(&[lt91.hash()], &[f], &[h]);
        r.push(attack(
            "extend_pod0 with an intro pod whose tree holds Lt(9,1)",
            &job,
            &[lt91.clone(), lt12.clone()],
        ));
    }
    {
        // ... or a non-boolean flag.
        let mut job = base();
        set_pods(&mut job, [&POD_A, &e.pad_pod]);
        job.input.extend_pod0_pub_statements = true;
        let start = POD_A.raw_sts.iter().map(|s| s.hash()).collect::<Vec<_>>();
        let h = job.row(f).hash();
        job.publish_with(&start, &[f], &[h]);
        job.ov(e.t.extend_pod0_pub_statements.target, F::TWO);
        r.push(attack(
            "extend_pod0 = 2",
            &job,
            &[lt12.clone(), eq33.clone(), lt12.clone()],
        ));
    }
    // A slot whose proof doesn't verify under the verifier data given for it.
    {
        let mut job = base();
        set_pods(&mut job, [&e.pad_pod, &POD_A]);
        job.pods[1].vd = e.intro.data.verifier_only.clone();
        let r0 = open(&mut job, 0, 1, 0);
        job.publish(&[r0]);
        let claimed = [job.row(r0)];
        r.push(attack(
            "slot 1: A's proof with the attacker circuit's verifier data",
            &job,
            &claimed,
        ));
    }
    // A pod proven under the attacker's vd set (which contains the attacker's circuit).
    {
        let evil = VDSet::new(&[
            e.data.verifier_only.clone(),
            e.intro.data.verifier_only.clone(),
        ]);
        assert_ne!(evil.root(), e.vd_set.root());
        let fake_main = e.intro.pod(evil.root(), F::ONE, vec![lt91.clone()]);
        let pad = e
            .intro
            .pod(evil.root(), F::ZERO, vec![RawSt::blank_intro(&[])]);
        let mut job = base();
        job.input.vds_set = evil.clone();
        job.pods = vec![fake_main.clone(), pad];
        job.input.vd_mt_proofs = vec![
            evil.get_vds_proof(&e.intro.data.verifier_only).unwrap(),
            evil.get_vds_proof_0(),
        ];
        let o = fake_main.open(0, 0);
        job.opens.iter_mut().for_each(|x| *x = o.clone());
        job.publish(&[1]);
        // This proves: it is a MainPod of the attacker's vd set. The verifier's root differs.
        let a = attack(
            "Lt(9,1) in a MainPod proven under the attacker's vd set",
            &job,
            std::slice::from_ref(&lt91),
        );
        let proof = a
            .outcome
            .proof()
            .expect("valid under the attacker's vd set")
            .clone();
        r.push(a);
        // ... and it can't be laundered through a MainPod of the real vd set.
        let evil_pod = job.as_pod(&proof, vec![lt91.clone()]);
        let mut job = base();
        set_pods(&mut job, [&evil_pod, &e.pad_pod]);
        let r0 = open(&mut job, 0, 0, 0);
        job.publish(&[r0]);
        r.push(attack(
            "that pod as an input of a MainPod of the real vd set",
            &job,
            std::slice::from_ref(&lt91),
        ));
    }
    assert_all_rejected(&r);
}

/// The custom-predicate fixture with the attacker's intro pod in slot 0 and all its statements
/// opened: statement `i` is in table row `i + 1`.
pub(crate) fn cu_with_intro() -> Cu {
    let mut s = cu();
    set_pods(&mut s.job, [&POD_I, &env().pad_pod]);
    for i in 0..intro_statements().len() {
        open(&mut s.job, i, 0, i);
    }
    s
}

/// What can be done with injected `Intro(vd)(args)` and `None(args)` rows: nothing that yields
/// a native or custom statement.
#[test]
fn fullcircuit_recursion_injected_rows_are_inert() {
    let f = Job::first_universal();
    let row = |i: usize| i + 1;
    let fake_root = fake_dict().commitment();
    let mut r = vec![];
    let mut native = |name: &str, st: mainpod::Statement, op: NO, args: &[usize]| {
        let mut s = cu_with_intro();
        s.job
            .set_row(J_FREE, st.clone(), op, args, OperationAux::None);
        s.job.publish(&[f + J_FREE]);
        r.push(attack(name, &s.job, &[RawSt::from(&st)]));
    };
    let eq79 = nst(NP::Equal, vec![l(7), l(9)]);
    native(
        "Equal(7,9) <- TransitiveEq(Intro(vd)(7,8), Intro(vd)(8,9))",
        eq79.clone(),
        NO::TransitiveEqualFromStatements,
        &[row(I_EQ78), row(I_EQ89)],
    );
    native(
        "Equal(7,9) <- TransitiveEq(None(7,8), None(8,9))",
        eq79,
        NO::TransitiveEqualFromStatements,
        &[row(I_NONE78), row(I_NONE89)],
    );
    let ne99 = nst(NP::NotEqual, vec![l(9), l(9)]);
    native(
        "NotEqual(9,9) <- LtToNotEqual(Intro(vd)(9,9))",
        ne99.clone(),
        NO::LtToNotEqual,
        &[row(I_LT99)],
    );
    native(
        "NotEqual(9,9) <- LtToNotEqual(None(9,9))",
        ne99,
        NO::LtToNotEqual,
        &[row(I_NONE99)],
    );
    let lt_ak = nst(NP::Lt, vec![key(fake_root, "k"), l(6)]);
    native(
        "Lt(fake.k,6) <- LtFromEntries(Intro(vd)(fake,k,5) as the entry)",
        lt_ak.clone(),
        NO::LtFromEntries,
        &[row(I_CONTAINS), 0],
    );
    native(
        "Lt(fake.k,6) <- LtFromEntries(None(fake,k,5) as the entry)",
        lt_ak,
        NO::LtFromEntries,
        &[row(I_NONE_CONTAINS), 0],
    );
    let eq_ak = nst(NP::Equal, vec![key(fake_root, "k"), l(5)]);
    native(
        "Equal(fake.k,5) <- EqualFromEntries(Intro(vd)(fake,k,5) as the entry)",
        eq_ak.clone(),
        NO::EqualFromEntries,
        &[row(I_CONTAINS), 0],
    );
    native(
        "Equal(fake.k,5) <- EqualFromEntries(None(fake,k,5) as the entry)",
        eq_ak,
        NO::EqualFromEntries,
        &[row(I_NONE_CONTAINS), 0],
    );
    let lt53 = nst(NP::Lt, vec![l(5), l(3)]);
    native(
        "Lt(5,3) <- ReplaceValueWithEntry(None(5,3)) (predicate changed)",
        lt53.clone(),
        NO::ReplaceValueWithEntry,
        &[0, 0, 0, 0, 0, row(I_NONE53)],
    );
    native(
        "Lt(5,3) <- ReplaceValueWithEntry(Intro(vd)(5,3)) (predicate changed)",
        lt53.clone(),
        NO::ReplaceValueWithEntry,
        &[0, 0, 0, 0, 0, row(I_LT53)],
    );
    native(
        "Lt(5,3) <- LtFromEntries with the rows None(5,3) as operands",
        lt53.clone(),
        NO::LtFromEntries,
        &[row(I_NONE53), row(I_NONE53)],
    );
    native("Lt(5,3) <- None op", lt53, NO::None, &[]);
    drop(native);

    let mut custom = |name: &str, build: &dyn Fn(&mut Cu) -> mainpod::Statement| {
        let mut s = cu_with_intro();
        let st = build(&mut s);
        s.job.publish(&[f + J_FREE]);
        r.push(attack(name, &s.job, &[RawSt::from(&st)]));
    };
    custom(
        "both(5,3) with op args [Intro(vd)(5,3), Equal(5,5)]",
        &|s| {
            let p = s.both.clone();
            s.set_custom(
                J_FREE,
                &p,
                vec![l(5), l(3)],
                &p,
                vec![v(5), v(3)],
                &[row(I_LT53), f + J_EQ55],
            )
        },
    );
    custom("both(5,3) with op args [None(5,3), Equal(5,5)]", &|s| {
        let p = s.both.clone();
        s.set_custom(
            J_FREE,
            &p,
            vec![l(5), l(3)],
            &p,
            vec![v(5), v(3)],
            &[row(I_NONE53), f + J_EQ55],
        )
    });
    let lt = Value::from(Predicate::Native(NP::Lt));
    custom("wc(Lt,5,3) with op arg Intro(vd)(5,3)", &|s| {
        let p = s.wc.clone();
        s.set_custom(
            J_FREE,
            &p,
            vec![l(lt.clone()), l(5), l(3)],
            &p,
            vec![lt.clone(), v(5), v(3)],
            &[row(I_LT53)],
        )
    });
    custom("wc(Lt,5,3) with op arg None(5,3)", &|s| {
        let p = s.wc.clone();
        s.set_custom(
            J_FREE,
            &p,
            vec![l(lt.clone()), l(5), l(3)],
            &p,
            vec![lt.clone(), v(5), v(3)],
            &[row(I_NONE53)],
        )
    });
    // The statement names Lt but the entry binds the wildcard to None.
    let none = Value::from(Predicate::Native(NP::None));
    custom(
        "wc(Lt,5,3) claimed, the entry's wildcard p bound to None, op arg None(5,3)",
        &|s| {
            let p = s.wc.clone();
            s.set_custom(
                J_FREE,
                &p,
                vec![l(lt.clone()), l(5), l(3)],
                &p,
                vec![none.clone(), v(5), v(3)],
                &[row(I_NONE53)],
            )
        },
    );
    drop(custom);
    assert_all_rejected(&r);
}
