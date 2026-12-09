//! Evidence (full circuit): a pod of the shape digital-objects-network verifies.
//!
//! DO's verifier is given one statement, `TxFinalized(state_root, tx_final, nullifiers,
//! created)`, and rebuilds the public inputs
//! `[Array([st.hash()]).commitment(), DEFAULT_VD_SET.root(), 1]`. The harness's [`accepts`]
//! does the same. Here the statement is `fin(a, b, c, d)`, a custom predicate with four public
//! args, a private wildcard used as a predicate (like txlib's `guard`) and a native template:
//!
//! ```text
//! allow(a, b, c, d) = AND( Equal(a, b)  Lt(c, d) )
//! fin(a, b, c, d, private: g) = AND( g(a, b, c, d)  Lt(c, d) )
//! ```
//!
//! The tests pass while the rebuilt public inputs match a proof only if exactly that statement
//! (that predicate of that batch, those four args, alone) is a verified row.
//!
//! The known gap of wildcard predicates (f07: `g` can be bound to `None`) is confirmed on this
//! shape in [`super::fullcircuit_01_known_issues`].
//!
//! ```text
//! cargo test --release --features mock --lib audit4::evidence_fullcircuit_do_shape -- --test-threads=1 --nocapture
//! ```

use std::collections::HashMap;

use super::{evidence_fullcircuit_custom::write_custom, fullcircuit_harness::*};
use crate::{
    backends::plonky2::mainpod::{self, OperationAux},
    dict,
    frontend::Operation as FOp,
    lang::load_module,
    middleware::{
        containers::Dictionary, CustomPredicateRef, Hash, NativeOperation as NO,
        NativePredicate as NP, OperationType, Predicate, StatementArg, Value,
    },
};

pub(crate) const DO_MODULE: &str = r#"
    allow(a, b, c, d) = AND( Equal(a, b)  Lt(c, d) )
    fin(a, b, c, d, private: g) = AND( g(a, b, c, d)  Lt(c, d) )
"#;

pub(crate) struct Do {
    pub job: Job,
    pub allow: CustomPredicateRef,
    pub fin: CustomPredicateRef,
    pub d: Hash,
}
// Universal rows of the honest witness.
#[allow(dead_code)]
pub(crate) const J_EQ11: usize = 0;
pub(crate) const J_LT34: usize = 1;
pub(crate) const J_ALLOW: usize = 2; // allow(1, 1, 3, 4)
pub(crate) const J_FIN: usize = 3; // fin(1, 1, 3, 4)
pub(crate) const J_CONTAINS_E: usize = 4; // Contains(d, "e", {})
pub(crate) const J_LT19: usize = 5;
pub(crate) const J_SPARE: usize = 6; // allow(1, 1, 1, 9): its verification slot is reused
pub(crate) const J_FREE: usize = 7;

pub(crate) fn do_pod() -> Do {
    let e = env();
    let module = load_module(DO_MODULE, "audit4do", &e.params, &[]).expect("module");
    let allow = module.batch.predicate_ref_by_name("allow").unwrap();
    let fin = module.batch.predicate_ref_by_name("fin").unwrap();
    let empty = Value::from(Dictionary::new(HashMap::new()));
    let d = dict!({"e" => empty.clone()});
    let mut b = new_builder();
    let eq11 = b.priv_op(FOp::eq(1, 1)).unwrap();
    let lt34 = b.priv_op(FOp::lt(3, 4)).unwrap();
    let st_allow = b
        .priv_op(FOp::custom(allow.clone(), [eq11.clone(), lt34.clone()]))
        .unwrap();
    b.priv_op(FOp::custom(fin.clone(), [st_allow, lt34]))
        .unwrap();
    b.priv_op(FOp::dict_contains(d.clone(), "e", empty))
        .unwrap();
    let lt19 = b.priv_op(FOp::lt(1, 9)).unwrap();
    b.priv_op(FOp::custom(allow.clone(), [eq11, lt19])).unwrap();
    let job = job_from_builder(&b);
    assert_eq!(job.first_free(), J_FREE, "unexpected layout");
    Do {
        job,
        allow,
        fin,
        d: d.commitment(),
    }
}

pub(crate) fn fin_statement(fin: &CustomPredicateRef, args: [i64; 4]) -> mainpod::Statement {
    mainpod::Statement(
        Predicate::Custom(fin.clone()),
        args.iter().map(|x| l(*x)).collect(),
    )
}

impl Do {
    /// Write `fin(st_args)` in the free row, checked with the wildcard values `wildcards`
    /// (`a, b, c, d, g`) against table rows `op_rows`.
    pub(crate) fn write_fin(
        &mut self,
        st_args: Vec<StatementArg>,
        wildcards: Vec<Value>,
        op_rows: &[usize],
    ) -> mainpod::Statement {
        let fin = self.fin.clone();
        write_custom(
            &mut self.job,
            J_FREE,
            J_SPARE,
            &fin,
            st_args,
            &fin,
            wildcards,
            op_rows,
        )
    }
}

fn ints(xs: &[i64]) -> Vec<Value> {
    xs.iter().map(|x| Value::from(*x)).collect()
}

/// The honest pod: one public statement. The verifier accepts it for that statement only.
#[test]
fn fullcircuit_do_shape_exact_statement() {
    let f = Job::first_universal();
    let mut s = do_pod();
    s.job.publish(&[f + J_FIN]);
    let st = fin_statement(&s.fin, [1, 1, 3, 4]);
    let a = attack(
        "control: fin(1,1,3,4) with g = allow",
        &s.job,
        &[RawSt::from(&st)],
    );
    assert!(a.accepted, "{}", a.outcome.describe());
    let proof = a.outcome.proof().unwrap();
    for other in [[1, 1, 3, 5], [2, 2, 3, 4], [1, 1, 4, 3], [0, 0, 0, 0]] {
        let st = fin_statement(&s.fin, other);
        assert!(
            !accepts(proof, &[RawSt::from(&st)]),
            "accepted for fin{other:?}"
        );
    }
    // Not for the same args under another predicate of the batch, nor with a fifth arg, nor for
    // two statements.
    let allow = mainpod::Statement(
        Predicate::Custom(s.allow.clone()),
        vec![l(1), l(1), l(3), l(4)],
    );
    assert!(!accepts(proof, &[RawSt::from(&allow)]));
    let mut five = st.clone();
    five.1.push(l(0));
    assert!(!accepts(proof, &[RawSt::from(&five)]));
    assert!(!accepts(proof, &[RawSt::from(&st), RawSt::from(&st)]));

    // The free-row writer with the honest values is accepted too (control for the attacks).
    let mut s = do_pod();
    let g = Value::from(Predicate::Custom(s.allow.clone()));
    let mut w = ints(&[1, 1, 3, 4]);
    w.push(g);
    let st = s.write_fin(vec![l(1), l(1), l(3), l(4)], w, &[f + J_ALLOW, f + J_LT34]);
    s.job.publish(&[f + J_FREE]);
    let a = attack(
        "control: fin(1,1,3,4) written again in the free row",
        &s.job,
        &[RawSt::from(&st)],
    );
    assert!(a.accepted, "{}", a.outcome.describe());
}

#[test]
fn fullcircuit_do_shape_attacks() {
    let f = Job::first_universal();
    let mut r = vec![];
    let g_allow = |s: &Do| Value::from(Predicate::Custom(s.allow.clone()));
    let lt = Value::from(Predicate::Native(NP::Lt));
    let with = |xs: &[i64], g: Value| {
        let mut w = ints(xs);
        w.push(g);
        w
    };
    let lits = |xs: &[i64]| xs.iter().map(|x| l(*x)).collect::<Vec<_>>();

    // The hash in the tree is not the row's.
    {
        let mut s = do_pod();
        let fake = RawSt::from(&fin_statement(&s.fin, [2, 3, 9, 1]));
        s.job.publish_with(&[], &[f + J_FIN], &[fake.hash()]);
        r.push(attack(
            "row fin(1,1,3,4) published with the hash of fin(2,3,9,1)",
            &s.job,
            &[fake],
        ));
    }
    // Statement args differ from what the templates saw.
    for (name, args) in [
        ("fin(1,2,3,4)", [1, 2, 3, 4]),
        ("fin(1,1,4,3)", [1, 1, 4, 3]),
        ("fin(1,1,3,9)", [1, 1, 3, 9]),
    ] {
        let mut s = do_pod();
        let g = g_allow(&s);
        let st = s.write_fin(
            lits(&args),
            with(&args, g.clone()),
            &[f + J_ALLOW, f + J_LT34],
        );
        s.job.publish(&[f + J_FREE]);
        r.push(attack(
            &format!("{name} with op args [allow(1,1,3,4), Lt(3,4)], wildcards = its args"),
            &s.job,
            &[RawSt::from(&st)],
        ));

        let mut s = do_pod();
        let st = s.write_fin(
            lits(&args),
            with(&[1, 1, 3, 4], g),
            &[f + J_ALLOW, f + J_LT34],
        );
        s.job.publish(&[f + J_FREE]);
        r.push(attack(
            &format!("{name} with op args [allow(1,1,3,4), Lt(3,4)], wildcards (1,1,3,4)"),
            &s.job,
            &[RawSt::from(&st)],
        ));
    }
    // g bound to a native predicate: g(a,b,c,d) = Lt(3,4,c,d) is matched by the 2-arg Lt(3,4)
    // only with c = d = 0 (known arity gap, f07), and then Lt(c,d) fails.
    {
        let mut s = do_pod();
        let zero = Value::from(Dictionary::new(HashMap::new())); // raw value 0
        let st_args = vec![l(3), l(4), l(zero.clone()), l(zero.clone())];
        let w = vec![
            Value::from(3),
            Value::from(4),
            zero.clone(),
            zero,
            lt.clone(),
        ];
        let st = s.write_fin(st_args, w, &[f + J_LT34, f + J_LT34]);
        s.job.publish(&[f + J_FREE]);
        r.push(attack(
            "fin(3,4,0,0) with g = Lt, op args [Lt(3,4), Lt(3,4)]",
            &s.job,
            &[RawSt::from(&st)],
        ));
    }
    {
        let mut s = do_pod();
        let st = s.write_fin(
            lits(&[3, 4, 1, 9]),
            with(&[3, 4, 1, 9], lt.clone()),
            &[f + J_LT34, f + J_LT19],
        );
        s.job.publish(&[f + J_FREE]);
        r.push(attack(
            "fin(3,4,1,9) with g = Lt, op args [Lt(3,4), Lt(1,9)]",
            &s.job,
            &[RawSt::from(&st)],
        ));
    }
    // ReplaceValueWithEntry (known: H2) can append an anchored key to the statement, but the
    // result is another statement: the verifier's 4-arg statement doesn't match it.
    {
        let mut s = do_pod();
        let mut st = fin_statement(&s.fin, [1, 1, 3, 4]);
        let four = RawSt::from(&st);
        st.1.push(key(s.d, "e"));
        s.job.set_row(
            J_FREE,
            st,
            NO::ReplaceValueWithEntry,
            &[0, 0, 0, 0, f + J_CONTAINS_E, f + J_FIN],
            OperationAux::None,
        );
        s.job.publish(&[f + J_FREE]);
        r.push(attack(
            "fin(1,1,3,4,d.e) proven, the verifier is told fin(1,1,3,4)",
            &s.job,
            &[four],
        ));
    }
    // Two public statements, the verifier is told one.
    {
        let mut s = do_pod();
        s.job.publish(&[f + J_LT34, f + J_FIN]);
        let st = RawSt::from(&fin_statement(&s.fin, [1, 1, 3, 4]));
        r.push(attack(
            "[Lt(3,4), fin(1,1,3,4)] published, the verifier is told [fin(1,1,3,4)]",
            &s.job,
            &[st],
        ));
    }
    // A predicate with the same name and arity from the attacker's own batch.
    {
        let e = env();
        let s = do_pod();
        let evil = load_module(
            r#"
                allow(a) = AND( Equal(a, a) )
                fin(a, b, c, d) = AND( Equal(a, a)  Equal(b, b)  Equal(c, c)  Equal(d, d) )
            "#,
            "audit4do",
            &e.params,
            &[],
        )
        .expect("module");
        let evil_fin = evil.batch.predicate_ref_by_name("fin").unwrap();
        let mut b = new_builder();
        let e2 = b.priv_op(FOp::eq(2, 2)).unwrap();
        let e3 = b.priv_op(FOp::eq(3, 3)).unwrap();
        let e9 = b.priv_op(FOp::eq(9, 9)).unwrap();
        let e1 = b.priv_op(FOp::eq(1, 1)).unwrap();
        b.pub_op(FOp::custom(evil_fin.clone(), [e2, e3, e9, e1]))
            .unwrap();
        let job = job_from_builder(&b);
        let evil_st = RawSt::from(&fin_statement(&evil_fin, [2, 3, 9, 1]));
        let a = attack(
            "control: the attacker's own fin(2,3,9,1) (another batch)",
            &job,
            &[evil_st],
        );
        assert!(a.accepted, "{}", a.outcome.describe());
        let real_st = RawSt::from(&fin_statement(&s.fin, [2, 3, 9, 1]));
        r.push(attack(
            "the attacker's fin(2,3,9,1), the verifier is told the real fin(2,3,9,1)",
            &job,
            &[real_st],
        ));
        // ... and with the real batch id forced into the attacker's table entry, so that the
        // row can hold the real `fin(2,3,9,1)` (same index in both batches).
        assert_eq!(evil_fin.index, s.fin.index);
        let mut job = job;
        let j = job.public_rows()[0] - f;
        let c = match job.input.operations[j].2 {
            OperationAux::CustomPredVerifyIndex(c) => c,
            _ => unreachable!(),
        };
        let real_id = s.fin.batch.id();
        let t = &e.t;
        let ti = job
            .input
            .custom_predicates_with_mpt_proofs
            .iter()
            .position(|(cpr, _)| *cpr == evil_fin)
            .unwrap();
        job.ov_slice(&t.custom_predicates[ti].id.elements, &real_id.0);
        let entry = &t.aux_table_input.custom_predicate_verifications[c];
        job.ov_slice(&entry.custom_predicate.id.elements, &real_id.0);
        let st = fin_statement(&s.fin, [2, 3, 9, 1]);
        *job.st_mut(j) = st.clone();
        job.input.operations[j].0 = OperationType::Custom(s.fin.clone());
        job.publish(&[f + j]);
        r.push(attack(
            "the attacker's fin body with the real batch id forced into its table entry",
            &job,
            &[RawSt::from(&st)],
        ));
    }
    assert_all_rejected(&r);
}
