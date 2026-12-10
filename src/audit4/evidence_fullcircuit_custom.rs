//! Evidence (full circuit): custom predicates.
//!
//! Same method as [`super::evidence_fullcircuit_native_ops`]. The test passes while every
//! deviation is rejected and the controls are accepted.
//!
//! Covered: an AND predicate with one template unsatisfied (by another statement, by the None
//! row, by a padding row); an OR predicate with no template satisfied; the statement's
//! predicate differing from the verified one (wrong index); a verification entry that doesn't
//! match the batch (AND turned into OR, altered `args_len`); a private wildcard that takes two
//! values; output args that differ from the wildcard values; an extra output arg; a
//! literal-predicate template fed a statement that H2 padded with an anchored key.
//!
//! The known wildcard-predicate gap (f07) is confirmed on the full circuit in
//! [`super::fullcircuit_01_known_issues`].
//!
//! ```text
//! cargo test --release --features mock --lib audit4::evidence_fullcircuit_custom -- --test-threads=1 --nocapture
//! ```

use std::collections::HashMap;

use plonky2::field::types::Field;

use super::fullcircuit_harness::*;
use crate::{
    backends::plonky2::mainpod::{self, OperationAux},
    dict,
    frontend::Operation as FOp,
    lang::load_module,
    middleware::{
        containers::Dictionary, CustomPredicateRef, Hash, NativeOperation as NO,
        NativePredicate as NP, OperationType, Predicate, Statement as MSt, StatementArg, Value, F,
    },
};

pub(crate) struct Cu {
    pub job: Job,
    pub both: CustomPredicateRef,
    pub either: CustomPredicateRef,
    pub hid: CustomPredicateRef,
    pub outer: CustomPredicateRef,
    pub wc: CustomPredicateRef,
    pub d: Hash,
    pub j: usize,
}
// Universal row indices of the honest rows.
pub(crate) const J_LT59: usize = 0;
pub(crate) const J_EQ55: usize = 1;
pub(crate) const J_BOTH: usize = 2; // both(5, 9)
pub(crate) const J_LT12: usize = 3;
pub(crate) const J_EITHER: usize = 4; // either(1, 2)
#[allow(dead_code)]
pub(crate) const J_LT17: usize = 5;
pub(crate) const J_LT710: usize = 6;
pub(crate) const J_HID: usize = 7; // hid(1)
pub(crate) const J_OUTER: usize = 8; // outer(5, 9)
pub(crate) const J_LT1520: usize = 9;
pub(crate) const J_WC: usize = 10; // wc(hash(Lt), 1, 2)
pub(crate) const J_CONTAINS_E: usize = 11; // Contains(d, "e", {})
/// First free row: the attacks are written here, after every honest row.
pub(crate) const J_FREE: usize = 12;

pub(crate) const MODULE: &str = r#"
    both(x, y) = AND( Lt(x, y)  Equal(x, 5) )
    either(x, y) = OR( Lt(x, y)  Equal(x, y) )
    hid(x, private: z) = AND( Lt(x, z)  Lt(z, 10) )
    outer(x, y) = AND( both(x, y) )
    wc(p, a, b) = AND( p(a, b) )
"#;

pub(crate) fn cu() -> Cu {
    let e = env();
    let module = load_module(MODULE, "audit4", &e.params, &[]).expect("module");
    let p = |n: &str| module.batch.predicate_ref_by_name(n).unwrap();
    let (both, either, hid, outer, wc) = (p("both"), p("either"), p("hid"), p("outer"), p("wc"));
    let empty = Value::from(Dictionary::new(HashMap::new()));
    let d = dict!({"e" => empty.clone()});
    let mut b = new_builder();
    let lt59 = b.priv_op(FOp::lt(5, 9)).unwrap();
    let eq55 = b.priv_op(FOp::eq(5, 5)).unwrap();
    let st_both = b.priv_op(FOp::custom(both.clone(), [lt59, eq55])).unwrap();
    let lt12 = b.priv_op(FOp::lt(1, 2)).unwrap();
    b.priv_op(FOp::custom(either.clone(), [lt12.clone(), MSt::None]))
        .unwrap();
    let lt17 = b.priv_op(FOp::lt(1, 7)).unwrap();
    let lt710 = b.priv_op(FOp::lt(7, 10)).unwrap();
    b.priv_op(FOp::custom(hid.clone(), [lt17, lt710])).unwrap();
    b.priv_op(FOp::custom(outer.clone(), [st_both])).unwrap();
    b.priv_op(FOp::lt(15, 20)).unwrap();
    b.priv_op(FOp::custom(wc.clone(), [lt12])).unwrap();
    b.priv_op(FOp::dict_contains(d.clone(), "e", empty))
        .unwrap();
    let job = job_from_builder(&b);
    let j = job.first_free();
    assert_eq!(j, 12, "unexpected layout");
    Cu {
        job,
        both,
        either,
        hid,
        outer,
        wc,
        d: d.commitment(),
        j,
    }
}

/// Write a custom statement in universal row `j`: the statement becomes `st_pred(st_args)`, and
/// its verification entry checks `cpv_pred` with wildcard values `wildcards` against the
/// statements in table rows `op_rows`. If row `j` is not already a custom row, it takes over
/// the verification slot of the custom row `spare`, which becomes `None`.
#[allow(clippy::too_many_arguments)]
pub(crate) fn write_custom(
    job: &mut Job,
    j: usize,
    spare: usize,
    st_pred: &CustomPredicateRef,
    st_args: Vec<StatementArg>,
    cpv_pred: &CustomPredicateRef,
    wildcards: Vec<Value>,
    op_rows: &[usize],
) -> mainpod::Statement {
    let aux = match job.input.operations[j].2 {
        a @ OperationAux::CustomPredVerifyIndex(_) => a,
        _ => {
            let a = job.input.operations[spare].2;
            job.set_row(
                spare,
                nst(NP::None, vec![]),
                NO::None,
                &[],
                OperationAux::None,
            );
            a
        }
    };
    let c = match aux {
        OperationAux::CustomPredVerifyIndex(c) => c,
        _ => panic!("row {spare} is not a custom row"),
    };
    let st = mainpod::Statement(Predicate::Custom(st_pred.clone()), st_args);
    let op_args: Vec<mainpod::Statement> = op_rows
        .iter()
        .map(|r| job.input.statements[*r].clone())
        .collect();
    let table_index = job
        .input
        .custom_predicates_with_mpt_proofs
        .iter()
        .position(|(cpr, _)| cpr == cpv_pred)
        .expect("predicate is in the table");
    let cpv = &mut job.input.aux_table_input.custom_predicate_verifications[c];
    cpv.custom_predicate_table_index = table_index;
    cpv.custom_predicate = cpv_pred.clone();
    cpv.args = wildcards;
    cpv.op_args = op_args;
    *job.st_mut(j) = st.clone();
    job.set_op(j, OperationType::Custom(st_pred.clone()), op_rows, aux);
    // The entry's copies of the operand statements, exactly as the table rows hold them (rows of
    // the input region can hold statements the typed witness can't express).
    let t = &env().t.aux_table_input.custom_predicate_verifications[c];
    for (k, r) in op_rows.iter().enumerate() {
        let raw = job.row(*r);
        job.ov_slice(&t.op_args[k].pred_hash().elements, &raw.pred_hash);
        for ((ta, a), kind) in t.op_args[k].args.iter().zip(&raw.args).zip(&raw.kinds) {
            job.ov_slice(&ta.elements, a);
            job.ov(ta.kind.present.target, F::from_bool(kind[0]));
            job.ov(ta.kind.key.target, F::from_bool(kind[1]));
        }
    }
    st
}

impl Cu {
    /// [`write_custom`], taking over the slot of the `wc` row (which nothing depends on).
    pub(crate) fn set_custom(
        &mut self,
        j: usize,
        st_pred: &CustomPredicateRef,
        st_args: Vec<StatementArg>,
        cpv_pred: &CustomPredicateRef,
        wildcards: Vec<Value>,
        op_rows: &[usize],
    ) -> mainpod::Statement {
        write_custom(
            &mut self.job,
            j,
            J_WC,
            st_pred,
            st_args,
            cpv_pred,
            wildcards,
            op_rows,
        )
    }
}

pub(crate) fn v(x: i64) -> Value {
    Value::from(x)
}

#[test]
fn fullcircuit_custom_controls() {
    let mut s = cu();
    let f = Job::first_universal();
    s.job
        .publish(&[f + J_BOTH, f + J_EITHER, f + J_HID, f + J_OUTER, f + J_WC]);
    let claimed = s.job.public_statements();
    let a = attack(
        "controls: both(5,9) either(1,2) hid(1) outer(5,9) wc(Lt,1,2)",
        &s.job,
        &claimed,
    );
    assert!(a.accepted, "{}", a.outcome.describe());

    // `set_custom` with honest values in the free row is accepted (so the attacks below differ
    // from an accepted witness only by their deviation).
    let mut s = cu();
    let both = s.both.clone();
    let st = s.set_custom(
        J_FREE,
        &both,
        vec![l(5), l(9)],
        &both,
        vec![v(5), v(9)],
        &[f + J_LT59, f + J_EQ55],
    );
    s.job.publish(&[f + J_FREE]);
    let a = attack(
        "control: both(5,9) written again in the free row",
        &s.job,
        &[RawSt::from(&st)],
    );
    assert!(a.accepted, "{}", a.outcome.describe());
}

#[test]
fn fullcircuit_custom_attacks() {
    let f = Job::first_universal();
    let mut r = vec![];
    let mut run = |name: &str, build: &dyn Fn(&mut Cu) -> mainpod::Statement| {
        let mut s = cu();
        let st = build(&mut s);
        s.job.publish(&[f + J_FREE]);
        r.push(attack(name, &s.job, &[RawSt::from(&st)]));
    };

    // AND with one template unsatisfied.
    run(
        "both(5,3) with op args [Lt(5,9), Equal(5,5)], wildcards (5,3)",
        &|s| {
            let p = s.both.clone();
            s.set_custom(
                J_FREE,
                &p,
                vec![l(5), l(3)],
                &p,
                vec![v(5), v(3)],
                &[f + J_LT59, f + J_EQ55],
            )
        },
    );
    run("both(5,3) with op args [None row, Equal(5,5)]", &|s| {
        let p = s.both.clone();
        s.set_custom(
            J_FREE,
            &p,
            vec![l(5), l(3)],
            &p,
            vec![v(5), v(3)],
            &[0, f + J_EQ55],
        )
    });
    run(
        "both(1,2) with op args [Lt(1,2), None row] (Equal(1,5) 'satisfied' by None)",
        &|s| {
            let p = s.both.clone();
            s.set_custom(
                J_FREE,
                &p,
                vec![l(1), l(2)],
                &p,
                vec![v(1), v(2)],
                &[f + J_LT12, 0],
            )
        },
    );
    run("both(1,2) with op args [Lt(1,2), Equal(5,5)]", &|s| {
        let p = s.both.clone();
        s.set_custom(
            J_FREE,
            &p,
            vec![l(1), l(2)],
            &p,
            vec![v(1), v(2)],
            &[f + J_LT12, f + J_EQ55],
        )
    });
    run(
        "both(1,2) with op args [Lt(1,2), an input-region padding row]",
        &|s| {
            let p = s.both.clone();
            s.set_custom(
                J_FREE,
                &p,
                vec![l(1), l(2)],
                &p,
                vec![v(1), v(2)],
                &[f + J_LT12, 1],
            )
        },
    );
    // OR with none satisfied.
    run("either(7,3) with op args [None, None]", &|s| {
        let p = s.either.clone();
        s.set_custom(J_FREE, &p, vec![l(7), l(3)], &p, vec![v(7), v(3)], &[0, 0])
    });
    run("either(7,3) with op args [Lt(1,2), None]", &|s| {
        let p = s.either.clone();
        s.set_custom(
            J_FREE,
            &p,
            vec![l(7), l(3)],
            &p,
            vec![v(7), v(3)],
            &[f + J_LT12, 0],
        )
    });
    // Output args differ from the wildcards.
    run("both(6,9) while the wildcards are (5,9)", &|s| {
        let p = s.both.clone();
        s.set_custom(
            J_FREE,
            &p,
            vec![l(6), l(9)],
            &p,
            vec![v(5), v(9)],
            &[f + J_LT59, f + J_EQ55],
        )
    });
    run(
        "both(9,5) (args swapped) while the wildcards are (5,9)",
        &|s| {
            let p = s.both.clone();
            s.set_custom(
                J_FREE,
                &p,
                vec![l(9), l(5)],
                &p,
                vec![v(5), v(9)],
                &[f + J_LT59, f + J_EQ55],
            )
        },
    );
    run("both(5,9,77) (extra output arg)", &|s| {
        let p = s.both.clone();
        s.set_custom(
            J_FREE,
            &p,
            vec![l(5), l(9), l(77)],
            &p,
            vec![v(5), v(9)],
            &[f + J_LT59, f + J_EQ55],
        )
    });
    run("both(5) (output arg dropped)", &|s| {
        let p = s.both.clone();
        s.set_custom(
            J_FREE,
            &p,
            vec![l(5)],
            &p,
            vec![v(5), v(9)],
            &[f + J_LT59, f + J_EQ55],
        )
    });
    // Wrong predicate.
    run(
        "both(1,2) claimed, but the verified predicate is either(1,2)",
        &|s| {
            let (b, e) = (s.both.clone(), s.either.clone());
            s.set_custom(
                J_FREE,
                &b,
                vec![l(1), l(2)],
                &e,
                vec![v(1), v(2)],
                &[f + J_LT12, 0],
            )
        },
    );
    run("hid(5,9) claimed, verified predicate both(5,9)", &|s| {
        let (h, b) = (s.hid.clone(), s.both.clone());
        s.set_custom(
            J_FREE,
            &h,
            vec![l(5), l(9)],
            &b,
            vec![v(5), v(9)],
            &[f + J_LT59, f + J_EQ55],
        )
    });
    // Private wildcard takes two values: hid(15) needs Lt(15,z) and Lt(z,10).
    run("hid(15) with [Lt(15,20), Lt(7,10)], z = 20", &|s| {
        let p = s.hid.clone();
        s.set_custom(
            J_FREE,
            &p,
            vec![l(15)],
            &p,
            vec![v(15), v(20)],
            &[f + J_LT1520, f + J_LT710],
        )
    });
    run("hid(15) with [Lt(15,20), Lt(7,10)], z = 7", &|s| {
        let p = s.hid.clone();
        s.set_custom(
            J_FREE,
            &p,
            vec![l(15)],
            &p,
            vec![v(15), v(7)],
            &[f + J_LT1520, f + J_LT710],
        )
    });
    // Forward reference: outer(1,2) from a both(1,2) row that comes later (and is itself invalid).
    run(
        "outer(1,2) with op arg = both(1,2) written in a LATER row",
        &|s| {
            let (o, b) = (s.outer.clone(), s.both.clone());
            let later = J_FREE + 1;
            let both12 = mainpod::Statement(Predicate::Custom(b), vec![l(1), l(2)]);
            *s.job.st_mut(later) = both12.clone();
            // (the later row has no valid op either; that alone rejects, see the next attack for
            // the forward reference on its own)
            let st = s.set_custom(
                J_FREE,
                &o,
                vec![l(1), l(2)],
                &o,
                vec![v(1), v(2)],
                &[f + later],
            );
            s.job.hint_op_arg_row(J_FREE, 0, &RawSt::from(&both12));
            st
        },
    );
    run(
        "outer(5,9) with op arg = a copy of both(5,9) in a LATER row (valid there)",
        &|s| {
            let (o, b) = (s.outer.clone(), s.both.clone());
            let later = J_FREE + 1;
            // Free row: outer, with the slot of the honest outer row. Next row: both(5,9), with
            // the slot of the wc row.
            let aux = s.job.input.operations[J_OUTER].2;
            s.job.set_row(
                J_OUTER,
                nst(NP::None, vec![]),
                NO::None,
                &[],
                OperationAux::None,
            );
            s.job.input.operations[J_FREE].2 = aux;
            let both59 = s.set_custom(
                later,
                &b,
                vec![l(5), l(9)],
                &b,
                vec![v(5), v(9)],
                &[f + J_LT59, f + J_EQ55],
            );
            let st = s.set_custom(
                J_FREE,
                &o,
                vec![l(5), l(9)],
                &o,
                vec![v(5), v(9)],
                &[f + later],
            );
            s.job.hint_op_arg_row(J_FREE, 0, &RawSt::from(&both59));
            st
        },
    );
    drop(run);

    // `both(1,2)` checked with the body of `either`: the table entry of `either` is relabelled
    // with the index of `both` (its Merkle proof in the batch is for its own index).
    {
        let mut s = cu();
        let (b, ei) = (s.both.clone(), s.either.clone());
        let st = s.set_custom(
            J_FREE,
            &b,
            vec![l(1), l(2)],
            &ei,
            vec![v(1), v(2)],
            &[f + J_LT12, 0],
        );
        let c = match s.job.input.operations[J_FREE].2 {
            OperationAux::CustomPredVerifyIndex(c) => c,
            _ => unreachable!(),
        };
        let ti = s
            .job
            .input
            .custom_predicates_with_mpt_proofs
            .iter()
            .position(|(cpr, _)| *cpr == ei)
            .unwrap();
        let t = &env().t;
        let idx = F::from_canonical_usize(b.index);
        s.job.ov(t.custom_predicates[ti].index, idx);
        s.job.ov(t.custom_predicates[ti].mtp.key.elements[0], idx);
        let entry = &t.aux_table_input.custom_predicate_verifications[c];
        s.job.ov(entry.custom_predicate.index, idx);
        s.job.publish(&[f + J_FREE]);
        r.push(attack(
            "both(1,2) with the body of either, either's table entry relabelled as index 0",
            &s.job,
            &[RawSt::from(&st)],
        ));
    }
    // The verification entry doesn't match the batch: `both` evaluated as an OR.
    {
        let mut s = cu();
        let p = s.both.clone();
        let st = s.set_custom(
            J_FREE,
            &p,
            vec![l(1), l(2)],
            &p,
            vec![v(1), v(2)],
            &[f + J_LT12, 0],
        );
        let c = match s.job.input.operations[J_FREE].2 {
            OperationAux::CustomPredVerifyIndex(c) => c,
            _ => unreachable!(),
        };
        let t = &env().t.aux_table_input.custom_predicate_verifications[c];
        s.job
            .ov(t.custom_predicate.predicate.conjunction.target, F::ZERO);
        s.job.publish(&[f + J_FREE]);
        r.push(attack(
            "both(1,2) with [Lt(1,2), None] and the entry's conjunction flag forced to OR",
            &s.job,
            &[RawSt::from(&st)],
        ));
    }
    // ... or with `args_len` altered so that only the first wildcard is an output.
    {
        let mut s = cu();
        let p = s.both.clone();
        let st = s.set_custom(
            J_FREE,
            &p,
            vec![l(5)],
            &p,
            vec![v(5), v(9)],
            &[f + J_LT59, f + J_EQ55],
        );
        let c = match s.job.input.operations[J_FREE].2 {
            OperationAux::CustomPredVerifyIndex(c) => c,
            _ => unreachable!(),
        };
        let t = &env().t.aux_table_input.custom_predicate_verifications[c];
        s.job.ov(t.custom_predicate.predicate.args_len, F::ONE);
        s.job.publish(&[f + J_FREE]);
        r.push(attack(
            "both(5) with the entry's args_len forced to 1",
            &s.job,
            &[RawSt::from(&st)],
        ));
    }
    // ... or a template of the entry replaced.
    {
        let mut s = cu();
        let p = s.both.clone();
        let st = s.set_custom(
            J_FREE,
            &p,
            vec![l(1), l(2)],
            &p,
            vec![v(1), v(2)],
            &[f + J_LT12, 0],
        );
        let c = match s.job.input.operations[J_FREE].2 {
            OperationAux::CustomPredVerifyIndex(c) => c,
            _ => unreachable!(),
        };
        let t = &env().t.aux_table_input.custom_predicate_verifications[c];
        // Turn the Equal(x,5) template into a None() template in the verification entry only.
        let tmpl = &t.custom_predicate.predicate.statements[1];
        let none_hash = pred_hash(&Predicate::Native(NP::None));
        s.job
            .ov_slice(&tmpl.pred_hash_or_wc().elements[1..], &none_hash);
        for a in &tmpl.args {
            s.job.ov_slice(&a.elements, &[F::ZERO; 9]);
        }
        s.job.publish(&[f + J_FREE]);
        r.push(attack(
            "both(1,2) with the entry's Equal(x,5) template replaced by None()",
            &s.job,
            &[RawSt::from(&st)],
        ));
    }
    // A literal-predicate template is not satisfied by a statement that H2 padded with an
    // anchored key: outer(5,9) = AND(both(5,9)) fed `both(5,9,d.e)`.
    {
        let mut s = cu();
        let (o, b) = (s.outer.clone(), s.both.clone());
        let j = s.j;
        let padded = mainpod::Statement(Predicate::Custom(b), vec![l(5), l(9), key(s.d, "e")]);
        s.job.set_row(
            j,
            padded,
            NO::ReplaceValueWithEntry,
            &[0, 0, f + J_CONTAINS_E, 0, 0, f + J_BOTH],
            OperationAux::None,
        );
        // outer comes after the padded row, in row j+1.
        let st = s.set_custom(j + 1, &o, vec![l(5), l(9)], &o, vec![v(5), v(9)], &[f + j]);
        s.job.publish(&[f + j + 1]);
        r.push(attack(
            "outer(5,9) with op arg = both(5,9,d.e) (H2-padded statement)",
            &s.job,
            &[RawSt::from(&st)],
        ));
    }
    assert_all_rejected(&r);
}
