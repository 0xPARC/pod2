//! Sanity checks of the harness: honest witnesses prove, and the verifier-side public inputs
//! are what `accepts` rebuilds.

use super::fullcircuit_harness::*;
use crate::{backends::plonky2::basetypes::DEFAULT_VD_SET, frontend::Operation as FOp};

/// An honest pod proves on the harness circuit, and only for the statements it published.
#[test]
fn fullcircuit_baseline_honest() {
    let t0 = std::time::Instant::now();
    let e = env();
    println!(
        "env built in {:?}; degree bits {}",
        t0.elapsed(),
        e.data.common.degree_bits()
    );
    println!("TableGetGenerators: {}", e.revealed_rows.len());
    let mut b = new_builder();
    b.pub_op(FOp::lt(5, 42)).unwrap();
    b.priv_op(FOp::eq(7, 7)).unwrap();
    let job = job_from_builder(&b);
    let claimed = job.public_statements();
    assert_eq!(claimed.len(), 1);
    let t1 = std::time::Instant::now();
    let a = attack("honest Lt(5,42)", &job, &claimed);
    println!("one proof+verify in {:?}", t1.elapsed());
    assert!(a.accepted);
    let proof = a.outcome.proof().unwrap();
    // Not for another statement list.
    assert!(!accepts(proof, &[]));
    assert!(!accepts(proof, &[job.row(Job::first_universal() + 1)]));
}

/// The harness circuit is the circuit in `DEFAULT_VD_SET` (the vd set DO uses).
#[test]
fn fullcircuit_baseline_vd_set_is_default() {
    assert_eq!(env().vd_set.root(), DEFAULT_VD_SET.root());
}
