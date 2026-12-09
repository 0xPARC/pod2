//! # compiler-1 (Low): a `//` comment ends where pod2 says, not where the reviewer's viewer says
//!
//! ## Where
//!
//! `src/lang/grammar.pest:9-12`:
//!
//! ```text
//! WHITESPACE = _{ (" " | "\t" | NEWLINE)+ }
//! COMMENT = _{ ("//" ~ (!NEWLINE ~ ANY)* | "/*" ~ (!"*/" ~ ANY)* ~ "*/" ) }
//! ```
//!
//! pest's `NEWLINE` is `"\n" | "\r\n" | "\r"`. So:
//!
//! - A lone carriage return (U+000D) **ends** a line comment. Text after it on the same visual
//!   line is compiled. Viewers that don't treat a lone CR as a line break (web diff views, `less`,
//!   most review tools) show that text as the tail of the comment.
//! - U+2028 LINE SEPARATOR, U+2029 PARAGRAPH SEPARATOR, U+0085 NEL and U+000C FORM FEED do **not**
//!   end a line comment. A statement that follows one of them is swallowed by the comment. Viewers
//!   that break lines there (editors following the Unicode line-breaking rules, anything built on
//!   Python's `str.splitlines`) show the statement on its own line, as if it were code.
//! - Bidirectional control characters (U+202E, U+2066..U+2069) are accepted in comments and string
//!   literals, the "Trojan Source" pattern.
//!
//! No character class of the grammar rejects these code points. Which viewer shows what is not
//! verified here; the tests pin what pod2 compiles.
//!
//! ## Impact
//!
//! pod2.md's scenario 16/17 mitigation is to review the podlang. A podlang file can be written
//! whose compiled batch differs from what a reviewer reads:
//!
//! - a statement that appears to be part of an `AND` is not in the batch (a check is missing), or
//! - an `OR` gets an extra branch that appears to be comment text (a bypass is added).
//!
//! The batch id commits to the compiled form, so this only matters where the source text is what
//! gets reviewed. Nothing here lets a prover cheat against an honestly written predicate.
//!
//! ## Does it affect DO
//!
//! Not today: DO's `libs/txlib/src/predicates/*.podlang` are pure ASCII with LF line ends (checked
//! with grep). It matters for the planned model where third parties publish plugins and users or
//! auditors read the podlang (hand-written, or the text the SDK generates from a Rhai script and
//! `pexe inspect` prints). `grammar.pest` is identical at DO's pin `331a1145`.
//!
//! ## Suggested fix
//!
//! Reject, at the start of `parse_podlang`, any source that contains a CR not followed by LF, any
//! of U+000B, U+000C, U+0085, U+2028, U+2029, and the bidi controls U+202A..U+202E and
//! U+2066..U+2069 (or restrict them to escaped form inside string literals).

use crate::{
    backends::plonky2::mock::mainpod::MockProver,
    frontend::{MainPodBuilder, Operation},
    lang::load_module,
    middleware::{NativePredicate, Params, Predicate, PredicateOrWildcard, Statement, VDSet},
};

fn natives_of(src: &str) -> Vec<NativePredicate> {
    let params = Params::default();
    let m = load_module(src, "m", &params, &[]).unwrap();
    m.batch.predicates()[0]
        .statements()
        .iter()
        .map(|st| match st.pred_or_wc() {
            PredicateOrWildcard::Predicate(Predicate::Native(n)) => *n,
            other => panic!("unexpected predicate {other:?}"),
        })
        .collect()
}

/// PoC: text after a lone CR inside a line comment is compiled. Here it adds an `OR` branch that
/// makes the signature check optional, and a pod is built through that branch without any
/// signature.
#[test]
fn poc_lone_cr_ends_line_comment_and_adds_or_branch() {
    let params = Params::default();
    // In a viewer that doesn't break lines at a lone CR, line 2 reads:
    //   SignedBy(msg, issuer) // only the issuer may authorise  Equal(msg, msg)
    let src = "Authorised(msg, issuer) = OR(\n  SignedBy(msg, issuer) // only the issuer may authorise\r  Equal(msg, msg)\n)\n";
    assert_eq!(src.lines().count(), 3, "three LF-terminated lines");
    assert_eq!(
        natives_of(src),
        vec![NativePredicate::SignedBy, NativePredicate::Equal],
        "the text after the CR became a second disjunct"
    );

    // The same file with the CR replaced by a space has only the signature check.
    let honest = src.replace('\r', " ");
    assert_eq!(natives_of(&honest), vec![NativePredicate::SignedBy]);

    // Anyone can now prove `Authorised(msg, issuer)` for any issuer without a signature.
    let m = load_module(src, "m", &params, &[]).unwrap();
    let pred = m.predicate_ref_by_name("Authorised").unwrap();
    let vd_set = VDSet::new(&[]);
    let mut builder = MainPodBuilder::new(&params, &vd_set);
    let eq = builder.priv_op(Operation::eq(42i64, 42i64)).unwrap();
    let st = builder
        .pub_op(Operation::custom(pred, [Statement::None, eq]))
        .unwrap();
    let pod = builder.prove(&MockProver {}).unwrap();
    pod.pod.verify().unwrap();
    assert!(pod.public_statements.contains(&st));
}

/// PoC: a statement that follows U+2028 / U+2029 / U+0085 / U+000C inside a line comment is not
/// compiled, although viewers that break lines at those characters show it as code.
#[test]
fn poc_unicode_line_breaks_do_not_end_line_comment() {
    for sep in ['\u{2028}', '\u{2029}', '\u{85}', '\u{c}'] {
        // In a viewer that breaks lines at `sep`, this reads:
        //   Equal(obj["kind"], "ticket") // the holder must sign
        //   SignedBy(obj, holder)
        let src = format!(
            "Redeem(obj, holder) = AND(\n  Equal(obj[\"kind\"], \"ticket\") // the holder must sign{sep}  SignedBy(obj, holder)\n)\n"
        );
        assert_eq!(
            natives_of(&src),
            vec![NativePredicate::Equal],
            "U+{:04X}: SignedBy is part of the comment, the predicate doesn't require it",
            sep as u32
        );
        // With a real line feed the signature check is compiled.
        let honest = src.replace(sep, "\n");
        assert_eq!(
            natives_of(&honest),
            vec![NativePredicate::Equal, NativePredicate::SignedBy]
        );
    }
}

/// PoC: bidirectional override / isolate controls are accepted in comments and in string literals.
#[test]
fn poc_bidi_controls_accepted() {
    let params = Params::default();
    for c in ['\u{202e}', '\u{2066}', '\u{2067}', '\u{2068}', '\u{2069}'] {
        let in_comment = format!("P(a) = AND(\n  /* {c} */ Equal(a, 1)\n)\n");
        assert!(load_module(&in_comment, "m", &params, &[]).is_ok());
        let in_string = format!("P(a) = AND(\n  Equal(a, \"x{c}y\")\n)\n");
        assert!(load_module(&in_string, "m", &params, &[]).is_ok());
    }
}
