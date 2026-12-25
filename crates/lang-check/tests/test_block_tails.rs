use lang_diagnostics::{Sink, SourceFile};
use lang_lexer::Lexer;

fn found(src: &str) -> Vec<(&'static str, String)> {
    let mut sink = Sink::new();
    let file = SourceFile::new(0, "block-tails", src);
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = lang_parser::parse(tokens, &mut sink);
    lang_check::check(&program, &mut sink);
    sink.diagnostics()
        .iter()
        .map(|d| (d.code.text(), d.message.clone()))
        .collect()
}

#[test]
fn a_semicolon_takes_the_answer_away_from_a_step_block() {
    let got = found(
        "main() {
             a as ~int = 8;
             b as ~int = a.when { |v| v > 0; };
             n as int = b.or(0);
             print(\"{n}\");
         }",
    );
    assert!(
        got.iter()
            .any(|(code, said)| *code == "E4020"
                && said.contains("gives `bool`")),
        "{got:?}"
    );
}

#[test]
fn a_tail_without_a_semicolon_is_the_answer() {
    let got = found(
        "main() {
             a as ~int = 8;
             b as ~int = a.when { |v| v > 0 };
             n as int = b.or(0);
             print(\"{n}\");
         }",
    );
    assert!(got.is_empty(), "{got:?}");
}

#[test]
fn a_semicolon_takes_the_answer_away_from_an_arena() {
    let got = found(
        "main() {
             n as int = arena(bytes(8), \"tail\") { |a| side() };
         }
         side() as int (io) { return 2; }",
    );
    assert!(got.iter().all(|(code, _)| *code != "E4001"), "{got:?}");

    let got = found(
        "main() {
             n as int = arena(bytes(8), \"tail\") { |a| side(); };
         }
         side() as int (io) { return 2; }",
    );
    assert!(
        got.iter()
            .any(|(code, said)| *code == "E4001"
                && said.contains("unit")),
        "{got:?}"
    );
}
