use lang_diagnostics::{Sink, SourceFile};
use lang_lexer::Lexer;

fn codes(source: &str) -> Vec<&'static str> {
    let file = SourceFile::new(0, "absence", source);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = lang_parser::parse(tokens, &mut sink);
    lang_check::check(&program, &mut sink);
    sink.diagnostics().iter().map(|d| d.code.text()).collect()
}

#[test]
fn a_typed_declaration_gives_empty_its_type() {
    let found = codes(
        "main() { x_from as List<int> = []; x as ~int =
         x_from.first(); y as int = x.or(1); \
         print(\"{y}\"); }",
    );
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn two_optional_values_still_compare() {
    let found = codes(
        "main() { x as ~int = 1; y as ~int = 2; \
         b as bool = x == y; print(\"{b}\"); }",
    );
    assert!(found.is_empty(), "{found:?}");
}

#[test]
fn an_ended_name_cannot_be_read() {
    let found = codes(
        "main() { xs as List<int> = [1]; xs~; \
         print(\"{xs.len()}\"); }",
    );
    assert_eq!(found, vec!["E5001"]);
}

#[test]
fn an_ended_number_is_a_plain_discard() {
    let found = codes("main() { n as int = 1; n~; print(\"{n}\"); }");
    assert!(found.is_empty(), "{found:?}");
}
