use lang_diagnostics::{Sink, SourceFile};
use lang_lexer::Lexer;

fn errors(src: &str) -> Vec<String> {
    let file = SourceFile::new(0, "reserved", src);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = lang_parser::parse(tokens, &mut sink);
    lang_check::check(&program, &mut sink);
    sink.diagnostics()
        .iter()
        .map(|d| d.message.clone())
        .collect()
}

#[test]
fn a_runtime_name_is_taken() {
    let said = errors(
        "lang_free(n as int) as int { return n; }
         main() { print(lang_free(1)); }",
    );
    assert!(
        said.iter().any(|m| m.contains("the `lang_` prefix")),
        "{said:?}"
    );
}

#[test]
fn every_name_of_the_contract_is_taken_by_one_rule() {
    for name in [
        "lang_alloc",
        "lang_trap",
        "lang_write_int",
        "lang_whatever",
    ] {
        let src = format!("{name}() {{ }}\nmain() {{ }}");
        let said = errors(&src);
        assert!(
            said.iter().any(|m| m.contains("is taken")),
            "{name}: {said:?}"
        );
    }
}

#[test]
fn an_ordinary_name_with_the_same_letters_is_free() {
    let said = errors(
        "language() as int { return 1; }
         main() { print(language()); }",
    );
    assert_eq!(said, Vec::<String>::new());
}
