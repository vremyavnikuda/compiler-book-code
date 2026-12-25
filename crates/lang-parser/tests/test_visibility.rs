use lang_diagnostics::{Sink, SourceFile};
use lang_lexer::Lexer;
use lang_parser::parse;
use lang_tree::{Program, Vis};

fn parsed(source: &str) -> (Program, Sink) {
    let mut sink = Sink::new();
    let file = SourceFile::new(0, "visibility", source);
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    (parse(tokens, &mut sink), sink)
}

fn errors(source: &str) -> Vec<String> {
    parsed(source)
        .1
        .diagnostics()
        .iter()
        .map(|d| d.code.to_string())
        .collect()
}

#[test]
fn visibility_sections_and_names() {
    let (p, sink) = parsed(
        "public { struct private {
             public { private as int; }
             public() as int { return state.private; }
         } }
         private public(private as int) as int { return private; }
         main() { private as int = public(1); }",
    );
    assert!(!sink.has_errors(), "{:?}", sink.diagnostics());
    assert_eq!(p.types[0].vis, Vis::Public);
    assert_eq!(p.types[0].fields[0].vis, Vis::Public);
    assert_eq!(p.types[0].fields[0].name, "private");
    assert_eq!(p.types[0].methods[0].name, "public");
    assert_eq!(p.functions[0].vis, Vis::Private);
    assert_eq!(p.functions[0].name, "public");
    assert_eq!(p.functions[1].vis, Vis::Unspecified);
}

#[test]
fn visibility_is_rejected_in_forbidden_positions() {
    for source in [
        "public { private { x() {} } }",
        "public { private x() {} }",
        "public use a;",
        "public test t {}",
        "private scenario s {}",
        "public main() {}",
        "enum E { public A }",
        "enum E { public { A } }",
        "cell C { public x as int; }",
        "cell C { private { x as int; } }",
        "struct S { public { private x as int; } }",
        "struct S { public { private { x as int; } } }",
    ] {
        assert_eq!(errors(source), ["E8015"], "{source}");
    }
}

#[test]
fn removed_surface_recovers_at_next_declaration() {
    let (program, sink) = parsed("surface { old; } main() {}");
    assert_eq!(sink.diagnostics().len(), 1);
    assert_eq!(sink.diagnostics()[0].code.to_string(), "E2015");
    assert_eq!(program.functions[0].name, "main");
}

#[test]
fn qualified_types_values_and_patterns_parse() {
    assert!(
        errors(
            "main() {
            c as Cell<m::Counter> = create m::Counter();
            e as m::Entry = m::Entry { n = m::LIMIT };
            v as m::Mode = m::Mode::Fast;
            print(match e { m::Entry { n = x } => x, });
            print(match v { m::Mode::Wrap(x) => x, _ => 0, });
        }"
        )
        .is_empty()
    );
}
