use lang_diagnostics::{Sink, SourceFile, codes};
use lang_lexer::Lexer;

#[test]
fn const_function_syntax_is_rejected_at_the_keyword() {
    for source in [
        "const double(n as int) as int (pure) { return n * 2; } main()
         {}",
        "const identity<T>(n as T) as T (pure) { return n; } main()
         {}",
    ] {
        let file = SourceFile::new(0, "const", source);
        let mut sink = Sink::new();
        let tokens = Lexer::new(&file, &mut sink).tokenize();
        lang_parser::parse(tokens, &mut sink);
        let error = sink
            .diagnostics()
            .iter()
            .find(|d| d.code == codes::E2016)
            .expect("const functions must have a targeted diagnostic");
        let span =
            error.span().expect("diagnostic has the keyword position");
        assert_eq!((span.start, span.end), (0, 5));
    }
}
