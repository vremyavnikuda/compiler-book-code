use std::process::ExitCode;

use lang_diagnostics::{LONGEST_FILE, Sink, SourceFile, codes};
use lang_lexer::Lexer;

pub(super) fn show(path: &str) -> ExitCode {
    let shown = path.replace('\\', "/");
    let source = match lang::read_source(std::path::Path::new(path)) {
        Ok(source) => source,
        Err(error) => {
            let mut sink = Sink::new();
            let code = match error.problem {
                lang::ReadProblem::NotUtf8 => codes::E0002,
                _ => codes::E0001,
            };
            sink.error(code, error.message, None);
            eprint!("{}", super::report(&shown, &[], &sink));
            return ExitCode::from(2);
        }
    };
    if source.len() > LONGEST_FILE {
        let mut sink = Sink::new();
        sink.error(
            codes::E0003,
            format!(
                "file {shown} is longer than the language parses: \
                 limit {LONGEST_FILE} bytes"
            ),
            None,
        );
        eprint!("{}", super::report(&shown, &[], &sink));
        return ExitCode::from(2);
    }
    let file = SourceFile::new(0, shown, source);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    super::finish(std::slice::from_ref(&file), &sink, || {
        for token in tokens {
            let (line, col) = file.line_col(token.span.start);
            println!("{line:>4}:{col:<3} {:?}", token.kind);
        }
    })
}
