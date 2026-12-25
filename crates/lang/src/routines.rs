use lang_check::Ty;
use lang_diagnostics::{Diagnostic, Sink, codes};
use lang_tree::{Block, BindingId, Param, Program, Resolution, TestKind};

pub struct Routine<'a> {
    pub kind: &'static str,
    pub name: String,
    pub params: &'a [Param],
    pub param_tys: Option<&'a [Ty]>,
    pub binding: Option<BindingId>,
    pub body: &'a Block,
}

pub fn routines(program: &Program) -> Vec<Routine<'_>> {
    let mut out = Vec::new();
    for f in &program.functions {
        out.push(Routine {
            kind: "function",
            name: f.name.clone(),
            params: &f.params,
            param_tys: None,
            binding: None,
            body: &f.body,
        });
    }
    for t in &program.types {
        if let Some(make) = &t.make {
            out.push(Routine {
                kind: "constructor",
                name: t.name.clone(),
                params: &make.params,
                param_tys: None,
                binding: None,
                body: &make.body,
            });
        }
        for m in &t.methods {
            out.push(Routine {
                kind: "method",
                name: format!("{}.{}", t.name, m.name),
                params: &m.params,
                param_tys: None,
                binding: None,
                body: &m.body,
            });
        }
    }
    for t in &program.tests {
        let kind = match t.kind {
            TestKind::Test => "test",
            TestKind::Scenario => "scenario",
        };
        out.push(Routine {
            kind,
            name: t.name.clone(),
            params: &[],
            param_tys: None,
            binding: None,
            body: &t.body,
        });
    }
    out
}

pub fn proven(
    program: &Program,
    resolution: &Resolution,
    sink: &mut Sink,
) {
    for r in routines(program) {
        let lowered = lang_graph::lower_body(
            r.kind, &r.name, r.body, resolution,
        );
        if let Err(lang_graph::Untranslated(at)) = lowered {
            sink.push(
                Diagnostic::error(
                    codes::E5021,
                    format!(
                        "`{}` has no graph: its lifetimes are not \
                         proven",
                        r.name
                    ),
                    at,
                )
                .with_note(
                    "the translation does not know this form, and an \
                     unproven lifetime is refused",
                ),
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use lang_diagnostics::{SourceFile, codes};

    use super::*;

    #[test]
    fn a_body_without_a_graph_is_refused() {
        let file = SourceFile::new(0, "проба", "main() { break; }");
        let mut sink = Sink::new();
        let tokens =
            lang_lexer::Lexer::new(&file, &mut sink).tokenize();
        let program = lang_parser::parse(tokens, &mut sink);
        let resolution = Resolution::resolve(&program);
        proven(&program, &resolution, &mut sink);
        let said: Vec<_> =
            sink.diagnostics().iter().map(|d| d.code).collect();
        assert_eq!(said, vec![codes::E5021]);
    }
}
