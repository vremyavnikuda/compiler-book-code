use lang_diagnostics::{Code, Diagnostic, Sink, codes};
use lang_check::CheckArtifact;
use lang_interp::{CONST_BUDGET, ConstStop, ConstValues};
use lang_tree::Program;

pub struct Prepared {
    pub checked: CheckArtifact,
    pub constants: ConstValues,
}

pub fn prepare(
    program: &Program,
    sink: &mut Sink,
) -> Option<Prepared> {
    let mut checked = lang_check::check_artifact(program, sink);
    if sink.has_errors() {
        return None;
    }
    crate::proven(program, &checked.resolution, sink);
    if sink.has_errors() {
        return None;
    }
    let prepared =
        lang_interp::prepare_consts(program, &checked, CONST_BUDGET);
    let constants = match prepared {
        Ok(values) => values,
        Err(why) => {
            let name = stopped_on(&why);
            let at = program
                .consts
                .iter()
                .find(|c| c.name == name)
                .map(|c| c.value.span);
            let (code, says) = stop_said(&why);
            sink.push(
                Diagnostic::error(code, says, at).with_note(
                    "a constant is computed before run, and an \
                     uncomputed one is a build error",
                ),
            );
            return None;
        }
    };
    lang_check::check_constants(
        program,
        &checked.types,
        &constants.scalars(),
        sink,
    );
    for (at, holds) in constants.settled() {
        if *holds {
            checked.resolution.mark_settled(*at);
            continue;
        }
        let span = lang_diagnostics::Span::new(at.0, at.1, at.2);
        sink.push(
            Diagnostic::error(
                codes::E6018,
                "the condition of `requires` is false for this call",
                span,
            )
            .with_note(
                "the arguments are known before the run, and so is \
                 the answer: the call would always give an absence",
            ),
        );
    }
    if sink.has_errors() {
        return None;
    }
    Some(Prepared { checked, constants })
}

fn stopped_on(why: &ConstStop) -> &str {
    match why {
        ConstStop::Budget(name)
        | ConstStop::Refused(name)
        | ConstStop::Fell(name, _) => name,
    }
}

fn stop_said(why: &ConstStop) -> (Code, String) {
    match why {
        ConstStop::Budget(name) => (
            codes::E9002,
            format!(
                "constant {name}: not done in {CONST_BUDGET} steps"
            ),
        ),
        ConstStop::Fell(name, fault) => (
            codes::E9001,
            format!("constant {name}: {}", fault.name()),
        ),
        ConstStop::Refused(name) => {
            (codes::E9003, format!("constant {name}: failed"))
        }
    }
}
