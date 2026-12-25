mod config;
mod context;
mod facts;
mod flow;
mod recursion;
mod suspect;
mod trap;
mod unused;
pub(crate) use lang_tree::walk;

pub use config::{ConfigError, Level, Settings, find, settings};
pub use context::LintContext;
pub use facts::Facts;

use lang_check::CheckArtifact;
use lang_diagnostics::{
    Code, Diagnostic, Severity, Sink, SourceFile, codes,
};
use lang_tree::{Program, Resolution};

pub struct LintSpec {
    pub code: Code,
    pub default: Level,
    pub run: fn(&LintContext<'_>, &mut LintWriter<'_>),
}

pub static RULES: &[LintSpec] = &[
    LintSpec {
        code: codes::W1001,
        default: Level::Warn,
        run: unused::variables,
    },
    LintSpec {
        code: codes::W1002,
        default: Level::Warn,
        run: unused::imports,
    },
    LintSpec {
        code: codes::W1003,
        default: Level::Warn,
        run: unused::items,
    },
    LintSpec {
        code: codes::W1004,
        default: Level::Warn,
        run: unused::mutability,
    },
    LintSpec {
        code: codes::W2001,
        default: Level::Warn,
        run: flow::unreachable,
    },
    LintSpec {
        code: codes::W2002,
        default: Level::Warn,
        run: recursion::unconditional,
    },
    LintSpec {
        code: codes::W3001,
        default: Level::Warn,
        run: suspect::conditions,
    },
    LintSpec {
        code: codes::W3002,
        default: Level::Warn,
        run: suspect::comparisons,
    },
    LintSpec {
        code: codes::W3004,
        default: Level::Deny,
        run: trap::unconditional,
    },
];

pub fn run(
    program: &Program,
    resolution: &Resolution,
    checked: &CheckArtifact,
    files: &[SourceFile],
    settings: &Settings,
    sink: &mut Sink,
) {
    let facts = Facts::new(checked);
    let context = LintContext {
        program,
        resolution,
        files,
        facts: &facts,
    };
    let mut said = Vec::new();
    for spec in RULES {
        let level = settings.level(spec.code);
        if level == Level::Allow {
            continue;
        }
        let mut writer = LintWriter {
            code: spec.code,
            level,
            said: &mut said,
        };
        (spec.run)(&context, &mut writer);
    }
    said.sort_by_key(|d: &Diagnostic| {
        d.span()
            .map(|at| (0, at.file, at.start, at.end))
            .unwrap_or((1, 0, 0, 0))
    });
    for one in said {
        sink.push(one);
    }
}

pub struct LintWriter<'a> {
    code: Code,
    level: Level,
    said: &'a mut Vec<Diagnostic>,
}

impl LintWriter<'_> {
    pub fn emit(&mut self, mut said: Diagnostic) {
        assert_eq!(
            said.code, self.code,
            "правило {} выдало диагностику {}",
            self.code, said.code
        );
        match self.level {
            Level::Allow => {}
            Level::Warn => {
                said.severity = Severity::Warning;
                self.said.push(said);
            }
            Level::Deny | Level::Forbid => {
                said.severity = Severity::Error;
                self.said.push(said);
            }
        }
    }
}
