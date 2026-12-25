mod file;
pub use file::{FileId, SourceFile};

pub mod codes;
mod explain;
pub use explain::{explain, explain_text};

mod format;
pub use format::{Format, render_in, render_json, render_short};

mod report;
pub use report::{
    hidden_notes, render, render_files, render_outcome, summary,
};

mod rules;
pub use rules::{Retired, Rule, retired, rule, rules};

pub use codes::Code;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Span {
    pub file: FileId,
    pub start: u32,
    pub end: u32,
}

pub const LONGEST_FILE: usize = u32::MAX as usize;

impl Span {
    pub fn new(file: FileId, start: u32, end: u32) -> Span {
        debug_assert!(start <= end);
        Span { file, start, end }
    }

    pub fn to(self, other: Span) -> Span {
        debug_assert_eq!(self.file, other.file);
        Span {
            file: self.file,
            start: self.start.min(other.start),
            end: self.end.max(other.end),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Severity {
    Error,
    Warning,
}

impl Severity {
    pub fn label(self) -> &'static str {
        match self {
            Severity::Error => "error",
            Severity::Warning => "warning",
        }
    }
}

#[derive(Debug, Clone)]
pub struct Label {
    pub span: Span,
    pub text: String,
}

#[derive(Debug, Clone)]
pub struct Diagnostic {
    pub code: Code,
    pub severity: Severity,
    pub message: String,
    pub primary: Option<Label>,
    pub secondary: Vec<Label>,
    pub notes: Vec<String>,
    pub help: Vec<String>,
}

impl Diagnostic {
    pub fn error(
        code: Code,
        message: impl Into<String>,
        span: impl Into<Option<Span>>,
    ) -> Diagnostic {
        assert!(
            code.is_error(),
            "код {code} не является ошибкой: его место в warning"
        );
        Diagnostic {
            code,
            severity: Severity::Error,
            message: message.into(),
            primary: span.into().map(empty_label),
            secondary: Vec::new(),
            notes: Vec::new(),
            help: Vec::new(),
        }
    }

    pub fn warning(
        code: Code,
        message: impl Into<String>,
        span: impl Into<Option<Span>>,
    ) -> Diagnostic {
        assert!(
            code.is_warning(),
            "код {code} не является предупреждением"
        );
        Diagnostic {
            code,
            severity: Severity::Warning,
            message: message.into(),
            primary: span.into().map(empty_label),
            secondary: Vec::new(),
            notes: Vec::new(),
            help: Vec::new(),
        }
    }

    pub fn denied_warning(
        code: Code,
        message: impl Into<String>,
        span: impl Into<Option<Span>>,
    ) -> Diagnostic {
        assert!(
            code.is_warning(),
            "код {code} не является предупреждением"
        );
        Diagnostic {
            code,
            severity: Severity::Error,
            message: message.into(),
            primary: span.into().map(empty_label),
            secondary: Vec::new(),
            notes: Vec::new(),
            help: Vec::new(),
        }
    }

    pub fn with_label(
        mut self,
        text: impl Into<String>,
    ) -> Diagnostic {
        if let Some(primary) = self.primary.as_mut() {
            primary.text = text.into();
        }
        self
    }

    pub fn with_place(
        mut self,
        span: Span,
        said: impl Into<String>,
    ) -> Diagnostic {
        let said = said.into();
        assert!(
            !said.trim().is_empty(),
            "вторая метка без подписи: {span:?}"
        );
        self.secondary.push(Label { span, text: said });
        self
    }

    pub fn with_note(mut self, note: impl Into<String>) -> Diagnostic {
        self.notes.push(note.into());
        self
    }

    pub fn with_help(mut self, help: impl Into<String>) -> Diagnostic {
        self.help.push(help.into());
        self
    }

    pub fn span(&self) -> Option<Span> {
        self.primary.as_ref().map(|label| label.span)
    }
}

fn empty_label(span: Span) -> Label {
    Label {
        span,
        text: String::new(),
    }
}

#[derive(Debug, Default)]
pub struct Sink {
    diagnostics: Vec<Diagnostic>,
    errors_shown: usize,
    errors_hidden: usize,
    warnings_shown: usize,
    warnings_hidden: usize,
    denied: usize,
}

pub const SHOWN_AT_MOST: usize = 100;

impl Sink {
    pub fn new() -> Sink {
        Sink::default()
    }

    pub fn error(
        &mut self,
        code: Code,
        message: impl Into<String>,
        span: impl Into<Option<Span>>,
    ) {
        self.push(Diagnostic::error(code, message, span));
    }

    pub fn warning(
        &mut self,
        code: Code,
        message: impl Into<String>,
        span: impl Into<Option<Span>>,
    ) {
        self.push(Diagnostic::warning(code, message, span));
    }

    pub fn denied_warning(
        &mut self,
        code: Code,
        message: impl Into<String>,
        span: impl Into<Option<Span>>,
    ) {
        self.push(Diagnostic::denied_warning(code, message, span));
    }

    pub fn push(&mut self, diagnostic: Diagnostic) {
        let severity = diagnostic.severity;
        let denied = severity == Severity::Error
            && diagnostic.code.is_warning();
        if denied {
            self.denied += 1;
        }
        match severity {
            Severity::Error => {
                if self.errors_shown >= SHOWN_AT_MOST {
                    self.errors_hidden += 1;
                    return;
                }
                self.errors_shown += 1;
            }
            Severity::Warning => {
                if self.warnings_shown >= SHOWN_AT_MOST {
                    self.warnings_hidden += 1;
                    return;
                }
                self.warnings_shown += 1;
            }
        }
        self.diagnostics.push(diagnostic);
    }

    pub fn absorb_hidden(&mut self, other: &Sink) {
        self.errors_hidden += other.errors_hidden;
        self.warnings_hidden += other.warnings_hidden;
    }

    pub fn errors_hidden(&self) -> usize {
        self.errors_hidden
    }

    pub fn warnings_hidden(&self) -> usize {
        self.warnings_hidden
    }

    pub fn has_errors(&self) -> bool {
        self.errors_shown > 0 || self.errors_hidden > 0
    }

    pub fn error_count(&self) -> usize {
        self.errors_shown + self.errors_hidden
    }

    pub fn warning_count(&self) -> usize {
        self.warnings_shown + self.warnings_hidden
    }

    pub fn denied_count(&self) -> usize {
        self.denied
    }

    pub fn diagnostics(&self) -> &[Diagnostic] {
        &self.diagnostics
    }

    pub fn hidden_notes(&self) -> Vec<String> {
        let mut notes = Vec::new();
        if self.errors_hidden > 0 {
            notes.push(format!(
                "other errors are not shown: there were at least {}",
                self.errors_hidden
            ));
        }
        if self.warnings_hidden > 0 {
            notes.push(format!(
                "other warnings are not shown: there were at least {}",
                self.warnings_hidden
            ));
        }
        notes
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sink_collects_instead_of_throwing() {
        let mut sink = Sink::new();
        sink.error(codes::E4001, "первая", None);
        sink.error(codes::E4001, "вторая", None);
        assert_eq!(sink.error_count(), 2);
    }

    #[test]
    fn hidden_warnings_do_not_fail_the_build() {
        let mut sink = Sink::new();
        for _ in 0..(SHOWN_AT_MOST + 3) {
            sink.warning(codes::W1001, "не используется", None);
        }
        assert!(
            !sink.has_errors(),
            "скрытые предупреждения свалили сборку"
        );
        assert_eq!(sink.warning_count(), SHOWN_AT_MOST + 3);
        assert_eq!(sink.warnings_hidden(), 3);
        assert!(sink.diagnostics().len() == SHOWN_AT_MOST);
        let notes = sink.hidden_notes();
        assert_eq!(notes.len(), 1);
        assert!(notes[0].contains("warnings"), "{notes:?}");
    }

    #[test]
    fn denied_warning_fails_the_build() {
        let mut sink = Sink::new();
        sink.denied_warning(codes::W1001, "не используется", None);
        assert!(sink.has_errors());
        assert_eq!(sink.error_count(), 1);
        assert_eq!(sink.warning_count(), 0);
        assert_eq!(sink.denied_count(), 1);
    }

    #[test]
    fn limits_are_separate_for_errors_and_warnings() {
        let mut sink = Sink::new();
        for _ in 0..(SHOWN_AT_MOST + 1) {
            sink.error(codes::E4001, "раз", None);
        }
        for _ in 0..(SHOWN_AT_MOST + 1) {
            sink.warning(codes::W1001, "два", None);
        }
        assert_eq!(sink.errors_hidden(), 1);
        assert_eq!(sink.warnings_hidden(), 1);
        assert!(sink.has_errors());
        assert_eq!(sink.hidden_notes().len(), 2);
    }

    #[test]
    #[should_panic(expected = "не является ошибкой")]
    fn error_constructor_rejects_a_warning_code() {
        Diagnostic::error(codes::W1001, "не то", None);
    }

    #[test]
    #[should_panic(expected = "не является предупреждением")]
    fn warning_constructor_rejects_an_error_code() {
        Diagnostic::warning(codes::E4001, "не то", None);
    }

    #[test]
    #[should_panic(expected = "вторая метка без подписи")]
    fn a_second_place_needs_a_label() {
        let span = Span::new(0, 0, 1);
        Diagnostic::error(codes::E4001, "ошибка", span)
            .with_place(span, "  ");
    }

    #[test]
    fn a_label_without_a_place_is_ignored() {
        let said = Diagnostic::error(codes::E4001, "ошибка", None)
            .with_label("некуда");
        assert!(said.primary.is_none());
    }

    #[test]
    fn absorb_hidden_carries_hidden_counts() {
        let mut a = Sink::new();
        let mut b = Sink::new();
        for _ in 0..(SHOWN_AT_MOST + 2) {
            b.error(codes::E4001, "раз", None);
        }
        for _ in 0..(SHOWN_AT_MOST + 1) {
            b.warning(codes::W1001, "два", None);
        }
        a.absorb_hidden(&b);
        assert_eq!(a.errors_hidden(), 2);
        assert_eq!(a.warnings_hidden(), 1);
    }
}
