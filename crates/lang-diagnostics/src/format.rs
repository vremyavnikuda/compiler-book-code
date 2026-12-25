use crate::{Diagnostic, Label, SourceFile};
use std::fmt::Write as _;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Format {
    Human,
    Short,
    Json,
}

impl Format {
    pub fn parse(text: &str) -> Option<Format> {
        match text {
            "human" => Some(Format::Human),
            "short" => Some(Format::Short),
            "json" => Some(Format::Json),
            _ => None,
        }
    }
}

pub fn render_in(
    format: Format,
    files: &[SourceFile],
    diagnostics: &[Diagnostic],
) -> String {
    match format {
        Format::Human => crate::render_files(files, diagnostics),
        Format::Short => render_short(files, diagnostics),
        Format::Json => render_json(files, diagnostics),
    }
}

pub fn render_short(
    files: &[SourceFile],
    diagnostics: &[Diagnostic],
) -> String {
    let mut out = String::new();
    for diagnostic in diagnostics {
        let head = format!(
            "{}[{}]: {}",
            diagnostic.severity.label(),
            diagnostic.code,
            diagnostic.message
        );
        match location(files, diagnostic) {
            Some((name, line, col)) => {
                let _ = writeln!(out, "{name}:{line}:{col}: {head}");
            }
            None => {
                let _ = writeln!(out, "{head}");
            }
        }
    }
    out
}

pub fn render_json(
    files: &[SourceFile],
    diagnostics: &[Diagnostic],
) -> String {
    let mut out = String::new();
    for diagnostic in diagnostics {
        out.push_str("{\"code\":");
        push_string(&mut out, diagnostic.code.text());
        out.push_str(",\"severity\":");
        push_string(&mut out, diagnostic.severity.label());
        out.push_str(",\"message\":");
        push_string(&mut out, &diagnostic.message);
        out.push_str(",\"primary\":");
        match &diagnostic.primary {
            Some(label) => push_label(&mut out, files, label),
            None => out.push_str("null"),
        }
        out.push_str(",\"secondary\":[");
        for (i, label) in diagnostic.secondary.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            push_label(&mut out, files, label);
        }
        out.push_str("],\"notes\":[");
        for (i, note) in diagnostic.notes.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            push_string(&mut out, note);
        }
        out.push_str("],\"help\":[");
        for (i, help) in diagnostic.help.iter().enumerate() {
            if i > 0 {
                out.push(',');
            }
            push_string(&mut out, help);
        }
        out.push_str("]}\n");
    }
    out
}

fn location<'a>(
    files: &'a [SourceFile],
    diagnostic: &Diagnostic,
) -> Option<(&'a str, u32, u32)> {
    let label = diagnostic.primary.as_ref()?;
    let file = find_file(files, label.span.file)?;
    let (line, col) = file.line_col(label.span.start);
    Some((&file.name, line, col))
}

fn push_label(out: &mut String, files: &[SourceFile], label: &Label) {
    out.push('{');
    match placed(files, label) {
        Some((file, line, col, length)) => {
            out.push_str("\"file\":");
            push_string(out, &file.name);
            let _ = write!(
                out,
                ",\"line\":{line},\"column\":{col},\"length\":{length}"
            );
        }
        None => out.push_str(
            "\"file\":null,\"line\":null,\"column\":null,\
             \"length\":null",
        ),
    }
    out.push_str(",\"label\":");
    push_string(out, &label.text);
    out.push('}');
}

fn placed<'a>(
    files: &'a [SourceFile],
    label: &Label,
) -> Option<(&'a SourceFile, u32, u32, u32)> {
    let file = find_file(files, label.span.file)?;
    let (line, col) = file.line_col(label.span.start);
    let (end_line, end_col) = file.line_col(label.span.end);
    let length = if end_line == line {
        end_col.saturating_sub(col)
    } else {
        let line_len = file
            .line_text(line)
            .map(|t| t.chars().count())
            .unwrap_or(0) as u32;
        (line_len + 1).saturating_sub(col)
    };
    Some((file, line, col, length))
}

fn find_file(files: &[SourceFile], id: u32) -> Option<&SourceFile> {
    files.iter().find(|file| file.id == id)
}

fn push_string(out: &mut String, text: &str) {
    out.push('"');
    for c in text.chars() {
        match c {
            '"' => out.push_str("\\\""),
            '\\' => out.push_str("\\\\"),
            '\n' => out.push_str("\\n"),
            '\r' => out.push_str("\\r"),
            '\t' => out.push_str("\\t"),
            '\u{08}' => out.push_str("\\b"),
            '\u{0c}' => out.push_str("\\f"),
            c if (c as u32) < 0x20 => {
                let _ = write!(out, "\\u{:04x}", c as u32);
            }
            c => out.push(c),
        }
    }
    out.push('"');
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Diagnostic, Span, codes};

    fn file() -> SourceFile {
        SourceFile::new(0, "shop.lang", "x = 1;\n")
    }

    #[test]
    fn short_form_names_the_place_and_the_code() {
        let said = Diagnostic::error(
            codes::E4001,
            "mismatched types",
            Span::new(0, 4, 5),
        );
        let shown = render_short(&[file()], &[said]);
        assert_eq!(
            shown,
            "shop.lang:1:5: error[E4001]: mismatched types\n"
        );
    }

    #[test]
    fn short_form_without_a_place_still_names_the_code() {
        let said =
            Diagnostic::error(codes::E0001, "cannot read", None);
        let shown = render_short(&[], &[said]);
        assert_eq!(shown, "error[E0001]: cannot read\n");
    }

    #[test]
    fn json_is_one_object_per_line() {
        let said = Diagnostic::error(
            codes::E4001,
            "mismatched types",
            Span::new(0, 4, 5),
        )
        .with_label("expected `int`")
        .with_help("change the value");
        let shown = render_json(&[file()], &[said]);
        assert_eq!(shown.lines().count(), 1, "{shown}");
        assert!(shown.starts_with("{\"code\":\"E4001\""), "{shown}");
        assert!(shown.contains("\"severity\":\"error\""), "{shown}");
        assert!(
            shown.contains(
                "\"primary\":{\"file\":\"shop.lang\",\"line\":1,\
                 \"column\":5,\"length\":1,\
                 \"label\":\"expected `int`\"}"
            ),
            "{shown}"
        );
        assert!(
            shown.contains("\"help\":[\"change the value\"]"),
            "{shown}"
        );
    }

    #[test]
    fn json_escapes_quotes_and_controls() {
        let said = Diagnostic::error(
            codes::E0001,
            "a \"quoted\"\nline",
            None,
        );
        let shown = render_json(&[], &[said]);
        assert!(shown.contains("a \\\"quoted\\\"\\nline"), "{shown}");
    }

    #[test]
    fn format_names_are_exact() {
        assert_eq!(Format::parse("json"), Some(Format::Json));
        assert_eq!(Format::parse("human"), Some(Format::Human));
        assert_eq!(Format::parse("JSON"), None);
        assert_eq!(Format::parse("xml"), None);
    }
}
