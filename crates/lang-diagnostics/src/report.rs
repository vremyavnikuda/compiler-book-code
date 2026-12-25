use crate::{Diagnostic, Label, Severity, Sink, SourceFile, rule};
use std::fmt::Write as _;

const SHOWN_CHARS: usize = 120;

const CONTEXT_AROUND: usize = 20;

struct Window {
    text: String,
    from: usize,
}

fn window(text: &str, spans: &[(usize, usize)]) -> Window {
    let long = text.chars().count();
    if long <= SHOWN_CHARS {
        return Window {
            text: text.to_string(),
            from: 0,
        };
    }
    let first = spans.iter().map(|s| s.0).min().unwrap_or(0);
    let last = spans
        .iter()
        .map(|s| s.1.max(s.0 + 1))
        .max()
        .unwrap_or(first + 1);
    let need = last.saturating_sub(first).max(1);
    let want = (need + 2 * CONTEXT_AROUND).max(SHOWN_CHARS).min(long);
    let mut from = first.saturating_sub(CONTEXT_AROUND);
    if from + want > long {
        from = long - want;
    }
    let head = if from > 0 { 3 } else { 0 };
    let take = want.saturating_sub(head).max(1);
    let shown: String = text.chars().skip(from).take(take).collect();
    let tail = if from + take < long { "..." } else { "" };
    let head_text = if from > 0 { "..." } else { "" };
    Window {
        text: format!("{head_text}{shown}{tail}"),
        from: from.saturating_sub(head),
    }
}

pub fn render(
    file: &SourceFile,
    diagnostics: &[Diagnostic],
) -> String {
    render_files(std::slice::from_ref(file), diagnostics)
}

pub fn render_files(
    files: &[SourceFile],
    diagnostics: &[Diagnostic],
) -> String {
    let width = gutter_width(files, diagnostics);
    let blocks: Vec<String> = diagnostics
        .iter()
        .map(|diagnostic| render_one(files, diagnostic, width))
        .collect();
    blocks.join("\n")
}

pub fn render_outcome(
    name: &str,
    files: &[SourceFile],
    sink: &Sink,
) -> String {
    let mut out = render_files(files, sink.diagnostics());
    if let Some(line) = summary(name, sink) {
        out.push_str(&line);
        out.push('\n');
    }
    for note in sink.hidden_notes() {
        let _ = writeln!(out, "note: {note}");
    }
    out
}

pub fn summary(name: &str, sink: &Sink) -> Option<String> {
    let errors = sink.error_count();
    if errors > 0 {
        let word = if errors == 1 { "error" } else { "errors" };
        return Some(format!(
            "error: could not compile `{name}` due to {errors} \
             previous {word}"
        ));
    }
    let warnings = sink.warning_count();
    if warnings > 0 {
        let word = if warnings == 1 { "warning" } else { "warnings" };
        return Some(format!(
            "warning: `{name}` compiled with {warnings} {word}"
        ));
    }
    None
}

pub fn hidden_notes(sink: &Sink) -> Vec<String> {
    sink.hidden_notes()
}

fn render_one(
    files: &[SourceFile],
    diagnostic: &Diagnostic,
    width: usize,
) -> String {
    let mut out = String::new();
    let _ = writeln!(
        out,
        "{}[{}]: {}",
        diagnostic.severity.label(),
        diagnostic.code,
        diagnostic.message
    );
    let labels = all_labels(diagnostic);
    if !labels.is_empty() {
        render_frames(files, &labels, width, &mut out);
    }
    render_tail(diagnostic, width, &mut out);
    out
}

fn all_labels(diagnostic: &Diagnostic) -> Vec<(&Label, bool)> {
    let mut labels = Vec::new();
    if let Some(primary) = &diagnostic.primary {
        labels.push((primary, true));
    }
    labels.extend(
        diagnostic.secondary.iter().map(|label| (label, false)),
    );
    labels
}

fn render_frames(
    files: &[SourceFile],
    labels: &[(&Label, bool)],
    width: usize,
    out: &mut String,
) {
    let anchor = labels
        .iter()
        .find(|(_, primary)| *primary)
        .map(|(label, _)| *label)
        .unwrap_or(labels[0].0);
    if let Some(file) = find_file(files, anchor.span.file) {
        let (line, col) = file.line_col(anchor.span.start);
        let _ = writeln!(
            out,
            "{}--> {}:{}:{}",
            " ".repeat(width),
            file.name,
            line,
            col
        );
    }

    let mut groups: Vec<(u32, u32, Vec<(&Label, bool)>)> = Vec::new();
    for (label, primary) in labels {
        let line = find_file(files, label.span.file)
            .map(|file| file.line_col(label.span.start).0)
            .unwrap_or(0);
        match groups.iter_mut().find(|group| {
            group.0 == label.span.file && group.1 == line
        }) {
            Some(group) => group.2.push((*label, *primary)),
            None => groups.push((
                label.span.file,
                line,
                vec![(*label, *primary)],
            )),
        }
    }
    groups.sort_by_key(|group| (file_rank(files, group.0), group.1));

    for (file_id, line, mut group) in groups {
        group.sort_by_key(|(label, _)| label.span.start);
        let Some(file) = find_file(files, file_id) else {
            let _ = writeln!(
                out,
                "{}--> file {} is missing; byte {}",
                " ".repeat(width),
                file_id,
                group[0].0.span.start
            );
            for (label, _) in &group {
                if !label.text.is_empty() {
                    let _ = writeln!(
                        out,
                        "{}= {}",
                        " ".repeat(width + 1),
                        label.text
                    );
                }
            }
            continue;
        };
        let text = file.line_text(line).unwrap_or("");
        let spans: Vec<(usize, usize)> = group
            .iter()
            .map(|(label, _)| char_span(file, label.span, line, text))
            .collect();
        let window = window(text, &spans);
        let window_len = window.text.chars().count();
        let rel = |at: usize| -> usize {
            (at as isize - window.from as isize)
                .clamp(0, window_len as isize) as usize
        };

        let gutter = " ".repeat(width + 1);
        let _ = writeln!(out, "{gutter}|");
        let _ = writeln!(out, "{line:>width$} | {}", window.text);
        let mut arrows = vec![' '; window_len.max(1)];
        for (primary, (start, end)) in
            group.iter().map(|(_, primary)| *primary).zip(&spans)
        {
            if primary {
                continue;
            }
            let start = rel(*start);
            let end = rel(*end).max(start + 1).min(arrows.len());
            for cell in &mut arrows[start..end] {
                *cell = '-';
            }
        }
        for (primary, (start, end)) in
            group.iter().map(|(_, primary)| *primary).zip(&spans)
        {
            if !primary {
                continue;
            }
            let start = rel(*start);
            let end = rel(*end).max(start + 1).min(arrows.len());
            for cell in &mut arrows[start..end] {
                *cell = '^';
            }
        }
        let arrow_text: String = arrows.iter().collect();
        let arrow_text = arrow_text.trim_end();
        let inline =
            (0..group.len()).max_by_key(|i| spans[*i].0).unwrap_or(0);
        let _ = write!(out, "{gutter}| {arrow_text}");
        if let Some((label, _)) = group.get(inline) {
            if !label.text.is_empty() {
                let _ = write!(out, " {}", label.text);
            }
        }
        let _ = writeln!(out);

        for (i, (label, _)) in group.iter().enumerate() {
            if i == inline || label.text.is_empty() {
                continue;
            }
            let at = rel(spans[i].0);
            let _ = writeln!(out, "{gutter}| {}|", " ".repeat(at));
            let _ = writeln!(
                out,
                "{gutter}| {}{}",
                " ".repeat(at),
                label.text
            );
        }
    }
}

fn render_tail(
    diagnostic: &Diagnostic,
    width: usize,
    out: &mut String,
) {
    let mut lines: Vec<String> = Vec::new();
    for help in &diagnostic.help {
        lines.push(format!("= help: {help}"));
    }
    for note in &diagnostic.notes {
        lines.push(format!("= note: {note}"));
    }
    if diagnostic.severity == Severity::Error
        && rule(diagnostic.code).is_some()
    {
        lines.push(format!(
            "= note: for more information, try `lang --explain {}`",
            diagnostic.code
        ));
    }
    if lines.is_empty() {
        return;
    }
    let gutter = " ".repeat(width + 1);
    if diagnostic.primary.is_some() || !diagnostic.secondary.is_empty()
    {
        let _ = writeln!(out, "{gutter}|");
    }
    for line in lines {
        let _ = writeln!(out, "{gutter}{line}");
    }
}

fn char_span(
    file: &SourceFile,
    span: crate::Span,
    line: u32,
    text: &str,
) -> (usize, usize) {
    let line_len = text.chars().count();
    let (start_line, start_col) = file.line_col(span.start);
    debug_assert_eq!(
        start_line, line,
        "метка попала не в свою строку"
    );
    let start = (start_col as usize).saturating_sub(1).min(line_len);
    let (end_line, end_col) = file.line_col(span.end);
    let end = if end_line == line {
        (end_col as usize).saturating_sub(1).min(line_len)
    } else {
        line_len
    };
    (start, end.max(start).min(line_len))
}

fn find_file(files: &[SourceFile], id: u32) -> Option<&SourceFile> {
    files.iter().find(|file| file.id == id)
}

fn file_rank(files: &[SourceFile], id: u32) -> usize {
    files
        .iter()
        .position(|file| file.id == id)
        .unwrap_or(usize::MAX)
}

fn gutter_width(
    files: &[SourceFile],
    diagnostics: &[Diagnostic],
) -> usize {
    let mut width = 1;
    for diagnostic in diagnostics {
        for (label, _) in all_labels(diagnostic) {
            if let Some(file) = find_file(files, label.span.file) {
                let (line, _) = file.line_col(label.span.start);
                width = width.max(line.to_string().len());
            }
        }
    }
    width
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Diagnostic, Span, codes};

    fn file(src: &str) -> SourceFile {
        SourceFile::new(0, "проба", src)
    }

    #[test]
    fn arrow_length_counted_in_chars() {
        let file = file("zzz(\"два\")");
        let span = Span::new(0, 0, file.src.len() as u32);
        let text = render(
            &file,
            &[Diagnostic::error(codes::E4001, "тут", span)],
        );
        let arrow = text
            .lines()
            .find(|line| line.contains('^'))
            .expect("стрелка");
        assert_eq!(arrow.chars().filter(|c| *c == '^').count(), 10);
    }

    #[test]
    fn arrow_aligns_under_cyrillic() {
        let file = file("привет плохо");
        let start = "привет ".len() as u32;
        let span = Span::new(0, start, start + "плохо".len() as u32);
        let text = render(
            &file,
            &[Diagnostic::error(codes::E4001, "тут", span)],
        );
        let arrow_line = text
            .lines()
            .find(|line| line.contains('^'))
            .expect("стрелка");
        let before = arrow_line.split('|').nth(1).unwrap();
        assert_eq!(
            before.chars().take_while(|c| *c == ' ').count(),
            1 + 7
        );
    }

    #[test]
    fn arrow_stops_at_the_end_of_the_line() {
        let src = "a = match n {
    1 => 2,
};";
        let file = file(src);
        let span = Span::new(0, 4, (src.len() - 1) as u32);
        let text = render(
            &file,
            &[Diagnostic::error(codes::E2001, "разбор неполон", span)],
        );
        assert!(text.contains("^^^^^^^^^"), "{text}");
    }

    #[test]
    fn a_long_line_is_shown_by_a_window() {
        let long = "x".repeat(70_000);
        let src = format!("{long}\n");
        let file = file(&src);
        let at = Span::new(0, 69_000, 69_001);
        let shown = render(
            &file,
            &[Diagnostic::error(codes::E4001, "далеко", at)],
        );
        let widest = shown
            .lines()
            .map(|line| line.chars().count())
            .max()
            .unwrap_or(0);
        assert!(widest < 200, "самая длинная строка: {widest}");
        assert!(shown.contains("..."), "окно не отмечено");
        assert!(shown.contains("^"), "стрелки нет");
    }

    #[test]
    fn two_labels_on_one_line_share_a_frame() {
        let src = "    number as int = \"hello\";\n";
        let file = file(src);
        let declared = Span::new(0, 4, 10);
        let value = Span::new(0, 20, 27);
        let said =
            Diagnostic::error(codes::E4001, "mismatched types", value)
                .with_label("expected `int`, found `string`")
                .with_place(declared, "expected due to this");
        let text = render(&file, &[said]);
        assert_eq!(text.matches("-->").count(), 1, "{text}");
        assert_eq!(text.matches("1 |").count(), 1, "{text}");
        let arrows = text
            .lines()
            .find(|line| line.contains('^'))
            .expect("стрелки");
        assert!(arrows.contains("------"), "{text}");
        assert!(arrows.contains("^^^^^^^"), "{text}");
        assert!(
            arrows.contains("expected `int`, found `string`"),
            "{text}"
        );
        assert!(
            text.contains("|     |\n  |     expected due to this"),
            "{text}"
        );
    }

    #[test]
    fn a_label_on_another_line_gets_its_own_frame() {
        let src = "one\ntwo\n";
        let file = file(src);
        let said = Diagnostic::error(
            codes::E4001,
            "ошибка",
            Span::new(0, 0, 3),
        )
        .with_label("здесь")
        .with_place(Span::new(0, 4, 7), "и здесь");
        let text = render(&file, &[said]);
        assert_eq!(text.matches("-->").count(), 1, "{text}");
        assert!(text.contains("1 | one"), "{text}");
        assert!(text.contains("2 | two"), "{text}");
    }

    #[test]
    fn summary_counts_errors_and_warnings() {
        let mut sink = Sink::new();
        sink.error(codes::E0001, "нет файла", None);
        assert_eq!(
            summary("shop.lang", &sink).as_deref(),
            Some(
                "error: could not compile `shop.lang` due to 1 \
                 previous error"
            )
        );
        sink.warning(codes::W1001, "лишняя", None);
        assert!(
            summary("shop.lang", &sink)
                .unwrap()
                .contains("1 previous error"),
            "предупреждение не должно менять строку об ошибке"
        );
        let mut clean = Sink::new();
        clean.warning(codes::W1001, "лишняя", None);
        assert_eq!(
            summary("shop.lang", &clean).as_deref(),
            Some("warning: `shop.lang` compiled with 1 warning")
        );
    }

    #[test]
    fn the_explain_hint_follows_a_coded_error() {
        let file = file("x");
        let shown = render(
            &file,
            &[Diagnostic::error(
                codes::E4001,
                "mismatched types",
                Span::new(0, 0, 1),
            )],
        );
        assert!(shown.contains("--explain E4001"), "{shown}");
    }

    #[test]
    fn a_missing_file_is_named_not_borrowed() {
        let file = file("wrong\n");
        let diagnostic = Diagnostic::error(
            codes::E4001,
            "error",
            Span::new(9, 2, 3),
        )
        .with_note("место недоступно");
        let report = render(&file, &[diagnostic]);
        assert!(
            report.contains("file 9 is missing; byte 2"),
            "{report}"
        );
        assert!(report.contains("место недоступно"), "{report}");
        assert!(!report.contains("wrong"), "{report}");
    }
}
