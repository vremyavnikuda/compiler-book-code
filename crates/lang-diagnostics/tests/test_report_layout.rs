use lang_diagnostics::{
    Diagnostic, SourceFile, Span, codes, render, render_files,
};

#[test]
fn one_report_has_one_gutter_width() {
    let file = SourceFile::new(0, "lines.lang", "я\n".repeat(100));
    let diagnostics = [100, 9, 10].map(|line| {
        let start = (line - 1) * 3;
        Diagnostic::error(
            codes::E4001,
            "буква",
            Span::new(0, start, start + 2),
        )
    });
    let report = render(&file, &diagnostics);
    for line in report.lines() {
        if let Some(at) = line.find('|') {
            assert_eq!(at, 4, "{report}");
        }
    }
    assert!(report.contains("\n100 | я\n"), "{report}");
    assert!(report.contains("\n  9 | я\n"), "{report}");
    assert!(report.contains("\n 10 | я\n"), "{report}");
    let arrows: Vec<_> =
        report.lines().filter(|line| line.contains('^')).collect();
    assert_eq!(arrows.len(), 3, "{report}");
    assert!(arrows.iter().all(|line| *line == "    | ^"), "{report}");
}

#[test]
fn gutter_counts_referenced_lines_only() {
    let file = SourceFile::new(0, "lines.lang", "я\n".repeat(100));
    let diagnostics = [
        Diagnostic::error(codes::E4001, "буква", Span::new(0, 0, 2)),
        Diagnostic::error(codes::E4001, "без места", None),
    ];
    let report = render(&file, &diagnostics);
    assert!(report.contains("\n1 | я\n  | ^\n"), "{report}");
    assert_eq!(report.matches("без места").count(), 1);
}

#[test]
fn multiple_files_share_width_and_keep_diagnostic_order() {
    let files = [
        SourceFile::new(7, "entry.lang", "я\n"),
        SourceFile::new(42, "import.lang", "д\n".repeat(100)),
    ];
    let diagnostics = [
        Diagnostic::error(
            codes::E4001,
            "первая",
            Span::new(42, 297, 299),
        ),
        Diagnostic::error(codes::E4001, "без места", None)
            .with_note("один раз"),
        Diagnostic::error(
            codes::E4001,
            "последняя",
            Span::new(7, 0, 2),
        ),
    ];
    let report = render_files(&files, &diagnostics);
    assert!(report.contains("import.lang:100:1\n"), "{report}");
    assert!(report.contains("\n100 | д\n"), "{report}");
    assert!(report.contains("\n  1 | я\n"), "{report}");
    assert!(report.find("первая") < report.find("без места"));
    assert!(report.find("без места") < report.find("последняя"));
    assert_eq!(report.matches("один раз").count(), 1);
}

#[test]
fn absent_source_does_not_borrow_another_files_coordinates() {
    let file = SourceFile::new(0, "entry.lang", "wrong\n");
    let diagnostic =
        Diagnostic::error(codes::E4001, "error", Span::new(9, 2, 3))
            .with_note("место недоступно");
    let report = render(&file, &[diagnostic]);
    assert!(report.contains("file 9 is missing; byte 2"), "{report}");
    assert!(report.contains("место недоступно"), "{report}");
    assert!(!report.contains("entry.lang"), "{report}");
    assert!(!report.contains("wrong"), "{report}");
}

#[test]
fn a_coded_message_shows_the_code_and_the_explain_hint() {
    let file = SourceFile::new(0, "shop.lang", "x = 1;\n");
    let said = Diagnostic::error(
        codes::E4001,
        "mismatched types",
        Span::new(0, 4, 5),
    )
    .with_label("expected `int`")
    .with_help("change the value");
    let report = render(&file, &[said]);
    assert!(
        report.contains("error[E4001]: mismatched types"),
        "{report}"
    );
    assert!(report.contains("= help: change the value"), "{report}");
    assert!(report.contains("--explain E4001"), "{report}");
}
