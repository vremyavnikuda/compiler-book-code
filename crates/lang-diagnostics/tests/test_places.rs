use lang_diagnostics::{Diagnostic, SourceFile, codes, render};

const SRC: &str = "main() {\n\
     second = first;\n\
     use(first);\n}\n";

fn at(line: usize, col: usize, long: u32) -> lang_diagnostics::Span {
    let before: usize = SRC
        .lines()
        .take(line - 1)
        .map(|l| l.chars().count() + 1)
        .sum();
    let start = (before + col - 1) as u32;
    lang_diagnostics::Span::new(0, start, start + long)
}

#[test]
fn a_message_with_a_second_place_prints_both() {
    let file = SourceFile::new(0, "both.lang", SRC);
    let said = Diagnostic::error(
        codes::E4001,
        "значение перемещено",
        at(2, 14, 5),
    )
    .with_label("здесь значение отдано")
    .with_place(at(3, 9, 5), "and it is still needed here")
    .with_note("нужна копия");
    let out = render(&file, &[said]);

    assert!(out.contains("error[E4001]"), "{out}");
    assert!(out.contains("--> both.lang:2:14"), "{out}");
    assert!(out.contains("3 |"), "{out}");
    assert!(out.contains("and it is still needed here"), "{out}");
    assert_eq!(out.matches("-->").count(), 1, "{out}");
    assert!(out.contains("note: нужна копия"), "{out}");
}

#[test]
fn a_message_without_places_prints_one_frame() {
    let file = SourceFile::new(0, "one.lang", SRC);
    let out = render(
        &file,
        &[Diagnostic::error(codes::E4001, "ошибка", at(2, 14, 5))],
    );
    assert_eq!(out.matches("-->").count(), 1, "{out}");
    assert!(out.starts_with("error[E4001]: ошибка"), "{out}");
}

#[test]
fn three_places_print_in_the_order_they_were_added() {
    let file = SourceFile::new(0, "ring.lang", SRC);
    let said = Diagnostic::error(codes::E4001, "кольцо", at(1, 1, 4))
        .with_label("начало")
        .with_place(at(2, 5, 6), "первое ребро")
        .with_place(at(3, 5, 3), "второе ребро");
    let out = render(&file, &[said]);
    let first = out.find("первое ребро").expect("первое");
    let second = out.find("второе ребро").expect("второе");
    assert!(first < second, "{out}");
    assert_eq!(out.matches("-->").count(), 1, "{out}");
    assert!(out.contains("2 |"), "{out}");
    assert!(out.contains("3 |"), "{out}");
}
