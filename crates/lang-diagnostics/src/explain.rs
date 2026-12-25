use crate::{Code, rule};
use std::fmt::Write as _;

const WIDTH: usize = 72;

pub fn explain(code: Code) -> Option<String> {
    let rule = rule(code)?;
    let mut out = String::new();
    let _ = writeln!(out, "{}: {}", rule.code, rule.title);
    let _ = writeln!(out);
    out.push_str(&wrapped(&rule.explanation));
    let _ = writeln!(out);
    let _ = writeln!(out, "Example:");
    for line in &rule.example {
        let _ = writeln!(out, "    {line}");
    }
    if !rule.related.is_empty() {
        let _ = writeln!(out);
        let names: Vec<&str> =
            rule.related.iter().map(|code| code.text()).collect();
        let _ = writeln!(out, "Related: {}", names.join(", "));
    }
    Some(out)
}

pub fn explain_text(text: &str) -> Option<String> {
    let active = crate::codes::ALL.iter().find(|c| c.text() == text);
    if let Some(code) = active {
        return explain(*code);
    }
    let gone =
        crate::retired().iter().find(|r| r.code.text() == text)?;
    let mut out = String::new();
    let _ = writeln!(out, "{}: retired ({})", gone.code, gone.name);
    let _ = writeln!(out);
    out.push_str(&wrapped(&format!("{}.", gone.reason)));
    if let Some(next) = gone.replaced_by {
        let _ = writeln!(out);
        let _ = writeln!(out, "Replaced by: {next}");
    }
    Some(out)
}

fn wrapped(text: &str) -> String {
    let mut out = String::new();
    for (i, paragraph) in text.split("\n\n").enumerate() {
        if i > 0 {
            out.push('\n');
        }
        let mut line = String::new();
        for word in paragraph.split_whitespace() {
            let room = line.chars().count() + 1 + word.chars().count();
            if !line.is_empty() && room > WIDTH {
                let _ = writeln!(out, "{line}");
                line.clear();
            }
            if !line.is_empty() {
                line.push(' ');
            }
            line.push_str(word);
        }
        let _ = writeln!(out, "{line}");
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::codes;

    #[test]
    fn a_known_code_has_an_explanation() {
        let text = explain(codes::E4001).expect("объяснение");
        assert!(text.starts_with("E4001: mismatched types"), "{text}");
        assert!(text.contains("Example:"), "{text}");
        assert!(text.contains("number as int"), "{text}");
    }

    #[test]
    fn an_unknown_code_has_none() {
        assert!(explain(Code::new("E9999")).is_none());
        assert!(explain_text("E9999").is_none());
        assert!(explain_text("e4001").is_none());
    }

    #[test]
    fn a_written_code_is_found_in_the_registry() {
        let text = explain_text("E4006").expect("объяснение");
        assert!(text.starts_with("E4006: "), "{text}");
    }

    #[test]
    fn an_explanation_is_wrapped_by_words() {
        let text = explain(codes::E4001).expect("объяснение");
        for line in text.lines() {
            assert!(line.chars().count() <= WIDTH, "{line}");
        }
        let said = wrapped("one two\n\nthree");
        assert_eq!(said, "one two\n\nthree\n");
    }

    #[test]
    fn a_retired_code_says_what_replaced_it() {
        let text = explain_text("E7003").expect("снятый код");
        assert!(text.starts_with("E7003: retired"), "{text}");
        assert!(text.contains("Replaced by: E4006"), "{text}");
    }
}
