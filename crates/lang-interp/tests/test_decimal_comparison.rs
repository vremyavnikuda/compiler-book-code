use lang_diagnostics::{Sink, SourceFile};
use lang_interp::{
    Decimal, Escape, Fault, Opt, Value, checked_same, run,
};
use lang_lexer::Lexer;

fn run_source(source: &str) -> Result<Vec<String>, Escape> {
    let file = SourceFile::new(0, "decimal-comparison", source);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = lang_parser::parse(tokens, &mut sink);
    lang_check::check(&program, &mut sink);
    assert!(!sink.has_errors(), "{:?}", sink.diagnostics());
    let mut lines = Vec::new();
    run(&program, &mut lines)?;
    Ok(lines)
}

#[test]
fn equality_reports_the_same_overflow_as_ordering() {
    for operation in ["==", "!=", "<"] {
        let source = format!(
            "main() {{
                a as decimal =
                    170141183460469231731687303715884105727;
                b as decimal = 1.5d;
                print(a {operation} b);
            }}"
        );
        assert_eq!(
            run_source(&source),
            Err(Escape::Fault(Fault::ArithmeticOverflow))
        );
    }
}

#[test]
fn equality_across_scales_still_compares_values() {
    assert_eq!(
        run_source("main() { print(1.00d == 1); }").unwrap(),
        ["true"]
    );
}

#[test]
fn nested_optional_equality_propagates_overflow() {
    assert_eq!(
        run_source(
            "main() {
                a as ~decimal =
                    170141183460469231731687303715884105727d;
                b as ~decimal = 1.5d;
                print(a == b);
            }"
        ),
        Err(Escape::Fault(Fault::ArithmeticOverflow))
    );
}

#[test]
fn map_search_propagates_overflow() {
    assert_eq!(
        run_source(
            "main() {
                values as mut Map<decimal, int> = Map();
                values.put(
                    170141183460469231731687303715884105727,
                    1);
                print(values.get(1.5d).or(0));
            }"
        ),
        Err(Escape::Fault(Fault::ArithmeticOverflow))
    );
}

#[test]
fn every_language_key_search_preserves_failure() {
    for operation in [
        "if 1.5d within values { print(1); }",
        "print(values[1.5d]);",
        "values.put(1.5d, 2);",
        "values[1.5d] = 2;",
    ] {
        let source = format!(
            "main() {{
                values as mut Map<decimal, int> = Map();
                values.put(
                    170141183460469231731687303715884105727,
                    1);
                {operation}
            }}"
        );
        assert_eq!(
            run_source(&source),
            Err(Escape::Fault(Fault::ArithmeticOverflow))
        );
    }
}

#[test]
fn literal_patterns_preserve_failure() {
    assert_eq!(
        run_source(
            "main() {
                amount as decimal =
                    170141183460469231731687303715884105727;
                print(match amount { 1.5d => 1, _ => 0 });
            }"
        ),
        Err(Escape::Fault(Fault::ArithmeticOverflow))
    );
}

#[test]
fn maps_are_equal_by_contents_not_by_order() {
    assert_eq!(
        run_source(
            "main() {
                a as mut Map<int, int> = Map();
                a.put(1, 10);
                a.put(2, 20);
                b as mut Map<int, int> = Map();
                b.put(2, 20);
                b.put(1, 10);
                print(a == b);
                outer as mut Map<Map<int, int>, int> = Map();
                outer.put(a, 7);
                print(outer.get(b).or(-1));
            }"
        )
        .unwrap(),
        ["true", "7"]
    );
}

#[test]
fn recursive_aggregate_equality_preserves_failure() {
    let big = Value::Dec(Decimal::from_int(i128::MAX));
    let small = Value::Dec(Decimal::parse("1.5").unwrap());
    let decimal_wrapped = |value: Value| {
        Value::Opt(Opt::Some(Box::new(Value::Struct {
            type_name: "Price".to_string(),
            fields: vec![("amount".to_string(), value)],
        })))
    };
    assert_eq!(
        checked_same(&decimal_wrapped(big), &decimal_wrapped(small)),
        Err(Escape::Fault(Fault::ArithmeticOverflow))
    );
}
