use lang_diagnostics::{Sink, SourceFile};
use lang_check::CheckArtifact;
use lang_interp::{
    prepare_consts, run_prepared, run_proofs_prepared, ConstStop,
    ConstValues, Ended, Fault, Proof, CONST_BUDGET,
};
use lang_lexer::Lexer;
use lang_tree::{BinOp, Expr, ExprKind, Program};

fn parse(source: &str) -> Program {
    let file = SourceFile::new(0, "const-prepared", source);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = lang_parser::parse(tokens, &mut sink);
    assert!(!sink.has_errors(), "{:?}", sink.diagnostics());
    program
}

fn build(source: &str) -> (Program, CheckArtifact) {
    let program = parse(source);
    let mut sink = Sink::new();
    let resolution = lang_check::check_artifact(&program, &mut sink);
    assert!(!sink.has_errors(), "{:?}", sink.diagnostics());
    (program, resolution)
}

fn prep(
    program: &Program,
    budget: u32,
) -> Result<ConstValues, ConstStop> {
    prepare_consts(program, &lang_interp::checked(program), budget)
}

fn output(source: &str) -> Vec<String> {
    let (program, resolution) = build(source);
    let values = prep(&program, CONST_BUDGET).unwrap();
    execute(&program, &resolution, &values)
}

fn execute(
    program: &Program,
    resolution: &CheckArtifact,
    values: &ConstValues,
) -> Vec<String> {
    let mut lines = Vec::new();
    assert_eq!(
        run_prepared(program, resolution, values, &mut lines),
        Ok(Ended::Fine)
    );
    lines
}

fn poison_initializer(program: &mut Program) {
    let span = program.consts[0].value.span;
    program.consts[0].value.kind = ExprKind::Binary {
        op: BinOp::Div,
        left: Box::new(Expr {
            span,
            kind: ExprKind::Int("1".into()),
        }),
        right: Box::new(Expr {
            span,
            kind: ExprKind::Int("0".into()),
        }),
    };
}

#[test]
fn prepared_run_uses_the_saved_value_without_recomputing() {
    let (mut program, resolution) =
        build("const N as int = 7; main() { print(N); }");
    let values = prep(&program, CONST_BUDGET).unwrap();
    poison_initializer(&mut program);
    assert_eq!(execute(&program, &resolution, &values), ["7"]);
}

#[test]
fn preparing_and_running_another_program_does_not_replace_values() {
    let (first, r1) =
        build("const N as int = 7; main() { print(N); }");
    let (second, r2) =
        build("const N as int = 9; main() { print(N); }");
    let v1 = prep(&first, CONST_BUDGET).unwrap();
    let v2 = prep(&second, CONST_BUDGET).unwrap();
    assert_eq!(execute(&second, &r2, &v2), ["9"]);
    assert_eq!(execute(&first, &r1, &v1), ["7"]);
    assert_eq!(v1.shown("N").as_deref(), Some("7"));
}

#[test]
fn prepared_values_can_be_shared_and_run_on_another_thread() {
    fn send_sync<T: Send + Sync>() {}
    send_sync::<ConstValues>();
    let (program, resolution) = build(
        "const TEXT as string = \"ready\"; main() { print(TEXT); }",
    );
    let values = prep(&program, CONST_BUDGET).unwrap();
    let lines = std::thread::spawn(move || {
        execute(&program, &resolution, &values)
    })
    .join()
    .unwrap();
    assert_eq!(lines, ["ready"]);
}

#[test]
fn prepared_proofs_use_the_saved_value() {
    let (mut program, resolution) =
        build("const N as int = 7; test saved { assert N == 7; }");
    let values = prep(&program, CONST_BUDGET).unwrap();
    poison_initializer(&mut program);
    let proofs = run_proofs_prepared(
        &program,
        &resolution,
        &values,
        &mut Vec::new(),
    );
    assert_eq!(proofs.len(), 1);
    assert_eq!(proofs[0].0, "saved");
    assert!(matches!(proofs[0].1, Proof::Passed));
}

#[test]
fn scalars_keep_integer_resource_and_utf8_byte_counts() {
    let (program, _) = build(
        "const N as int = 2;
         const CAP as Resource = bytes(16);
         const TEXT as string = \"ёж\"; main() { }",
    );
    let values = prep(&program, CONST_BUDGET).unwrap();
    let scalars = values.scalars();
    assert_eq!(
        scalars.get("N"),
        Some(&lang_check::ConstScalar::Int(2))
    );
    assert_eq!(
        scalars.get("CAP"),
        Some(&lang_check::ConstScalar::Resource(16))
    );
    assert_eq!(
        scalars.get("TEXT"),
        Some(&lang_check::ConstScalar::TextBytes(4))
    );
}

#[test]
fn unsupported_runtime_values_are_explicitly_refused() {
    let program = parse("const VALUES as List<int> = [1]; main() { }");
    assert_eq!(
        prep(&program, CONST_BUDGET).unwrap_err(),
        ConstStop::Refused("VALUES".into())
    );
}

#[test]
fn direct_typed_arithmetic_overflow_is_a_preparation_fault() {
    let (program, _) = build(
        "const N as i8 = 100; const BIG as i8 = N + N; main() { }",
    );
    assert_eq!(
        prep(&program, CONST_BUDGET).unwrap_err(),
        ConstStop::Fell("BIG".into(), Fault::ArithmeticOverflow)
    );
}

#[test]
fn immutable_nested_values_keep_their_shapes_across_threads() {
    let (program, resolution) = build(
        "struct Point { x as int; }
        enum Choice { No, Yes(value as Point) }
        const B as bool = true; const F as float = 1.5;
        const D as decimal = 1.25d; const C as char = 'x';
        const P as Point = Point { x = 3 };
        const V as Choice = Choice::Yes { value = P };
        none() as ~int (pure) { return (0).when { |k| k > 0 }; }
        const O as ~Choice = V; const NONE as ~int = none();
        main() { print(B); print(F); print(D); print(C);
                 print(O.or(Choice::No)); print(NONE.or(-1)); }",
    );
    let values = prep(&program, CONST_BUDGET).unwrap();
    assert_eq!(values.shown("missing"), None);
    let lines = std::thread::spawn(move || {
        execute(&program, &resolution, &values)
    })
    .join()
    .unwrap();
    assert_eq!(
        lines,
        [
            "true",
            "1.5",
            "1.25",
            "x",
            "Choice::Yes { value = Point { x = 3 } }",
            "-1"
        ]
    );
}

#[test]
fn a_nested_prepared_run_restores_the_outer_constant_environment() {
    struct NestedOutput<'a> {
        program: &'a Program,
        resolution: &'a CheckArtifact,
        values: &'a ConstValues,
        lines: Vec<String>,
    }
    impl lang_interp::Output for NestedOutput<'_> {
        fn line(&mut self, text: &str) {
            self.lines.push(text.to_string());
            let refreshed =
                prep(self.program, CONST_BUDGET).unwrap();
            assert_eq!(refreshed.shown("N").as_deref(), Some("9"));
            assert_eq!(
                execute(self.program, self.resolution, self.values),
                ["9"]
            );
        }
    }
    let (outer, r1) =
        build("const N as int = 7; main() { print(N); print(N); }");
    let (inner, r2) =
        build("const N as int = 9; main() { print(N); }");
    let v1 = prep(&outer, CONST_BUDGET).unwrap();
    let v2 = prep(&inner, CONST_BUDGET).unwrap();
    let mut out = NestedOutput {
        program: &inner,
        resolution: &r2,
        values: &v2,
        lines: Vec::new(),
    };
    run_prepared(&outer, &r1, &v1, &mut out).unwrap();
    assert_eq!(out.lines, ["7", "7"]);
}

#[test]
fn the_shared_call_depth_limit_stops_recursive_preparation() {
    let (program, _) = build(
        "again(n as int) as int (pure) { return again(n); }
        const NEVER as int = again(1); main() { }",
    );
    std::thread::Builder::new()
        .stack_size(8 * 1024 * 1024)
        .spawn(move || {
            assert_eq!(
                prep(&program, CONST_BUDGET).unwrap_err(),
                ConstStop::Fell(
                    "NEVER".into(),
                    Fault::StackLimitExceeded
                )
            );
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn budgets_reset_for_each_declaration() {
    let (program, _) = build(
        "const FIRST as int = 1; const SECOND as int = 2; main() { }",
    );
    assert_eq!(
        prep(&program, 1).unwrap().statistics(),
        [("FIRST".into(), 1), ("SECOND".into(), 1)]
    );
    assert_eq!(
        prep(&program, 0).unwrap_err(),
        ConstStop::Budget("FIRST".into())
    );
}

#[test]
fn concrete_generic_constant_fields_keep_their_integer_width() {
    let (program, _) = build(
        "struct Box<T> { item as T; }
         const B as Box<u8> = Box { item = 255 };
         const N as u8 = B.item + B.item;
         main() { print(N); }",
    );
    assert_eq!(
        prep(&program, CONST_BUDGET).unwrap_err(),
        ConstStop::Fell("N".into(), Fault::ArithmeticOverflow)
    );
}

#[test]
fn concrete_generic_constant_fields_keep_their_decimal_type() {
    assert_eq!(
        output(
            "struct Box<T> { item as T; }
             const B as Box<decimal> = Box { item = 1 };
             const HALF as decimal = B.item / 2;
             main() { print(HALF == 0.50d);
                      print(B.item / 2 == 0.50d); }"
        ),
        ["true", "true"]
    );
}

#[test]
fn constants_are_ready_by_the_time_main_starts() {
    assert_eq!(
        output(
            "const MAX as int = 3;
             const DOUBLE as int = MAX + MAX;
             main() { print(\"{MAX} {DOUBLE}\"); }"
        ),
        ["3 6"]
    );
}

#[test]
fn an_ordinary_pure_function_runs_before_the_program_does() {
    assert_eq!(
        output(
            "square(n as int) as int (pure) { return n * n; }
             const AREA as int = square(6);
             main() { print(AREA); }"
        ),
        ["36"]
    );
}

#[test]
fn the_budget_stops_a_constant_that_never_ends() {
    let (program, _) = build(
        "forever(n as int) as int (pure) {
             m as mut int = n;
             while m > 0 { m = m + 1; }
             return m;
         }
         const NEVER as int = forever(1); main() { }",
    );
    assert_eq!(
        prep(&program, 5_000).unwrap_err(),
        ConstStop::Budget("NEVER".into())
    );
}

#[test]
fn a_constant_that_overflows_says_which_one_fell() {
    let (program, _) = build(
        "twice(n as i8) as i8 (pure) { return n + n; }
         const BIG as i8 = twice(100); main() { }",
    );
    assert_eq!(
        prep(&program, CONST_BUDGET).unwrap_err(),
        ConstStop::Fell("BIG".into(), Fault::ArithmeticOverflow)
    );
}

#[test]
fn steps_spent_are_counted_per_constant() {
    let (program, _) = build(
        "const ONE as int = 1;
         const SUM as int = ONE + ONE + ONE; main() { }",
    );
    let values = prep(&program, CONST_BUDGET).unwrap();
    let spent = values.statistics();
    assert_eq!(spent[0], ("ONE".into(), 1));
    assert_eq!(spent[1], ("SUM".into(), 5));
}

#[test]
fn an_empty_constant_keeps_the_place_it_came_from() {
    let source = "none() as ~int (pure) { return (0).when { |k| k > 0 }; }
               const NONE as ~int = none(); main() { }";
    let (program, checked) = build(source);
    let values = prep(&program, CONST_BUDGET).unwrap();
    let cause = values.cause("NONE").expect("пустая константа");
    let reason = lang_trap::Reason::Rejected;
    assert_eq!(cause.reason(), Some(reason));
    let site = &checked.sites.entries()[cause.site() as usize];
    let (_file, start, _end) = site.at;
    assert_eq!(&source[start as usize..][..5], ".when", "{site:?}");
}

fn settled_texts<'a>(
    source: &'a str,
    values: &'a ConstValues,
) -> Vec<(&'a str, bool)> {
    values
        .settled()
        .iter()
        .map(|((_, start, end), holds)| {
            (&source[*start as usize..*end as usize], *holds)
        })
        .collect()
}

#[test]
fn a_guarded_call_in_a_nested_function_is_settled() {
    let source = "accept(n as int) as ~int (pure, requires(n > 0)) \
                  { return n; }
        main() {
            inner() as int { accept(0).or(0) }
            print(\"{inner()}\");
        }";
    let (program, _) = build(source);
    let values = prep(&program, CONST_BUDGET).unwrap();
    assert_eq!(settled_texts(source, &values), [("accept(0)", false)]);
}

#[test]
fn a_guarded_call_in_an_anonymous_function_is_settled() {
    let source = "accept(n as int) as ~int (pure, requires(n > 0)) \
                  { return n; }
        main() {
            f as (int) as int = (x as int) as int {
                x + accept(0).or(0)
            };
            print(\"{f(0)}\");
        }";
    let (program, _) = build(source);
    let values = prep(&program, CONST_BUDGET).unwrap();
    assert_eq!(settled_texts(source, &values), [("accept(0)", false)]);
}

#[test]
fn a_guarded_call_in_a_field_default_is_settled() {
    let source = "accept(n as int) as ~int (pure, requires(n > 0)) \
                  { return n; }
        struct S { x as ~int = accept(0); }
        main() {
            s as S = S {};
            print(\"{s.x.or(0)}\");
        }";
    let (program, _) = build(source);
    let values = prep(&program, CONST_BUDGET).unwrap();
    assert_eq!(settled_texts(source, &values), [("accept(0)", false)]);
}

#[test]
fn a_guarded_call_in_a_requires_clause_is_settled() {
    let source = "accept(n as int) as ~int (pure, requires(n > 0)) \
                  { return n; }
        outer() as ~int (pure, requires(accept(0).or(0) > 0)) {
            return 1;
        }
        main() { }";
    let (program, _) = build(source);
    let values = prep(&program, CONST_BUDGET).unwrap();
    assert_eq!(settled_texts(source, &values), [("accept(0)", false)]);
}
