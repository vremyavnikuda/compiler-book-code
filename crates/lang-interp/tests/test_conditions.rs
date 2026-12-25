use lang_diagnostics::{Sink, SourceFile};
use lang_interp::{run, run_proofs, Proof};
use lang_lexer::Lexer;
use lang_tree::Program;

fn build(source: &str) -> Program {
    let file = SourceFile::new(0, "conditions", source);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = lang_parser::parse(tokens, &mut sink);
    lang_check::check(&program, &mut sink);
    assert!(!sink.has_errors(), "{:?}", sink.diagnostics());
    program
}

fn output(source: &str) -> Vec<String> {
    let program = build(source);
    let mut lines = Vec::new();
    run(&program, &mut lines).expect("program runs");
    lines
}

const COUNTER: &str = r#"
cell Counter {
    count as mut int = 0;
    make() as State { State { count = 0 } }
    next() as ~int mut {
        state.count = state.count + 1;
        return state.count;
    }
    current() as int { return state.count; }
}
"#;

#[test]
fn condition_extracts_the_value_from_its_only_evaluation() {
    assert_eq!(
        output(&format!(
            "{COUNTER} main() {{
                counter as Cell<Counter> = create Counter();
                counter.ask().next().then {{ |n| print(n); }};
                print(counter.ask().current());
            }}"
        )),
        ["1", "1"]
    );
}

#[test]
fn narrowed_value_survives_container_mutation_and_shadowing() {
    assert_eq!(
        output(
            r#"main() {
            box as mut ~int = 7;
            box.then { |value|
                box~;
                if true {
                    shadow box as ~int = 99;
                    print(value);
                }
                print("{value} {box.or(-1)}");
            };
        }"#
        ),
        ["7", "7 -1"]
    );
}

#[test]
fn invariant_is_evaluated_once_when_registered() {
    let program = build(&format!(
        "{COUNTER} scenario once {{
            counter as Cell<Counter> = create Counter();
            invariant (counter.ask().next().then {{ |_v| true }})
                .or(false);
            print(counter.ask().current());
        }}"
    ));
    let mut lines = Vec::new();
    let proofs = run_proofs(&program, &mut lines);
    assert!(matches!(proofs[0].1, Proof::Passed));
    assert_eq!(lines, ["1"]);
}

#[test]
fn nested_invariant_is_evaluated_once_when_registered() {
    let program = build(&format!(
        "{COUNTER} scenario once {{
            counter as Cell<Counter> = create Counter();
            if true {{ invariant (counter.ask().next()
                .then {{ |_v| true }}).or(false); }}
            print(counter.ask().current());
        }}"
    ));
    let mut lines = Vec::new();
    let proofs = run_proofs(&program, &mut lines);
    assert!(matches!(proofs[0].1, Proof::Passed));
    assert_eq!(lines, ["1"]);
}

#[test]
fn invariant_catches_a_transient_violation_inside_a_branch() {
    let program = build(
        r#"scenario transient {
        n as mut int = 1;
        invariant n == 1;
        if true { n = 2; n = 1; }
    }"#,
    );
    let mut lines = Vec::new();
    let proofs = run_proofs(&program, &mut lines);
    assert!(matches!(proofs[0].1, Proof::Broke(..)));
}

#[test]
fn invariant_keeps_its_root_binding_after_shadowing() {
    let program = build(
        r#"scenario shadowed {
        n as mut int = 1;
        invariant n == 1;
        if true { shadow n as int = 99; assert n == 99; }
        shadow n as int = 2;
        assert n == 2;
    }"#,
    );
    let mut lines = Vec::new();
    let proofs = run_proofs(&program, &mut lines);
    assert!(
        matches!(proofs[0].1, Proof::Passed),
        "invariant refers to the first n"
    );
}

#[test]
fn nested_invariant_of_root_binding_survives_scope_exit() {
    let program = build(
        r#"scenario nested {
        n as mut int = 1;
        if true { invariant n == 1; }
        if true { shadow n as int = 99; assert n == 99; }
        n = 1;
        assert n == 1;
    }"#,
    );
    let mut lines = Vec::new();
    let proofs = run_proofs(&program, &mut lines);
    assert!(matches!(proofs[0].1, Proof::Passed));
}

#[test]
fn while_and_assert_each_evaluate_the_subject_once() {
    assert_eq!(
        output(&format!(
            "{COUNTER} main() {{
        counter as Cell<Counter> = create Counter();
        while (counter.ask().next().then {{ |v| true }}).or(false) {{
            print(counter.ask().current());
            break;
        }}
        assert (counter.ask().next().then {{ |_v| true }}).or(false);
        print(counter.ask().current());
    }}"
        )),
        ["1", "2"]
    );
}

#[test]
fn failure_guard_evaluates_its_subject_once() {
    assert_eq!(
        output(&format!(
            "{COUNTER}
            guarded(counter as Addr<Counter>) as ~int {{
                n as ~int = counter.ask().next();
                n.or_return();
                return n;
            }}
            main() {{
                counter as Cell<Counter> = create Counter();
                print(\"{{(guarded(&counter)).or(-1)}}\");
                print(counter.ask().current());
            }}"
        )),
        ["1", "1"]
    );
}

#[test]
fn invariant_reads_the_current_value_of_its_original_binding() {
    let program = build(
        r#"scenario changed {
        n as mut int = 1;
        invariant n == 1;
        n = 2;
    }"#,
    );
    let mut lines = Vec::new();
    let proofs = run_proofs(&program, &mut lines);
    assert!(matches!(proofs[0].1, Proof::Broke(..)));
}

#[test]
fn nested_invariant_checks_mutation_later_in_the_registering_step() {
    let program = build(
        r#"scenario changed {
        n as mut int = 1;
        if true { invariant n == 1; n = 2; }
    }"#,
    );
    let mut lines = Vec::new();
    let proofs = run_proofs(&program, &mut lines);
    assert!(matches!(proofs[0].1, Proof::Broke(..)));
}

#[test]
fn unresolved_runtime_names_return_a_named_fault() {
    let program = build("main() { n as int = 1; print(n); }");
    let mut lines = Vec::new();
    let values = lang_interp::prepare_consts(
        &program,
        &lang_interp::checked(&program),
        lang_interp::CONST_BUDGET,
    )
    .expect("констант нет");
    let mut checked = lang_interp::checked(&program);
    checked.resolution = lang_tree::Resolution::default();
    let result = lang_interp::run_prepared(
        &program, &checked, &values, &mut lines,
    );
    assert_eq!(
        result,
        Err(lang_interp::Escape::Fault(
            lang_interp::Fault::UnresolvedBinding
        ))
    );
    assert!(lines.is_empty());
}
#[test]
fn invariant_checks_assignment_after_nested_expression_steps() {
    let program = build(
        r#"scenario assigned {
        n as mut int = 1;
        invariant n == 1;
        n = arena(bytes(16), "test") {
            |a| print("inner"); 2
        };
    }"#,
    );
    let mut lines = Vec::new();
    let proofs = run_proofs(&program, &mut lines);
    assert!(matches!(proofs[0].1, Proof::Broke(..)));
    assert_eq!(lines, ["inner"]);
}

#[test]
fn invariant_checks_the_final_false_while_condition() {
    let program = build(
        r#"
    cell Gate {
        value as mut int = 1;
        calls as mut int = 0;
        make() as State { State { value = 1, calls = 0 } }
        next() as bool mut {
            state.calls = state.calls + 1;
            if state.calls == 2 { state.value = 2; }
            return state.calls == 1;
        }
        current() as int { return state.value; }
    }
    scenario checked {
        gate as Cell<Gate> = create Gate();
        invariant gate.ask().current() == 1;
        while gate.ask().next() { print("body"); }
    }"#,
    );
    let mut lines = Vec::new();
    let proofs = run_proofs(&program, &mut lines);
    assert!(matches!(proofs[0].1, Proof::Broke(..)));
    assert_eq!(lines, ["body"]);
}
#[test]
fn then_wraps_once_and_skips_an_empty_receiver() {
    assert_eq!(
        output(
            "half(n as int) as ~int { return n / 2; }
             main() { a as ~int = 8; b_from as List<int> = []; b as
             ~int = b_from.first();
                 x as ~int = a.then { |v| v + 1 };
                 y as ~int = a.then { |v| half(v) };
                 c as ~int = b.then { |v| print(\"never\"); v };
                 print(\"{x.or(-1)}\");
                 print(\"{y.or(-1)}\");
                 print(\"{c.or(-1)}\"); }"
        ),
        ["9", "4", "-1"]
    );
}

#[test]
fn or_computes_its_argument_always() {
    assert_eq!(
        output(
            "loud() as int { print(\"computed\"); return 0; }
             main() { a as ~int = 8; print(\"{a.or(loud())}\"); }"
        ),
        ["computed", "8"]
    );
}

#[test]
fn a_rejected_or_missing_value_keeps_its_reason() {
    let lines = output(
        "main() { a as ~int = 8; xs as List<int> = [1, 2];
             p as int = a.when { |v| v > 10 }.or_else {
             print(\"{~}\"); 0 };
             q as int = xs.find[x](x > 5).or_else {
             print(\"{~}\"); 0 };
             r as int = xs.find[x](x > 1).or(0);
             print(\"{r}\"); }",
    );
    assert!(lines[0].starts_with("R1012 Rejected"), "{lines:?}");
    assert!(lines[1].starts_with("R1014 NotFound"), "{lines:?}");
    assert_eq!(lines[2], "2");
}

#[test]
fn with_takes_the_first_empty_in_order() {
    let lines = output(
        "main() { a as ~int = 8; b_from as List<int> = []; b as ~int =
         b_from.first(); c as ~int = 2;
             sum as ~int = a.with(c).then { |x, y| x + y };
             print(\"{sum.or(-1)}\");
             s as int = a.when { |v| v > 9 }.with(b)
                 .then { |x, y| x + y }.or_else { print(\"{~}\"); 0 };
                 }",
    );
    assert_eq!(lines[0], "10");
    assert!(lines[1].starts_with("R1012 Rejected"), "{lines:?}");
}

#[test]
fn all_and_found_build_a_new_list() {
    assert_eq!(
        output(
            "main() { a as ~int = 1;
                 xs as List<~int> = [a, (0).when { |k| k > 0 }, a];
                 none as List<int> = [];
                 found as List<int> = xs.found();
                 all as ~List<int> = xs.all();
                 print(\"{found} {all.or(none)} {xs.len()}\"); }"
        ),
        ["[1, 1] [] 3"]
    );
}

#[test]
fn or_return_in_a_block_leaves_the_function() {
    assert_eq!(
        output(
            "cost(price as ~int, count as int) as ~int {
                 return price.then { |p|
                     c as ~int = count;
                     q as int = c.when { |v| v > 0 }.or_return();
                     p / q
                 };
             }
             main() { a as int = cost(10, 2).or(0);
                      b as int = cost(10, 0).or(-1);
                      print(\"{a} {b}\"); }"
        ),
        ["5 -1"]
    );
}

#[test]
fn a_generic_then_keeps_the_nesting() {
    assert_eq!(
        output(
            "keep<T>(x as ~T) as ~T { return x.then { |v| v }; }
             main() { inner as ~int = 3; w as ~(~int) = keep(inner);
                 n as int = w.then { |v| v.or(-1) }.or(-2);
                 print(\"{n}\"); }"
        ),
        ["3"]
    );
}

#[test]
fn or_stop_on_empty_is_a_trap() {
    let program = build(
        "main() { a_from as List<int> = []; a as ~int = a_from.first();
            b as int = a.or_stop(\"none\"); }",
    );
    let mut lines = Vec::new();
    let got = run(&program, &mut lines);
    assert_eq!(
        got,
        Err(lang_interp::Escape::Fault(
            lang_interp::Fault::ExpectationFailed
        ))
    );
}
#[test]
fn arithmetic_questions_answer_with_absence() {
    let lines = output(
        "main() { big as i8 = 100; zero as int = 0; n as int = 7;
             five as int = 5; one as int = 1;
             print(\"{big.add(20).or(-1)} {big.add(100).or(-1)}\");
             q as int = n.div(zero).or_else { print(\"{~}\"); 0 };
             r as int = n.rem(2).or(-1);
             g as int = five.neg().or(-1);
             h as int = one.shl(3).or(-1);
             print(\"{r} {g} {h}\"); }",
    );
    assert_eq!(lines[0], "120 -1");
    assert!(lines[1].starts_with("R1002 DivisionByZero"), "{lines:?}");
    assert_eq!(lines[2], "1 -5 8");
}

#[test]
fn a_map_answers_a_missing_key_with_absence() {
    let lines = output(
        "main() { m as mut Map<string, int> = Map(); m.put(\"tea\", 3);
             print(\"{m.get(\"tea\").or(-1)}\");
             n as int = m.get(\"milk\").or_else { print(\"{~}\"); 0 };
             }",
    );
    assert_eq!(lines[0], "3");
    assert!(lines[1].starts_with("R1005 KeyNotFound"), "{lines:?}");
}

#[test]
fn a_broken_scenario_names_both_places() {
    let src = r#"scenario two {
        n as mut int = 1;
        invariant n == 1;
        n = 2;
    }"#;
    let program = build(src);
    let mut lines = Vec::new();
    let proofs = run_proofs(&program, &mut lines);
    let Proof::Broke(at, Some(after)) = &proofs[0].1 else {
        panic!("условие обязано сломаться после шага");
    };
    let text = |s: &lang_diagnostics::Span| {
        &src[s.start as usize..s.end as usize]
    };
    assert_eq!(text(at), "n == 1");
    assert!(text(after).starts_with("n = 2"), "{}", text(after));
}
