use lang_diagnostics::{Severity, Sink, SourceFile, codes};
use lang_lexer::Lexer;
use lang_lint::{Level, Settings, run};
use lang_tree::Program;

fn program(src: &str) -> Program {
    let file = SourceFile::new(0, "lint", src);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = lang_parser::parse(tokens, &mut sink);
    assert!(sink.diagnostics().is_empty(), "{:?}", sink.diagnostics());
    program
}

fn lint_with(src: &str, settings: &Settings) -> Sink {
    let program = program(src);
    let files = [SourceFile::new(0, "lint", src)];
    let checked = {
        let mut quiet = Sink::new();
        lang_check::check_artifact(&program, &mut quiet)
    };
    let mut sink = Sink::new();
    run(
        &program,
        &checked.resolution,
        &checked,
        &files,
        settings,
        &mut sink,
    );
    sink
}

fn lint(src: &str) -> Sink {
    lint_with(src, &Settings::default())
}

fn found(sink: &Sink) -> Vec<(&'static str, &str)> {
    sink.diagnostics()
        .iter()
        .map(|d| (d.code.text(), d.message.as_str()))
        .collect()
}

#[test]
fn unused_local_parameter_and_iteration_are_named() {
    let sink = lint(
        "helper(param as int) { }
         main() {
             local as int = 1;
             for step in 0..2 { print(1); }
             helper(1);
         }",
    );
    let said = found(&sink);
    assert_eq!(said.len(), 3, "{said:?}");
    assert!(said.iter().all(|(code, _)| *code == "W1001"), "{said:?}");
    for name in ["local", "param", "step"] {
        assert!(
            said.iter().any(|(_, said)| said.contains(name)),
            "нет `{name}`: {said:?}"
        );
    }
    assert!(
        sink.diagnostics()
            .iter()
            .all(|d| d.severity == Severity::Warning)
    );
}

#[test]
fn underscore_and_used_names_are_silent() {
    let sink = lint(
        "main() {
             _deliberate as int = 1;
             used as int = 2;
             for _step in 0..2 { print(used); }
         }",
    );
    assert!(sink.diagnostics().is_empty(), "{:?}", found(&sink));
}

#[test]
fn requires_reads_are_not_unused() {
    let sink = lint(
        "struct Person {
             age as int;
         }
         positive(n as int) as bool {
             return n > 0;
         }
         within_limit(n as int) as bool {
             return n < 150;
         }
         greet(p as Person) as ~string (
             requires(p.age > 0 && positive(p.age)),
             requires(within_limit(p.age))
         ) {
             return \"hi\";
         }
         main() {
             p as Person = Person { age = 3 };
             print(greet(p).or(\"нет\"));
         }",
    );
    assert!(sink.diagnostics().is_empty(), "{:?}", found(&sink));
}

#[test]
fn the_stranger_is_still_named_unused() {
    let sink = lint(
        "struct Person {
             age as int;
             name as string;
         }
         positive(n as int) as bool {
             return n > 0;
         }
         stranger() as bool {
             return true;
         }
         greet(p as Person) as ~string (requires(positive(p.age))) {
             return \"hi\";
         }
         main() {
             p as Person = Person { age = 3, name = \"a\" };
             print(greet(p).or(\"нет\"));
         }",
    );
    let said = found(&sink);
    assert_eq!(said.len(), 2, "{said:?}");
    assert!(said.iter().all(|(code, _)| *code == "W1003"), "{said:?}");
    assert!(
        said.iter()
            .any(|(_, said)| said.contains("stranger")),
        "{said:?}"
    );
    assert!(
        said.iter()
            .any(|(_, said)| said.contains("`name`")),
        "{said:?}"
    );
}

#[test]
fn constants_and_receivers_are_not_bindings_to_use_up() {
    let sink = lint(
        "const UNUSED as int = 1;
         cell Counter {
             n as mut int = 0;
             bump() mut { state.n = 1; }
         }
         main() { _c as Cell<Counter> = create Counter(); }",
    );
    let said = found(&sink);
    assert!(said.iter().all(|(code, _)| *code != "W1001"), "{said:?}");
}

#[test]
fn statement_after_return_break_or_continue_is_unreachable() {
    let sink = lint(
        "main() {
             return;
             print(1);
             for _step in 0..2 {
                 break;
                 print(2);
                 continue;
                 print(3);
             }
         }",
    );
    let said = found(&sink);
    assert_eq!(said.len(), 5, "{said:?}");
    assert!(said.iter().all(|(code, _)| *code == "W2001"), "{said:?}");
}

#[test]
fn return_at_the_end_is_not_unreachable() {
    let sink = lint(
        "main() {
             print(1);
             return;
         }",
    );
    assert!(sink.diagnostics().is_empty(), "{:?}", found(&sink));
}

#[test]
fn literal_conditions_are_suspicious_but_while_true_is_not() {
    let sink = lint(
        "main() {
             if true { print(1); }
             if false { print(2); }
             while false { print(3); }
             while true { break; }
         }",
    );
    let said = found(&sink);
    assert_eq!(said.len(), 3, "{said:?}");
    assert!(said.iter().all(|(code, _)| *code == "W3001"), "{said:?}");
}

#[test]
fn a_condition_that_reads_a_value_is_not_constant() {
    let sink = lint(
        "main() {
             n as int = 1;
             if n == 1 { print(n); }
         }",
    );
    assert!(sink.diagnostics().is_empty(), "{:?}", found(&sink));
}

#[test]
fn comparison_with_itself_is_named_once() {
    let sink = lint(
        "main() {
             x as int = 1;
             y as int = 2;
             if x == x { print(1); }
             if x == y { print(2); }
         }",
    );
    let said = found(&sink);
    assert_eq!(said.len(), 1, "{said:?}");
    assert_eq!(said[0].0, "W3002");
    assert!(said[0].1.contains("`x`"), "{said:?}");
}

#[test]
fn comparison_chain_finds_the_self_link() {
    let sink = lint(
        "main() {
             x as int = 1;
             y as int = 2;
             if x < x < y { print(1); }
         }",
    );
    let said = found(&sink);
    assert_eq!(said.len(), 1, "{said:?}");
    assert_eq!(said[0].0, "W3002");
}

#[test]
fn warnings_follow_the_text() {
    let sink = lint(
        "main() {
             dead as int = 1;
             return;
             if true { print(1); }
             x as int = 2;
             if x == x { print(2); }
         }",
    );
    let codes: Vec<_> =
        found(&sink).into_iter().map(|(c, _)| c).collect();
    assert_eq!(
        codes,
        ["W1001", "W2001", "W3001", "W2001", "W2001", "W3002"],
        "{codes:?}"
    );
}

#[test]
fn message_carries_what_to_do() {
    let sink = lint("main() { unused as int = 1; }");
    let said = &sink.diagnostics()[0];
    assert_eq!(said.message, "variable `unused` is never used");
    assert_eq!(
        said.help,
        ["prefix the name with `_` if the binding is deliberate"]
    );
    assert_eq!(said.code, codes::W1001);
}

#[test]
fn allow_silences_and_deny_raises_to_error() {
    let mut settings = Settings::default();
    settings.apply("unused_variable", Level::Allow).unwrap();
    let sink = lint_with("main() { unused as int = 1; }", &settings);
    assert!(sink.diagnostics().is_empty());

    let mut settings = Settings::default();
    settings.apply("unused_variable", Level::Deny).unwrap();
    let sink = lint_with("main() { unused as int = 1; }", &settings);
    assert_eq!(sink.diagnostics().len(), 1);
    assert_eq!(sink.diagnostics()[0].severity, Severity::Error);
    assert!(sink.has_errors());
}

#[test]
fn deny_warnings_raises_every_rule() {
    let mut settings = Settings::default();
    settings.deny_warnings();
    let sink = lint_with(
        "main() {
             dead as int = 1;
             return;
             if true { print(1); }
         }",
        &settings,
    );
    assert!(!sink.diagnostics().is_empty());
    assert!(
        sink.diagnostics()
            .iter()
            .all(|d| d.severity == Severity::Error)
    );
}

#[test]
fn a_function_that_always_calls_itself_is_named() {
    let sink = lint(
        "deep(n as int) as int {
             return deep(n + 1) + 1;
         }
         main() { print(deep(0)); }",
    );
    let said = found(&sink);
    assert_eq!(said.len(), 1, "{said:?}");
    assert_eq!(said[0].0, "W2002");
    assert!(said[0].1.contains("`deep`"), "{said:?}");
}

#[test]
fn recursion_with_a_way_out_is_quiet() {
    let sink = lint(
        "down(n as int) as int {
             if n == 0 { return 0; }
             return down(n - 1) + 1;
         }
         depth(root as ~int) as ~int {
             root.or_return();
             return depth(empty);
         }
         main() { print(down(3)); print(depth(empty)); }",
    );
    let said = found(&sink);
    assert!(said.iter().all(|(code, _)| *code != "W2002"), "{said:?}");
}

#[test]
fn a_shadowing_parameter_is_not_a_self_call() {
    let sink = lint(
        "bounce(bounce as () as int (pure)) {
             bounce();
         }
         inc() as int (pure) { 1 }
         main() { bounce(inc); }",
    );
    let said = found(&sink);
    assert!(said.iter().all(|(code, _)| *code != "W2002"), "{said:?}");
}

#[test]
fn a_shadowing_local_in_a_nested_function_is_not_a_self_call() {
    let sink = lint(
        "inc(x as int) as int (pure) { x }
         main() {
             spin(seed as int) as int {
                 shadow spin as (int) as int (pure) = inc;
                 return spin(seed);
             }
             print(spin(1));
         }",
    );
    let said = found(&sink);
    assert!(said.iter().all(|(code, _)| *code != "W2002"), "{said:?}");
}

#[test]
fn real_recursion_in_a_nested_function_is_still_named() {
    let sink = lint(
        "main() {
             spin() {
                 spin();
             }
             spin();
         }",
    );
    let said = found(&sink);
    assert!(
        said.iter()
            .any(|(code, message)| *code == "W2002"
                && message.contains("`spin`")),
        "{said:?}"
    );
}

#[test]
fn a_literal_zero_divisor_is_an_error_by_default() {
    let sink = lint(
        "main() {
             a as int = 10;
             print(a / 0);
             print(a % 0);
             print(a / -0);
         }",
    );
    let said = found(&sink);
    assert_eq!(said.len(), 3, "{said:?}");
    assert!(said.iter().all(|(code, _)| *code == "W3004"), "{said:?}");
    assert!(
        sink.diagnostics()
            .iter()
            .all(|d| d.severity == Severity::Error)
    );
}

#[test]
fn a_divisor_that_is_data_is_not_judged() {
    let sink = lint(
        "main() {
             a as int = 10;
             b as int = 0;
             print(a / b);
             print(a / 10);
         }",
    );
    let said = found(&sink);
    assert!(said.iter().all(|(code, _)| *code != "W3004"), "{said:?}");
}

#[test]
fn a_zero_divisor_that_never_runs_is_not_judged() {
    let sink = lint(
        "main() {
             if false {
                 print(10 / 0);
             }
             if false && (10 / 0 == 1) {
                 print(1);
             }
             if true || (10 % 0 == 1) {
                 print(2);
             }
         }",
    );
    let said = found(&sink);
    assert!(said.iter().all(|(code, _)| *code != "W3004"), "{said:?}");
}

#[test]
fn a_mut_name_without_a_write_is_named() {
    let sink = lint(
        "grow(items as mut List<int>) { items.push(1); }
         main() {
             kept as mut int = 1;
             moved as mut int = 1;
             moved = 2;
             list as mut List<int> = [];
             grow(list);
             list.push(3);
             print(kept + moved);
         }",
    );
    let said = found(&sink);
    let mutable: Vec<_> =
        said.iter().filter(|(code, _)| *code == "W1004").collect();
    assert_eq!(mutable.len(), 1, "{said:?}");
    assert!(mutable[0].1.contains("`kept`"), "{said:?}");
}

#[test]
fn an_unreachable_function_and_an_unread_constant_are_named() {
    let sink = lint(
        "const LIMIT as int = 3;
         const USED as int = 4;
         helper() { print(1); }
         lonely() { helper(); }
         called() { print(USED); }
         main() { called(); }
         test checks { called(); }",
    );
    let said = found(&sink);
    let dead: Vec<_> =
        said.iter().filter(|(code, _)| *code == "W1003").collect();
    assert_eq!(dead.len(), 3, "{said:?}");
    for name in ["`LIMIT`", "`helper`", "`lonely`"] {
        assert!(
            dead.iter().any(|(_, said)| said.contains(name)),
            "нет {name}: {said:?}"
        );
    }
}

#[test]
fn a_library_without_main_keeps_its_functions() {
    let sink = lint("helper() { print(1); }");
    let said = found(&sink);
    assert!(said.iter().all(|(code, _)| *code != "W1003"), "{said:?}");
}

#[test]
fn unused_type_is_named() {
    let sink = lint(
        "struct Box { v as int; }
         main() { print(\"x\"); }",
    );
    let dead: Vec<_> = found(&sink)
        .into_iter()
        .filter(|(c, _)| *c == "W1003")
        .collect();
    assert_eq!(dead.len(), 1, "{dead:?}");
    assert!(dead[0].1.contains("type `Box`"), "{dead:?}");
}

#[test]
fn type_used_in_literal_is_not_named() {
    let sink = lint(
        "struct Box { v as int; }
         main() {
             b as Box = Box { v = 1 };
             print(b.v);
         }",
    );
    let dead: Vec<_> = found(&sink)
        .into_iter()
        .filter(|(c, _)| *c == "W1003")
        .collect();
    assert!(dead.is_empty(), "{dead:?}");
}

#[test]
fn type_used_only_in_signature_is_not_named() {
    let sink = lint(
        "struct Box { v as int; }
         f(b as Box) { print(b.v); }
         main() { f(Box { v = 1 }); }",
    );
    let dead: Vec<_> = found(&sink)
        .into_iter()
        .filter(|(c, _)| *c == "W1003")
        .collect();
    assert!(dead.is_empty(), "{dead:?}");
}

#[test]
fn type_with_only_self_reference_is_named() {
    let sink = lint(
        "struct Node { next as ~Node; }
         main() { print(\"x\"); }",
    );
    let dead: Vec<_> = found(&sink)
        .into_iter()
        .filter(|(c, _)| *c == "W1003")
        .collect();
    assert_eq!(dead.len(), 1, "{dead:?}");
    assert!(dead[0].1.contains("type `Node`"), "{dead:?}");
}

#[test]
fn unused_enum_is_named() {
    let sink = lint(
        "enum Mode { On, Off }
         main() { print(\"x\"); }",
    );
    let dead: Vec<_> = found(&sink)
        .into_iter()
        .filter(|(c, _)| *c == "W1003")
        .collect();
    assert_eq!(dead.len(), 1, "{dead:?}");
    assert!(dead[0].1.contains("enum `Mode`"), "{dead:?}");
}

#[test]
fn enum_used_in_match_is_not_named() {
    let sink = lint(
        "enum Mode { On, Off }
         main() {
             m as Mode = Mode::On;
             match m {
                 Mode::On => print(1),
                 _ => print(0),
             };
         }",
    );
    let dead: Vec<_> = found(&sink)
        .into_iter()
        .filter(|(c, _)| *c == "W1003")
        .collect();
    assert!(dead.is_empty(), "{dead:?}");
}

#[test]
fn variable_with_type_name_does_not_save_the_type() {
    let sink = lint(
        "struct Box { v as int; }
         main() {
             Box as int = 1;
             print(Box);
         }",
    );
    let dead: Vec<_> = found(&sink)
        .into_iter()
        .filter(|(c, _)| *c == "W1003")
        .collect();
    assert_eq!(dead.len(), 1, "{dead:?}");
    assert!(dead[0].1.contains("type `Box`"), "{dead:?}");
}

#[test]
fn unread_field_is_named() {
    let sink = lint(
        "struct P { x as int; y as int; }
         main() {
             p as P = P { x = 1, y = 2 };
             print(p.x);
         }",
    );
    let dead: Vec<_> = found(&sink)
        .into_iter()
        .filter(|(c, _)| *c == "W1003")
        .collect();
    assert_eq!(dead.len(), 1, "{dead:?}");
    assert!(dead[0].1.contains("field `y` of `P`"), "{dead:?}");
}

#[test]
fn field_read_by_whole_display_is_not_named() {
    let sink = lint(
        "struct P { x as int; y as int; }
         main() {
             p as P = P { x = 1, y = 2 };
             print(\"{p}\");
         }",
    );
    let dead: Vec<_> = found(&sink)
        .into_iter()
        .filter(|(c, _)| *c == "W1003")
        .collect();
    assert!(dead.is_empty(), "{dead:?}");
}

#[test]
fn field_read_by_whole_comparison_is_not_named() {
    let sink = lint(
        "struct P { x as int; y as int; }
         main() {
             p as P = P { x = 1, y = 2 };
             q as P = P { x = 1, y = 2 };
             print(p == q);
         }",
    );
    let dead: Vec<_> = found(&sink)
        .into_iter()
        .filter(|(c, _)| *c == "W1003")
        .collect();
    assert!(dead.is_empty(), "{dead:?}");
}

#[test]
fn field_read_by_nested_whole_display_is_not_named() {
    let sink = lint(
        "struct P { x as int; y as int; }
         struct Q { inner as P; }
         main() {
             q as Q = Q { inner = P { x = 1, y = 2 } };
             print(\"{q}\");
         }",
    );
    let dead: Vec<_> = found(&sink)
        .into_iter()
        .filter(|(c, _)| *c == "W1003")
        .collect();
    assert!(dead.is_empty(), "{dead:?}");
}

#[test]
fn field_read_in_method_is_not_named() {
    let sink = lint(
        "struct P {
             x as int;
             y as int;
             get_y() as int { return state.y; }
         }
         main() {
             p as P = P { x = 1, y = 2 };
             print(p.x);
             p.get_y();
         }",
    );
    let dead: Vec<_> = found(&sink)
        .into_iter()
        .filter(|(c, _)| *c == "W1003")
        .collect();
    assert!(dead.is_empty(), "{dead:?}");
}

#[test]
fn field_read_through_optional_chain_is_not_named() {
    let sink = lint(
        "struct P { x as int; y as int; }
         main() {
             p as ~P = P { x = 1, y = 2 };
             print(p?.x.or(0));
             print(p?.y.or(0));
         }",
    );
    let dead: Vec<_> = found(&sink)
        .into_iter()
        .filter(|(c, _)| *c == "W1003")
        .collect();
    assert!(dead.is_empty(), "{dead:?}");
}

#[test]
fn assignment_path_reads_intermediate_fields_but_not_last() {
    let sink = lint(
        "struct B { c as mut int; }
         struct A { b as mut B; }
         main() {
             a as mut A = A { b = B { c = 0 } };
             a.b.c = 1;
         }",
    );
    let dead: Vec<_> = found(&sink)
        .into_iter()
        .filter(|(c, _)| *c == "W1003")
        .collect();
    assert_eq!(dead.len(), 1, "{dead:?}");
    assert!(dead[0].1.contains("field `c` of `B`"), "{dead:?}");
}

#[test]
fn public_type_is_not_reported() {
    let sink = lint(
        "public struct Box { public v as int; }
         main() { print(\"x\"); }",
    );
    let dead: Vec<_> = found(&sink)
        .into_iter()
        .filter(|(c, _)| *c == "W1003")
        .collect();
    assert!(dead.is_empty(), "{dead:?}");
}

#[test]
fn public_functions_and_constants_are_roots() {
    let sink = lint(
        "public const LIMIT as int = 4;
         private helper() as int { return 1; }
         public entry() as int { return helper(); }
         private unused() {}
         main() {}",
    );
    let dead: Vec<_> = found(&sink)
        .into_iter()
        .filter(|(c, _)| *c == "W1003")
        .collect();
    assert_eq!(dead, [("W1003", "function `unused` is never used")]);
}

#[test]
fn public_field_is_not_reported() {
    let sink = lint(
        "public struct P { x as int; public y as int; }
         main() {
             p as P = P { x = 1, y = 2 };
             print(p.x);
         }",
    );
    let dead: Vec<_> = found(&sink)
        .into_iter()
        .filter(|(c, _)| *c == "W1003")
        .collect();
    assert!(dead.is_empty(), "{dead:?}");
}

#[test]
fn underscore_prefixed_type_and_field_are_not_named() {
    let sink = lint(
        "struct _Spare { _pad as int; }
         main() { print(\"x\"); }",
    );
    let dead: Vec<_> = found(&sink)
        .into_iter()
        .filter(|(c, _)| *c == "W1003")
        .collect();
    assert!(dead.is_empty(), "{dead:?}");
}

#[test]
fn library_without_main_keeps_its_types() {
    let sink = lint("struct Box { v as int; }");
    let dead: Vec<_> = found(&sink)
        .into_iter()
        .filter(|(c, _)| *c == "W1003")
        .collect();
    assert!(dead.is_empty(), "{dead:?}");
}

#[test]
fn allowing_rule_silences_types_and_fields() {
    let mut settings = Settings::default();
    settings.apply("unused_private_item", Level::Allow).unwrap();
    let sink = lint_with(
        "struct Box { v as int; }
         main() { print(\"x\"); }",
        &settings,
    );
    let dead: Vec<_> = found(&sink)
        .into_iter()
        .filter(|(c, _)| *c == "W1003")
        .collect();
    assert!(dead.is_empty(), "{dead:?}");
}

#[test]
fn field_read_by_enum_whole_display_is_not_named() {
    let sink = lint(
        "struct Rect { width as int; height as int; }
         enum Shape { Box(frame as Rect), Dot }
         main() {
             s as mut Shape = Shape::Box(Rect(10, 20));
             print(\"{s}\");
         }",
    );
    let dead: Vec<_> = found(&sink)
        .into_iter()
        .filter(|(c, _)| *c == "W1003")
        .collect();
    assert!(dead.is_empty(), "{dead:?}");
}

fn collect_member_bases(
    b: &lang_tree::Block,
    facts: &lang_lint::Facts<'_>,
    out: &mut Vec<Option<lang_check::Ty>>,
) {
    for s in &b.statements {
        match s {
            lang_tree::Stmt::Expr(e)
            | lang_tree::Stmt::Return(lang_tree::ReturnStmt {
                value: Some(e),
                ..
            })
            | lang_tree::Stmt::Let(lang_tree::LetStmt {
                value: e,
                ..
            }) => visit_expr(e, facts, out),
            _ => {}
        }
    }
}

fn visit_expr(
    e: &lang_tree::Expr,
    facts: &lang_lint::Facts<'_>,
    out: &mut Vec<Option<lang_check::Ty>>,
) {
    if let lang_tree::ExprKind::Member { base, .. } = &e.kind {
        out.push(facts.ty(base.span).cloned());
        visit_expr(base, facts, out);
    }
    if let lang_tree::ExprKind::Call { args, .. } = &e.kind {
        for arg in args {
            visit_expr(arg, facts, out);
        }
    }
    if let lang_tree::ExprKind::Str(parts) = &e.kind {
        for p in parts {
            if let lang_tree::StrPart::Expr(sub) = p {
                visit_expr(sub, facts, out);
            }
        }
    }
}

#[test]
fn facts_knows_member_base_in_all_four_contexts() {
    let src = "
        struct Point { x as int; }
        entity Host {
            pt as Point;
            bump() as int { return state.pt.x; }
        }
        test member {
            p as Point = Point { x = 1 };
            print(\"{p.x}\");
        }
        main() {
            p as Point = Point { x = 2 };
            print(\"{p.x}\");
        }
    ";
    let p = program(src);
    let mut q = Sink::new();
    let checked = lang_check::check_artifact(&p, &mut q);
    let facts = lang_lint::Facts::new(&checked);
    let mut base_types = Vec::new();
    for t in &p.types {
        for m in &t.methods {
            collect_member_bases(&m.body, &facts, &mut base_types);
        }
    }
    for t in &p.tests {
        collect_member_bases(&t.body, &facts, &mut base_types);
    }
    for f in &p.functions {
        collect_member_bases(&f.body, &facts, &mut base_types);
    }
    assert!(base_types.len() >= 4);
    assert!(base_types.iter().all(|t| t.is_some()));
}

#[test]
fn generic_type_whole_display_marks_inner_fields_as_read() {
    let sink = lint(
        "struct Box<T> { v as T; }
         struct P { x as int; y as int; }
         main() {
             b as Box<P> = Box { v = P { x = 1, y = 2 } };
             print(\"{b}\");
         }",
    );
    let dead: Vec<_> = found(&sink)
        .into_iter()
        .filter(|(c, _)| *c == "W1003")
        .collect();
    assert!(dead.is_empty(), "{dead:?}");
}

#[test]
fn generic_type_comparison_marks_variant_fields_as_read() {
    let sink = lint(
        "struct P { x as int; y as int; }
         enum Shape { Dot(p as P), Blank }
         struct Holder<T> { s as T; }
         main() {
             h as Holder<Shape> =
                 Holder { s = Shape::Dot(P { x = 1, y = 2 }) };
             print(h == h.copy());
         }",
    );
    let dead: Vec<_> = found(&sink)
        .into_iter()
        .filter(|(c, _)| *c == "W1003")
        .collect();
    assert!(dead.is_empty(), "{dead:?}");
}

#[test]
fn map_key_type_fields_are_marked_as_read() {
    let sink = lint(
        "struct Key { id as int; name as string; }
         main() {
             m as mut Map<Key, int> = Map();
             k as Key = Key { id = 1, name = \"a\" };
             m.put(k, 10);
         }",
    );
    let dead: Vec<_> = found(&sink)
        .into_iter()
        .filter(|(c, _)| *c == "W1003")
        .collect();
    assert!(dead.is_empty(), "{dead:?}");
}

#[test]
fn unknown_base_marks_field_read_across_all_types() {
    let sink = lint(
        "struct Inner { c as int; }
         struct Outer { b as mut Inner; }
         struct Other { b as int; }
         main() {
             o as mut Outer = Outer { b = Inner { c = 1 } };
             o.b.c = 2;
             print(o.b.c);
             _ot as Other = Other { b = 5 };
         }",
    );
    let dead: Vec<_> = found(&sink)
        .into_iter()
        .filter(|(c, _)| *c == "W1003")
        .collect();
    assert!(dead.is_empty(), "{dead:?}");
}
