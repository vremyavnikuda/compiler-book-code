use lang_diagnostics::{Sink, SourceFile};
use lang_lexer::Lexer;

fn errors(source: &str) -> Vec<String> {
    let file = SourceFile::new(0, "const", source);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = lang_parser::parse(tokens, &mut sink);
    lang_check::check(&program, &mut sink);
    sink.diagnostics()
        .iter()
        .map(|d| d.message.clone())
        .collect()
}

fn codes(source: &str) -> Vec<&'static str> {
    let file = SourceFile::new(0, "const", source);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = lang_parser::parse(tokens, &mut sink);
    lang_check::check(&program, &mut sink);
    sink.diagnostics().iter().map(|d| d.code.text()).collect()
}

fn ok(source: &str) {
    assert_eq!(errors(source), Vec::<String>::new());
}

fn fails(source: &str, needle: &str) {
    let found = errors(source);
    assert!(found.iter().any(|d| d.contains(needle)), "{found:?}");
}

#[test]
fn ordinary_pure_functions_are_allowed_directly() {
    ok("double(n as int) as int (pure) { return n * 2; }
        const N as int = double(2); main() {}");
}

#[test]
fn a_stateful_primitive_is_not_known_before_run() {
    fails(
        "const ID as u64 = pool_next_id(); main() {}",
        "`pool_next_id` is not declared `pure`",
    );
}

#[test]
fn resource_and_optional_values_are_allowed_directly() {
    ok("const N as int = 64; const CAP as Resource = bytes(N);
        none() as ~int (pure) { return (0).when { |k| k > 0 }; }
        const NONE as ~int = none(); const SOME as ~int = 4;
        main() {}");
}

#[test]
fn immutable_structs_variants_and_fields_are_allowed() {
    ok("struct Point { x as int; } enum Choice { No, Yes(value as
        Point) }
        const P as Point = Point { x = 3 }; const X as int = P.x;
        const C as Choice = Choice::Yes { value = P }; const NO as \
        Choice = Choice::No; main() {}");
}

#[test]
fn match_patterns_bind_values_in_their_own_arms() {
    ok("enum Choice { No, Yes(value as int) }
        const C as Choice = Choice::Yes { value = 3 };
        const N as int = match C { Choice::Yes(value) => value,
        Choice::No => 0, };
        main() {}");
}

#[test]
fn a_direct_user_call_must_declare_pure() {
    fails(
        "double(n as int) as int { return n * 2; } const N as int =
         double(2); main() {}",
        "is not declared `pure`",
    );
}

#[test]
fn pure_still_requires_the_transitive_effect_proof() {
    fails(
        "noisy() as int { print(1); return 1; } f() as int (pure) {
           return noisy(); }
        const N as int = f(); main() {}",
        "pure",
    );
}

#[test]
fn final_structs_cannot_have_mutable_or_runtime_fields() {
    fails(
        "struct Point { x as mut int; } const P as Point = Point { x =
         1 }; main() {}",
        "constant type",
    );
    fails(
        "struct Holder { values as ~List<int>; } const H as Holder =
         Holder { values~ }; main() {}",
        "constant type",
    );
    fails(
        "enum Choice { No, Yes(values as List<int>) } const C as
         Choice = Choice::No; main() {}",
        "constant type",
    );
    fails(
        "const NONE as ~List<int> = [1]; main() {}",
        "constant type",
    );
}

#[test]
fn unsupported_integer_types_and_forward_references_stay_rejected() {
    fails("const N as u128 = 1; main() {}", "unknown type `u128`");
    fails(
        "const A as int = B; const B as int = 1; main() {}",
        "declared above",
    );
}

#[test]
fn arm_bindings_do_not_escape_to_neighboring_arms() {
    fails(
        "enum Choice { No, Yes(value as int) }
         const P as Choice = Choice::No; const N as int = match P {
         Choice::Yes(value) => value, Choice::No => value, }; main()
         {}",
        "declared above",
    );
}

#[test]
fn omitted_defaults_cannot_hide_external_effects() {
    fails(
        "noisy() as int { print(1); return 1; }
        struct Point { x as int = noisy(); } const P as Point = Point
        {}; main() {}",
        "is not declared `pure`",
    );
}

#[test]
fn nested_generic_values_are_checked_recursively() {
    ok("struct Box<T> { item as T; } const B as Box<~int> = Box {
         item = 1 }; main() {}");
    fails(
        "struct Box<T> { item as T; } const B as Box<~List<int>> = Box
         { item~ }; main() {}",
        "constant type",
    );
}

#[test]
fn matching_handled_failure_payloads_binds_only_the_arm() {
    ok("enum E { Bad(code as int) } read() as E (pure) {
        return E::Bad { code = 3 }; }
        const N as int = match read() { E::Bad(code) => code, };
        main() {}");
}

#[test]
fn a_pure_call_can_use_an_unannotated_transitively_pure_body() {
    ok("inner(n as int) as int { return n + 1; }
        outer(n as int) as int (pure) { return inner(n); }
        const N as int = outer(2); main() {}");
}

#[test]
fn unselected_match_arms_still_need_pure_calls() {
    fails(
        "noisy() as int { print(1); return 0; }
        const N as int = match true { true => 1, false => noisy(), };
        main() {}",
        "is not declared `pure`",
    );
}

#[test]
fn constant_checking_defers_capacity_but_returns_expression_types() {
    let source = "main() { arena(bytes(8), \"test\") { |a|
        xs as mut MutSpan<int> = a.alloc_zeroed(2); }; }";
    let file = SourceFile::new(0, "const", source);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = lang_parser::parse(tokens, &mut sink);
    let checked = lang_check::check_artifact(&program, &mut sink);
    assert!(sink.diagnostics().is_empty(), "{:?}", sink.diagnostics());
    assert!(!checked.types.is_empty());
    lang_check::check(&program, &mut sink);
    assert!(!sink.diagnostics().is_empty());
}

#[test]
fn one_place_and_reason_get_one_number() {
    use lang_diagnostics::Span;
    use lang_trap::Reason;
    let mut sites = lang_check::SiteTable::default();
    let at = Span::new(0, 4, 9);
    let first = sites.note(at, Reason::DivisionByZero);
    let other = sites.note(at, Reason::ArithmeticOverflow);
    assert_eq!(sites.note(at, Reason::DivisionByZero), first);
    assert_ne!(first, other);
    let found = sites.index_of(at, Reason::ArithmeticOverflow);
    assert_eq!(found, Some(other));
    assert_eq!(sites.entries().len(), 2);
}

#[test]
fn division_notes_both_of_its_reasons() {
    let source = "half(n as int) as int { return n / 2; } main() {}";
    let file = SourceFile::new(0, "const", source);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = lang_parser::parse(tokens, &mut sink);
    let checked = lang_check::check_artifact(&program, &mut sink);
    let reasons: Vec<_> =
        checked.sites.entries().iter().map(|s| s.reason).collect();
    assert!(reasons.contains(&lang_trap::Reason::DivisionByZero));
    assert!(reasons.contains(&lang_trap::Reason::ArithmeticOverflow));
}

#[test]
fn const_chains_are_rejected_with_e9003() {
    let or_chain =
        "const A as ~int = 5; const B as int = A.or(0); main() {}";
    fails(or_chain, "`.or(...)` is not computed before run");
    assert!(
        codes(or_chain).contains(&"E9003"),
        "{:?}",
        codes(or_chain)
    );
    let then_chain = "const A as ~int = 5;
         const B as ~int = A.then { |v| v + 1 }; main() {}";
    fails(then_chain, "`.then` is not computed before run");
    assert!(
        codes(then_chain).contains(&"E9003"),
        "{:?}",
        codes(then_chain)
    );
}

#[test]
fn an_indirect_read_below_the_constant_is_e9007() {
    let source = "const A as int = f();
        f() as int (pure) { return A; } main() {}";
    assert_eq!(codes(source), ["E9007"], "{:?}", errors(source));
    fails(source, "`A` is not a constant declared above");
    fails(
        "const A as int = f(); const B as int = 3;
         f() as int (pure) { return B; } main() {}",
        "`B` is not a constant declared above",
    );
}

#[test]
fn a_constant_declared_above_the_call_is_known() {
    ok("const B as int = 3; const A as int = f();
        f() as int (pure) { return B; } main() {}");
}

#[test]
fn a_local_name_does_not_shadow_the_check() {
    ok("const A as int = 1; const B as int = f(2);
        f(A as int) as int (pure) { return A; } main() {}");
}

#[test]
fn an_indirect_read_through_a_nested_pure_call_is_e9007() {
    let source = "const A as int = f();
        f() as int (pure) { return g(); }
        g() as int (pure) { return A; } main() {}";
    let file = SourceFile::new(0, "const", source);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = lang_parser::parse(tokens, &mut sink);
    lang_check::check(&program, &mut sink);
    let notes: Vec<&str> = sink
        .diagnostics()
        .iter()
        .flat_map(|d| d.notes.iter().map(String::as_str))
        .collect();
    assert!(
        notes
            .iter()
            .any(|n| n.contains("`g` reads constant `A`")),
        "{notes:?}"
    );
}

#[test]
fn indirect_const_through_unannotated_helper_in_same_file_is_e9007() {
    let source = "const A as int = f(); const B as int = 3;
        f() as int (pure) { return g(); }
        g() as int { return B; } main() {}";
    assert_eq!(codes(source), ["E9007"], "{:?}", errors(source));
}

#[test]
fn indirect_const_with_later_branch_local_shadow_is_e9007() {
    let source = "const A as int = f(); const B as int = 3;
        f() as int (pure) {
            x as int = B; if false { B as int = 1; } return x;
        } main() {}";
    assert!(codes(source).contains(&"E9007"), "{:?}", errors(source));
}

#[test]
fn indirect_const_through_struct_default_in_pure_fn_is_e9007() {
    let source = "const A as int = f().x; const B as int = 3;
        struct S { x as int = B; }
        f() as S (pure) { return S {}; } main() {}";
    assert_eq!(codes(source), ["E9007"], "{:?}", errors(source));
}

#[test]
fn indirect_const_through_pure_method_is_e9007() {
    let source = "struct Box {
            v as int;
            get() as int (pure) {
                if false {
                    return LATE;
                }
                return 0;
            }
        }
        call_get(b as Box) as int (pure) { return b.get(); }
        const A as int = call_get(Box { v = 1 });
        const LATE as int = 7;
        main() {}";
    assert_eq!(codes(source), ["E9007"], "{:?}", errors(source));
}

#[test]
fn indirect_const_through_pure_requires_is_e9007() {
    let source = "ok() as ~int (pure) { return 1; }
        f() as ~int (pure, requires(LATE > 0)) { return 1; }
        const A as ~int = match true {
            true => ok(),
            false => f(),
        };
        const LATE as int = 5;
        main() {}";
    assert_eq!(codes(source), ["E9007"], "{:?}", errors(source));
}

#[test]
fn indirect_const_unrelated_same_name_method_is_allowed() {
    let source = "struct Clean {
            v as int;
            get() as int (pure) { return state.v; }
        }
        struct Other {
            v as int;
            get() as int (pure) { return LATE; }
        }
        call_get(b as Clean) as int (pure) { return b.get(); }
        const A as int = call_get(Clean { v = 1 });
        const LATE as int = 7;
        main() { o as Other = Other { v = 0 }; print(\"{A} {o.get()}\"); }";
    ok(source);
}

#[test]
fn indirect_const_through_recursive_and_generic_method_is_single_e9007() {
    let source = "struct Box<T> {
            v as T;
            ping(n as int) as int (pure) {
                if n > 0 { return state.ping(n - 1); }
                if false { return LATE; }
                return 0;
            }
        }
        call_both(b as Box<int>) as int (pure) {
            if false { return LATE; }
            return b.ping(1);
        }
        const A as int = call_both(Box { v = 1 });
        const LATE as int = 7;
        main() {}";
    assert_eq!(codes(source), ["E9007"], "{:?}", errors(source));
}
