use lang_diagnostics::{codes, Diagnostic, Sink, SourceFile};
use lang_lexer::Lexer;

fn diagnostics(src: &str) -> Vec<Diagnostic> {
    let mut sink = Sink::new();
    let file = SourceFile::new(0, "проба", src);
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = lang_parser::parse(tokens, &mut sink);
    lang_check::check(&program, &mut sink);
    sink.diagnostics().to_vec()
}

fn has_code(src: &str, code: lang_diagnostics::codes::Code) -> bool {
    diagnostics(src).iter().any(|d| d.code == code)
}

fn snippet_at<'a>(src: &'a str, d: &Diagnostic) -> &'a str {
    let span = d.primary.as_ref().expect("primary span").span;
    &src[span.start as usize..span.end as usize]
}

#[test]
fn b1_match_keeps_both_callback_effect_parameters() {
    for (flip_arms, first, second) in [
        (false, "pass", "loud"),
        (false, "loud", "pass"),
        (true, "pass", "loud"),
        (true, "loud", "pass"),
    ] {
        let match_tail = if flip_arms {
            "match choose { true => b, false => a }"
        } else {
            "match choose { true => a, false => b }"
        };
        let src = format!(
            "pick<(E1), (E2)>(
                 choose as bool,
                 a as (int) as int (E1),
                 b as (int) as int (E2),
             ) as int {{
                 return ({match_tail})(1);
             }}
             pass(x as int) as int (pure) {{ return x; }}
             loud(x as int) as int (io) {{ print(x); return x; }}
             caller() as int (pure) {{
                 return pick(true, {first}, {second});
             }}
             main() {{ print(\"{{caller()}}\"); }}"
        );
        let diags = diagnostics(&src);
        assert!(
            diags.iter().any(|d| d.code == codes::E6002
                && d.message.contains("pure")),
            "flip={flip_arms} {first},{second}: {diags:?}"
        );
    }

    let both_pure = r#"pick<(E1), (E2)>(
        choose as bool,
        a as (int) as int (E1),
        b as (int) as int (E2),
    ) as int {
        return (match choose { true => a, false => b })(1);
    }
    pass(x as int) as int (pure) { return x; }
    caller() as int (pure) { return pick(true, pass, pass); }
    main() { print("{caller()}"); }"#;
    assert!(
        diagnostics(both_pure).is_empty(),
        "{:?}",
        diagnostics(both_pure)
    );
}

#[test]
fn b2a_own_effects_sees_callbacks_and_messages_in_defaults() {
    let callback = r#"noisy() as bool (io) { print(42); return true; }
        struct S { ok as bool = (noisy)(); }
        f() as bool () { s as S = S {}; return s.ok; }
        main() { print(f()); }"#;
    let diags = diagnostics(callback);
    assert!(
        diags.iter().any(|d| d.code == codes::E6001
            && d.message.contains("io")),
        "{diags:?}"
    );

    let message = r#"cell C {
            n as int = 0;
            make() as State { State {} }
            get() as int { return state.n; }
        }
        struct S {
            ok as bool = match true {
                true => {
                    c as Cell<C> = create C();
                    c.ask().get() > 0
                },
                false => false,
            };
        }
        f() as bool (alloc) {
            s as S = S {};
            return s.ok;
        }
        main() {}"#;
    let said = diagnostics(message);
    assert!(
        said.iter().any(|d| d.code == codes::E6001
            && (d.message.contains("conc")
                || d.message.contains("wait")
                || d.message.contains("panic"))),
        "{said:?}"
    );
}

#[test]
fn b2b_deal_sees_defaults_and_create_and_local_callback() {
    let default_callback = r#"noisy() as bool (io) {
            print(42);
            return true;
        }
        struct S { ok as bool = (noisy)(); }
        cell C {
            make() as State { State {} }
            atomic go() { s as S = S {}; }
        }
        main() {}"#;
    let diags = diagnostics(default_callback);
    let hit = diags
        .iter()
        .find(|d| d.code == codes::E6007
            && d.message.contains("function value"))
        .unwrap_or_else(|| panic!("{diags:?}"));
    assert!(
        snippet_at(default_callback, hit).starts_with("S"),
        "diag at {:?}",
        snippet_at(default_callback, hit)
    );

    let default_create = r#"cell D { make() as State { State {} } }
        struct S {
            ok as bool = match true {
                true => {
                    d as Cell<D> = create D();
                    true
                },
                false => false,
            };
        }
        cell C {
            make() as State { State {} }
            atomic go() { s as S = S {}; }
        }
        main() {}"#;
    assert!(
        has_code(default_create, codes::E6007),
        "{:?}",
        diagnostics(default_create)
    );

    let local_call = r#"cell C {
            make() as State { State {} }
            atomic go(f as (int) as int (no_capture)) as int {
                return f(1);
            }
        }
        main() {}"#;
    let said = diagnostics(local_call);
    assert!(
        said.iter().any(|d| d.code == codes::E6007
            && d.message.contains("function value")),
        "{said:?}"
    );

    let pure_call = r#"pass(x as int) as int (pure) { return x; }
        cell C {
            make() as State { State {} }
            atomic go(f as (int) as int (pure, no_capture)) as int {
                return f(1);
            }
        }
        main() {}"#;
    assert!(
        diagnostics(pure_call).is_empty(),
        "{:?}",
        diagnostics(pure_call)
    );
}

#[test]
fn b3_direct_create_in_atomic_is_rejected() {
    let src = r#"cell D { make() as State { State {} } }
        cell C {
            make() as State { State {} }
            atomic go() {
                d as Cell<D> = create D();
            }
        }
        main() {}"#;
    let diags = diagnostics(src);
    assert!(
        diags.iter().any(|d| d.code == codes::E6007
            && d.message.contains("`create`")),
        "{diags:?}"
    );
}

#[test]
fn b2c_condition_purity_sees_named_helpers_and_methods_in_defaults() {
    let helper = r#"noisy() as bool (io) { print(1); return true; }
        struct S { ok as bool = noisy(); }
        check_it() as ~int (requires((S {}).ok)) { return 1; }
        main() { check_it()~; }"#;
    let diags = diagnostics(helper);
    assert!(
        diags.iter().any(|d| d.code == codes::E6002
            && d.message.contains("`requires`")),
        "{diags:?}"
    );

    let method = r#"struct H {
            n as int = 0;
            bad() as bool { print(1); return true; }
        }
        struct S { ok as bool = (H {}).bad(); }
        check_it(x as ~int) as ~int {
            return x.when { |v| (S {}).ok };
        }
        main() { check_it(1)~; }"#;
    let diags = diagnostics(method);
    assert!(
        diags.iter().any(|d| d.code == codes::E6002
            && d.message.contains("`.when`")),
        "{diags:?}"
    );
}

#[test]
fn b2d_write_analysis_sees_defaults_and_capture_copy() {
    let default_write = r#"pass(x as int) as int { return x; }
        uncertain() as int {
            f as (int) as int = pass;
            return f(1);
        }
        struct S { ok as int = uncertain(); }
        f() (pure) { s as S = S {}; }
        main() {}"#;
    let diags = diagnostics(default_write);
    assert!(
        diags.iter().any(|d| d.code == codes::E6002
            && d.message.contains("pure")),
        "{diags:?}"
    );

    let requires_write = r#"pass(x as int) as int { return x; }
        uncertain() as int {
            f as (int) as int = pass;
            return f(1);
        }
        struct S { ok as int = uncertain(); }
        f(x as int) as ~int (requires((S {}).ok > 0)) { return x; }
        main() { f(1)~; }"#;
    let diags = diagnostics(requires_write);
    assert!(
        diags.iter().any(|d| d.code == codes::E6002
            && d.message.contains("`requires`")),
        "{diags:?}"
    );

    let requires_method_write = r#"pass(x as int) as int { return x; }
        uncertain() as int {
            f as (int) as int = pass;
            return f(1);
        }
        struct H {
            n as int = 0;
            bad() as int { return uncertain(); }
        }
        struct S { ok as int = (H {}).bad(); }
        f(x as int) as ~int (requires((S {}).ok > 0)) { return x; }
        main() { f(1)~; }"#;
    let diags = diagnostics(requires_method_write);
    assert!(
        diags.iter().any(|d| d.code == codes::E6002
            && d.message.contains("`requires`")
            && d.notes.iter().any(|n| n.contains("`write`"))),
        "{diags:?}"
    );

    let shadow_local_ok = r#"pass(x as int) as int { return x; }
        uncertain() as int {
            f as (int) as int = pass;
            return f(1);
        }
        struct S { ok as int = uncertain(); }
        quiet() as int (pure) { return 1; }
        f() as int (pure) {
            S as () as int (pure) = quiet;
            return S();
        }
        main() { print("{f()}"); }"#;
    assert!(
        diagnostics(shadow_local_ok).is_empty(),
        "{:?}",
        diagnostics(shadow_local_ok)
    );

    let capture_copy = r#"pass(x as int) as int { return x; }
        uncertain() as int {
            f as (int) as int = pass;
            return f(1);
        }
        struct S {
            n as int = 0;
            copy() as S {
                v as int = uncertain();
                return S { n = state.n + v - v };
            }
        }
        f(s as S) as (() as int) (idempotent) {
            return capture(s.copy()) () as int { return 1; };
        }
        main() {}"#;
    let diags = diagnostics(capture_copy);
    assert!(
        diags.iter().any(|d| d.code == codes::E6002
            && d.message.contains("idempotent")
            && d.notes.iter().any(|n| n.contains("`write`"))),
        "{diags:?}"
    );
}

#[test]
fn b4_wider_effect_with_narrowing_contract_stays_consistent() {
    let allowed = r#"f() (no_alloc, ffi) { print(1); }
        g() (stateless, io) { print(1); }
        main() { f(); g(); }"#;
    assert!(
        diagnostics(allowed).is_empty(),
        "{:?}",
        diagnostics(allowed)
    );

    let alloc_forbidden = r#"f() (no_alloc, ffi) {
            xs as List<int> = [1];
        }
        main() {}"#;
    let diags = diagnostics(alloc_forbidden);
    assert!(
        diags.iter().any(|d| d.code == codes::E6002
            && d.message.contains("no_alloc")),
        "{diags:?}"
    );
    assert!(
        !diags.iter().any(|d| d.code == codes::E6014),
        "{diags:?}"
    );

    let stateless_forbidden = r#"f() (stateless, io) { print(1); }
        main() { f(); }"#;
    assert!(
        diagnostics(stateless_forbidden).is_empty(),
        "{:?}",
        diagnostics(stateless_forbidden)
    );
}

#[test]
fn b5_common_function_type_keeps_write() {
    let src = r#"struct Node { n as mut int; }
        try_edit<(E)>(
            node as mut Node,
            edit as (MutRef<Node>) as int (E),
        ) as int (E) {
            view as MutRef<Node> = node.mut_ref();
            return edit(view);
        }
        empty(n as MutRef<Node>) as int () { return 1; }
        pass(n as MutRef<Node>) as int (pure) { return 1; }
        outer<(E)>(
            cb as (MutRef<Node>) as int (E),
            flag as bool,
        ) as int (E) {
            a as mut Node = Node { n = 1 };
            return try_edit(
                a,
                match flag {
                    true => empty,
                    false => cb,
                },
            );
        }
        bad() (pure) { outer(pass, true)~; }
        main() {}"#;
    let diags = diagnostics(src);
    assert!(
        diags.iter().any(|d| d.code == codes::E6002
            && d.message.contains("pure")
            && d.notes.iter().any(|n| n.contains("`write`"))),
        "{diags:?}"
    );
}

#[test]
fn b7_assert_adds_panic_to_effects() {
    let explicit_empty = r#"f() () { assert true; }
        main() {}"#;
    let diags = diagnostics(explicit_empty);
    assert!(
        diags.iter().any(|d| d.code == codes::E6001
            && d.message.contains("panic")),
        "{diags:?}"
    );

    let io_without_panic = r#"f() (io) { assert 1 == 1; }
        main() {}"#;
    let diags = diagnostics(io_without_panic);
    assert!(
        diags.iter().any(|d| d.code == codes::E6001
            && d.message.contains("panic")),
        "{diags:?}"
    );

    let io_panic = r#"f() (io, panic) { assert 1 == 1; }
        main() {}"#;
    assert!(
        diagnostics(io_panic).is_empty(),
        "{:?}",
        diagnostics(io_panic)
    );
    let pure_panic = r#"f() (pure) { assert true; }
        main() {}"#;
    assert!(
        diagnostics(pure_panic).is_empty(),
        "{:?}",
        diagnostics(pure_panic)
    );
}
