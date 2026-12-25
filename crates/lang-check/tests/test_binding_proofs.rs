use lang_diagnostics::{Sink, SourceFile};
use lang_lexer::Lexer;

fn errors(src: &str) -> Vec<String> {
    let file = SourceFile::new(0, "binding proofs", src);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = lang_parser::parse(tokens, &mut sink);
    assert!(
        sink.diagnostics().is_empty(),
        "parse: {:?}",
        sink.diagnostics()
    );
    lang_check::check(&program, &mut sink);
    sink.diagnostics()
        .iter()
        .map(|d| d.message.clone())
        .collect()
}

fn ok(src: &str) {
    assert_eq!(errors(src), Vec::<String>::new());
}
fn refused(src: &str, needle: &str) {
    let found = errors(src);
    assert!(
        found.iter().any(|e| e.contains(needle)),
        "expected {needle}, got {found:?}"
    );
}

#[test]
fn nested_invariant_cannot_capture_shadow_of_root_binding() {
    refused(
        "scenario s { n as int = 1;
            if true { shadow n as int = 2; invariant n == 2; }
        }",
        "outlives the name `n`",
    );
}

#[test]
fn later_root_declaration_does_not_extend_nested_binding_lifetime() {
    refused(
        "scenario s {
            if true { n as int = 2; invariant n == 2; }
            n as int = 1;
        }",
        "outlives the name `n`",
    );
}

#[test]
fn invariant_match_can_bind_a_temporary_for_its_own_evaluation() {
    ok("public enum Box { Full(n as int) }
        scenario s { box as Box = Box::Full { n = 7 };
            invariant match box {
                Box::Full(n) => n == 7
            }; assert true;
        }");
}

#[test]
fn nested_invariant_can_use_enum_symbols() {
    ok("public enum E { X } scenario s { reason as E = E::X;
            if true { invariant reason == E::X; }
        }");
}

#[test]
fn nested_arena_invariant_cannot_capture_local_binding() {
    refused(
        "scenario s {
            x as int = arena(bytes(16), \"test\") {
                |a| n as int = 1; invariant n == 1; 1
            };
        }",
        "outlives the name `n`",
    );
}

#[test]
fn invariant_in_test_arena_is_rejected() {
    refused(
        "test t {
            x as int = arena(bytes(16), \"test\") {
                |a| invariant true; 1
            };
        }",
        "only appears in a scenario",
    );
}

#[test]
fn function_cannot_register_a_callee_local_invariant() {
    refused(
        "public f() { n as int = 1; invariant n == 1; }
        scenario s { f(); assert true; }",
        "only appears in a scenario",
    );
}

#[test]
fn invariant_in_function_arena_is_rejected() {
    refused(
        "public f() as int {
            return arena(bytes(16), \"test\") {
                |a| invariant true; 1
            };
        } scenario s { n as int = f(); assert true; }",
        "only appears in a scenario",
    );
}

#[test]
fn nested_invariant_can_capture_global_constant() {
    ok("public const PROOF_BASELINE as int = 1;
        scenario s { if true { invariant PROOF_BASELINE == 1; } }");
}

#[test]
fn local_assert_is_allowed() {
    ok("scenario s { if true { n as int = 1; assert n == 1; } }");
}
#[test]
fn invariant_pattern_cannot_capture_a_short_lived_binding() {
    refused(
        "scenario s {
            if true {
                n as int = 1;
                invariant match 1 { n => true, _ => false };
            }
            assert true;
        }",
        "outlives the name `n`",
    );
}

#[test]
fn invariant_closure_capture_cannot_capture_short_lived_binding() {
    refused(
        "scenario s {
            if true {
                x as int = 1;
                invariant (capture(x) () as int { x })() == 1;
            }
            assert true;
        }",
        "outlives the name `x`",
    );
}

#[test]
fn invariant_closure_capture_of_root_binding_is_allowed() {
    ok("scenario s {
            x as int = 1;
            if true {
                invariant (capture(x) () as int { x })() == 1;
            }
            assert true;
        }");
}

#[test]
fn invariant_closure_capture_of_global_const_and_temp_is_allowed() {
    ok("public const BASE as int = 7;
        public enum Box { Full(n as int) }
        scenario s {
            box as Box = Box::Full { n = 3 };
            if true {
                invariant (capture(BASE) () as int { BASE })() == 7;
                invariant match box {
                    Box::Full(n) =>
                        (capture(n) () as int { n })() == 3,
                };
            }
            assert true;
        }");
}
