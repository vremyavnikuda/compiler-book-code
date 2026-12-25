use lang_diagnostics::{Sink, SourceFile};
use lang_lexer::Lexer;

fn errors(src: &str) -> Vec<String> {
    let mut sink = Sink::new();
    let file = SourceFile::new(0, "capacity", src);
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = lang_parser::parse(tokens, &mut sink);
    lang_check::check(&program, &mut sink);
    sink.diagnostics()
        .iter()
        .map(|d| d.message.clone())
        .collect()
}

#[test]
fn known_zeroed_and_placements_exceed_capacity() {
    for body in [
        "x as MutSpan<int> = a.alloc_zeroed(2);",
        "a.alloc(1)~; a.alloc(2)~;",
    ] {
        let src = format!(
            "main() {{
            arena(bytes(8), \"s\") {{
                |a| {body} 0
            }}~;
        }}"
        );
        let got = errors(&src);
        assert!(
            got.iter().any(|e| e.contains("arena capacity")),
            "{got:?}"
        );
    }
}

#[test]
fn branches_are_not_summed_and_unknown_counts_are_runtime_work() {
    let got = errors(
        "f(flag as bool, count as int) {
        arena(bytes(8), \"s\") { |a|
            if flag { a.alloc(1)~; }
            else { a.alloc(2)~; }
            0
        }~;
        arena(bytes(8), \"s\") { |a|
            x as MutSpan<int> = a.alloc_zeroed(count);
            0
        }~;
    } main() {}",
    );
    assert!(got.is_empty(), "{got:?}");
}

#[test]
fn declared_alloc_width_controls_static_size() {
    let got = errors(
        "main() {
        arena(bytes(1), \"s\") { |a|
            x as Span<u8> = a.alloc(255);
            0
        }~;
    }",
    );
    assert!(got.is_empty(), "{got:?}");
}

#[test]
fn nested_arena_same_spelling_does_not_charge_outer_capacity() {
    let got = errors(
        "main() {
        arena(bytes(1), \"s\") { |a|
            arena(bytes(8), \"s\") { |a|
                a.alloc(1)~;
                0
            }~;
            0
        }~;
    }",
    );
    assert!(got.is_empty(), "{got:?}");
}
#[test]
fn unknown_generic_slot_size_is_rejected_without_fake_default() {
    let got = errors(
        "f<T>(v as T, cap as Resource) {
        arena(cap, \"s\") { |a|
            a.alloc(v)~; 0
        }~;
    } main() {}",
    );
    assert!(
        got.iter().any(|e| e.contains("is not proven")),
        "{got:?}"
    );
}

#[test]
fn a_dynamic_optional_keeps_room_for_its_tag() {
    for (cap, refused) in [(0, true), (1, false)] {
        let got = errors(&format!(
            "main() {{
            arena(bytes({cap}), \"s\") {{ |a|
                e_from as List<string> = []; e as ~string =
                e_from.first();
                a.alloc(e)~;
                0
            }}~;
        }}"
        ));
        assert_eq!(
            got.iter().any(|e| e.contains("at least 1 bytes")),
            refused,
            "{cap}: {got:?}"
        );
    }
}

#[test]
fn a_conditional_placement_is_not_in_the_lower_bound() {
    let got = errors(
        "main() {
        none as List<int> = [];
        opt as ~int = none.first();
        arena(bytes(8), \"s\") { |a|
            x as ~int = opt.then { |_v|
                s as MutSpan<u8> = a.alloc_zeroed(16);
                0
            };
            xs as List<int> = [1];
            z as u8 = 0;
            n as int = xs.count[v](
                a.alloc(z).get(0).or(0) > 0);
            0
        }~;
    }",
    );
    assert!(got.is_empty(), "{got:?}");
}

#[test]
fn an_exit_from_nested_arena_stops_the_capacity_proof() {
    let got = errors(
        "main() {
        arena(bytes(0), \"s\") { |a|
            arena(bytes(0), \"s\") { |b| return; };
            a.alloc(1)~;
        };
    }",
    );
    assert!(got.is_empty(), "{got:?}");
}

#[test]
fn a_return_inside_loop_or_or_return_stops_the_capacity_proof() {
    let got = errors(
        "f(opt as ~bool) as ~int {
        arena(bytes(8), \"s\") { |a|
            while true {
                return 0;
            }
            buf as MutSpan<u8> = a.alloc_zeroed(5000);
            buf.len
        };
        arena(bytes(8), \"s\") { |a|
            for x in [1, 2] {
                return x;
            }
            buf as MutSpan<u8> = a.alloc_zeroed(5000);
            buf.len
        };
        arena(bytes(8), \"s\") { |a|
            if opt.or_return() {
                b1 as MutSpan<u8> = a.alloc_zeroed(5000);
                print(\"{b1.len}\");
            } else {
                b2 as MutSpan<u8> = a.alloc_zeroed(5000);
                print(\"{b2.len}\");
            }
            0
        }~;
        0
    } main() {}",
    );
    assert!(got.is_empty(), "{got:?}");
}

#[test]
fn break_inside_loop_still_counts_placement_after_loop() {
    let got = errors(
        "main() {
        arena(bytes(8), \"s\") { |a|
            while true {
                break;
            }
            buf as MutSpan<u8> = a.alloc_zeroed(16);
            buf.len
        }~;
    }",
    );
    assert!(
        got.iter().any(|e| e.contains("arena capacity")),
        "{got:?}"
    );
}
