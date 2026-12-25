use lang_diagnostics::{Sink, SourceFile};
use lang_interp::{run, Escape, Fault};
use lang_lexer::Lexer;

fn execute(source: &str) -> Result<Vec<String>, Escape> {
    let file = SourceFile::new(0, "arena-sizes", source);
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
fn a_semicolon_takes_the_answer_away_from_the_arena() {
    assert_eq!(
        execute(
            "side() as int (io) { print(9); return 2; }
             main() {
                 print(arena(bytes(8), \"tail\") { |a| side(); });
             }"
        )
        .unwrap(),
        ["9", ""]
    );
}

#[test]
fn zeroed_slots_charge_the_declared_width() {
    let source = "capacity() as Resource { return bytes(8); }
        main() {
            arena(capacity(), \"zeroed\") { |a|
                values as MutSpan<int> = a.alloc_zeroed(2);
            };
        }";
    assert_eq!(
        execute(source),
        Err(Escape::Fault(Fault::ArenaExhausted))
    );
}

#[test]
fn zeroed_floats_and_decimals_keep_their_types() {
    assert_eq!(
        execute(
            "main() {
                arena(bytes(28), \"typed\") { |a|
                    floats as mut MutSpan<f32> = a.alloc_zeroed(2);
                    decimals as MutSpan<decimal> = a.alloc_zeroed(1);
                    floats.set(0, 1.0);
                    floats.get(0).then { |x| print(x + 0.5); };
                    decimals.get(0).then { |x| print(x + 1.5d); };
                };
            }"
        )
        .unwrap(),
        ["1.5", "1.50"]
    );
}

#[test]
fn allocating_a_literal_uses_its_contextual_width() {
    assert_eq!(
        execute(
            "main() {
                arena(bytes(1), \"byte\") { |a|
                    value as Span<u8> = a.alloc(255);
                    value.get(0).then { |x| print(x); };
                };
            }"
        )
        .unwrap(),
        ["255"]
    );
}

#[test]
fn aggregate_slots_follow_the_declared_layout() {
    assert_eq!(
        execute(
            "struct Pair { first as i32; second as i32; }
            capacity() as Resource { return bytes(7); }
            main() {
                arena(capacity(), \"pair\") { |a|
                    value as Span<Pair> =
                        a.alloc(Pair { first = 1, second = 2 });
                };
            }"
        ),
        Err(Escape::Fault(Fault::ArenaExhausted))
    );
}

#[test]
fn optional_empty_slots_still_charge_the_payload_width() {
    assert_eq!(
        execute(
            "capacity() as Resource { return bytes(8); }
            main() {
                arena(capacity(), \"optional\") { |a|
                    value as Span<~int> = a.alloc((0).when { |k| k > 0
                    });
                };
            }"
        ),
        Err(Escape::Fault(Fault::ArenaExhausted))
    );
}

#[test]
fn every_numeric_zero_uses_its_declared_byte_count() {
    for (ty, bytes) in [
        ("i8", 1),
        ("u8", 1),
        ("i16", 2),
        ("u16", 2),
        ("i32", 4),
        ("u32", 4),
        ("i64", 8),
        ("u64", 8),
        ("i128", 16),
        ("f32", 4),
        ("f64", 8),
        ("decimal", 20),
        ("Resource", 8),
    ] {
        let source = format!(
            "capacity() as Resource {{ return bytes({bytes}); }}
            main() {{
                byte as u8 = 0;
                arena(capacity(), \"numeric\") {{ |a|
                    zero as MutSpan<{ty}> = a.alloc_zeroed(1);
                    extra as Span<u8> = a.alloc(byte);
                }};
            }}"
        );
        assert_eq!(
            execute(&source),
            Err(Escape::Fault(Fault::ArenaExhausted)),
            "{ty} consumes {bytes} bytes"
        );
    }
}

#[test]
fn enum_slots_charge_the_largest_declared_payload() {
    assert_eq!(
        execute(
            "enum Message { Empty, Full(value as i128) }
            capacity() as Resource { return bytes(15); }
            main() {
                arena(capacity(), \"enum\") { |a|
                    value as Span<Message> = a.alloc(Message::Empty);
                };
            }"
        ),
        Err(Escape::Fault(Fault::ArenaExhausted))
    );
}

#[test]
fn a_string_field_does_not_cross_into_the_arena() {
    let source =
        "struct Text { content as string; byte as u8; }
        main() {
            arena(bytes(3), \"text\") { |a|
                value as Span<Text> = a.alloc(Text {
                    content = \"abc\", byte = 0
                });
            };
        }";
    let file = SourceFile::new(0, "arena-sizes", source);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = lang_parser::parse(tokens, &mut sink);
    lang_check::check(&program, &mut sink);
    assert!(
        sink.diagnostics()
            .iter()
            .any(|d| d.code == lang_diagnostics::codes::E5010),
        "{:?}",
        sink.diagnostics()
    );
}

#[test]
fn argument_and_result_contexts_supply_zeroed_element_types() {
    assert_eq!(
        execute(
            "fill(a as Arena) as MutSpan<decimal> {
                return a.alloc_zeroed(1);
            }
            read(values as MutSpan<f32>) {
                values.get(0).then { |x| print(x + 0.5); };
            }
            main() {
                arena(bytes(24), \"context\") { |a|
                    read(a.alloc_zeroed(1));
                    values as MutSpan<decimal> = fill(a);
                    values.get(0).then { |x| print(x + 1.5d); };
                };
            }"
        )
        .unwrap(),
        ["0.5", "1.50"]
    );
}

fn execute_unchecked(source: &str) -> Result<Vec<String>, Escape> {
    let file = SourceFile::new(0, "unchecked-arena", source);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = lang_parser::parse(tokens, &mut sink);
    assert!(!sink.has_errors(), "{:?}", sink.diagnostics());
    let mut lines = Vec::new();
    run(&program, &mut lines)?;
    Ok(lines)
}

#[test]
fn dynamic_slot_growth_consumes_only_the_size_delta() {
    assert_eq!(
        execute_unchecked(
            "main() {
                arena(bytes(5), \"growth\") { |a|
                    value as mut MutSpan<string> = a.alloc(\"abc\");
                    value.set(0, \"abcdef\");
                };
            }"
        ),
        Err(Escape::Fault(Fault::ArenaExhausted))
    );
}

#[test]
fn shrinking_a_dynamic_slot_returns_the_size_difference() {
    assert_eq!(
        execute_unchecked(
            "main() {
                arena(bytes(6), \"shrink\") { |a|
                    value as mut MutSpan<string> =
                        a.alloc(\"abcdef\");
                    value.set(0, \"a\");
                    extra as Span<string> = a.alloc(\"12345\");
                    print(extra.len);
                };
            }"
        )
        .unwrap(),
        ["1"]
    );
}

#[test]
fn unresolved_generic_slot_sizes_are_named_faults() {
    assert_eq!(
        execute_unchecked(
            "fill<T>(a as Arena) as MutSpan<T> {
                return a.alloc_zeroed(1);
            }
            main() {
                arena(bytes(16), \"generic\") { |a|
                    value as MutSpan<int> = fill(a);
                };
            }"
        ),
        Err(Escape::Fault(Fault::ArenaSizeUnknown))
    );
}

#[test]
fn counts_beyond_the_host_address_domain_are_named_faults() {
    assert_eq!(
        execute_unchecked(
            "main() {
                arena(bytes(16), \"huge\") { |a|
                    value as MutSpan<int> = a.alloc_zeroed(
                        170141183460469231731687303715884105727);
                };
            }"
        ),
        Err(Escape::Fault(Fault::ArenaExhausted))
    );
}

#[test]
fn zeroed_resource_uses_the_declared_eight_byte_cost() {
    assert_eq!(
        execute(
            "main() {
                arena(bytes(8), \"resource\") { |a|
                    values as MutSpan<Resource> = a.alloc_zeroed(1);
                    values.get(0).then { |value| print(value); };
                };
            }"
        )
        .unwrap(),
        ["bytes(0)"]
    );
}
