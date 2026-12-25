use lang_check::{Layout, Size, Ty, tag_bytes};
use lang_diagnostics::{Sink, SourceFile};
use lang_lexer::Lexer;

fn layout(src: &str) -> Layout {
    let file = SourceFile::new(0, "type sizes", src);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = lang_parser::parse(tokens, &mut sink);
    assert!(
        sink.diagnostics().is_empty(),
        "parse: {:?}",
        sink.diagnostics()
    );
    Layout::new(&program)
}

fn size(layout: &Layout, name: &str) -> Size {
    layout.size_of(&layout.resolve(name).expect(name))
}

#[test]
fn scalars_follow_declared_widths_and_aliases() {
    let layout = layout("");
    for (name, bytes) in [
        ("byte", 1),
        ("i16", 2),
        ("u32", 4),
        ("int", 8),
        ("i128", 16),
        ("f32", 4),
        ("float", 8),
        ("bool", 1),
        ("char", 4),
        ("decimal", 20),
        ("Resource", 8),
    ] {
        assert_eq!(size(&layout, name), Size::Fixed(bytes), "{name}");
    }
    assert_eq!(layout.resolve("u128"), None);
    assert_eq!(layout.size_of(&Ty::Unit), Size::Fixed(0));
    assert_eq!(size(&layout, "~int"), Size::Fixed(9));
    assert_eq!(size(&layout, "~bool"), Size::Fixed(9));
    assert_eq!(size(&layout, "~i128"), Size::Fixed(17));
    assert_eq!(size(&layout, "~decimal"), Size::Fixed(21));
    assert_eq!(size(&layout, "~(~byte)"), Size::Fixed(10));
}

#[test]
fn aggregate_sizes_use_fields_and_generic_arguments() {
    let layout = layout(
        "struct Pair<T> { a as T; b as ~byte; }
         struct SizeEmpty {}
         struct Nested { p as Pair<int>; ok as bool; }
         enum Payload { Small(n as byte),
                        Large(a as int, b as char), SizeEmpty }
         enum Pick { Open, Closed }
         enum Only { Alone }",
    );
    assert_eq!(size(&layout, "Pair<int>"), Size::Fixed(17));
    assert_eq!(size(&layout, "Pair<byte>"), Size::Fixed(10));
    assert_eq!(size(&layout, "Pair<Pair<int>>"), Size::Fixed(26));
    assert_eq!(size(&layout, "Nested"), Size::Fixed(18));
    assert_eq!(size(&layout, "SizeEmpty"), Size::Fixed(0));
    assert_eq!(size(&layout, "Payload"), Size::Fixed(13));
    assert_eq!(size(&layout, "Pick"), Size::Fixed(1));
    assert_eq!(size(&layout, "Only"), Size::Fixed(0));
    assert_eq!(size(&layout, "Pair<byte>"), Size::Fixed(10));
    assert_eq!(size(&layout, "Pair<int>"), Size::Fixed(17));
    assert_eq!(
        layout.size_of(&Ty::Var("SizeEmpty".into())),
        Size::Unknown
    );
    assert_eq!(size(&layout, "SizeEmpty"), Size::Fixed(0));
}

#[test]
fn dynamic_contents_do_not_change_indirect_handle_sizes() {
    let layout = layout(
        "struct Text { text as string; }
         entity Node { next as ~Node; text as string; }
         cell Worker { state as string; }
         enum TextOrNumber { Text(s as string), Number(n as int) }",
    );
    for name in [
        "string",
        "~string",
        "Text",
        "TextOrNumber",
        "Span<int>",
        "MutSpan<byte>",
    ] {
        assert_eq!(size(&layout, name), Size::Dynamic, "{name}");
    }
    for name in [
        "List<string>",
        "Map<string, Text>",
        "Node",
        "Worker",
        "Cell<Worker>",
    ] {
        assert_eq!(size(&layout, name), Size::Fixed(8), "{name}");
    }
}

#[test]
fn unknown_arguments_and_recursive_layouts_are_not_one_byte() {
    let layout = layout(
        "struct Loop { next as Loop; }
         struct Grow<T> { next as Grow<List<T>>; }
         struct SizeMissing { absent as Undeclared; }
         struct Pair<T> { field as T; }
         enum Ring { Node(next as ~Ring) }
         struct Mixed { text as string; unknown as Undeclared; }",
    );
    for name in ["Loop", "Grow<int>", "SizeMissing", "Mixed", "Ring"] {
        assert_eq!(size(&layout, name), Size::Unknown, "{name}");
    }
    let variable = Ty::Var("T".into());
    assert_eq!(layout.size_of(&variable), Size::Unknown);
    let instance = Ty::Data("Pair".into(), vec![variable]);
    assert_eq!(layout.size_of(&instance), Size::Unknown);
    let opaque = Ty::Data("NoDeclaration".into(), vec![]);
    assert_eq!(layout.size_of(&opaque), Size::Unknown);
}

#[test]
fn aggregate_overflow_is_unknown_instead_of_wrapping() {
    let mut src = String::from("struct N0 { n as byte; }");
    for n in 1..=64 {
        let prev = n - 1;
        src.push_str(&format!(
            "struct N{n} {{ a as N{prev}; b as N{prev}; }}",
        ));
    }
    let layout = layout(&src);
    assert_eq!(size(&layout, "N63"), Size::Fixed(1 << 63));
    assert_eq!(size(&layout, "N64"), Size::Unknown);
}

#[test]
fn runtime_fields_share_declared_generic_resolution() {
    let layout = layout(
        "struct Packet<T> { item as T; label as string; }
         enum Message { Number(value as int), SizeEmpty }
         struct SizeMissing { value as Undeclared; }",
    );
    let packet = layout.resolve("Packet<string>").unwrap();
    assert_eq!(
        layout.field_types(&packet),
        Some(vec![
            ("item".into(), Ty::Str),
            ("label".into(), Ty::Str),
        ])
    );
    assert_eq!(
        layout.variant_types("Message", "Number"),
        Some(vec![("value".into(), Ty::from_name("int").unwrap()),])
    );
    assert_eq!(
        layout.variant_types("Message", "SizeEmpty"),
        Some(vec![])
    );
    assert_eq!(layout.variant_types("Message", "Absent"), None);
    let missing = layout.resolve("SizeMissing").unwrap();
    assert_eq!(layout.field_types(&missing), None);
}

#[test]
fn the_tag_grows_with_the_number_of_variants() {
    let widths = [(1, 0), (2, 1), (256, 1), (257, 2)];
    let widths = widths.into_iter().chain([(65_536, 2), (65_537, 4)]);
    for (count, bytes) in widths {
        assert_eq!(tag_bytes(count), bytes, "{count}");
    }
    let declared = |count: usize| {
        let names: Vec<String> =
            (1..count).map(|n| format!("V{n}")).collect();
        let names = names.join(", ");
        format!("enum E{count} {{ Data(n as int), {names} }}")
    };
    let layout = layout(&[declared(256), declared(257)].join("
"));
    assert_eq!(size(&layout, "E256"), Size::Fixed(9));
    assert_eq!(size(&layout, "E257"), Size::Fixed(10));
}
