use lang_diagnostics::{Sink, SourceFile};
use lang_lexer::Lexer;

fn errors(src: &str) -> Vec<String> {
    let mut sink = Sink::new();
    let file = SourceFile::new(0, "cost", src);
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = lang_parser::parse(tokens, &mut sink);
    lang_check::check(&program, &mut sink);
    sink.diagnostics()
        .iter()
        .map(|d| d.message.clone())
        .collect()
}

#[test]
fn a_price_set_by_a_declaration_names_it() {
    let src = "entity Box { v as int; }
        struct Point { x as int; }
        main() {
            b as Box = Box { v = 1 };
            p as Point = Point { x = 2 };
            print(\"{b.v} {p.x}\");
        }";
    let mut sink = Sink::new();
    let file = SourceFile::new(0, "cost", src);
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = lang_parser::parse(tokens, &mut sink);
    let spent = lang_check::spending(&program);
    let boxed: Vec<_> =
        spent.iter().filter(|s| s.ty.name() == "Box").collect();
    assert_eq!(boxed.len(), 2, "{spent:?}");
    for s in &boxed {
        let (kind, at) =
            s.declared.expect("цену назначило объявление");
        assert_eq!(kind, lang_tree::TypeKind::Entity);
        assert_eq!(&src[at.start as usize..at.end as usize], "Box");
    }
    assert!(spent.iter().all(|s| s.ty.name() != "Point"), "{spent:?}");
}

#[test]
fn no_alloc_allows_shared_string_read() {
    let got = errors(
        "f(s as string) as string (no_alloc) {
        return s; } main() {}",
    );
    assert!(got.is_empty(), "{got:?}");
}

#[test]
fn no_alloc_allows_live_list_iteration() {
    let got = errors(
        "f(xs as List<int>) (no_alloc) {
        for x in xs { x~; } } main() {}",
    );
    assert!(got.is_empty(), "{got:?}");
}

#[test]
fn no_alloc_allows_optional_shared_values() {
    for ty in ["~string", "~List<int>", "~E"] {
        let got = errors(&format!(
            "entity E {{ n as int; }}
            f(x as {ty}) as {ty} (no_alloc) {{ return x; }}
            main() {{}}"
        ));
        assert!(got.is_empty(), "{got:?}");
    }
}

#[test]
fn no_alloc_rejects_explicit_list_copy_and_struct_copy() {
    for src in [
        "f(m as Map<string, int>) (no_alloc) {
            m.copy()~; } main() {}",
        "f(xs as List<int>) (no_alloc) {
            xs.copy()~; } main() {}",
        "struct P { x as int; }
            f(p as P) as P (no_alloc) { return p.copy(); } main() {}",
        "struct P { x as int; }
            f(xs as List<P>) (no_alloc) {
                for x in xs.copy() {} } main() {}",
        "struct P { xs as List<int> = [1]; make() as State { State { }
         } }
            f() (no_alloc) { P()~; } main() {}",
        "f(x as string, n as int) as int (no_alloc) {
            return match x { \"{n}\" => 1, _ => 0 }; } main() {}",
    ] {
        let got = errors(src);
        assert!(got.iter().any(|e| e.contains("no_alloc")), "{got:?}");
    }
}

#[test]
fn no_alloc_allows_a_field_read_of_a_value() {
    let got = errors(
        "struct Q { x as int; }
        struct P { x as int; inner as Q; }
        f(p as P) as int (no_alloc, panic) {
            return p.x + p.inner.x; } main() {}",
    );
    assert!(got.is_empty(), "{got:?}");
}

#[test]
fn method_name_collision_does_not_invent_builtin_growth() {
    let got = errors(
        "entity Quiet { push() {} }
        entity Loud { push() { xs as List<int> = [1]; } }
        f(q as Quiet) (no_alloc) { q.push(); } main() {}",
    );
    assert!(got.is_empty(), "{got:?}");
}

#[test]
fn typed_places_use_resolved_shadowed_bindings() {
    let mut sink = Sink::new();
    let file = SourceFile::new(
        7,
        "cost",
        "main() {
        x as string = \"s\";
        if true { shadow x as int = 1; x~; }
        x~;
    }",
    );
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = lang_parser::parse(tokens, &mut sink);
    lang_check::check(&program, &mut sink);
    assert!(sink.diagnostics().is_empty(), "{:?}", sink.diagnostics());
    let spent = lang_check::spending(&program);
    assert_eq!(spent.len(), 1, "{spent:?}");
    assert_eq!(spent[0].ty, lang_check::Ty::Str);
    assert_eq!(spent[0].kind, lang_check::SpendKind::Indirection);
    assert_eq!(spent[0].size, lang_check::Size::Dynamic);
    assert_eq!(spent[0].span.file, 7);
}

#[test]
fn arena_reports_declared_capacity_and_typed_placements() {
    let mut sink = Sink::new();
    let file = SourceFile::new(
        0,
        "cost",
        "main() {
        arena(bytes(8), \"s\") { |a|
            buf as MutSpan<u16> = a.alloc_zeroed(4);
            a.copy_out(buf)~;
            0
        }~;
    }",
    );
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = lang_parser::parse(tokens, &mut sink);
    lang_check::check(&program, &mut sink);
    assert!(sink.diagnostics().is_empty(), "{:?}", sink.diagnostics());
    let spent = lang_check::spending(&program);
    assert!(spent.iter().any(|s| s.ty == lang_check::Ty::Arena
        && s.size == lang_check::Size::Fixed(8)));
    assert!(spent
        .iter()
        .any(|s| s.ty == lang_check::Ty::from_name("u16").unwrap()
            && s.size == lang_check::Size::Fixed(8)));
    assert!(spent
        .iter()
        .any(|s| s.kind == lang_check::SpendKind::Copy));
}

#[test]
fn printing_a_plain_string_allocates_nothing() {
    let src = "say() (io, no_alloc) { print(\"ok\"); }
main() { say(); }";
    let mut sink = Sink::new();
    let file = SourceFile::new(0, "cost", src);
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = lang_parser::parse(tokens, &mut sink);
    lang_check::check(&program, &mut sink);
    assert!(
        !sink.has_errors(),
        "ожидалась сборка: {:?}",
        sink.diagnostics()
    );
}

#[test]
fn reading_a_line_records_allocation() {
    let src = "main() {
    s as ~(~string) = read_line(bytes(16));
    out as string = s.then { |q| q.or(\"?\") }.or(\"?\");
    print(\"{out}\");
}";
    let mut sink = Sink::new();
    let file = SourceFile::new(0, "cost", src);
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = lang_parser::parse(tokens, &mut sink);
    lang_check::check(&program, &mut sink);
    assert!(sink.diagnostics().is_empty(), "{:?}", sink.diagnostics());
    let spent = lang_check::spending(&program);
    assert!(spent.iter().any(|s| {
        s.kind == lang_check::SpendKind::Allocation
            && s.ty == lang_check::Ty::Str
            && s.size == lang_check::Size::Dynamic
    }));
}
