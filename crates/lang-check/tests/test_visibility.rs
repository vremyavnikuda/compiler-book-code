use lang_diagnostics::{Code, Sink, SourceFile, codes};
use lang_lexer::Lexer;
use lang_tree::Program;

fn check(module: &str, entry: &str) -> Vec<(Code, u32)> {
    let mut sink = Sink::new();
    let mut program = Program::default();
    for (id, source) in [(1, module), (0, entry)] {
        let file = SourceFile::new(id, "visibility", source);
        let tokens = Lexer::new(&file, &mut sink).tokenize();
        let mut part = lang_parser::parse(tokens, &mut sink);
        program.functions.append(&mut part.functions);
        program.types.append(&mut part.types);
        program.enums.append(&mut part.enums);
        program.consts.append(&mut part.consts);
        program.tests.append(&mut part.tests);
    }
    assert!(!sink.has_errors(), "{:?}", sink.diagnostics());
    program.imported_files.push(1);
    lang_check::check(&program, &mut sink);
    sink.diagnostics()
        .iter()
        .map(|d| (d.code, d.span().map_or(u32::MAX, |at| at.file)))
        .collect()
}

#[test]
fn imported_top_level_declarations_need_visibility() {
    let module = "f() {} struct S {} entity B {} cell C {}
                  enum E { A } const K as int = 1;";
    let said = check(module, "main() {}");
    assert_eq!(
        said.iter().filter(|s| **s == (codes::E8014, 1)).count(),
        6
    );
}

#[test]
fn tests_are_inside_and_scenarios_are_outside() {
    let module = "private f() as int { return 1; }
                  test inside { assert f() == 1; }
                  scenario outside { assert f() == 1; }";
    assert_eq!(check(module, "main() {}"), [(codes::E8003, 1)]);
}

#[test]
fn a_cross_module_contract_is_checked_on_the_signature() {
    let entry = "total() as int (pure) { return area(); } main() {}";
    assert_eq!(
        check("public area() as int (pure) { return 1; }", entry),
        []
    );
    assert_eq!(
        check("public area() as int { return 1; }", entry),
        [(codes::E6005, 0)]
    );
    assert_eq!(
        check(
            "public area() as int (pure) { print(1); return 1; }",
            entry
        ),
        [(codes::E6002, 1)]
    );
}

#[test]
fn private_names_are_unavailable_in_another_file() {
    let module = "private hidden() as int { return 1; }
                  private const LIMIT as int = 2;
                  private struct S { n as int; }
                  private enum E { X }";
    for entry in [
        "main() { print(hidden()); }",
        "main() { print(LIMIT); }",
        "main() { s as S = S { n = 1 }; }",
        "main() { e as E = E::X; }",
        "guard() as ~int (requires(hidden() == 1)) { return 1; }
         main() {}",
    ] {
        let said = check(module, entry);
        assert!(
            said.contains(&(codes::E8003, 0)),
            "{entry}: {said:?}"
        );
    }
}

#[test]
fn private_fields_and_methods_are_unavailable_in_another_file() {
    let module = "public struct S {
                      public shown as int = 1;
                      private hidden as mut int = 2;
                      private value() as int { return state.hidden; }
                  }
                  public fresh() as S { return S {}; }";
    for entry in [
        "main() { s as S = fresh(); print(s.hidden); }",
        "main() { s as ~S = fresh(); print(s?.hidden.or(0)); }",
        "main() { s as mut S = fresh(); s.hidden = 3; }",
        "main() { s as S = S { hidden = 3 }; }",
        "main() { s as S = fresh(); print(s.value()); }",
        "main() { s as S = fresh();
                  print(match s { S { hidden, .. } => hidden }); }",
    ] {
        let said = check(module, entry);
        assert!(
            said.contains(&(codes::E8003, 0)),
            "{entry}: {said:?}"
        );
    }
    assert_eq!(
        check(module, "main() { s as S = S {}; print(s.shown); }"),
        []
    );
    assert!(
        check(
            "public struct R { hidden as int; }",
            "main() { r as R = R {}; }"
        )
        .contains(&(codes::E8003, 0))
    );
}

#[test]
fn private_cell_make_and_handlers_are_unavailable() {
    let module = "public cell C {
                      n as mut int = 0;
                      public make() as State { State {} }
                      private tick() {}
                      private read() as int { return state.n; }
                  }";
    for entry in [
        "main() { c as Cell<C> = create C(); c.post().tick(); }",
        "main() { c as Cell<C> = create C(); print(c.ask().read()); }",
        "cell Sender { make() as State { State {} }
            atomic send(to as Addr<C>) {
                emit to.tick();
            } } main() {}",
    ] {
        let said = check(module, entry);
        assert!(
            said.contains(&(codes::E8003, 0)),
            "{entry}: {said:?}"
        );
    }
    let private = module.replace("public make", "private make");
    assert_eq!(
        check(&private, "main() { c as Cell<C> = create C(); }"),
        [(codes::E8003, 0)]
    );
}

#[test]
fn public_signatures_check_private_types_under_every_wrapper() {
    for ty in [
        "P",
        "List<P>",
        "Map<int, List<~P>>",
        "~P",
        "~(~P)",
        "Ref<P>",
        "MutRef<P>",
        "std::Ref<P>",
        "std::MutRef<P>",
        "*P",
        "*mut P",
        "Span<P>",
        "MutSpan<P>",
        "Cell<C>",
        "Addr<C>",
        "std::cell::Addr<C>",
    ] {
        let module = format!(
            "private struct P {{ n as int; }} private cell C {{}}
             public expose(x as {ty}) {{}}"
        );
        assert!(
            check(&module, "main() {}").contains(&(codes::E8009, 1)),
            "{ty}"
        );
    }
    assert_eq!(
        check(
            "private struct P { n as int; }
         public struct S { private data as P; private read(p as P) {}
         }",
            "main() {}"
        ),
        []
    );
}

#[test]
fn public_const_enum_and_members_cannot_leak_private_types() {
    let module = "private struct P { n as int; }
                  public const PZERO as P = P { n = 0 };
                  public enum E { Payload(p as P) }
                  public struct S { public data as P; }
                  public entity R {
                      public make(p as P) as State { State {} }
                      public get(p as P) {}
                  }";
    let said = check(module, "main() {}");
    assert_eq!(
        said.iter().filter(|s| **s == (codes::E8009, 1)).count(),
        5,
        "{said:?}"
    );
}

#[test]
fn same_file_keeps_inference_and_foreign_code_needs_declarations() {
    let module = "public silent() {} public pure_call() (pure) {}
                  public io_call() (io) {} public alloc_call() (alloc)
                  {}";
    assert_eq!(check(module, "main() { silent(); }"), []);
    assert_eq!(
        check(module, "f() (io, panic) { pure_call(); } main() {}"),
        []
    );
    assert_eq!(
        check(module, "f() (io) { pure_call(); } main() {}"),
        [(codes::E6001, 0)]
    );
    assert_eq!(
        check(module, "f() (no_alloc) { pure_call(); } main() {}"),
        []
    );
    for (source, code) in [
        ("f() (io) { silent(); }", codes::E6005),
        ("f() (no_alloc) { silent(); }", codes::E6005),
        ("f() (pure) { io_call(); }", codes::E6002),
        ("f() (no_alloc) { alloc_call(); }", codes::E6002),
        ("f() (alloc) { io_call(); }", codes::E6001),
        ("f() (alloc) { pure_call(); }", codes::E6001),
        (
            "local() { silent(); } f() (pure) { local(); }",
            codes::E6005,
        ),
    ] {
        let entry = format!("{source} main() {{}}");
        assert_eq!(check(module, &entry), [(code, 0)], "{entry}");
    }
    assert_eq!(
        check("", "local() {} f() (pure) { local(); } main() {}"),
        []
    );
}

#[test]
fn conditions_deals_and_writes_use_foreign_signatures() {
    assert_eq!(
        check(
            "public pred() as bool { return true; }",
            "f() as ~int (requires(pred())) { return 1; } main() {}"
        ),
        [(codes::E6005, 0)]
    );
    assert_eq!(
        check(
            "public pred() as bool (pure) { return true; }",
            "f() as ~int (requires(pred())) { return 1; } main() {}"
        ),
        []
    );
    let when = "f(v as ~int) as ~int {
        return v.when { |_n| pred() };
    } main() {}";
    assert_eq!(
        check("public pred() as bool { return true; }", when),
        [(codes::E6005, 0)]
    );
    assert_eq!(
        check("public pred() as bool (pure) { return true; }", when),
        []
    );
    let deal = "cell C { make() as State { State {} }
                         atomic turn() { other(); } } main() {}";
    assert_eq!(check("public other() {}", deal), [(codes::E6007, 0)]);
    assert_eq!(
        check("public other() (ffi) {}", deal),
        [(codes::E6007, 0)]
    );
    assert_eq!(check("public other() (pure) {}", deal), []);
    assert_eq!(
        check(
            "public struct Box { n as mut int; }
         public maybe_write(r as MutRef<Box>) (pure) {}",
            "f(r as MutRef<Box>) (pure) { maybe_write(r); } main() {}"
        ),
        [(codes::E6002, 0)]
    );
}

#[test]
fn public_make_and_methods_are_checked_at_the_boundary() {
    let module = "public struct S {
        public make() as State (pure) { State {} }
        public value() as int (pure) { return 1; }
    }";
    let entry = "f() as int (pure) {
        s as S = S();
        return s.value();
    } main() {}";
    assert_eq!(check(module, entry), []);
    let silent =
        module.replace("value() as int (pure)", "value() as int");
    assert_eq!(check(&silent, entry), [(codes::E6005, 0)]);
    let silent =
        module.replace("make() as State (pure)", "make() as State");
    assert_eq!(check(&silent, entry), [(codes::E6005, 0)]);
    let mutate = "f(s as mut E) (pure) {
        s.touch();
    } main() {}";
    let entity = "public entity E { public touch() mut (pure) {} }";
    assert_eq!(check(entity, mutate), [(codes::E6002, 0)]);
}

#[test]
fn name_collisions_are_local_to_one_file() {
    assert_eq!(
        check("public const F as int = 1;", "struct F {} main() {}"),
        []
    );
    assert_eq!(
        check("", "const F as int = 1; struct F {} main() {}"),
        [(codes::E3002, 0)]
    );
}

#[test]
fn canonical_reserved_state_names_are_rejected_with_e3006() {
    let mut sink = Sink::new();
    let mut program = Program::default();
    for (id, source) in [
        (1, "public f() {} public struct S {}"),
        (0, "main() {}"),
    ] {
        let file = SourceFile::new(id, "visibility", source);
        let tokens = Lexer::new(&file, &mut sink).tokenize();
        let mut part = lang_parser::parse(tokens, &mut sink);
        if id == 1 {
            part.functions[0].name = "a::state".into();
            part.types[0].name = "a::State".into();
        }
        program.functions.append(&mut part.functions);
        program.types.append(&mut part.types);
    }
    program.imported_files.push(1);
    lang_check::check(&program, &mut sink);
    let said: Vec<_> = sink
        .diagnostics()
        .iter()
        .map(|d| (d.code, d.span().map_or(u32::MAX, |at| at.file)))
        .collect();
    assert_eq!(said, [(codes::E3006, 1), (codes::E3006, 1)]);
}

#[test]
fn a_nondeterministic_primitive_crosses_the_boundary() {
    let module = "public next_one() as u64 (nondet) {
                      return pool_next_id();
                  }";
    assert_eq!(check(module, "main() {}"), []);
    assert_eq!(
        check(
            module,
            "f() as u64 (stateless) { return next_one(); } main() {}"
        ),
        [(codes::E6002, 0)]
    );
    assert_eq!(
        check(
            "public next_one() as u64 (alloc) {
                 return pool_next_id();
             }",
            "main() {}",
        ),
        [(codes::E6001, 1)]
    );
    assert_eq!(
        check(
            "public next_one() as u64 (alloc, nondet) {
                 return pool_next_id();
             }",
            "main() {}",
        ),
        []
    );
}

#[test]
fn a_deal_cannot_call_a_nondeterministic_primitive() {
    let direct = "cell C { n as mut u64 = 0;
                  make() as State { State { n = 0 } }
                  atomic turn() mut {
                      state.n = pool_next_id();
                  } }
                  main() {}";
    assert_eq!(check("", direct), [(codes::E6007, 0)]);
    let helper = "jump() as u64 { return pool_next_id(); }
                  cell C { n as mut u64 = 0;
                  make() as State { State { n = 0 } }
                  atomic turn() mut { state.n = jump(); } }
                  main() {}";
    assert_eq!(check("", helper), [(codes::E6007, 0)]);
    let module = "public next_one() as u64 (alloc, nondet) {
                      return pool_next_id();
                  }";
    let deal = "cell C { n as mut u64 = 0;
                 make() as State { State { n = 0 } }
                 atomic turn() mut { state.n = next_one(); } }
                 main() {}";
    assert_eq!(check(module, deal), [(codes::E6007, 0)]);
    let defaulted = "struct S { id as u64 = pool_next_id(); }
                     cell C { n as mut u64 = 0;
                     make() as State { State { n = 0 } }
                     atomic turn() mut {
                         s as S = S {};
                         state.n = s.id;
                     } }
                     main() {}";
    assert_eq!(check("", defaulted), [(codes::E6007, 0)]);
}

#[test]
fn capturing_private_const_in_scenario_is_e8003() {
    let src = "private const SECRET as int = 9;
               scenario s {
                   f as () as int = capture(SECRET) () as int {
                       SECRET
                   };
                   assert f() == 9;
               }
               main() {}";
    assert_eq!(check("", src), [(codes::E8003, 0)]);
}

#[test]
fn capturing_public_const_or_local_in_scenario_is_allowed() {
    let src = "public const OPEN as int = 9;
               scenario s {
                   local as int = 1;
                   f as () as int =
                       capture(OPEN, local) () as int {
                           OPEN + local
                       };
                   assert f() == 10;
               }
               main() {}";
    assert_eq!(check("", src), []);
}

#[test]
fn capturing_local_shadowing_private_fn_in_scenario_is_allowed() {
    let src = "private helper() as int { return 9; }
               scenario s {
                   helper as int = 1;
                   f as () as int =
                       capture(helper) () as int { helper };
                   assert f() == 1;
               }
               main() {}";
    assert_eq!(check("", src), []);
}
