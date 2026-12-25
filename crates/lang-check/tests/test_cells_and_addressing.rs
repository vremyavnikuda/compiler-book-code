use lang_check::{Layout, Size, SpendKind, Ty, check, spending};
use lang_diagnostics::{Code, Diagnostic, Sink, SourceFile, codes};
use lang_lexer::Lexer;
use lang_parser::parse;

fn diagnostics(src: &str) -> Vec<Diagnostic> {
    let file = SourceFile::new(0, "cells", src);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = parse(tokens, &mut sink);
    check(&program, &mut sink);
    sink.diagnostics().to_vec()
}

fn ok(src: &str) {
    let said = diagnostics(src);
    assert!(said.is_empty(), "ожидалось без ошибок, а было: {said:?}");
}

fn fails_code(src: &str, code: Code, snippet: &str) {
    let said = diagnostics(src);
    assert!(
        said.iter()
            .any(|d| d.code == code && d.message.contains(snippet)),
        "ждали {code:?} с `{snippet}`, а получили: {said:?}"
    );
}

const COUNTER: &str = "cell Counter {
    n as mut int = 0;
    make() as State { State { n = 0 } }
    bump() mut { state.n += 1; }
    get() as int { return state.n; }
}";

#[test]
fn b1_and_s6_addr_identity_and_operations() {
    ok(&format!(
        "{COUNTER}
         read(a as Addr<Counter>) as int {{
             return a.ask().get();
         }}
         forward(a as std::cell::Addr<Counter>)
             as std::cell::Addr<Counter>
         {{
             return a;
         }}
         struct Holder {{ target as std::cell::Addr<Counter>; }}
         main() {{
             owner as Cell<Counter> = create Counter();
             a as std::cell::Addr<Counter> = &owner;
             b as Addr<Counter> = forward(a);
             same as bool = a == b;
             diff as bool = a != b;
             m as mut Map<Addr<Counter>, int> = Map();
             m.put(a, 1);
             h as Holder = Holder {{ target = b }};
             h.target.post().bump();
             print(\"{{a}} {{same}} {{diff}} {{read(a)}}\");
         }}"
    ));
    fails_code(
        &format!(
            "{COUNTER}
             main() {{
                 c as Cell<Counter> = create Counter();
                 a as Addr<Counter> = &c;
                 b as Addr<Counter> = &c;
                 print(a < b);
             }}"
        ),
        codes::E4019,
        "does not order `Addr<Counter>`",
    );
    fails_code(
        &format!(
            "{COUNTER}
             const BAD as Addr<Counter> = 1;
             main() {{ }}"
        ),
        codes::E9009,
        "constant",
    );
    fails_code(
        &format!(
            "{COUNTER}
             main() {{ x as std::Addr<Counter> = 1; }}"
        ),
        codes::E4002,
        "unknown type `std::Addr<Counter>`",
    );
    fails_code(
        &format!(
            "{COUNTER}
             main() {{
                 c as Cell<Counter> = create Counter();
                 a as Addr<Counter> = &c;
                 a.drain();
             }}"
        ),
        codes::E6013,
        "only a cell can be stopped",
    );
}

#[test]
fn b2_peer_ring_checks_cleanly() {
    ok("cell Peer {
            other as mut ~Addr<Peer>;
            make() as State { State { other~ } }
            meet(p as Addr<Peer>) mut { state.other = p; }
            ping() as int { return 1; }
        }
        main() {
            a as Cell<Peer> = create Peer();
            b as Cell<Peer> = create Peer();
            a.post().meet(&b);
            b.post().meet(&a);
            print(a.ask().ping());
        }");
}

#[test]
fn s7_ref_and_std_ref_are_identical_types() {
    ok("struct Point { x as mut int; }
        read(r as std::Ref<Point>) as int { return r.x; }
        bump(m as std::MutRef<Point>) { m.x += 1; }
        main() {
            p as mut Point = Point { x = 1 };
            r as std::Ref<Point> = p.ref();
            print(read(r));
            m as std::MutRef<Point> = p.mut_ref();
            bump(m);
            print(p.x);
        }");
}

#[test]
fn c1_c2_c9_c11_owner_lifecycle_and_optional_create() {
    ok(&format!(
        "{COUNTER}
         main() {{
             unused as Cell<Counter> = create Counter();
             c as Cell<Counter> = create Counter();
             c.post().bump();
             c.post().bump();
             print(c.ask().get());
         }}"
    ));
    ok("positive(v as int) as ~int {
            return v.when { |x| x >= 0 };
        }
        cell Account {
            money as mut int;
            make(start as int) as ~State {
                checked as ~int = positive(start);
                State { money = checked.or_return() }
            }
            balance() as int { return state.money; }
        }
        open_acc(start as int) as ~int {
            acc as Cell<Account> = (create Account(start)).or_return();
            return acc.ask().balance();
        }
        main() {
            maybe as ~Cell<Account> = create Account(10);
            match maybe {
                a as Cell<Account> => { print(a.ask().balance()); },
                ~ => { print(\"empty\"); },
            };
            print(open_acc(5).or(-1));
        }");
}

#[test]
fn c3_cell_owner_cannot_escape_block() {
    fails_code(
        &format!(
            "{COUNTER}
             make_c() as Cell<Counter> {{ return create Counter(); }}
             main() {{ }}"
        ),
        codes::E5018,
        "cell owner",
    );
    fails_code(
        &format!(
            "{COUNTER}
             take(c as Cell<Counter>) {{ }}
             main() {{ }}"
        ),
        codes::E5018,
        "cell owner",
    );
    for kind in ["struct", "entity", "cell"] {
        fails_code(
            &format!(
                "{COUNTER}
                 {kind} Hold {{ c as Cell<Counter>; }}
                 main() {{ }}"
            ),
            codes::E5018,
            "cell owner",
        );
    }
    fails_code(
        &format!(
            "{COUNTER}
             main() {{ xs as List<Cell<Counter>> = []; }}"
        ),
        codes::E5018,
        "cell owner",
    );
    fails_code(
        &format!(
            "{COUNTER}
             main() {{ m as Map<int, Cell<Counter>> = Map(); }}"
        ),
        codes::E5018,
        "cell owner",
    );
    fails_code(
        &format!(
            "{COUNTER}
             id<T>(x as T) as T {{ return x; }}
             main() {{
                 c as Cell<Counter> = create Counter();
                 c2 as Cell<Counter> = id(c);
             }}"
        ),
        codes::E5018,
        "cell owner",
    );
    fails_code(
        &format!(
            "{COUNTER}
             main() {{
                 outer as Cell<Counter> = create Counter();
                 if true {{
                     inner as Cell<Counter> = outer;
                 }}
             }}"
        ),
        codes::E5018,
        "stays in its block",
    );
    fails_code(
        &format!(
            "{COUNTER}
             main() {{
                 outer as mut ~Cell<Counter> = empty;
                 if true {{
                     inner as Cell<Counter> = create Counter();
                     outer = inner;
                 }}
             }}"
        ),
        codes::E5005,
        "cannot be reassigned",
    );
}

#[test]
fn c4_move_within_block_with_live_addr_no_loan() {
    ok(&format!(
        "{COUNTER}
         main() {{
             first as Cell<Counter> = create Counter();
             a as Addr<Counter> = &first;
             owner as Cell<Counter> = first;
             a.post().bump();
             print(owner.ask().get());
         }}"
    ));
    fails_code(
        &format!(
            "{COUNTER}
             main() {{
                 first as Cell<Counter> = create Counter();
                 owner as Cell<Counter> = first;
                 first.post().bump();
             }}"
        ),
        codes::E5001,
        "value was moved",
    );
}

#[test]
fn c5_c8_c10_forbid_copy_mut_addr_reassign_and_bad_targets() {
    fails_code(
        &format!(
            "{COUNTER}
             main() {{
                 c as Cell<Counter> = create Counter();
                 c2 as Cell<Counter> = c.copy();
             }}"
        ),
        codes::E4012,
        "cannot be copied",
    );
    fails_code(
        &format!(
            "{COUNTER}
             main() {{
                 c as mut Cell<Counter> = create Counter();
                 a as Addr<Counter> = &mut c;
             }}"
        ),
        codes::E4017,
        "`&mut` does not apply to `Cell<Counter>`",
    );
    fails_code(
        &format!(
            "{COUNTER}
             main() {{
                 c as Cell<Counter> = create Counter();
                 r as Ref<Cell<Counter>> = c.ref();
             }}"
        ),
        codes::E5019,
        "reference to cell owner",
    );
    ok("main() { n as int = 1; p as *int = &n; print(*p); }");
    ok("main() { n as mut int = 1; p as *mut int = &mut n; *p = 2; }");
    for bad in [
        "main() { print(&42); }".to_string(),
        "main() { print(&(1 + 2)); }".to_string(),
        format!("{COUNTER} main() {{ print(&create Counter()); }}"),
    ] {
        fails_code(&bad, codes::E4017, "requires a place");
    }
    fails_code(
        &format!(
            "{COUNTER}
             main() {{
                 c as mut Cell<Counter> = create Counter();
                 c = create Counter();
             }}"
        ),
        codes::E5005,
        "cannot be reassigned",
    );
    fails_code(
        "struct Point { x as int; }
         main() { a as Addr<Point> = 1; }",
        codes::E4002,
        "unknown type `Addr<Point>`",
    );
    fails_code(
        "main() { a as Addr<int> = 1; }",
        codes::E4002,
        "unknown type `Addr<int>`",
    );
    fails_code(
        "struct Point { x as int; }
         main() { c as Cell<Point> = 1; }",
        codes::E4002,
        "unknown type `Cell<Point>`",
    );
}

#[test]
fn c12_c14_early_exits_and_branches_check_cleanly() {
    ok(&format!(
        "{COUNTER}
         step(flag as bool) as int {{
             outer as Cell<Counter> = create Counter();
             if flag {{
                 inner as Cell<Counter> = create Counter();
                 inner.post().bump();
                 return inner.ask().get();
             }}
             i as mut int = 0;
             while i < 3 {{
                 loop_c as Cell<Counter> = create Counter();
                 i += 1;
                 if i == 1 {{ continue; }}
                 if i == 2 {{ break; }}
                 loop_c.post().bump();
             }}
             return outer.ask().get();
         }}
         main() {{ print(step(true)); }}"
    ));
}

#[test]
fn e9_create_and_closing_effects_enforce_contracts() {
    fails_code(
        &format!(
            "{COUNTER}
             f() as int (pure) {{
                 c as Cell<Counter> = create Counter();
                 return 1;
             }}
             main() {{ }}"
        ),
        codes::E6002,
        "contract `no_alloc`",
    );
    fails_code(
        &format!(
            "{COUNTER}
             f() as int (no_alloc) {{
                 c as Cell<Counter> = create Counter();
                 return 1;
             }}
             main() {{ }}"
        ),
        codes::E6002,
        "contract `no_alloc`",
    );
    for missing in ["conc", "wait", "alloc", "panic"] {
        let declared: Vec<&str> = ["conc", "wait", "alloc", "panic"]
            .into_iter()
            .filter(|e| *e != missing)
            .collect();
        fails_code(
            &format!(
                "{COUNTER}
                 f() as int ({}) {{
                     c as Cell<Counter> = create Counter();
                     return 1;
                 }}
                 main() {{ }}",
                declared.join(", ")
            ),
            codes::E6001,
            &format!("effect `{missing}` is not declared"),
        );
    }
    ok(&format!(
        "{COUNTER}
         f() as int (conc, wait, alloc, panic) {{
             c as Cell<Counter> = create Counter();
             return 1;
         }}
         main() {{ print(f()); }}"
    ));
}

#[test]
fn e5018_on_a_cell_parameter_does_not_cascade_into_e5005() {
    let said = diagnostics(
        "cell C {
             n as mut int = 0;
             make() as State { State { } }
             atomic go(me as Cell<C>) mut { state.n = 1; }
         }
         main() { }",
    );
    assert!(
        said.iter().any(|d| d.code == codes::E5018
            && d.message.contains("cell owner")),
        "{said:#?}"
    );
    assert!(
        said.iter().all(|d| d.code != codes::E5005),
        "ложный E5005: {said:#?}"
    );
    let said = diagnostics(
        "cell C {
             n as mut int = 0;
             make() as State { State { } }
             go(me as Addr<C>) { state.n = 1; }
         }
         main() { }",
    );
    assert!(
        said.iter().any(|d| d.code == codes::E5005
            && d.message.contains("not marked `mut`")),
        "{said:#?}"
    );
}

#[test]
fn o3_addr_has_no_heap_cost_and_is_8_bytes() {
    let src = format!(
        "{COUNTER}
         main() {{
             c as Cell<Counter> = create Counter();
             a as Addr<Counter> = &c;
             b as Addr<Counter> = a;
             print(b.ask().get());
         }}"
    );
    let file = SourceFile::new(0, "cost", &src);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = parse(tokens, &mut sink);
    check(&program, &mut sink);
    assert!(!sink.has_errors(), "{:?}", sink.diagnostics());

    let layout = Layout::new(&program);
    assert_eq!(
        layout.size_of(&Ty::Addr("Counter".into())),
        Size::Fixed(8)
    );
    assert!(!layout.handle(&Ty::Addr("Counter".into())));

    let report = spending(&program);
    let addr_ty = Ty::Addr("Counter".into());
    assert!(
        report.iter().all(|s| s.ty != addr_ty),
        "{report:?}"
    );
    let allocs: Vec<&str> = report
        .iter()
        .filter(|s| s.kind == SpendKind::Allocation)
        .map(|s| s.what)
        .collect();
    assert!(allocs.contains(&"cell"), "{allocs:?}");
    assert!(allocs.contains(&"request"), "{allocs:?}");
}
