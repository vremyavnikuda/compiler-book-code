#![cfg(any(target_os = "linux", all(windows, target_env = "msvc")))]

#[path = "support/native.rs"]
mod native;

use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

fn workshop() -> PathBuf {
    static NEXT: std::sync::atomic::AtomicU32 =
        std::sync::atomic::AtomicU32::new(0);
    let turn = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let no = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .expect("часы идут вперёд")
        .as_nanos();
    let dir = std::env::temp_dir()
        .join(format!("lang-audit-{no}-{turn}"));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn fed(mut cmd: Command, input: &[u8]) -> Output {
    use std::io::Write;
    cmd.stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let mut child = cmd.spawn().expect("процесс запускается");
    child
        .stdin
        .take()
        .expect("вход открыт")
        .write_all(input)
        .expect("вход пишется");
    child.wait_with_output().expect("процесс кончается")
}

fn compiler(command: &str, source: &Path, input: &[u8]) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_lang"));
    cmd.arg(command).arg(source);
    fed(cmd, input)
}

fn three_ways(text: &str, input: &[u8]) -> Output {
    let dir = workshop();
    let source = dir.join("probe.lang");
    std::fs::write(&source, text).unwrap();
    let run = compiler("run", &source, input);
    let jit = compiler("jit", &source, input);
    let exe = native::build_native(&source);
    let mut cmd = Command::new(&exe);
    cmd.current_dir(&dir);
    let ran = fed(cmd, input);
    assert_eq!(jit.status.code(), run.status.code(), "{jit:?}");
    assert_eq!(jit.stdout, run.stdout, "jit: {jit:?}");
    assert_eq!(jit.stderr, run.stderr, "jit: {jit:?}");
    assert_eq!(ran.status.code(), run.status.code(), "{ran:?}");
    assert_eq!(ran.stdout, run.stdout, "exe: {ran:?}");
    assert_eq!(ran.stderr, run.stderr, "exe: {ran:?}");
    std::fs::remove_dir_all(&dir).ok();
    ran
}

fn shown(text: &str) -> String {
    String::from_utf8_lossy(&three_ways(text, b"").stdout).to_string()
}

fn native_is_clean(text: &str) {
    let dir = workshop();
    let source = dir.join("probe.lang");
    std::fs::write(&source, text).unwrap();
    let shown = source.to_string_lossy().to_string();
    let mut sink = lang_diagnostics::Sink::new();
    let (files, program) = lang::load(&shown, &mut sink);
    let program = program.expect("читается");
    let prepared = lang::prepare(&program, &mut sink)
        .unwrap_or_else(|| panic!("собрано: \
                                   {:?}", sink.diagnostics()));
    assert!(!sink.has_errors(), "{:?}", sink.diagnostics());
    lang::run_native("probe", &program, &prepared.checked, &files)
        .expect("запуск без утечек");
    assert_eq!(lang_runtime::outstanding(), 0, "блоки остались");
    std::fs::remove_dir_all(&dir).ok();
}

#[test]
fn arguments_are_read_before_a_later_branch() {
    let text = r#"take(a as int, b as int) as int {
        return a * 10 + b;
    }
    bump(p as *mut int) as bool {
        *p = 2;
        return true;
    }
    take_bool(a as int, b as bool) {
        print("{a} {b}");
    }
    main() {
        n as mut int = 1;
        empty as List<int> = [];
        missing as ~int = empty.first();
        got as int = take(n, missing.or_else { n = 2; 3 });
        print("{got} {n}");
        n = 1;
        yes as bool = true;
        take_bool(n, yes && bump(&mut n));
        print(n);
    }"#;
    assert_eq!(shown(text), "13 2\n1 true\n2\n");
}

#[test]
fn a_moved_argument_survives_reassignment_in_a_later_branch() {
    let text = r#"take_str(s as string, n as int) {
        print("{s} {n}");
    }
    early(missing as ~int) as ~int {
        seed as string = "s";
        s as string = "{seed}_discarded";
        take_str(s, missing.or_return());
        return 7;
    }
    main() {
        seed as string = "s";
        s as mut string = "{seed}_old";
        empty as List<int> = [];
        missing as ~int = empty.first();
        take_str(s, missing.or_else { s = "{seed}_new"; 3 });
        print(s);
        print(early(missing).or(0));
    }"#;
    assert_eq!(shown(text), "s_old 3\ns_new\n0\n");
    native_is_clean(text);
}

#[test]
fn reference_arguments_keep_their_places_across_a_later_branch() {
    let text = r#"struct Point { x as mut int; }
    see(r as Ref<Point>, n as int) {
        print("{r.x} {n}");
    }
    change(r as MutRef<Point>, n as int) {
        r.x = n;
    }
    main() {
        p as mut Point = Point { x = 1 };
        empty as List<int> = [];
        missing as ~int = empty.first();
        r as Ref<Point> = p.ref();
        see(r, missing.or_else { 3 });
        m as MutRef<Point> = p.mut_ref();
        change(m, missing.or_else { 4 });
        print(p.x);
    }"#;
    assert_eq!(shown(text), "1 3\n4\n");
}

#[test]
fn a_later_argument_can_extend_the_same_list_in_place() {
    let text = r#"main() {
        xs as mut List<int> = [1];
        empty as List<int> = [];
        missing as ~int = empty.first();
        xs.push(missing.or_else { xs.push(2); 3 });
        print(xs);
    }"#;
    assert_eq!(shown(text), "[1, 2, 3]\n");
    native_is_clean(text);
}

#[test]
fn writing_an_owned_element_through_mut_ref_is_clean() {
    let text = r#"set_first(r as MutRef<List<string>>, v as string) {
        r[0] = v;
    }
    main() {
        xs as mut List<string> = ["val_1", "val_2"];
        r as MutRef<List<string>> = xs.mut_ref();
        set_first(r, "val_3");
        print("{xs[0]} {xs[1]}");
    }"#;
    assert_eq!(shown(text), "val_3 val_2\n");
    native_is_clean(text);
}

#[test]
fn search_checks_length_on_the_last_step_and_on_an_early_hit() {
    for (search, ty) in [
        ("count[k](grow(v, true) && k > 0)", "int"),
        ("any[k](grow(v, false) && k > 0)", "bool"),
        ("any[k](grow(v, true) && false)", "bool"),
        ("any[k](grow(v, true) && k > 0)", "bool"),
    ] {
        let text = format!(
            "grow(xs as MutRef<List<int>>, hit as bool) as bool {{
                xs.push(1);
                return hit;
            }}
            main() {{
                xs as mut List<int> = [1];
                v as MutRef<List<int>> = xs.mut_ref();
                n as {ty} = v.{search};
                print(n);
            }}"
        );
        assert_search_traps(&text);
    }
    assert_search_traps(r#"grow(xs as MutRef<List<int>>) as bool {
        xs = [1, 2];
        return true;
    }
    main() {
        xs as mut List<int> = [1];
        v as MutRef<List<int>> = xs.mut_ref();
        n as bool = v.any[k](grow(v) && k > 0);
        print(n);
    }"#);
    assert_search_traps(r#"main() {
        xs as mut List<int> = [1];
        yes as ~bool = true;
        n as ~int = xs.find[k](yes.then { |b|
            xs.push(1);
            b && k > 0
        }.or(false));
        print(n.or(0));
    }"#);
    assert_search_traps(r#"later(no as ~int) as ~int {
        xs as mut List<int> = [1];
        yes as ~bool = true;
        n as bool = xs.any[k](yes.then { |b|
            xs.push(1);
            b && k > no.or_return()
        }.or(false));
        if n { return 1; }
        return 0;
    }
    main() {
        xs as List<int> = [];
        print(later(xs.first()).or(0));
    }"#);
}

fn assert_search_traps(text: &str) {
    let ran = three_ways(text, b"");
    assert_eq!(ran.status.code(), Some(101), "{ran:?}");
    assert!(ran.stdout.is_empty(), "{ran:?}");
    let said = String::from_utf8_lossy(&ran.stderr);
    assert!(said.contains("[R1010]"), "{said}");
}

#[test]
fn aliases_of_walked_elements_write_to_the_original_fields() {
    let text = r#"struct Point { x as mut int; }
    struct Box { p as mut Point; }
    main() {
        xs as mut List<Box> = [Box { p = Point { x = 1 } },
                              Box { p = Point { x = 5 } }];
        v as MutRef<List<Box>> = xs.mut_ref();
        for item in v {
            q as MutRef<Box> = item;
            q.p.x = 7;
            r as MutRef<Box> = q;
            r.p.x = r.p.x + 1;
        }
        print("{xs[0].p.x} {xs[1].p.x}");
    }"#;
    assert_eq!(shown(text), "8 8\n");
}

#[test]
fn an_early_return_inside_then_is_clean() {
    let text = r#"work(a as ~string, b as ~int) as ~string {
        return a.then { |x|
            n as int = b.or_return();
            "{x}:{n}"
        };
    }
    main() {
        none as List<int> = [];
        print("{work("x", 5).or("no")}");
        print("{work("y", none.first()).or("no")}");
    }"#;
    assert_eq!(shown(text), "x:5\nno\n");
    native_is_clean(text);
}

#[test]
fn a_nested_then_with_owning_string_and_list_is_clean() {
    let text = r#"nested(a as ~string, b as ~string, flag as bool)
            as ~string {
        return a.then { |x|
            if flag { return b; }
            b.then { |y| "{x}{y}" }
        };
    }
    listed(a as ~List<string>) as ~string {
        return a.then { |xs|
            first as ~string = xs.first().or_return();
            first.then { |s| s }
        };
    }
    main() {
        print("{nested("a", "b", true).or("no")}");
        print("{nested("a", "b", false).or("no")}");
        print("{listed(["q"]).or("no")}");
        print("{listed([]).or("no")}");
    }"#;
    assert_eq!(shown(text), "b\nab\nq\nno\n");
    native_is_clean(text);
}

#[test]
fn a_when_on_owning_string_keeps_both_paths() {
    let text = r#"pick(a as ~string, yes as bool) as ~string {
        return a.when { |x| yes };
    }
    main() {
        print("{pick("v", true).or("nil")}");
        print("{pick("v", false).or("nil")}");
    }"#;
    assert_eq!(shown(text), "v\nnil\n");
    native_is_clean(text);
}

#[test]
fn writing_through_pointer_into_list_and_struct_is_clean() {
    let text = r#"entity Node { name as mut string; }
    struct Box { items as mut List<Node>; }
    main() {
        nodes as mut List<Node> = [];
        nodes.push(Node { name = "a" });
        p as *mut List<Node> = &mut nodes;
        (*p)[0].name = "b";
        print("{nodes[0].name}");
        box as mut Box = Box { items = [] };
        box.items.push(Node { name = "c" });
        q as *mut Box = &mut box;
        (*q).items[0].name = "d";
        print("{box.items[0].name}");
    }"#;
    assert_eq!(shown(text), "b\nd\n");
    native_is_clean(text);
}

#[test]
fn mut_ref_pop_moves_the_element_and_leaves_nothing() {
    let text = r#"main() {
        seed as string = "s";
        xs as mut List<string> = [];
        xs.push("{seed}_a");
        xs.push("{seed}_b");
        r as MutRef<List<string>> = xs.mut_ref();
        v as ~string = r.pop();
        v.then { |s| print("{s}"); };
        print("{xs.len()}");
        ys as mut List<int> = [3];
        q as MutRef<List<int>> = ys.mut_ref();
        w as ~int = q.pop();
        print("{w.or(0)} {ys.len()}");
    }"#;
    assert_eq!(shown(text), "s_b\n1\n3 0\n");
    native_is_clean(text);
}

#[test]
fn a_foreign_pure_declares_panic_for_a_caller_without_it() {
    let dir = workshop();
    let source = dir.join("probe.lang");
    let check = |text: &str| {
        std::fs::write(&source, text).unwrap();
        compiler("check", &source, b"")
    };
    let bad = check(
        "use std::math;
         no_panic(x as i64) as i64 (alloc) {
             return math::abs_i64(x);
         }
         main() { print(\"{no_panic(1)}\"); }",
    );
    assert!(!bad.status.success(), "{bad:?}");
    let said = String::from_utf8_lossy(&bad.stderr);
    assert!(said.contains("E6001"), "{said}");
    assert!(said.contains("panic"), "{said}");
    for text in [
        "use std::math;
         no_panic(x as i64) as i64 (alloc, panic) {
             return math::abs_i64(x);
         }
         main() { print(\"{no_panic(1)}\"); }",
        "use std::math;
         no_panic(x as i64) as i64 (pure) {
             return math::abs_i64(x);
         }
         main() { print(\"{no_panic(1)}\"); }",
        "use std::list;
         join(a as Ref<List<u8>>, b as Ref<List<u8>>) as List<u8>
             (alloc) {
             return list::concat_u8(a, b);
         }
         main() { }",
    ] {
        let fine = check(text);
        assert!(
            fine.status.success(),
            "{text}\n{}",
            String::from_utf8_lossy(&fine.stderr)
        );
    }
    std::fs::remove_dir_all(&dir).ok();
}

#[test]
fn a_deep_write_through_mut_ref_frees_the_old_heap_value() {
    let text = r#"entity Node { name as mut string; }
    struct Box { items as mut List<string>; }
    set_box(r as MutRef<Box>, p as string) {
        r.items[0] = "{p}_new";
    }
    set_node(r as MutRef<List<Node>>, p as string) {
        r[0].name = "{p}_new";
    }
    main() {
        seed as string = "s";
        b as mut Box = Box { items = [] };
        b.items.push("{seed}_old");
        r as MutRef<Box> = b.mut_ref();
        set_box(r, seed);
        print("{b.items[0]}");
        c as string = "c";
        xs as mut List<Node> = [];
        xs.push(Node { name = "{c}_old" });
        q as MutRef<List<Node>> = xs.mut_ref();
        set_node(q, c);
        print("{xs[0].name}");
    }"#;
    assert_eq!(shown(text), "s_new\nc_new\n");
    native_is_clean(text);
}

#[test]
fn an_unused_when_is_not_a_placeholder() {
    let text = r#"make() as ~List<string> {
        seed as string = "s";
        xs as mut List<string> = [];
        xs.push("{seed}_x");
        return xs;
    }
    unused(yes as bool) as int {
        _out as ~List<string> = make().when { |xs| yes };
        return 1;
    }
    main() { print("{unused(true)} {unused(false)}"); }"#;
    assert_eq!(shown(text), "1 1\n");
    native_is_clean(text);
}

#[test]
fn a_when_with_an_early_return_keeps_its_value_paths() {
    let text = r#"make() as ~List<string> {
        seed as string = "s";
        xs as mut List<string> = [];
        xs.push("{seed}_x");
        return xs;
    }
    early(yes as bool, hit as bool,
          spare as ~List<string>) as ~List<string> {
        src as ~List<string> = make();
        return src.when { |xs|
            if yes { return spare; }
            hit
        };
    }
    size(v as ~List<string>) as int {
        return v.then { |xs| xs.len() }.or(0);
    }
    main() {
        print("{size(early(true, false, make()))}");
        print("{size(early(false, true, make()))}");
        print("{size(early(false, false, make()))}");
    }"#;
    assert_eq!(shown(text), "1\n1\n0\n");
    native_is_clean(text);
}

#[test]
fn a_borrowed_step_answer_outlives_the_step_body() {
    let text = r#"use std::text;
    main() {
        parts as List<string> = text::split(",alpha,,beta,", ",");
        view as Ref<List<string>> = parts.ref();
        s as string = view.at(1).then { |r| r.copy() }.or("none");
        print(s);
        print(view.at(5).then { |r| r.copy() }.or("none"));
    }"#;
    assert_eq!(shown(text), "alpha\nnone\n");
    native_is_clean(text);
}

#[test]
fn a_view_comparison_is_clean() {
    let text = r#"main() {
        arena(bytes(32), "t") { |a|
            one as Span<int> = a.alloc(1);
            same as Span<int> = one;
            other as Span<int> = a.alloc(2);
            wide as MutSpan<int> = a.alloc_zeroed(2);
            twin as MutSpan<int> = wide;
            print("{one == same} {one == other} {one != other}");
            print("{wide == twin} {wide != twin}");
        };
    }"#;
    assert_eq!(shown(text), "true false true\ntrue false\n");
    native_is_clean(text);
}

#[test]
fn a_chained_borrowed_step_frees_its_owner_on_hit_and_miss() {
    let text = r#"use std::text;
    main() {
        xs as List<string> = text::split("alpha,b", ",");
        v as Ref<List<string>> = xs.ref();
        print(v.at(0).then { |r| r.copy() }.then { |s| s.len()
        }.or(-1));
        ys as List<string> = text::split("alpha,b", ",");
        w as Ref<List<string>> = ys.ref();
        print(w.at(5).then { |r| r.copy() }.then { |s| s.len()
        }.or(-1));
        zs as List<string> = text::split("alpha,b", ",");
        u as Ref<List<string>> = zs.ref();
        print(u.at(0).then { |r| r }.then { |s| s.len() }.or(-1));
        es as List<string> = text::split("alpha,b", ",");
        q as Ref<List<string>> = es.ref();
        print(q.at(5).then { |r| r }.then { |s| s.len() }.or(-1));
    }"#;
    assert_eq!(shown(text), "5\n-1\n5\n-1\n");
    native_is_clean(text);
}

#[test]
fn reassigning_an_owner_after_a_borrow_frees_the_old_value() {
    let text = r#"use std::text;
    main() {
        xs as mut List<string> = text::split("a,b", ",");
        v as Ref<List<string>> = xs.ref();
        print(v.at(0).then { |r| r.copy() }.or("none"));
        xs = text::split("c,d", ",");
        w as Ref<List<string>> = xs.ref();
        print(w.at(0).then { |r| r.copy() }.or("none"));
        for _i in 0..3 {
            xs = text::split("e,f", ",");
            u as Ref<List<string>> = xs.ref();
            print(u.at(1).then { |r| r.copy() }.or("none"));
        }
    }"#;
    assert_eq!(shown(text), "a\nc\nf\nf\nf\n");
    native_is_clean(text);
}

#[test]
fn zero_sized_and_text_separated_views_match_between_run_and_native() {
    let text = r#"struct Empty {}
    main() {
        arena(bytes(64), "z") { |a|
            e1 as Span<Empty> = a.alloc(Empty {});
            e2 as Span<Empty> = a.alloc(Empty {});
            z1 as MutSpan<int> = a.alloc_zeroed(0);
            _e3 as Span<Empty> = a.alloc(Empty {});
            z2 as MutSpan<int> = a.alloc_zeroed(0);
            t1 as Span<string> = a.alloc("hi");
            t2 as Span<string> = a.alloc("hi");
            z3 as MutSpan<int> = a.alloc_zeroed(0);
            _n as Span<int> = a.alloc(1);
            z4 as MutSpan<int> = a.alloc_zeroed(0);
            print("{e1 == e2} {z1 == z2} {z2 == z3} {z3 == z4} {t1 == t2}");
        };
    }"#;
    assert_eq!(shown(text), "false false true false false\n");
    native_is_clean(text);
}

#[test]
fn nested_and_optional_views_compare_cleanly() {
    let text = r#"struct Hold {
        view as Span<int>;
    }
    main() {
        arena(bytes(64), "a") { |a|
            s1 as Span<int> = a.alloc(1);
            s2 as Span<int> = a.alloc(1);
            m1 as MutSpan<int> = a.alloc_zeroed(1);
            m2 as MutSpan<int> = a.alloc_zeroed(1);
            lx as List<Span<int>> = [s1];
            ly as List<Span<int>> = [s1];
            lz as List<Span<int>> = [s2];
            mx as List<MutSpan<int>> = [m1];
            my as List<MutSpan<int>> = [m2];
            h1 as Hold = Hold { view = s1 };
            h2 as Hold = Hold { view = s1 };
            h3 as Hold = Hold { view = s2 };
            o1 as ~Span<int> = a.alloc(1);
            o2 as ~Span<int> = a.alloc(1);
            o3 as ~Span<int> = s1;
            o4 as ~Span<int> = s1;
            print("{lx == ly} {lx == lz} {mx == my}");
            print("{h1 == h2} {h1 == h3}");
            print("{o1 == o2} {o3 == o4} {o1 != o2}");
        };
    }"#;
    assert_eq!(
        shown(text),
        "true false false\ntrue false\nfalse true true\n"
    );
    native_is_clean(text);
}

#[test]
fn boxed_field_writes_through_pointer_and_lists_are_clean() {
    let text = r#"struct Node { next as mut ~Node; adjacent as int; }
    struct Branch { node as mut Node; }
    struct Root { branch as mut Branch; items as mut List<List<Node>>;
    }
    main() {
        h as mut Node = Node { next~, adjacent = 42 };
        p as *mut Node = &mut h;
        (*p).next = Node { next~, adjacent = 1 };
        (*p).next = Node { next = Node { next~, adjacent = 2 },
        adjacent = 3 };
        print("{h.next?.adjacent.or(0)} {h.adjacent}");
        none as List<Node> = [];
        clear as *mut Node = &mut h;
        (*clear).next = none.first();
        print("{h.next?.adjacent.or(0)} {h.adjacent}");
        r as mut Root = Root {
            branch = Branch { node = Node { next~, adjacent = 43 } },
            items = [[Node { next = Node { next~, adjacent = 4 },
            adjacent = 44 }]],
        };
        q as *mut Root = &mut r;
        (*q).branch.node.next = Node { next~, adjacent = 5 };
        (*q).items[0][0].next = Node { next~, adjacent = 6 };
        print("{r.branch.node.next?.adjacent.or(0)} {r.branch.node.adjacent}");
        print("{r.items[0][0].next?.adjacent.or(0)} {r.items[0][0].adjacent}");
        r.items[0][0].next = Node { next~, adjacent = 7 };
        print("{r.items[0][0].next?.adjacent.or(0)} {r.items[0][0].adjacent}");
    }"#;
    assert_eq!(shown(text), "3 42\n0 42\n5 43\n6 44\n7 44\n");
    native_is_clean(text);
}

#[test]
fn match_range_evaluates_both_bounds_and_traps_in_all_backends() {
    let trap = r#"pick(n as int, d as int) as int {
        match n { 5..(1 / d) => 1, _ => 0, }
    }
    main() { print(pick(0, 0)); }"#;
    let out = three_ways(trap, b"");
    assert_eq!(out.status.code(), Some(101));
    assert!(
        String::from_utf8_lossy(&out.stderr)
            .contains("runtime trap[R1002]: DivisionByZero"),
        "{out:?}"
    );

    let order = r#"start() as int { print("start"); return 5; }
    end(n as int) as int { print("end"); return n; }
    pick(n as int, high as bool) as int {
        match n {
            start()..end(match high { true => 9, false => 4, }) => 1,
            _ => 0,
        }
    }
    main() {
        print(pick(0, true));
        print(pick(5, true));
        print(pick(9, true));
        print(pick(5, false));
    }"#;
    assert_eq!(
        shown(order),
        "start\nend\n0\nstart\nend\n1\nstart\nend\n0\nstart\nend\n0\n"
    );
    native_is_clean(order);
}

#[test]
fn nested_fn_cuts_do_not_leak_to_outer_loop() {
    let text = r#"fill(n as int) as ~int {
        i as mut int = 0;
        while i < n {
            inner(log as MutRef<List<string>>) as ~int {
                log.push~("named");
                none as List<int> = [];
                return none.first();
            }
            anon as (MutRef<List<string>>) as ~int =
                (log as MutRef<List<string>>) as ~int {
                    log.push~("anonymous");
                    none as List<int> = [];
                    return none.first();
                };
            log as mut List<string> = ["kept"];
            a as MutRef<List<string>> = log.mut_ref();
            inner(a)~;
            b as MutRef<List<string>> = log.mut_ref();
            anon(b)~;
            print(log.len());
            i = i + 1;
        }
        none as List<int> = [];
        return none.first();
    }
    main() { print(fill(1).or(-1)); }"#;
    assert_eq!(shown(text), "1\n-1\n");
    native_is_clean(text);
}
