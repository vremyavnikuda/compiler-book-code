#![cfg(any(target_os = "linux", all(windows, target_env = "msvc")))]

#[path = "support/native.rs"]
mod native;

use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

struct Source(PathBuf);

impl Source {
    fn new(text: &str) -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let dir = std::env::temp_dir().join(format!(
            "lang-borrow-path-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed),
        ));
        std::fs::create_dir_all(&dir).unwrap();
        let file = dir.join("probe.lang");
        std::fs::write(&file, text).unwrap();
        Self(file)
    }

    fn compiler(&self, command: &str) -> Output {
        Command::new(env!("CARGO_BIN_EXE_lang"))
            .arg(command)
            .arg(&self.0)
            .output()
            .unwrap()
    }
}

impl Drop for Source {
    fn drop(&mut self) {
        std::fs::remove_dir_all(self.0.parent().unwrap()).unwrap();
    }
}

fn stdout(out: Output) -> String {
    assert!(
        out.status.success() && out.stderr.is_empty(),
        "{}: {}", out.status, String::from_utf8_lossy(&out.stderr),
    );
    String::from_utf8(out.stdout).unwrap().replace("\r\n", "\n")
}

fn native_is_clean(source: &Source) {
    let mut sink = lang_diagnostics::Sink::new();
    let (files, program) = lang::load(source.0.to_str().unwrap(), &mut sink);
    let program = program.unwrap();
    let prepared = lang::prepare(&program, &mut sink)
        .unwrap_or_else(|| panic!("{:?}", sink.diagnostics()));
    assert!(!sink.has_errors(), "{:?}", sink.diagnostics());
    lang::run_native("probe", &program, &prepared.checked, &files)
        .expect("запуск без утечек");
    assert_eq!(lang_runtime::outstanding(), 0);
}

fn three_ways(text: &str, expected: &str) {
    let source = Source::new(text);
    let run = stdout(source.compiler("run"));
    assert_eq!(run, expected, "run");
    assert_eq!(stdout(source.compiler("jit")), run, "jit");
    let program = native::build_native(&source.0);
    let exe = Command::new(program)
        .current_dir(source.0.parent().unwrap())
        .output()
        .unwrap();
    assert_eq!(stdout(exe), run, "exe");
    native_is_clean(&source);
}

const LIST_FIELDS: &str =
    "struct S { a as mut List<int>; b as mut List<int>; }";

const BOTH: &str = r#"
    both(a as MutRef<List<int>>, b as MutRef<List<int>>) {
        a.push(1);
        b.push(2);
        print("{a[0]} {b[0]}");
    }
"#;

#[test]
fn field_references_keep_an_unused_owner_alive() {
    three_ways(
        &format!("{LIST_FIELDS}{BOTH}
            main() {{
                s as mut S = S {{ a = [], b = [] }};
                a as MutRef<List<int>> = s.a.mut_ref();
                b as MutRef<List<int>> = s.b.mut_ref();
                both(a, b);
            }}"),
        "1 2\n",
    );
}

#[test]
fn reborrows_of_disjoint_fields_keep_the_owner_alive() {
    three_ways(
        &format!("{LIST_FIELDS}{BOTH}
            split(r as MutRef<S>) {{
                a as MutRef<List<int>> = r.a.mut_ref();
                b as MutRef<List<int>> = r.b.mut_ref();
                both(a, b);
            }}
            main() {{
                s as mut S = S {{ a = [], b = [] }};
                r as MutRef<S> = s.mut_ref();
                split(r);
                t as mut S = S {{ a = [], b = [] }};
                q as MutRef<S> = t.mut_ref();
                a as MutRef<List<int>> = q.a.mut_ref();
                b as MutRef<List<int>> = q.b.mut_ref();
                both(a, b);
            }}"),
        "1 2\n1 2\n",
    );
}

#[test]
fn inline_record_fields_are_mutated_in_place() {
    three_ways(
        r#"
        struct Inner { value as mut int; }
        struct Pair { a as mut Inner; b as mut Inner; }
        struct Outer { inner as mut Pair; }
        both(a as MutRef<Inner>, b as MutRef<Inner>) {
            a.value = a.value + 10;
            b.value = b.value + 20;
        }
        main() {
            o as mut Outer =
                Outer { inner = Pair {
                    a = Inner { value = 1 }, b = Inner { value = 2 } }
                    };
            a as MutRef<Inner> = o.inner.a.mut_ref();
            b as MutRef<Inner> = o.inner.b.mut_ref();
            both(a, b);
            print("{o.inner.a.value} {o.inner.b.value}");
            inner as MutRef<Pair> = o.inner.mut_ref();
            left as MutRef<Inner> = inner.a.mut_ref();
            right as MutRef<Inner> = inner.b.mut_ref();
            both(left, right);
            print("{o.inner.a.value} {o.inner.b.value}");
        }
        "#,
        "11 22\n21 42\n",
    );
}

#[test]
fn mutable_field_references_work_across_native_representations() {
    three_ways(
        r#"
        entity Node { value as mut int; }
        enum Flag { On(value as int), Off }
        struct Fields {
            node as mut Node;
            text as mut string;
            table as mut Map<int, int>;
            maybe as mut ~string;
            flag as mut Flag;
        }
        edit(n as MutRef<Node>, t as MutRef<string>,
             m as MutRef<Map<int, int>>, v as MutRef<~string>,
             f as MutRef<Flag>) {
            n.value = 2;
            m.put(0, 3);
            text as string = t.copy();
            maybe as ~string = v.copy();
            flag as Flag = f.copy();
            print("{text} {maybe.or("none")} {flag}");
        }
        main() {
            s as mut Fields = Fields {
                node = Node { value = 1 }, text = "{1} old",
                table = Map(), maybe = "{4} old",
                flag = Flag::On { value = 5 }
            };
            n as MutRef<Node> = s.node.mut_ref();
            t as MutRef<string> = s.text.mut_ref();
            m as MutRef<Map<int, int>> = s.table.mut_ref();
            v as MutRef<~string> = s.maybe.mut_ref();
            f as MutRef<Flag> = s.flag.mut_ref();
            edit(n, t, m, v, f);
            print("{s.node.value} {s.table.get(0).or(0)}");
        }
        "#,
        "1 old 4 old Flag::On { value = 5 }\n2 3\n",
    );
}

#[test]
fn a_shared_field_and_a_mutable_sibling_can_be_used_together() {
    three_ways(
        &format!("{LIST_FIELDS}
            mix(a as Ref<List<int>>, b as MutRef<List<int>>) {{
                b.push(2);
                print(\"{{a[0]}} {{b[0]}}\");
            }}
            main() {{
                s as mut S = S {{ a = [1], b = [] }};
                a as Ref<List<int>> = s.a.ref();
                b as MutRef<List<int>> = s.b.mut_ref();
                mix(a, b);
            }}"),
        "1 2\n",
    );
}

fn rejected(text: &str, diagnostic: &str) {
    let out = Source::new(text).compiler("check");
    let said = String::from_utf8_lossy(&out.stderr);
    assert_eq!(out.status.code(), Some(1), "{text}\n{said}");
    assert!(
        said.lines().any(|line| line.contains("E5020")
            && line.contains(diagnostic)),
        "{text}\n{said}",
    );
}

#[test]
fn conflicting_access_names_the_lent_field() {
    for access in [
        "other as MutRef<List<int>> = s.a.mut_ref();
         print(other.len());",
        "other as Ref<List<int>> = s.a.ref(); print(other.len());",
        "s.a = [];",
        "print(s.a.len());",
        "s = S { a = [], b = [] };",
        "print(s);",
        "other as MutRef<S> = s.mut_ref(); print(other.b.len());",
    ] {
        rejected(
            &format!("{LIST_FIELDS}
                main() {{
                    s as mut S = S {{ a = [], b = [] }};
                    a as MutRef<List<int>> = s.a.mut_ref();
                    {access}
                    a.push(1);
                }}"),
            "`s.a` is lent",
        );
    }
}

#[test]
fn prefix_and_index_paths_still_conflict() {
    rejected(
        &format!("{LIST_FIELDS}
            struct Outer {{ inner as mut S; }}
            main() {{
                o as mut Outer = Outer {{ inner = S {{ a = [], b = []
                }} }};
                inner as MutRef<S> = o.inner.mut_ref();
                a as MutRef<List<int>> = o.inner.a.mut_ref();
                a.push(1);
                inner.b.push(2);
            }}"),
        "`o.inner` is lent",
    );
    rejected(
        r#"
        main() {
            xs as mut List<List<int>> = [[], []];
            a as MutRef<List<int>> = xs[0].mut_ref();
            b as MutRef<List<int>> = xs[1].mut_ref();
            a.push(1);
            b.push(2);
        }
        "#,
        "is lent",
    );
}

#[test]
fn a_reborrow_still_blocks_writing_or_moving_its_owner() {
    for access in ["s.a.push(9);", "take(s);"] {
        rejected(
            &format!("{LIST_FIELDS}
                take(s as S) {{ print(s.a.len()); }}
                main() {{
                    s as mut S = S {{ a = [], b = [] }};
                    r as MutRef<S> = s.mut_ref();
                    a as MutRef<List<int>> = r.a.mut_ref();
                    {access}
                    a.push(1);
                }}"),
            "`s.a` is lent",
        );
    }
    rejected(
        &format!("{LIST_FIELDS}
            struct Outer {{ inner as mut S; }}
            main() {{
                o as mut Outer = Outer {{ inner = S {{ a = [], b = []
                }} }};
                r as MutRef<S> = o.inner.mut_ref();
                a as MutRef<List<int>> = r.a.mut_ref();
                o.inner.a.push(9);
                a.push(1);
            }}"),
        "`o.inner.a` is lent",
    );
}

#[test]
fn calls_reject_overlapping_mutable_arguments() {
    for (setup, call) in [
        ("", "both(a, a);"),
        ("r as MutRef<S> = s.mut_ref();
          b as MutRef<List<int>> = r.a.mut_ref();", "both(a, b);"),
    ] {
        rejected(
            &format!("{LIST_FIELDS}{BOTH}
                main() {{
                    s as mut S = S {{ a = [], b = [] }};
                    a as MutRef<List<int>> = s.a.mut_ref();
                    {setup}
                    {call}
                }}"),
            "is passed twice",
        );
    }
}

#[test]
fn whole_writes_through_text_references() {
    three_ways(
        r#"
        struct Field { text as mut string; }
        change(r as MutRef<string>) {
            r = "{2} new";
        }
        main() {
            s as mut string = "{1} old";
            r as MutRef<string> = s.mut_ref();
            change(r);
            print(s);
            o as mut Field = Field { text = "{3} old" };
            r2 as MutRef<string> = o.text.mut_ref();
            r2 = "{4} local";
            print(o.text);
        }
        "#,
        "2 new\n4 local\n",
    );
}

#[test]
fn whole_writes_through_record_and_enum_references() {
    three_ways(
        r#"
        struct Pair { text as string; items as List<int>; }
        enum Choice { Text(value as string), None }
        change(r as MutRef<Pair>, e as MutRef<Choice>) {
            r = Pair { text = "{2} new", items = [9, 8] };
            e = Choice::Text { value = "{4} new" };
        }
        main() {
            p as mut Pair = Pair { text = "{1} old", items = [0] };
            c as mut Choice = Choice::Text { value = "{3} old" };
            r as MutRef<Pair> = p.mut_ref();
            e as MutRef<Choice> = c.mut_ref();
            change(r, e);
            print("{p.text} {p.items[0]} {c}");
        }
        "#,
        "2 new 9 Choice::Text { value = \"4 new\" }\n",
    );
}

#[test]
fn whole_writes_through_optional_references() {
    three_ways(
        r#"
        change(r as MutRef<~string>) {
            r = "{2} new";
        }
        set(r as MutRef<~string>, v as ~string) {
            r = v;
        }
        missing(id as int) as ~string {
            id.when { |i| i == 1 }.or_return()~;
            return "present";
        }
        main() {
            s as mut ~string = "{1} old";
            r as MutRef<~string> = s.mut_ref();
            change(r);
            print(s.or("none"));
            r2 as MutRef<~string> = s.mut_ref();
            v as ~string = "{3} new";
            set(r2, v);
            print(s.or("none"));
            r3 as MutRef<~string> = s.mut_ref();
            set(r3, missing(0));
            print(s.or("none"));
        }
        "#,
        "2 new\n3 new\nnone\n",
    );
}

#[test]
fn whole_writes_through_list_map_and_entity_references() {
    three_ways(
        r#"
        entity Node { value as string; }
        change(l as MutRef<List<int>>, m as MutRef<Map<int, int>>,
               n as MutRef<Node>) {
            l = [9, 9];
            l.push(8);
            m = Map();
            m.put(1, 2);
            n = Node { value = "{2} new" };
            print(n.value);
        }
        main() {
            l as mut List<int> = [0];
            m as mut Map<int, int> = Map();
            m.put(0, 1);
            n as mut Node = Node { value = "{1} old" };
            lr as MutRef<List<int>> = l.mut_ref();
            mr as MutRef<Map<int, int>> = m.mut_ref();
            nr as MutRef<Node> = n.mut_ref();
            change(lr, mr, nr);
            print("{l[0]} {l[2]} {m.get(0).or(0)}");
            print("{m.get(1).or(0)} {n.value}");
        }
        "#,
        "2 new\n9 8 0\n2 2 new\n",
    );
}

#[test]
fn whole_writes_through_references_to_collection_elements() {
    three_ways(
        r#"
        replace(r as MutRef<List<int>>) {
            r = [9];
        }
        main() {
            lists as mut List<List<int>> = [[1]];
            lr as MutRef<List<int>> = lists[0].mut_ref();
            replace(lr);
            print(lists[0][0]);
            table as mut Map<string, List<int>> = Map();
            table.put("{1} key", [2]);
            mr as MutRef<List<int>> = table["{1} key"].mut_ref();
            replace(mr);
            print(table["{1} key"][0]);
        }
        "#,
        "9\n9\n",
    );
}

#[test]
fn a_boxed_field_is_read_and_written_through_references() {
    three_ways(
        r#"
        struct Node {
            value as int;
            next as mut ~Node;
        }
        show(r as MutRef<Node>) {
            print("{r.next?.value.or(0)}");
            r.next = Node { value = 5, next~ };
            print("{r.next?.value.or(0)}");
        }
        look(r as Ref<Node>) {
            print("{r.next?.value.or(0)}");
        }
        main() {
            tail as Node = Node { value = 2, next~ };
            head as mut Node = Node { value = 1, next = tail };
            hr as MutRef<Node> = head.mut_ref();
            show(hr);
            print("{head.next?.value.or(0)}");
            rr as Ref<Node> = head.ref();
            look(rr);
            print("{head.value}");
        }
        "#,
        "2\n5\n5\n5\n1\n",
    );
}

#[test]
fn an_entity_field_is_not_heap_boxed() {
    three_ways(
        r#"
        entity Node {
            value as int;
            next as mut ~Node;
        }
        main() {
            head as mut Node = Node { value = 1, next~ };
            head.next = Node { value = 2, next~ };
            r as MutRef<~Node> = head.next.mut_ref();
            r = Node { value = 3, next~ };
            print("{head.next?.value.or(0)}");
        }
        "#,
        "3\n",
    );
}

#[test]
fn a_reference_to_a_boxed_field_value_is_allowed() {
    three_ways(
        r#"
        struct Node {
            value as int;
            next as mut ~Node;
        }
        main() {
            tail as Node = Node { value = 2, next~ };
            head as Node = Node { value = 1, next = tail };
            r as Ref<~Node> = head.next.ref();
            v as int = r.then { |n| n.value }.or(0);
            print("{v}");
        }
        "#,
        "2\n",
    );
}

#[test]
fn a_mutable_reference_to_a_boxed_field_is_refused() {
    let source = Source::new(r#"
        struct Node { value as int; next as mut ~Node; }
        change(r as MutRef<~Node>) {
            r = Node { value = 3, next~ };
        }
        main() {
            tail as Node = Node { value = 2, next~ };
            head as mut Node = Node { value = 1, next = tail };
            r as MutRef<~Node> = head.next.mut_ref();
            change(r);
            print("{head.next?.value.or(0)}");
        }
    "#);
    for command in ["check", "run", "llvm", "jit", "build"] {
        let out = source.compiler(command);
        let said = String::from_utf8_lossy(&out.stderr);
        assert!(!out.status.success(), "{command}: {out:?}");
        assert!(said.contains("E5029"), "{said}");
        assert!(
            said.contains(
                "a recursive heap-boxed field has no slot address"
            ),
            "{said}"
        );
    }
}

#[test]
fn nested_boxed_field_reads_through_references_agree_three_ways() {
    three_ways(
        r#"
        struct Node {
            value as int;
            next as mut ~Node;
        }
        show_mut(r as MutRef<Node>) {
            print("{r.next?.next?.value.or(0)}");
        }
        show_ref(r as Ref<Node>) {
            print("{r.next?.next?.value.or(0)}");
        }
        main() {
            a as mut Node = Node { value = 1, next~ };
            am as MutRef<Node> = a.mut_ref();
            show_mut(am);
            ar as Ref<Node> = a.ref();
            show_ref(ar);
            b as mut Node = Node {
                value = 1,
                next = Node { value = 2, next~ },
            };
            bm as MutRef<Node> = b.mut_ref();
            show_mut(bm);
            br as Ref<Node> = b.ref();
            show_ref(br);
            c as mut Node = Node {
                value = 1,
                next = Node {
                    value = 2,
                    next = Node { value = 3, next~ },
                },
            };
            cm as MutRef<Node> = c.mut_ref();
            show_mut(cm);
            cr as Ref<Node> = c.ref();
            show_ref(cr);
        }
        "#,
        "0\n0\n0\n0\n3\n3\n",
    );
}

#[test]
fn nested_match_patterns_check_immediate_owner_for_boxed_fields() {
    for ref_kind in ["MutRef<Outer>", "Ref<Outer>"] {
        let call = if ref_kind.starts_with("Mut") {
            "mut_ref"
        } else {
            "ref"
        };
        let code = format!(
            r#"
            enum Tree {{ Nil, Node(left as ~Tree), }}
            enum Outer {{ Wrap(tree as Tree), }}
            main() {{
                t as mut Outer = Outer::Wrap {{
                    tree = Tree::Node {{ left = Tree::Nil }},
                }};
                r as {ref_kind} = t.{call}();
                n as int = match r {{
                    Outer::Wrap(Tree::Node(left)) => 1,
                    _ => 0,
                }};
                print("{{n}}");
            }}
            "#
        );
        let source = Source::new(&code);
        for command in ["check", "run", "jit", "build"] {
            let out = source.compiler(command);
            let said = String::from_utf8_lossy(&out.stderr);
            assert!(
                !out.status.success(),
                "{ref_kind}/{command}: {out:?}"
            );
            assert!(
                said.contains("E5029"),
                "{ref_kind}/{command}: {said}"
            );
        }
    }
    let entity_nested = Source::new(
        r#"
        struct Root { part as Part; }
        entity Part { back as ~Root; }
        main() {
            s as Root = Root { part = Part { back~ } };
            r as Ref<Root> = s.ref();
            n as int = match r {
                Root { part = Part { back } } => 1,
                _ => 0,
            };
            print("{n}");
        }
        "#,
    );
    let checked = entity_nested.compiler("check");
    assert!(
        checked.status.success(),
        "{}",
        String::from_utf8_lossy(&checked.stderr)
    );
}

#[test]
fn generic_specialization_refuses_boxed_field_address() {
    let cases = [
        r#"
        struct Link<T> { next as mut ~T; }
        struct Node { value as int; link as mut Link<Node>; }
        edit<T>(link as MutRef<Link<T>>) {
            _r as MutRef<~T> = link.next.mut_ref();
        }
        main() {
            n as mut Node = Node {
                value = 1,
                link = Link { next~ },
            };
            r as MutRef<Link<Node>> = n.link.mut_ref();
            edit(r);
        }
        "#,
        r#"
        struct Link<T> { next as mut ~T; }
        struct Node { value as int; link as mut Link<Node>; }
        addr<T>(link as mut Link<T>) {
            _p as *mut ~T = &mut link.next;
        }
        main() {
            l as mut Link<Node> = Link { next~ };
            addr(l);
        }
        "#,
        r#"
        struct Link<T> { next as mut ~T; }
        struct Node { value as int; link as mut Link<Node>; }
        peek<T>(link as Ref<Link<T>>) as int {
            return match link {
                Link { next } => 1,
                _ => 0,
            };
        }
        main() {
            n as Node = Node {
                value = 1,
                link = Link { next~ },
            };
            r as Ref<Link<Node>> = n.link.ref();
            print("{peek(r)}");
        }
        "#,
    ];
    for code in cases {
        let source = Source::new(code);
        for command in ["check", "run", "jit", "build"] {
            let out = source.compiler(command);
            let said = String::from_utf8_lossy(&out.stderr);
            assert!(!out.status.success(), "{command}: {out:?}");
            assert!(said.contains("E5029"), "{command}: {said}");
        }
    }
    three_ways(
        r#"
        struct Link<T> { next as mut ~T; }
        set_next<T>(link as MutRef<Link<T>>, v as T) {
            r as MutRef<~T> = link.next.mut_ref();
            r = v;
        }
        main() {
            l as mut Link<string> = Link { next~ };
            r as MutRef<Link<string>> = l.mut_ref();
            set_next(r, "ok");
            print(l.next.or("no"));
        }
        "#,
        "ok\n",
    );
}
