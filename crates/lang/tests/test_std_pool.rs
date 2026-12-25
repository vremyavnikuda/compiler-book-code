#![cfg(any(target_os = "linux", all(windows, target_env = "msvc")))]

#[path = "support/cells.rs"]
mod cells;

use cells::{run_compiler, three_ways};
use std::process::Output;

fn said(output: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    )
}

const RING: &str = r#"use std::pool;

struct Node {
    name as string;
    xs as List<int>;
    value as mut int;
    next as mut ~pool::Handle<Node>;
}

keep(h as pool::Handle<Node>) as pool::Handle<Node> (pure) {
    return h.duplicate();
}

bump(n as MutRef<Node>) {
    n.value = n.value + 1;
}

main() {
    p as mut pool::Pool<Node> = pool::Pool();
    a as pool::Handle<Node> = p.insert(Node {
        name = "a", xs = [1, 2], value = 10, next~,
    }).or_stop("a");
    b as pool::Handle<Node> = p.insert(Node {
        name = "b", xs = [3], value = 20, next = a.duplicate(),
    }).or_stop("b");
    b2 as pool::Handle<Node> = b.duplicate();
    p.with_mut(a.duplicate(), capture(b2) (n as MutRef<Node>) {
        n.next = b2.duplicate();
    }).or_stop("link");
    p.with_mut(keep(a.duplicate()), bump).or_stop("bump a");
    p.with_mut(keep(b.duplicate()), bump).or_stop("bump b");
    view as Ref<pool::Pool<Node>> = p.ref();
    h as mut pool::Handle<Node> = keep(a.duplicate());
    for _step in 0..3 {
        nxt as pool::Handle<Node> = pool::inspect(
            view, keep(h.duplicate()),
            (n as Ref<Node>) as pool::Handle<Node> {
                print("{n.name.copy()} {n.value} {n.xs.len()}");
                link as Ref<~pool::Handle<Node>> = n.next.ref();
                return link.then { |q| q.duplicate() }
                    .or_stop("next");
            },
        ).or_stop("look");
        h = nxt;
    }
    print("len {p.len()}");
}"#;

#[test]
fn a_pool_handle_keeps_a_recursive_field_on_the_record() {
    let src = r#"use std::pool;

struct Node {
    parent as mut ~pool::Handle<Node>;
}

main() {
    p as mut pool::Pool<Node> = pool::Pool();
    root as pool::Handle<Node> = p.insert(
        Node { parent~ },
    ).or_stop("root");
    mid as pool::Handle<Node> = p.insert(
        Node { parent = root.duplicate() },
    ).or_stop("mid");
    done as bool = p.with_mut(
        mid.duplicate(), capture(root) (n as MutRef<Node>) {
            r as MutRef<~pool::Handle<Node>> = n.parent.mut_ref();
            r = root.duplicate();
        },
    ).or_stop("edit");
    print("{done}");
}"#;
    let out = three_ways(src, 0);
    assert_eq!(String::from_utf8_lossy(&out.stdout), "true\n");
}

#[test]
fn a_ring_of_owning_nodes_agrees_three_ways() {
    let out = three_ways(RING, 0);
    let text = String::from_utf8_lossy(&out.stdout);
    assert_eq!(text, "a 11 2\nb 21 1\na 11 2\nlen 2\n");
}

const PARENT: &str = r#"use std::pool;

struct Node {
    name as string;
    parent as ~pool::Handle<Node>;
}

parent_of(
    pool as Ref<pool::Pool<Node>>, h as pool::Handle<Node>,
) as ~pool::Handle<Node> {
    return pool::inspect(
        pool, h, (n as Ref<Node>) as pool::Handle<Node> {
            print(n.name.copy());
            link as Ref<~pool::Handle<Node>> = n.parent.ref();
            return link.then { |q| q.duplicate() }.or_stop("top");
        },
    );
}

main() {
    p as mut pool::Pool<Node> = pool::Pool();
    root as pool::Handle<Node> = p.insert(
        Node { name = "root", parent~ },
    ).or_stop("root");
    mid as pool::Handle<Node> = p.insert(
        Node { name = "mid", parent = root.duplicate() },
    ).or_stop("mid");
    leaf as pool::Handle<Node> = p.insert(
        Node { name = "leaf", parent = mid.duplicate() },
    ).or_stop("leaf");
    view as Ref<pool::Pool<Node>> = p.ref();
    up1 as pool::Handle<Node> = parent_of(view, leaf.duplicate())
        .or_stop("up1");
    up2 as pool::Handle<Node> = parent_of(view, up1)
        .or_stop("up2");
    rooted as bool = pool::inspect(
        view, up2, (n as Ref<Node>) as bool {
            print(n.name.copy());
            link as Ref<~pool::Handle<Node>> = n.parent.ref();
            return link.then { |_q| false }.or(true);
        },
    ).or_stop("root");
    assert rooted;
    print("len {p.len()}");
}"#;

#[test]
fn a_parent_link_agrees_three_ways() {
    let out = three_ways(PARENT, 0);
    let text = String::from_utf8_lossy(&out.stdout);
    assert_eq!(text, "leaf\nmid\nroot\nlen 3\n");
}

const STALE: &str = r#"use std::pool;

struct Node {
    value as mut int;
}

touch(n as MutRef<Node>) {
    n.value = 0;
}

show(n as Ref<Node>) as int {
    return n.value;
}

main() {
    p as mut pool::Pool<Node> = pool::Pool();
    h as pool::Handle<Node> = p.insert(
        Node { value = 7 },
    ).or_stop("h");
    print("removed {p.remove(h.duplicate()).or_stop("gone")}");
    print("has {p.has(h.duplicate())}");
    print("len {p.len()}");
    p.remove(h.duplicate()).or_else {
        print("remove {~}");
        false
    }~;
    p.with_mut(h.duplicate(), touch).or_else {
        print("with_mut {~}");
        false
    }~;
    view as Ref<pool::Pool<Node>> = p.ref();
    pool::inspect(view, h.duplicate(), show).or_else {
        print("inspect {~}");
        -1
    }~;
    main_aba();
    main_foreign();
}

struct Other {
    value as int;
}

main_aba() {
    p as mut pool::Pool<Other> = pool::Pool();
    old as pool::Handle<Other> = p.insert(
        Other { value = 1 },
    ).or_stop("old");
    view as Ref<pool::Pool<Other>> = p.ref();
    shown as int = pool::inspect(
        view, old.duplicate(), (n as Ref<Other>) as int {
            return n.value;
        },
    ).or_stop("shown");
    print("aba value {shown}");
    p.remove(old.duplicate()).or_stop("take");
    fresh as pool::Handle<Other> = p.insert(
        Other { value = 2 },
    ).or_stop("fresh");
    print("same {fresh == old}");
    print("old has {p.has(old.duplicate())}");
    print("fresh has {p.has(fresh.duplicate())}");
}

main_foreign() {
    a as mut pool::Pool<Other> = pool::Pool();
    b as mut pool::Pool<Other> = pool::Pool();
    ha as pool::Handle<Other> = a.insert(
        Other { value = 7 },
    ).or_stop("ha");
    hb as pool::Handle<Other> = b.insert(
        Other { value = 9 },
    ).or_stop("hb");
    print("equal {ha == hb}");
    print("b has a {b.has(ha.duplicate())}");
    b.remove(ha.duplicate()).or_else {
        print("foreign remove {~}");
        false
    }~;
    print("intact {b.len()}");
}"#;

#[test]
fn a_stale_handle_agrees_three_ways() {
    let out = three_ways(STALE, 0);
    let text = String::from_utf8_lossy(&out.stdout);
    let head = "removed true\nhas false\nlen 0\n";
    assert!(text.starts_with(head), "{text}");
    assert!(text.contains("remove R1023 StaleHandle"), "{text}");
    assert!(text.contains("with_mut R1023 StaleHandle"), "{text}");
    assert!(text.contains("inspect R1023 StaleHandle"), "{text}");
    assert!(text.contains("; получено: "), "{text}");
    assert!(text.contains("same false"), "{text}");
    assert!(text.contains("old has false"), "{text}");
    assert!(text.contains("fresh has true"), "{text}");
    assert!(text.contains("equal false"), "{text}");
    assert!(text.contains("b has a false"), "{text}");
    assert!(text.contains("foreign remove R1023 \
                           StaleHandle"), "{text}");
}

const CHURN: &str = r#"use std::pool;

struct Node {
    name as string;
    xs as List<int>;
}

main() {
    p as mut pool::Pool<Node> = pool::Pool();
    kept as mut List<pool::Handle<Node>> = [];
    for i in 0..6 {
        h as pool::Handle<Node> = p.insert(
            Node { name = "узел", xs = [i, i + 1] },
        ).or_stop("insert");
        if i % 2 == 0 {
            kept.push(h.duplicate());
        } else {
            p.remove(h.duplicate()).or_stop("remove");
        }
        print("step {i} len {p.len()}");
    }
    first as pool::Handle<Node> = kept.first().or_stop("keep");
    view as Ref<pool::Pool<Node>> = p.ref();
    pool::inspect(view, first.duplicate(), (n as Ref<Node>) as int {
        print("name {n.name.copy()}");
        print("xs {n.xs.at(0).or(-1)} {n.xs.len()}");
        return n.xs.len();
    }).or_stop("look")~;
    print("kept {p.len()}");
    p.remove(first.duplicate()).or_stop("drop");
    print("after remove {p.len()}");
}"#;

#[test]
fn owning_nodes_churn_without_leaks() {
    let out = three_ways(CHURN, 0);
    let text = String::from_utf8_lossy(&out.stdout);
    assert_eq!(
        text,
        "step 0 len 1\nstep 1 len 1\nstep 2 len 2\n\
         step 3 len 2\nstep 4 len 3\nstep 5 len 3\n\
         name узел\nxs 0 2\nkept 3\nafter remove 2\n"
    );
}

const USER_TEST: &str = "use std::pool;

main() {
    p as pool::Pool<List<int>> = pool::Pool();
    print(p.len());
}

test a_full_generation_is_retired {
    assert true;
}";

#[test]
fn a_user_test_does_not_clash_with_the_library() {
    let out = run_compiler("test", USER_TEST);
    assert!(out.status.success(), "{out:?}");
    let text = String::from_utf8_lossy(&out.stdout);
    assert!(!text.contains("E3002"), "{text}");
    assert_eq!(text.matches(": ok").count(), 1, "{text}");
    assert!(text.contains("checks: 1, mismatched: 0"), "{text}");
}

fn prepared(
    text: &str,
) -> (
    lang_diagnostics::SourceFile,
    lang_tree::Program,
    lang_check::CheckArtifact,
) {
    let mut sink = lang_diagnostics::Sink::new();
    let file = lang_diagnostics::SourceFile::new(0, "проба", text);
    let tokens = lang_lexer::Lexer::new(&file, &mut sink).tokenize();
    let program = lang_parser::parse(tokens, &mut sink);
    let prepared = lang::prepare(&program, &mut sink)
        .unwrap_or_else(|| panic!("{:?}", sink.diagnostics()));
    (file, program, prepared.checked)
}

const GENERATION: &str = r#"struct Edge {
    value as mut int;
}

edit(n as MutRef<Edge>) {
    n.value = n.value + 1;
}

show(n as Ref<Edge>) as int {
    return n.value;
}

check_stale(tag as string, cause as string) {
    text as Ref<string> = cause.ref();
    assert utf8_char_at(text, 0).or('?') == 'R';
    assert utf8_char_at(text, 1).or('?') == '1';
    assert utf8_char_at(text, 2).or('?') == '0';
    assert utf8_char_at(text, 3).or('?') == '2';
    assert utf8_char_at(text, 4).or('?') == '3';
    assert utf8_char_at(text, 5).or('?') == ' ';
    assert utf8_char_at(text, 6).or('?') == 'S';
    print("{tag} {cause}");
}

main() {
    p as mut Pool<Edge> = Pool();
    p.insert(Edge { value = 0 })~;
    p.slots[0].generation = 4294967294;
    pen as Handle<Edge> = Handle {
        pool_id = p.id,
        bits = 4294967294,
    };
    assert p.has(pen.duplicate());
    assert p.remove(pen.duplicate()).or(false);
    assert p.slots[0].generation == 4294967295;
    assert !p.has(pen.duplicate());
    again as Handle<Edge> = p.insert(
        Edge { value = 1 },
    ).or_stop("again");
    assert p.slots.len() == 1;
    assert p.slots[0].generation == 4294967295;
    assert p.has(again.duplicate());
    assert p.remove(again.duplicate()).or(false);
    assert p.slots[0].generation == 0;
    assert !p.has(again.duplicate());
    fresh as Handle<Edge> = p.insert(
        Edge { value = 2 },
    ).or_stop("fresh");
    assert p.slots.len() == 2;
    assert p.has(fresh.duplicate());
    assert !p.remove(again.duplicate()).or_else {
        check_stale("retired", "{~}");
        false
    };
    zero as Handle<Edge> = Handle {
        pool_id = p.id,
        bits = 0,
    };
    assert !p.has(zero.duplicate());
    assert !p.remove(zero.duplicate()).or_else {
        check_stale("zero", "{~}");
        false
    };
    assert !p.with_mut(zero.duplicate(), edit).or_else {
        check_stale("zero edit", "{~}");
        false
    };
    pview as Ref<Pool<Edge>> = p.ref();
    assert inspect(pview, zero.duplicate(), show).or_else {
        check_stale("zero look", "{~}");
        -1
    } == -1;
    far as Handle<Edge> = Handle {
        pool_id = p.id,
        bits = 21474836481,
    };
    assert !p.has(far.duplicate());
    assert !p.remove(far.duplicate()).or_else {
        check_stale("far", "{~}");
        false
    };
    q as mut Pool<Edge> = Pool();
    empty as Handle<Edge> = Handle {
        pool_id = q.id,
        bits = 1,
    };
    assert !q.has(empty.duplicate());
    assert !q.remove(empty.duplicate()).or_else {
        check_stale("empty", "{~}");
        false
    };
    assert !q.with_mut(empty.duplicate(), edit).or_else {
        check_stale("empty edit", "{~}");
        false
    };
    qview as Ref<Pool<Edge>> = q.ref();
    assert inspect(qview, empty.duplicate(), show).or_else {
        check_stale("empty look", "{~}");
        -1
    } == -1;
    assert p.len() == 1;
}"#;

#[test]
fn a_full_generation_is_retired_on_both_paths() {
    let source = format!(
        "{}\n{}",
        include_str!("../../../std/pool.lang"),
        GENERATION,
    );
    let (file, program, checked) = prepared(&source);
    let mut out = Vec::new();
    lang_interp::run(&program, &mut out).expect("обход без аварий");
    let tags = [
        "retired",
        "zero",
        "zero edit",
        "zero look",
        "far",
        "empty",
        "empty edit",
        "empty look",
    ];
    assert_eq!(out.len(), tags.len(), "{out:?}");
    for (line, tag) in out.iter().zip(tags) {
        let want = format!("{tag} R1023 StaleHandle");
        assert!(
            line.starts_with(&want),
            "got `{line}`, want `{want}`"
        );
    }
    assert_eq!(lang_runtime::outstanding(), 0, "блоки остались");
    lang::run_native("probe", &program, &checked, &[file])
        .expect("машинный код без утечек");
    assert_eq!(lang_runtime::outstanding(), 0, "блоки остались");
}

const MIXED_TYPES: &str = "use std::pool;

struct Left {
    n as int;
}

struct Right {
    n as int;
}

main() {
    l as mut pool::Pool<Left> = pool::Pool();
    r as mut pool::Pool<Right> = pool::Pool();
    hl as pool::Handle<Left> = l.insert(Left { n = 1 })
        .or_stop(\"l\");
    hr as pool::Handle<Right> = r.insert(Right { n = 2 })
        .or_stop(\"r\");
    print(hl == hr);
    r.remove(hl)~;
}";

#[test]
fn handles_of_different_types_do_not_mix() {
    let out = said(&run_compiler("check", MIXED_TYPES));
    assert!(out.contains("E4018"), "{out}");
    assert!(out.contains("E4001"), "{out}");
}

const PRIVATE_LITERAL: &str = "use std::pool;

struct Node {
    value as int;
}

main() {
    h as pool::Handle<Node> = pool::Handle {
        pool_id = 1,
        bits = 0,
    };
}";

#[test]
fn a_handle_literal_is_closed() {
    let out = said(&run_compiler("check", PRIVATE_LITERAL));
    assert!(out.contains("E8003"), "{out}");
    assert!(out.contains("pool_id"), "{out}");
    assert!(out.contains("bits"), "{out}");
}

const PRIVATE_ID: &str = "use std::pool;

struct Node {
    value as mut int;
}

main() {
    p as mut pool::Pool<Node> = pool::Pool();
    h as pool::Handle<Node> = p.insert(
        Node { value = 1 },
    ).or_stop(\"h\");
    print(h.pool_id);
}";

#[test]
fn a_handle_pool_id_is_closed() {
    let out = said(&run_compiler("check", PRIVATE_ID));
    assert!(out.contains("E8003"), "{out}");
    assert!(out.contains("pool_id"), "{out}");
}

#[test]
fn a_handle_bits_are_closed() {
    let source = PRIVATE_ID.replace("h.pool_id", "h.bits");
    let out = said(&run_compiler("check", &source));
    assert!(out.contains("E8003"), "{out}");
    assert!(out.contains("bits"), "{out}");
}

const DEAL: &str = "use std::pool;

struct Node {
    value as int;
}

cell Holder {
    n as mut int = 0;

    make() as State {
        State { n = 0 }
    }

    atomic attempt() {
        p as mut pool::Pool<Node> = pool::Pool();
        p.len()~;
    }
}

main() {
    h as Cell<Holder> = create Holder();
    h.post().attempt();
}";

#[test]
fn a_pool_cannot_be_made_in_a_deal() {
    let out = said(&run_compiler("check", DEAL));
    assert!(out.contains("E6007"), "{out}");
    assert!(out.contains("nondet"), "{out}");
}

const COST_FREE: &str = "use std::pool;

struct Node {
    value as int;
}

main() {
    p as mut pool::Pool<Node> = pool::Pool();
    h as pool::Handle<Node> = p.insert(
        Node { value = 1 },
    ).or_stop(\"h\");
    view as Ref<pool::Pool<Node>> = p.ref();
    pool::inspect(view, h.duplicate(), (n as Ref<Node>) as int {
        return n.value;
    })~;
}";

#[test]
fn cost_and_free_show_the_pool_work() {
    let cost = run_compiler("cost", COST_FREE);
    assert!(cost.status.success(), "{cost:?}");
    let out = said(&cost);
    assert!(out.contains("std/pool.lang:"), "{out}");
    assert!(out.contains("allocation"), "{out}");
    assert!(out.contains("indirection"), "{out}");
    let freed = run_compiler("free", COST_FREE);
    assert!(freed.status.success(), "{freed:?}");
    let out = said(&freed);
    assert!(out.contains("free p#"), "{out}");
    assert!(out.contains("block 0"), "{out}");
}

const SCALAR_POOL: &str = r#"use std::pool;

main() {
    p as mut pool::Pool<int> = pool::Pool();
    h as pool::Handle<int> = p.insert(5).or_stop("insert");
    print("{p.has(h.duplicate())} {p.len()}");
    p.remove(h.duplicate()).or_stop("remove")~;
    print("{p.len()}");
}"#;

const FN_POOL: &str = r#"use std::pool;

inc(x as int) as int (pure) { x + 1 }

main() {
    p as mut pool::Pool<(int) as int> = pool::Pool();
    h as pool::Handle<(int) as int> =
        p.insert(inc).or_stop("insert");
    print("{p.has(h.duplicate())} {p.len()}");
    p.remove(h.duplicate()).or_stop("remove")~;
    print("{p.len()}");
}"#;

#[test]
fn a_scalar_pool_works_without_inspect() {
    let out = three_ways(SCALAR_POOL, 0);
    let text = String::from_utf8_lossy(&out.stdout);
    assert_eq!(text, "true 1\n0\n");
}

#[test]
fn a_function_pool_works_without_inspect() {
    let out = three_ways(FN_POOL, 0);
    let text = String::from_utf8_lossy(&out.stdout);
    assert_eq!(text, "true 1\n0\n");
}

#[test]
fn inspect_refuses_a_scalar_or_function_node() {
    for (node, value) in
        [("int", "1"), ("(int) as int", "inc")]
    {
        let source = format!(
            r#"use std::pool;
inc(x as int) as int (pure) {{ x + 1 }}
main() {{
    p as mut pool::Pool<{node}> = pool::Pool();
    h as pool::Handle<{node}> =
        p.insert({value}).or_stop("insert");
    view as Ref<pool::Pool<{node}>> = p.ref();
    pool::inspect(
        view, h.duplicate(), (v as Ref<{node}>) as int {{ 1 }},
    ).or_stop("look")~;
}}"#
        );
        let out = run_compiler("check", &source);
        assert!(!out.status.success(), "{out:?}");
        assert!(said(&out).contains("E5019"), "{}", said(&out));
    }
}
