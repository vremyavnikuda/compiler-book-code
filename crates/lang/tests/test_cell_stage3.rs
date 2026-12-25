#![cfg(any(target_os = "linux", all(windows, target_env = "msvc")))]

#[path = "support/cells.rs"]
mod cells;

use cells::{run_compiler, three_ways};
use std::path::Path;

#[test]
fn unused_deal_needs_no_trap_table() {
    let out = three_ways("cell C { atomic go() {} } main() {}", 0);
    assert!(out.stdout.is_empty());
}

const DEAL_WITH_CALL_VALUE: &str = r#"cell C {
    n as mut int = 0;
    make() as State { State { } }
    bump(v as int) mut { state.n = state.n + v; }
    atomic go(me as Addr<C>, cb as (int) as int (no_capture)) mut {
        emit me.bump(cb(1));
        state.n = cb(2);
    }
}

inc(x as int) as int (pure) { x + 1 }

main() {
    c as Cell<C> = create C();
    c.post().go(&c, inc);
}"#;

#[test]
fn an_emit_does_not_hide_a_call_of_a_value() {
    let out = run_compiler("check", DEAL_WITH_CALL_VALUE);
    assert!(!out.status.success(), "{out:?}");
    let text = format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr),
    );
    assert_eq!(
        text.matches("a call of a function value lacks \
                      `pure`").count(),
        2,
        "{text}"
    );
}

#[test]
fn a_pure_value_is_fine_in_a_deal_and_in_emit() {
    let source = DEAL_WITH_CALL_VALUE.replace(
        "cb as (int) as int (no_capture)",
        "cb as (int) as int (pure, no_capture)",
    );
    let out = run_compiler("check", &source);
    assert!(out.status.success(), "{out:?}");
}

#[test]
fn atomic_corpus_agrees_at_o2() {
    let base = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    for (path, code) in [
        ("examples/cell_atomic.lang", 0),
        ("probes/03_39_drain_discard_emit.lang", 0),
        ("probes/10_12_atomic_rollback.lang", 0),
        ("probes/10_13_emit_delivery.lang", 0),
        ("probes/34_bank_demo.lang", 0),
        ("probes/48_atomic_failure_no_emit.lang", 0),
        ("probes/48_atomic_fault_no_emit.lang", 101),
        ("probes/48_atomic_rolls_back_a_helper_failure.lang", 0),
    ] {
        let out = three_ways(&std::fs::read_to_string(base.join(path)).unwrap(), code);
        if code == 101 {
            assert!(out.stdout.is_empty());
        }
    }
}

#[test]
fn rollback_restores_owned_state_and_discards_owned_letters() {
    let out = three_ways(
        concat!(
            r#"entity Item {
    name as mut string;
    n as mut int;
    rename() mut {
        state.name = "changed";
        state.n += 5;
    }
}
cell Log {
    seen as mut int = 0;
    see(s as string, values as List<int>, item as Item, note as "#,
            r#"~string) mut {
        state.seen += 1;
        print("{s} {values} {item.name} {note.or("none")}");
    }
    count() as int { return state.seen; }
}
cell Catalog {
    items as mut Map<int, Item> = Map();
    names as mut List<string> = [];
    start() mut {
        state.items.put(1, Item { name = "original", n = 7 });
        state.names.push("first");
    }
    atomic change(log as Addr<Log>, keep as bool) as ~int mut {
        state.items[1].rename();
        state.items.put(2, Item { name = "added", n = 20 });
        state.names.push("second");
        emit "#,
            r#"log.see("letter {keep}", [1, 2], Item { name = "letter", n = 1 }, "note");
        result as int = 1;
        return result.when { |x| keep };
    }
    show() as string {
        return "{state.items[1].name} {state.items[1].n} "#,
            r#"{state.items.len()} {state.names}";
    }
}
main() {
    log as Cell<Log> = create Log();
    c as Cell<Catalog> = create Catalog();
    c.post().start();
    print(c.ask().change(&log, false).or(0));
    print(c.ask().show());
    print(log.ask().count());
    print(c.ask().change(&log, true).or(0));
    print(c.ask().show());
    print(log.ask().count());
}"#,
        ),
        0,
    );
    assert_eq!(
        out.stdout,
        b"0\noriginal 7 1 [\"first\"]\n0\nletter true [1, 2] letter note\n1\nchanged 12 2 [\"first\", \"second\"]\n1\n"
    );
}

#[test]
fn snapshots_follow_recursive_entities_and_boxed_variants() {
    let out = three_ways(
        concat!(
            r#"entity Node {
    value as int;
    next as ~Node;
}
struct Item {
    name as string;
    price as decimal;
}
enum Chain {
    Link(item as Item, next as ~Chain),
    End
}
cell Box {
    node as mut Node;
    chain as mut Chain;
    info as mut ~Item;
    nums as List<decimal>;
    make() as State {
        tail as Node = Node { value = 2, next~ };
        item as Item = Item { name = "first", price = 1.25d };
        State {
            node = Node { value = 1, next = tail },
            chain = Chain::Link {
                item = Item { name = "link", price = 2.50d },
                next = Chain::End
            },
            info = item,
            nums = [3.75d]
        }
    }
    atomic change(keep as bool) as ~int mut {
        state.node = Node { value = 9, next~ };
        state.chain = Chain::End;
        state.info = Item { name = "last", price = 4.00d };
        return state.node.value.when { |x| keep };
    }
    show() as string {
        link as Ref<Chain> = state.chain.ref();
        name_len as int = match link {
            Chain::Link(item, _) => item.name.len(),
            Chain::End => 0,
        };
        return "{name_len} {state.node.value} "#,
            r#"{state.node.next?.value.or(0)} "#,
            r#"{state.info?.price.or(0.00d)} {state.nums}";
    }
}
main() {
    box as Cell<Box> = create Box();
    print(box.ask().change(false).or(0));
    print(box.ask().show());
    print(box.ask().change(true).or(0));
    print(box.ask().show());
}"#,
        ),
        0,
    );
    assert_eq!(out.stdout, b"0\n4 1 2 1.25 [3.75]\n9\n0 9 0 4.00 [3.75]\n");
}

#[test]
fn self_letters_wait_in_fifo_and_direct_calls_have_separate_turns() {
    let out = three_ways(
        r#"cell Counter {
    n as mut int = 0;
    mark(digit as int) mut { state.n = state.n * 10 + digit; }
    atomic inner(keep as bool) as ~int mut {
        state.n = 5;
        return state.n.when { |x| keep };
    }
    atomic go(me as Addr<Counter>) as int mut {
        emit me.mark(2);
        state.inner(false).or(0)~;
        state.inner(true).or(0)~;
        emit me.mark(3);
        return state.n;
    }
    again(me as Addr<Counter>) as int mut { return state.go(me); }
    count() as int { return state.n; }
}
main() {
    c as Cell<Counter> = create Counter();
    print(c.ask().again(&c));
    print(c.ask().count());
}"#,
        0,
    );
    assert_eq!(out.stdout, b"5\n523\n");
}

#[test]
fn stale_addresses_are_checked_only_on_commit() {
    let source = r#"cell Log {
    mark() { print("delivered"); }
}
cell Sender {
    atomic send(log as Addr<Log>, keep as bool) as ~int {
        emit log.mark();
        result as int = 1;
        return result.when { |x| keep };
    }
    forward(log as Addr<Log>) as ~int {
        return state.send(log, true);
    }
}
main() {
    log as Cell<Log> = create Log();
    sender as Cell<Sender> = create Sender();
    addr as Addr<Log> = &log;
    log.drain();
    print(sender.ask().send(addr, false).or(0));
    COMMIT
}"#;
    assert_eq!(three_ways(&source.replace("COMMIT", ""), 0).stdout, b"0\n");
    for call in ["send(addr, true)", "forward(addr)"] {
        let source = source.replace("COMMIT", &format!("print(sender.ask().{call}.or(0));"));
        let out = three_ways(&source, 101);
        assert_eq!(out.stdout, b"0\n");
        assert!(String::from_utf8_lossy(&out.stderr).contains("R1009"));
    }
}

#[test]
fn rollback_preserves_the_absence_cause() {
    let out = three_ways(
        r#"cell Counter {
    n as mut int = 0;
    atomic go() as ~int mut {
        state.n = 5;
        answer as ~int = state.n.div(0);
        return answer;
    }
}
main() {
    c as Cell<Counter> = create Counter();
    print(c.ask().go().or_stop("rolled back"));
}"#,
        101,
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(stderr.contains("rolled back"), "{stderr}");
    assert!(stderr.contains("DivisionByZero"), "{stderr}");
}

#[test]
fn emit_in_nested_or_anonymous_function_is_rejected() {
    for source in [
        r#"cell Log { mark() { print("m"); } }
cell Sender {
    atomic make() as ~((Addr<Log>) as int (no_capture)) mut {
        f as (Addr<Log>) as int (no_capture) =
            (l as Addr<Log>) as int { emit l.mark(); return 1; };
        return f.when { |g| true };
    }
}
main() {}"#,
        r#"cell Log { mark() { print("m"); } }
cell Sender {
    atomic make() as ~((Addr<Log>) as int (no_capture)) mut {
        step(l as Addr<Log>) as int { emit l.mark(); return 1; }
        f as (Addr<Log>) as int (no_capture) = step;
        return f.when { |g| true };
    }
}
main() {}"#,
    ] {
        let out = run_compiler("check", source);
        assert!(!out.status.success(), "{out:?}\n{source}");
        let stderr = String::from_utf8_lossy(&out.stderr);
        assert!(stderr.contains("E6009"), "{stderr}\n{source}");
    }
}

#[test]
fn readonly_optional_deal_skips_state_clone() {
    let source = r#"cell Log {
    seen as mut int = 0;
    mark() mut { state.seen += 1; }
    count() as int { return state.seen; }
}
cell Reader {
    names as mut List<string> = ["a", "b"];
    atomic peek(log as Addr<Log>, keep as bool) as ~int {
        emit log.mark();
        return state.names.len().when { |n| keep };
    }
}
main() {
    log as Cell<Log> = create Log();
    r as Cell<Reader> = create Reader();
    print(r.ask().peek(&log, false).or(0));
    print(log.ask().count());
    print(r.ask().peek(&log, true).or(0));
    print(log.ask().count());
}"#;
    let ir = run_compiler("llvm", source);
    assert!(ir.status.success(), "{ir:?}");
    let text = String::from_utf8_lossy(&ir.stdout);
    assert!(!text.contains("lang_clone_"), "{text}");
    let out = three_ways(source, 0);
    assert_eq!(out.stdout, b"0\n0\n2\n1\n");
}
