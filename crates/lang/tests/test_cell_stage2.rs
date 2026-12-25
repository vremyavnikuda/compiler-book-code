#![cfg(any(target_os = "linux", all(windows, target_env = "msvc")))]

#[path = "support/cells.rs"]
mod cells;

use cells::three_ways;
use std::path::Path;

#[test]
fn cell_queue_corpus_agrees_at_o2() {
    let base = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
    for path in [
        "examples/cell_message.lang",
        "examples/cell_moved_inside.lang",
        "examples/cell_queue.lang",
        "probes/12_cell_counter.lang",
        "probes/13_cell_store.lang",
        "probes/36_fibonacci_cell.lang",
        "probes/36_recursive_enum_cell.lang",
        "probes/46_ask_optional.lang",
        "probes/49_cell_addr_b1.lang",
        "probes/49_cell_owner_move_c4.lang",
        "probes/49_cell_ring_b2.lang",
        "probes/main.lang",
    ] {
        three_ways(&std::fs::read_to_string(base.join(path)).unwrap(), 0);
    }
}

#[test]
fn stopped_and_busy_cells_report_the_same_fault() {
    let base = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../probes");
    for path in [
        "10_11_drain.lang",
        "49_cell_addr_stopped_e1.lang",
        "49_cell_addr_reused_e2.lang",
    ] {
        let out = three_ways(
            &std::fs::read_to_string(base.join(path)).unwrap(),
            101,
        );
        assert!(String::from_utf8_lossy(&out.stderr).contains("R1009"));
    }
    let out = three_ways(
        r#"cell C {
    n as int = 4;
    value() as int { return state.n; }
    again(me as Addr<C>) as int { return me.ask().value(); }
}
main() {
    c as Cell<C> = create C();
    print("started");
    print(c.ask().again(&c));
}"#,
        101,
    );
    assert!(String::from_utf8_lossy(&out.stderr).contains("R1008"));
}

#[test]
fn a_captured_address_can_read_until_the_cell_stops() {
    let text = r#"cell C {
    n as int = 7;
    get() as int { return state.n; }
}
main() {
    c as Cell<C> = create C();
    a as Addr<C> = &c;
    read as () as int = capture(a) () as int { a.ask().get() };
    print("{read()}");
    c.drain();
    print("{read()}");
}"#;
    let out = three_ways(text, 101);
    assert_eq!(out.stdout, b"7\n");
    assert!(String::from_utf8_lossy(&out.stderr).contains("R1009"));
}

#[test]
fn the_handler_counts_as_a_call_at_the_message_site() {
    for message in ["a.post().touch();", "print(a.ask().get());"] {
        let text = format!(
            "cell C {{
    n as int = 3;
    touch() {{ print(state.n); }}
    get() as int {{ return state.n; }}
}}
visit(a as Addr<C>, n as int) {{
    if n > 0 {{
        visit(a, n - 1);
    }} else {{
        {message}
    }}
}}
main() {{
    c as Cell<C> = create C();
    visit(&c, 118);
}}"
        );
        let out = three_ways(&text, 101);
        assert!(String::from_utf8_lossy(&out.stderr).contains("R1003"));
    }
}

#[test]
fn ask_returns_a_packed_value_and_finishes_its_fifo() {
    let out = three_ways(
        concat!(
            r#"struct Packet {
    wide as i128;
    price as decimal;
    text as string;
}
cell C {
    seen as mut int = 0;
    later(flag as bool, wide as i128, price as decimal, item as "#,
            r#"Packet) mut {
        state.seen += 1;
        print("{state.seen} {flag} {wide} {price} {item}");
    }
    send(me as Addr<C>) as Packet {
        wide as i128 = 18446744073709551616;
        price as decimal = 12.50d;
        me.post().later(true, wide, price, Packet { wide = wide, "#,
            r#"price = price, text = "one" });
        me.post().later(false, wide, price, Packet { wide = wide, "#,
            r#"price = price, text = "two" });
        return Packet { wide = wide, price = price, text = "answer" };
    }
    count() as int { return state.seen; }
}
main() {
    c as Cell<C> = create C();
    print("{c.ask().send(&c)}");
    print("{c.ask().count()}");
}"#,
        ),
        0,
    );
    let stdout = String::from_utf8(out.stdout).unwrap();
    let lines: Vec<_> = stdout.lines().collect();
    let first = "1 true 18446744073709551616 12.50 ";
    let second = "2 false 18446744073709551616 12.50 ";
    assert!(lines[0].starts_with(first));
    assert!(lines[1].starts_with(second));
    assert!(lines[2].ends_with("text = \"answer\" }"));
    assert_eq!(lines[3], "2");
}

#[test]
fn address_show_preserves_type_slot_and_generation() {
    let out = three_ways(
        r#"cell C { n as int = 0; }
struct Box { a as Addr<C>; }
main() {
    c as Cell<C> = create C();
    a as Addr<C> = &c;
    print("{a}");
    c.drain();
    newer as Cell<C> = create C();
    b as Addr<C> = &newer;
    both as List<Addr<C>> = [a, b];
    print("{both}");
    maybe as ~Addr<C> = b;
    box as Box = Box { a = maybe.or(a) };
    print("{box}");
}"#,
        0,
    );
    assert_eq!(
        out.stdout,
        b"Addr<C>(0:1)\n[Addr<C>(0:1), Addr<C>(0:2)]\n\
          Box { a = Addr<C>(0:2) }\n"
    );
}
