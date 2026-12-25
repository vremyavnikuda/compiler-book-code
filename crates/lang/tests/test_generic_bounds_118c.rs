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

fn failed(text: &str, code: &str) -> String {
    let out = run_compiler("check", text);
    let text = said(&out);
    assert!(!out.status.success(), "expected {code}: {text}");
    assert!(text.contains(code), "expected {code}: {text}");
    text
}

const ORDERED: &str = r#"
min<T: ordered>(a as T, b as T) as T (pure) {
    if a < b { return a; }
    return b;
}

max<T: ordered>(a as T, b as T) as T (pure) {
    if a > b { return a; }
    return b;
}

clamp<T: ordered>(
    x as T, low as T, high as T,
) as ~T (pure, requires(low <= high)) {
    if x < low { return low; }
    if x > high { return high; }
    return x;
}

relay<T: ordered>(a as T, b as T) as T (pure) {
    return min(a, b);
}

same<T: ordered>(a as T, b as T) as bool (pure) {
    return a == b;
}
"#;

#[test]
fn ordered_works_for_every_ordered_type() {
    let text = format!(
        "{ORDERED}
main() {{
    print(\"{{min(2, 3)}} {{max(2, 3)}} {{relay(2, 3)}}\");
    print(\"{{min(\"b\", \"a\")}} {{max(\"b\", \"a\")}}\");
    print(\"{{clamp(5, 0, 3).or(-1)}}\");
    print(\"{{clamp(\"bb\", \"aa\", \"cc\").or(\"x\")}}\");
    print(\"{{min('b', 'a')}} {{clamp('b', 'a', 'c').or('x')}}\");
    print(\"{{same(\"a\", \"a\")}} {{same(1, 2)}}\");
}}
"
    );
    three_ways(&text, 0);
}

#[test]
fn ordered_covers_i8_char_and_decimal() {
    let text = format!(
        "{ORDERED}
main() {{
    x as i8 = 5;
    y as i8 = 2;
    c as char = 'b';
    d as char = 'a';
    print(\"{{min(x, y)}} {{max(x, y)}}\");
    print(\"{{min(c, d)}} {{clamp(5d, 0d, 3d).or(-1d)}}\");
}}
"
    );
    three_ways(&text, 0);
}

#[test]
fn ordered_rejects_a_record_at_the_call() {
    let text = format!(
        "{ORDERED}
struct Point {{ x as int; }}
main() {{
    p as Point = Point {{ x = 1 }};
    print(\"{{min(p, p).x}}\");
}}
"
    );
    let text = failed(&text, "E4019");
    assert!(text.contains("`Point` is not ordered"), "{text}");
    assert!(text.contains("<T: ordered>"), "{text}");
}

#[test]
fn a_generic_body_without_the_bound_is_rejected_once() {
    let text = r#"
min<T: ordered>(a as T, b as T) as T (pure) {
    if a < b { return a; }
    return b;
}

relay<T>(a as T, b as T) as T (pure) {
    return min(a, b);
}

main() {}
"#;
    let text = failed(text, "E4019");
    assert!(text.contains("`T` is not ordered"), "{text}");
}

const EQUATABLE: &str = r#"
struct Box<T> { value as T; }
struct Tag<T> { n as int; }

same<T: equatable>(a as T, b as T) as bool (pure) {
    return a == b;
}

same_box<T: equatable>(
    a as Box<T>, b as Box<T>,
) as bool (pure) {
    return a == b;
}

same_tag<T>(a as Tag<T>, b as Tag<T>) as bool (pure) {
    return a == b;
}

any_span<T>(a as Span<T>, b as Span<T>) as bool (pure) {
    return a == b;
}

any_opt_span<T>(
    a as ~Span<T>, b as ~Span<T>,
) as bool (pure) {
    return a == b;
}

same_opt<T: equatable>(a as ~T, b as ~T) as bool (pure) {
    return a == b;
}

same_list<T: equatable>(
    a as List<T>, b as List<T>,
) as bool (pure) {
    return a == b;
}
"#;

#[test]
fn equatable_accepts_flat_records_and_compares_fields() {
    let text = format!(
        "{EQUATABLE}
main() {{
    print(\"{{same(1, 1)}}\");
    a as Box<int> = Box::<int> {{ value = 1 }};
    b as Box<int> = Box::<int> {{ value = 1 }};
    print(\"{{same_box(a, b)}}\");
    t1 as Tag<int> = Tag::<int> {{ n = 1 }};
    t2 as Tag<int> = Tag::<int> {{ n = 1 }};
    print(\"{{same_tag(t1, t2)}}\");
    x as ~int = 1;
    y as ~int = 1;
    print(\"{{same_opt(x, y)}}\");
    l1 as List<int> = [1, 2];
    l2 as List<int> = [1, 2];
    print(\"{{same_list(l1, l2)}}\");
}}
"
    );
    three_ways(&text, 0);
}

#[test]
fn equatable_rejects_a_function_argument() {
    let text = format!(
        "{EQUATABLE}
f(x as int) as int {{ return x; }}
main() {{ print(\"{{same(f, f)}}\"); }}
"
    );
    let text = failed(&text, "E4019");
    assert!(
        text.contains("function values cannot be compared"),
        "{text}"
    );
}

#[test]
fn equatable_rejects_a_function_inside_a_record() {
    let text = format!(
        "{EQUATABLE}
f(x as int) as int {{ return x; }}
main() {{
    a as Box<(int) as int> = Box::<(int) as int> {{
        value = f,
    }};
    print(\"{{same_box(a, a)}}\");
}}
"
    );
    let text = failed(&text, "E4019");
    assert!(text.contains("<T: equatable>"), "{text}");
}

#[test]
fn equality_without_the_bound_is_rejected() {
    let text = r#"
same<T>(a as T, b as T) as bool { return a == b; }
main() {}
"#;
    let text = failed(text, "E4019");
    assert!(text.contains("`T` cannot be compared"), "{text}");
}

#[test]
fn span_equality_needs_no_element_capability() {
    let text = format!(
        "{EQUATABLE}
main() {{
    arena(bytes(256), \"s\") {{ |r|
        x as Span<int> = r.alloc(1);
        y as Span<int> = r.alloc(1);
        f as () as int (no_capture) = () as int {{ return 7; }};
        p as Span<() as int (no_capture)> = r.alloc(f);
        q as Span<() as int (no_capture)> = r.alloc(f);
        print(\"{{any_span(x, y)}} {{any_span(p, q)}}\");
        a as ~Span<int> = x;
        b as ~Span<int> = x;
        c as ~Span<int> = a.when {{ |v| false }};
        print(\"{{any_opt_span(a, b)}} {{any_opt_span(a, c)}}\");
        xs as List<Span<int>> = [x, y];
        ys as List<Span<int>> = [x, y];
        print(\"{{xs == ys}}\");
    }};
}}
"
    );
    three_ways(&text, 0);
}

#[test]
fn a_recursive_record_closes_its_equality() {
    let text = format!(
        "{EQUATABLE}
struct Node {{ n as int; next as ~Node; }}
same_node<T: equatable>(a as T, b as T) as bool (pure) {{
    return a == b;
}}
main() {{
    a as Node = Node {{ n = 1, next~ }};
    b as Node = Node {{ n = 1, next~ }};
    print(\"{{same_node(a, b)}}\");
}}
"
    );
    three_ways(&text, 0);
}

#[test]
fn growing_equality_is_rejected_conservatively() {
    let text = format!(
        "{EQUATABLE}
struct G<T> {{ n as T; next as ~G<G<T>>; }}
main() {{
    a as G<int> = G {{ n = 1, next~ }};
    b as G<int> = G {{ n = 1, next~ }};
    print(\"{{same(a, b)}}\");
}}
"
    );
    let text = failed(&text, "E4019");
    assert!(text.contains("`G<i64>` cannot be compared"), "{text}");
}

#[test]
fn no_capability_opens_a_map_key() {
    let text = r#"
map_of<T: ordered + equatable + copyable + printable>(
    m as Map<T, int>,
) as int {
    return m.len();
}
main() {}
"#;
    let text = failed(text, "E4005");
    assert!(text.contains("cannot be a map key"), "{text}");
}

const COPYABLE: &str = r#"
struct Pair { a as int; b as int; }
struct Pair2<T> { a as T; }

copy_all<T: copyable>(xs as List<T>) as List<T> {
    return xs.copy();
}

collect<T: copyable>(xs as List<~T>) as List<T> {
    return xs.found();
}

all_of<T: copyable>(xs as List<~T>) as ~List<T> {
    return xs.all();
}

copy_pair<T: copyable>(p as Pair2<T>) as Pair2<T> {
    return p.copy();
}

map_copy<T: copyable>(
    m as Map<int, T>,
) as Map<int, T> {
    return m.copy();
}
"#;

#[test]
fn copyable_allows_a_flat_element() {
    let text = format!(
        "{COPYABLE}
main() {{
    xs as List<int> = [1, 2];
    ys as List<int> = copy_all(xs);
    print(\"{{ys.len()}}\");
    es as List<~int> = [1];
    got as List<int> = collect(es);
    print(\"{{got.len()}}\");
    m as mut Map<int, int> = Map();
    m.put(1, 2);
    mc as Map<int, int> = map_copy(m);
    print(\"{{mc.len()}}\");
    ps as List<Pair> = [Pair {{ a = 1, b = 2 }}];
    qs as List<Pair> = copy_all(ps);
    print(\"{{qs.len()}}\");
    es2 as List<~int> = [2];
    all as ~List<int> = all_of(es2);
    print(\"{{all.or([]).len()}}\");
    p2 as Pair2<int> = Pair2::<int> {{ a = 3 }};
    q2 as Pair2<int> = copy_pair(p2);
    print(\"{{q2.a}}\");
}}
"
    );
    three_ways(&text, 0);
}

#[test]
fn copyable_rejects_a_string_element_at_the_call() {
    let text = format!(
        "{COPYABLE}
main() {{
    xs as List<string> = [\"a\"];
    ys as List<string> = copy_all(xs);
}}
"
    );
    let text = failed(&text, "E5016");
    assert!(text.contains("<T: copyable>"), "{text}");
}

#[test]
fn copyable_in_a_body_needs_the_bound() {
    let text = r#"
copy_all<T>(xs as List<T>) as List<T> {
    return xs.copy();
}
main() {}
"#;
    let text = failed(text, "E5016");
    assert!(text.contains("<T: copyable>"), "{text}");
}

#[test]
fn a_bare_parameter_still_has_no_copy() {
    let text = r#"
copy_one<T>(x as T) as T {
    return x.copy();
}
main() {}
"#;
    failed(text, "E4012");
}

const PRINTABLE: &str = r#"
struct Flat { n as int; }
struct Held { n as ~int; }
struct WithSpan { v as Span<int>; }

show_it<T: printable>(a as T) { print(a); }
"#;

#[test]
fn printable_accepts_flat_values() {
    let text = format!(
        "{PRINTABLE}
enum Color {{ Red, Green }}
f(x as int) as int {{ return x; }}
main() {{
    show_it(1);
    show_it(\"text\");
    show_it(Flat {{ n = 1 }});
    show_it(Color::Red);
    xs as List<int> = [1];
    show_it(xs);
    m as mut Map<string, int> = Map();
    m.put(\"a\", 1);
    show_it(m);
    show_it(f);
}}
"
    );
    three_ways(&text, 0);
}

#[test]
fn printable_rejects_absent_and_view_values() {
    let cases = [
        "a as ~int = 1; show_it(a);".to_string(),
        "arena(bytes(64), \"s\") { |r| \
         v as Span<int> = r.alloc(1); show_it(v); };"
            .to_string(),
        "v as Held = Held { n = 1 }; show_it(v);".to_string(),
        "arena(bytes(64), \"s\") { |r| \
         v as WithSpan = WithSpan { v = r.alloc(1) }; \
         show_it(v); };"
            .to_string(),
        "xs as List<~int> = [1]; show_it(xs);".to_string(),
    ];
    for case in cases {
        let text = format!(
            "{PRINTABLE}
main() {{ {case} }}
"
        );
        let text = failed(&text, "E4006");
        assert!(text.contains("<T: printable>"), "{text}");
    }
}

#[test]
fn printable_inside_a_body_needs_the_bound() {
    let text = r#"
show_it<T>(a as T) { print(a); }
main() {}
"#;
    let text = failed(text, "E4006");
    assert!(text.contains("<T: printable>"), "{text}");
}

#[test]
fn printable_keeps_concrete_calls_unchanged() {
    let text = r#"
main() {
    a as ~int = 1;
    print("{a.or(0)}");
}
"#;
    three_ways(text, 0);
    let text = r#"
main() {
    a as ~int = 1;
    print(a);
}
"#;
    let text = failed(text, "E4006");
    assert!(text.contains("may be absent"), "{text}");
}

#[test]
fn a_handle_has_all_three_capabilities() {
    let text = r#"
use std::pool;

struct Node { v as int; }

same<T: equatable>(a as T, b as T) as bool (pure) {
    return a == b;
}

show_it<T: printable>(a as T) { print(a); }

main() {
    p as mut pool::Pool<Node> = pool::Pool::<Node>();
    h as pool::Handle<Node> = p.insert(Node { v = 1 }).or_stop("h");
    show_it(h.duplicate());
    print("{same(h.duplicate(), h.duplicate())}");
    h2 as pool::Handle<Node> = h.copy();
    print("{same(h, h2)}");
}
"#;
    three_ways(text, 0);
}

#[test]
fn parser_rejects_a_type_bound() {
    failed("struct Box<T: ordered> { value as T; } main()
            {}", "E2001");
    failed("entity E<T: copyable> { n as T; } main() {}", "E2001");
    failed("cell C<T: printable> { n as T; } main() {}", "E2001");
}

#[test]
fn parser_rejects_a_contract_bound() {
    let text = failed(
        "f<T, (E): ordered>(x as T) as T { return x; } main() {}",
        "E2001",
    );
    assert!(text.contains("effect parameter"), "{text}");
}

#[test]
fn parser_rejects_a_repeated_capability() {
    let text = failed(
        "f<T: ordered + ordered>(x as T) as T { return x; } main() {}",
        "E3003",
    );
    assert!(text.contains("already a bound"), "{text}");
}

#[test]
fn parser_names_the_closed_capability_list() {
    let text = failed(
        "f<T: sortable>(x as T) as T { return x; } main() {}",
        "E4002",
    );
    assert!(!text.is_empty());
}

const MATH: &str = r#"
use std::math;

main() {
    print("{math::min_i64(3, 2)} {math::max_i64(3, 2)}");
    print("{math::clamp_i64(5, 0, 3).or(-1)}");
    print("{math::clamp_i8(5, 0, 3).or(-1)}");
    print("{math::clamp_decimal(5d, 0d, 3d).or(-1d)}");
    print("{math::min(2, 3)} {math::max("a", "b")}");
    print("{math::clamp(2, 0, 5).or(-1)}");
}
"#;

#[test]
fn std_math_keeps_old_names_and_gains_generic_ones() {
    three_ways(MATH, 0);
}

#[test]
fn std_math_rejects_a_false_condition_before_run() {
    let text = r#"
use std::math;
main() {
    n as ~int = math::clamp(0, 10, -10);
    print("{n.or(1)}");
}
"#;
    failed(text, "E6018");
}

#[test]
fn std_math_returns_absence_for_dynamic_bounds() {
    let text = r#"
use std::math;

show(low as int, high as int) {
    print("{math::clamp(0, low, high).or(99)}");
}

main() {
    show(4, 10);
    show(10, -10);
}
"#;
    two_lines(text, "4", "99");
}

fn two_lines(text: &str, first: &str, second: &str) {
    let out = three_ways(text, 0);
    let stdout =
        String::from_utf8_lossy(&out.stdout).replace("\r\n", "\n");
    let lines: Vec<&str> = stdout.trim_end().split('\n').collect();
    assert_eq!(lines.first().copied(), Some(first), "{stdout}");
    assert_eq!(lines.get(1).copied(), Some(second), "{stdout}");
}

#[test]
fn growing_recursion_stops_in_printable_and_equality() {
    let show = r#"
struct G<T> { kids as List<G<List<T>>>; }
f<T: printable>() {}
main() { f::<G<int>>(); }
"#;
    failed(show, "E4006");

    let eq = r#"
struct G<T> { kids as List<G<List<T>>>; }
same<T>(a as G<T>, b as G<T>) as bool { return a == b; }
main() {
    a as G<int> = G { kids = [] };
    b as G<int> = G { kids = [] };
    print(same(a, b));
}
"#;
    failed(eq, "E4019");
}

#[test]
fn mut_ref_to_generic_list_still_requires_printable() {
    let text = r#"
show<T>(a as MutRef<List<T>>) { print(a); }
main() {
    xs as mut List<~int> = [1];
    view as MutRef<List<~int>> = xs.mut_ref();
    show(view);
}
"#;
    failed(text, "E4006");
}

#[test]
fn generic_call_inside_requires_specializes_all_three_ways() {
    let text = r#"
before<T: ordered>(a as T, b as T) as bool (pure) {
    return a <= b;
}

pass<U: ordered>(a as U, b as U)
as ~U (pure, requires(before::<U>(a, b))) {
    return a;
}

show(a as int, b as int, s as string, t as string) {
    print("{pass(a, b).or(99)} {pass(s, t).or("no")}");
}

main() {
    show(1, 2, "a", "b");
    show(2, 1, "z", "a");
}
"#;
    two_lines(text, "1 a", "99 no");

    let nested = r#"
before<T: ordered>(a as T, b as T) as bool (pure) {
    return a <= b;
}

middle<V: ordered>(a as V, b as V)
as ~bool (pure, requires(before::<V>(a, b))) {
    return true;
}

pass<U: ordered>(a as U, b as U)
as ~U (pure, requires(middle::<U>(a, b).or(false))) {
    return a;
}

show(a as int, b as int, s as string, t as string) {
    print("{pass(a, b).or(99)} {pass(s, t).or("no")}");
}

main() {
    show(1, 2, "a", "b");
    show(2, 1, "z", "a");
}
"#;
    two_lines(nested, "1 a", "99 no");

    let opt_req = r#"
id<T: equatable>(x as ~T) as ~T (pure, requires(x == x)) {
    return x;
}

main() {
    n as int = 4;
    miss as ~int = n.when { |v| v < 0 };
    print("{id::<int>(4).or(9)}");
    print("{id::<int>(miss).or(9)}");
}
"#;
    two_lines(opt_req, "4", "9");
}

#[test]
fn finite_nested_generic_types_remain_equatable_and_printable() {
    let text = r#"
struct A<T> { x as T; }
struct B<T> { y as A<A<A<T>>>; }

same<T: equatable>(a as T, b as T) as bool { return a == b; }
show<T: printable>(v as T) { print(v); }

main() {
    u as A<B<int>> = A {
        x = B { y = A { x = A { x = A { x = 7 } } } },
    };
    v as A<B<int>> = A {
        x = B { y = A { x = A { x = A { x = 7 } } } },
    };
    w as A<B<int>> = A {
        x = B { y = A { x = A { x = A { x = 7 } } } },
    };
    print("{same(u, v)}");
    show(w);
}
"#;
    let out = three_ways(text, 0);
    let stdout =
        String::from_utf8_lossy(&out.stdout).replace("\r\n", "\n");
    assert!(stdout.starts_with("true\n"), "{stdout}");

    let rec_enum = r#"
enum Tree { Leaf, Node(next as ~Tree) }
struct Wrap { tree as Tree; }
need<T: equatable>() {}
main() { need::<Wrap>(); }
"#;
    let out = run_compiler("check", rec_enum);
    assert!(out.status.success(), "{}", said(&out));
}

#[test]
fn explicit_second_type_arg_underlines_second_and_ordered_is_one_error() {
    let second = r#"
f<T: ordered, U: ordered>() {}
main() { f::<int, bool>(); }
"#;
    let err = failed(second, "E4019");
    assert!(err.contains("^^^^"), "{err}");
    assert!(err.contains(":3:19"), "expected span on `bool`: {err}");

    let single = r#"
f<T: ordered>() {}
main() { f::<() as int>(); }
"#;
    let err = failed(single, "E4019");
    assert_eq!(err.matches("error[E4019]").count(), 1, "{err}");
}
