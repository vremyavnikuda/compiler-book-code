use lang_diagnostics::{Sink, SourceFile};
use lang_interp::{Escape, live_cells, run};
use lang_lexer::Lexer;
use lang_tree::Program;

fn build(source: &str) -> Program {
    let file = SourceFile::new(0, "test_pointers", source);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = lang_parser::parse(tokens, &mut sink);
    lang_check::check(&program, &mut sink);
    assert!(!sink.has_errors(), "{:?}", sink.diagnostics());
    program
}

fn execute(source: &str) -> Result<Vec<String>, Escape> {
    let program = build(source);
    let mut lines = Vec::new();
    let got = run(&program, &mut lines);
    assert_eq!(
        live_cells(),
        0,
        "после прогона остались живые ячейки"
    );
    got.map(|_| lines)
}

fn output(source: &str) -> Vec<String> {
    execute(source).expect("программа без аварий")
}

fn fault_name(source: &str) -> String {
    let program = build(source);
    let mut lines = Vec::new();
    let got = run(&program, &mut lines);
    got.expect_err("ожидалась авария").name().to_string()
}

#[test]
fn a1_a2_a4_reads_and_writes_through_pointer() {
    assert_eq!(
        output(
            "show(p as *int) as int { return *p; }
             main() {
                 n as int = 42;
                 print(show(&n));
             }"
        ),
        ["42"]
    );
    assert_eq!(
        output(
            "zero(p as *mut int) { *p = 0; }
             main() {
                 n as mut int = 7;
                 zero(&mut n);
                 print(n);
             }"
        ),
        ["0"]
    );
    assert_eq!(
        output(
            "read(p as *int) as int { return *p; }
             narrow(p as *mut int) as int { return read(&*p); }
             main() {
                 n as mut int = 1;
                 n = 2;
                 print(read(&n));
                 print(narrow(&mut n));
             }"
        ),
        ["2", "2"]
    );
}

#[test]
fn pointers_are_equal_only_at_the_same_place() {
    assert_eq!(
        output(
            "main() {
                 n as int = 1;
                 m as int = 2;
                 p as *int = &n;
                 q as *int = &n;
                 r as *int = &m;
                 print(p == q);
                 print(p == r);
                 print(p == p);
             }"
        ),
        ["true", "false", "true"]
    );
}

#[test]
fn a3_a6_reborrow_and_local_pointer() {
    assert_eq!(
        output(
            "add_one(q as *mut int) { *q += 1; }
             increment(p as *mut int) {
                 add_one(&mut *p);
                 *p += 1;
             }
             main() {
                 count as mut int = 0;
                 increment(&mut count);
                 print(count);
             }"
        ),
        ["2"]
    );
    assert_eq!(
        output(
            "main() {
                 n as mut int = 1;
                 p as *mut int = &mut n;
                 *p += 1;
                 print(n);
             }"
        ),
        ["2"]
    );
}

#[test]
fn a8_field_and_element_writes_reach_the_place() {
    assert_eq!(
        output(
            "struct Point { x as mut int; y as mut int; }
             bump(p as *mut Point) { (*p).x += 1; }
             bump_field(q as *mut int) { *q += 1; }
             main() {
                 pt as mut Point = Point { x = 1, y = 2 };
                 bump(&mut pt);
                 bump_field(&mut pt.y);
                 print(pt.x + pt.y);
             }"
        ),
        ["5"]
    );
    assert_eq!(
        output(
            "bump(q as *mut int) { *q += 5; }
             main() {
                 xs as mut List<int> = [1, 2, 3];
                 bump(&mut xs[0]);
                 print(xs);
             }"
        ),
        ["[6, 2, 3]"]
    );
    assert_eq!(
        output(
            "struct Inner { v as mut int; }
             struct Outer { inner as mut Inner; }
             main() {
                 o as mut Outer = Outer { inner = Inner { v = 1 } };
                 p as *mut int = &mut o.inner.v;
                 *p += 1;
                 print(o.inner.v);
             }"
        ),
        ["2"]
    );
    assert_eq!(
        output(
            "set_at(p as *mut List<int>, i as int, v as int) {
                 (*p)[i] = v;
             }
             add_at(p as *mut List<int>, i as int) {
                 (*p)[i] += 1;
             }
             main() {
                 xs as mut List<int> = [1, 2, 3];
                 set_at(&mut xs, 1, 9);
                 add_at(&mut xs, 2);
                 print(xs);
             }"
        ),
        ["[1, 9, 4]"]
    );
    assert_eq!(
        output(
            "struct Point { x as mut int; y as mut int; }
             main() {
                 pt as mut Point = Point { x = 1, y = 2 };
                 p as *mut Point = &mut pt;
                 *p = Point { x = 5, y = 6 };
                 print((*p).y);
                 print(pt.x);
             }"
        ),
        ["6", "5"]
    );
}

#[test]
fn a10_ref_and_pointer_share_one_list() {
    assert_eq!(
        output(
            "len_of(p as *List<int>) as int { return (*p).len(); }
             main() {
                 xs as List<int> = [1, 2];
                 r as std::Ref<List<int>> = xs.ref();
                 print(len_of(&xs));
                 print(r.len());
             }"
        ),
        ["2", "2"]
    );
}

#[test]
fn r5_mutating_methods_reach_the_place() {
    assert_eq!(
        output(
            "len_of(p as *List<int>) as int { return (*p).len(); }
             push_one(p as *mut List<int>) { (*p).push(3); }
             main() {
                 xs as mut List<int> = [1, 2];
                 push_one(&mut xs);
                 print(len_of(&xs));
                 print(xs);
             }"
        ),
        ["3", "[1, 2, 3]"]
    );
    assert_eq!(
        output(
            "entity Box {
                 value as mut int;
                 set(v as int) mut { state.value = v; }
                 get() as int { return state.value; }
             }
             main() {
                 b as mut Box = Box { value = 1 };
                 p as *mut Box = &mut b;
                 (*p).set(7);
                 print((*p).get());
                 print(b.value);
             }"
        ),
        ["7", "7"]
    );
}

#[test]
fn element_address_is_computed_once() {
    assert_eq!(
        output(
            "pick() as int {
                 print(\"index\");
                 return 1;
             }
             take(p as *int) as int { return *p; }
             main() {
                 xs as List<int> = [7, 8, 9];
                 print(take(&xs[pick()]));
             }"
        ),
        ["index", "8"]
    );
    assert_eq!(
        fault_name(
            "take(p as *int) as int { return *p; }
             main() {
                 xs as List<int> = [7, 8, 9];
                 print(take(&xs[99]));
             }"
        ),
        "IndexOutOfBounds"
    );
}

#[test]
fn nested_indices_are_evaluated_left_to_right() {
    assert_eq!(
        output(
            "f() as int { print(\"f\"); return 0; }
             g() as int { print(\"g\"); return 1; }
             h() as int { print(\"h\"); return 2; }
             take(p as *int) as int { return *p; }
             main() {
                 xs as List<List<List<int>>> =
                     [[[1, 2, 3], [4, 5, 6]]];
                 print(take(&xs[f()][g()][h()]));
             }"
        ),
        ["f", "g", "h", "6"]
    );
    assert_eq!(
        output(
            "f() as int { print(\"f\"); return 0; }
             g() as int { print(\"g\"); return 1; }
             fill(p as *mut List<int>) { (*p)[2] = 9; }
             main() {
                 xs as mut List<List<List<int>>> =
                     [[[1, 2, 3], [4, 5, 6]]];
                 fill(&mut xs[f()][g()]);
                 print(xs[0][1]);
             }"
        ),
        ["f", "g", "[4, 5, 9]"]
    );
    assert_eq!(
        output(
            "f() as int { print(\"f\"); return 0; }
             g() as int { print(\"g\"); return 1; }
             main() {
                 xs as List<List<List<int>>> =
                     [[[1, 2, 3], [4, 5, 6]]];
                 r as Ref<List<int>> = xs[f()][g()].ref();
                 print(r[2]);
                 print(r.len());
             }"
        ),
        ["f", "g", "6", "3"]
    );
}

#[test]
fn write_through_pointer_is_checked() {
    assert_eq!(
        fault_name(
            "main() {
                 n as mut i8 = 127;
                 p as *mut i8 = &mut n;
                 *p += 1;
                 print(n);
             }"
        ),
        "ArithmeticOverflow"
    );
}

#[test]
fn reborrow_through_several_calls_keeps_the_place() {
    assert_eq!(
        output(
            "add_one(q as *mut int) { *q += 1; }
             twice(p as *mut int) {
                 add_one(&mut *p);
                 add_one(&mut *p);
             }
             main() {
                 n as mut int = 0;
                 twice(&mut n);
                 print(n);
             }"
        ),
        ["2"]
    );
}

#[test]
fn address_of_parameter_is_legal() {
    assert_eq!(
        output(
            "bump(p as *mut int) { *p += 10; }
             take(n as mut int) as int {
                 bump(&mut n);
                 return n;
             }
             main() { print(take(1)); }"
        ),
        ["11"]
    );
}

#[test]
fn pointer_dies_with_its_block_and_leaves_the_target() {
    assert_eq!(
        output(
            "main() {
                 n as mut int = 1;
                 if true {
                     p as *mut int = &mut n;
                     *p += 1;
                 }
                 print(n);
             }"
        ),
        ["2"]
    );
}

#[test]
fn a_compound_place_counts_its_index_once() {
    assert_eq!(
        output(
            "pick(i as int) as int { print(\"pick\"); return i; }
             main() {
                 xs as mut List<int> = [10, 20];
                 xs[pick(1)] += 5;
                 print(xs);
             }"
        ),
        ["pick", "[10, 25]"]
    );
    assert_eq!(
        output(
            "pick(i as int) as int { print(\"pick\"); return i; }
             bump(p as *mut List<int>) { (*p)[pick(0)] += 10; }
             main() {
                 xs as mut List<int> = [1, 2];
                 bump(&mut xs);
                 print(xs);
             }"
        ),
        ["pick", "[11, 2]"]
    );
}

#[test]
fn a_compound_map_place_counts_its_key_once() {
    assert_eq!(
        output(
            "pick(i as int) as int { print(\"pick\"); return i; }
             main() {
                 m as mut Map<int, int> = Map();
                 m[pick(0)] = 1;
                 m[pick(0)] += 2;
                 print(m.get(pick(0)).or(0));
             }"
        ),
        ["pick", "pick", "pick", "3"]
    );
    let src = "pick() as int { print(\"key\"); return 0; }
               rhs() as int { print(\"rhs\"); return 1; }
               main() {
                   m as mut Map<int, int> = Map();
                   m[pick()] += rhs();
               }";
    let program = build(src);
    let mut lines = Vec::new();
    let got = run(&program, &mut lines).expect_err("ожидалась авария");
    assert_eq!(got.name(), "KeyNotFound");
    assert_eq!(lines, ["key"]);
}

#[test]
fn cell_owner_and_pointer_live_in_one_program() {
    assert_eq!(
        output(
            "cell Counter {
                 n as mut int = 0;
                 make() as State { State { n = 0 } }
                 bump() mut { state.n += 1; }
                 get() as int { return state.n; }
             }
             main() {
                 owner as Cell<Counter> = create Counter();
                 n as mut int = 1;
                 p as *mut int = &mut n;
                 *p += 1;
                 owner.post().bump();
                 print(n);
                 print(owner.ask().get());
             }"
        ),
        ["2", "1"]
    );
}
