use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

struct Source(PathBuf);

impl Source {
    fn new(text: &str) -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let dir = std::env::temp_dir().join(format!(
            "lang-cap-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed),
        ));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("main.lang");
        std::fs::write(&path, text).unwrap();
        Self(path)
    }

    fn compiler(&self, command: &str) -> Output {
        Command::new(env!("CARGO_BIN_EXE_lang"))
            .arg(command)
            .arg(&self.0)
            .output()
            .unwrap()
    }

    fn failed(&self, needle: &str) -> String {
        let checked = self.compiler("check");
        let text = format!(
            "{}{}",
            String::from_utf8_lossy(&checked.stdout),
            String::from_utf8_lossy(&checked.stderr),
        );
        assert!(!checked.status.success(), "{checked:?}");
        assert!(text.contains(needle), "no `{needle}` in:\n{text}");
        text
    }
}

impl Drop for Source {
    fn drop(&mut self) {
        std::fs::remove_dir_all(self.0.parent().unwrap()).unwrap();
    }
}

fn shown(output: Output) -> String {
    assert!(output.status.success(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    String::from_utf8(output.stdout)
        .unwrap()
        .replace("\r\n", "\n")
}

#[cfg(all(windows, target_env = "msvc"))]
fn exe(source: &Source) -> Output {
    let built = source.compiler("build");
    assert!(built.status.success(), "{built:?}");
    Command::new(source.0.with_extension("exe"))
        .output()
        .unwrap()
}

fn paths(source: &Source, expected: &str) {
    let run = shown(source.compiler("run"));
    assert_eq!(run, expected);
    assert_eq!(shown(source.compiler("jit")), run);
    #[cfg(all(windows, target_env = "msvc"))]
    assert_eq!(shown(exe(source)), run);
}

fn clean(source: &Source) {
    let mut sink = lang_diagnostics::Sink::new();
    let (files, program) = lang::load(source.0.to_str().unwrap(), &mut sink);
    let program = program.unwrap();
    let prepared = lang::prepare(&program, &mut sink)
        .unwrap_or_else(|| panic!("{:?}", sink.diagnostics()));
    lang::run_native("capture", &program, &prepared.checked, &files)
        .unwrap();
    assert_eq!(lang_runtime::outstanding(), 0);
}

#[test]
fn capture_takes_a_snapshot_and_outlives_repeated_calls() {
    let source = Source::new(
        r#"
main() {
    factor as mut int = 3;
    multiply as (int) as int =
        capture(factor) (value as int) as int { value * factor };
    factor = 100;
    print("{multiply(10)}");
    text as string = "hello";
    length as () as int = capture(text) () as int { text.len() };
    xs as List<int> = [1, 2, 3];
    total as () as int = capture(xs) () as int {
        xs.at(0).or(0) + xs.at(1).or(0) + xs.at(2).or(0)
    };
    sum as mut int = 0;
    i as mut int = 0;
    while i < 1000 {
        sum = sum + length() + total();
        i = i + 1;
    }
    print("{sum}");
}"#,
    );
    paths(&source, "30\n11000\n");
    clean(&source);
}

#[test]
fn capture_moves_an_owning_value_and_a_copy_stays_with_its_owner() {
    let moved = Source::new(
        r#"
main() {
    tag as string = "x";
    f as () as string = capture(tag) () as string { tag.copy() };
    print(tag);
    print(f());
}"#,
    )
    .failed("E5001");
    assert!(
        moved.contains("borrowed") || moved.contains("value was moved"),
        "{moved}"
    );
    let kept = Source::new(
        r#"
main() {
    tag as string = "x";
    f as () as string = capture(tag.copy()) () as string {
        tag.copy()
    };
    print(tag);
    print(f());
    xs as mut List<int> = [1, 2];
    ys as () as int = capture(xs.copy()) () as int {
        xs.at(0).or(0) + xs.at(1).or(0)
    };
    xs.push(10);
    print("{ys()}");
}"#,
    );
    paths(&kept, "x\nx\n3\n");
    clean(&kept);
}

#[test]
fn a_returned_closure_runs_immediately_and_frees_its_environment() {
    let source = Source::new(
        r#"
make_adder(n as int) as ((int) as int) {
    return capture(n) (x as int) as int { x + n };
}

make_greeter(tag as string) as ((string) as string) {
    return capture(tag.copy()) (name as string) as string {
        "{tag} {name}"
    };
}

main() {
    print("{make_adder(2)(5)}");
    print(make_greeter("hi")("world"));
    add2 as (int) as int = make_adder(2);
    print("{add2(5)} {add2(7)}");
}"#,
    );
    paths(&source, "7\nhi world\n7 9\n");
    clean(&source);
}

#[test]
fn every_owned_kind_survives_the_environment_layout() {
    let source = Source::new(
        r#"
struct Nested { tag as string; }

main() {
    d as decimal = 1.25d;
    dec as (decimal) as decimal =
        capture(d) (x as decimal) as decimal { d + x };
    print("{dec(2.00d)}");
    s as string = "tag";
    size as () as int = capture(s) () as int { s.len() };
    print("{size()}");
    xs as List<int> = [1, 2];
    sum as () as int = capture(xs) () as int {
        xs.at(0).or(0) + xs.at(1).or(0)
    };
    print("{sum()}");
    m as mut Map<string, int> = Map();
    m.put("a", 4);
    got as () as int = capture(m) () as int { m.get("a").or(0) };
    print("{got()}");
    opt as ~int = 5;
    inside as () as int = capture(opt) () as int { opt.or(0) };
    print("{inside()}");
    h as Nested = Nested { tag = "own" };
    width as () as int = capture(h) () as int { h.tag.len() };
    print("{width()}");
    inner as (int) as int = capture(d) (x as int) as int {
        x + 1
    };
    outer as (int) as int = capture(inner) (y as int) as int {
        inner(y) + inner(y)
    };
    print("{outer(1)}");
}"#,
    );
    paths(&source, "3.25\n3\n3\n4\n5\n3\n4\n");
    clean(&source);
}

#[test]
fn a_capturing_closure_crosses_containers_and_reassignments() {
    let source = Source::new(
        r#"
inc(x as int) as int (pure) { x + 1 }

struct Holder { cb as mut (int) as int; }
enum Choice { Callback(cb as (int) as int), Missing, }

main() {
    factor as int = 10;
    p as mut Holder = Holder { cb = inc };
    p.cb = capture(factor) (x as int) as int { x + factor };
    print("{(p.cb)(1)}");
    p.cb = inc;
    print("{(p.cb)(1)}");
    xs as mut List<(int) as int> = [
        capture(factor) (x as int) as int { x + factor }
    ];
    xs[0] = inc;
    print("{xs[0](1)}");
    m as mut Map<string, (int) as int> = Map();
    m.put("a", capture(factor) (x as int) as int { x + factor });
    from_map as (int) as int = m["a"];
    print("{from_map(2)}");
    opt as ~((int) as int) =
        capture(factor) (x as int) as int { x + factor };
    print("{opt.or(inc)(3)}");
    chosen as Choice = Choice::Callback {
        cb = capture(factor) (x as int) as int { x + factor }
    };
    n as int = match chosen {
        Choice::Callback(cb) => cb(4),
        Choice::Missing => 0,
    };
    print("{n}");
    f as mut (int) as int = inc;
    i as mut int = 0;
    while i < 3 {
        if i == 1 {
            f = capture(factor) (x as int) as int { x + factor };
        } else {
            f = inc;
        }
        print("{f(5)}");
        i = i + 1;
    }
}"#,
    );
    paths(&source, "11\n2\n2\n12\n13\n14\n6\n15\n6\n");
    clean(&source);
}

#[test]
fn a_generic_body_captures_with_substituted_types() {
    let source = Source::new(
        r#"
make_const<T>(v as T) as ((T) as T) {
    return capture(v) (x as T) as T { x };
}

main() {
    ci as ((int) as int) = make_const(7);
    cs as ((string) as string) = make_const("kept");
    arg as string = "value";
    print("{ci(1)} {cs(arg)}");
}"#,
    );
    paths(&source, "1 value\n");
    clean(&source);
}

#[test]
fn cost_shows_the_environment_and_no_alloc_refuses_to_build_one() {
    let source = Source::new(
        r#"
main() {
    factor as int = 3;
    f as (int) as int =
        capture(factor) (x as int) as int { x + factor };
    print("{f(1)}");
}"#,
    );
    let cost = shown(source.compiler("cost"));
    assert!(cost.contains("closure"), "{cost}");
    assert!(cost.contains("allocation"), "{cost}");

    let build = Source::new(
        r#"
make() as ((int) as int) (no_alloc) {
    f as int = 1;
    return capture(f) (x as int) as int { x + f };
}
main() { }"#,
    )
    .failed("contract `no_alloc`: body allocates memory");
    assert!(build.contains("E6002"), "{build}");

    let pure = Source::new(
        r#"
make() as ((int) as int) (pure) {
    f as int = 1;
    return capture(f) (x as int) as int { x + f };
}
main() { }"#,
    )
    .failed("contract `no_alloc`: body allocates memory");
    assert!(pure.contains("E6002"), "{pure}");

    let call = Source::new(
        r#"
use_it(cb as (int) as int (pure)) as int (pure, no_alloc) { cb(1) }

main() {
    f as int = 3;
    g as (int) as int (pure) =
        capture(f) (x as int) as int (pure) { x + f };
    print("{g(2)} {use_it(g)}");
}"#,
    );
    paths(&call, "5 4\n");
    clean(&call);
}

#[test]
fn capture_is_refused_where_the_environment_cannot_travel() {
    let write = Source::new(
        r#"main() {
               a as mut int = 1;
               f as () as () = capture(a) () { a = 2; };
               f();
           }"#,
    )
    .failed("a captured name is read-only");
    assert!(write.contains("E5005"), "{write}");

    let view = Source::new(
        r#"main() {
               xs as List<int> = [1];
               r as Ref<List<int>> = xs.ref();
               f as () as int = capture(r) () as int { 1 };
               print("{f()}");
           }"#,
    )
    .failed("is a view");
    assert!(view.contains("E5018"), "{view}");

    let mutable = Source::new(
        r#"main() {
               xs as mut List<int> = [1];
               r as MutRef<List<int>> = xs.mut_ref();
               f as () as int = capture(r) () as int { 1 };
               print("{f()}");
           }"#,
    )
    .failed("is a view");
    assert!(mutable.contains("E5018"), "{mutable}");

    let span = Source::new(
        r#"main() {
               arena(bytes(64), "s") { |a|
                   s as Span<int> = a.alloc(1);
                   f as () as int = capture(s) () as int { 1 };
                   print("{f()}");
               };
           }"#,
    )
    .failed("is a view");
    assert!(span.contains("E5018"), "{span}");

    let cell = Source::new("cell W { cb as (int) as int; } main() { }")
        .failed("holds a function that may capture");
    assert!(cell.contains("E5010"), "{cell}");

    let arena = Source::new(
        r#"main() {
               f as int = 1;
               arena(bytes(64), "a") { |a|
                   s as Span<(int) as int> =
                       a.alloc(capture(f) (x as int) as int { x + f });
                   print("{s.get(0).or(0)(2)}");
               };
           }"#,
    )
    .failed("an arena value holds a function that may capture");
    assert!(arena.contains("E5010"), "{arena}");

    let no_capture = Source::new(
        r#"main() {
               f as int = 1;
               g as (int) as int (no_capture) =
                   capture(f) (x as int) as int { x + f };
               print("{g(1)}");
           }"#,
    )
    .failed("E4001");
    assert!(no_capture.contains("(no_capture)"), "{no_capture}");
}

#[test]
fn capture_syntax_and_the_stage_b_polish() {
    let duplicate = Source::new(
        r#"main() {
               a as int = 1;
               f as () as int = capture(a, a) () as int { a };
               print("{f()}");
           }"#,
    )
    .failed("`a` is captured twice");
    assert!(duplicate.contains("E2001"), "{duplicate}");

    let empty = Source::new(
        r#"main() {
               f as () as int = capture() () as int { 1 };
               print("{f()}");
           }"#,
    )
    .failed("an empty `capture()` captures nothing");
    assert!(empty.contains("E2001"), "{empty}");

    let requires = Source::new(
        r#"main() {
               f as (int) as int =
                   (x as int) as int (pure, requires(x > 0)) { x };
               print("{f(1)}");
           }"#,
    )
    .failed("an anonymous function has no `requires`");
    assert!(requires.contains("E2001"), "{requires}");

    let shadow = Source::new(
        r#"main() {
               a as int = 1;
               f as (int) as int = capture(a) (a as int) as int { a };
               print("{f(2)}");
           }"#,
    )
    .failed("is named like a captured name");
    assert!(shadow.contains("E3004"), "{shadow}");

    let moved = Source::new(
        r#"inc(x as int) as int (pure) { x + 1 }
           main() {
               f as (int) as int = inc;
               g as (int) as int = f;
               h as (int) as int = f;
               print("{g(1)} {h(2)}");
           }"#,
    )
    .failed("no_capture");
    assert!(moved.contains("E5001"), "{moved}");

    let mutable = Source::new(
        r#"main() {
               f as (int) as int = (x as mut int) as int {
                   x = x + 1;
                   x
               };
               print("{f(1)}");
           }"#,
    );
    paths(&mutable, "2\n");

    let parsed = Source::new(
        r#"main() {
               factor as int = 3;
               f as (int) as int =
                   capture(factor) (x as int) as int { x + factor };
               print("{f(1)}");
           }"#,
    );
    let tree = shown(parsed.compiler("parse"));
    assert!(
        tree.contains("function capture(factor) (x as int) as int"),
        "{tree}"
    );

    let named = Source::new(
        r#"capture(x as int) as int { return x; }
           main() { print("{capture(7)}"); }"#,
    );
    paths(&named, "7\n");
}

#[test]
fn a_pointer_or_reference_cannot_leave_an_anonymous_function() {
    let captured = Source::new(
        r#"main() {
               s as string = "hi";
               f as () as (*string) = capture(s) () as (*string) {
                   return &s;
               };
               p as *string = f();
               print((*p));
           }"#,
    )
    .failed("a pointer does not leave its block");
    assert!(captured.contains("E5018"), "{captured}");

    let plain = Source::new(
        r#"main() {
               f as (int) as (*string) = (i as int) as (*string) {
                   s as string = "hi";
                   return &s;
               };
               p as *string = f(1);
               print((*p));
           }"#,
    )
    .failed("a pointer does not leave its block");
    assert!(plain.contains("E5018"), "{plain}");

    let reference = Source::new(
        r#"main() {
               f as (Ref<List<int>>) as (Ref<List<int>>) =
                   (r as Ref<List<int>>) as (Ref<List<int>>) { r };
               xs as List<int> = [1];
               print("{f(xs.ref()).at(0).or(0)}");
           }"#,
    )
    .failed("a reference does not leave its block");
    assert!(reference.contains("E5018"), "{reference}");

    let nested = Source::new(
        r#"main() {
               inner() as (*string) {
                   s as string = "hi";
                   return &s;
               }
               p as *string = inner();
               print((*p));
           }"#,
    )
    .failed("a pointer does not leave its block");
    assert!(nested.contains("E5018"), "{nested}");
}

#[test]
fn or_over_a_borrowed_closure_is_refused_statically() {
    let read = Source::new(
        r#"make(n as int) as (() as int) {
               return capture(n) () as int { n };
           }
           main() {
               opt as ~(() as int) = make(1);
               print("{opt.or(make(0))()}");
           }"#,
    )
    .failed("the answer of `.or` would be a copy");
    assert!(read.contains("E5016"), "{read}");

    let moved = Source::new(
        r#"make(n as int) as (() as int) {
               return capture(n) () as int { n };
           }
           main() {
               opt as ~(() as int) = make(1);
               g as (() as int) = opt.or(make(0));
               print("{g()}");
           }"#,
    );
    paths(&moved, "1\n");
    clean(&moved);
}

#[test]
fn a_cell_owner_is_not_captured_and_an_address_is() {
    let owner = Source::new(
        r#"cell C {
               n as mut int = 0;
               make() as State { State { } }
           }
           main() {
               c as Cell<C> = create C();
               f as () as () = capture(c) () { };
               f();
           }"#,
    )
    .failed("cannot be captured");
    assert!(owner.contains("E5018"), "{owner}");

    let address = Source::new(
        r#"cell C {
               n as mut int = 0;
               make() as State { State { } }
           }
           main() {
               c as Cell<C> = create C();
               a as Addr<C> = &c;
               f as () as int = capture(a) () as int { 1 };
               print("{f()}");
           }"#,
    );
    let checked = address.compiler("check");
    assert!(checked.status.success(), "{checked:?}");
}

#[test]
fn a_copy_keeps_the_snapshot_after_a_late_write() {
    let source = Source::new(
        r#"main() {
               tag as mut string = "one";
               f as () as int = capture(tag.copy()) () as int {
                   tag.len()
               };
               tag = "three";
               print("{f()}");
           }"#,
    );
    paths(&source, "3\n");
    clean(&source);
}

#[test]
fn a_captured_closure_has_no_copy() {
    let source = Source::new(
        r#"main() {
               n as int = 1;
               f as () as int = capture(n) () as int { n };
               g as () as int = capture(f.copy()) () as int { 1 };
               print("{g()}");
           }"#,
    )
    .failed("a closure with captures has no `.copy()`");
    assert!(source.contains("E5016"), "{source}");
}

#[test]
fn parse_shows_a_mut_parameter_of_an_anonymous_function() {
    let source = Source::new(
        r#"main() {
               f as (int) as int = (x as mut int) as int {
                   x = x + 1;
                   x
               };
               print("{f(1)}");
           }"#,
    );
    let tree = shown(source.compiler("parse"));
    assert!(
        tree.contains("function (x as mut int) as int"),
        "{tree}"
    );
}

#[test]
fn an_enum_with_storage_is_not_captured_by_copy() {
    let direct = Source::new(
        r#"enum Tag { Named(s as string), Empty }
           main() {
               t as Tag = Tag::Named { s = "x" };
               f as () as int = capture(t.copy()) () as int { 1 };
               print("{f()}");
           }"#,
    )
    .failed("holds storage of its own");
    assert!(direct.contains("E5016"), "{direct}");

    let optional = Source::new(
        r#"enum Tag { Named(s as string), Empty }
           main() {
               t as Tag = Tag::Named { s = "x" };
               m as ~Tag = t;
               f as () as int = capture(m.copy()) () as int { 1 };
               print("{f()}");
           }"#,
    )
    .failed("holds storage of its own");
    assert!(optional.contains("E5016"), "{optional}");

    let inline = Source::new(
        r#"enum Num { N(n as int), Zero }
           main() {
               x as Num = Num::N { n = 5 };
               f as () as int = capture(x.copy()) () as int { 1 };
               print("{f()}");
           }"#,
    );
    paths(&inline, "1\n");
    clean(&inline);
}

#[test]
fn a_user_copy_method_is_called_and_counted() {
    let source = Source::new(
        r#"struct Card {
               name as string;

               copy() as Card {
                   Card { name = "copied" }
               }
           }

           main() {
               c as Card = Card { name = "orig" };
               f as () as string = capture(c.copy()) () as string {
                   c.name.copy()
               };
               print(f());
               print(c.name);
           }"#,
    );
    paths(&source, "copied\norig\n");
    clean(&source);
    let cost = shown(source.compiler("cost"));
    assert!(cost.contains("copy; Card"), "{cost}");
}

#[test]
fn an_optional_user_copy_is_absent_and_optional_scalars_copy() {
    let card = Source::new(
        r#"struct Card {
               name as string;

               copy() as Card {
                   Card { name = "copied" }
               }
           }
           main() {
               c as Card = Card { name = "orig" };
               m as ~Card = c;
               f as () as int = capture(m.copy()) () as int { 1 };
               print("{f()}");
           }"#,
    )
    .failed("may be absent");
    assert!(card.contains("E4006"), "{card}");

    let scalar = Source::new(
        r#"main() {
               n as ~int = 5;
               f as () as int = capture(n.copy()) () as int {
                   n.or(0)
               };
               b as ~bool = true;
               g as () as bool = capture(b.copy()) () as bool {
                   b.or(false)
               };
               print("{f()} {g()}");
           }"#,
    );
    paths(&scalar, "5 true\n");
    clean(&scalar);
}

#[test]
fn a_captured_owning_value_is_copied_inside_the_body() {
    let source = Source::new(
        r#"main() {
               s as string = "x";
               f as () as string = capture(s) () as string {
                   return s;
               };
               print(f());
           }"#,
    )
    .failed("use `s.copy()` inside the body");
    assert!(source.contains("E5001"), "{source}");
}

#[test]
fn generic_captures_and_function_values_substitute_bound() {
    let source = Source::new(
        r#"struct Pair { a as int; b as int; }

           make_const_box<T>(v as T) as ((T) as T) {
               return capture(v) (x as T) as T { x };
           }

           apply_fn<T>(f as (T) as T, x as T) as T { f(x) }

           main() {
               ci as ((decimal) as decimal) = make_const_box(1.5d);
               print("{ci(2.5d)}");
               cp as ((Pair) as Pair) = make_const_box(Pair { a = 1, b
               = 2 });
               got as Pair = cp(Pair { a = 3, b = 4 });
               print("{got.a} {got.b}");
               fd as decimal = apply_fn(
                   (v as decimal) as decimal { v + 1.0d }, 2.5d);
               print("{fd}");
               pf as (Pair) as Pair = (p as Pair) as Pair { p };
               rp as Pair = apply_fn(pf, Pair { a = 7, b = 8 });
               print("{rp.a} {rp.b}");
           }"#,
    );
    paths(&source, "2.50\n3 4\n3.50\n7 8\n");
    clean(&source);
}

#[test]
fn a_user_copy_may_return_another_type() {
    let source = Source::new(
        r#"struct Weird {
               x as int;

               copy() as string { "copied" }
           }

           main() {
               w as Weird = Weird { x = 1 };
               f as () as string = capture(w.copy()) () as string {
                   w.copy()
               };
               print(f());
               print("{w.x}");
           }"#,
    );
    paths(&source, "copied\n1\n");
    clean(&source);
}

#[test]
fn a_captured_closure_is_not_advised_to_copy() {
    let source = Source::new(
        r#"make(n as int) as (() as int) {
               return capture(n) () as int { n };
           }
           main() {
               inner as () as int = make(1);
               outer as () as (() as int) =
                   capture(inner) () as (() as int) {
                       return inner;
                   };
               print("{outer()()}");
           }"#,
    )
    .failed("a closure with captures has no `.copy()`");
    assert!(source.contains("E5001"), "{source}");
    assert!(
        !source.contains("capture(inner.copy())"),
        "{source}"
    );
}

#[test]
fn a_refused_capture_does_not_flood_the_body_with_undeclared_names() {
    let source = Source::new(
        r#"main() {
               xs as List<int> = [1];
               r as Ref<List<int>> = xs.ref();
               f as () as int = capture(r) () as int {
                   r.len() + zzz
               };
               print("{f()}");
           }"#,
    )
    .failed("`zzz` is not declared");
    assert!(source.contains("E5018"), "{source}");
    assert!(!source.contains("name it in `capture(r)`"), "{source}");
}

#[test]
fn cost_counts_the_environment_block_of_every_capture() {
    let source = Source::new(
        r#"
inc(x as int) as int (pure) { x }

struct Pair { a as int; b as int; }

main() {
    c as (int) as int = inc;
    n as Pair = Pair { a = 1, b = 2 };
    f as () as int = capture(c, n) () as int { c(n.a) + n.b };
    print(f());
}"#,
    );
    let cost = shown(source.compiler("cost"));
    assert!(cost.contains("closure"), "{cost}");
    assert!(cost.contains("size: 40 bytes"), "{cost}");
    paths(&source, "3\n");
}

#[test]
fn an_arena_takes_a_flat_value_but_not_its_string_field() {
    let good = Source::new(
        r#"
struct P { a as int; b as u8; }

main() {
    opt as ~string = "x";
    arena(bytes(128), "a") { |a|
        n as Span<int> = a.alloc(42);
        p as Span<P> = a.alloc(P { a = 1, b = 2 });
        s as Span<string> = a.alloc("x");
        _q as Span<~string> = a.alloc(opt);
        _g as Span<() as int (no_capture)> =
            a.alloc(() as int { 1 });
        sum as int = p.get(0).then { |v| v.a + v.b.to_i64() }
            .or(0);
        print(n.get(0).or(0));
        print(sum);
        print(s.get(0).or("?"));
    };
}"#,
    );
    paths(&good, "42\n3\nx\n");
    clean(&good);

    let bad = Source::new(
        r#"struct S { text as string; }
main() {
    arena(bytes(64), "a") { |a|
        s as Span<S> = a.alloc(S { text = "x" });
    };
}"#,
    )
    .failed("an arena value holds heap memory");
    assert!(bad.contains("E5010"), "{bad}");
}

#[test]
fn a_container_of_closures_does_not_advise_a_copy_that_cannot_exist() {
    let source = Source::new(
        r#"main() {
               n as int = 1;
               f as (int) as int =
                   capture(n) (x as int) as int { x + n };
               xs as List<(int) as int> = [f];
               ys as List<(int) as int> = xs.copy();
               print(ys.len());
           }"#,
    )
    .failed("holds storage of its own");
    assert!(source.contains("walk the container"), "{source}");
    assert!(!source.contains("each with its own"), "{source}");
}

#[test]
fn a_generic_arena_argument_is_judged_after_substitution() {
    Source::new(
        r#"fill<T>(v as T) {
               arena(bytes(64), "t") { |a|
                   s as Span<T> = a.alloc(v);
               };
           }
           main() { fill([1, 2]); }"#,
    )
    .failed("an arena value holds heap memory");

    Source::new(
        r#"fill<T>(v as T) {
               arena(bytes(64), "t") { |a|
                   s as Span<T> = a.alloc(v);
               };
           }
           main() {
               n as int = 1;
               f as () as int =
                   capture(n) () as int { n };
               fill(f);
               fill(1);
           }"#,
    )
    .failed("an arena value holds a function that may capture");
}
