use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

struct Source(PathBuf);

impl Source {
    fn new(text: &str) -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let dir = std::env::temp_dir().join(format!(
            "lang-nested-{}-{}",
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
    lang::run_native("nested", &program, &prepared.checked, &files).unwrap();
    assert_eq!(lang_runtime::outstanding(), 0);
}

#[test]
fn nested_functions_are_visible_inside_the_block() {
    let source = Source::new(
        r#"
classify(n as int) as int {
    sign() as int { return -1; }
    if n > 0 { print("pos"); }
    while n < 0 { print("never"); }
    return sign();
}
tick() {
    say() { print("tick"); }
    say();
}
main() {
    print("{classify(2)}");
    tick();
}"#,
    );
    paths(&source, "pos\n-1\ntick\n");
    clean(&source);

    Source::new(
        r#"main() { print(f()); f() as int { 1 } }"#,
    )
    .failed("function `f` is not declared");
    Source::new(
        r#"main() {
               if true { g() as int { 1 } print(g()); }
               print(g());
           }"#,
    )
    .failed("function `g` is not declared");
}

#[test]
fn a_nested_function_cannot_read_the_enclosing_locals() {
    let text = Source::new(
        r#"main() {
               a as int = 1;
               inner() as int { return a; }
               print(inner());
           }"#,
    )
    .failed("a nested function cannot use `a` from the enclosing \
             function");
    assert!(text.contains("E3001"), "{text}");
    assert!(
        text.contains("pass the value as an argument"),
        "{text}"
    );
}

#[test]
fn self_recursion_works_and_stops_at_the_limit() {
    let source = Source::new(
        r#"
fact(n as int) as int {
    step(n as int) as int {
        if n == 0 { return 1; }
        return n * step(n - 1);
    }
    return step(n);
}
main() { print("{fact(6)}"); }"#,
    );
    paths(&source, "720\n");
    clean(&source);

    let deep = Source::new(
        r#"main() {
               fall() as int { return fall(); }
               print(fall());
           }"#,
    );
    let run = deep.compiler("run");
    let jit = deep.compiler("jit");
    for output in [&run, &jit] {
        assert!(!output.status.success(), "{output:?}");
        assert!(
            String::from_utf8_lossy(&output.stderr).contains("R1003"),
            "{output:?}"
        );
    }
    assert_eq!(jit.status.code(), run.status.code(), "{jit:?} \
                                                      {run:?}");
    #[cfg(all(windows, target_env = "msvc"))]
    {
        let native = exe(&deep);
        assert_eq!(native.status.code(), run.status.code());
        assert!(String::from_utf8_lossy(&native.stderr).contains("R1003"));
    }
}

#[test]
fn a_nested_function_survives_its_enclosing_call() {
    let source = Source::new(
        r#"
struct Box { cb as (int) as int; }
give() as ((int) as int (no_capture)) {
    inner(x as int) as int { x + 1 }
    return inner;
}
main() {
    f as (int) as int (no_capture) = give();
    xs as List<(int) as int (no_capture)> = [f.copy()];
    b as Box = Box { cb = f.copy() };
    mm as mut Map<string, (int) as int> = Map();
    k as string = "f";
    mm.put(k.copy(), f.copy());
    opt as ~((int) as int) = f.copy();
    print("{f(5)} {xs[0](6)} {(b.cb)(7)} {mm[k](8)} {opt.or(f)(9)}");
}"#,
    );
    paths(&source, "6 7 8 9 10\n");
    clean(&source);
}

#[test]
fn a_nested_function_crosses_a_cell_as_a_value() {
    let source = Source::new(
        r#"
cell Worker {
    f as (int) as int (no_capture);
    make(cb as (int) as int (no_capture)) as State {
        State { f = cb }
    }
    apply(n as int) as int { (state.f)(n) }
}
main() {
    inc(x as int) as int { x + 1 }
    worker as Cell<Worker> = create Worker(inc);
    print(worker.ask().apply(3));
}"#,
    );
    assert_eq!(shown(source.compiler("run")), "4\n");
}

#[test]
fn owning_and_mut_ref_parameters_are_clean() {
    let source = Source::new(
        r#"
hold(x as string) as string {
    id(v as string) as string { v }
    return id(x);
}
touch(r as MutRef<List<int>>) {
    add(r as MutRef<List<int>>) { r[0] = r[0] + 1; }
    add(r);
}
main() {
    s as string = hold("abc");
    xs as mut List<int> = [1];
    view as MutRef<List<int>> = xs.mut_ref();
    touch(view);
    print("{s} {xs[0]}");
}"#,
    );
    paths(&source, "abc 2\n");
    clean(&source);
}

#[test]
fn a_generic_outer_lifts_each_specialization_separately() {
    let source = Source::new(
        r#"
wrap<T>(x as T) as T {
    id(v as T) as T { v }
    return id(x);
}
make<T>(_unused as T) as ((T) as T) {
    id(v as T) as T { v }
    return id;
}
main() {
    one as int = wrap(7);
    word as string = wrap("ok");
    fi as ((int) as int) = make(0);
    fs as ((string) as string) = make("a");
    b as string = "b";
    print("{one} {word} {fi(3)} {fs(b)}");
}"#,
    );
    paths(&source, "7 ok 3 b\n");
    clean(&source);
}

#[test]
fn a_private_type_inside_a_nested_signature_is_refused() {
    let source = Source::new(
        r#"
use m;
main() {
    f(h as m::Hidden) as int { return 0; }
    print(m::ok());
}"#,
    );
    std::fs::write(
        source.0.with_file_name("m.lang"),
        r#"
private struct Hidden { x as int; }
public ok() as int {
    inner(h as Hidden) as int { return h.x; }
    return inner(Hidden { x = 1 });
}"#,
    )
    .unwrap();
    std::fs::write(
        &source.0,
        r#"
use m;
main() { print(m::ok()); }"#,
    )
    .unwrap();
    paths(&source, "1\n");
    clean(&source);
    std::fs::write(
        &source.0,
        r#"
use m;
main() {
    f(h as m::Hidden) as int { return 0; }
    print(m::ok());
}"#,
    )
    .unwrap();
    source.failed("`m::Hidden` is private to its module");
}

#[test]
fn a_nested_call_is_judged_by_its_body() {
    let quiet = Source::new(
        r#"
outer() as int (pure) {
    quiet(x as int) as int { return x + 1; }
    return quiet(1);
}
main() { print("{outer()}"); }"#,
    );
    paths(&quiet, "2\n");
    clean(&quiet);

    let speaking = Source::new(
        r#"
outer() (io) {
    quiet(x as int) as int { print("q"); return x; }
    quiet(1);
}
main() { outer(); }"#,
    );
    paths(&speaking, "q\n");
    clean(&speaking);
}

#[test]
fn a_value_call_is_judged_by_the_value_type() {
    let pure = Source::new(
        r#"
outer() as int (pure) {
    quiet(x as int) as int (pure) { return x + 1; }
    f as (int) as int (pure, no_capture) = quiet;
    return f(1);
}
main() { print("{outer()}"); }"#,
    );
    paths(&pure, "2\n");
    clean(&pure);

    let bare = Source::new(
        r#"
outer() as int (pure) {
    quiet(x as int) as int { return x + 1; }
    f as (int) as int (no_capture) = quiet;
    return f(1);
}
main() { }"#,
    );
    let text =
        bare.failed("contract `pure`: body touches the outside world");
    assert!(text.contains("here the body has effect"), "{text}");
}

#[test]
fn a_pure_outer_refuses_a_nested_that_prints() {
    let loud = Source::new(
        r#"
outer() as int (pure) {
    noisy() { print("hi"); }
    noisy();
    return 0;
}
main() { }"#,
    );
    let text =
        loud.failed("contract `pure`: body touches the outside world");
    assert!(text.contains("path: outer → noisy"), "{text}");
    assert!(text.contains("`io` comes from `noisy`"), "{text}");
}

#[test]
fn a_deal_refuses_a_nested_call_that_leaves_a_trace() {
    let source = Source::new(
        r#"
cell Account {
    money as mut int;

    make() as State {
        State { money = 0 }
    }

    atomic take(n as int) as int mut {
        noisy() { print("inside deal"); }
        noisy();
        state.money = state.money - n;
        return state.money;
    }
}
main() { }"#,
    );
    let text = source.failed("not allowed in a deal: a call leaves a \
                              trace");
    assert!(text.contains("E6007"), "{text}");
    assert!(text.contains("path: Account.take → noisy"), "{text}");

    let deeper = Source::new(
        r#"
cell Ledger {
    total as mut int;

    make() as State {
        State { total = 0 }
    }

    atomic sink() as int {
        outer() { inner() { print("x"); } inner(); }
        outer();
        return state.total;
    }
}
main() { }"#,
    );
    let text = deeper.failed("not allowed in a deal: a call leaves a \
                              trace");
    assert!(text.contains("E6007"), "{text}");
    assert!(text.contains("path: Ledger.sink → outer → \
                           inner"), "{text}");
}

#[test]
fn a_call_of_a_returned_function_stays_a_call() {
    let source = Source::new(
        r#"
maker() as ((int) as int) {
    plus(x as int) as int { return x + 1; }
    return plus;
}
main() {
    maker()(5);
    print("done");
}"#,
    );
    paths(&source, "done\n");
    clean(&source);

    Source::new(r#"main() { give()(); }"#)
        .failed("function `give` is not declared");
}

#[test]
fn a_nested_name_cannot_take_a_module_name() {
    let module = Source::new(
        r#"
probe() as int { return 1; }
main() {
    probe() as int { return 2; }
    print("{probe()}");
}"#,
    );
    let text =
        module.failed("name `probe` is already taken in this module");
    assert!(text.contains("E3004"), "{text}");

    Source::new(
        r#"main() {
               print() as int { return 7; }
           }"#,
    )
    .failed("name `print` is already taken in this module");
}

#[test]
fn a_nested_function_cannot_write_the_enclosing_locals() {
    let text = Source::new(
        r#"main() {
               a as int = 1;
               bump() { a = 2; }
               bump();
               print("{a}");
           }"#,
    )
    .failed("a nested function cannot use `a` from the enclosing \
             function");
    assert!(text.contains("E3001"), "{text}");
    assert!(text.contains("pass the value as an argument"), "{text}");
}

#[test]
fn an_invariant_does_not_belong_to_a_nested_function() {
    let text = Source::new(
        r#"scenario s {
               a as int = 1;
               step() { invariant 1 > 0; }
               step();
               assert a == 1;
           }"#,
    )
    .failed("`invariant` cannot appear in a nested function");
    assert!(text.contains("E5011"), "{text}");
}

#[test]
fn contracts_and_unused_keep_their_meaning() {
    let good = Source::new(
        r#"
outer() as int (pure) {
    good(x as int) as int (pure) { x + 1 }
    return good(1);
}
main() { print("{outer()}"); }"#,
    );
    paths(&good, "2\n");
    clean(&good);

    Source::new(
        r#"
outer() as int (pure) {
    bad() as int (pure) { print("x"); return 1; }
    return bad();
}
main() { }"#,
    )
    .failed("contract `pure`: body touches the outside world");

    let linted = Source::new(
        r#"
main() {
    spin() as int { return spin(); }
    inc(x as int) as int { x + 1 }
    f as (int) as int = inc;
    print("{f(1)}");
}"#,
    );
    let checked = linted.compiler("check");
    let text = String::from_utf8_lossy(&checked.stderr);
    assert!(
        text.contains("nested function `spin` is never used"),
        "{text}"
    );
    assert!(
        !text.contains("nested function `inc` is never used"),
        "{text}"
    );
}
