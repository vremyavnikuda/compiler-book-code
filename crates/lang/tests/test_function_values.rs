use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

struct Source(PathBuf);

impl Source {
    fn new(text: &str) -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let dir = std::env::temp_dir().join(format!(
            "lang-fn-{}-{}",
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

#[test]
fn function_values_keep_abi_and_ownership_across_execution_paths() {
    let source = Source::new(
        r#"
inc(x as int) as int (pure) { x + 1 }
twice(x as int) as int { x * 2 }
give() as ((int) as int) { print("give"); inc }
arg() as int { print("arg"); 3 }
apply<T>(f as (T) as T, x as T) as T { f(x) }
relay<T>(f as T) as T { f }
wide(a as int, b as int, c as int, d as int,
     e as int, f as int, g as int, h as int) as int {
    a + b + c + d + e + f + g + h
}
amount(x as decimal) as decimal { x }
maybe_amount(x as decimal) as ~decimal { x }
greet(x as string) as string { return "{x}!"; }
keep(xs as List<string>) as List<string> { xs }
set_first(r as MutRef<List<string>>, value as string) { r[0] = value; }
struct Box { cb as mut (int) as int; }
enum Choice { Callback(cb as (int) as int), Missing, }

main() {
    f as (int) as int (no_capture) = inc;
    same as (int) as int (no_capture) = f.copy();
    g as (int) as int = same;
    answer as int = give()(arg());
    print("{f(1)} {g(2)} {answer}");
    p as mut Box = Box { cb = inc };
    xs as mut List<(int) as int> = [inc, twice];
    print("{(p.cb)(4)} {xs[1](5)}");
    p.cb = twice;
    xs[0] = twice;
    print("{(p.cb)(4)} {xs[0](5)}");
    chosen as Choice = Choice::Callback { cb = inc };
    n as int = match chosen {
        Choice::Callback(cb) => cb(11),
        Choice::Missing => 0,
    };
    m as mut Map<string, (int) as int> = Map();
    m.put("f", inc);
    opt as ~((int) as int) = twice;
    mapped as int = m["f"](11);
    print("{n} {mapped} {opt.or(inc)(11)}");
    plain as (int) as int = twice;
    clean as (int) as int (pure) = inc;
    a as (int) as int = relay(plain);
    b as (int) as int (pure) = relay(clean);
    print("{apply(a, 6)} {apply(b, 6)}");
    w as (int, int, int, int, int, int, int, int) as int = wide;
    d as (decimal) as decimal = amount;
    md as (decimal) as ~decimal = maybe_amount;
    print("{w(1, 2, 3, 4, 5, 6, 7, 8)} {d(1.25d)} {md(2.75d).or(0.0d)}");
    q as (string) as string = greet;
    k as (List<string>) as List<string> = keep;
    update as (MutRef<List<string>>, string) as () = set_first;
    words as mut List<string> = k([q("callback")]);
    view as MutRef<List<string>> = words.mut_ref();
    update(view, q("changed"));
    print(words);
    inside as int = arena(bytes(64), "callback") { |a|
        slot as Span<(int) as int (no_capture)> = a.alloc(f);
        slot.get(0).or(f)(8)
    };
    print(inside);
}"#,
    );
    let expected = "give\narg\n2 3 4\n5 10\n8 10\n12 12 22\n12 7\n36 1.25 2.75\n[\"changed!\"]\n9\n";
    paths(&source, expected);
    let mut sink = lang_diagnostics::Sink::new();
    let (files, program) = lang::load(source.0.to_str().unwrap(), &mut sink);
    let program = program.unwrap();
    let prepared = lang::prepare(&program, &mut sink)
        .unwrap_or_else(|| panic!("{:?}", sink.diagnostics()));
    lang::run_native("callbacks", &program, &prepared.checked, &files)
        .unwrap();
    assert_eq!(lang_runtime::outstanding(), 0);
}

#[test]
fn match_keeps_only_contracts_shared_by_all_arms() {
    let source = Source::new(
        r#"
inc(x as int) as int (pure) { x + 1 }
twice(x as int) as int { x * 2 }

main() {
    c as int = 1;
    f as (int) as int = match c { 1 => inc, _ => twice };
    g as (int) as int (no_capture) = match c { 0 => inc, _ => twice };
    o as ~int = c;
    h as (int) as int (no_capture) = match o { ~ => inc, _ => twice };
    n as int = (match c { 1 => twice, _ => inc }).copy()(4);
    print("{f(3)} {g(3)} {h(3)} {n}");
}
"#,
    );
    paths(&source, "4 6 6 8\n");
}

#[test]
fn match_cannot_add_a_contract_missing_from_an_arm() {
    let source = Source::new(
        r#"
inc(x as int) as int (pure) { x + 1 }
twice(x as int) as int { x * 2 }
main() {
    c as int = 1;
    f as (int) as int (pure) = match c { 1 => inc, _ => twice };
    print(f(3));
}
"#,
    );
    let checked = source.compiler("check");
    assert!(!checked.status.success(), "{checked:?}");
    assert!(
        String::from_utf8_lossy(&checked.stderr).contains("E4001"),
        "{checked:?}"
    );
}

#[test]
fn module_callbacks_survive_specialization_and_list_copy() {
    let source = Source::new(
        r#"
use callbacks;
struct Box { cb as (int) as int (no_capture); }
pick<T>(_unused as T) as ((int) as int) { callbacks::inc }
apply(f as (int) as int, n as int) as int { f(n) }

main() {
    f as (int) as int = pick(0);
    b as Box = Box { cb = callbacks::inc };
    xs as List<(int) as int (no_capture)> = [callbacks::inc];
    ys as List<(int) as int (no_capture)> = xs.copy();
    print("{f(1)} {(b.cb)(2)} {xs[0](3)} {ys[0](4)} {apply(callbacks::inc, 5)}");
}
"#,
    );
    std::fs::write(
        source.0.with_file_name("callbacks.lang"),
        "public inc(x as int) as int (pure) { x + 1 }",
    )
    .unwrap();
    paths(&source, "2 3 4 5 6\n");

    let mut sink = lang_diagnostics::Sink::new();
    let (files, program) = lang::load(source.0.to_str().unwrap(), &mut sink);
    let program = program.unwrap();
    let prepared = lang::prepare(&program, &mut sink)
        .unwrap_or_else(|| panic!("{:?}", sink.diagnostics()));
    lang::run_native("module_callbacks", &program, &prepared.checked, &files)
        .unwrap();
    assert_eq!(lang_runtime::outstanding(), 0);
}

#[test]
fn indirect_recursion_reaches_the_language_limit() {
    let source = Source::new(
        r#"
again(n as int) as int {
    f as (int) as int = again;
    f(n)
}
main() { print(again(0)); }
"#,
    );
    let run = source.compiler("run");
    let jit = source.compiler("jit");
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
        let native = exe(&source);
        assert_eq!(native.status.code(), run.status.code());
        assert!(String::from_utf8_lossy(&native.stderr).contains("R1003"));
    }
}

#[test]
fn module_function_values_preserve_visibility_and_contracts() {
    let source = Source::new(
        r#"
use callbacks;
main() {
    f as (int) as int (no_alloc) = callbacks::inc;
    g as (int) as int (thread_safe) = callbacks::independent;
    print("{f(2)} {g(4)}");
}
"#,
    );
    let module = source.0.with_file_name("callbacks.lang");
    std::fs::write(
        &module,
        r#"
public inc(x as int) as int (pure) { x + 1 }
public independent(x as int) as int (parallel) { x }
private _hidden(x as int) as int { x }
"#,
    )
    .unwrap();
    paths(&source, "3 4\n");
    std::fs::write(
        &source.0,
        r#"
use callbacks;
main() { f as (int) as int = callbacks::_hidden; print(f(2)); }
"#,
    )
    .unwrap();
    let checked = source.compiler("check");
    assert!(!checked.status.success(), "{checked:?}");
    let text = String::from_utf8_lossy(&checked.stderr);
    assert!(
        text.contains("callbacks::_hidden") && text.contains("private"),
        "{text}"
    );
}

#[test]
fn no_capture_can_cross_a_cell_boundary() {
    let source = Source::new(
        r#"
inc(x as int) as int (pure) { x + 1 }
cell Worker {
    f as (int) as int (no_capture);
    make(cb as (int) as int (no_capture)) as State { State { f = cb } }
    apply(n as int) as int { (state.f)(n) }
}
main() {
    worker as Cell<Worker> = create Worker(inc);
    print(worker.ask().apply(3));
}
"#,
    );
    assert_eq!(shown(source.compiler("run")), "4\n");
}

#[test]
fn cell_rejects_capturing_callbacks_in_generic_spans() {
    for span in ["Span", "MutSpan"] {
        let source = Source::new(&format!(
            "struct Holder<T> {{ s as {span}<T>; }}
             cell W {{ h as Holder<(int) as int>; }}
             main() {{}}"
        ));
        let checked = source.compiler("check");
        let diagnostics = String::from_utf8_lossy(&checked.stderr);
        assert!(
            !checked.status.success()
                && diagnostics.contains("E5010")
                && diagnostics.contains("holds a function that may \
                                         capture"),
            "{span}: {diagnostics}"
        );
    }
}

#[test]
fn unsupported_forms_are_rejected_by_the_compiler() {
    let cases = [
        (
            concat!(
                "inc(x as int) as int { x } ",
                "give() as (int) as int (pure) { inc } main() {}",
            ),
            "needs parentheses",
        ),
        (
            concat!(
                "inc(x as int) as ~int (requires(x > 0)) { x } ",
                "main() { f as (int) as ~int = inc; }",
            ),
            "with `requires` cannot be taken as a value",
        ),
        (
            "use_ref(f as Ref<(int) as int>) {} main() {}",
            "a reference to a function value is not allowed",
        ),
        (
            "use_pointer(f as *((int) as int)) {} main() {}",
            "a pointer to a function value is not allowed",
        ),
        (
            concat!(
                "main() { arena(bytes(64), \"callback\") { |a| ",
                "zero as MutSpan<(int) as int (no_capture)> = ",
                "a.alloc_zeroed(1); }; }",
            ),
            "has no zero",
        ),
        (
            concat!(
                "inc(x as int) as int { x } ",
                "main() { f as (int) as int = inc; ",
                "g as (int) as int = f.copy(); }",
            ),
            "E5016",
        ),
        (
            concat!(
                "same<T: equatable>(x as T, y as T) as bool { x == y }
                 ",
                "inc(x as int) as int { x } ",
                "main() { f as (int) as int (no_capture) = inc; ",
                "print(same(f, f)); }",
            ),
            "function values cannot be compared",
        ),
        (
            "cell Worker { f as (int) as int; } main() {}",
            "holds a function that may capture",
        ),
        (
            "struct Box<T> { item as T; }
             enum Frame { Callback(boxed as Box<(int) as int>), None }
             cell Worker { put(items as List<Frame>) {} } main() {}",
            "holds a function that may capture",
        ),
    ];
    for (text, expected) in cases {
        let source = Source::new(text);
        let checked = source.compiler("check");
        let diagnostics = String::from_utf8_lossy(&checked.stderr);
        assert!(
            !checked.status.success() && diagnostics.contains(expected),
            "expected {expected}: {diagnostics}\n{text}"
        );
    }
}
