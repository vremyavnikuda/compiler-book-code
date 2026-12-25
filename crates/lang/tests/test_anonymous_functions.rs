use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

struct Source(PathBuf);

impl Source {
    fn new(text: &str) -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let dir = std::env::temp_dir().join(format!(
            "lang-anon-{}-{}",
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
    lang::run_native("anon", &program, &prepared.checked, &files).unwrap();
    assert_eq!(lang_runtime::outstanding(), 0);
}

#[test]
fn the_block_form_runs_as_a_value_and_as_an_immediate_call() {
    let source = Source::new(
        r#"
main() {
    inc as (int) as int = (x as int) as int { x + 1 };
    print("{inc(4)}");
    answer as () as int = () as int { 42 };
    print("{answer()}");
    say as (int) as () = (x as int) { print("v{x}"); };
    say(3);
    unit as () as () (pure) = () (pure) { };
    unit();
    a as int = ((x as int) as int { x + 1 })(5);
    b as int = (x as int) as int { x + 1 }(5);
    print("{a} {b}");
}"#,
    );
    paths(&source, "5\n42\nv3\n6 6\n");
    clean(&source);
}

#[test]
fn values_cross_every_position_of_an_expression() {
    let source = Source::new(
        r#"
struct Box { cb as mut (int) as int; }
enum Choice { Callback(cb as (int) as int), Missing, }
apply<T>(f as (T) as T, x as T) as T { f(x) }
give() as ((int) as int) { (x as int) as int { x * 2 } }

main() {
    plus as (int) as int = (x as int) as int { x + 1 };
    aug as (int) as int = (x as int) as int { x + 1 };
    print("{apply(aug, 6)}");
    doubled as int = apply((x as int) as int { x * 2 }, 5);
    print("{doubled}");
    print("{give()(5)}");
    boxed as Box = Box { cb = (x as int) as int { x + 1 } };
    print("{(boxed.cb)(7)}");
    xs as List<(int) as int> =
        [(x as int) as int { x + 1 }, (x as int) as int { x * 10 }];
    print("{xs[1](4)}");
    m as mut Map<string, (int) as int> = Map();
    m.put("f", (x as int) as int { x + 1 });
    got as (int) as int = m["f"];
    print("{got(9)}");
    opt as ~((int) as int) = plus;
    zero as (int) as int = (_x as int) as int { 0 };
    print("{opt.or(zero)(11)}");
    chosen as Choice =
        Choice::Callback { cb = (x as int) as int { x - 1 } };
    n as int = match chosen {
        Choice::Callback(cb) => cb(11),
        Choice::Missing => 0,
    };
    print("{n}");
    mixed as (int) as int = match 0 {
        0 => (x as int) as int { x + 2 },
        _ => (x as int) as int (pure) { x + 3 },
    };
    print("{mixed(1)}");
    temp as (int) as () (no_capture) = (x as int) { print("a{x}"); };
    arena(bytes(64), "a") { |_span|
        temp(1);
    };
}"#,
    );
    paths(&source, "7\n10\n10\n8\n40\n10\n12\n10\n3\na1\n");
    clean(&source);
}

#[test]
fn an_anonymous_function_may_keep_another_one_and_a_nested_one() {
    let source = Source::new(
        r#"
main() {
    f as (int) as int = (x as int) as int {
        inner as (int) as int = (y as int) as int { y + 1 };
        return inner(x) * 2;
    };
    print("{f(3)}");
    g as () as int = () as int {
        fact(n as int) as int {
            if n <= 1 { return 1; }
            return n * fact(n - 1);
        }
        return fact(5);
    };
    print("{g()}");
    h as (int) as int = (x as int) as int {
        return (y as int) as int { y - 1 }(x);
    };
    print("{h(9)}");
    outer() as int {
        id as (int) as int = (x as int) as int { x * 3 };
        return id(4);
    }
    print("{outer()}");
}"#,
    );
    paths(&source, "8\n120\n8\n12\n");
    clean(&source);
}

#[test]
fn owning_and_mutable_parameters_are_released_and_kept() {
    let source = Source::new(
        r#"
maybe(n as int) as ~int {
    return (n + 1).when { |q| n >= 0 }.or_return();
}
main() {
    set as (MutRef<List<int>>) as () = (r as MutRef<List<int>>) {
        r[0] = 9;
    };
    xs as mut List<int> = [1, 2];
    handle as MutRef<List<int>> = xs.mut_ref();
    set(handle);
    print("{xs[0]}");
    greet as (string) as string = (s as string) as string {
        return "{s}!";
    };
    print(greet("ok"));
    early as (~int) as ~int = (x as ~int) as ~int {
        got as int = x.or_return();
        return got;
    };
    print("{early(maybe(3)).or(0)}");
    half as (int) as ~int = (x as int) as ~int {
        return (x / 2).when { |q| q > 0 }.or_return();
    };
    print("{half(8).or(0)}");
}"#,
    );
    paths(&source, "9\nok!\n4\n4\n");
    clean(&source);
}

#[test]
fn a_generic_outer_lifts_each_anonymous_body_separately() {
    let source = Source::new(
        r#"
wrap<T>(x as T) as T {
    id as (T) as T = (v as T) as T { v };
    return id(x);
}
make<T>(_unused as T) as ((T) as T) {
    id as (T) as T = (v as T) as T { v };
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
fn a_cell_takes_only_a_function_without_capture() {
    let source = Source::new(
        r#"
cell Box {
    cb as (int) as int (no_capture);
    make() as State {
        State { cb = (x as int) as int { x } }
    }
    call(x as int) { print("{(state.cb)(x)}"); }
}
main() {
    b as Cell<Box> = create Box();
    b.post().call(4);
}"#,
    );
    assert_eq!(shown(source.compiler("run")), "4\n");
}

#[test]
fn a_body_belongs_to_its_anonymous_function_alone() {
    let read = Source::new(
        r#"main() {
               a as int = 1;
               f as () as int = () as int { return a; };
               print("{f()}");
           }"#,
    )
    .failed(
        "an anonymous function cannot use `a` from the enclosing \
         function",
    );
    assert!(read.contains("E3001"), "{read}");
    assert!(read.contains("pass the value as an argument"), "{read}");

    let write = Source::new(
        r#"main() {
               a as mut int = 1;
               f as () as () = () { a = 2; };
               f();
           }"#,
    )
    .failed(
        "an anonymous function cannot use `a` from the enclosing \
         function",
    );
    assert!(write.contains("E3001"), "{write}");

    let state = Source::new(
        r#"cell C {
               n as mut int = 0;
               make() as State { State { } }
               show() as int {
                   f as () as int = () as int { return state.n; };
                   return f();
               }
           }
           main() { c as Cell<C> = create C(); }"#,
    )
    .failed(
        "an anonymous function cannot use `state` from the enclosing \
         function",
    );
    assert!(state.contains("E3001"), "{state}");

    let invariant = Source::new(
        r#"scenario s {
               a as int = 1;
               f as () as () = () { invariant 1 > 0; };
               f();
               assert a == 1;
           }"#,
    )
    .failed("`invariant` cannot appear in an anonymous function");
    assert!(invariant.contains("E5011"), "{invariant}");
}

#[test]
fn contracts_are_checked_outside_and_inside_the_body() {
    let passed = Source::new(
        r#"
pure_use(f as (int) as int (pure)) as int { f(1) }
main() {
    noisy as (int) as int = (x as int) as int {
        print(x);
        return x;
    };
    print("{pure_use(noisy)}");
}"#,
    )
    .failed(
        "argument of type `(i64) as i64`, parameter \
         `(i64) as i64 (pure)`",
    );
    assert!(passed.contains("E4001"), "{passed}");

    let body = Source::new(
        r#"main() {
               f as (int) as int (pure) =
                   (x as int) as int (pure) {
                       print(x);
                       x
                   };
               print("{f(1)}");
           }"#,
    )
    .failed("contract `pure`: body touches the outside world");
    assert!(body.contains("E6002"), "{body}");

    let callee = Source::new(
        r#"
noisy() as int { print(1); return 1; }
main() {
    f as () as int (pure) =
        () as int (pure) { return noisy(); };
    print("{f()}");
}"#,
    )
    .failed("contract `pure`: body touches the outside world");
    assert!(callee.contains("path: (anonymous) → noisy"), "{callee}");

    let write = Source::new(
        r#"main() {
               f as (MutRef<List<int>>) as () (pure) =
                   (r as MutRef<List<int>>) (pure) {
                       r[0] = 1;
                   };
               xs as mut List<int> = [0];
               v as MutRef<List<int>> = xs.mut_ref();
               f(v);
           }"#,
    )
    .failed("contract `pure`: body touches the outside world");
    assert!(write.contains("`write`"), "{write}");

    let alloc = Source::new(
        r#"main() {
               f as () as int (no_alloc) =
                   () as int (no_alloc) {
                       xs as List<int> = [1, 2];
                       return xs[0];
                   };
               print("{f()}");
           }"#,
    )
    .failed("contract `no_alloc`: body allocates memory");
    assert!(alloc.contains("E6002"), "{alloc}");
}

#[test]
fn a_deal_does_not_call_a_value_without_pure() {
    let text = Source::new(
        r#"
cell Box {
    make() as State { State { } }
    atomic tick() as int {
        f as (int) as int = (x as int) as int {
            print(x);
            return x;
        };
        return f(1);
    }
}
main() { b as Cell<Box> = create Box(); }"#,
    )
    .failed("not allowed in a deal: a call of a function value lacks \
             `pure`");
    assert!(text.contains("E6007"), "{text}");
}

#[test]
fn a_bare_function_result_is_refused_with_a_hint() {
    let text = Source::new(
        r#"main() {
               f as (int) as ((int) as int) =
                   (x as int) as (int) as int { x };
               print("{f(1)(2)}");
           }"#,
    )
    .failed("a function result of function type needs parentheses");
    assert!(text.contains("write `as ((int) as int)`"), "{text}");
}

#[test]
fn a_private_type_inside_an_anonymous_signature_is_refused() {
    let source = Source::new("use m;\nmain() { }");
    std::fs::write(
        source.0.with_file_name("m.lang"),
        "private struct Hidden { x as int; }\n\
         public ok() as int { return 1; }\n",
    )
    .unwrap();
    std::fs::write(
        &source.0,
        r#"
use m;
main() {
    f as (m::Hidden) as int = (h as m::Hidden) as int { 0 };
    print("{m::ok()}");
}"#,
    )
    .unwrap();
    source.failed("`m::Hidden` is private to its module");
}

#[test]
fn parentheses_keep_their_old_meaning() {
    let source = Source::new(
        r#"
struct Holder { cb as (int) as int; }
maker() as ((int) as int) {
    return (x as int) as int { x * 2 };
}
main() {
    a as int = 1;
    b as int = 2;
    print("{(a + b)}");
    s as Holder = Holder { cb = maker() };
    print("{(s.cb)(5)}");
    print("{(maker())(5)}");
}"#,
    );
    paths(&source, "3\n10\n10\n");
    clean(&source);
}
