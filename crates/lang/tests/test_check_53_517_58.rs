use std::path::PathBuf;
use std::process::{Command, Output};
use std::time::{Duration, Instant};

static COUNTER: std::sync::atomic::AtomicUsize =
    std::sync::atomic::AtomicUsize::new(0);

fn source(text: &str) -> PathBuf {
    let turn = COUNTER.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let dir = std::env::temp_dir().join("lang-check-53-517-58");
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join(format!(
        "p{}_{turn}.lang",
        std::process::id()
    ));
    std::fs::write(&path, text).unwrap();
    path
}

fn lang(command: &str, path: &PathBuf) -> Output {
    Command::new(env!("CARGO_BIN_EXE_lang"))
        .arg(command)
        .arg(path)
        .output()
        .expect("`lang` запускается")
}

fn shown(out: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    )
}

fn refused(text: &str, code: &str) {
    let path = source(text);
    for command in ["check", "run", "jit"] {
        let out = lang(command, &path);
        assert!(
            !out.status.success(),
            "{command}: {}",
            shown(&out)
        );
        assert!(
            shown(&out).contains(code),
            "{command}: ожидался {code}, а получено {}",
            shown(&out)
        );
    }
    std::fs::remove_file(&path).ok();
}

fn accepted(text: &str, want: &str) {
    let path = source(text);
    let checked = lang("check", &path);
    assert!(
        checked.status.success(),
        "check: {}",
        shown(&checked)
    );
    let run = lang("run", &path);
    let jit = lang("jit", &path);
    assert!(run.status.success(), "run: {}", shown(&run));
    assert!(jit.status.success(), "jit: {}", shown(&jit));
    let ran = String::from_utf8_lossy(&run.stdout).to_string();
    let built = String::from_utf8_lossy(&jit.stdout).to_string();
    assert_eq!(ran, want, "run: {}", shown(&run));
    assert_eq!(built, want, "jit: {}", shown(&jit));
    std::fs::remove_file(&path).ok();
}

const REQ_FIELD: &str = r#"struct Person {
    name as string;
}
count(s as string) as int {
    return s.len();
}
greet(p as Person) as ~string (requires(count(p.name) > 0)) {
    return p.name;
}
main() {
    p as Person = Person { name = "Анна" };
    print("{p.name}");
    n as int = count("x");
    got as string = greet(p).or("нет");
    print("{got} {n}");
}
"#;

const REQ_OPTIONAL: &str = r#"consume(xs as ~List<int>) as bool {
    return xs.then { |v| v.len() > 0 }.or(false);
}
guard(xs as ~List<int>) as ~int (requires(consume(xs))) {
    return xs.then { |v| v.len() };
}
load(n as int) as ~List<int> { return [n]; }
main() { print("{guard(load(2)).or(0)}"); }
"#;

const REQ_READS: &str = r#"struct Person {
    name as string;
}
greet(p as Person) as ~string (requires(p.name.len() > 0)) {
    return p.name;
}
main() {
    p as Person = Person { name = "Анна" };
    print("{p.name}");
    got as string = greet(p).or("нет");
    print("{got} 1");
}
"#;

#[test]
fn requires_takes_a_field_e6019() {
    refused(REQ_FIELD, "E6019");
    let path = source(REQ_FIELD);
    let out = lang("check", &path);
    assert!(!shown(&out).contains(".ref()"), "{}", shown(&out));
    std::fs::remove_file(&path).ok();
}

#[test]
fn requires_takes_an_optional_e6019() {
    refused(REQ_OPTIONAL, "E6019");
}

#[test]
fn requires_may_look_at_a_field() {
    accepted(REQ_READS, "Анна\nАнна 1\n");
}

fn records(n: usize) -> String {
    let mut text = String::new();
    for i in 0..n {
        text.push_str(&format!(
            "struct S{i} {{ value as int; }}\n"
        ));
    }
    text
}

fn calls(range: std::ops::Range<usize>, callee: &str) -> String {
    let mut text = String::new();
    for i in range {
        text.push_str(&format!(
            "    a{i} as S{i} = S{i} {{ value = {i} }};\n"
        ));
        text.push_str(&format!("    n = n + {callee}(a{i});\n"));
    }
    text
}

fn one_generic(n: usize) -> String {
    format!(
        "{}value_of<T>(x as T) as int {{ return 1; }}\n\
         main() {{\n    n as mut int = 0;\n{}\
         print(\"{{n}}\");\n}}\n",
        records(n),
        calls(0..n, "value_of")
    )
}

#[test]
fn two_hundred_fifty_six_copies_are_enough() {
    accepted(&one_generic(256), "256\n");
}

#[test]
fn two_hundred_fifty_seven_copies_are_refused() {
    refused(&one_generic(257), "E4043");
}

#[test]
fn the_limit_is_shared_by_all_generics() {
    let text = format!(
        "{}first<T>(x as T) as int {{ return 1; }}\n\
         second<T>(x as T) as int {{ return 1; }}\n\
         main() {{\n    n as mut int = 0;\n{}{}\
         print(\"{{n}}\");\n}}\n",
        records(257),
        calls(0..128, "first"),
        calls(128..257, "second")
    );
    refused(&text, "E4043");
}

const DEPTH: &str = r#"depth<T>(x as T, steps as int) as int {
    if steps == 0 { return 0; }
    xs as List<T> = [x];
    return 1 + depth(xs, steps - 1);
}
main() { print("{depth(1, 3)}"); }
"#;

#[test]
fn a_growing_recursion_stops_at_the_limit() {
    let path = source(DEPTH);
    for command in ["check", "run", "jit"] {
        let started = Instant::now();
        let out = lang(command, &path);
        let took = started.elapsed();
        assert!(
            !out.status.success(),
            "{command}: {}",
            shown(&out)
        );
        assert!(
            shown(&out).contains("E4043"),
            "{command}: {}",
            shown(&out)
        );
        assert!(
            took < Duration::from_secs(2),
            "{command} считался {took:?}"
        );
    }
    std::fs::remove_file(&path).ok();
}

const DEPTH_SAME: &str = r#"depth_same<T>(x as T, steps as int) as int
                            {
    if steps == 0 { return 0; }
    return 1 + depth_same(x, steps - 1);
}
main() { print("{depth_same(1, 3)}"); }
"#;

#[test]
fn a_recursion_on_one_type_passes() {
    accepted(DEPTH_SAME, "3\n");
}

const ALIAS_AFTER: &str = r#"f(log as MutRef<List<string>>) as ~int {
    log.push~("first");
    view as MutRef<List<string>> = log.mut_ref();
    view.push("helper");
    xs as List<int> = [];
    return xs.first();
}
main() {
    log as mut List<string> = [];
    v as MutRef<List<string>> = log.mut_ref();
    print("{f(v).or(0)}");
}
"#;

const ALIAS_BEFORE: &str = r#"f(log as MutRef<List<string>>) as ~int {
    view as MutRef<List<string>> = log.mut_ref();
    log.push~("first");
    view.push("helper");
    xs as List<int> = [];
    return xs.first();
}
main() {
    log as mut List<string> = [];
    v as MutRef<List<string>> = log.mut_ref();
    print("{f(v).or(0)}");
}
"#;

const ALIAS_CHAIN: &str = r#"f(log as MutRef<List<string>>) as ~int {
    log.push~("first");
    view as MutRef<List<string>> = log.mut_ref();
    v2 as MutRef<List<string>> = view;
    v2.push("helper");
    xs as List<int> = [];
    return xs.first();
}
main() {
    log as mut List<string> = [];
    v as MutRef<List<string>> = log.mut_ref();
    print("{f(v).or(0)}");
}
"#;

const ALIAS_POINTER: &str = r#"f() as ~int {
    log as mut List<string> = [];
    log.push~("first");
    p as *mut List<string> = &mut log;
    (*p).push("helper");
    xs as List<int> = [];
    return xs.first();
}
main() { print("{f().or(0)}"); }
"#;

const ALIAS_PASSED: &str = r#"note(log as MutRef<List<string>>) as int
                              {
    return log.len();
}
f(log as MutRef<List<string>>) as ~int {
    log.push~("first");
    v as MutRef<List<string>> = log.mut_ref();
    note(v)~;
    xs as List<int> = [];
    return xs.first();
}
main() {
    log as mut List<string> = [];
    v as MutRef<List<string>> = log.mut_ref();
    print("{f(v).or(0)}");
}
"#;

const ALIAS_POP: &str = r#"f(log as MutRef<List<string>>) as ~int {
    log.push~("first");
    view as MutRef<List<string>> = log.mut_ref();
    view.pop();
    xs as List<int> = [];
    return xs.first();
}
main() {
    log as mut List<string> = [];
    v as MutRef<List<string>> = log.mut_ref();
    print("{f(v).or(0)}");
}
"#;

#[test]
fn an_alias_of_an_undoable_place_is_refused() {
    for text in [
        ALIAS_AFTER,
        ALIAS_BEFORE,
        ALIAS_CHAIN,
        ALIAS_POINTER,
        ALIAS_PASSED,
        ALIAS_POP,
    ] {
        refused(text, "E5024");
    }
}
