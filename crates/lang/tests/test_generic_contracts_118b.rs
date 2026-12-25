#![cfg(any(target_os = "linux", all(windows, target_env = "msvc")))]

#[path = "support/cells.rs"]
mod cells;

use cells::{run_compiler, three_ways};
use std::path::PathBuf;
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

static NEXT: AtomicU64 = AtomicU64::new(0);

fn said(output: &Output) -> String {
    format!(
        "{}{}",
        String::from_utf8_lossy(&output.stdout),
        String::from_utf8_lossy(&output.stderr),
    )
}

fn temp_dir() -> PathBuf {
    let id = NEXT.fetch_add(1, Ordering::Relaxed);
    let serial = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let dir = std::env::temp_dir().join(format!(
        "lang-gen-{}-{serial}-{id}",
        std::process::id()
    ));
    std::fs::create_dir(&dir).unwrap();
    dir
}

fn run_modules(
    command: &str,
    main: &str,
    modules: &[(&str, &str)],
) -> Output {
    let dir = temp_dir();
    for (name, text) in modules {
        std::fs::write(dir.join(format!("{name}.lang")), text)
            .unwrap();
    }
    let source = dir.join("main.lang");
    std::fs::write(&source, main).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_lang"))
        .arg(command)
        .arg(&source)
        .stdin(Stdio::null())
        .output()
        .unwrap();
    std::fs::remove_dir_all(dir).unwrap();
    out
}

fn prepared(
    text: &str,
) -> (lang_tree::Program, lang_check::CheckArtifact) {
    let mut sink = lang_diagnostics::Sink::new();
    let file = lang_diagnostics::SourceFile::new(0, "проба", text);
    let tokens = lang_lexer::Lexer::new(&file, &mut sink).tokenize();
    let program = lang_parser::parse(tokens, &mut sink);
    let prepared = lang::prepare(&program, &mut sink)
        .unwrap_or_else(|| panic!("{:?}", sink.diagnostics()));
    (program, prepared.checked)
}

const WRAPPERS_GOOD: &str = r#"apply<(E)>(x as int, cb as (int) as int
                               (E)) as int (E) {
    return cb(x);
}

fold<(E)>(init as int, step as (int, int) as int (E)) as int (E) {
    return step(init, init);
}

pass(x as int) as int (pure) {
    return x;
}

log(x as int) as int (io) {
    print(x);
    return x;
}

good() (pure) {
    apply(1, pass)~;
    fold(1, (a as int, b as int) as int (pure) {
        return a + b;
    })~;
}

with_io() (io) {
    apply(1, log)~;
}

main() {
}
"#;

fn wrappers_bad() -> String {
    format!(
        "{WRAPPERS_GOOD}\nbad() (pure) {{\n    apply(1, log)~;\n}}\n"
    )
}

#[test]
fn symbolic_wrappers_take_the_callback_boundary() {
    let out = run_compiler("check", WRAPPERS_GOOD);
    assert!(out.status.success(), "{}", said(&out));
    let out = run_compiler("check", &wrappers_bad());
    let text = said(&out);
    assert!(!out.status.success(), "{text}");
    assert!(text.contains("E6002"), "{text}");
    assert!(text.contains("`io`"), "{text}");
    assert!(text.contains("path: bad → apply"), "{text}");
}

const RETURNED_GOOD: &str = r#"pass(x as int) as int (pure) {
    return x;
}

log(x as int) as int (io) {
    print(x);
    return x;
}

pick<(E)>(cb as (int) as int (E)) as ((int) as int (E)) {
    return cb;
}

echo<(F)>(g as (int) as int (F)) as int (F) {
    return g(1);
}

good_pure() (pure) {
    echo(pick(pass))~;
}

good_io() (io) {
    echo(pick(log))~;
}

main() {
}
"#;

fn returned_bad() -> String {
    format!(
        "{RETURNED_GOOD}\nbad() (pure) {{\n    echo(pick(log))~;\n}}\n"
    )
}

#[test]
fn a_returned_callback_keeps_the_substituted_trace() {
    let out = run_compiler("check", RETURNED_GOOD);
    assert!(out.status.success(), "{}", said(&out));
    let out = run_compiler("check", &returned_bad());
    let text = said(&out);
    assert!(!out.status.success(), "{text}");
    assert!(text.contains("E6002"), "{text}");
    assert!(text.contains("`io`"), "{text}");
}

const EMPTY_GOOD: &str = r#"quiet() () {
}

take<(E)>(cb as (int) as int (E)) as int (E) {
    return cb(1);
}

pass(x as int) as int (pure) {
    return x;
}

good() (pure) {
    take(pass)~;
}

main() {
}
"#;

fn empty_bad() -> String {
    format!(
        "{EMPTY_GOOD}\nloud() () {{\n    print(1);\n}}\n\n\
         f() () {{\n    loud();\n}}\n"
    )
}

#[test]
fn the_explicit_empty_boundary_is_a_boundary() {
    let out = run_compiler("check", EMPTY_GOOD);
    assert!(out.status.success(), "{}", said(&out));
    let out = run_compiler("check", &empty_bad());
    let text = said(&out);
    assert!(!out.status.success(), "{text}");
    assert!(text.contains("E6001"), "{text}");
    assert!(text.contains("declared: ()"), "{text}");
}

const WRITE_GOOD: &str = r#"struct Node {
    n as mut int;
}

try_edit<(E)>(
    node as mut Node, edit as (MutRef<Node>) as int (E),
) as int (E) {
    view as MutRef<Node> = node.mut_ref();
    return edit(view);
}

quiet(n as MutRef<Node>) as int (pure) {
    return 1;
}

good() (pure) {
    a as mut Node = Node { n = 1 };
    try_edit(a, quiet)~;
}

main() {
}
"#;

fn write_bad() -> String {
    format!(
        "{WRITE_GOOD}\n\
         canwrite(n as MutRef<Node>) as int (panic) {{\n\
             return 1;\n\
         }}\n\n\
         empty(n as MutRef<Node>) as int () {{\n\
             return 1;\n\
         }}\n\n\
         writing() (pure) {{\n\
             a as mut Node = Node {{ n = 1 }};\n\
             try_edit(a, canwrite)~;\n\
         }}\n\n\
         possible() (pure) {{\n\
             a as mut Node = Node {{ n = 1 }};\n\
             try_edit(a, empty)~;\n\
         }}\n"
    )
}

#[test]
fn a_callback_write_is_conditional_on_its_symbol() {
    let out = run_compiler("check", WRITE_GOOD);
    assert!(out.status.success(), "{}", said(&out));
    let out = run_compiler("check", &write_bad());
    let text = said(&out);
    assert!(!out.status.success(), "{text}");
    assert!(text.contains("`write`"), "{text}");
    assert!(text.contains("contract `pure`"), "{text}");
}

const OPS: &str = r#"public struct Node {
    public n as mut int;
}

public apply<(E)>(x as int, cb as (int) as int (E)) as int (E) {
    return cb(x);
}

public try_edit<(E)>(
    node as mut Node, edit as (MutRef<Node>) as int (E),
) as int (E) {
    view as MutRef<Node> = node.mut_ref();
    return edit(view);
}
"#;

#[test]
fn a_module_boundary_sees_the_substituted_trace() {
    let head = "use ops;\n\n";
    let pass = "pass(x as int) as int (pure) { return x; }\n";
    let log = r#"log(x as int) as int (io) {
    print(x);
    return x;
}
"#;
    let quiet = r#"quiet(n as MutRef<ops::Node>) as int (pure) {
    return 1;
}
"#;
    let canwrite = r#"canwrite(n as MutRef<ops::Node>) as int (panic) {
    return 1;
}
"#;
    let empty = r#"empty(n as MutRef<ops::Node>) as int () {
    return 1;
}
"#;
    let grow = r#"grow(x as int) as int (alloc) {
    xs as List<int> = [x];
    return xs.len();
}
"#;
    let relay = r#"relay<(F)>(x as int, cb as (int) as int (F)) as int
                   (F) {
    return ops::apply(x, cb);
}
"#;
    let relay_edit = r#"relay_edit<(F)>(
    node as mut ops::Node,
    cb as (MutRef<ops::Node>) as int (F),
) as int (F) {
    return ops::try_edit(node, cb);
}
"#;
    let good = format!(
        "{head}{pass}{quiet}{relay}\
         good() (pure) {{ relay(1, pass)~; }}\n\
         main() {{ }}\n"
    );
    let out = run_modules("check", &good, &[("ops", OPS)]);
    assert!(out.status.success(), "{}", said(&out));

    let good_edit = format!(
        "{head}{quiet}{relay_edit}\
         good() (pure) {{\n\
             a as mut ops::Node = ops::Node {{ n = 1 }};\n\
             relay_edit(a, quiet)~;\n\
         }}\n\
         main() {{ }}\n"
    );
    let out = run_modules("check", &good_edit, &[("ops", OPS)]);
    assert!(out.status.success(), "{}", said(&out));

    let bad_effect = format!(
        "{head}{log}{relay}\
         bad() (pure) {{ relay(1, log)~; }}\n\
         main() {{ }}\n"
    );
    let out = run_modules("check", &bad_effect, &[("ops", OPS)]);
    let text = said(&out);
    assert!(text.contains("E6002"), "{text}");
    assert!(text.contains("`io`"), "{text}");
    assert!(text.contains("ops::apply"), "{text}");

    let bad_write = format!(
        "{head}{canwrite}{relay_edit}\
         bad() (pure) {{\n\
             a as mut ops::Node = ops::Node {{ n = 1 }};\n\
             relay_edit(a, canwrite)~;\n\
         }}\n\
         main() {{ }}\n"
    );
    let out = run_modules("check", &bad_write, &[("ops", OPS)]);
    let text = said(&out);
    assert!(text.contains("E6002"), "{text}");
    assert!(text.contains("`write`"), "{text}");

    let bad_empty = format!(
        "{head}{empty}{relay_edit}\
         bad() (pure) {{\n\
             a as mut ops::Node = ops::Node {{ n = 1 }};\n\
             relay_edit(a, empty)~;\n\
         }}\n\
         main() {{ }}\n"
    );
    let out = run_modules("check", &bad_empty, &[("ops", OPS)]);
    let text = said(&out);
    assert!(text.contains("E6002"), "{text}");
    assert!(text.contains("`write`"), "{text}");

    let good_alloc = format!(
        "{head}{grow}{relay}\
         good() (alloc) {{ relay(1, grow)~; }}\n\
         main() {{ }}\n"
    );
    let out = run_modules("check", &good_alloc, &[("ops", OPS)]);
    assert!(out.status.success(), "{}", said(&out));

    let bad_alloc = format!(
        "{head}{grow}{relay}\
         bad() (panic) {{ relay(1, grow)~; }}\n\
         main() {{ }}\n"
    );
    let out = run_modules("check", &bad_alloc, &[("ops", OPS)]);
    let text = said(&out);
    assert!(text.contains("E6001"), "{text}");
    assert!(text.contains("`alloc`"), "{text}");
}

const POOL: &str = r#"use std::pool;

struct Node {
    value as int;
}

show(n as Ref<Node>) as int (pure) {
    return n.value;
}

look(
    pool as Ref<pool::Pool<Node>>, h as pool::Handle<Node>,
) as int (panic) {
    return pool::inspect(pool, h, show).or_stop("look");
}

tell(n as Ref<Node>) as int (io) {
    print("value {n.value}");
    return n.value;
}

look_io(
    pool as Ref<pool::Pool<Node>>, h as pool::Handle<Node>,
) as int (panic, io) {
    return pool::inspect(pool, h, tell).or_stop("look");
}

main() {
    p as mut pool::Pool<Node> = pool::Pool();
    h as pool::Handle<Node> = p.insert(
        Node { value = 7 },
    ).or_stop("h");
    view as Ref<pool::Pool<Node>> = p.ref();
    print(look(view, h.duplicate()));
    print(look_io(view, h.duplicate()));
}
"#;

#[test]
fn inspect_passes_the_visitor_effect_three_ways() {
    let out = three_ways(POOL, 0);
    let text = String::from_utf8_lossy(&out.stdout);
    assert_eq!(text, "7\nvalue 7\n7\n");
}

const COPIES: &str = r#"apply<T, (E)>(
    x as T, cb as (T) as T (E),
) as T (E) {
    return cb(x);
}

pass(x as int) as int (pure) {
    return x;
}

log(x as int) as int (io) {
    print(x);
    return x;
}

grow(x as int) as int (alloc) {
    xs as List<int> = [x];
    return xs.len();
}

main() {
    apply(1, pass)~;
    apply(2, log)~;
    apply(3, grow)~;
}
"#;

#[test]
fn one_machine_copy_per_type_set() {
    let (_program, checked) = prepared(COPIES);
    let mut seen: Vec<String> = Vec::new();
    for ((_, _, _), (name, got)) in &checked.instances {
        if name != "apply" {
            continue;
        }
        assert!(got.iter().all(|(param, _)| param != "E"), "{got:?}");
        let copy = lang_check::copy_name(name, got);
        if !seen.contains(&copy) {
            seen.push(copy);
        }
    }
    assert_eq!(seen, vec!["apply<i64>".to_string()], "{seen:?}");
}

#[test]
fn family_parameter_errors_are_named() {
    let cases: &[(&str, &str)] = &[
        (
            "f<(io)>(x as int) as int { return x; }\nmain() {}\n",
            "E3003",
        ),
        (
            "k(x as int, cb as (int) as int (Q)) as int {\n\
                 return cb(x);\n}\nmain() {}\n",
            "E4002",
        ),
        (
            "g<T, (E)>(x as int, cb as (int) as int (E)) as int (E) \
             { return cb(x); }\n\
             p(x as int) as int (pure) { return x; }\n\
             main() { g::<int, (io)>(1, p)~; }\n",
            "E4004",
        ),
        (
            "f<(E)>(cb as (int) as int (E)) as int (pure, E) \
             { return cb(1); }\nmain() {}\n",
            "E6014",
        ),
        (
            "f() () {\n    print(1);\n}\nmain() {}\n",
            "E6001",
        ),
    ];
    for (source, code) in cases {
        let out = run_compiler("check", source);
        let text = said(&out);
        assert!(!out.status.success(), "{code}: {text}");
        assert!(text.contains(code), "{code}: {text}");
    }
}

fn codes(output: &Output, code: &str) -> usize {
    let head = format!("error[{code}]");
    said(&output).lines().filter(|l| l.starts_with(&head)).count()
}

const DEAL_GOOD: &str = r#"apply<(E)>(f as (int) as int (E)) as int
                           (E) {
    return f(1);
}

pass(x as int) as int (pure) {
    return x;
}

cell Counter {
    atomic go() { apply(pass)~; }
}

main() {
}
"#;

fn deal_bad() -> String {
    format!(
        "{DEAL_GOOD}\n\
         loud(x as int) as int (io) {{\n\
             print(x);\n\
             return x;\n\
         }}\n\n\
         cell Loud {{\n\
             atomic bad() {{ apply(loud)~; }}\n\
         }}\n"
    )
}

#[test]
fn a_deal_sees_the_substituted_trace() {
    let out = run_compiler("check", DEAL_GOOD);
    assert!(out.status.success(), "{}", said(&out));
    let out = run_compiler("check", &deal_bad());
    let text = said(&out);
    assert_eq!(codes(&out, "E6007"), 1, "{text}");
    assert!(text.contains("path: Loud.bad → apply"), "{text}");
    assert!(text.contains("`io` comes from `apply`"), "{text}");
}

const DEAL_EMIT: &str = r#"apply<(E)>(f as (int) as int (E)) as int
                           (E) {
    return f(1);
}

pass(x as int) as int (pure) {
    return x;
}

loud(x as int) as int (io) {
    print(x);
    return x;
}

cell Log {
    seen as mut int = 0;
    bump(n as int) mut { state.seen = state.seen + n; }
}

cell Counter {
    log as Addr<Log>;
    make(l as Addr<Log>) as State { State { log = l } }
    atomic good() { emit state.log.bump(apply(pass)); }
}

main() {
}
"#;

#[test]
fn an_emit_argument_is_computed_before_the_commit() {
    let out = run_compiler("check", DEAL_EMIT);
    assert!(out.status.success(), "{}", said(&out));
    let bad = DEAL_EMIT.replace("apply(pass)", "apply(loud)");
    let out = run_compiler("check", &bad);
    let text = said(&out);
    assert_eq!(codes(&out, "E6007"), 1, "{text}");
    assert!(text.contains("path: Counter.good → apply"), "{text}");
}

const OPS_DEAL: &str = r#"use ops;

pass(x as int) as int (pure) {
    return x;
}

cell Counter {
    atomic go() { ops::apply(1, pass)~; }
}

main() {
}
"#;

#[test]
fn a_foreign_generic_boundary_is_a_declaration() {
    let out = run_modules(
        "check",
        OPS_DEAL,
        &[(
            "ops",
            "public apply<(E)>(x as int, cb as (int) as int (E)) \
             as int (E) {\n    return cb(x);\n}\n",
        )],
    );
    let text = said(&out);
    assert!(out.status.success(), "{text}");
}

const EMPTY_ROUTES_GOOD: &str = r#"loud(x as int) as int (io) {
    print(x);
    return x;
}

apply<(E)>(f as (int) as int (E)) as int (E) {
    return f(1);
}

direct() () { loud(1)~; }

poly() () { apply(loud)~; }

outer() {
    inner() () { loud(1)~; }
    inner();
}

anon() {
    f as () as int = () as int () { loud(1)~; return 1; };
    f()~;
}

main() {
}
"#;

#[test]
fn the_empty_boundary_holds_on_every_route() {
    let out = run_compiler("check", EMPTY_ROUTES_GOOD);
    let text = said(&out);
    assert_eq!(codes(&out, "E6001"), 6, "{text}");
    assert!(text.contains("declared: ()"), "{text}");
    for path in [
        "path: direct → loud",
        "path: poly → apply",
        "path: inner → loud",
        "path: (anonymous) → loud",
    ] {
        assert!(text.contains(path), "{path}: {text}");
    }
}

#[test]
fn an_empty_boundary_refuses_a_panicking_callback() {
    let source = "bad(f as (int) as int ()) as int () {\n\
                      return f(0);\n\
                  }\n\n\
                  boom(x as int) as int (pure) { return 1 / x; }\n\n\
                  main() { bad(boom)~; }\n";
    let out = run_compiler("check", source);
    let text = said(&out);
    assert!(!out.status.success(), "{text}");
    assert!(text.contains("E4001"), "{text}");
}

const OPS_EMPTY: &str = r#"public apply<(E)>(x as int, cb as (int) as
                           int (E))
                   as int (E) {
    return cb(x);
}
"#;

#[test]
fn a_public_body_cannot_hide_its_own_io_behind_the_symbol() {
    let main = r#"use ops;

loud(x as int) as int (io) {
    print(x);
    return x;
}

pass(x as int) as int (pure) {
    return x;
}

public outer<(E)>(cb as (int) as int (E)) as int (E) {
    ops::apply(1, loud)~;
    return cb(1);
}

pure_call() (pure) {
    outer(pass)~;
}

main() {
}
"#;
    let out = run_modules("check", main, &[("ops", OPS_EMPTY)]);
    let text = said(&out);
    assert!(text.contains("E6001"), "{text}");
    assert!(text.contains("`io` is not declared"), "{text}");
    assert!(text.contains("E6002"), "{text}");
}

const MOD_B: &str = r#"public struct Node { public n as mut int; }

public inner<(F)>(
    node as mut Node, cb as (MutRef<Node>) as int (F),
) as int (F) {
    view as MutRef<Node> = node.mut_ref();
    return cb(view);
}

public apply_int<(E)>(x as int, cb as (int) as int (E)) as int (E) {
    return cb(x);
}

public only_cb<(E)>(
    target as MutRef<Node>, cb as (MutRef<Node>) as int (E),
) as int (E) {
    return cb(target);
}

public self_write<(E)>(
    target as MutRef<Node>, cb as (MutRef<Node>) as int (E),
) as int (E) {
    target.n = 42;
    return cb(target);
}
"#;

const MOD_A: &str = r#"use mod_b;

public outer<(E)>(
    node as mut mod_b::Node, cb as (MutRef<mod_b::Node>) as int (E),
) as int (E) {
    return mod_b::inner(node, cb);
}

public relay<(E)>(x as int, cb as (int) as int (E)) as int (E) {
    return mod_b::apply_int(x, cb);
}
"#;

const CALLERS_HEAD: &str = r#"use mod_a;
use mod_b;

quiet(n as MutRef<mod_b::Node>) as int (pure) {
    return 1;
}

writing(n as MutRef<mod_b::Node>) as int () {
    n.n = 9;
    return n.n;
}

pass(x as int) as int (pure) {
    return x;
}

blank(x as int) as int () {
    return x;
}

"#;

fn caller_run(body: &str) -> Output {
    let main = format!("{CALLERS_HEAD}{body}\nmain() {{\n}}\n");
    run_modules("check", &main, &[("mod_a", MOD_A), ("mod_b", MOD_B)])
}

#[test]
fn a_two_step_wrapper_keeps_the_callback_write() {
    let good = r#"good_edit() (pure) {
    a as mut mod_b::Node = mod_b::Node { n = 1 };
    mod_a::outer(a, quiet)~;
}

good_int() (pure) { mod_a::relay(1, pass)~; }
"#;
    let out = caller_run(good);
    assert!(out.status.success(), "{}", said(&out));

    let writing = r#"bad_edit() (pure) {
    a as mut mod_b::Node = mod_b::Node { n = 1 };
    mod_a::outer(a, writing)~;
}
"#;
    let out = caller_run(writing);
    let text = said(&out);
    assert!(text.contains("E6002"), "{text}");
    assert!(text.contains("path: bad_edit → mod_a::outer"), "{text}");

    let unknown = r#"bad_int() (pure) { mod_a::relay(1, blank)~; }
"#;
    let out = caller_run(unknown);
    let text = said(&out);
    assert!(text.contains("E6002"), "{text}");
    assert!(text.contains("path: bad_int → mod_a::relay"), "{text}");
}

#[test]
fn a_conditional_write_stays_conditional_in_the_interface() {
    let good = r#"good_cb() (pure) {
    a as mut mod_b::Node = mod_b::Node { n = 1 };
    view as MutRef<mod_b::Node> = a.mut_ref();
    mod_b::only_cb(view, quiet)~;
}
"#;
    let out = caller_run(good);
    assert!(out.status.success(), "{}", said(&out));

    let may = r#"canwrite(n as MutRef<mod_b::Node>) as int (panic) {
    return 1;
}

may_write() (pure) {
    a as mut mod_b::Node = mod_b::Node { n = 1 };
    view as MutRef<mod_b::Node> = a.mut_ref();
    mod_b::only_cb(view, canwrite)~;
}
"#;
    let out = caller_run(may);
    let text = said(&out);
    assert!(text.contains("E6002"), "{text}");

    let own = r#"own_write() (pure) {
    a as mut mod_b::Node = mod_b::Node { n = 1 };
    view as MutRef<mod_b::Node> = a.mut_ref();
    mod_b::self_write(view, quiet)~;
}
"#;
    let out = caller_run(own);
    let text = said(&out);
    assert!(text.contains("E6002"), "{text}");
    assert!(text.contains("path: own_write → \
                           mod_b::self_write"), "{text}");
}

const EXPLICIT_FN_GOOD: &str = r#"id<T>(x as T) as T {
    return x;
}

apply<T, (E)>(x as T, cb as (T) as T (E)) as T (E) {
    return cb(x);
}

pass(x as int) as int (pure) {
    return x;
}

outer<(E)>(cb as (int) as int (E)) as int (E) {
    return apply(1, id::<(int) as int (E)>(cb));
}

main() {
    print("{outer(pass)}");
}
"#;

#[test]
fn an_explicit_function_type_with_a_symbol_is_not_discarded() {
    let out = three_ways(EXPLICIT_FN_GOOD, 0);
    assert_eq!(String::from_utf8_lossy(&out.stdout), "1\n");

    let untyped = r#"id<T>(x as T) as T { return x; }
outer<(E)>(cb as (int) as int (E)) as int (E) {
    id(cb)~;
    return cb(1);
}
pass(x as int) as int (pure) { return x; }
main() { outer(pass)~; }
"#;
    let out = run_compiler("check", untyped);
    let text = said(&out);
    assert!(text.contains("E4002"), "{text}");
}

const EMPTY_MEMBER_GOOD: &str = r#"struct Ledger {
    n as int = 0;
    m() as int () {
        return 1;
    }
    make() as Ledger () {
        Ledger { n = 2 }
    }
}

main() {
    l as Ledger = Ledger();
    print("{l.m()} {l.n}");
}
"#;

#[test]
fn an_explicit_empty_boundary_survives_on_members() {
    let out = three_ways(EMPTY_MEMBER_GOOD, 0);
    assert_eq!(String::from_utf8_lossy(&out.stdout), "1 2\n");

    let bad = r#"struct Ledger {
    n as int = 0;
    m() as int () {
        print(1);
        return 1;
    }
    make() as Ledger () {
        print(1);
        Ledger { n = 2 }
    }
}

main() {
}
"#;
    let out = run_compiler("check", bad);
    let text = said(&out);
    assert!(!out.status.success(), "{text}");
    assert_eq!(codes(&out, "E6001"), 2, "{text}");
    assert!(text.contains("declared: ()"), "{text}");
}

#[test]
fn an_effect_parameter_lives_in_its_own_declaration() {
    let keeps = r#"outer<(E)>(f as (int) as int (E)) as int (E) {
    g as (int) as int (E) = f;
    return g(1);
}

pass(x as int) as int (pure) { return x; }

main() { outer(pass)~; }
"#;
    let out = run_compiler("check", keeps);
    assert!(out.status.success(), "{}", said(&out));

    let through_type = r#"id<T>(x as T) as T { return x; }

outer<(E)>(cb as (int) as int (E)) as int (E) {
    id(cb)~;
    return cb(1);
}

pass(x as int) as int (pure) { return x; }

main() { outer(pass)~; }
"#;
    let out = run_compiler("check", through_type);
    let text = said(&out);
    assert!(text.contains("E4002"), "{text}");

    let two_symbols = r#"select<(E), (F)>(
    a as (int) as int (E), b as (int) as int (F),
) as ((int) as int (E)) {
    return b;
}

main() {
}
"#;
    let out = run_compiler("check", two_symbols);
    let text = said(&out);
    assert!(!out.status.success(), "{text}");
    assert!(text.contains("E4001"), "{text}");
}

#[test]
fn a_family_name_that_means_something_is_one_error() {
    let out = run_compiler(
        "check",
        "f<(io)>(x as int) as int { return x; }\nmain() {}\n",
    );
    let text = said(&out);
    assert_eq!(codes(&out, "E3003"), 1, "{text}");
}

#[test]
fn the_substituted_trace_is_not_widened_again() {
    let declared = r#"wrap<(E)>(f as (int) as int (E))
    as ((int) as int (E)) (stateless) {
    return f;
}

source(x as int) as int (stateless, io) {
    print(x);
    return x;
}

pass(x as int) as int (pure) { return x; }

use_it() (stateless, io) { wrap(source)(4)~; }

good() (pure) { wrap(pass)(1)~; }

main() { use_it(); good(); }
"#;
    let out = run_compiler("check", declared);
    let text = said(&out);
    assert!(out.status.success(), "{text}");

    let silent = declared.replace(") (stateless) {", ") {");
    assert_ne!(silent, declared);
    let out = run_compiler("check", &silent);
    let text = said(&out);
    assert!(text.contains("E6005"), "{text}");
    assert!(!text.contains("`fs`"), "{text}");
    assert!(!text.contains("`net`"), "{text}");
    assert!(!text.contains("E6002"), "{text}");
}

const DEFAULT_ITEM: &str = r#"apply<(E)>(x as int, cb as (int) as int
                              (E))
    as int (E) {
    return cb(x);
}

pass(x as int) as int (pure) { return x; }

loud(x as int) as int (io) {
    print(x);
    return x;
}

struct Item { n as int = apply(1, pass); }

make_it() (pure) {
    i as Item = Item {};
}

main() { make_it(); }
"#;

#[test]
fn a_field_default_takes_the_substitution() {
    let out = run_compiler("check", DEFAULT_ITEM);
    assert!(out.status.success(), "{}", said(&out));
    let bad = DEFAULT_ITEM.replace("= apply(1, \
                                    pass)", "= apply(1, loud)");
    let out = run_compiler("check", &bad);
    let text = said(&out);
    assert!(text.contains("E6002"), "{text}");
}

#[test]
fn a_condition_takes_the_substitution() {
    let out = run_modules(
        "check",
        "use ops;\n\n\
         pass(x as int) as int (pure) { return x; }\n\n\
         f(n as int) as ~int \
         (pure, requires(ops::apply(n, pass) > 0)) {\n\
             return n;\n\
         }\n\n\
         main() { f(1).or(0)~; }\n",
        &[(
            "ops",
            "public apply<(E)>(x as int, cb as (int) as int (E)) \
             as int (E) {\n    return cb(x);\n}\n",
        )],
    );
    assert!(out.status.success(), "{}", said(&out));

    let out = run_modules(
        "check",
        "use ops;\n\n\
         loud(x as int) as int (io) { print(x); return x; }\n\n\
         f(n as int) as ~int (requires(ops::apply(n, loud) > 0)) {\n\
             return n;\n\
         }\n\n\
         main() { f(1).or(0)~; }\n",
        &[(
            "ops",
            "public apply<(E)>(x as int, cb as (int) as int (E)) \
             as int (E) {\n    return cb(x);\n}\n",
        )],
    );
    let text = said(&out);
    assert!(text.contains("E6002"), "{text}");
}

#[test]
fn a_constant_still_needs_a_pure_callee() {
    let out = run_compiler(
        "check",
        "apply<(E)>(x as int, cb as (int) as int (E)) as int (E) {\n\
             return cb(x);\n}\n\n\
         pass(x as int) as int (pure) { return x; }\n\n\
         const C as int = apply(1, pass);\n\n\
         main() { print(\"{C}\"); }\n",
    );
    let text = said(&out);
    assert!(text.contains("E9008"), "{text}");
}

const MACHINE_COPIES: &str = r#"id<T>(x as T) as T { return x; }

pass(x as int) as int (pure) { return x; }

loud(x as int) as int (io) {
    print(x);
    return x;
}

main() {
    print("{id(pass)(8)}");
    print("{id(loud)(9)}");
}
"#;

fn defines(ir: &str, name: &str) -> Vec<String> {
    ir.lines()
        .filter(|line| line.starts_with("define"))
        .filter(|line| line.contains(name))
        .map(|line| line.to_string())
        .collect()
}

#[test]
fn one_machine_copy_ignores_the_contract_trace() {
    let out = run_compiler("llvm", MACHINE_COPIES);
    let ir = String::from_utf8_lossy(&out.stdout).to_string();
    let copies = defines(&ir, "@\"id<");
    assert_eq!(copies.len(), 1, "{copies:#?}");

    let (_program, checked) = prepared(MACHINE_COPIES);
    let mut full: Vec<String> = Vec::new();
    let mut keys: Vec<String> = Vec::new();
    for ((_, _, _), (name, got)) in &checked.instances {
        if name != "id" {
            continue;
        }
        let all: Vec<String> = got
            .iter()
            .map(|(param, ty)| format!("{param}={}", ty.name()))
            .collect();
        full.push(all.join(","));
        let key = lang_check::copy_name(name, got);
        if !keys.contains(&key) {
            keys.push(key);
        }
    }
    assert_eq!(full.len(), 2, "{full:?}");
    assert_ne!(full[0], full[1], "{full:?}");
    assert_eq!(keys.len(), 1, "{keys:?}");
    assert!(keys[0].starts_with("id<(i64) as i64"), "{keys:?}");
    assert!(keys[0].ends_with("(no_capture)>"), "{keys:?}");
}

#[test]
fn a_nested_function_value_keeps_its_layout_in_the_key() {
    let source = r#"size<T>(xs as List<T>) as int { return xs.len(); }

pass(x as int) as int (pure) { return x; }

main() {
    n as int = 3;
    captured as (int) as int = capture(n) (x as int) as int {
        return x + n;
    };
    plain as (int) as int (no_capture) = pass;
    a as List<(int) as int> = [captured];
    b as List<(int) as int (no_capture)> = [plain];
    print("{size(a)} {size(b)}");
}
"#;
    let out = run_compiler("llvm", source);
    let ir = String::from_utf8_lossy(&out.stdout).to_string();
    assert_eq!(defines(&ir, "@\"size<").len(), 2, "{ir}");
    let (_program, checked) = prepared(source);
    let mut keys: Vec<String> = Vec::new();
    for ((_, _, _), (name, got)) in &checked.instances {
        if name != "size" {
            continue;
        }
        let key = lang_check::copy_name(name, got);
        if !keys.contains(&key) {
            keys.push(key);
        }
    }
    assert_eq!(keys.len(), 2, "{keys:?}");
}

#[test]
fn carried_contracts_are_not_bypassed_by_empty_or_symbol() {
    for word in [
        "stateless",
        "idempotent",
        "thread_safe",
        "parallel",
        "reentrant",
    ] {
        let local_empty = format!(
            "helper() () {{}}\ncaller() ({word}) {{ helper(); }}\n\
             main() {{ caller(); }}\n"
        );
        let out = run_compiler("check", &local_empty);
        let text = said(&out);
        assert!(
            !out.status.success() && text.contains("E6005"),
            "local () for {word}: {text}"
        );

        let local_sym = format!(
            "pass(x as int) as int (pure) {{ return x; }}\n\
             apply<(E)>(cb as (int) as int (E)) as int (E) {{ \
                 return cb(1); \
             }}\n\
             caller() ({word}) {{ apply(pass)~; }}\n\
             main() {{ caller(); }}\n"
        );
        let out = run_compiler("check", &local_sym);
        let text = said(&out);
        assert!(
            !out.status.success() && text.contains("E6005"),
            "local (E) for {word}: {text}"
        );

        let foreign_sym = format!(
            "use ops;\n\
             pass(x as int) as int (pure) {{ return x; }}\n\
             caller() ({word}) {{ ops::apply(pass)~; }}\n\
             main() {{ caller(); }}\n"
        );
        let ops = "public apply<(E)>(cb as (int) as int (E)) as int
                   (E) \
                   { return cb(1); }\n";
        let out = run_modules("check", &foreign_sym, &[("ops", ops)]);
        let text = said(&out);
        assert!(
            !out.status.success() && text.contains("E6005"),
            "foreign (E) for {word}: {text}"
        );
    }
}

#[test]
fn foreign_empty_boundary_does_not_prove_pure_and_empty_requires_decl() {
    let ops_empty = "public helper() () {}\n";
    let main_pure = "use ops;\nf() (pure) { ops::helper(); }\nmain()
                     {}\n";
    let out = run_modules("check", main_pure, &[("ops", ops_empty)]);
    let text = said(&out);
    assert!(!out.status.success() && text.contains("E6005"), "{text}");

    let ops_none = "public mystery() {}\n";
    let main_empty = "use ops;\nf() () { ops::mystery(); }\nmain()
                      {}\n";
    let out = run_modules("check", main_empty, &[("ops", ops_none)]);
    let text = said(&out);
    assert!(!out.status.success() && text.contains("E6005"), "{text}");
}

#[test]
fn unresolved_symbol_cannot_escape_empty_pure_or_other_symbol() {
    let empty_sym = r#"apply<(E)>(cb as (int) as int (E)) as int (E) {
    return cb(1);
}
loud(x as int) as int (io) { print(x); return x; }
silent<(E)>(cb as (int) as int (E)) () { apply(cb)~; }
main() { silent(loud); }
"#;
    let out = run_compiler("check", empty_sym);
    let text = said(&out);
    assert!(!out.status.success() && text.contains("E6001"), "{text}");

    let pure_sym = r#"apply<(E)>(cb as (int) as int (E)) as int (E) {
    return cb(1);
}
bad<(E)>(cb as (int) as int (E)) as int (pure) { return apply(cb); }
loud(x as int) as int (io) { print(x); return x; }
main() { bad(loud)~; }
"#;
    let out = run_compiler("check", pure_sym);
    let text = said(&out);
    assert!(!out.status.success() && text.contains("E6002"), "{text}");

    let other_sym = r#"apply<(E)>(cb as (int) as int (E)) as int (E) {
    return cb(1);
}
hidden<(E), (F)>(
    good as (int) as int (E),
    loud as (int) as int (F),
) as int (E) {
    return apply(loud);
}
main() {}
"#;
    let out = run_compiler("check", other_sym);
    let text = said(&out);
    assert!(!out.status.success() && text.contains("E6001"), "{text}");
    assert!(text.contains("declared: (E)"), "{text}");

    let cb_then_loud = r#"apply<(E)>(cb as (int) as int (E)) as int
                          (E) {
    return cb(1);
}
loud(x as int) as int (io) { print(x); return x; }
pass(x as int) as int (pure) { return x; }
outer<(E)>(cb as (int) as int (E)) as int (E) {
    apply(cb)~;
    apply(loud)~;
    return 0;
}
main() { outer(pass)~; }
"#;
    let out = run_compiler("check", cb_then_loud);
    let text = said(&out);
    assert!(!out.status.success() && text.contains("E6001"), "{text}");
    assert!(text.contains("declared: (E)"), "{text}");
}

#[test]
fn nested_function_inherits_effect_parameter_in_trace_and_writes() {
    let source = r#"pass(x as int) as int (pure) { return x; }
loud(x as int) as int (io) { print(x); return x; }
outer<(E)>(cb as (int) as int (E)) as int (E) {
    inner(f as (int) as int (E)) as int (E) { return f(1); }
    return inner(cb);
}
pure_ok() as int (pure) { return outer(pass); }
main() {
    print(pure_ok());
    print(outer(loud));
}
"#;
    let out = three_ways(source, 0);
    assert_eq!(String::from_utf8_lossy(&out.stdout), "1\n1\n1\n");

    let pure_bad = r#"loud(x as int) as int (io) { print(x); return x;
                      }
outer<(E)>(cb as (int) as int (E)) as int (E) {
    inner(f as (int) as int (E)) as int (E) { return f(1); }
    return inner(cb);
}
bad() (pure) { outer(loud)~; }
main() { bad(); }
"#;
    let out = run_compiler("check", pure_bad);
    let text = said(&out);
    assert!(!out.status.success() && text.contains("E6002"), "{text}");

    let write_ok = r#"struct Node { n as mut int; }
pass(n as MutRef<Node>) as int (pure) { return n.n; }
outer<(E)>(
    node as mut Node,
    cb as (MutRef<Node>) as int (E),
) as int (E) {
    inner(
        x as MutRef<Node>,
        f as (MutRef<Node>) as int (E),
    ) as int (E) {
        return f(x);
    }
    v as MutRef<Node> = node.mut_ref();
    return inner(v, cb);
}
f() (pure) {
    node as mut Node = Node { n = 1 };
    outer(node, pass)~;
}
main() { f(); }
"#;
    let out = run_compiler("check", write_ok);
    assert!(out.status.success(), "{}", said(&out));

    let write_bad = write_ok.replace(
        "pass(n as MutRef<Node>) as int (pure) { return n.n; }",
        "pass(n as MutRef<Node>) as int () { n.n = 9; return n.n; }",
    );
    let out = run_compiler("check", &write_bad);
    let text = said(&out);
    assert!(!out.status.success() && text.contains("E6002"), "{text}");
}

#[test]
fn two_hop_symbolic_trace_is_checked_in_deals_and_requires() {
    let deal_2hop = r#"apply<(E)>(cb as (int) as int (E)) as int (E) {
    return cb(1);
}
relay<(F)>(cb as (int) as int (F)) as int (F) { return apply(cb); }
loud(x as int) as int (io) { print(x); return x; }
cell Counter {
    atomic go() { relay(loud)~; }
}
main() {
    c as Cell<Counter> = create Counter();
    c.post().go();
}
"#;
    let out = run_compiler("check", deal_2hop);
    let text = said(&out);
    assert!(!out.status.success() && text.contains("E6007"), "{text}");
    assert!(text.contains("relay → apply"), "{text}");

    let req_2hop = r#"apply<(E)>(cb as (int) as bool (E)) as bool (E) {
    return cb(1);
}
relay<(F)>(cb as (int) as bool (F)) as bool (F) { return apply(cb); }
noisy(x as int) as bool (nondet) { return x > 0; }
check_it(n as int) as ~int (requires(relay(noisy))) { return n; }
main() { check_it(1)~; }
"#;
    let out = run_compiler("check", req_2hop);
    let text = said(&out);
    assert!(!out.status.success() && text.contains("E6002"), "{text}");

    let deal_safe_first = r#"apply<(E)>(cb as (int) as int (E)) as int
                             (E) {
    return cb(1);
}
safe(x as int) as int () { return x; }
middle<(G)>(cb as (int) as int (G)) as int (G) { return apply(cb); }
relay<(F)>(cb as (int) as int (F)) as int (F) {
    apply(safe)~;
    return middle(cb);
}
loud(x as int) as int (io) { print(x); return x; }
cell Counter {
    atomic go() { relay(loud)~; }
}
main() {
    c as Cell<Counter> = create Counter();
    c.post().go();
}
"#;
    let out = run_compiler("check", deal_safe_first);
    let text = said(&out);
    assert!(!out.status.success() && text.contains("E6007"), "{text}");
    assert!(
        text.contains("relay → middle → apply"),
        "expected exact failing path: {text}"
    );
}

#[test]
fn own_callback_does_not_hide_unconditional_call_and_path_points_right() {
    let ops = r#"private loud(x as int) as int (io) { print(x); return
                 x; }
public outer<(E)>(cb as (int) as int (E)) as int (E) {
    cb(1)~;
    return loud(7);
}
"#;
    let main_src = r#"use ops;
pass(x as int) as int (pure) { return x; }
f() (pure) { ops::outer(pass)~; }
main() { f(); }
"#;
    let out = run_modules("check", main_src, &[("ops", ops)]);
    let text = said(&out);
    assert!(!out.status.success() && text.contains("E6001"), "{text}");
    assert!(text.contains("ops::outer → ops::loud"), "{text}");

    let local_order = r#"apply<(E)>(cb as (int) as int (E)) as int (E)
                         {
    return cb(1);
}
loud(x as int) as int (io) { print(x); return x; }
outer<(E)>(cb as (int) as int (E)) as int (E) {
    apply(cb)~;
    return loud(1);
}
main() {}
"#;
    let out = run_compiler("check", local_order);
    let text = said(&out);
    assert!(!out.status.success() && text.contains("E6001"), "{text}");
    assert!(text.contains("outer → loud"), "{text}");
    assert!(!text.contains("outer → apply"), "{text}");
}

#[test]
fn pure_body_cannot_call_unconstrained_effect_callback_directly() {
    let direct = r#"loud(x as int) as int (io) { print(x); return x; }
outer<(E)>(cb as (int) as int (E)) as int (pure) {
    return cb(1);
}
main() { outer(loud)~; }
"#;
    let out = run_compiler("check", direct);
    let text = said(&out);
    assert!(!out.status.success() && text.contains("E6002"), "{text}");

    let via_id = r#"id<T>(x as T) as T { return x; }
loud(x as int) as int (io) { print(x); return x; }
outer<(E)>(cb as (int) as int (E)) as int (pure) {
    return id::<(int) as int (E)>(cb)(1);
}
main() { outer(loud)~; }
"#;
    let out = run_compiler("check", via_id);
    let text = said(&out);
    assert!(!out.status.success() && text.contains("E6002"), "{text}");

    let const_call = r#"const VALUE as int = 5;
main() { VALUE::<int>(1 + "x")~; }
"#;
    let out = run_compiler("check", const_call);
    let text = said(&out);
    assert!(
        !out.status.success()
            && text.contains("E4001")
            && text.contains("E4018"),
        "{text}"
    );
}
