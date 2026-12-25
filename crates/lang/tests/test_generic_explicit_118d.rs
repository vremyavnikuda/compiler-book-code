#![cfg(any(target_os = "linux", all(windows, target_env = "msvc")))]

#[path = "support/cells.rs"]
mod cells;

use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

use cells::three_ways;
use lang_diagnostics::Sink;

static NEXT: AtomicU64 = AtomicU64::new(0);

fn workshop(name: &str) -> PathBuf {
    let id = NEXT.fetch_add(1, Ordering::Relaxed);
    let dir = std::env::temp_dir().join(format!(
        "lang-explicit-{}-{id}-{name}",
        std::process::id(),
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn write_files(dir: &Path, files: &[(&str, &str)]) -> PathBuf {
    let mut entry = dir.join("main.lang");
    for (name, text) in files {
        let path = dir.join(name);
        std::fs::write(&path, text).unwrap();
        if *name == "main.lang" {
            entry = path;
        }
    }
    entry
}

fn diagnostics(name: &str, files: &[(&str, &str)]) -> Vec<(String, String)> {
    let dir = workshop(name);
    let entry = write_files(&dir, files);
    let mut sink = Sink::new();
    let shown = entry.to_string_lossy().to_string();
    let (_files, program) = lang::load(&shown, &mut sink);
    if let Ok(program) = program {
        let _ = lang::prepare(&program, &mut sink);
    }
    let said = sink
        .diagnostics()
        .iter()
        .map(|d| (d.code.text().to_string(), d.message.clone()))
        .collect();
    std::fs::remove_dir_all(&dir).ok();
    said
}

fn codes(name: &str, files: &[(&str, &str)]) -> Vec<String> {
    diagnostics(name, files)
        .into_iter()
        .map(|(code, _)| code)
        .collect()
}

fn fails(name: &str, files: &[(&str, &str)], code: &str) {
    let said = codes(name, files);
    assert!(
        said.iter().any(|c| c == code),
        "{name}: ожидалось {code}, получено {said:?}"
    );
}

fn fails_one(name: &str, files: &[(&str, &str)], code: &str) {
    let said = codes(name, files);
    assert_eq!(
        said,
        vec![code],
        "{name}: ожидалась одна {code}, получено {said:?}"
    );
}

fn says(name: &str, files: &[(&str, &str)], needle: &str) {
    let said = diagnostics(name, files);
    assert!(
        said.iter().any(|(_, message)| message.contains(needle)),
        "{name}: ожидалось «{needle}», получено {said:?}"
    );
}

fn compiler(command: &str, source: &Path) -> Output {
    Command::new(env!("CARGO_BIN_EXE_lang"))
        .arg(command)
        .arg(source)
        .stdin(Stdio::null())
        .output()
        .unwrap()
}

fn module_agrees(
    name: &str,
    files: &[(&str, &str)],
) -> String {
    let dir = workshop(name);
    let entry = write_files(&dir, files);
    let run = compiler("run", &entry);
    assert_eq!(run.status.code(), Some(0), "run: {run:?}");
    let jit = compiler("jit", &entry);
    assert_eq!(jit.status.code(), Some(0), "jit: {jit:?}");
    let exe = cells::build_native(&entry);
    let ran = Command::new(exe)
        .stdin(Stdio::null())
        .output()
        .unwrap();
    assert_eq!(ran.status.code(), Some(0), "exe: {ran:?}");
    assert_eq!(jit.stdout, run.stdout);
    assert_eq!(ran.stdout, run.stdout);
    let mut sink = Sink::new();
    let shown = entry.to_string_lossy().to_string();
    let (loaded, program) = lang::load(&shown, &mut sink);
    let program = program.expect("читается");
    let prepared =
        lang::prepare(&program, &mut sink).expect("собрано");
    lang::run_native(name, &program, &prepared.checked, &loaded)
        .expect("выполняется");
    assert_eq!(lang_runtime::outstanding(), 0);
    std::fs::remove_dir_all(&dir).ok();
    String::from_utf8_lossy(&run.stdout).to_string()
}

fn text(output: &Output) -> String {
    String::from_utf8_lossy(&output.stdout).to_string()
}

const FORMS: &str = r#"use std::pool;

identity<T>(x as T) as T (pure) {
    return x;
}

struct Box<T> {
    value as T;
}

struct Node {
    value as int;
}

wrapped<T>(x as T) as List<List<T>> {
    one as List<T> = [identity::<T>(x)];
    return [one];
}

levels<T>(_x as T) as int (pure) {
    return 1;
}

inc(x as int) as int (pure) {
    return x + 1;
}

ignore<T>(_x as T) as int (pure) {
    return 0;
}

main() {
    n as int = identity::<int>(5);
    m as mut Map<string, int> = Map::<string, int>();
    m.put("a", 1);
    b as Box<int> = Box::<int> { value = 1 };
    p as mut pool::Pool<Node> = pool::Pool::<Node>();
    h as pool::Handle<Node> = p.insert(
        Node { value = 7 },
    ).or_stop("h");
    xs as List<List<int>> = wrapped::<int>(2);
    f as (int) as int (no_capture) = (y as int) as int {
        return identity::<int>(y);
    };
    z as int = f(3);
    lvl as int = levels::<List<List<int>>>([]);
    fn as int = ignore::<(int) as int (no_capture)>(inc);
    print("{n} {m.len()} {b.value} {p.len()} {xs.len()} {z}");
    print("{lvl} {fn}");
    p.with_mut(h.duplicate(), (node as MutRef<Node>) {
        print("{node.value}");
    }).or_stop("w");
}"#;

#[test]
fn four_forms_run_the_same_three_ways() {
    let out = three_ways(FORMS, 0);
    assert_eq!(text(&out), "5 1 1 1 1 3\n1 0\n7\n");
}

#[test]
fn module_paths_take_explicit_arguments() {
    let a = r#"public struct Box<T> {
    public value as T;
}

public bump<T>(x as T) as T (pure) {
    return x;
}"#;
    let main = r#"use a;

main() {
    n as int = a::bump::<int>(1);
    b as a::Box<int> = a::Box::<int> { value = 2 };
    print("{n} {b.value}");
}"#;
    let out = module_agrees("module", &[("a.lang", a),
        ("main.lang", main)]);
    assert_eq!(out, "1 2\n");
}

#[test]
fn comparisons_and_shifts_keep_their_grouping() {
    let src = r#"pair(_x as bool, _y as bool) as int {
    return 0;
}

main() {
    a as int = 1;
    b as int = 2;
    c as int = 3;
    print("{pair(a < b, c > (a))}");
    xs as List<bool> = [a < b, c > (a)];
    print("{xs.len()}");
    ok as bool = a < b && c > (a);
    print("{ok}");
    n as int = c >> (a);
    print("{n}");
    m as bool = a < c >> (a);
    print("{m}");
    q as bool = a < b < c >> (a);
    print("{q}");
}"#;
    let out = three_ways(src, 0);
    assert_eq!(text(&out), "0\n2\ntrue\n1\nfalse\nfalse\n");
}

#[test]
fn a_mixed_chain_still_needs_one_direction() {
    let said = codes(
        "chain",
        &[(
            "main.lang",
            "main() { a as int = 1; b as bool = a < 2 > (a); }",
        )],
    );
    assert!(said.iter().any(|c| c == "E2010"), "{said:?}");
}

#[test]
fn a_pool_constructor_keeps_alloc_and_nondet() {
    let src = r#"use std::pool;

struct Node {
    value as int;
}

make_pool() as int (alloc, nondet, panic) {
    p as mut pool::Pool<Node> = pool::Pool::<Node>();
    return p.len();
}

main() {
    print("{make_pool()}");
}"#;
    let out = three_ways(src, 0);
    assert_eq!(text(&out), "0\n");
}

#[test]
fn a_pool_constructor_names_the_missing_nondet() {
    let src = r#"use std::pool;

struct Node {
    value as int;
}

make_pool() as int (alloc) {
    pool::Pool::<Node>()~;
    return 0;
}

main() {
    print("{make_pool()}");
}"#;
    fails("trace", &[("main.lang", src)], "E6001");
}

#[test]
fn an_explicit_argument_reaches_a_boxed_place() {
    let src = r#"struct Link<T> {
    next as mut ~T;
}

struct Node {
    value as int;
    link as mut Link<Node>;
}

edit<T>(link as MutRef<Link<T>>) {
    _r as MutRef<~T> = link.next.mut_ref();
}

main() {
    n as mut Node = Node {
        value = 1,
        link = Link { next~ },
    };
    r as MutRef<Link<Node>> = n.link.mut_ref();
    edit::<Node>(r);
}"#;
    fails("boxed", &[("main.lang", src)], "E5029");
}

#[test]
fn an_explicit_argument_to_a_string_link_is_fine() {
    let src = r#"struct Link<T> {
    next as mut ~T;
}

edit<T>(link as MutRef<Link<T>>) {
    _r as MutRef<~T> = link.next.mut_ref();
}

main() {
    s as mut Link<string> = Link { next~ };
    r as MutRef<Link<string>> = s.mut_ref();
    edit::<string>(r);
    print("ok");
}"#;
    let out = three_ways(src, 0);
    assert_eq!(text(&out), "ok\n");
}

#[test]
fn explicit_arguments_keep_the_const_rules() {
    let pure = r#"identity<T>(x as T) as T (pure) {
    return x;
}

const FIVE as int = identity::<int>(5);

main() {
    print("{FIVE}");
}"#;
    let out = three_ways(pure, 0);
    assert_eq!(text(&out), "5\n");

    let impure = r#"identity<T>(x as T) as T {
    return x;
}

const FIVE as int = identity::<int>(5);

main() {
    print("{FIVE}");
}"#;
    fails("const-impure", &[("main.lang", impure)], "E9008");

    let later = r#"identity<T>(x as T) as T (pure) {
    return x;
}

const A as int = identity::<int>(B);
const B as int = 2;

main() {
    print("{A}");
}"#;
    fails("const-later", &[("main.lang", later)], "E9007");

    let value = r#"identity<T>(x as T) as T (pure) {
    return x;
}

const A as int = identity::<int>(((x as int) as int {
    return x;
})(1));

main() {
    print("{A}");
}"#;
    fails("const-value", &[("main.lang", value)], "E9003");
}

const MODULE: &str = r#"public struct Box<T> {
    public value as T;
    public make(v as T) as State (alloc) {
        State { value = v }
    }
}

private struct Hidden<T> {
    public value as T;
}

public enum Color {
    Red(value as int),
}"#;

#[test]
fn a_target_and_its_arguments_must_agree() {
    fails(
        "arg-type",
        &[(
            "main.lang",
            r#"identity<T>(x as T) as T { return x; }
main() { identity::<int>("a")~; }"#,
        )],
        "E4001",
    );
    fails(
        "local-value",
        &[(
            "main.lang",
            r#"f(x as int) as int { return x; }
main() {
    cb as (int) as int = f;
    n as int = cb::<int>(1);
}"#,
        )],
        "E4004",
    );
    fails(
        "not-callable",
        &[(
            "main.lang",
            r#"main() {
    n as int = 3;
    m as int = n::<int>(n);
}"#,
        )],
        "E4001",
    );
    fails(
        "missing-fn",
        &[("main.lang", "main() { missing::<int>(1)~; }")],
        "E3001",
    );
    fails(
        "missing-ty",
        &[(
            "main.lang",
            r#"identity<T>(x as T) as T { return x; }
main() { identity::<Missing>(1)~; }"#,
        )],
        "E4002",
    );
}

#[test]
fn the_written_type_list_is_complete() {
    fails(
        "pair-arity",
        &[(
            "main.lang",
            r#"pair<A, B>(a as A, b as B) as A { return a; }
main() { pair::<int>(1, "two")~; }"#,
        )],
        "E4004",
    );
    fails(
        "no-generics",
        &[(
            "main.lang",
            r#"use std::math;
main() { math::min_i64::<int>(1, 2)~; }"#,
        )],
        "E4004",
    );
    fails(
        "map-arity",
        &[(
            "main.lang",
            "main() { m as mut Map<string, int> = \
             Map::<string>(); }",
        )],
        "E4004",
    );
}

#[test]
fn phantom_arguments_are_still_checked() {
    fails(
        "word",
        &[(
            "main.lang",
            r#"f<T>(x as T) as T { return x; }
main() { f::<(int) as int (typo)>(1)~; }"#,
        )],
        "E4002",
    );
    fails(
        "nested-key",
        &[(
            "main.lang",
            r#"f<T>(x as T) as T { return x; }
main() { f::<Map<f64, int>>(Map())~; }"#,
        )],
        "E4005",
    );
    fails(
        "phantom-key",
        &[(
            "main.lang",
            r#"f<T>() as int { return 1; }
main() { n as int = f::<Map<f64, int>>(); }"#,
        )],
        "E4005",
    );
}

#[test]
fn an_instance_checks_the_written_arguments_again() {
    let src = r#"inner<T>() as int {
    return 1;
}

outer<T>() as int {
    return inner::<Map<T, int>>();
}

main() {
    n as int = outer::<f64>();
    print("{n}");
}"#;
    fails_one("instance", &[("main.lang", src)], "E4005");
    says("instance", &[("main.lang", src)], "`T` cannot be a map key");
}

#[test]
fn references_and_owners_do_not_go_into_a_type() {
    fails(
        "reference",
        &[(
            "main.lang",
            r#"struct Node { n as int; }
identity<T>(x as T) as T { return x; }
main() {
    x as mut Node = Node { n = 1 };
    r as Ref<Node> = x.ref();
    identity::<Ref<Node>>(r)~;
}"#,
        )],
        "E5018",
    );
    fails(
        "pointer",
        &[(
            "main.lang",
            r#"identity<T>(x as T) as T { return x; }
main() {
    x as mut int = 1;
    p as *mut int = &mut x;
    identity::<*mut int>(p)~;
}"#,
        )],
        "E5018",
    );
    fails(
        "cell-owner",
        &[(
            "main.lang",
            r#"cell C { n as mut int; }
identity<T>(x as T) as T { return x; }
main() {
    c as mut C = create C();
    identity::<Cell<C>>(c)~;
}"#,
        )],
        "E5018",
    );
}

#[test]
fn the_map_constructor_takes_two_written_types() {
    fails(
        "map-key",
        &[(
            "main.lang",
            "main() { m as mut Map<f64, int> = \
             Map::<f64, int>(); }",
        )],
        "E4005",
    );
    fails(
        "map-args",
        &[(
            "main.lang",
            "main() { m as mut Map<string, int> = \
             Map::<string, int>(1); }",
        )],
        "E4009",
    );
}

#[test]
fn state_and_cells_keep_their_own_forms() {
    fails(
        "state-call",
        &[(
            "main.lang",
            r#"struct Node {
    make() as State (alloc) { State {} }
    touch() {
        n as Node = State::<int>();
    }
}
main() {
    n as mut Node = Node();
    n.touch();
}"#,
        )],
        "E3006",
    );
    fails(
        "cell-call",
        &[(
            "main.lang",
            r#"cell C { n as mut int; }
main() {
    c as mut C = C::<int>();
}"#,
        )],
        "E6016",
    );
}

#[test]
fn a_form_is_refused_before_its_types() {
    fails(
        "no-make",
        &[(
            "main.lang",
            r#"struct Box<T> { value as T; }
main() { b as Box<int> = Box::<int>(1); }"#,
        )],
        "E4011",
    );
    fails(
        "field-value",
        &[(
            "main.lang",
            r#"struct Box<T> { value as T; }
main() { b as Box<int> = Box::<int> { value = "a" }; }"#,
        )],
        "E4001",
    );
}

#[test]
fn a_qualified_constructor_checks_its_argument() {
    let main = r#"use a;

main() {
    e as a::Ent<int> = a::Ent::<int>("x");
    print("{e.value}");
}"#;
    let a = r#"public struct Ent<T> {
    public value as T;
    public make(v as T) as State (alloc) {
        State { value = v }
    }
}"#;
    fails(
        "module-make",
        &[("a.lang", a), ("main.lang", main)],
        "E4001",
    );
}

#[test]
fn closed_names_are_refused_in_written_arguments() {
    let main = r#"use a;

hold<T>(x as T) as T { return x; }

main() {
    n as int = hold::<a::Hidden<int>>(0);
    print("{n}");
}"#;
    fails(
        "hidden-arg",
        &[("a.lang", MODULE), ("main.lang", main)],
        "E8003",
    );
    let literal = r#"use a;

main() {
    h as a::Hidden<int> = a::Hidden::<int> { value = 1 };
    print("{h.value}");
}"#;
    fails(
        "hidden-lit",
        &[("a.lang", MODULE), ("main.lang", literal)],
        "E8003",
    );
}

#[test]
fn a_variant_takes_no_type_arguments() {
    let main = r#"use a;

main() {
    c as a::Color = a::Color::Red::<int> { value = 1 };
    print("{c}");
}"#;
    fails(
        "variant-args",
        &[("a.lang", MODULE), ("main.lang", main)],
        "E4004",
    );
}

#[test]
fn postfix_after_unqualified_explicit_literal_works() {
    let main = r#"struct Box<T> { value as T; }

main() {
    print(Box::<int> { value = 1 }.value);
}"#;
    let out = module_agrees("lit-postfix", &[("main.lang", main)]);
    assert_eq!(out, "1\n");
}

#[test]
fn map_keys_in_consts_defaults_and_generic_wrappers() {
    let in_const = r#"f<T>() as int (pure) { return 1; }
const A as int = f::<Map<f64, int>>();
main() { print(A); }"#;
    fails_one("const-phantom-map", &[("main.lang", in_const)], "E4005");

    let in_default = r#"f<T>() as int (pure) { return 1; }
struct Hold { n as int = f::<Map<f64, int>>(); }
main() { h as Hold = Hold {}; print(h.n); }"#;
    fails_one(
        "default-phantom-map",
        &[("main.lang", in_default)],
        "E4005",
    );

    let unproved = r#"f<T>() as int (pure) { return 1; }
outer<T>() as int (pure) { return f::<Map<T, int>>(); }
main() { print(outer::<f64>()); }"#;
    fails_one(
        "generic-map-unproved-single",
        &[("main.lang", unproved)],
        "E4005",
    );

    let ok_box = r#"struct Box<T> { value as T; }
f<T>() as int (pure) { return 1; }
outer<T>() as int (pure) { return f::<Box<T>>(); }
main() { print(outer::<Map<string, int>>()); }"#;
    let out =
        module_agrees("generic-box-map-ok", &[("main.lang", ok_box)]);
    assert_eq!(out, "1\n");

    let bad_box = r#"struct Box<T> { value as T; }
f<T>() as int (pure) { return 1; }
outer<T>() as int (pure) { return f::<Box<T>>(); }
main() { print(outer::<Map<f64, int>>()); }"#;
    fails_one(
        "generic-box-map-bad",
        &[("main.lang", bad_box)],
        "E4005",
    );

    let nested_map = r#"main() { Map::<int, Map<f64, int>>()~; }"#;
    fails_one(
        "nested-map-single",
        &[("main.lang", nested_map)],
        "E4005",
    );

    let key_map = r#"main() { Map::<Map<f64, int>, int>()~; }"#;
    fails_one("key-map-single", &[("main.lang", key_map)], "E4005");

    let phantom_holder = r#"struct Phantom<T> { tag as int; }
f<T>() as int { return 1; }
main() { f::<Phantom<Map<f64, int>>>()~; }"#;
    fails_one(
        "phantom-holder-map",
        &[("main.lang", phantom_holder)],
        "E4005",
    );

    let fn_arg_map = r#"f<T>() as int { return 1; }
main() { f::<(Map<f64, int>) as int>()~; }"#;
    fails_one("fn-arg-map", &[("main.lang", fn_arg_map)], "E4005");
}

#[test]
fn single_diagnostics_and_order_match_spec() {
    let no_make = r#"struct Box<T> { value as T; }
main() { Box::<int, int>(1)~; }"#;
    fails_one("no-make-order", &[("main.lang", no_make)], "E4011");

    let state_out = r#"main() { State::<int>()~; }"#;
    fails_one("state-outside", &[("main.lang", state_out)], "E3006");

    let ref_int = r#"f<T>() as int { return 1; }
main() { f::<Ref<int>>()~; }"#;
    fails_one("phantom-ref-int", &[("main.lang", ref_int)], "E5018");

    let mutref_int = r#"f<T>() as int { return 1; }
main() { f::<MutRef<int>>()~; }"#;
    fails_one(
        "phantom-mutref-int",
        &[("main.lang", mutref_int)],
        "E5018",
    );
}
