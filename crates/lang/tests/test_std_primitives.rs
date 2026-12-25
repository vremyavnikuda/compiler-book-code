#![cfg(any(target_os = "linux", all(windows, target_env = "msvc")))]

#[path = "support/native.rs"]
mod native;

use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};

fn workshop() -> PathBuf {
    static NEXT: std::sync::atomic::AtomicU32 =
        std::sync::atomic::AtomicU32::new(0);
    let turn = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let no = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .expect("часы идут вперёд")
        .as_nanos();
    let dir = std::env::temp_dir()
        .join(format!("lang-std-{no}-{turn}"));
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn fed(mut cmd: Command, input: &[u8]) -> Output {
    use std::io::Write;
    cmd.stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    let mut child = cmd.spawn().expect("процесс запускается");
    child
        .stdin
        .take()
        .expect("вход открыт")
        .write_all(input)
        .expect("вход пишется");
    child.wait_with_output().expect("процесс кончается")
}

fn compiler(command: &str, source: &Path, input: &[u8]) -> Output {
    let mut cmd = Command::new(env!("CARGO_BIN_EXE_lang"));
    cmd.arg(command).arg(source);
    fed(cmd, input)
}

fn three_ways(text: &str, input: &[u8]) -> Output {
    let dir = workshop();
    let source = dir.join("probe.lang");
    std::fs::write(&source, text).unwrap();
    let run = compiler("run", &source, input);
    let jit = compiler("jit", &source, input);
    let exe = native::build_native(&source);
    let mut cmd = Command::new(&exe);
    cmd.current_dir(&dir);
    let ran = fed(cmd, input);
    assert_eq!(jit.status.code(), run.status.code(), "{jit:?}");
    assert_eq!(jit.stdout, run.stdout, "jit: {jit:?}");
    assert_eq!(ran.status.code(), run.status.code(), "{ran:?}");
    assert_eq!(ran.stdout, run.stdout, "exe: {ran:?}");
    assert_eq!(ran.stderr, run.stderr, "exe: {ran:?}");
    std::fs::remove_dir_all(&dir).ok();
    ran
}

const TEXT: &str = "main() {
    s as string = \"AЖ💡\\0\";
    v as Ref<string> = s.ref();
    print(std::text::byte_len(v));
    print(std::text::char_len(v));
    print(std::text::char_at(v, 0).or('?'));
    print(std::text::char_at(v, 1).or('?'));
    print(std::text::char_at(v, 3).or('?'));
    print(std::text::char_at(v, 7).or('?') == '\\0');
    print(std::text::char_at(v, 2).or('?'));
    print(std::text::char_at(v, 4).or('?'));
    print(std::text::char_at(v, 5).or('?'));
    print(std::text::char_at(v, 6).or('?'));
    print(std::text::char_at(v, 8).or('?'));
    print(std::text::char_at(v, -1).or('?'));
    print(std::text::byte_at(v, 2).or(0));
    print(std::text::byte_at(v, 7).or(1));
    print(std::text::byte_at(v, 8).or(99));
    print(std::text::byte_len(\"abc\"));
    print(std::text::byte_at(\"abc\", 1).or(0));
}";

#[test]
fn utf8_text_reads_the_same_three_ways() {
    let ran = three_ways(TEXT, b"");
    assert!(ran.status.success(), "{ran:?}");
    let said = String::from_utf8_lossy(&ran.stdout);
    let want = "8\n4\nA\nЖ\n💡\ntrue\n?\n?\n?\n?\n?\n?\n150\n0\n99\n3\n98\n";
    assert_eq!(said, want);
}

const FROM_BYTES: &str = "main() {
    ok as List<u8> = [65, 208, 150];
    s as string = std::text::from_bytes(ok).or(\"bad\");
    print(s);
    empty as List<u8> = [];
    e as string = std::text::from_bytes(empty).or(\"bad\");
    print(\"[{e}]\");
    bad as List<u8> = [237, 160, 128];
    b as string = std::text::from_bytes(bad).or(\"rejected\");
    print(b);
    p as List<u8> = [65, 208, 150, 240, 159, 146, 161, 0];
    t as string = std::text::from_bytes(p).or(\"bad\");
    view as Ref<string> = t.ref();
    print(std::text::char_at(view, 7).or('?') == '\\0');
    print(t.len());
}";

#[test]
fn from_bytes_answers_the_same_three_ways() {
    let ran = three_ways(FROM_BYTES, b"");
    assert!(ran.status.success(), "{ran:?}");
    let said = String::from_utf8_lossy(&ran.stdout);
    assert_eq!(said, "AЖ\n[]\nrejected\ntrue\n4\n");
}

const LIMITS: &str = "report(v as ~(~string)) {
    match v {
        s as string => { print(\"line {s}\"); },
        bad as ~string => { print(\"long\"); },
        ~ => { print(\"eof\"); },
    };
}
main() {
    report(std::io::line(bytes(-5)));
    report(std::io::line(bytes(-1)));
    report(std::io::line(bytes(9223372036854775807)));
}";

#[test]
fn a_negative_limit_is_zero_three_ways() {
    let ran = three_ways(LIMITS, b"a\nb\nc\n");
    assert!(ran.status.success(), "{ran:?}");
    let said = String::from_utf8_lossy(&ran.stdout);
    assert_eq!(said, "long\nlong\nline c\n");
}

#[test]
fn end_of_input_is_the_same_three_ways() {
    let ran = three_ways(LIMITS, b"");
    assert!(ran.status.success(), "{ran:?}");
    let said = String::from_utf8_lossy(&ran.stdout);
    assert_eq!(said, "eof\neof\neof\n");
}

#[test]
fn from_bytes_leaves_no_blocks() {
    let dir = workshop();
    let source = dir.join("probe.lang");
    std::fs::write(
        &source,
        "main() {
            ok as List<u8> = [65];
            s as string = std::text::from_bytes(ok).or(\"bad\");
            print(s);
            bad as List<u8> = [237, 160, 128];
            t as string = std::text::from_bytes(bad).or(\"no\");
            print(t);
        }",
    )
    .unwrap();
    let shown = source.to_string_lossy().to_string();
    let mut sink = lang_diagnostics::Sink::new();
    let (files, program) = lang::load(&shown, &mut sink);
    let program = program.expect("читается");
    let prepared = lang::prepare(&program, &mut sink)
        .unwrap_or_else(|| {
            panic!("собрано: {:?}", sink.diagnostics())
        });
    assert!(!sink.has_errors(), "{:?}", sink.diagnostics());
    lang::run_native("probe", &program, &prepared.checked, &files)
        .expect("запуск без утечек");
    assert_eq!(lang_runtime::outstanding(), 0, "блоки остались");
    std::fs::remove_dir_all(&dir).ok();
}

const TEXT_AND_PARSE: &str = r#"use std::text;
use std::parse;

same(left as Ref<string>, right as Ref<string>) as bool (pure) {
    return text::equals_ignore_case(left, right);
}

roundtrip(input as Ref<string>, encoding as text::Encoding) as int {
    data as List<u8> = text::encode(input, encoding);
    size as int = data.len();
    back as string = text::decode(data, encoding).or_stop("кодек");
    assert back == input;
    return size;
}

main() {
    assert text::slice("abcdef", 1, 4).or("bad") == "bcd";
    assert text::slice("Ж", 1, 1).or("bad") == "bad";
    assert text::slice("Ж", 2, 2).or("bad") == "";
    assert text::slice("Ж", -1, 1).or("bad") == "bad";
    assert text::slice("Ж", 1, 2).or("bad") == "bad";
    print("slice=ok");

    parts as List<string> = text::split(",a,,b,", ",");
    assert parts.len() == 5;
    items as Ref<List<string>> = parts.ref();
    assert text::join(items, ":") == ":a::b:";
    assert text::split("", ",").len() == 1;
    assert text::split("", "").len() == 0;
    assert text::split("Ж💡", "").len() == 2;
    empty as List<string> = [];
    empty_view as Ref<List<string>> = empty.ref();
    assert text::join(empty_view, "-") == "";
    print("split_join=ok");

    assert text::replace("aaa", "aa", "x") == "xa";
    assert text::replace("Ж💡", "", "-") == "-Ж-💡-";
    assert text::repeat("ab", 3).or("bad") == "ababab";
    assert text::repeat("ab", 0).or("bad") == "";
    assert text::repeat("ab", -1).or("bad") == "bad";
    assert text::concat("Ж", "💡") == "Ж💡";
    print("replace_repeat_concat=ok");

    assert text::trim("\u{85}\u{2009}a\u{3000}") == "a";
    assert text::trim("\0") == "\0";
    assert text::trim_start("  a  ") == "a  ";
    assert text::trim_end("  a  ") == "  a";
    print("trim=ok");

    assert roundtrip("AЖ💡", text::Encoding::Utf8) == 7;
    assert roundtrip("AЖ💡", text::Encoding::Utf16Le) == 8;
    assert roundtrip("AЖ💡", text::Encoding::Utf16Be) == 8;
    assert roundtrip("AЖ💡", text::Encoding::Utf32Le) == 12;
    assert roundtrip("AЖ💡", text::Encoding::Utf32Be) == 12;
    print("codecs=ok");

    strict_a as List<u8> = [0, 216, 65, 0];
    strict as ~string = text::decode(
        strict_a, text::Encoding::Utf16Le,
    );
    strict.then { |value|
        print("strict=ok:{value}");
    }.or_else {
        print("strict={~}");
    };
    lossy_a as List<u8> = [0, 216, 65, 0];
    repaired as string = text::decode_lossy(
        lossy_a, text::Encoding::Utf16Le,
    );
    assert repaired == "\u{FFFD}A";
    lossy_b as List<u8> = [225, 128, 65];
    assert text::decode_lossy(lossy_b, text::Encoding::Utf8)
        == "\u{FFFD}A";
    lossy_c as List<u8> = [237, 160, 128];
    assert text::decode_lossy(lossy_c, text::Encoding::Utf8)
        == "\u{FFFD}\u{FFFD}\u{FFFD}";
    lossy_d as List<u8> = [65, 0, 0, 0, 255, 255, 255];
    assert text::decode_lossy(lossy_d, text::Encoding::Utf32Le)
        == "A\u{FFFD}";
    lossy_e as List<u8> = [216, 0, 0, 65];
    assert text::decode_lossy(lossy_e, text::Encoding::Utf16Be)
        == "\u{FFFD}A";
    lossy_f as List<u8> = [0, 0, 216, 0];
    assert text::decode_lossy(lossy_f, text::Encoding::Utf32Be)
        == "\u{FFFD}";
    valid_8 as List<u8> = text::encode("AЖ", text::Encoding::Utf8);
    assert text::decode_lossy(valid_8, text::Encoding::Utf8) == "AЖ";
    valid_le as List<u8> = text::encode("AЖ", text::Encoding::Utf16Le);
    assert text::decode_lossy(valid_le, text::Encoding::Utf16Le)
        == "AЖ";
    valid_a as List<u8> = text::encode("AЖ", text::Encoding::Utf16Be);
    assert text::decode_lossy(valid_a, text::Encoding::Utf16Be)
        == "AЖ";
    valid_32 as List<u8> = text::encode("AЖ", text::Encoding::Utf32Le);
    assert text::decode_lossy(valid_32, text::Encoding::Utf32Le)
        == "AЖ";
    valid_b as List<u8> = text::encode("AЖ", text::Encoding::Utf32Be);
    assert text::decode_lossy(valid_b, text::Encoding::Utf32Be)
        == "AЖ";
    print("lossy=ok");

    assert text::case_fold("Straße") == "strasse";
    assert text::case_fold("Σς") == "σσ";
    assert same("Straße", "STRASSE");
    assert same("ς", "σ");
    assert !same("é", "e\u{301}");
    assert !same("a", "");
    assert !same("", "a");
    assert text::case_fold("") == "";
    print("fold=ok");

    low as int = -9223372036854775808;
    high as int = 9223372036854775807;
    for base in 2..37 {
        assert parse::int("10", base).or(0) == base;
    }
    assert parse::int("-9223372036854775808", 10).or(0) == low;
    assert parse::int("+9223372036854775807", 10).or(0) == high;
    assert parse::int("-0", 10).or(1) == 0;
    assert parse::int("111", 2).or(0) == 7;
    assert parse::int("z", 36).or(0) == 35;
    assert parse::int("af", 16).or(0) == 175;
    print("int=ok");

    too_big as ~int = parse::int("9223372036854775808", 10);
    too_big.then { |n|
        print("int_overflow=ok:{n}");
    }.or_else {
        print("int_overflow={~}");
    };
    bad_syntax as ~int = parse::int("9", 8);
    bad_syntax.then { |n|
        print("int_syntax=ok:{n}");
    }.or_else {
        print("int_syntax={~}");
    };
    bad_radix as ~int = parse::int("1", 37);
    bad_radix.then { |n|
        print("int_radix=ok:{n}");
    }.or_else {
        print("int_radix={~}");
    };

    unsigned_high as u64 = 18446744073709551615;
    assert parse::u64("18446744073709551615", 10).or(0)
        == unsigned_high;
    assert parse::u64("+000101", 2).or(0) == 5;
    negative as ~u64 = parse::u64("-0", 10);
    negative.then { |n|
        print("u64_minus=ok:{n}");
    }.or_else {
        print("u64_minus={~}");
    };
    u64_over as ~u64 = parse::u64("18446744073709551616", 10);
    u64_over.then { |n|
        print("u64_overflow=ok:{n}");
    }.or_else {
        print("u64_overflow={~}");
    };
    print("done");
}"#;

#[test]
fn text_and_parse_agree_three_ways() {
    let ran = three_ways(TEXT_AND_PARSE, b"");
    assert!(ran.status.success(), "{ran:?}");
    let said = String::from_utf8_lossy(&ran.stdout);
    let lines: Vec<&str> = said.lines().collect();
    assert_eq!(lines.len(), 15, "{said}");
    let said_code = |i: usize, want: &str| {
        assert!(lines[i].starts_with(want), "{}", lines[i]);
    };
    assert_eq!(lines[0], "slice=ok");
    assert_eq!(lines[1], "split_join=ok");
    assert_eq!(lines[2], "replace_repeat_concat=ok");
    assert_eq!(lines[3], "trim=ok");
    assert_eq!(lines[4], "codecs=ok");
    said_code(5, "strict=R1012 ");
    assert_eq!(lines[6], "lossy=ok");
    assert_eq!(lines[7], "fold=ok");
    assert_eq!(lines[8], "int=ok");
    said_code(9, "int_overflow=R1001 ");
    said_code(10, "int_syntax=R1012 ");
    said_code(11, "int_radix=R1012 ");
    said_code(12, "u64_minus=R1012 ");
    said_code(13, "u64_overflow=R1001 ");
    assert_eq!(lines[14], "done");
}

fn prepared(
    text: &str,
) -> (lang_diagnostics::SourceFile, lang_tree::Program, lang_check::CheckArtifact)
{
    let mut sink = lang_diagnostics::Sink::new();
    let file = lang_diagnostics::SourceFile::new(0, "проба", text);
    let tokens = lang_lexer::Lexer::new(&file, &mut sink).tokenize();
    let program = lang_parser::parse(tokens, &mut sink);
    let prepared = lang::prepare(&program, &mut sink)
        .unwrap_or_else(|| panic!("{:?}", sink.diagnostics()));
    (file, program, prepared.checked)
}

const POOL_PARTS: &str = "main() {
    first as u64 = pool_next_id();
    second as u64 = pool_next_id();
    assert first > 0;
    assert second > first;
    stale as ~bool = stale_handle();
    stale.then { |yes| print(\"present {yes}\"); }.or_else {
        shown as string = \"{~}\";
        view as Ref<string> = shown.ref();
        assert utf8_char_at(view, 0).or('?') == 'R';
        assert utf8_char_at(view, 1).or('?') == '1';
        assert utf8_char_at(view, 2).or('?') == '0';
        assert utf8_char_at(view, 3).or('?') == '2';
        assert utf8_char_at(view, 4).or('?') == '3';
        assert utf8_char_at(view, 5).or('?') == ' ';
        assert utf8_char_at(view, 6).or('?') == 'S';
    };
}";

#[test]
fn pool_parts_answer_the_same_on_both_paths() {
    let (file, program, checked) = prepared(POOL_PARTS);
    let mut out = Vec::new();
    lang_interp::run(&program, &mut out)
        .expect("обход без аварий");
    assert!(out.is_empty(), "{out:?}");
    lang::run_native("probe", &program, &checked, &[file])
        .expect("машинный код без аварий");
    assert_eq!(lang_runtime::outstanding(), 0, "блоки остались");
}

const EMPTY_MAKE: &str = "entity Node {
    value as int;
}

entity Box<T> {
    filled as mut bool;

    make() as State {
        State { filled = false }
    }

    fill(_v as T) mut {
        state.filled = true;
    }

    ready() as bool {
        return state.filled;
    }
}

make_box() as Box<Node> {
    return Box();
}

main() {
    p as mut Box<Node> = Box();
    n as Node = Node { value = 7 };
    print(n.value);
    p.fill(n);
    print(p.ready());
    q as mut Box<Node> = make_box();
    m as Node = Node { value = 9 };
    print(m.value);
    q.fill(m);
    print(q.ready());
}";

#[test]
fn an_empty_constructor_takes_its_type_from_the_place() {
    let ran = three_ways(EMPTY_MAKE, b"");
    assert!(ran.status.success(), "{ran:?}");
    let said = String::from_utf8_lossy(&ran.stdout);
    assert_eq!(said, "7\ntrue\n9\ntrue\n");
}

const STEP_THROUGH_MUT_REF: &str = "entity Node {
    value as mut int;
}

struct Slot<T> {
    value as mut ~T;
}

entity Pool<T> {
    slots as mut List<Slot<T>>;

    make() as State {
        State { slots = [] }
    }

    put(v as T) mut {
        state.slots.push(Slot { value = v });
    }

    edit(at as int, change as (MutRef<T>) as ()) as ~bool mut {
        place as MutRef<~T> = state.slots[at].value.mut_ref();
        return place.then { |node| change(node); true };
    }
}

bump(node as MutRef<Node>) {
    node.value = node.value + 1;
    print(\"bumped {node.value}\");
}

main() {
    p as mut Pool<Node> = Pool();
    n as Node = Node { value = 41 };
    p.put(n);
    ok as ~bool = p.edit(0, bump);
    ok.then { |done| print(\"edited {done}\"); }.or_else {
        print(\"failed {~}\");
    };
}";

#[test]
fn a_step_through_a_mut_ref_agrees_three_ways() {
    let ran = three_ways(STEP_THROUGH_MUT_REF, b"");
    assert!(ran.status.success(), "{ran:?}");
    let said = String::from_utf8_lossy(&ran.stdout);
    assert_eq!(said, "bumped 42\nedited true\n");
}

#[test]
fn a_step_through_a_mut_ref_leaves_no_blocks() {
    let (file, program, checked) = prepared(STEP_THROUGH_MUT_REF);
    lang::run_native("probe", &program, &checked, &[file])
        .expect("машинный код без утечек");
    assert_eq!(lang_runtime::outstanding(), 0, "блоки остались");
}

const EMPTY_STEP: &str = "entity Node {
    value as mut int;
}

struct Slot<T> {
    value as mut ~T;
}

entity Pool<T> {
    slots as mut List<Slot<T>>;

    make() as State {
        State { slots = [] }
    }

    edit(at as int, change as (MutRef<T>) as ()) as ~bool mut {
        place as MutRef<~T> = state.slots[at].value.mut_ref();
        return place.then { |node| change(node); true };
    }
}

bump(node as MutRef<Node>) {
    node.value = node.value + 1;
}

main() {
    p as mut Pool<Node> = Pool();
    p.slots.push(Slot { value~ });
    ok as ~bool = p.edit(0, bump);
    ok.then { |done| print(\"edited {done}\"); }.or_else {
        print(\"empty {~}\");
    };
}";

#[test]
fn a_step_through_a_mut_ref_keeps_the_cause() {
    let ran = three_ways(EMPTY_STEP, b"");
    assert!(ran.status.success(), "{ran:?}");
    let said = String::from_utf8_lossy(&ran.stdout);
    assert!(
        said.starts_with("empty R1021 FieldUnset"),
        "{said}"
    );
}

fn freed_lines(text: &str) -> String {
    let dir = workshop();
    let source = dir.join("probe.lang");
    std::fs::write(&source, text).unwrap();
    let said = compiler("free", &source, b"");
    assert!(
        said.status.success(),
        "free: {}",
        String::from_utf8_lossy(&said.stderr)
    );
    let out = String::from_utf8_lossy(&said.stdout).to_string();
    std::fs::remove_dir_all(&dir).ok();
    out
}

fn assert_owner_lives_to_the_read(
    text: &str,
    owner: &str,
    want: &str,
) {
    let ran = three_ways(text, b"");
    assert!(ran.status.success(), "{ran:?}");
    assert_eq!(String::from_utf8_lossy(&ran.stdout), want);
    let freed = freed_lines(text);
    let lines: Vec<&str> =
        freed.lines().filter(|l| l.contains(owner)).collect();
    assert_eq!(lines.len(), 2, "{freed}");
    assert!(
        lines.iter().any(|l| l.contains("block 3, after instruction")),
        "{freed}"
    );
    assert!(
        lines.iter().any(|l| l.contains("on edge 2 -> 4")),
        "{freed}"
    );
    assert!(
        !lines.iter().any(|l| {
            l.contains("block 2,") || l.contains("on edge 2 -> 3")
        }),
        "{freed}"
    );
    let (file, program, checked) = prepared(text);
    lang::run_native("probe", &program, &checked, &[file])
        .expect("машинный код без утечек");
    assert_eq!(lang_runtime::outstanding(), 0, "блоки остались");
}

const STEP_THROUGH_LOCAL: &str = "entity Node {
    value as mut int;
}

main() {
    v as mut ~Node = Node { value = 7 };
    edit as MutRef<~Node> = v.mut_ref();
    a as ~int = edit.then { |n| n.value };
    print(a.or(0));
    view as Ref<~Node> = v.ref();
    b as ~int = view.then { |n| n.value };
    print(b.or(0));
}";

#[test]
fn a_step_through_a_local_owner_keeps_it_alive() {
    assert_owner_lives_to_the_read(
        STEP_THROUGH_LOCAL,
        "free v#",
        "7\n7\n",
    );
}

const STEP_THROUGH_LIST: &str = "entity Node {
    value as mut int;
}

struct Slot<T> {
    value as mut ~T;
}

main() {
    xs as mut List<Slot<Node>> = [];
    xs.push(Slot { value = Node { value = 5 } });
    edit as MutRef<~Node> = xs[0].value.mut_ref();
    a as ~int = edit.then { |n| n.value };
    print(a.or(0));
    view as Ref<~Node> = xs[0].value.ref();
    b as ~int = view.then { |n| n.value };
    print(b.or(0));
}";

#[test]
fn a_step_through_a_list_owner_keeps_it_alive() {
    assert_owner_lives_to_the_read(
        STEP_THROUGH_LIST,
        "free xs#",
        "5\n5\n",
    );
}
