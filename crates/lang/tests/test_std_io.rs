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
    let dir = std::env::temp_dir().join(format!("lang-io-{no}-{turn}"));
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
    assert_eq!(jit.stderr, run.stderr, "jit: {jit:?}");
    assert_eq!(ran.status.code(), run.status.code(), "{ran:?}");
    assert_eq!(ran.stdout, run.stdout, "exe: {ran:?}");
    assert_eq!(ran.stderr, run.stderr, "exe: {ran:?}");
    std::fs::remove_dir_all(&dir).ok();
    ran
}

const BYTES: &str = "report(v as ~u8) {
    v.then { |b| print(\"byte: {b}\"); }
     .or_else { print(\"byte: eof\"); };
}
main() {
    report(std::io::byte());
    report(std::io::byte());
}";

#[test]
fn a_byte_and_its_end_agree_three_ways() {
    let ran = three_ways(BYTES, b"A");
    assert!(ran.status.success(), "{ran:?}");
    let said = String::from_utf8_lossy(&ran.stdout);
    assert_eq!(said, "byte: 65\nbyte: eof\n");
}

const BAD_CHAR: &str = "main() {
    bad as ~(~char) = std::io::char();
    bad.then { |inner|
        inner.then { |c| print(\"char: {c}\"); }
             .or_else { print(\"char: invalid\"); };
    }.or_else { print(\"char: eof\"); };
    after as ~u8 = std::io::byte();
    after.then { |b| print(\"after: {b}\"); }
         .or_else { print(\"after: eof\"); };
}";

#[test]
fn a_bad_continuation_keeps_the_next_byte_three_ways() {
    let ran = three_ways(BAD_CHAR, &[0xC3, b'A']);
    assert!(ran.status.success(), "{ran:?}");
    let said = String::from_utf8_lossy(&ran.stdout);
    assert_eq!(said, "char: invalid\nafter: 65\n");
}

const CURSOR: &str = "main() {
    l as ~(~string) = std::io::line(bytes(5));
    l.then { |inner|
        inner.then { |s| print(\"line: {s}\"); }
             .or_else { print(\"line: long\"); };
    }.or_else { print(\"line: eof\"); };
    b as ~u8 = std::io::byte();
    b.then { |x| print(\"byte: {x}\"); }
     .or_else { print(\"byte: eof\"); };
    c as ~(~char) = std::io::char();
    c.then { |inner|
        inner.then { |x| print(\"char: {x}\"); }
             .or_else { print(\"char: bad\"); };
    }.or_else { print(\"char: eof\"); };
    k as ~List<u8> = std::io::chunk(bytes(2));
    k.then { |xs| print(\"chunk: {xs.len()}\"); }
     .or_else { print(\"chunk: eof\"); };
}";

#[test]
fn one_cursor_is_shared_by_all_readers_three_ways() {
    let ran = three_ways(CURSOR, b"AB\nA\xD0\x96CD");
    assert!(ran.status.success(), "{ran:?}");
    let said = String::from_utf8_lossy(&ran.stdout);
    assert_eq!(said, "line: AB\nbyte: 65\nchar: Ж\nchunk: 2\n");
}

const LIMITS: &str = "main() {
    chunk as ~List<u8> = std::io::chunk(bytes(-5));
    chunk.then { |xs| print(\"chunk-neg: {xs.len()}\"); }
         .or_else { print(\"chunk-neg: eof\"); };
    exact as ~List<u8> = std::io::exact(bytes(-5));
    exact.then { |xs| print(\"exact-neg: {xs.len()}\"); }
         .or_else { print(\"exact-neg: eof\"); };
    big as ~List<u8> =
        std::io::chunk(bytes(9223372036854775807));
    big.then { |xs| print(\"chunk-max: {xs.len()}\"); }
       .or_else { print(\"chunk-max: eof\"); };
    end as ~List<u8> =
        std::io::bytes_to_end(bytes(9223372036854775807));
    end.then { |xs| print(\"end-max: {xs.len()}\"); }
       .or_else { print(\"end-max: bad\"); };
}";

#[test]
fn resource_limits_agree_three_ways() {
    let ran = three_ways(LIMITS, b"AB");
    assert!(ran.status.success(), "{ran:?}");
    let said = String::from_utf8_lossy(&ran.stdout);
    assert_eq!(
        said,
        "chunk-neg: 0\nexact-neg: 0\nchunk-max: 2\nend-max: 0\n"
    );
}

const TO_END_NEG: &str = "main() {
    end as ~List<u8> = std::io::bytes_to_end(bytes(-5));
    end.then { |xs| print(\"end-neg: {xs.len()}\"); }
       .or_else { print(\"end-neg: bad\"); };
}";

#[test]
fn to_end_with_zero_limit_agrees_three_ways() {
    let ran = three_ways(TO_END_NEG, b"AB");
    assert!(ran.status.success(), "{ran:?}");
    let said = String::from_utf8_lossy(&ran.stdout);
    assert_eq!(said, "end-neg: bad\n");
}

const WRITES: &str = "use std::io;
main() {
    io::write(\"out1|\");
    io::write(\"out2\\n\");
    io::eprint(\"err1|\");
    io::eprintln(\"err2\");
    print(\"line\");
}";

#[test]
fn writes_to_both_streams_agree_three_ways() {
    let ran = three_ways(WRITES, b"");
    assert!(ran.status.success(), "{ran:?}");
    let out = String::from_utf8_lossy(&ran.stdout);
    let err = String::from_utf8_lossy(&ran.stderr);
    assert_eq!(out, "out1|out2\nline\n");
    assert_eq!(err, "err1|err2\n");
}

const TO_END_NESTED: &str = "main() {
    result as ~List<u8> = std::io::bytes_to_end(bytes(3));
    result.then { |data|
        first as ~u8 = data.at(0);
        first.then { |a|
            print(\"to end: {data.len()} {a}\");
        };
    };
}";

#[test]
fn to_end_nested_then_agrees_three_ways() {
    let empty = three_ways(TO_END_NESTED, b"");
    assert!(empty.status.success(), "{empty:?}");
    assert!(empty.stdout.is_empty(), "{empty:?}");
    let one = three_ways(TO_END_NESTED, b"A");
    assert!(one.status.success(), "{one:?}");
    assert_eq!(String::from_utf8_lossy(&one.stdout), "to end: 1 65\n");
}
