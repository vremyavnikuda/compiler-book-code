use std::path::{Path, PathBuf};
use std::process::{Command, Output, Stdio};
use std::sync::atomic::{AtomicU64, Ordering};

#[path = "native.rs"]
mod native;
pub use native::build_native;

static NEXT: AtomicU64 = AtomicU64::new(0);

fn compiler(command: &str, source: &Path) -> Output {
    Command::new(env!("CARGO_BIN_EXE_lang"))
        .arg(command)
        .arg(source)
        .stdin(Stdio::null())
        .output()
        .unwrap()
}

fn temp_source(text: &str) -> (PathBuf, PathBuf) {
    let id = NEXT.fetch_add(1, Ordering::Relaxed);
    let serial = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .unwrap()
        .as_nanos();
    let dir = std::env::temp_dir()
        .join(format!("lang-cell-{}-{serial}-{id}", std::process::id()));
    std::fs::create_dir(&dir).unwrap();
    let source = dir.join("probe.lang");
    std::fs::write(&source, text).unwrap();
    (dir, source)
}

#[allow(dead_code)]
pub fn run_compiler(command: &str, text: &str) -> Output {
    let (dir, source) = temp_source(text);
    let out = compiler(command, &source);
    std::fs::remove_dir_all(dir).unwrap();
    out
}

pub fn three_ways(text: &str, code: i32) -> Output {
    let (dir, source) = temp_source(text);
    let run = compiler("run", &source);
    assert_eq!(run.status.code(), Some(code), "{run:?}\n{text}");
    let exe = build_native(&source);
    let jit = compiler("jit", &source);
    let exe = Command::new(exe)
        .stdin(Stdio::null())
        .output()
        .unwrap();
    for (mode, got) in [("jit", jit), ("exe", exe)] {
        assert_eq!(got.status.code(), Some(code), "{mode}: {got:?}\n{text}");
        assert_eq!(got.stdout, run.stdout, "{mode}: {got:?}\n{text}");
        if mode == "jit" || code == 101 {
            assert_eq!(got.stderr, run.stderr, "{mode}: {got:?}\n{text}");
        } else {
            assert!(got.stderr.is_empty(), "{mode}: {got:?}\n{text}");
        }
    }
    if code == 0 {
        let mut sink = lang_diagnostics::Sink::new();
        let (files, program) =
            lang::load(source.to_str().unwrap(), &mut sink);
        let program = program.unwrap();
        let prepared = lang::prepare(&program, &mut sink).unwrap();
        lang::run_native("probe", &program, &prepared.checked, &files)
            .unwrap();
        assert_eq!(lang_runtime::outstanding(), 0);
        assert_eq!(lang_runtime::live_cells(), 0);
    }
    std::fs::remove_dir_all(dir).unwrap();
    run
}
