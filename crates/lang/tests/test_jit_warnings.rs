use std::path::{Path, PathBuf};
use std::process::{Command, Output};

fn compiler(command: &str, source: &Path) -> Output {
    Command::new(env!("CARGO_BIN_EXE_lang"))
        .arg(command)
        .arg(source)
        .output()
        .expect("компилятор запускается")
}

fn workshop(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "lang-jit-warn-{}-{name}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn source(name: &str, text: &str) -> (PathBuf, PathBuf) {
    let dir = workshop(name);
    let path = dir.join("probe.lang");
    std::fs::write(&path, text).unwrap();
    (dir, path)
}

fn example(rel: &str) -> PathBuf {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..")
        .join(rel);
    assert!(path.is_file(), "{}", path.display());
    path
}

fn occurrences(text: &[u8], what: &str) -> usize {
    String::from_utf8_lossy(text).matches(what).count()
}

#[test]
fn a_trap_prints_the_same_warnings_as_run() {
    for rel in [
        "examples/endless_recursion.lang",
        "probes/38_walk_exit_nearest_first.lang",
    ] {
        let path = example(rel);
        let run = compiler("run", &path);
        let jit = compiler("jit", &path);
        assert_eq!(jit.status.code(), run.status.code(), "{rel}");
        assert_eq!(jit.stdout, run.stdout, "{rel}");
        assert_eq!(
            jit.stderr,
            run.stderr,
            "{rel}: stderr разошёлся\nrun:\n{}\njit:\n{}",
            String::from_utf8_lossy(&run.stderr),
            String::from_utf8_lossy(&jit.stderr)
        );
        let said = String::from_utf8_lossy(&jit.stderr);
        assert!(
            said.contains("runtime trap"),
            "{rel}: авария не названа"
        );
    }
}

#[test]
fn a_clean_jit_prints_each_warning_once() {
    let (dir, path) = source(
        "clean",
        "main() { unused as int = 1; print(\"ok\"); }",
    );
    let jit = compiler("jit", &path);
    assert_eq!(jit.status.code(), Some(0), "{jit:?}");
    assert_eq!(jit.stdout, b"ok\n");
    assert_eq!(occurrences(&jit.stderr, "warning[W1001]"), 1);
    assert_eq!(occurrences(&jit.stderr, "compiled with 1 warning"), 1);
    std::fs::remove_dir_all(&dir).ok();
}

#[test]
fn a_refusal_keeps_each_warning_once() {
    let (dir, path) = source(
        "refused",
        "struct Box { n as int;
                      len() as int { return state.n; } }
         main() {
             unused as int = 1;
             b as Box = Box { n = 1 };
             print(b.len());
         }",
    );
    let jit = compiler("jit", &path);
    assert_eq!(jit.status.code(), Some(1), "{jit:?}");
    assert_eq!(occurrences(&jit.stderr, "warning[W1001]"), 1);
    assert_eq!(occurrences(&jit.stderr, "error[E9005]"), 1);
    assert_eq!(occurrences(&jit.stderr, "compiled with"), 0);
    std::fs::remove_dir_all(&dir).ok();
}
