use std::fs;
use std::path::PathBuf;
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

struct Case(PathBuf);

impl Case {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let root = std::env::temp_dir().join(format!(
            "lang-input-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&root).unwrap();
        Self(root)
    }

    fn run(&self, command: &str, code: i32) -> String {
        let result = Command::new(env!("CARGO_BIN_EXE_lang"))
            .arg(command)
            .arg(self.0.join("main.lang"))
            .output()
            .unwrap();
        assert_eq!(result.status.code(), Some(code), "{result:?}");
        assert!(result.stdout.is_empty(), "{result:?}");
        String::from_utf8(result.stderr).unwrap()
    }
}

impl Drop for Case {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

#[test]
fn invalid_utf8_names_the_first_byte_in_both_windows() {
    let case = Case::new();
    for bytes in [b"abc\xffz".as_slice(), b"abc\xe2\x82"] {
        fs::write(case.0.join("main.lang"), bytes).unwrap();
        for command in ["lex", "parse"] {
            let report = case.run(command, 2);
            assert!(report.contains("is not UTF-8"), "{report}");
            assert!(
                report.contains(
                    "byte 3, zero-based"
                ),
                "{report}"
            );
            assert!(report.contains("main.lang"), "{report}");
            assert!(!report.contains("cannot read"), "{report}");
        }
    }
}

#[test]
fn missing_file_is_a_read_failure_in_both_windows() {
    let case = Case::new();
    for command in ["lex", "parse"] {
        let report = case.run(command, 2);
        assert!(report.contains("cannot read"), "{report}");
        assert!(!report.contains("UTF-8"), "{report}");
    }
}

#[test]
fn invalid_import_names_its_byte_and_points_to_the_use() {
    let case = Case::new();
    fs::write(case.0.join("main.lang"), "use bad;\nmain() {}\n")
        .unwrap();
    fs::write(case.0.join("bad.lang"), b"\xd0\xaf\xff").unwrap();
    let report = case.run("parse", 1);
    assert!(report.contains("bad.lang is not UTF-8"), "{report}");
    assert!(report.contains("byte 2, zero-based"), "{report}");
    assert!(report.contains("main.lang:1:1"), "{report}");
    assert!(report.contains("1 | use bad;"), "{report}");
}

#[test]
fn cli_prints_an_imports_own_source() {
    let case = Case::new();
    fs::write(case.0.join("main.lang"), "use bad;\nmain() {}\n")
        .unwrap();
    fs::write(case.0.join("bad.lang"), "\n\n$\n").unwrap();
    let report = case.run("parse", 1);
    assert!(report.contains("bad.lang:3:1"), "{report}");
    assert!(report.contains("3 | $"), "{report}");
}
