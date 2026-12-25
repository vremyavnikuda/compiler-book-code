use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

struct Case(PathBuf);

impl Case {
    fn new(source: &str) -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let root = std::env::temp_dir().join(format!(
            "lang-substitution-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&root).unwrap();
        fs::write(root.join("main.lang"), source).unwrap();
        Self(root)
    }

    fn run(&self) -> Output {
        Command::new(env!("CARGO_BIN_EXE_lang"))
            .arg("run")
            .arg(self.0.join("main.lang"))
            .output()
            .unwrap()
    }
}

impl Drop for Case {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

#[test]
fn equal_nested_substitutions_keep_their_own_places() {
    let result = Case::new(
        "g(s as string) as string { return s; }
         f1() { x as int = 1; print(\"{g(\"{x}\")}\"); }
         f2() { x as int = 2; print(\"{g(\"{x}\")}\"); }
         main() { f1(); f2(); }",
    )
    .run();
    let out = String::from_utf8_lossy(&result.stdout);
    let err = String::from_utf8_lossy(&result.stderr);
    assert!(result.status.success(), "{result:?}");
    assert_eq!(out.trim(), "1\n2", "{out:?}");
    assert!(!err.contains("W1001"), "{err}");
    assert!(!err.contains("I1001"), "{err}");
}

#[test]
fn hidden_errors_in_substitution_are_kept() {
    let bad = "@ ".repeat(105);
    let result = Case::new(&format!(
        "main() {{ print(\"{{{bad}}}\"); }}"
    ))
    .run();
    let err = String::from_utf8_lossy(&result.stderr);
    assert!(!result.status.success());
    assert!(
        err.contains(
            "other errors are not shown: there were at least 6"
        ),
        "{err}"
    );
}
