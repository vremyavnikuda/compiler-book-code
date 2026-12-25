use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

struct Case(PathBuf);

impl Case {
    fn new(source: &str) -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let root = std::env::temp_dir().join(format!(
            "lang-live-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&root).unwrap();
        fs::write(root.join("main.lang"), source).unwrap();
        Self(root)
    }

    fn live(&self) -> Output {
        Command::new(env!("CARGO_BIN_EXE_lang"))
            .arg("live")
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
fn the_window_names_the_binding_and_where_it_ends() {
    let result = Case::new(
        "count_to(bound as int) as int {
             mark as int = 7;
             i as mut int = 0;
             while i < bound { i = i + 1; }
             return mark;
         }
         main() { print(\"{count_to(2)}\"); }",
    )
    .live();
    assert!(result.status.success(), "{result:?}");
    let text = String::from_utf8(result.stdout).unwrap();
    assert!(text.contains("mark#2"), "{text}");
    assert!(text.contains("ends"), "{text}");
    assert!(text.contains("on edge"), "{text}");
    assert!(text.contains("passes"), "{text}");
}

#[test]
fn the_window_answers_every_body() {
    let result = Case::new(
        "entity Counter {
             n as mut int = 0;
             make() as State { State { n = 0 } }
             bump(by as int) mut { state.n = state.n + by; }
         }
         main() {
             c as mut Counter = Counter();
             c.bump(2);
             print(\"{c.n}\");
         }",
    )
    .live();
    assert!(result.status.success(), "{result:?}");
    let text = String::from_utf8(result.stdout).unwrap();
    assert!(text.contains("function main"), "{text}");
    assert!(text.contains("constructor Counter"), "{text}");
    assert!(text.contains("method Counter.bump"), "{text}");
}
