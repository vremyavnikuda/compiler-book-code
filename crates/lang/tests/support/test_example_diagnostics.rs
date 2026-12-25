use std::fs;

#[test]
fn runner_prints_an_imports_own_source() {
    let root = std::env::temp_dir().join(format!(
        "lang-example-diagnostic-{}",
        std::process::id()
    ));
    fs::create_dir_all(&root).unwrap();
    let path = root.join("main.lang");
    fs::write(&path, "use bad;\nmain() {}\n").unwrap();
    fs::write(root.join("bad.lang"), "\n\n$\n").unwrap();
    let result = super::run_one(&path);
    fs::remove_dir_all(&root).unwrap();
    let report = result.expect_err("нужен отчёт об ошибке");
    let shown = root
        .join("bad.lang")
        .display()
        .to_string()
        .replace('\\', "/");
    assert!(
        report.contains(&format!(" --> {shown}:3:1\n")),
        "{report}"
    );
    assert!(report.contains("\n3 | $\n"), "{report}");
}
