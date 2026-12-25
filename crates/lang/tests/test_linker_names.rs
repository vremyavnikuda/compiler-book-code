use std::path::{Path, PathBuf};
use std::process::{Command, Output};

#[cfg(all(windows, target_env = "msvc"))]
use lang_diagnostics::Sink;

#[cfg(all(windows, target_env = "msvc"))]
const NAMES: &str = r#"connect(good as bool) as ~int {
    good.when { |g| g }.or_return()~;
    return 7;
}

atoi(n as int) as int {
    return n;
}

exit(n as int) as int {
    return n;
}

puts(n as int) as int {
    return n;
}

main() {
    good as int = connect(true).or(42);
    bad as int = connect(false).or(42);
    print("good={good} bad={bad}");
    print("atoi={atoi(8)}");
    print("exit={exit(9)}");
    print("puts={puts(10)}");
    cb as (bool) as ~int = connect;
    print("cb={cb(true).or(0)} {cb(false).or(42)}");
}"#;

fn workshop(name: &str) -> PathBuf {
    let dir = std::env::temp_dir().join(format!(
        "lang-linker-{}-{name}",
        std::process::id()
    ));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).unwrap();
    dir
}

fn compiler(command: &str, source: &Path) -> Output {
    Command::new(env!("CARGO_BIN_EXE_lang"))
        .arg(command)
        .arg(source)
        .output()
        .expect("компилятор запускается")
}

#[cfg(all(windows, target_env = "msvc"))]
fn built(source: &Path) -> PathBuf {
    let said = compiler("build", source);
    assert!(
        said.status.success(),
        "программа не собрана: {}",
        String::from_utf8_lossy(&said.stderr)
    );
    source.with_extension("exe")
}

#[cfg(all(windows, target_env = "msvc"))]
fn alone(exe: &Path) -> Output {
    Command::new(exe)
        .current_dir(exe.parent().unwrap())
        .env("PATH", "")
        .output()
        .expect("программа запускается")
}

#[cfg(all(windows, target_env = "msvc"))]
fn agrees(name: &str, text: &str) -> Vec<u8> {
    let dir = workshop(name);
    let source = dir.join("probe.lang");
    std::fs::write(&source, text).unwrap();
    let run = compiler("run", &source);
    let jit = compiler("jit", &source);
    let exe = built(&source);
    let ran = alone(&exe);
    assert_eq!(run.status.code(), Some(0), "run: {run:?}");
    assert_eq!(jit.status.code(), Some(0), "jit: {jit:?}");
    assert_eq!(ran.status.code(), Some(0), "exe: {ran:?}");
    assert_eq!(jit.stdout, run.stdout, "{name}: jit напечатал не то");
    assert_eq!(ran.stdout, run.stdout, "{name}: exe напечатал не то");
    assert_eq!(jit.stderr, run.stderr, "{name}: jit сказал не то");
    assert!(
        ran.stderr.is_empty(),
        "{name}: у программы есть stderr"
    );
    std::fs::remove_dir_all(&dir).ok();
    ran.stdout
}

#[cfg(all(windows, target_env = "msvc"))]
fn probe(rel: &str) -> String {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..")
        .join(rel);
    std::fs::read_to_string(&path)
        .unwrap_or_else(|why| panic!("{}: {why}", path.display()))
}

#[test]
fn the_runtime_prefix_stays_out_of_user_names() {
    let dir = workshop("runtime-prefix");
    let path = dir.join("probe.lang");
    std::fs::write(
        &path,
        "lang_alloc(n as int) as int { return n; }
         main() { print(lang_alloc(1)); }",
    )
    .unwrap();
    let said = compiler("check", &path);
    assert_eq!(said.status.code(), Some(1), "{said:?}");
    assert!(
        String::from_utf8_lossy(&said.stderr).contains("E3006"),
        "{}",
        String::from_utf8_lossy(&said.stderr)
    );
    std::fs::remove_dir_all(&dir).ok();
}

#[test]
#[cfg(all(windows, target_env = "msvc"))]
fn user_names_do_not_collide_with_windows_libraries() {
    let dir = workshop("ledger");
    let source = dir.join("names.lang");
    std::fs::write(&source, NAMES).unwrap();
    let shown = source.to_string_lossy().to_string();
    let mut sink = Sink::new();
    let (files, program) = lang::load(&shown, &mut sink);
    let program = program.expect("программа читается");
    let prepared = lang::prepare(&program, &mut sink)
        .unwrap_or_else(|| {
            panic!("собрано: {:?}", sink.diagnostics())
        });
    assert!(!sink.has_errors(), "{:?}", sink.diagnostics());
    lang::run_native("names", &program, &prepared.checked, &files)
        .expect("машина исполняет");
    assert_eq!(lang_runtime::outstanding(), 0, "блоки остались");
    std::fs::remove_dir_all(&dir).ok();

    let printed = agrees("names", NAMES);
    let printed = String::from_utf8_lossy(&printed);
    assert!(printed.contains("good=7 bad=42"), "{printed}");
    assert!(printed.contains("atoi=8"), "{printed}");
    assert!(printed.contains("exit=9"), "{printed}");
    assert!(printed.contains("puts=10"), "{printed}");
    assert!(printed.contains("cb=7 42"), "трамплин: {printed}");

    let or_default = probe("probes/errors/06_or_default.lang");
    let printed = agrees("or-default", &or_default);
    assert!(
        String::from_utf8_lossy(&printed).contains("good=7 bad=42"),
        "{}",
        String::from_utf8_lossy(&printed)
    );

    let leetcode =
        probe("probes/leetcode/0008_string_to_integer.lang");
    let printed = agrees("string-to-integer", &leetcode);
    let printed = String::from_utf8_lossy(&printed);
    let lines: Vec<&str> = printed.lines().collect();
    let wanted = [
        "пример 1: 42",
        "пример 2: -42",
        "пример 3: 1337",
        "пример 4: 0",
        "пример 5: 0",
        "за краем: 2147483647",
        "за краем вниз: -2147483648",
    ];
    assert_eq!(lines, wanted, "{printed}");
}
