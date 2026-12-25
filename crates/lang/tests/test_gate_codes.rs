use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

struct Case(PathBuf);

#[derive(Debug)]
struct Ran {
    code: Option<i32>,
    out: String,
    err: String,
}

impl Case {
    fn new(source: &str) -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let root = std::env::temp_dir().join(format!(
            "lang-gate-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&root).unwrap();
        fs::write(root.join("main.lang"), source).unwrap();
        Self(root)
    }

    fn write(&self, name: &str, bytes: impl AsRef<[u8]>) {
        fs::write(self.0.join(name), bytes).unwrap();
    }

    fn run(&self, args: &[&str]) -> Ran {
        let output = Command::new(env!("CARGO_BIN_EXE_lang"))
            .current_dir(&self.0)
            .args(args)
            .output()
            .unwrap();
        Ran {
            code: output.status.code(),
            out: String::from_utf8_lossy(&output.stdout).into_owned(),
            err: String::from_utf8_lossy(&output.stderr).into_owned(),
        }
    }
}

impl Drop for Case {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

#[test]
fn every_cli_failure_has_code() {
    let rows: &[(&str, &str, &[&str], i32, &str)] = &[
        (
            "usage",
            "main() {}\n",
            &[],
            2,
            "error[E0004]",
        ),
        (
            "explain takes a code and nothing else",
            "main() {}\n",
            &["check", "main.lang", "--explain", "E4001"],
            2,
            "error[E0004]",
        ),
        (
            "unknown explained code",
            "main() {}\n",
            &["--explain", "NOPE"],
            2,
            "error[E0004]",
        ),
        (
            "lex does not take lint flags",
            "main() {}\n",
            &["lex", "main.lang", "--allow", "error"],
            2,
            "error[E0004]",
        ),
        (
            "unknown lint rule",
            "main() {}\n",
            &["check", "main.lang", "--allow", "E4001"],
            2,
            "error[E0005]",
        ),
        (
            "missing config file",
            "main() {}\n",
            &["check", "main.lang", "--config", "gone.lint"],
            2,
            "error[E0005]",
        ),
        (
            "missing input file",
            "main() {}\n",
            &["check", "gone.lang"],
            2,
            "error[E0001]",
        ),
        (
            "parse error",
            "main() { x as int = ; }\n",
            &["check", "main.lang"],
            1,
            "error[E2001]",
        ),
        (
            "type error",
            "main() { x as int = 1; y as string = x; }\n",
            &["check", "main.lang"],
            1,
            "error[E4001]",
        ),
        (
            "missing module",
            "use gone;\nmain() {}\n",
            &["check", "main.lang"],
            1,
            "error[E8001]",
        ),
        (
            "unknown module",
            "main() { shop::buy(); }\n",
            &["check", "main.lang"],
            1,
            "error[E8010]",
        ),
        (
            "no main to run",
            "f() { print(\"a\"); }\n",
            &["run", "main.lang"],
            1,
            "error[E3007]",
        ),
        (
            "no machine code",
            concat!(
                "struct Box { n as int; ",
                "len() as int { return state.n; } }\n",
                "main() { b as Box = Box { n = 1 }; ",
                "print(b.len()); }\n",
            ),
            &["object", "main.lang"],
            1,
            "error[E9005]",
        ),
        (
            "runtime trap",
            "main() {
                 xs as List<int> = [];
                 n as int = xs[0];
                 print(\"{n}\");
             }\n",
            &["run", "main.lang"],
            101,
            "runtime trap[R1004]",
        ),
    ];
    for (name, source, args, expected, said) in rows {
        let result = Case::new(source).run(args);
        assert_eq!(
            result.code,
            Some(*expected),
            "{name}: {result:?}"
        );
        let text = &result.err;
        assert!(text.contains(said), "{name}: {text}");
    }

    let case = Case::new("main() {}\n");
    case.write("bad.lang", [0xff, 0xfe]);
    let result = case.run(&["lex", "bad.lang"]);
    assert_eq!(result.code, Some(2), "{result:?}");
    assert!(
        result.err.contains("error[E0002]"),
        "{}",
        result.err
    );

    let case = Case::new(
        "use a;\nuse b;\nmain() { x as int = parse(\"z\"); }\n",
    );
    case.write(
        "a.lang",
        "parse(_s as string) as int { return 1; }\n",
    );
    case.write(
        "b.lang",
        "parse(_s as string) as int { return 2; }\n",
    );
    let result = case.run(&["check", "main.lang"]);
    assert_eq!(result.code, Some(1), "{result:?}");
    assert!(result.err.contains("error[E8017]"), "{}", result.err);

    let case = Case::new(
        "use a;\nmain() { x as int = a::missing(); }\n",
    );
    case.write(
        "a.lang",
        "parse(_s as string) as int { return 1; }\n",
    );
    let result = case.run(&["check", "main.lang"]);
    assert_eq!(result.code, Some(1), "{result:?}");
    assert!(result.err.contains("error[E8011]"), "{}", result.err);

    let case = Case::new(
        "use shop::cart;\nuse warehouse::cart;\n\
         main() { cart::load(); }\n",
    );
    fs::create_dir_all(case.0.join("shop")).unwrap();
    fs::create_dir_all(case.0.join("warehouse")).unwrap();
    case.write(
        "shop/cart.lang",
        "checkout() as int { return 1; }\n",
    );
    case.write(
        "warehouse/cart.lang",
        "load() as int { return 2; }\n",
    );
    let result = case.run(&["check", "main.lang"]);
    assert_eq!(result.code, Some(1), "{result:?}");
    assert!(result.err.contains("error[E8012]"), "{}", result.err);

    let mut sources = Vec::new();
    rs_files(
        &Path::new(env!("CARGO_MANIFEST_DIR")).join("src"),
        &mut sources,
    );
    for text in &sources {
        assert!(!text.contains("eprintln!(\"error:"), "голый отказ");
        assert!(!text.contains("println!(\"no "), "голый отказ");
    }
}

fn rs_files(dir: &Path, out: &mut Vec<String>) {
    for entry in fs::read_dir(dir).unwrap().flatten() {
        let path = entry.path();
        if path.is_dir() {
            rs_files(&path, out);
        } else if path.extension().is_some_and(|e| e == "rs") {
            out.push(fs::read_to_string(&path).unwrap());
        }
    }
}

#[test]
fn mandatory_rules_are_errors_and_cannot_be_allowed() {
    let rules: &[(&str, &str)] = &[
        ("E2006", "main() { x as ~~int = 1; }\n"),
        (
            "E2007",
            concat!(
                "entity P { n as int; go() as int { return 1; } }\n",
                "main() { p_from as List<P> = []; p as ~P =
                 p_from.first(); r as ~int = p?.go(); }\n",
            ),
        ),
        ("E4001", "main() { x as int = 1; y as string = x; }\n"),
        ("E4005", "main() { m as Map<float, bool> = Map(); }\n"),
        ("E4006", "main() { x as ~int = 12345; y as int = x; }\n"),
        (
            "E4007",
            concat!(
                "main() { name as string = \"ada\"; ",
                "n as int = name.len().or(0); print(\"{n}\"); }\n",
            ),
        ),
        (
            "E4008",
            concat!(
                "main() { a as ~int = 1; b as ~int = 2; ",
                "c as ~int = a.then { |x, y| x + y }; }\n",
            ),
        ),
        (
            "E5001",
            "main() {
                 first as mut List<int> = [1];
                 second as mut List<int> = first;
                 print(\"{first.len()}\");
             }\n",
        ),
        (
            "E5003",
            concat!(
                "main() { s as Span<int> = ",
                "arena(bytes(64), \"t\") { |a| a.alloc(1) }; }\n",
            ),
        ),
        (
            "E6001",
            concat!(
                "tell(n as int) (io) { s as string = \"{n}\"; }\n",
                "main() { tell(7); }\n",
            ),
        ),
        (
            "E6002",
            "f() (pure) { print(\"a\"); }\nmain() { f(); }\n",
        ),
        (
            "E6003",
            "cell C {
                 n as mut int = 0;
                 make() as State { State { } }
                 count() as ~int { return state.n; }
                 atomic go(me as Addr<C>) mut {
                     me.ask().count().or(0)~;
                     state.n = 1;
                 }
             }
             main() { c as Cell<C> = create C(); c.post().go(&c); }\n",
        ),
        (
            "E7001",
            concat!(
                "enum E { A, B }\n",
                "main() { e as E = E::A; ",
                "n as int = match e { E::A => 1, }; ",
                "print(\"{n}\"); }\n",
            ),
        ),
        (
            "E7002",
            concat!(
                "main() { n as int = match 1 { _ => 1, ",
                "1 => 2, }; print(\"{n}\"); }\n",
            ),
        ),
        (
            "E9001",
            concat!(
                "const LIMIT as u8 = 250;\n",
                "const NEXT as u8 = LIMIT + 10;\n",
                "main() { }\n",
            ),
        ),
    ];
    for (code, source) in rules {
        let case = Case::new(source);
        let checked = case.run(&["check", "main.lang"]);
        assert_eq!(
            checked.code,
            Some(1),
            "{code}: {checked:?}"
        );
        let text = &checked.err;
        assert!(
            text.contains(&format!("error[{code}]")),
            "{code}: {text}"
        );
        assert!(
            !text.contains(&format!("warning[{code}]")),
            "{code} понижено до предупреждения: {text}"
        );

        let allowed =
            case.run(&["check", "main.lang", "--allow", code]);
        assert_eq!(
            allowed.code,
            Some(2),
            "{code}: {allowed:?}"
        );
        let text = &allowed.err;
        assert!(
            text.contains("error[E0005]"),
            "{code} выключилось: {text}"
        );
        assert!(text.contains("unknown lint rule"), "{code}: {text}");
    }
}

#[test]
fn e4001_snapshot() {
    let result = Case::new(
        "main() { x as int = 1; y as string = x; }\n",
    )
    .run(&["check", "main.lang"]);
    assert_eq!(result.code, Some(1));
    assert_eq!(
        &result.err,
        concat!(
            "error[E4001]: declared type `string`, ",
            "but the value has type `i64`\n",
            " --> main.lang:1:38\n",
            "  |\n",
            "1 | main() { x as int = 1; y as string = x; }\n",
            "  |                             ",
            "------   ^ this is `i64`\n",
            "  |                             |\n",
            "  |                             ",
            "expected due to this\n",
            "  |\n",
            "  = note: the language has no implicit conversions\n",
            "  = note: for more information, ",
            "try `lang --explain E4001`\n",
            "error: could not compile `main.lang` ",
            "due to 1 previous error\n",
        )
    );
}

#[test]
fn e4006_snapshot() {
    let result = Case::new(
        "main() { x as ~int = 12345; y as int = x; }\n",
    )
    .run(&["check", "main.lang"]);
    assert_eq!(result.code, Some(1));
    assert_eq!(
        &result.err,
        concat!(
            "error[E4006]: `~i64` may be absent ",
            "where `i64` is required\n",
            " --> main.lang:1:40\n",
            "  |\n",
            "1 | main() { x as ~int = 12345; y as int = x; }\n",
            "  |                                  ",
            "---   ^ this is `~i64`\n",
            "  |                                  |\n",
            "  |                                  ",
            "expected due to this: `int` is `i64`\n",
            "  |\n",
            "  = help: reach the value first: `.or(...)`, ",
            "`.then { |v| ... }` or `.or_return()`\n",
            "  = note: for more information, ",
            "try `lang --explain E4006`\n",
            "error: could not compile `main.lang` ",
            "due to 1 previous error\n",
        )
    );
}

#[test]
fn e7010_snapshot() {
    let result = Case::new(concat!(
        "half(n as int) as ~int {\n",
        "    if n % 2 == 0 { return n / 2; }\n",
        "    nothing as List<int> = []; return nothing.first();\n",
        "}\n",
        "main() { half(4); }\n",
    ))
    .run(&["check", "main.lang"]);
    assert_eq!(result.code, Some(1), "{result:?}");
    assert_eq!(result.out.as_str(), "");
    assert_eq!(
        &result.err,
        concat!(
            "error[E7010]: the absence is thrown away\n",
            " --> main.lang:5:10\n",
            "  |\n",
            "5 | main() { half(4); }\n",
            "  |          ^^^^^^^ this value is never used\n",
            "  |\n",
            "  = help: store the result, handle the absence, ",
            "or end it on purpose: `expression~;`\n",
            "  = note: its type is `~i64`: ",
            "the value or the reason why there is none is lost\n",
            "  = note: for more information, ",
            "try `lang --explain E7010`\n",
            "error: could not compile `main.lang` ",
            "due to 1 previous error\n",
        )
    );
}

#[test]
fn r1004_snapshot() {
    let result = Case::new(
        "main() {
             xs as List<int> = [];
             n as int = xs[0];
             print(\"{n}\");
         }\n",
    )
    .run(&["run", "main.lang"]);
    assert_eq!(result.code, Some(101), "{result:?}");
    assert_eq!(result.out.as_str(), "");
    assert_eq!(
        &result.err,
        "runtime trap[R1004]: IndexOutOfBounds: index 0, length 0 \
         — main.lang:3\n"
    );
}

#[test]
fn e0001_snapshot() {
    let result = Case::new("main() {}\n").run(&["check", "gone.lang"]);
    assert_eq!(result.code, Some(2));
    let text = &result.err;
    let first = text.lines().next().unwrap();
    assert!(
        first.starts_with("error[E0001]: cannot read gone.lang: "),
        "{text}"
    );
    assert!(first.ends_with("(os error 2)"), "{text}");
    assert!(!text.contains(" --> "), "{text}");
    assert!(
        text.contains(concat!(
            "  = note: for more information, ",
            "try `lang --explain E0001`"
        )),
        "{text}"
    );
    assert!(
        text.ends_with(concat!(
            "error: could not compile `gone.lang` ",
            "due to 1 previous error\n"
        )),
        "{text}"
    );
}
