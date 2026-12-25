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
    let dir =
        std::env::temp_dir().join(format!("lang-cells-{no}-{turn}"));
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

fn shown(text: &str) -> String {
    String::from_utf8_lossy(&three_ways(text, b"").stdout).to_string()
}

fn native_is_clean(text: &str) {
    let dir = workshop();
    let source = dir.join("probe.lang");
    std::fs::write(&source, text).unwrap();
    let shown = source.to_string_lossy().to_string();
    let mut sink = lang_diagnostics::Sink::new();
    let (files, program) = lang::load(&shown, &mut sink);
    let program = program.expect("читается");
    let prepared = lang::prepare(&program, &mut sink).unwrap_or_else(
        || panic!("собрано: {:?}", sink.diagnostics()),
    );
    assert!(!sink.has_errors(), "{:?}", sink.diagnostics());
    lang::run_native("probe", &program, &prepared.checked, &files)
        .expect("запуск без утечек");
    assert_eq!(lang_runtime::outstanding(), 0, "блоки остались");
    assert_eq!(lang_runtime::live_cells(), 0, "ячейки остались");
    std::fs::remove_dir_all(&dir).ok();
}

const COUNTER: &str = "cell Counter {
    n as mut int = 0;

    make(start as int) as State {
        State { n = start }
    }

    value() as int {
        return state.n;
    }
}
";

#[test]
fn a_named_example_and_a_handled_absence_run_the_same_three_ways() {
    let base = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..");
    let quiet = base.join("examples/cell_isolated.lang");
    let empty = base.join("probes/46_create_leave_handled.lang");
    for path in [quiet, empty] {
        let text = std::fs::read_to_string(&path)
            .unwrap_or_else(|_| panic!("нет {}", path.display()));
        three_ways(&text, b"");
        native_is_clean(&text);
    }
}

#[test]
fn a_cell_without_make_frees_its_defaults() {
    let text = "cell Bag {
        s as string = \"a\";
        xs as List<int> = [];

        size() as int {
            return state.s.len() + state.xs.len();
        }
    }

    main() {
        _b as Cell<Bag> = create Bag();
        print(\"есть\");
    }
";
    assert_eq!(shown(text), "есть\n");
    native_is_clean(text);
}

#[test]
fn an_optional_make_and_lifo_closing_run_the_same_three_ways() {
    let text = "positive(v as int) as ~int {
        return v.when { |x| x >= 0 };
    }

    cell Account {
        money as mut int;

        make(start as int) as ~State {
            checked as ~int = positive(start);
            State { money = checked.or_return() }
        }

        balance() as int {
            return state.money;
        }
    }

    main() {
        first as Cell<Account> =
            (create Account(1)).or_stop(\"область\");
        second as Cell<Account> =
            (create Account(2)).or_stop(\"область\");
        second.drain();
        first.drain();
        _third as Cell<Account> =
            (create Account(3)).or_stop(\"область\");
        print(\"есть\");
    }
";
    assert_eq!(shown(text), "есть\n");
    native_is_clean(text);
}

#[test]
fn explicit_and_conditional_drains_run_the_same_three_ways() {
    let base = format!(
        "{COUNTER}main() {{
            a as Cell<Counter> = create Counter(1);
            a.drain();
            b as Cell<Counter> = create Counter(2);
            cond as bool = true;
            if cond {{
                b.drain();
            }}
            print(\"есть\");
        }}"
    );
    assert_eq!(shown(&base), "есть\n");

    let other = format!(
        "{COUNTER}main() {{
            b as Cell<Counter> = create Counter(2);
            cond as bool = false;
            if cond {{
                b.drain();
            }}
            print(\"есть\");
        }}"
    );
    assert_eq!(shown(&other), "есть\n");
    native_is_clean(&base);
    native_is_clean(&other);
}

#[test]
fn a_second_drain_is_the_same_named_fault_three_ways() {
    let text = format!(
        "{COUNTER}main() {{
            c as Cell<Counter> = create Counter(1);
            c.drain();
            c.drain();
        }}"
    );
    let run = three_ways(&text, b"");
    assert_eq!(run.status.code(), Some(101), "{run:?}");
    let said = String::from_utf8_lossy(&run.stderr);
    assert!(said.contains("runtime trap[R1009]"), "{said}");
    assert!(said.contains("CellStopped: c"), "{said}");
}

#[test]
fn early_exits_close_the_cell_they_leave() {
    let text = format!(
        "{COUNTER}early(flag as bool) as int {{
            _c as Cell<Counter> = create Counter(1);
            if flag {{
                return 1;
            }}
            while true {{
                break;
            }}
            return 2;
        }}

        spinning() {{
            i as mut int = 0;
            while i < 3 {{
                _inner as Cell<Counter> = create Counter(i);
                i = i + 1;
                continue;
            }}
        }}

        open(start as int) as ~int {{
            maybe as ~Cell<Counter> = create Counter(start);
            _acc as Cell<Counter> = maybe.or_return();
            return 5;
        }}

        main() {{
            print(\"{{early(true)}} {{early(false)}}\");
            spinning();
            print(\"{{open(5).or(-1)}}\");
        }}"
    );
    assert_eq!(shown(&text), "1 2\n5\n");
    native_is_clean(&text);
}

#[test]
fn a_wildcard_match_closes_the_cell_it_moved() {
    let holder = "cell Holder {
        s as string = \"hi\";

        make() as ~State {
            State { s = \"hi\" }
        }

        text() as string {
            return state.s.copy();
        }
    }
";
    let named = format!(
        "{holder}main() {{
            m as ~Cell<Holder> = create Holder();
            n as int = match m {{
                _ => 1,
            }};
            print(\"{{n}}\");
        }}"
    );
    assert_eq!(shown(&named), "1\n");
    native_is_clean(&named);

    let layered = format!(
        "{holder}main() {{
            m as ~Cell<Holder> = create Holder();
            n as int = match m {{
                ~ => 0,
                _ => 3,
            }};
            print(\"{{n}}\");
        }}"
    );
    assert_eq!(shown(&layered), "3\n");
    native_is_clean(&layered);

    let temporary = format!(
        "{holder}main() {{
            n as int = match create Holder() {{
                _ => 2,
            }};
            print(\"{{n}}\");
        }}"
    );
    assert_eq!(shown(&temporary), "2\n");
    native_is_clean(&temporary);
}

#[test]
fn an_addr_move_and_a_hundred_cells_stay_clean() {
    let text = format!(
        "{COUNTER}leaked() as Addr<Counter> {{
            c as Cell<Counter> = create Counter(3);
            return &c;
        }}

        main() {{
            _a as Addr<Counter> = leaked();
            c1 as Cell<Counter> = create Counter(1);
            _c2 as Cell<Counter> = c1;
            i as mut int = 0;
            while i < 100 {{
                _inner as Cell<Counter> = create Counter(i);
                i = i + 1;
            }}
            print(\"есть\");
        }}"
    );
    assert_eq!(shown(&text), "есть\n");
    native_is_clean(&text);
}
