use std::fs;
use std::path::Path;

use lang_diagnostics::Sink;

enum Expect {
    Prints(Vec<String>),
    Rejects(String),
    Faults(String),
}

fn expectation(src: &str) -> Expect {
    let mut prints = Vec::new();
    for line in src.lines() {
        let line = line.trim();
        if let Some(rest) = line.strip_prefix("//@ печатает:")
        {
            prints.push(rest.trim().to_string());
        } else if let Some(rest) =
            line.strip_prefix("//@ отвергается:")
        {
            return Expect::Rejects(rest.trim().to_string());
        } else if let Some(rest) = line.strip_prefix("//@ авария:")
        {
            return Expect::Faults(rest.trim().to_string());
        } else if line.starts_with("//@") {
            panic!("неизвестная метка ожидания: {line}");
        } else {
            break;
        }
    }
    Expect::Prints(prints)
}

fn run_one(path: &Path) -> Result<(), String> {
    let src = lang::read_source(path)
        .map_err(|why| format!("{}: {why}", path.display()))?;
    let name = path.file_name().unwrap().to_string_lossy().to_string();
    let mut sink = Sink::new();

    let shown = path.to_string_lossy().to_string();
    let (mut files, program) = lang::load(&shown, &mut sink);
    let program = match program {
        Ok(program) => program,
        Err(_) => {
            return match expectation(&src) {
                Expect::Rejects(needle) => {
                    let report = lang_diagnostics::render_files(
                        &files, sink.diagnostics());
                    if report.contains(&needle) {
                        Ok(())
                    } else {
                        Err(format!(
                            "{name}: в ошибке ожидалось «{needle}», \
                             а получено:\n{report}"
                        ))
                    }
                }
                _ => Err(format!("{name}: не читается")),
            };
        }
    };
    let mut prepared = lang::prepare(&program, &mut sink);
    lang_interp::set_input("");
    let report =
        lang_diagnostics::render_files(&files, sink.diagnostics());

    for file in &mut files {
        let at = Path::new(&file.name);
        let root = path.parent().unwrap_or(Path::new("."));
        if let Ok(rel) = at.strip_prefix(root) {
            file.name = format!(
                "examples/{}",
                rel.to_string_lossy().replace('\\', "/")
            );
        }
    }
    if let Some(prepared) = prepared.as_mut() {
        prepared.checked.sites.locate(&files);
    }

    match expectation(&src) {
        Expect::Rejects(needle) => {
            if !sink.has_errors() {
                return Err(format!(
                    "{name}: обязана была не собраться, но собралась"
                ));
            }
            if !report.contains(&needle) {
                return Err(format!(
                    "{name}: в ошибке ожидалось «{needle}», \
                     а получено:\n{report}"
                ));
            }
            Ok(())
        }
        Expect::Faults(expected) => {
            if sink.has_errors() {
                return Err(format!(
                    "{name}: не собралась:
{report}"
                ));
            }
            let mut out: Vec<String> = Vec::new();
            let prepared =
                prepared.as_ref().expect("prepared program");
            match lang_interp::run_prepared(
                &program,
                &prepared.checked,
                &prepared.constants,
                &mut out,
            ) {
                Ok(_) => Err(format!("{name}: авария не случилась")),
                Err(fault) if fault.name() == expected => Ok(()),
                Err(fault) => Err(format!(
                    "{name}: авария {}, а ждали {expected}",
                    fault.name()
                )),
            }
        }
        Expect::Prints(expected) => {
            if sink.has_errors() {
                return Err(format!(
                    "{name}: не собралась:\n{report}"
                ));
            }
            let mut out: Vec<String> = Vec::new();
            let prepared =
                prepared.as_ref().expect("prepared program");
            match lang_interp::run_prepared(
                &program,
                &prepared.checked,
                &prepared.constants,
                &mut out,
            ) {
                Err(fault) => {
                    return Err(format!(
                        "{name}: авария {}",
                        fault.name()
                    ));
                }
                Ok(lang_interp::Ended::Fine) => {}
            }
            if out != expected {
                return Err(format!(
                    "{name}: напечатано {out:?}, а ждали {expected:?}"
                ));
            }
            Ok(())
        }
    }
}

#[test]
fn example_set() {
    const ROOM: usize = 64 * 1024 * 1024;
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(ROOM)
            .spawn_scoped(s, all_examples)
            .expect("поток прогона")
            .join()
            .expect("прогон не паникует")
    });
}

fn all_examples() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..")
        .join("examples");
    let mut failures = Vec::new();
    let mut count = 0;
    for entry in fs::read_dir(&dir).expect("каталог с примерами")
    {
        let path = entry.expect("файл").path();
        if path.extension().and_then(|e| e.to_str()) != Some("lang") {
            continue;
        }
        count += 1;
        if let Err(message) = run_one(&path) {
            failures.push(message);
        }
    }
    assert!(count > 0, "примеров не найдено в {}", dir.display());
    assert!(failures.is_empty(), "\n{}", failures.join("\n"));
    println!("примеров пройдено: {count}");
}
#[path = "support/test_example_diagnostics.rs"]
mod report_tests;
