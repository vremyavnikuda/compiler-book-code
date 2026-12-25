use std::path::{Path, PathBuf};
use std::process::Command;

use lang_diagnostics::Sink;

fn written(
    src: &str,
) -> (String, lang_tree::Program, lang_check::CheckArtifact) {
    let dir = std::env::temp_dir().join("lang-freeing");
    std::fs::create_dir_all(&dir).unwrap();
    static NEXT: std::sync::atomic::AtomicU32 =
        std::sync::atomic::AtomicU32::new(0);
    let turn = NEXT.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    let path =
        dir.join(format!("p{}-{turn:03}.lang", std::process::id()));
    std::fs::write(&path, src).unwrap();
    let shown = path.to_string_lossy().to_string();
    let mut sink = Sink::new();
    let (files, program) = lang::load(&shown, &mut sink);
    let program = program.expect("читается");
    let prepared =
        lang::prepare(&program, &mut sink).expect("собрано");
    assert!(!sink.has_errors(), "{:?}", sink.diagnostics());
    let text = lang::module_with_bodies(
        "proba",
        &program,
        &prepared.checked,
        &files,
    )
    .expect("модуль складывается");
    std::fs::remove_file(&path).ok();
    (text, program, prepared.checked)
}

fn module(src: &str) -> String {
    written(src).0
}

fn free_calls(text: &str) -> usize {
    text.matches("call void @lang_free(ptr").count()
        + text.matches("call void @lang_drop_").count()
}

const SOURCE: &str = "build() as List<int> { return [1, 2, 3]; }
     main() { build()~; }";

#[test]
fn a_name_that_ends_inside_a_block_is_freed_there() {
    let text = module(&format!(
        "{SOURCE}
         hold() {{
             xs as List<int> = build();
             xs~;
         }}"
    ));
    assert!(
        text.contains("declare ptr @build()")
            || text.contains("define ptr @build()"),
        "{text}"
    );
    let hold_body = text.split("define void @hold(").nth(1).unwrap();
    let hold_body = hold_body.split('}').next().unwrap();
    assert!(
        !hold_body.contains("alloca ptr"),
        "места в кадре нет: {hold_body}"
    );
    assert_eq!(free_calls(hold_body), 1, "{hold_body}");
    assert!(text.contains("declare void @lang_free(ptr)"), "{text}");
}

#[test]
fn an_edge_gets_a_block_of_its_own() {
    let text = module(&format!(
        "{SOURCE}
         hold(twice as bool) as int {{
             first as List<int> = build();
             if twice {{ return 2; }}
             first~;
             return 1;
         }}"
    ));
    assert!(text.contains("e0to1:"), "{text}");
    assert!(text.contains("label %e0to1"), "{text}");
    assert!(text.contains("br label %b1"), "{text}");
}

#[test]
fn every_named_point_becomes_exactly_one_call() {
    let src = format!(
        "{SOURCE}
         hold(twice as bool) as int {{
             first as List<int> = build();
             if twice {{
                 second as List<int> = build();
                 second~;
                 return 2;
             }}
             first~;
             return 1;
         }}"
    );
    let (text, program, checked) = written(&src);
    let resolution = &checked.resolution;
    let held = lang_check::held_places(&program, &checked.types);
    let function = program
        .functions
        .iter()
        .find(|f| f.name == "hold")
        .expect("function hold");
    let graph = lang_graph::lower(function, resolution)
        .expect("граф переводится");
    let reach = lang_graph::reachable(&graph);
    let params = lang::owning_params(&program, function, resolution);
    let looking =
        lang::looking_names(&graph, &held, &params, resolution);
    let owning = lang::owning_names(&graph, &held, &params, &looking);
    let given = lang::given_reads(&graph, &held, &looking);
    let named =
        lang_graph::freeing_all(
        &graph, &reach, &owning, &looking, &given,
    );
    assert_eq!(named.len(), 3, "{named:?}");
    let hold_body = text.split("define i64 @hold(").nth(1).unwrap();
    let hold_body = hold_body.split('}').next().unwrap();
    assert_eq!(free_calls(hold_body), named.len(), "{hold_body}");
}

#[test]
fn the_same_program_gives_the_same_text() {
    let src = format!(
        "{SOURCE}
         hold(twice as bool) as int {{
             first as List<int> = build();
             if twice {{ return 2; }}
             first~;
             return 1;
         }}"
    );
    assert_eq!(nameless(&module(&src)), nameless(&module(&src)));
}

fn nameless(text: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some(at) = rest.find("lang-freeing") {
        out.push_str(&rest[..at]);
        let tail = &rest[at..];
        let end =
            tail.find(".lang").map(|e| e + 5).unwrap_or(tail.len());
        out.push_str("lang-freeing/p.lang");
        rest = &tail[end..];
    }
    out.push_str(rest);
    out
}

#[test]
fn a_module_with_freeing_is_right_by_llvm_s_own_judgement() {
    let text = module(&format!(
        "{SOURCE}
         hold(twice as bool) as int {{
             first as List<int> = build();
             if twice {{
                 second as List<int> = build();
                 second~;
                 return 2;
             }}
             first~;
             return 1;
         }}"
    ));
    let tool = assembler()
        .expect("llvm-as не найден: правильность IR не проверена");
    let dir = std::env::temp_dir().join("lang-freeing-check");
    std::fs::create_dir_all(&dir).unwrap();
    let path = dir.join("proba.ll");
    std::fs::write(&path, &text).unwrap();
    let out = Command::new(tool)
        .arg(&path)
        .arg("-o")
        .arg(dir.join("proba.bc"))
        .output()
        .expect("llvm-as запускается");
    assert!(
        out.status.success(),
        "{}\n{text}",
        String::from_utf8_lossy(&out.stderr)
    );
    std::fs::remove_dir_all(&dir).ok();
}

fn assembler() -> Option<PathBuf> {
    let prefix = std::env::var("LLVM_SYS_211_PREFIX").ok()?;
    let tool = Path::new(&prefix).join("bin").join(format!(
        "llvm-as{}",
        std::env::consts::EXE_SUFFIX
    ));
    tool.exists().then_some(tool)
}

#[test]
fn a_chain_of_gives_frees_once() {
    let text = module(
        "build() as List<int> {
             return [1];
         }
         main() {
             a as List<int> = build();
             b as List<int> = a;
             c as List<int> = b;
             print(1);
         }",
    );
    let main_body = text.split("define void @main()").nth(1).unwrap();
    let main_body = main_body.split('}').next().unwrap();
    assert_eq!(free_calls(main_body), 1, "{main_body}");
}

#[test]
fn a_given_argument_is_not_freed_by_the_caller() {
    let text = module(
        "build() as List<int> {
             return [1];
         }
         keep(xs as List<int>) as List<int> {
             return xs;
         }
         main() {
             a as List<int> = build();
             b as List<int> = keep(a);
             print(1);
             b~;
         }",
    );
    let main_body = text.split("define void @main()").nth(1).unwrap();
    let main_body = main_body.split('}').next().unwrap();
    let before_call =
        main_body.split("call ptr @keep").next().unwrap();
    assert!(
        free_calls(before_call) == 0,
        "до вывода keep освобождения нет: {before_call}"
    );
    assert_eq!(free_calls(main_body), 1, "{main_body}");
    let keep_body =
        text.split("define ptr @keep(").nth(1).unwrap();
    let keep_body = keep_body.split('}').next().unwrap();
    assert!(
        free_calls(keep_body) == 0,
        "возвращённый parked в keep не освобождается: {keep_body}"
    );
}

#[test]
fn an_unread_parameter_is_freed_by_its_function() {
    let text = module(
        "build() as List<int> {
             return [1];
         }
         ignore(_xs as List<int>) {
         }
         main() {
             a as List<int> = build();
             ignore(a);
             print(1);
         }",
    );
    let body_of = |name: &str| {
        let body = text.split(name).nth(1).unwrap();
        body.split('}').next().unwrap().to_string()
    };
    let ignore_body = body_of("define void @ignore(");
    assert_eq!(free_calls(&ignore_body), 1, "{ignore_body}");
    let main_body = body_of("define void @main()");
    assert!(
        free_calls(&main_body) == 0,
        "{main_body}"
    );
}

#[test]
fn an_overwritten_handle_is_freed() {
    let text = module(
        "build() as List<int> {
             return [1];
         }
         main() {
             a as mut List<int> = build();
             a = build();
             print(1);
         }",
    );
    let main_body = text.split("define void @main()").nth(1).unwrap();
    let main_body = main_body.split('}').next().unwrap();
    assert_eq!(free_calls(main_body), 2, "{main_body}");
}

#[test]
fn a_list_is_freed_after_its_element_is_taken() {
    let (_, program, checked) = written(
        "main() {
             xs as List<List<int>> = [[1], [2]];
             inner as List<int> = xs[0];
             print(\"{inner.len()}\");
         }",
    );
    let resolution = &checked.resolution;
    let held = lang_check::held_places(&program, &checked.types);
    let f = &program.functions[0];
    let graph = lang_graph::lower(f, resolution).expect("переводится");
    let reach = lang_graph::reachable(&graph);
    let params = lang::owning_params(&program, f, resolution);
    let looking =
        lang::looking_names(&graph, &held, &params, resolution);
    let owning = lang::owning_names(&graph, &held, &params, &looking);
    let given = lang::given_reads(&graph, &held, &looking);
    let freed: Vec<_> =
        lang_graph::freeing_all(
        &graph, &reach, &owning, &looking, &given,
    )
            .into_iter()
            .map(|f| f.binding)
            .collect();
    assert_eq!(freed.len(), 2, "и `xs`, и `inner`: {freed:?}");
}

#[test]
fn a_string_is_freed_by_its_one_owner() {
    let (_, program, checked) = written(
        "main() {
             a as string = \"{1}\";
             b as string = a;
             print(b);
         }",
    );
    let resolution = &checked.resolution;
    let held = lang_check::held_places(&program, &checked.types);
    let f = &program.functions[0];
    let graph = lang_graph::lower(f, resolution).expect("переводится");
    let reach = lang_graph::reachable(&graph);
    let params = lang::owning_params(&program, f, resolution);
    let looking =
        lang::looking_names(&graph, &held, &params, resolution);
    let owning = lang::owning_names(&graph, &held, &params, &looking);
    let given = lang::given_reads(&graph, &held, &looking);
    let freed =
        lang_graph::freeing_all(
        &graph, &reach, &owning, &looking, &given,
    );
    assert_eq!(freed.len(), 1, "только `b`: {freed:?}");
}

#[test]
fn a_part_write_keeps_the_name_whole() {
    let (_, program, checked) = written(
        "struct Box { items as mut List<int>; }
         main() {
             b as mut Box = Box { items = [1] };
             b.items = [7, 8];
             print(\"{b.items}\");
         }",
    );
    let resolution = &checked.resolution;
    let held = lang_check::held_places(&program, &checked.types);
    let f = &program.functions[0];
    let graph = lang_graph::lower(f, resolution).expect("переводится");
    let reach = lang_graph::reachable(&graph);
    let params = lang::owning_params(&program, f, resolution);
    let looking =
        lang::looking_names(&graph, &held, &params, resolution);
    let owning = lang::owning_names(&graph, &held, &params, &looking);
    let given = lang::given_reads(&graph, &held, &looking);
    let freed =
        lang_graph::freeing_all(
        &graph, &reach, &owning, &looking, &given,
    );
    assert_eq!(freed.len(), 1, "только в конце: {freed:?}");
}

#[test]
fn a_walked_value_without_a_name_is_freed_after_the_walk() {
    let (_, program, checked) = written(
        "build() as List<List<int>> { return [[1], [2]]; }
         main() {
             for inner in build() {
                 print(\"{inner}\");
             }
         }",
    );
    let resolution = &checked.resolution;
    let held = lang_check::held_places(&program, &checked.types);
    let f = program
        .functions
        .iter()
        .find(|f| f.name == "main")
        .expect("main");
    let graph = lang_graph::lower(f, resolution).expect("переводится");
    let reach = lang_graph::reachable(&graph);
    let params = lang::owning_params(&program, f, resolution);
    let looking =
        lang::looking_names(&graph, &held, &params, resolution);
    let owning = lang::owning_names(&graph, &held, &params, &looking);
    let given = lang::given_reads(&graph, &held, &looking);
    let freed =
        lang_graph::freeing_all(
        &graph, &reach, &owning, &looking, &given,
    );
    assert_eq!(freed.len(), 2, "элемент и список: {freed:?}");
}

#[test]
fn builtin_reading_functions_match_registry() {
    let builtins = lang_check::builtins();
    assert!(builtins.contains_key("print"));
    assert!(builtins.contains_key("bytes"));
    assert!(builtins.contains_key("read_line"));
    assert!(builtins.contains_key("parse_f64"));
    assert!(builtins.contains_key("pool_next_id"));
    assert!(builtins.contains_key("stale_handle"));
    assert_eq!(builtins.len(), 17);
    assert!(lang_check::builtin_reads("utf8_byte_at", 1));
    assert!(!lang_check::builtin_reads("utf8_from_bytes", 0));
}

#[test]
fn a_compound_write_to_the_receiver_does_not_free_it() {
    let text = module(
        "entity Counter {
             n as mut int;
             bump() mut {
                 state.n += 1;
             }
         }
         main() {
             c as mut Counter = Counter { n = 0 };
             c.bump();
             print(c.n);
         }",
    );
    let bump = text
        .split("define void @Counter.bump")
        .nth(1)
        .and_then(|rest| rest.split("
}
").next())
        .unwrap();
    assert_eq!(free_calls(bump), 0, "{bump}");
}
