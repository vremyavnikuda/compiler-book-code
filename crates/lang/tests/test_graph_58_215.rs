#![cfg(any(target_os = "linux", all(windows, target_env = "msvc")))]

#[path = "support/native.rs"]
mod native;

use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

struct Source(PathBuf);

impl Source {
    fn new(text: &str) -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let dir = std::env::temp_dir().join(format!(
            "lang-graph-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed),
        ));
        std::fs::create_dir_all(&dir).unwrap();
        let path = dir.join("probe.lang");
        std::fs::write(&path, text).unwrap();
        Self(path)
    }

    fn compiler(&self, command: &str) -> Output {
        Command::new(env!("CARGO_BIN_EXE_lang"))
            .arg(command)
            .arg(&self.0)
            .output()
            .unwrap()
    }
}

impl Drop for Source {
    fn drop(&mut self) {
        std::fs::remove_dir_all(self.0.parent().unwrap()).unwrap();
    }
}

fn stdout(out: Output) -> String {
    assert!(out.status.success(), "{out:?}");
    assert!(out.stderr.is_empty(), "{out:?}");
    String::from_utf8(out.stdout).unwrap().replace("\r\n", "\n")
}

fn three_ways(source: &Source, expected: &str) {
    let run = stdout(source.compiler("run"));
    assert_eq!(run, expected, "run");
    assert_eq!(stdout(source.compiler("jit")), run, "jit");
    let program = native::build_native(&source.0);
    let out = Command::new(program)
        .current_dir(source.0.parent().unwrap())
        .output()
        .unwrap();
    assert_eq!(stdout(out), run, "exe");
}

fn native_is_clean(source: &Source) {
    let path = source.0.to_str().unwrap();
    let mut sink = lang_diagnostics::Sink::new();
    let (files, program) = lang::load(path, &mut sink);
    let program = program.unwrap();
    let prepared = lang::prepare(&program, &mut sink)
        .unwrap_or_else(|| panic!("{:?}", sink.diagnostics()));
    assert!(!sink.has_errors(), "{:?}", sink.diagnostics());
    lang::run_native("probe", &program, &prepared.checked, &files)
        .expect("запуск без утечек");
    assert_eq!(lang_runtime::outstanding(), 0);
}

fn check(text: &str, expected: &str) {
    let source = Source::new(text);
    three_ways(&source, expected);
    native_is_clean(&source);
}

#[test]
fn reversible_example() {
    check(
        include_str!("../../../examples/reversible.lang"),
        "-1\n[\"начало\"] Map { 1 = \"Анна\" }\n\
         1\n[\"начало\", \"правка 1\"] Map { 1 = \"Вера\" }\n",
    );
}

#[test]
fn undo_loop() {
    check(
        r#"fill(log as MutRef<List<string>>, n as int, ok as bool) as
           ~int {
    i as mut int = 0;
    while i < n {
        log.push~("item {i}");
        i = i + 1;
    }
    ok.when { |f| f }.or_return()~;
    return 1;
}
main() {
    log as mut List<string> = ["start"];
    first as MutRef<List<string>> = log.mut_ref();
    print("{fill(first, 3, false).or(-1)} {log.len()} {log}");
    zero as MutRef<List<string>> = log.mut_ref();
    print("{fill(zero, 0, false).or(-1)} {log.len()} {log}");
    second as MutRef<List<string>> = log.mut_ref();
    print("{fill(second, 2, true).or(-1)} {log.len()} {log}");
}"#,
        "-1 1 [\"start\"]\n-1 1 [\"start\"]\n1 3 [\"start\", \"item 0\", \"item 1\"]\n",
    );
}

#[test]
fn undo_if_push() {
    check(
        r#"fill(log as MutRef<List<string>>, yes as bool, n as int) as
           ~int {
    if yes {
        log.push~("item {n}");
    }
    none as List<int> = [];
    return none.first();
}
main() {
    n as int = 7;
    log as mut List<string> = ["start {n}", "keep"];
    first as MutRef<List<string>> = log.mut_ref();
    print("{fill(first, false, n).or(-1)} {log}");
    second as MutRef<List<string>> = log.mut_ref();
    print("{fill(second, true, n).or(-1)} {log}");
}"#,
        "-1 [\"start 7\", \"keep\"]\n-1 [\"start 7\", \"keep\"]\n",
    );
}

#[test]
fn undo_push_follows_the_first_executed_site() {
    check(
        r#"fill(log as MutRef<List<string>>, yes as bool) as ~int {
    if yes {
        log.push~("before {yes}");
    }
    ~{
        print("{log}");
    }
    log.push~("after {yes}");
    none as List<int> = [];
    return none.first();
}
main() {
    log as mut List<string> = ["start"];
    first as MutRef<List<string>> = log.mut_ref();
    print("{fill(first, false).or(-1)} {log}");
    second as MutRef<List<string>> = log.mut_ref();
    print("{fill(second, true).or(-1)} {log}");
}"#,
        "[\"start\"]\n-1 [\"start\"]\n\
         [\"start\", \"before true\", \"after true\"]\n-1 \
         [\"start\"]\n",
    );
}

#[test]
fn undo_branch_local_receiver() {
    check(
        r#"work(yes as bool, n as int) as ~int {
    if yes {
        log as mut List<string> = ["start {n}"];
        log.push~("item {n}");
        map as mut Map<int, string> = Map();
        map.put(1, "old {n}");
        map.put~(1, "new {n}");
    }
    none as List<int> = [];
    return none.first();
}
main() {
    print("{work(false, 1).or(-1)} {work(true, 2).or(-1)}");
}"#,
        "-1 -1\n",
    );
}

#[test]
fn undo_from_a_later_iteration() {
    check(
        r#"fill(log as MutRef<List<string>>, n as int) as ~int {
    i as mut int = 0;
    while i < 3 {
        (i < n).when { |ok| ok }.or_return()~;
        log.push~("item {i}");
        i = i + 1;
    }
    return 1;
}
main() {
    log as mut List<string> = ["start"];
    view as MutRef<List<string>> = log.mut_ref();
    print("{fill(view, 2).or(-1)} {log}");
}"#,
        "-1 [\"start\"]\n",
    );
}

#[test]
fn undo_for_exits() {
    for exit in ["continue", "break"] {
        let text = format!(
            r#"fill(log as MutRef<List<string>>) as ~int {{
    for i in 0..3 {{
        if i > 0 {{
            log.push~("next {{i}}");
        }} else {{
            log.push~("first {{i}}");
        }}
        {exit};
    }}
    none as List<int> = [];
    return none.first();
}}
main() {{
    log as mut List<string> = ["start"];
    view as MutRef<List<string>> = log.mut_ref();
    print("{{fill(view).or(-1)}} {{log}}");
}}"#,
        );
        check(&text, "-1 [\"start\"]\n");
    }
}

#[test]
fn undo_if_put() {
    for (ty, old, new, shown_old, shown_new) in [
        ("string", r#""old {n}""#, r#""new {n}""#, r#""old 4""#, r#""new 4""#),
        ("List<string>", r#"["old {n}"]"#, r#"["new {n}"]"#,
         r#"["old 4"]"#, r#"["new 4"]"#),
    ] {
        let text = format!(
            r#"change(map as MutRef<Map<int, {ty}>>, key as int,
    yes as bool, ok as bool, n as int) as ~int {{
    if yes {{
        map.put~(key, {new});
    }}
    ok.when {{ |f| f }}.or_return()~;
    return 1;
}}
show(key as int, yes as bool, ok as bool) {{
    n as int = 4;
    map as mut Map<int, {ty}> = Map();
    map.put(1, {old});
    view as MutRef<Map<int, {ty}>> = map.mut_ref();
    print("{{change(view, key, yes, ok, n).or(-1)}} {{map}}");
}}
main() {{
    show(1, false, false);
    show(1, false, true);
    show(1, true, false);
    show(1, true, true);
    show(2, false, false);
    show(2, false, true);
    show(2, true, false);
    show(2, true, true);
}}"#,
        );
        let unchanged = format!("Map {{ 1 = {shown_old} }}");
        check(&text, &format!(
            "-1 {unchanged}\n1 {unchanged}\n-1 {unchanged}\n\
             1 Map {{ 1 = {shown_new} }}\n-1 {unchanged}\n1 {unchanged}\n\
             -1 {unchanged}\n1 Map {{ 1 = {shown_old}, 2 = {shown_new} \
             }}\n"
        ));
    }
}

#[test]
fn with_empty_first() {
    check(
        r#"pick(a as ~string, b as ~string) as ~string {
    return a.with(b).then { |v, u| u };
}
main() {
    n as int = 2;
    none as List<string> = [];
    print(pick(none.first(), "right {n}").or("empty"));
}"#,
        "empty\n",
    );
}

fn optional_value(ty: &str, value: &str) -> String {
    let declaration = if ty == "Box" {
        "struct Box { text as string; }\n"
    } else {
        ""
    };
    format!(
        r#"{declaration}make(present as bool, n as int) as ~{ty} {{
    if present {{
        return {value};
    }}
    none as List<{ty}> = [];
    return none.first();
}}
"#,
    )
}

#[test]
fn with_receivers_and_answers() {
    for (ty, value, spare, left, right, missing) in [
        ("string", r#""item {n}""#, r#""none""#, "item 1", "item 2", "none"),
        ("List<string>", r#"["item {n}"]"#, r#"["none"]"#,
         r#"["item 1"]"#, r#"["item 2"]"#, r#"["none"]"#),
        ("Box", r#"Box { text = "item {n}" }"#, r#"Box { text = "none" }"#,
         r#"Box { text = "item 1" }"#, r#"Box { text = "item 2" }"#,
         r#"Box { text = "none" }"#),
        ("int", "n", "0", "1", "2", "0"),
    ] {
        for (body, full, absent) in [
            (format!("result as ~{ty} = a.with(b).then {{ |v, u| v }};\n\
                      spare as {ty} =
                      {spare};\nprint(\"{{result.or(spare)}}\");"),
             left.to_string(), missing),
            (format!("result as ~{ty} = a.with(b).then {{ |v, u| u }};\n\
                      spare as {ty} =
                      {spare};\nprint(\"{{result.or(spare)}}\");"),
             right.to_string(), missing),
            (r#"result as ~string = a.with(b).then { |v, u| "{v}{u}" };
                print(result.or("none"));"#.to_string(),
             format!("{left}{right}"), "none"),
            (r#"a.with(b).then { |v, u| print("{v}{u}") };
                print("end");"#.to_string(),
             format!("{left}{right}\nend"), "end"),
            (r#"a.with(b).then { |v, u| "{v}{u}" }~;"#.to_string(),
             String::new(), ""),
        ] {
            let text = optional_value(ty, value) + &format!(
                r#"show(first as bool, second as bool) {{
    a as ~{ty} = make(first, 1);
    b as ~{ty} = make(second, 2);
    {body}
}}
main() {{
    show(false, true);
    show(true, false);
    show(true, true);
    show(false, false);
}}"#,
            );
            if full.is_empty() {
                check(&text, "");
            } else {
                check(&text, &format!("{absent}\n{absent}\n{full}\n{absent}\n"));
            }
        }
    }
}

#[test]
fn with_named_or_spare() {
    for (ty, value, spare, len, left, fallback) in [
        ("List<string>", r#"["item {n}"]"#, r#"["spare {n}", "third"]"#,
         "2", r#"["item 1"]"#, r#"["spare 3", "third"]"#),
        ("string", r#""item {n}""#, r#""spare {n}""#,
         "7", "item 1", "spare 3"),
    ] {
        for (body, full, absent) in [
            (format!("value as {ty} = a.with(b).then {{ |v, u| v }}.or(spare);\n\
                      print(\"{{value.len()}} {{value}}\");"),
             format!("{} {left}", if ty == "string" { 6 } else { 1 }),
             format!("{len} {fallback}")),
            (r#"len as int = a.with(b).then { |v, u| v
                }.or(spare).len();
                print("{len}");"#.to_string(),
             if ty == "string" { "6" } else { "1" }.to_string(), len.to_string()),
            (format!("value as {ty} = a.with(b).then {{ |v, u| v }}.or(spare);\n\
                      print(\"{{value}}\");"),
             left.to_string(), fallback.to_string()),
        ] {
            let text = optional_value(ty, value) + &format!(
                r#"show(first as bool, second as bool, n as int) {{
    a as ~{ty} = make(first, 1);
    b as ~{ty} = make(second, 2);
    spare as {ty} = {spare};
    {body}
}}
main() {{
    show(false, true, 3);
    show(true, false, 3);
    show(true, true, 3);
    show(false, false, 3);
}}"#,
            );
            check(&text, &format!("{absent}\n{absent}\n{full}\n{absent}\n"));
        }
    }
}
