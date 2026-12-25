use std::io::{BufRead, BufReader, Write};
use std::path::PathBuf;
use std::process::{Command, Stdio};

use lang_diagnostics::{Sink, SourceFile};
use lang_interp::{CONST_BUDGET, Ended, prepare_consts, run_prepared};
use lang_lexer::Lexer;

fn run_lang(source: &str) -> String {
    let file = SourceFile::new(0, "rollback-lean", source);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = lang_parser::parse(tokens, &mut sink);
    assert!(!sink.has_errors(), "{:?}", sink.diagnostics());
    let checked = lang_check::check_artifact(&program, &mut sink);
    assert!(!sink.has_errors(), "{:?}", sink.diagnostics());
    let consts = prepare_consts(&program, &lang_interp::checked(&program), CONST_BUDGET)
        .expect("const prep");
    let mut lines = Vec::new();
    assert_eq!(
        run_prepared(&program, &checked, &consts, &mut lines),
        Ok(Ended::Fine)
    );
    lines.join("\n")
}

#[test]
fn rollback_runtime_matches_lean_model() {
    let helper = r#"
show_list(xs as Ref<List<int>>) as string {
    if xs.len() == 0 { return "-"; }
    out as mut string = "";
    i as mut int = 0;
    while i < xs.len() {
        if i > 0 { out = "{out},"; }
        out = "{out}{xs[i]}";
        i = i + 1;
    }
    return out;
}
show_opt(v as ~int) as string {
    return match v { n as int => "{n}", ~ => "-" };
}
fail_opt() as ~int {
    none as List<int> = [];
    return none.first();
}
"#;

    let cases: [(&str, String); 6] = [
        (
            "RB RUN 1 L:0=10;M:0:1=100 0 0:1,0:2 push:0:20 \
             put:0:1:999 put:0:2:55",
            format!(
                r#"{helper}
step(xs as MutRef<List<int>>, m as MutRef<Map<int, int>>) as ~int {{
    xs.push~(20);
    m.put~(1, 999);
    m.put~(2, 55);
    return fail_opt();
}}
main() {{
    xs as mut List<int> = [10];
    m as mut Map<int, int> = Map();
    m.put(1, 100);
    xr as MutRef<List<int>> = xs.mut_ref();
    mr as MutRef<Map<int, int>> = m.mut_ref();
    step(xr, mr).or(0);
    xv as Ref<List<int>> = xs.ref();
    print("{{show_list(xv)}} | {{show_opt(m.get(1))}},{{show_opt(m.get(2))}}");
}}"#
            ),
        ),
        (
            "RB RUN 0 L:0=10;M:0:1=100 0 0:1,0:2 push:0:20 \
             put:0:1:999 put:0:2:55",
            format!(
                r#"{helper}
step(xs as MutRef<List<int>>, m as MutRef<Map<int, int>>) as ~int {{
    xs.push~(20);
    m.put~(1, 999);
    m.put~(2, 55);
    return 1;
}}
main() {{
    xs as mut List<int> = [10];
    m as mut Map<int, int> = Map();
    m.put(1, 100);
    xr as MutRef<List<int>> = xs.mut_ref();
    mr as MutRef<Map<int, int>> = m.mut_ref();
    step(xr, mr).or(0);
    xv as Ref<List<int>> = xs.ref();
    print("{{show_list(xv)}} | {{show_opt(m.get(1))}},{{show_opt(m.get(2))}}");
}}"#
            ),
        ),
        (
            "RB RUN 0 - 0,1 - push:0:1 scope:1(push:1:77) push:0:2",
            format!(
                r#"{helper}
inner(b as MutRef<List<int>>) as ~int {{
    b.push~(77);
    return fail_opt();
}}
outer(a as MutRef<List<int>>, b as MutRef<List<int>>) as ~int {{
    a.push~(1);
    inner(b).or(0);
    a.push~(2);
    return 1;
}}
main() {{
    a as mut List<int> = [];
    b as mut List<int> = [];
    ar as MutRef<List<int>> = a.mut_ref();
    br as MutRef<List<int>> = b.mut_ref();
    outer(ar, br).or(0);
    av as Ref<List<int>> = a.ref();
    bv as Ref<List<int>> = b.ref();
    print("{{show_list(av)}};{{show_list(bv)}} | -");
}}"#
            ),
        ),
        (
            "RB RUN 1 - 0,1 - scope:0(push:0:5) push:1:6",
            format!(
                r#"{helper}
inner(a as MutRef<List<int>>) as ~int {{
    a.push~(5);
    return 1;
}}
outer(a as MutRef<List<int>>, b as MutRef<List<int>>) as ~int {{
    inner(a).or(0);
    b.push~(6);
    return fail_opt();
}}
main() {{
    a as mut List<int> = [];
    b as mut List<int> = [];
    ar as MutRef<List<int>> = a.mut_ref();
    br as MutRef<List<int>> = b.mut_ref();
    outer(ar, br).or(0);
    av as Ref<List<int>> = a.ref();
    bv as Ref<List<int>> = b.ref();
    print("{{show_list(av)}};{{show_list(bv)}} | -");
}}"#
            ),
        ),
        (
            "RB RUN 1 M:0:1=10 - 0:1 scope:0(put:0:1:30) put:0:1:20",
            format!(
                r#"{helper}
inner(m as MutRef<Map<int, int>>) as ~int {{
    m.put~(1, 30);
    return 1;
}}
outer(m as MutRef<Map<int, int>>) as ~int {{
    inner(m).or(0);
    m.put~(1, 20);
    return fail_opt();
}}
main() {{
    m as mut Map<int, int> = Map();
    m.put(1, 10);
    mr as MutRef<Map<int, int>> = m.mut_ref();
    outer(mr).or(0);
    print("- | {{show_opt(m.get(1))}}");
}}"#
            ),
        ),
        (
            "RB RUN 1 - 0 0:1,0:2 push:0:1 push:0:2 put:0:1:7 \
             put:0:1:8 put:0:2:9",
            format!(
                r#"{helper}
step(xs as MutRef<List<int>>, m as MutRef<Map<int, int>>) as ~int {{
    xs.push~(1);
    xs.push~(2);
    m.put~(1, 7);
    m.put~(1, 8);
    m.put~(2, 9);
    return fail_opt();
}}
main() {{
    xs as mut List<int> = [];
    m as mut Map<int, int> = Map();
    xr as MutRef<List<int>> = xs.mut_ref();
    mr as MutRef<Map<int, int>> = m.mut_ref();
    step(xr, mr).or(0);
    xv as Ref<List<int>> = xs.ref();
    print("{{show_list(xv)}} | {{show_opt(m.get(1))}},{{show_opt(m.get(2))}}");
}}"#
            ),
        ),
    ];

    let results: Vec<(&str, String)> = cases
        .iter()
        .map(|(q, src)| (*q, run_lang(src)))
        .collect();

    let formal_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../../formal");
    if !formal_dir.join("Formal/Diff.lean").is_file() {
        return;
    }
    let lake = std::env::var_os("USERPROFILE")
        .map(|h| PathBuf::from(h).join(".elan/bin/lake.exe"))
        .filter(|p| p.is_file())
        .unwrap_or_else(|| PathBuf::from("lake"));
    let Ok(mut child) = Command::new(&lake)
        .args(["--no-cache", "env", "lean", "--run", "Formal/Diff.lean"])
        .current_dir(&formal_dir)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit())
        .spawn()
    else {
        return;
    };
    let mut stdin = child.stdin.take().unwrap();
    let mut stdout = BufReader::new(child.stdout.take().unwrap());
    for (query, actual_interp) in &results {
        writeln!(stdin, "{query}").unwrap();
        stdin.flush().unwrap();
        let mut line = String::new();
        stdout.read_line(&mut line).unwrap();
        assert_eq!(line.trim_end(), actual_interp, "query: {query}");
    }
    drop(stdin);
    let status = child.wait().unwrap();
    assert!(status.success(), "Lean Diff.lean exited with {status}");
}
