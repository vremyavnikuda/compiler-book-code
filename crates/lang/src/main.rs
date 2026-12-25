use std::path::{Path, PathBuf};
use std::process::ExitCode;
use std::sync::OnceLock;

use lang_diagnostics::{
    Diagnostic, Format, Sink, SourceFile, Span, codes, render_in,
    render_outcome, summary,
};
use lang_lint::{Level, Settings};
mod lex;

const USAGE: &str = "\
usage: lang <command> <file.lang> [flags]
       lang --explain <CODE>
       lang --version
";

const FLAGS: &str = "\
flags:
  --format human|short|json   form of the diagnostics
  --allow|--warn|--deny|--forbid <rule>
  --deny-warnings             every warning becomes an error
  --config <path>             rules from this file, not lang.lint
";

fn help_text() -> String {
    let mut text = format!("{USAGE}\ncommands:\n");
    for (name, about) in COMMANDS {
        text.push_str(&format!("  {name:<10} {about}\n"));
    }
    text.push('\n');
    text.push_str(FLAGS);
    text
}

const COMMANDS: &[(&str, &str)] = &[
    ("lex", "print the token stream"),
    ("parse", "print the syntax tree"),
    ("check", "check and print ok or the list of errors"),
    ("cost", "show each value's cost: allocation, indirection"),
    ("run", "execute the program"),
    ("test", "run the `test` and `scenario` checks"),
    ("graph", "print the control-flow graph"),
    ("const", "evaluate constants and say what they became"),
    ("live", "say where a name is still needed"),
    ("regions", "say where a value outlives its scope"),
    ("free", "say where the compiler frees memory"),
    ("layout", "show the layout of declared types"),
    ("llvm", "print the LLVM module"),
    ("jit", "execute the generated code"),
    ("object", "write the object file"),
    ("build", "build the executable file"),
];

enum Start {
    Help,
    Version,
    Explain(String),
    Run(Invocation),
}

struct Invocation {
    cmd: String,
    path: String,
    config: Option<PathBuf>,
    lint: Vec<LintFlag>,
    format: Format,
}

static FORMAT: OnceLock<Format> = OnceLock::new();

fn format() -> Format {
    FORMAT.get().copied().unwrap_or(Format::Human)
}

enum LintFlag {
    Level(String, Level),
    DenyWarnings,
}

fn parse_args(args: &[String]) -> Result<Start, String> {
    let asked = |names: &[&str]| {
        args.iter().skip(1).any(|arg| names.contains(&arg.as_str()))
    };
    if asked(&["--help", "-h"]) {
        return Ok(Start::Help);
    }
    if asked(&["--version", "-V"]) {
        return Ok(Start::Version);
    }
    let mut rest = args[1..].iter();
    let mut words = Vec::new();
    let mut config = None;
    let mut lint = Vec::new();
    let mut format = None;
    let mut explain = None;
    while let Some(arg) = rest.next() {
        let mut value = |flag: &str| {
            rest.next()
                .cloned()
                .ok_or_else(|| format!("flag `{flag}` needs a value"))
        };
        match arg.as_str() {
            "--deny-warnings" => lint.push(LintFlag::DenyWarnings),
            "--allow" | "--warn" | "--deny" | "--forbid" => {
                let name = value(arg)?;
                let level = match arg.as_str() {
                    "--allow" => Level::Allow,
                    "--warn" => Level::Warn,
                    "--deny" => Level::Deny,
                    _ => Level::Forbid,
                };
                lint.push(LintFlag::Level(name, level));
            }
            "--config" => config = Some(PathBuf::from(value(arg)?)),
            "--format" => {
                let name = value(arg)?;
                let Some(chosen) = Format::parse(&name) else {
                    return Err(format!(
                        "unknown format `{name}`: human, short or json"
                    ));
                };
                format = Some(chosen);
            }
            "--explain" => explain = Some(value(arg)?),
            _ if arg.starts_with('-') => {
                return Err(format!("unknown flag `{arg}`"));
            }
            _ => words.push(arg.clone()),
        }
    }
    if let Some(code) = explain {
        if !words.is_empty() {
            return Err(
                "`--explain` takes a code and nothing else".to_string()
            );
        }
        return Ok(Start::Explain(code));
    }
    let mut words = words.into_iter();
    let Some(cmd) = words.next() else {
        return Err(help_text());
    };
    if !COMMANDS.iter().any(|(name, _)| *name == cmd) {
        return Err(format!("unknown command `{cmd}`"));
    }
    let Some(path) = words.next() else {
        return Err(help_text());
    };
    if let Some(extra) = words.next() {
        return Err(format!("unexpected argument `{extra}`"));
    }
    Ok(Start::Run(Invocation {
        cmd,
        path,
        config,
        lint,
        format: format.unwrap_or(Format::Human),
    }))
}

fn main() -> ExitCode {
    quiet_panics();
    with_room(work)
}

fn with_room(job: fn() -> ExitCode) -> ExitCode {
    const ROOM: usize = 64 * 1024 * 1024;
    std::thread::Builder::new()
        .stack_size(ROOM)
        .spawn(job)
        .expect("parse thread")
        .join()
        .unwrap_or(ExitCode::from(101))
}

fn work() -> ExitCode {
    let args: Vec<String> = std::env::args().collect();
    let invocation = match parse_args(&args) {
        Ok(Start::Help) => {
            print!("{}", help_text());
            return ExitCode::SUCCESS;
        }
        Ok(Start::Version) => {
            println!("lang {}", env!("CARGO_PKG_VERSION"));
            return ExitCode::SUCCESS;
        }
        Ok(Start::Explain(code)) => return explained(&code),
        Ok(Start::Run(invocation)) => invocation,
        Err(said) => return usage(&said),
    };
    let Invocation {
        cmd,
        path,
        config,
        lint,
        format,
    } = invocation;
    let _ = FORMAT.set(format);

    if matches!(cmd.as_str(), "lex" | "parse")
        && (!lint.is_empty() || config.is_some())
    {
        return usage(&format!("`{cmd}` does not run lint rules"));
    }

    if cmd == "lex" {
        return lex::show(&path);
    }

    let mut settings = if cmd == "parse" {
        Settings::default()
    } else {
        match lang_lint::settings(Path::new(&path), config.as_deref())
        {
            Ok(settings) => settings,
            Err(why) => return lint_config(&why),
        }
    };
    for flag in lint {
        let applied = match flag {
            LintFlag::Level(name, level) => {
                settings.apply(&name, level)
            }
            LintFlag::DenyWarnings => {
                settings.deny_warnings();
                Ok(())
            }
        };
        if let Err(why) = applied {
            return lint_config(&lang_lint::ConfigError::Flag { why });
        }
    }

    let mut sink = Sink::new();
    let shown = path.replace('\\', "/");
    let (files, program) = lang::load(&path, &mut sink);
    let program = match program {
        Ok(program) => program,
        Err(stopped) => {
            eprint!("{}", report(&shown, &files, &sink));
            return match stopped {
                lang::Stopped::Input => ExitCode::from(2),
                lang::Stopped::Module => ExitCode::from(1),
            };
        }
    };

    if cmd == "parse" {
        return finish(&files, &sink, || {
            print!("{}", lang_tree::print_tree(&program))
        });
    }

    if sink.has_errors() {
        return finish(&files, &sink, || {});
    }
    let Some(mut prepared) = lang::prepare(&program, &mut sink) else {
        return finish(&files, &sink, || {});
    };
    prepared.checked.sites.locate(&files);
    let checked = &prepared.checked;
    let resolution = &checked.resolution;
    lang_lint::run(
        &program,
        resolution,
        checked,
        &files,
        &settings,
        &mut sink,
    );
    if sink.has_errors() {
        return finish(&files, &sink, || {});
    }
    if cmd == "check" {
        return finish(&files, &sink, || println!("ok"));
    }

    if cmd == "cost" {
        return show_cost(
            &files,
            &sink,
            &program,
            checked,
            &prepared.constants,
        );
    }

    if cmd == "test" {
        return run_proofs(
            &files,
            &sink,
            &program,
            checked,
            &prepared.constants,
        );
    }

    if cmd == "graph" {
        return show_graph(&files, &sink, &program, &resolution);
    }

    if cmd == "const" {
        let constants = &prepared.constants;
        return show_consts(
            &files, &sink, &program, checked, constants,
        );
    }

    if cmd == "live" {
        return show_live(&files, &sink, &program, &resolution);
    }

    if cmd == "regions" {
        return show_regions(&files, &sink, &program, &resolution);
    }

    if cmd == "free" {
        return show_free(&files, &sink, &program, checked);
    }

    if cmd == "layout" {
        return show_layout(&files, &sink, &program);
    }

    if cmd == "llvm" {
        return show_llvm(&files, &mut sink, &program, checked);
    }

    let native = matches!(cmd.as_str(), "jit" | "object" | "build");
    if native && !has_main(&program) {
        return no_main(&files, &mut sink);
    }
    if cmd == "jit" {
        return run_native(&files, &mut sink, &program, checked);
    }
    if cmd == "object" {
        return write_object(&files, &mut sink, &program, checked);
    }
    if cmd == "build" {
        return build_executable(&files, &mut sink, &program, checked);
    }

    if !has_main(&program) {
        return no_main(&files, &mut sink);
    }
    let mut faulted = false;
    let code = finish(&files, &sink, || {
        match run_with_room(
            &files,
            &program,
            checked,
            &prepared.constants,
        ) {
            Err(report) => {
                eprintln!("{report}");
                faulted = true;
            }
            Ok(lang_interp::Ended::Fine) => {}
        }
    });
    if faulted {
        return ExitCode::from(101);
    }
    code
}

fn run_with_room(
    files: &[SourceFile],
    program: &lang_tree::Program,
    checked: &lang_check::CheckArtifact,
    constants: &lang_interp::ConstValues,
) -> Result<lang_interp::Ended, String> {
    const ROOM: usize = 64 * 1024 * 1024;
    std::thread::scope(|s| {
        std::thread::Builder::new()
            .stack_size(ROOM)
            .spawn_scoped(s, || {
                lang_interp::run_prepared(
                    program,
                    checked,
                    constants,
                    &mut lang_interp::Stdout,
                )
                .map_err(|e| trap_report(files, &e))
            })
            .expect("execution flow")
            .join()
            .expect("execution does not panic")
    })
}

fn finish(
    files: &[SourceFile],
    sink: &Sink,
    on_ok: impl FnOnce(),
) -> ExitCode {
    let name = files
        .first()
        .map(|file| file.name.as_str())
        .unwrap_or("lang");
    if sink.has_errors() {
        eprint!("{}", report(name, files, sink));
        let internal = sink
            .diagnostics()
            .iter()
            .any(|said| said.code.is_internal());
        return ExitCode::from(if internal { 101 } else { 1 });
    }
    let shown = report(name, files, sink);
    if !shown.is_empty() {
        eprint!("{shown}");
    }
    on_ok();
    ExitCode::SUCCESS
}

pub(crate) fn report(
    name: &str,
    files: &[SourceFile],
    sink: &Sink,
) -> String {
    match format() {
        Format::Human => render_outcome(name, files, sink),
        other => render_in(other, files, sink.diagnostics()),
    }
}

fn usage(said: &str) -> ExitCode {
    let mut sink = Sink::new();
    sink.error(codes::E0004, said.to_string(), None);
    eprint!("{}", render_in(format(), &[], sink.diagnostics()));
    ExitCode::from(2)
}

fn lint_config(why: &lang_lint::ConfigError) -> ExitCode {
    let mut sink = Sink::new();
    sink.error(codes::E0005, why.to_string(), None);
    eprint!("{}", render_in(format(), &[], sink.diagnostics()));
    ExitCode::from(2)
}

fn explained(code: &str) -> ExitCode {
    match lang_diagnostics::explain_text(code) {
        Some(text) => {
            print!("{text}");
            ExitCode::SUCCESS
        }
        None => usage(&format!("unknown code `{code}`")),
    }
}

fn quiet_panics() {
    use std::sync::atomic::{AtomicBool, Ordering};
    static SAID: AtomicBool = AtomicBool::new(false);
    std::panic::set_hook(Box::new(|info| {
        if SAID.swap(true, Ordering::SeqCst) {
            return;
        }
        let said = info.to_string();
        let what = said
            .split_once(":\n")
            .map(|(_, message)| message.to_string())
            .unwrap_or(said);
        let place = info
            .location()
            .map(|at| format!(" ({}:{})", at.file(), at.line()))
            .unwrap_or_default();
        eprintln!(
            "error[{}]: internal compiler error: {what}{place}",
            codes::I1004
        );
        eprintln!(
            "  = note: this is a defect of the compiler, not of the \
             program"
        );
    }));
}

fn has_main(program: &lang_tree::Program) -> bool {
    program.functions.iter().any(|f| f.name == "main")
}

fn no_main(files: &[SourceFile], sink: &mut Sink) -> ExitCode {
    let said = "the program has no `main` function";
    sink.error(codes::E3007, said, None);
    finish(files, sink, || {})
}

fn trap_report(
    files: &[SourceFile],
    why: &lang_interp::Escape,
) -> String {
    let fault = match why {
        lang_interp::Escape::Fault(fault) => fault,
        lang_interp::Escape::Broken(at) => {
            let reason = lang_trap::Reason::AssertionFailed;
            let Some((file, line)) = place(files, *at) else {
                return invariant("a broken assertion points outside");
            };
            let text = text_at(files, *at).unwrap_or("assert");
            return lang_trap::trap_line(reason, text, &file, line);
        }
        lang_interp::Escape::Left(_) => {
            return invariant("an exit escaped its body");
        }
    };
    if let Some(internal) = fault.internal() {
        let saying = match internal {
            lang_interp::Internal::UnresolvedBinding => {
                "unresolved binding"
            }
            lang_interp::Internal::ConstBudgetExhausted => {
                return invariant(
                    "the constant budget reached run time",
                );
            }
        };
        return format!(
            "error[{}]: internal compiler error: {saying}",
            internal.code()
        );
    }
    let Some(reason) = fault.reason() else {
        return invariant("a fault without a reason");
    };
    let Some(site) = fault.site() else {
        return invariant(&format!(
            "{} has no site",
            reason.name()
        ));
    };
    let Some((file, line)) = place(files, site) else {
        return invariant(&format!(
            "{} points outside the sources",
            reason.name()
        ));
    };
    let subject = match fault.detail() {
        lang_interp::Detail::None => {
            let Some(text) = text_at(files, site) else {
                return invariant(&format!(
                    "{} points outside the sources",
                    reason.name()
                ));
            };
            text.to_string()
        }
        lang_interp::Detail::Pair(index, length) => {
            lang_trap::pair_detail(index, length)
        }
        lang_interp::Detail::Literal(at) => text_at(files, at)
            .map(|t| t.trim_matches('"').to_string())
            .unwrap_or_default(),
        lang_interp::Detail::Said(index) => lang_interp::said(index),
        lang_interp::Detail::Arena(label) => format!(
            "{} in arena {}",
            text_at(files, site).unwrap_or_default(),
            text_at(files, label).unwrap_or_default()
        ),
    };
    let mut said = lang_trap::trap_line(reason, &subject, &file, line);
    if let Some(why) = fault.because_said() {
        said.push_str(&format!("\n  пусто из-за: {why}"));
    }
    said
}

fn invariant(why: &str) -> String {
    format!(
        "error[{}]: internal compiler error: {why}",
        codes::I1004
    )
}

fn place(
    files: &[SourceFile],
    span: lang_diagnostics::Span,
) -> Option<(String, u32)> {
    let file = files.get(span.file as usize)?;
    Some((file.name.clone(), file.line_col(span.start).0))
}

fn text_at(
    files: &[SourceFile],
    span: lang_diagnostics::Span,
) -> Option<&str> {
    files
        .get(span.file as usize)?
        .src
        .get(span.start as usize..span.end as usize)
}

fn show_cost(
    files: &[SourceFile],
    sink: &Sink,
    program: &lang_tree::Program,
    checked: &lang_check::CheckArtifact,
    constants: &lang_interp::ConstValues,
) -> ExitCode {
    if sink.has_errors() {
        return finish(files, sink, || {});
    }
    let spending = lang_check::spending_with_constants(
        program,
        &checked.types,
        &constants.scalars(),
    );
    let places: Option<Vec<_>> = spending
        .iter()
        .map(|s| {
            files.iter().find(|f| f.id == s.span.file).map(|f| (s, f))
        })
        .collect();
    let Some(places) = places else {
        let mut sink = Sink::new();
        sink.error(
            codes::I1004,
            "internal compiler error: the cost list refers to a \
             missing file",
            None,
        );
        return finish(files, &sink, || {});
    };
    finish(files, sink, || {
        for (s, here) in places {
            let (line, col) = here.line_col(s.span.start);
            let kind = match s.kind {
                lang_check::SpendKind::Allocation => "allocation",
                lang_check::SpendKind::Copy => "copy",
                lang_check::SpendKind::Indirection => "indirection",
            };
            let size = match s.size {
                lang_check::Size::Fixed(bytes) => {
                    format!("{bytes} bytes")
                }
                lang_check::Size::Dynamic => "by value".into(),
                lang_check::Size::Unknown => "unknown".into(),
            };
            println!("{}:{line}:{col}  {}", here.name, s.what);
            println!("  {kind}; {}; size: {size}", s.ty.name());
            let declared = s.declared.and_then(|(word, at)| {
                let file = files.iter().find(|f| f.id == at.file)?;
                Some((word, file, file.line_col(at.start)))
            });
            if let Some((word, file, (l, c))) = declared {
                let (word, name) = (word.word(), &file.name);
                println!("  declared: {word} at {name}:{l}:{c}");
            }
        }
        println!("cost places: {}", spending.len());
        let requests = spending
            .iter()
            .filter(|s| s.kind.requests_memory())
            .count();
        println!("allocation or copy places: {requests}");
        for w in lang_check::search_walks(program) {
            let Some(here) = files.iter().find(|f| f.id == w.span.file)
            else {
                continue;
            };
            let (line, col) = here.line_col(w.span.start);
            use lang_tree::SearchOp;
            let form = match w.op {
                SearchOp::Find | SearchOp::Any => {
                    "up to first match (0..n)"
                }
                SearchOp::Count => "all elements (n)",
            };
            println!(
                "{}:{line}:{col}  search {}; walk: {form}",
                here.name,
                w.op.name()
            );
        }
    })
}

fn run_proofs(
    files: &[SourceFile],
    sink: &Sink,
    program: &lang_tree::Program,
    checked: &lang_check::CheckArtifact,
    constants: &lang_interp::ConstValues,
) -> ExitCode {
    let mut broke = 0usize;
    let code = finish(files, sink, || {
        let mut out = lang_interp::Stdout;
        let done = lang_interp::run_proofs_prepared(
            program, checked, constants, &mut out,
        );
        for (name, got) in &done {
            match got {
                lang_interp::Proof::Passed => {
                    println!("{name}: ok")
                }
                lang_interp::Proof::Broke(at, after) => {
                    broke += 1;
                    let place = |at: &lang_diagnostics::Span| {
                        let here = files
                            .iter()
                            .find(|f| f.id == at.file)
                            .unwrap_or(&files[0]);
                        let (line, col) = here.line_col(at.start);
                        format!("{}:{line}:{col}", here.name)
                    };
                    match after {
                        Some(step) => println!(
                            "{name}: mismatch — {}, broken after {}",
                            place(at),
                            place(step)
                        ),
                        None => {
                            let at = place(at);
                            println!("{name}: mismatch — {at}")
                        }
                    }
                }
                lang_interp::Proof::Fell(why) => {
                    broke += 1;
                    println!("{name}: {}", trap_report(files, why));
                }
            }
        }
        println!("checks: {}, mismatched: {}", done.len(), broke);
    });
    if broke > 0 {
        return ExitCode::from(1);
    }
    code
}

fn show_graph(
    files: &[SourceFile],
    sink: &Sink,
    program: &lang_tree::Program,
    resolution: &lang_tree::Resolution,
) -> ExitCode {
    finish(files, sink, || {
        for (_, graph) in graphs(program, resolution) {
            print!("{}", lang_graph::print_graph(&graph));
        }
    })
}

fn graphs<'p>(
    program: &'p lang_tree::Program,
    resolution: &lang_tree::Resolution,
) -> Vec<(lang::Routine<'p>, lang_graph::Graph)> {
    lang::routines(program)
        .into_iter()
        .filter_map(|r| {
            let graph = lang_graph::lower_body(
                r.kind, &r.name, r.body, resolution,
            );
            graph.ok().map(|g| (r, g))
        })
        .collect()
}

fn show_consts(
    files: &[SourceFile],
    sink: &Sink,
    program: &lang_tree::Program,
    checked: &lang_check::CheckArtifact,
    constants: &lang_interp::ConstValues,
) -> ExitCode {
    finish(files, sink, || {
        let mut all = 0u64;
        let counted = constants.statistics();
        let why = |cause| checked.sites.show(cause);
        for (name, steps) in &counted {
            let ty = program
                .consts
                .iter()
                .find(|c| c.name == *name)
                .map(|c| &c.ty);
            let value = constants
                .written(name, ty, program, &why)
                .unwrap_or_default();
            let ty = ty.map(ToString::to_string).unwrap_or_default();
            println!("{name} as {ty} = {value}   steps {steps}");
            all += u64::from(*steps);
        }
        println!("constants: {}, steps in total {all}", counted.len());
    })
}

fn show_live(
    files: &[SourceFile],
    sink: &Sink,
    program: &lang_tree::Program,
    resolution: &lang_tree::Resolution,
) -> ExitCode {
    finish(files, sink, || {
        for (_, graph) in graphs(program, resolution) {
            let reach = lang_graph::reachable(&graph);
            print!("{}", lang_graph::print_reach(&graph, &reach));
        }
    })
}

fn show_regions(
    files: &[SourceFile],
    sink: &Sink,
    program: &lang_tree::Program,
    resolution: &lang_tree::Resolution,
) -> ExitCode {
    finish(files, sink, || {
        for (_, graph) in graphs(program, resolution) {
            let reach = lang_graph::reachable(&graph);
            println!("{} {}", graph.kind, graph.name);
            print!("{}", lang_graph::print_leaves(&graph, &reach));
        }
    })
}

fn show_free(
    files: &[SourceFile],
    sink: &Sink,
    program: &lang_tree::Program,
    checked: &lang_check::CheckArtifact,
) -> ExitCode {
    let resolution = &checked.resolution;
    let held = lang_check::held_places(program, &checked.types);
    finish(files, sink, || {
        for (r, graph) in graphs(program, resolution) {
            let reach = lang_graph::reachable(&graph);
            let params =
                lang::owning_params_of(program, r.params, resolution);
            let mut looking = lang::looking_names(
                &graph, &held, &params, resolution,
            );
            looking.extend(lang::ref_bindings(&graph, &checked.types));
            let owning =
                lang::owning_names(&graph, &held, &params, &looking);
            let given = lang::given_reads(&graph, &held, &looking);
            let all = lang_graph::freeing_all(
                &graph, &reach, &owning, &looking, &given,
            );
            let placed =
                lang::placed_frees(&r, &graph, resolution, all);
            println!("{} {}", graph.kind, graph.name);
            print!("{}", lang_graph::print_freed(&graph, &placed));
        }
    })
}

fn show_layout(
    files: &[SourceFile],
    sink: &Sink,
    program: &lang_tree::Program,
) -> ExitCode {
    let layout = lang_check::Layout::new(program);
    finish(files, sink, || {
        for d in &program.types {
            let Some(ty) = layout.resolve(&d.name) else {
                continue;
            };
            println!("{} {}", d.kind.word(), d.name);
            let Some(places) = layout.offsets(&ty) else {
                continue;
            };
            for p in &places {
                println!(
                    "  {} at {}: {}",
                    p.field,
                    p.at,
                    shown_size(p.size)
                );
            }
            let fields = layout.field_types(&ty).unwrap_or_default();
            for (field, field_ty) in fields.iter().skip(places.len()) {
                let size = shown_size(layout.size_of(field_ty));
                println!("  {field} at ?: {size}");
            }
        }
        for e in &program.enums {
            let Some(ty) = layout.resolve(&e.name) else {
                continue;
            };
            let size = shown_size(layout.size_of(&ty));
            println!("enum {}: {size}", e.name);
        }
    })
}

fn shown_size(size: lang_check::Size) -> String {
    match size {
        lang_check::Size::Fixed(bytes) => format!("{bytes} b"),
        lang_check::Size::Dynamic => "varies".to_string(),
        lang_check::Size::Unknown => "unknown".to_string(),
    }
}

fn show_llvm(
    files: &[SourceFile],
    sink: &mut Sink,
    program: &lang_tree::Program,
    checked: &lang_check::CheckArtifact,
) -> ExitCode {
    let unit =
        files.first().map(|f| f.name.as_str()).unwrap_or("lang");
    match lang::module_with_bodies(
        unit,
        program,
        checked,
        files,
    ) {
        Ok(text) => print!("{text}"),
        Err(why) => refuse(sink, program, why),
    }
    finish(files, sink, || {})
}

fn run_native(
    files: &[SourceFile],
    sink: &mut Sink,
    program: &lang_tree::Program,
    checked: &lang_check::CheckArtifact,
) -> ExitCode {
    let unit =
        files.first().map(|f| f.name.as_str()).unwrap_or("lang");
    if sink.has_errors() {
        return finish(files, sink, || {});
    }
    let mut shown = false;
    let mut printed = 0;
    let ran = lang::run_native_before(
        unit,
        program,
        checked,
        files,
        || {
            let _ = finish(files, sink, || {});
            shown = true;
            printed = sink.diagnostics().len();
        },
    );
    if let Err(why) = ran {
        refuse(sink, program, why);
        if !shown {
            return finish(files, sink, || {});
        }
        eprint!("{}", after(files, sink, printed));
        let inside = sink.diagnostics()[printed..]
            .iter()
            .any(|said| said.code.is_internal());
        return ExitCode::from(if inside { 101 } else { 1 });
    }
    if !shown {
        return finish(files, sink, || {});
    }
    ExitCode::SUCCESS
}

fn after(files: &[SourceFile], sink: &Sink, shown: usize) -> String {
    let name = files
        .first()
        .map(|file| file.name.as_str())
        .unwrap_or("lang");
    let rest = &sink.diagnostics()[shown..];
    match format() {
        Format::Human => {
            let mut out = render_in(Format::Human, files, rest);
            if let Some(line) = summary(name, sink) {
                out.push_str(&line);
                out.push('\n');
            }
            out
        }
        other => render_in(other, files, rest),
    }
}

fn write_object(
    files: &[SourceFile],
    sink: &mut Sink,
    program: &lang_tree::Program,
    checked: &lang_check::CheckArtifact,
) -> ExitCode {
    let Some(first) = files.first() else {
        sink.error(codes::E0001, "no input file", None);
        return finish(files, sink, || {});
    };
    let unit = first.name.as_str();
    let path = std::path::Path::new(unit).with_extension("o");
    match lang::write_object(
        unit,
        program,
        checked,
        &path,
        files,
    ) {
        Ok(()) => println!("written {}", path.display()),
        Err(why) => refuse(sink, program, why),
    }
    finish(files, sink, || {})
}

fn build_executable(
    files: &[SourceFile],
    sink: &mut Sink,
    program: &lang_tree::Program,
    checked: &lang_check::CheckArtifact,
) -> ExitCode {
    let unit =
        files.first().map(|f| f.name.as_str()).unwrap_or("lang");
    let path = Path::new(unit).with_extension("exe");
    match lang::build_executable(
        unit,
        program,
        checked,
        files,
        &path,
    ) {
        Ok(()) => println!("written {}", path.display()),
        Err(lang::BuildError::Refused(why)) => {
            refuse(sink, program, why)
        }
        Err(lang::BuildError::Missing { what, fix }) => sink.push(
            Diagnostic::error(codes::E0006, what, None)
                .with_note(fix)
                .with_note(
                    "`lang jit` and `lang object` work without a \
                     linker",
                ),
        ),
        Err(lang::BuildError::Linker(why)) => {
            sink.push(Diagnostic::error(codes::E0006, why, None))
        }
    }
    finish(files, sink, || {})
}

use lang_codegen::Refusal;

fn refuse(
    sink: &mut Sink,
    program: &lang_tree::Program,
    why: lang_codegen::Ungenerated,
) {
    let at = why
        .at
        .map(|(file, start, end)| Span::new(file, start, end))
        .or_else(|| {
            program
                .functions
                .iter()
                .find(|f| f.name == why.name)
                .map(|f| f.name_span)
        });
    let said = match why.kind {
        Refusal::Form | Refusal::NoBody => Diagnostic::error(
            codes::E9005,
            format!("no machine code for `{}`: {}", why.name, why.why),
            at,
        )
        .with_label("not generated yet")
        .with_note(
            "`lang run` executes every form; machine code covers a \
             part of the language for now",
        ),
        Refusal::Output => {
            Diagnostic::error(codes::E9010, why.why, None)
        }
        Refusal::Internal => Diagnostic::error(
            codes::I1004,
            format!(
                "internal compiler error: generating `{}`: {}",
                why.name, why.why
            ),
            at,
        )
        .with_note(
            "this is a defect of the compiler, not of the program",
        ),
    };
    sink.push(said);
}
