use std::path::{Path, PathBuf};
use std::process::Command;

use lang_diagnostics::Sink;

static COUNTER: std::sync::atomic::AtomicUsize =
    std::sync::atomic::AtomicUsize::new(0);

fn module(src: &str) -> String {
    let dir = std::env::temp_dir().join("lang-bodies");
    std::fs::create_dir_all(&dir).unwrap();
    let id = COUNTER.fetch_add(
        1,
        std::sync::atomic::Ordering::Relaxed,
    );
    let path = dir.join(
        format!("p{}_{}.lang", std::process::id(), id),
    );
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
    text
}

#[test]
fn arithmetic_becomes_instructions_over_values() {
    let text = module(
        "twice(n as int) as int { return n + n; }
         main() { twice(2)~; }",
    );
    assert!(text.contains("define i64 @twice(i64"), "{text}");
    assert!(!text.contains("alloca i64"), "{text}");
    assert!(!text.contains("load i64"), "{text}");
    assert!(text.contains("add i128"), "{text}");
    assert!(text.contains("trunc i128"), "{text}");
    assert!(text.contains("ret i64"), "{text}");
}

#[test]
fn a_signed_comparison_picks_the_signed_instruction() {
    let text = module(
        "below(n as int) as bool { return n < 3; }
         main() { below(1)~; }",
    );
    assert!(text.contains("icmp slt i64"), "{text}");
    assert!(!text.contains("icmp ult"), "{text}");
}

#[test]
fn a_loop_becomes_blocks_with_an_edge_back() {
    let text = module(
        "count(n as int) as int {
             i as mut int = 0;
             while i < n { i = i + 1; }
             return i;
         }
         main() { count(2)~; }",
    );
    assert!(text.contains("br i1 "), "{text}");
    assert!(text.contains("br label %b1"), "{text}");
}

#[test]
fn a_call_finds_the_declaration_in_the_module() {
    let text = module(
        "square(x as int) as int { return x * x; }
         quad(x as int) as int { return square(x) * square(x); }
         main() { quad(2)~; }",
    );
    assert!(text.contains("call i64 @square"), "{text}");
}

#[test]
fn functions_of_two_modules_keep_their_names() {
    let dir = std::env::temp_dir().join("lang-bodies-modules");
    std::fs::create_dir_all(&dir).unwrap();
    let a = "public parse() as int { return 1; }";
    let b = "public parse() as int { return 2; }";
    let main = "use a; use b;
        main() { a::parse() + b::parse()~; }";
    std::fs::write(dir.join("a.lang"), a).unwrap();
    std::fs::write(dir.join("b.lang"), b).unwrap();
    std::fs::write(dir.join("main.lang"), main).unwrap();
    let shown = dir.join("main.lang").to_string_lossy().to_string();
    let mut sink = Sink::new();
    let (files, program) = lang::load(&shown, &mut sink);
    let program = program.expect("читается");
    let prepared =
        lang::prepare(&program, &mut sink).expect("собрано");
    let text = lang::module_with_bodies(
        "proba",
        &program,
        &prepared.checked,
        &files,
    )
    .expect("модуль складывается");
    std::fs::remove_dir_all(&dir).ok();
    assert!(text.contains("define i64 @\"a::parse\"()"), "{text}");
    assert!(text.contains("define i64 @\"b::parse\"()"), "{text}");
    assert!(text.contains("call i64 @\"b::parse\"()"), "{text}");
}

#[test]
fn a_body_that_cannot_be_generated_stays_a_declaration() {
    let text = module(
        "struct Box { n as int;
                      len() as int { return state.n; } }
         pick(x as int) as bool {
             b as Box = Box { n = x };
             return b.len() > 0;
         }
         main() { pick(1); }",
    );
    assert!(text.contains("declare i1 @pick(i64)"), "{text}");
    assert!(text.contains("define void @main()"), "{text}");
}

#[test]
fn string_in_heap_is_generated() {
    let text = module(
        "greet(name as string) as string {
             return \"привет, {name}\";
         }
         main() {
             greet(\"мир\");
         }",
    );
    assert!(text.contains("define ptr @greet(ptr %0)"), "{text}");
    assert!(text.contains("define void @main()"), "{text}");
    let greet_body = text
        .split("define ptr @greet")
        .nth(1)
        .and_then(|s| s.split("define void @main").next())
        .expect("function greet есть");
    let alloc_count = greet_body.matches("@lang_alloc").count();
    assert_eq!(alloc_count, 1, "{greet_body}");
}

#[test]
fn printed_substitution_runs_before_freeing() {
    let text = module(
        "show(s as string) { print(\"ответ: {s}\"); }
         main() { show(\"x\"); }",
    );
    let show_fn = text
        .split("define void @show(ptr %0)")
        .nth(1)
        .expect("function show есть");
    let show_body = show_fn.split('}').next().expect("тело есть");
    let last_write = show_body
        .rfind("@lang_write_text")
        .expect("есть запись текста");
    let first_free = show_body
        .find("@lang_drop_")
        .expect("есть освобождение");
    assert!(
        last_write < first_free,
        "запись до освобождения:\n{show_body}"
    );
}

#[test]
fn a_discarded_answer_is_freed_where_it_is_made() {
    let text = module(
        "build() as List<int> { return [1, 2]; }
         drop_it() { build()~; }
         main() { drop_it(); }",
    );
    let body = text
        .split("define void @drop_it()")
        .nth(1)
        .and_then(|s| s.split("\n}\n").next())
        .expect("тело drop_it есть");
    let made = body.find("call ptr @build()").expect("вызов есть");
    let freed = body.find("@lang_drop_").expect("освобождение есть");
    assert!(made < freed, "{body}");
}

#[test]
fn a_wide_integer_prints_through_its_digits() {
    let text = module(
        "twice(n as i128) as i128 { return n + n; }
         main() { x as i128 = twice(5); print(x); }",
    );
    assert!(text.contains("@lang_digits128"), "{text}");
}

#[test]
fn a_wide_division_stays_in_the_module() {
    let text = module(
        "div(n as i128, d as i128) as i128 { return n / d; }
         main() { div(8, 4)~; }",
    );
    assert!(text.contains("@lang_udivrem128"), "{text}");
    assert!(!text.contains("__divti3"), "{text}");
}

#[test]
fn a_generic_function_gets_no_declaration() {
    let text = module(
        "id<T>(v as T) as T { return v; }
         twice(n as int) as int { return n + n; }
         main() { twice(2)~; }",
    );
    assert!(!text.contains("@id"), "{text}");
    assert!(text.contains("define i64 @twice"), "{text}");
}

#[test]
fn a_call_without_an_answer_is_an_instruction() {
    let text = module(
        "note(n as int) { n~; }
         main() { note(1); }",
    );
    assert!(text.contains("call void @note(i64 1)"), "{text}");
}

#[test]
fn a_return_in_both_branches_leaves_a_right_module() {
    let text = module(
        "choose(flag as bool) as int {
             if flag { return 1; } else { return 2; }
         }
         main() { choose(true)~; }",
    );
    assert!(text.contains("unreachable"), "{text}");
    assert_eq!(text.matches("ret void").count(), 1, "{text}");
}

#[test]
fn an_optional_is_a_flag_and_a_value() {
    let text = module(
        "first(x as ~int) as ~int { return x; }
         main() { first(5)~; }",
    );
    assert!(text.contains("@first(<{ i1, [8 x i8] }>"), "{text}");
    assert!(
        text.contains(
            "getelementptr inbounds nuw <{ i1, [8 x i8] }>, ptr"
        ),
        "{text}"
    );
    assert!(text.contains("store i1 true, ptr %0, align 1"), "{text}");
    assert!(text.contains("store i64 5, ptr %1, align 1"), "{text}");
}

#[test]
fn the_module_with_bodies_is_valid_ir_by_llvm_s_own_judgement() {
    let text = module(
        "sum_to(n as int) as int {
             total as mut int = 0;
             i as mut int = 0;
             while i < n { total = total + i; i = i + 1; }
             return total;
         }
         main() { sum_to(3)~; }",
    );
    let tool = assembler()
        .expect("llvm-as не найден: правильность IR не проверена");
    let dir = std::env::temp_dir().join("lang-bodies-check");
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
