use std::process::Command;
use std::sync::atomic::{AtomicUsize, Ordering};

use lang_diagnostics::Sink;

static COUNTER: AtomicUsize = AtomicUsize::new(0);

fn module(src: &str) -> String {
    let dir = std::env::temp_dir().join("lang-pointers-codegen");
    std::fs::create_dir_all(&dir).unwrap();
    let id = COUNTER.fetch_add(1, Ordering::Relaxed);
    let path = dir.join(format!("p{}_{}.lang", std::process::id(), id));
    std::fs::write(&path, src).unwrap();
    let shown = path.to_string_lossy().to_string();
    let mut sink = Sink::new();
    let (files, program) = lang::load(&shown, &mut sink);
    let program = program.expect("программа читается");
    let prepared = lang::prepare(&program, &mut sink).unwrap_or_else(|| {
        panic!("prepare failed: {:#?}", sink.diagnostics());
    });
    assert!(!sink.has_errors(), "{:?}", sink.diagnostics());
    let text = lang::module_with_bodies(
        "pointers",
        &program,
        &prepared.checked,
        &files,
    )
    .expect("LLVM IR складывается и проходит проверку модуля");
    std::fs::remove_file(&path).ok();
    text
}

#[test]
fn s5_a1_a2_a3_a6_scalar_pointers_and_reborrow_ir() {
    let a1 = module(
        "show(p as *int) as int { return *p; }
         main() {
             n as int = 42;
             print(show(&n));
         }",
    );
    assert!(a1.contains("define i64 @show(ptr"), "{a1}");
    assert!(a1.contains("alloca i64"), "{a1}");
    assert!(a1.contains("load i64, ptr"), "{a1}");

    let a2 = module(
        "zero(p as *mut int) { *p = 0; }
         main() {
             n as mut int = 7;
             zero(&mut n);
             print(n);
         }",
    );
    assert!(a2.contains("define void @zero(ptr"), "{a2}");
    assert!(a2.contains("store i64"), "{a2}");

    let a3 = module(
        "add_one(q as *mut int) { *q += 1; }
         increment(p as *mut int) {
             add_one(&mut *p);
             *p += 1;
         }
         main() {
             count as mut int = 0;
             increment(&mut count);
             print(count);
         }",
    );
    assert!(a3.contains("call void @add_one(ptr"), "{a3}");
    assert!(a3.contains("call void @increment(ptr"), "{a3}");

    let a6 = module(
        "main() {
             n as mut int = 1;
             p as *mut int = &mut n;
             *p += 1;
             print(n);
         }",
    );
    assert!(a6.contains("alloca i64"), "{a6}");
    assert!(a6.contains("store i64"), "{a6}");
}

#[test]
fn s5_a8_a10_struct_field_and_list_index_pointers_ir() {
    let a8 = module(
        "struct Point { x as mut int; y as mut int; }
         bump(p as *mut Point) { (*p).x += 1; }
         bump_field(q as *mut int) { *q += 1; }
         main() {
             pt as mut Point = Point { x = 1, y = 2 };
             bump(&mut pt);
             bump_field(&mut pt.y);
             print(pt.x + pt.y);
         }",
    );
    assert!(a8.contains("define void @bump(ptr"), "{a8}");
    assert!(a8.contains("getelementptr"), "{a8}");

    let a10 = module(
        "len_of(p as *List<int>) as int { return (*p).len(); }
         set_first(p as *mut List<int>, v as int) { (*p)[0] = v; }
         push_one(p as *mut List<int>) { (*p).push(9); }
         main() {
             xs as mut List<int> = [1, 2];
             set_first(&mut xs, 10);
             push_one(&mut xs);
             r as std::Ref<List<int>> = xs.ref();
             print(len_of(&xs));
             print(r.len());
         }",
    );
    assert!(a10.contains("define i64 @len_of(ptr"), "{a10}");
    assert!(a10.contains("define void @set_first(ptr"), "{a10}");
    assert!(a10.contains("define void @push_one(ptr"), "{a10}");
}

fn jit(src: &str) -> String {
    exec(src, "jit")
}

fn exec(src: &str, command: &str) -> String {
    let dir = std::env::temp_dir().join("lang-pointers-codegen");
    std::fs::create_dir_all(&dir).unwrap();
    let id = COUNTER.fetch_add(1, Ordering::Relaxed);
    let path = dir.join(format!(
        "{command}_{}_{}.lang",
        std::process::id(),
        id
    ));
    std::fs::write(&path, src).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_lang"))
        .arg(command)
        .arg(&path)
        .output()
        .unwrap();
    std::fs::remove_file(&path).ok();
    assert!(
        out.status.success(),
        "{command} отказал: {}",
        String::from_utf8_lossy(&out.stderr)
    );
    String::from_utf8(out.stdout).unwrap()
}

#[test]
fn a_compound_place_counts_its_index_once() {
    let src = "pick(i as int) as int { print(\"pick\"); return i; }
               bump(p as *mut List<int>) { (*p)[pick(0)] += 10; }
               main() {
                   xs as mut List<int> = [1, 2];
                   xs[pick(1)] += 5;
                   print(xs);
                   bump(&mut xs);
                   print(xs);
                   m as mut Map<int, int> = Map();
                   m[pick(0)] = 1;
                   m[pick(0)] += 2;
                   print(m.get(pick(0)).or(0));
               }";
    let want =
        "pick\n[1, 7]\npick\n[11, 7]\npick\npick\npick\n3\n";
    assert_eq!(exec(src, "run"), want);
    assert_eq!(exec(src, "jit"), want);
}

#[test]
fn uaf_a_pointer_to_a_freed_list_reads_its_length() {
    let said = jit(
        "len_of(p as *List<int>) as int { return (*p).len(); }
         main() {
             xs as List<int> = [1, 2];
             print(\"{len_of(&xs)}\");
         }",
    );
    assert_eq!(said, "2\n");
}

#[test]
fn uaf_a_pointer_to_a_local_list_reads_its_length() {
    let said = jit(
        "main() {
             xs as List<int> = [1, 2, 3];
             p as *List<int> = &xs;
             print((*p).len());
         }",
    );
    assert_eq!(said, "3\n");
}

#[test]
fn uaf_ref_and_pointer_to_one_list_agree() {
    let said = jit(
        "len_of(p as *List<int>) as int { return (*p).len(); }
         main() {
             xs as List<int> = [1, 2];
             r as std::Ref<List<int>> = xs.ref();
             print(r.len());
             print(len_of(&xs));
         }",
    );
    assert_eq!(said, "2\n2\n");
}
