use std::fs;
use std::path::PathBuf;
use std::process::{Command, Output};
use std::sync::atomic::{AtomicUsize, Ordering};

struct Case(PathBuf);

impl Case {
    fn new(source: &str) -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        let root = std::env::temp_dir().join(format!(
            "lang-tools-{}-{}",
            std::process::id(),
            NEXT.fetch_add(1, Ordering::Relaxed)
        ));
        fs::create_dir_all(&root).unwrap();
        fs::write(root.join("main.lang"), source).unwrap();
        Self(root)
    }

    fn run(&self, command: &str) -> Output {
        Command::new(env!("CARGO_BIN_EXE_lang"))
            .arg(command)
            .arg(self.0.join("main.lang"))
            .output()
            .unwrap()
    }
}

impl Drop for Case {
    fn drop(&mut self) {
        fs::remove_dir_all(&self.0).unwrap();
    }
}

#[test]
fn an_untranslated_function_is_checked_for_moves() {
    let result = Case::new(
        "main() {
             first as mut List<int> = [1];
             second as mut List<int> = first;
             for x in first { print(\"{x}\"); }
         }",
    )
    .run("check");
    assert_eq!(result.status.code(), Some(1), "{:?}", result);
    let text = String::from_utf8(result.stderr).unwrap();
    assert!(text.contains("error[E5001]"), "{text}");
    assert!(text.contains("`first.copy()`"), "{text}");
}

#[test]
fn an_untranslated_function_allows_a_move_whose_source_dies() {
    let result = Case::new(
        "pick(xs as List<int>) as int {
             v as int = match xs.len() {
                 0 => 0,
                 _ => 1,
             };
             ys as List<int> = xs;
             print(\"{ys.len()}\");
             return v;
         }
         main() { xs as List<int> = [1, 2]; print(\"{pick(xs)}\"); }",
    )
    .run("check");
    assert_eq!(result.status.code(), Some(0), "{:?}", result);
    let text = String::from_utf8(result.stderr).unwrap();
    assert!(!text.contains("E5001"), "{text}");
}

#[test]
fn an_untranslated_move_inside_a_loop_is_still_refused() {
    let result = Case::new(
        "main() {
             xs as mut List<int> = [1];
             ys as mut List<int> = [];
             v as int = match xs.len() { 0 => 0, _ => 1 };
             while v > 0 { ys = xs; break; }
         }",
    )
    .run("check");
    assert_eq!(result.status.code(), Some(1), "{:?}", result);
    let text = String::from_utf8(result.stderr).unwrap();
    assert!(text.contains("error[E5001]"), "{text}");
}

#[test]
fn a_move_inside_a_find_block_is_still_refused() {
    let result = Case::new(
        "mk() as ~string {
             return \"1a\";
         }
         no() as bool {
             return false;
         }
         main() {
             m as ~string = mk();
             xs as List<string> = [\"2b\", \"3c\"];
             r as ~string =
                 xs.find[v](m.then { |w| no() }.or(false));
             print(r.or(\"none\"));
         }",
    )
    .run("check");
    assert_eq!(result.status.code(), Some(1), "{:?}", result);
    let text = String::from_utf8(result.stderr).unwrap();
    assert!(text.contains("error[E5001]"), "{text}");
}

#[test]
fn a_find_block_that_only_reads_outer_names_passes() {
    let result = Case::new(
        "mk() as ~string {
             return \"1a\";
         }
         main() {
             m as ~string = mk();
             xs as List<string> = [\"2b\", \"3c\"];
             r as ~string = xs.find[v](m.or(\"x\").len() > 5);
             print(r.or(\"none\"));
         }",
    )
    .run("check");
    assert_eq!(result.status.code(), Some(0), "{:?}", result);
    let text = String::from_utf8(result.stderr).unwrap();
    assert!(!text.contains("E5001"), "{text}");
}

#[test]
fn a_record_and_an_object_both_move() {
    let result = Case::new(
        "struct P { x as int; }
         entity E { v as int; }
         main() {
             p as P = P { x = 1 };
             q as P = p;
             a as E = E { v = 2 };
             b as E = a;
             print(\"{q.x} {b.v}\");
         }",
    )
    .run("check");
    assert_eq!(result.status.code(), Some(0), "{:?}", result);
    let text = String::from_utf8(result.stderr).unwrap();
    assert!(!text.contains("E5001"), "{text}");
}

#[test]
fn an_object_without_a_main_body_is_refused() {
    let case = Case::new(
        "struct Box { n as int;
                      len() as int { return state.n; } }
         main() {
             b as Box = Box { n = 1 };
             print(b.len());
         }",
    );
    let result = case.run("object");
    assert_eq!(result.status.code(), Some(1), "{result:?}");
    let text = String::from_utf8(result.stderr).unwrap();
    assert!(text.contains("error[E9005]"), "{text}");
    assert!(text.contains("no machine code for `main`"), "{text}");
    let says = "method `len` on this type is not generated yet";
    assert!(text.contains(says), "{text}");
    assert!(!case.0.join("main.o").exists(), "объект записан");
}

#[test]
fn a_chain_or_runs_in_machine_code() {
    let case = Case::new(
        "main() {
             x as ~int = 1;
             y as int = x.or(-1);
             print(\"{y}\");
         }",
    );
    let interpreted = case.run("run");
    assert_eq!(interpreted.status.code(), Some(0), "{interpreted:?}");
    let result = case.run("jit");
    assert_eq!(result.status.code(), Some(0), "{result:?}");
    assert_eq!(result.stdout, interpreted.stdout);
}

#[test]
fn composite_values_are_equal_by_contents_in_machine_code() {
    let case = Case::new(
        "struct P { x as int; name as string; tag as ~int; }
         struct Item { d as decimal; r as Range<int>; }
         entity Box { v as int; }
         main() {
             a as P = P { x = 1, name = \"{1}a\", tag = 5 };
             b as P = P { x = 1, name = \"1a\", tag = 5 };
             c as P = P { x = 1, name = \"1a\", tag~ };
             print(\"{a == b} {a == c}\");
             xs as List<string> = [\"a\", \"b\"];
             ys as List<string> = [\"a\"];
             print(\"{xs == ys} {xs != ys}\");
             m as mut Map<string, int> = Map();
             m.put(\"a\", 1);
             m.put(\"b\", 2);
             n as mut Map<string, int> = Map();
             n.put(\"b\", 2);
             n.put(\"a\", 1);
             print(\"{m == n}\");
             o as Box = Box { v = 1 };
             q as Box = Box { v = 2 };
             print(\"{o == q}\");
             p as ~P = P { x = 2, name = \"q\", tag~ };
             r_from as List<P> = []; r as ~P = r_from.first();
             print(\"{p == r}\");
             i1 as Item = Item { d = 1.50d, r = 1..5 };
             i2 as Item = Item { d = 1.5d, r = 1..5 };
             i3 as Item = Item { d = 1.5d, r = 1..6 };
             print(\"{i1 == i2} {i1 == i3}\");
         }",
    );
    let interpreted = case.run("run");
    assert_eq!(interpreted.status.code(), Some(0), "{interpreted:?}");
    let native = case.run("jit");
    assert_eq!(native.status.code(), Some(0), "{native:?}");
    assert_eq!(native.stdout, interpreted.stdout);
    let said = String::from_utf8(native.stdout).unwrap();
    let want = concat!(
        "true false\nfalse true\n",
        "true\nfalse\nfalse\n",
        "true false\n",
    );
    assert_eq!(said, want);
}

#[test]
fn a_list_of_maybe_collects_in_machine_code() {
    let case = Case::new(
        "main() {
             nothing as List<int> = [];
             xs as List<~int> = [1, nothing.first(), 3];
             print(\"{xs.found()}\");
             whole as ~List<int> = xs.all();
             size as int = whole.then { |w| w.len() }.or(-1);
             ys as List<~int> = [4, 5];
             print(\"{size} {ys.all().or([])}\");
         }",
    );
    let interpreted = case.run("run");
    let native = case.run("jit");
    assert_eq!(native.status.code(), Some(0), "{native:?}");
    assert_eq!(native.stdout, interpreted.stdout);
    let said = String::from_utf8(native.stdout).unwrap();
    assert_eq!(said, "[1, 3]\n-1 [4, 5]\n");
}

#[test]
fn an_arena_runs_in_machine_code_like_the_interpreter() {
    let runs = Case::new(
        "count(a as Arena) as int {
             s as MutSpan<int> = a.alloc_zeroed(2);
             s.set(1, 5)~;
             return s.get(1).or(0) + s.len;
         }
         main() {
             n as int = arena(bytes(64), \"т\") { |a|
                 one as Span<int> = a.alloc(40);
                 one.get(0).or(0) + count(a)
             };
             print(\"{n}\");
         }",
    );
    let native = runs.run("jit");
    assert_eq!(native.status.code(), Some(0), "{native:?}");
    assert_eq!(native.stdout, runs.run("run").stdout);
    assert_eq!(String::from_utf8(native.stdout).unwrap(), "47\n");
    let trap = |out: &std::process::Output| {
        String::from_utf8_lossy(&out.stderr)
            .lines()
            .filter(|l| l.contains("runtime trap"))
            .map(str::to_string)
            .collect::<Vec<_>>()
    };
    let faults = [
        "capacity() as Resource { return bytes(8); }
         main() { arena(capacity(), \"мало\") { |a|
             _s as Span<int> = a.alloc(1);
             _t as Span<int> = a.alloc(2);
         }; }",
        "entity Box { view as mut Span<int>; }
         keep(b as MutRef<Box>, s as Span<int>) { b.view = s; }
         fill(b as MutRef<Box>) {
             arena(bytes(64), \"вн\") { |a| keep(b, a.alloc(7)); };
         }
         main() { arena(bytes(64), \"нар\") { |a|
             b as mut Box = Box { view = a.alloc(1) };
             edit as MutRef<Box> = b.mut_ref();
             fill(edit);
             print(\"{b.view.get(0).or(0)}\");
         }; }",
    ];
    for source in faults {
        let case = Case::new(source);
        let native = case.run("jit");
        assert_eq!(native.status.code(), Some(101), "{native:?}");
        assert_eq!(trap(&native), trap(&case.run("run")), "{source}");
    }
}

#[test]
fn a_list_changed_during_a_walk_stops_both_paths() {
    let walks = [
        "for x in xs { xs.push(x); }",
        "for x in xs { xs.push(x); break; }",
        "for x in xs { xs.push(x); return; }",
    ];
    let trap = |out: &std::process::Output| {
        String::from_utf8_lossy(&out.stderr)
            .lines()
            .filter(|l| l.contains("runtime trap"))
            .map(str::to_string)
            .collect::<Vec<_>>()
    };
    for walk in walks {
        let case = Case::new(&format!(
            "main() {{ xs as mut List<int> = [1, 2]; {walk} }}"
        ));
        let interpreted = case.run("run");
        let native = case.run("jit");
        assert_eq!(native.status.code(), Some(101), "{native:?}");
        let said = trap(&native);
        assert_eq!(said, trap(&interpreted), "{walk}");
        assert!(said[0].contains("[R1010]"), "{said:?}");
    }
}

#[test]
fn a_string_literal_runs_in_machine_code_without_memory() {
    let case = Case::new(
        "main() {
             a as string = \"привет\";
             b as string = a;
             print(b);
         }",
    );
    let interpreted = case.run("run");
    let native = case.run("jit");
    assert_eq!(native.status.code(), Some(0), "{native:?}");
    assert_eq!(native.stdout, interpreted.stdout);
    let module = String::from_utf8(case.run("llvm").stdout).unwrap();
    assert!(!module.contains("@lang_alloc"), "{module}");
    assert!(module.contains("call void @lang_free"), "{module}");
}

#[test]
fn version_prints_one_line_and_succeeds() {
    let expected = format!("lang {}\n", env!("CARGO_PKG_VERSION"));
    for flag in ["--version", "-V"] {
        let result = Command::new(env!("CARGO_BIN_EXE_lang"))
            .arg(flag)
            .output()
            .unwrap();
        assert!(result.status.success(), "{flag}: {result:?}");
        let printed = String::from_utf8(result.stdout).unwrap();
        assert_eq!(printed, expected, "{flag}");
        assert!(result.stderr.is_empty(), "{flag}");
    }
}

#[test]
fn lex_accepts_a_lexically_valid_incomplete_program() {
    let result = Case::new("main(").run("lex");
    assert!(result.status.success(), "{:?}", result);
    let text = String::from_utf8(result.stdout).unwrap();
    assert!(text.contains("Ident(\"main\")"), "{text}");
    assert!(text.contains("LParen") && text.contains("Eof"));
    assert!(result.stderr.is_empty());
}

#[test]
fn lex_does_not_load_a_missing_import() {
    let result = Case::new("use ghost::missing;").run("lex");
    assert!(result.status.success(), "{:?}", result);
    let text = String::from_utf8(result.stdout).unwrap();
    assert!(text.contains("Ident(\"ghost\")"), "{text}");
    assert!(result.stderr.is_empty());
}

#[test]
fn lex_reports_a_lexical_error_without_parser_messages() {
    let result = Case::new("$").run("lex");
    assert_eq!(result.status.code(), Some(1));
    let text = String::from_utf8(result.stderr).unwrap();
    assert!(text.contains("unexpected symbol"), "{text}");
    assert!(!text.contains(", found"), "{text}");
}

#[test]
fn cost_uses_the_imported_sources_own_line_and_file() {
    let case = Case::new(
        "use depot::stock;\nmain() { stock::count(); }",
    );
    fs::create_dir(case.0.join("depot")).unwrap();
    fs::write(
        case.0.join("depot/stock.lang"),
        "public count() {\n    xs as List<int> = [1];\n}\n",
    )
    .unwrap();
    let result = case.run("cost");
    assert!(result.status.success(), "{:?}", result);
    let text = String::from_utf8(result.stdout).unwrap();
    assert!(text.contains("depot/stock.lang:2:23"), "{text}");
    assert!(!text.contains("main.lang:2:23"), "{text}");
    assert!(
        text.contains("allocation; List<i64>; size: by value")
    );
}

#[test]
fn cost_names_the_declaration_behind_a_handle() {
    let case = Case::new(
        "entity Box { v as int; }
        main() { b as Box = Box { v = 1 }; }",
    );
    let result = case.run("cost");
    assert!(result.status.success(), "{result:?}");
    let text = String::from_utf8(result.stdout).unwrap();
    assert!(text.contains("allocation; Box; size: 8 bytes"), "{text}");
    assert!(text.contains("declared: entity at "), "{text}");
    assert!(text.contains(":1:8"), "{text}");
}

#[test]
fn cost_separates_indirection_from_memory_requests() {
    let case = Case::new(
        "main() { s as string = \"x\";
        t as string = s; }",
    );
    let result = case.run("cost");
    assert!(result.status.success(), "{result:?}");
    let text = String::from_utf8(result.stdout).unwrap();
    assert!(text.contains("indirection; string; size: by value"));
    assert!(text.contains("cost places: 1"), "{text}");
    assert!(text.contains("allocation or copy places: 0"), "{text}");
}

#[test]
fn layout_shows_every_field_and_every_enum() {
    let case = Case::new(
        "struct Named { name as string; n as int; }
         enum Shape { Dot, Line(len as int) }
         main() { }",
    );
    let result = case.run("layout");
    assert!(result.status.success(), "{result:?}");
    let text = String::from_utf8(result.stdout).unwrap();
    assert!(text.contains("  name at 0: varies"), "{text}");
    assert!(text.contains("  n at ?: 8 b"), "{text}");
    assert!(text.contains("enum Shape: 9 b"), "{text}");
}

#[test]
fn an_enum_of_257_variants_runs_in_machine_code() {
    let names: Vec<String> =
        (0..255).map(|n| format!("V{n},")).collect();
    let case = Case::new(&format!(
        "enum Big {{
             {}
             Named(text as string),
             Last(n as int),
         }}
         struct Holder {{ big as Big; tail as int; }}
         describe(b as Big) as string {{
             return match b {{
                 Big::V0 => \"первый\",
                 Big::Named(text) => \"имя {{text}}\",
                 Big::Last(n) => \"последний {{n}}\",
                 _ => \"другой\",
             }};
         }}
         main() {{
             print(describe(Big::V0));
             print(describe(Big::Last {{ n = 7 }}));
             print(describe(Big::V254));
             word as string = \"w{{1}}\";
             print(describe(Big::Named {{ text = word }}));
             last as Big = Big::Last {{ n = 7 }};
             print(\"{{last}} {{Big::V254}}\");
             same as bool = last == Big::Last {{ n = 7 }};
             print(\"{{same}} {{Big::V254 == Big::V0}}\");
             h as Holder =
                 Holder {{ big = Big::Last {{ n = 9 }}, tail = 4 }};
             print(\"{{h.tail}} {{h.big}}\");
         }}",
        names.join(" ")
    ));
    let interpreted = case.run("run");
    assert_eq!(interpreted.status.code(), Some(0), "{interpreted:?}");
    let native = case.run("jit");
    assert_eq!(native.status.code(), Some(0), "{native:?}");
    assert_eq!(native.stdout, interpreted.stdout);
    let said = String::from_utf8(native.stdout).unwrap();
    let want = concat!(
        "первый
последний 7
другой
имя w1
",
        "Big::Last { n = 7 } Big::V254
",
        "true false
4 Big::Last { n = 9 }
",
    );
    assert_eq!(said, want);
}
#[test]
fn a_computed_default_runs_at_every_build_in_machine_code() {
    let case = Case::new(
        "next() as int {
             print(\"default\");
             return 7;
         }
         struct Point {
             x as int = next();
             y as int = 2;
         }
         entity Box {
             x as mut int = next();

             make(add as int) as State {
                 State { x = next() + add }
             }

             shown() as int {
                 return state.x;
             }
         }
         main() {
             a as Point = Point { y = 3 };
             b as Point = Point {};
             c as ~Point = Point { x = 1 };
             d as Box = Box(1);
             y as int = c.then { |p| p.y }.or(0);
             print(\"{a.x} {a.y} {b.x} {b.y} {y} {d.shown()}\");
         }",
    );
    let interpreted = case.run("run");
    assert_eq!(interpreted.status.code(), Some(0), "{interpreted:?}");
    let native = case.run("jit");
    assert_eq!(native.status.code(), Some(0), "{native:?}");
    assert_eq!(native.stdout, interpreted.stdout);
    let said = String::from_utf8(native.stdout).unwrap();
    assert_eq!(said.matches("default").count(), 3, "{said}");
    assert!(said.ends_with("7 3 7 2 2 8\n"), "{said}");
}

#[test]
fn a_computed_default_of_a_generic_type_runs_per_copy() {
    let case = Case::new(
        "next() as int {
             print(\"default\");
             return 7;
         }
         struct Box<T> {
             n as int = next();
             slots as List<List<T>> = [[], []];
             v as T;
         }
         entity Holder<T> {
             n as int = next();
             v as T;

             make(x as T) as State {
                 State { v = x }
             }

             shown() as int {
                 return state.n;
             }
         }
         wrap<T>(x as T) as Box<T> {
             return Box { v = x };
         }
         main() {
             a as Box<int> = Box { v = 1 };
             b as Box<int> = Box { v = 2, n = 3 };
             c as Box<string> = Box { v = \"s\" };
             d as Box<string> = Box { v = \"t\" };
             e as ~Box<int> = Box { v = 5 };
             f as Box<string> = wrap(\"w\");
             h as Holder<string> = Holder(\"x\");
             k as int = e.then { |x| x.n }.or(0);
             print(\"{a.n} {b.n} {c.n} {d.n} {k} {f.n} {h.shown()}\");
             print(\"{a.slots.len()} {c.slots.len()} {c.v} {f.v}\");
         }",
    );
    let interpreted = case.run("run");
    assert_eq!(interpreted.status.code(), Some(0), "{interpreted:?}");
    let native = case.run("jit");
    assert_eq!(native.status.code(), Some(0), "{native:?}");
    assert_eq!(native.stdout, interpreted.stdout);
    let said = String::from_utf8(native.stdout).unwrap();
    assert_eq!(said.matches("default").count(), 6, "{said}");
    assert!(said.ends_with("7 3 7 7 7 7 7\n2 2 s w\n"), "{said}");
    let module = case.run("llvm");
    let text = String::from_utf8(module.stdout).unwrap();
    assert!(text.contains("@\"Box<i64>.n=\"()"), "{text}");
    assert!(text.contains("@\"Box<string>.slots=\"()"), "{text}");
}

#[test]
fn a_reversible_change_is_undone_on_an_absence() {
    let source = "rename(names as MutRef<Map<int, string>>, log as
                  MutRef<List<string>>, id as int, to as string, ok as
                  bool) as ~int {
    log.push~(\"до {id}\");
    names.put~(id, to);
    log.push~(\"после {id}\");
    flag as bool = ok;
    flag.when { |f| f }.or_return()~;
    return id;
}

main() {
    names as mut Map<int, string> = Map();
    names.put(1, \"Анна\");
    log as mut List<string> = [\"начало\"];
    i as mut int = 0;
    while i < 3 {
        view as MutRef<Map<int, string>> = names.mut_ref();
        lines as MutRef<List<string>> = log.mut_ref();
        got as int = rename(view, lines, 1 + i % 2, \"Имя {i}\", i ==
        1).or(-1);
        print(\"{got}\");
        i = i + 1;
    }
    print(\"{log.len()} {names.len()}\");
    seen as Ref<Map<int, string>> = names.ref();
    spare as string = \"нет\";
    none as Ref<string> = spare.ref();
    one as Ref<string> = seen.get(1).or(none);
    two as Ref<string> = seen.get(2).or(none);
    print(\"{one} {two}\");
}
";
    let case = Case::new(source);
    let interpreted = case.run("run");
    assert_eq!(interpreted.status.code(), Some(0), "{interpreted:?}");
    let native = case.run("jit");
    assert_eq!(native.status.code(), Some(0), "{native:?}");
    assert_eq!(native.stdout, interpreted.stdout);
    let said = String::from_utf8(native.stdout).unwrap();
    let lines: Vec<&str> = said.lines().collect();
    assert_eq!(lines, ["-1", "2", "-1", "3 2", "Анна Имя 1"], "{said}");
}

#[test]
fn a_rollback_runs_on_an_absence_and_only_then() {
    let source = "entity Shelf {
    count as mut int;
}

entity Wallet {
    money as mut int;
}

take(shelf as MutRef<Shelf>, want as int) as ~int {
    have as int = shelf.count.when { |c| c >= want }.or_return();
    shelf.count = have - want;
    return want;
}

charge(wallet as MutRef<Wallet>, sum as int) as ~int {
    money as int = wallet.money.when { |m| m >= sum }.or_return();
    wallet.money = money - sum;
    return sum;
}

order_tea(shelf as MutRef<Shelf>, wallet as MutRef<Wallet>, want as
int) as ~int {
    got as int = take(shelf, want).or_return();
    ~{
        shelf.count = shelf.count + got;
        print(\"вернули на полку {got}\");
    }
    paid as int = charge(wallet, got * 120).or_return();
    return paid;
}

main() {
    store as mut Shelf = Shelf { count = 5 };
    purse as mut Wallet = Wallet { money = 300 };
    i as mut int = 0;
    while i < 3 {
        shelf as MutRef<Shelf> = store.mut_ref();
        wallet as MutRef<Wallet> = purse.mut_ref();
        said as string = order_tea(shelf, wallet, 2)
            .then { |p| \"оплачено {p}\" }
            .or_else { \"не вышло: {~}\" };
        print(said);
        print(\"на полке {store.count}, в кошельке {purse.money}\");
        i = i + 1;
    }
}
";
    let case = Case::new(source);
    let interpreted = case.run("run");
    assert_eq!(interpreted.status.code(), Some(0), "{interpreted:?}");
    let native = case.run("jit");
    assert_eq!(native.status.code(), Some(0), "{native:?}");
    assert_eq!(native.stdout, interpreted.stdout);
    let said = String::from_utf8(native.stdout).unwrap();
    let lines: Vec<&str> = said.lines().collect();
    assert_eq!(lines[0], "оплачено 240", "{said}");
    assert_eq!(lines[1], "на полке 3, в кошельке 60", "{said}");
    assert_eq!(lines[2], "вернули на полку 2", "{said}");
    assert!(lines[3].starts_with("не вышло: R1012 \
                                  Rejected"), "{said}");
    assert!(lines[3].contains("; получено:"), "{said}");
    assert_eq!(lines[4], "на полке 3, в кошельке 60", "{said}");
}

#[test]
fn a_step_through_a_recursive_field_leaves_it_to_its_owner() {
    let source = "struct Node {
             v as int;
             next as ~Node;
         }
         main() {
             tail as Node = Node { v = 2, next~ };
             head as Node = Node { v = 1, next = tail };
             print(\"{head.next?.v.or(0)}\");
             print(\"{head.next?.next?.v.or(-1)}\");
             shown as string = match head.next {
                 n as Node => \"{n.v}\",
                 ~ => \"нет\",
             };
             print(shown);
             last as Node = Node { v = 3, next~ };
             same as Node = Node { v = 3, next~ };
             print(\"{last == same}\");
             gone as string = match last.next {
                 n as Node => \"{n.v}\",
                 ~ => \"конец: {~}\",
             };
             print(gone);
         }";
    let case = Case::new(source);
    let interpreted = case.run("run");
    assert_eq!(interpreted.status.code(), Some(0), "{interpreted:?}");
    let native = case.run("jit");
    assert_eq!(native.status.code(), Some(0), "{native:?}");
    assert_eq!(native.stdout, interpreted.stdout);
    let said = String::from_utf8(native.stdout).unwrap();
    let lines: Vec<&str> = said.lines().collect();
    assert_eq!(lines[..4], ["2", "-1", "2", "true"], "{said}");
    assert!(lines[4].starts_with("конец: R1021 FieldUnset"), "{said}");
}

#[test]
fn a_record_ring_through_maybe_runs_in_machine_code() {
    let chain = (
        "struct Node {
             v as int;
             next as mut ~Node;
         }
         total(n as Ref<Node>) as int {
             rest as Ref<~Node> = n.next.ref();
             deeper as int = rest.then { |m|
                 view as Ref<Node> = m.ref();
                 total(view)
             }.or(0);
             return n.v + deeper;
         }
         main() {
             c as Node = Node { v = 3, next~ };
             b as Node = Node { v = 2, next = c };
             a as mut Node = Node { v = 1, next = b };
             view as Ref<Node> = a.ref();
             print(\"{total(view)}\");
             a.next = Node { v = 5, next~ };
             whole as Ref<Node> = a.ref();
             print(\"{total(whole)}\");
             same as Node = Node { v = 1, next = Node { v = 5, next~ }
             };
             print(\"{a == same}\");
             last as ~Node = a.next;
             tail as int = last.then { |n| n.v }.or(0);
             print(\"{tail}\");
         }",
        "6\n6\ntrue\n5\n",
    );
    let through = (
        "struct A {
             n as int;
             b as ~B;
         }
         struct B {
             a as A;
         }
         main() {
             x as A = A { n = 1, b~ };
             y as A = A { n = 2, b = B { a = x } };
             print(\"{y.n}\");
         }",
        "2\n",
    );
    for (source, want) in [chain, through] {
        let case = Case::new(source);
        let interpreted = case.run("run");
        assert_eq!(interpreted.status.code(), Some(0), "{source}");
        let native = case.run("jit");
        assert_eq!(native.status.code(), Some(0), "{native:?}");
        assert_eq!(native.stdout, interpreted.stdout);
        let said = String::from_utf8(native.stdout).unwrap();
        assert_eq!(said, want);
    }
}

#[test]
fn a_maybe_nested_three_and_four_deep_runs_in_machine_code() {
    let case = Case::new(
        "wrap(x as ~(~int)) as ~(~(~int)) {
             return x;
         }
         deeper(x as ~(~(~int))) as ~(~(~(~int))) {
             return x;
         }
         word(x as ~(~string)) as ~(~(~string)) {
             return x;
         }
         main() {
             a as ~int = 5;
             b as ~(~int) = a;
             c as ~(~(~int)) = wrap(b);
             n1 as List<int> = [];
             n2 as List<~int> = [];
             n3 as List<~(~int)> = [];
             print(\"{c.or(n2.first()).or(n1.first()).or(0)}\");
             d as ~(~(~(~int))) = deeper(wrap(n2.first()));
             inner as ~(~(~int)) = d.or(n3.first());
             print(\"{inner.or(n2.first()).or(n1.first()).or(-1)}\");
             one as ~string = \"слово {1}\";
             two as ~(~string) = one;
             three as ~(~(~string)) = word(two);
             s1 as List<string> = [];
             s2 as List<~string> = [];
             print(three.or(s2.first()).or(s1.first()).or(\"нет\"));
             print(\"{three == word(s2.first())}\");
         }",
    );
    let interpreted = case.run("run");
    assert_eq!(interpreted.status.code(), Some(0), "{interpreted:?}");
    let native = case.run("jit");
    assert_eq!(native.status.code(), Some(0), "{native:?}");
    assert_eq!(native.stdout, interpreted.stdout);
    let said = String::from_utf8(native.stdout).unwrap();
    assert_eq!(said, "5\n-1\nслово 1\nfalse\n");
}

#[test]
fn a_step_answer_gets_its_own_layer_in_machine_code() {
    let case = Case::new(
        "struct Bag {
             note as ~int;
         }
         two(x as ~(~int)) as int {
             return x.or(7).or(-1);
         }
         three(x as ~(~(~int))) as int {
             eight as ~int = 8;
             z as ~(~int) = eight;
             return x.or(z).or(7).or(-1);
         }
         main() {
             nothing as List<int> = [];
             xs as List<~int> = [1, nothing.first(), 3];
             f1 as ~(~int) = xs.find[x](x.or(0) > 2);
             ys as List<~int> = [1, nothing.first(), 3];
             f2 as ~(~int) = ys.find[x](x.or(0) == 0);
             zs as List<~int> = [1, nothing.first(), 3];
             f3 as ~(~(~int)) = zs.find[x](x.or(0) > 9);
             print(\"{two(f1)} {two(f2)} {three(f3)}\");
             a as ~int = 5;
             e_from as List<int> = []; e as ~int = e_from.first();
             b_from as List<int> = []; b as ~int = b_from.first();
             t1 as ~(~int) = a.then { |v| b };
             t2 as ~(~int) = e.then { |v| v + 1 };
             dd as ~(~int) = a;
             t3 as ~(~int) = e.then { |v| dd };
             t4 as ~(~(~int)) = e.then { |v| dd };
             print(\"{two(t1)} {two(t2)} {two(t3)} {three(t4)}\");
             w as ~(~int) = a.when { |v| v > 9 };
             o as ~(~int) = dd.or_else { b };
             h as ~(~int) = a.with(e).then { |x, y| b };
             k as ~Bag = Bag { note = b };
             q as ~(~int) = k?.note;
             print(\"{two(w)} {two(o)} {two(h)} {two(q)}\");
             one as ~string = \"{1}a\";
             none_from as List<string> = []; none as ~string =
             none_from.first();
             s as ~(~string) = one.then { |v| none };
             print(s.or(\"снаружи\").or(\"внутри\"));
         }",
    );
    let interpreted = case.run("run");
    assert_eq!(interpreted.status.code(), Some(0), "{interpreted:?}");
    let native = case.run("jit");
    assert_eq!(native.status.code(), Some(0), "{native:?}");
    assert_eq!(native.stdout, interpreted.stdout);
    let said = String::from_utf8(native.stdout).unwrap();
    assert_eq!(said, "3 -1 7\n-1 -1 7 7\n-1 5 -1 -1\nвнутри\n");
}

#[test]
fn a_step_that_only_looks_frees_nothing_twice() {
    let shapes = "struct Bag {
            tags as List<int>;
            name as string;
        }
        entity Box {
            tags as List<int>;
        }
        struct Outer {
            inner as ~Bag;
        }
        mid() as string {
            return \"{2}b\";
        }";
    let bodies = [
        "x as ~List<string> = [\"{1}a\", \"{2}b\"];
         y as ~List<string> = x.when { |v| v.len() > 1 };
         print(\"{y.or_stop(\"none\").len()}\");",
        "b as ~Bag = Bag { tags = [1], name = \"{1}k\" };
         print(\"{b?.tags.or_stop(\"x\").len()}\");
         print(\"{b?.tags.or_stop(\"y\").len()}\");
         print(\"{b?.name.or_stop(\"z\")}\");",
        "x as ~List<string> = [\"a\", \"b\"];
         y as ~List<string> = x.then { |v| v };
         z as ~List<string> = [\"c\"];
         w as ~List<string> = z.then { |v| [\"d\"] };
         print(\"{y.or_stop(\"none\").len()}\");",
        "b as ~Box = Box { tags = [1, 2] };
         i as mut int = 0;
         while i < 3 {
             print(\"{b?.tags.or_stop(\"x\").len()}\");
             i = i + 1;
         }
         t as ~List<int> = b?.tags;
         print(\"{t.or_stop(\"y\").len()}\");",
        "o as ~Outer = Outer {
             inner = Bag { tags = [1, 2], name = \"n\" }
         };
         print(\"{o?.inner?.tags.or_stop(\"x\").len()}\");
         t as ~List<int> = o?.inner?.tags;
         print(\"{t.or_stop(\"y\").len()}\");",
        "xs as List<List<string>> = [[\"a\"], [\"b\", \"c\"]];
         n as int = xs.find[v](v.len() > 1)
             .or_stop(\"none\").len();
         print(\"{n} {xs.at(1).or_stop(\"none\").len()}\");
         a as string = \"{1}a\";
         print(\"{a < mid() < \"{3}c\"}\");",
    ];
    for body in bodies {
        let case = Case::new(&format!("{shapes} main() {{ {body} }}"));
        let interpreted = case.run("run");
        let code = interpreted.status.code();
        assert_eq!(code, Some(0), "{interpreted:?}");
        let native = case.run("jit");
        let code = native.status.code();
        assert_eq!(code, Some(0), "{body}: {native:?}");
        assert_eq!(native.stdout, interpreted.stdout, "{body}");
    }
}

#[test]
fn a_field_write_through_a_mut_ref_frees_the_old_value() {
    let shapes = "struct Point {
            x as int;
        }
        entity Holder {
            items as mut List<int>;
        }
        entity Label {
            text as mut string;
        }
        entity Node {
            point as mut Point;
        }";
    let bodies = [
        (
            "h as mut Holder = Holder { items = [1, 2] };
             r as MutRef<Holder> = h.mut_ref();
             set(r);
             print(\"{h.items.len()}\");",
            "1\n",
        ),
        (
            "l as mut Label = Label { text = \"{1}a\" };
             r as MutRef<Label> = l.mut_ref();
             rename(r);
             print(l.text);",
            "2b\n",
        ),
        (
            "n as mut Node = Node { point = Point { x = 1 } };
             r as MutRef<Node> = n.mut_ref();
             move_point(r);
             print(\"{n.point.x}\");",
            "9\n",
        ),
    ];
    for (body, want) in bodies {
        let case = Case::new(&format!(
            "{shapes}
             set(h as MutRef<Holder>) {{
                 h.items = [3];
             }}
             rename(l as MutRef<Label>) {{
                 l.text = \"{{2}}b\";
             }}
             move_point(n as MutRef<Node>) {{
                 n.point = Point {{ x = 9 }};
             }}
             main() {{ {body} }}"
        ));
        let interpreted = case.run("run");
        assert_eq!(
            interpreted.status.code(),
            Some(0),
            "{interpreted:?}"
        );
        assert_eq!(interpreted.stdout, want.as_bytes(), "{body}");
        let native = case.run("jit");
        assert_eq!(native.status.code(), Some(0), "{body}: \
                                                   {native:?}");
        assert_eq!(native.stdout, interpreted.stdout, "{body}");
    }
}

#[test]
fn a_refused_step_frees_its_source_when_the_answer_is_inline() {
    let shapes = "entity Box {
            n as mut int;
        }
        ob() as ~Box {
            return Box { n = 1 };
        }
        mk() as ~string {
            return \"x\";
        }
        sh(v as Box) as string {
            return \"{v.n}\";
        }";
    let bodies = [
        (
            "m as ~string = mk();
             t as string = m.when { |v| false }.or(\"пусто\");
             print(t);",
            "пусто\n",
        ),
        (
            "m as ~string = mk();
             w as ~string = m.when { |v| false };
             t as string = w.or(\"пусто\");
             print(t);",
            "пусто\n",
        ),
        (
            "m as ~Box = ob();
             k as ~int = 5;
             r as ~string = m.with(k).then { |v, u| \"{u} {sh(v)}\" };
             print(r.or(\"пусто\"));",
            "5 1\n",
        ),
    ];
    for (body, want) in bodies {
        let case = Case::new(&format!("{shapes} main() {{ {body} }}"));
        let interpreted = case.run("run");
        assert_eq!(
            interpreted.status.code(),
            Some(0),
            "{interpreted:?}"
        );
        assert_eq!(interpreted.stdout, want.as_bytes(), "{body}");
        let native = case.run("jit");
        assert_eq!(native.status.code(), Some(0), "{body}: \
                                                   {native:?}");
        assert_eq!(native.stdout, interpreted.stdout, "{body}");
    }
}

#[test]
fn an_or_over_a_condition_answer_runs_in_machine_code() {
    let case = Case::new(
        "main() {
             x as ~List<string> = [\"а\", \"б\"];
             y_from as List<List<string>> = []; y as ~List<string> =
             y_from.first();
             a as int = x.when { |v| v.len() > 0 }.or([\"в\"]).len();
             b as int = y.when { |v| v.len() > 0 }.or([\"в\"]).len();
             print(\"{a}\");
             print(\"{b}\");
         }",
    );
    let interpreted = case.run("run");
    assert_eq!(interpreted.status.code(), Some(0), "{interpreted:?}");
    let native = case.run("jit");
    assert_eq!(native.status.code(), Some(0), "{native:?}");
    assert_eq!(native.stdout, interpreted.stdout);
    assert_eq!(native.stdout, b"2\n1\n");
}

#[test]
fn an_or_over_a_step_answer_matches_the_interpreter() {
    let shapes = "struct Bag {
            text as string;
        }
        struct Box {
            items as List<int>;
        }";
    let bodies = [
        (
            "x as ~List<string> = [\"а\", \"б\"];
             y_from as List<List<string>> = []; y as ~List<string> =
             y_from.first();
             a as int = x.then { |v| v }.or([\"в\"]).len();
             b as int = y.then { |v| v }.or([\"в\"]).len();
             print(\"{a} {b}\");",
            "2 1\n",
        ),
        (
            "a as ~List<string> = [\"а\", \"б\"];
             b as ~List<string> = [\"в\"];
             c_from as List<List<string>> = []; c as ~List<string> =
             c_from.first();
             d as ~List<string> = [\"г\"];
             e as ~List<string> = [\"д\"];
             f_from as List<List<string>> = []; f as ~List<string> =
             f_from.first();
             x as int = a.with(b).then { |v, _w| v }.or([\"ж\"]).len();
             y as int = c.with(d).then { |v, _w| v }.or([\"ж\"]).len();
             z as int = e.with(f).then { |v, _w| v }.or([\"ж\"]).len();
             print(\"{x} {y} {z}\");",
            "2 1 1\n",
        ),
        (
            "x as ~Box = Box { items = [1, 2] };
             y_from as List<Box> = []; y as ~Box = y_from.first();
             a as int = x?.items.or([3]).len();
             b as int = y?.items.or([3]).len();
             print(\"{a} {b}\");",
            "2 1\n",
        ),
        (
            "x as ~string = \"abc\";
             y_from as List<string> = []; y as ~string =
             y_from.first();
             a as int = x.when { |v| v.len() > 0 }.or(\"{1}b\").len();
             b as int = y.when { |v| v.len() > 0 }.or(\"{1}b\").len();
             print(\"{a} {b}\");",
            "3 2\n",
        ),
        (
            "x as ~Bag = Bag { text = \"abc\" };
             y_from as List<Bag> = []; y as ~Bag = y_from.first();
             a as int = x.when { |v| v.text.len() > 0 }
                 .or(Bag { text = \"b\" }).text.len();
             b as int = y.when { |v| v.text.len() > 0 }
                 .or(Bag { text = \"b\" }).text.len();
             print(\"{a} {b}\");",
            "3 1\n",
        ),
        (
            "x as ~List<string> = [\"а\", \"б\"];
             y_from as List<List<string>> = []; y as ~List<string> =
             y_from.first();
             spare as mut List<string> = [\"в\"];
             a as int = x.when { |v| v.len() > 0 }.or(spare).len();
             b as int = y.when { |v| v.len() > 0 }.or(spare).len();
             spare.push(\"г\");
             print(\"{a} {b} {spare.len()}\");",
            "2 1 2\n",
        ),
        (
            "xs as List<List<int>> = [[1, 2]];
             a as int = xs.at(0).when { |v| v.len() > 0 }
                 .or([3]).len();
             print(\"{a}\");",
            "2\n",
        ),
    ];
    for (body, want) in bodies {
        let case = Case::new(&format!("{shapes} main() {{ {body} }}"));
        let interpreted = case.run("run");
        assert_eq!(
            interpreted.status.code(),
            Some(0),
            "{interpreted:?}"
        );
        assert_eq!(interpreted.stdout, want.as_bytes(), "{body}");
        let native = case.run("jit");
        assert_eq!(native.status.code(), Some(0), "{body}: \
                                                   {native:?}");
        assert_eq!(native.stdout, interpreted.stdout, "{body}");
    }
}

#[test]
fn an_or_over_a_borrowed_step_answer_is_refused_during_check() {
    let case = Case::new(
        "main() {
             xs as List<List<string>> = [[\"а\"]];
             n as int = xs.at(0).when { |v| v.len() > 0 }
                 .or([\"в\"]).len();
             print(\"{n}\");
         }",
    );
    let out = case.run("check");
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let said = String::from_utf8(out.stderr).unwrap();
    assert!(said.contains("E5016"), "{said}");
    assert!(!said.contains("E9005"), "{said}");
}

#[test]
fn a_map_view_can_be_written_after_its_walk() {
    let case = Case::new(
        r#"main() {
               m as mut Map<string, int> = Map();
               m.put("a", 1);
               view as MutRef<Map<string, int>> = m.mut_ref();
               for k in view {
                   print("{k} {view.get(k).or(0)}");
               }
               view.put("b", 2);
               view["c"] = 3;
               print("{view.get("b").or(0)} {view.get("c").or(0)}");
           }"#,
    );
    let expected = b"a 1\n2 3\n";
    for mode in ["run", "jit"] {
        let out = case.run(mode);
        assert!(out.status.success(), "{mode}: {out:?}");
        assert_eq!(out.stdout, expected, "{mode}");
    }
    #[cfg(all(windows, target_env = "msvc"))]
    {
        let built = case.run("build");
        assert!(built.status.success(), "{built:?}");
        let out = Command::new(case.0.join("main.exe"))
            .env("PATH", "")
            .output()
            .unwrap();
        assert!(out.status.success(), "{out:?}");
        assert_eq!(out.stdout, expected);
    }
}

#[test]
fn a_walk_over_any_list_ends_in_machine_code() {
    let walks = Case::new(
        "struct P { a as int; }
         index(xs as Ref<List<~int>>) as int {
             n as mut int = 0;
             for x in xs {
                 if x.or(0) == 3 { return n; }
                 n = n + 1;
             }
             return -1;
         }
         main() {
             nothing as List<int> = [];
             xs as List<~int> = [1, nothing.first(), 3];
             for x in xs { print(\"{x.or(0)}\"); }
             no_words as List<string> = [];
             ss as List<~string> = [\"а\", no_words.first(), \"в\"];
             for s in ss {
                 if s.or(\"\") == \"а\" { continue; }
                 print(\"{s.or(\"-\")}\");
             }
             no_ps as List<P> = [];
             ps as List<~P> = [P { a = 1 }, no_ps.first(), P { a = 3
             }];
             for p in ps {
                 n as int = p.then { |q| q.a }.or(-1);
                 if n == 3 { break; }
                 print(\"{n}\");
             }
             a as ~int = 1;
             e_from as List<int> = []; e as ~int = e_from.first();
             no_layers as List<~int> = [];
             oo as List<~(~int)> = [a, e, no_layers.first()];
             for o in oo {
                 n as int = o.then { |v| v.or(-1) }.or(-2);
                 print(\"{n}\");
             }
             ds as List<decimal> = [1.5d, 2d];
             for d in ds { print(\"{d}\"); }
             ys as List<~int> = [4, nothing.first(), 3];
             v as Ref<List<~int>> = ys.ref();
             for y in v {
                 for z in v { print(\"{y.or(0)}{z.or(0)}\"); }
             }
             print(\"{index(v)}\");
         }",
    );
    let edits = Case::new(
        "main() {
             nothing as List<int> = [];
             xs as mut List<~int> = [1, nothing.first()];
             for x in xs { xs.push(x); }
         }",
    );
    let timed = |case: &Case, command: &str| {
        let mut child = Command::new(env!("CARGO_BIN_EXE_lang"))
            .arg(command)
            .arg(case.0.join("main.lang"))
            .stdout(std::process::Stdio::piped())
            .stderr(std::process::Stdio::piped())
            .spawn()
            .unwrap();
        let limit = std::time::Duration::from_secs(10);
        let started = std::time::Instant::now();
        while child.try_wait().unwrap().is_none() {
            if started.elapsed() > limit {
                child.kill().unwrap();
                child.wait().unwrap();
                panic!("{command}: обход не кончился за {limit:?}");
            }
            std::thread::sleep(std::time::Duration::from_millis(20));
        }
        child.wait_with_output().unwrap()
    };
    let interpreted = timed(&walks, "run");
    assert_eq!(interpreted.status.code(), Some(0), "{interpreted:?}");
    let native = timed(&walks, "jit");
    assert_eq!(native.status.code(), Some(0), "{native:?}");
    assert_eq!(native.stdout, interpreted.stdout);
    let said = String::from_utf8(native.stdout).unwrap();
    let want = concat!(
        "1\n0\n3\n", "-\nв\n", "1\n-1\n", "1\n-1\n-2\n",
        "1.50\n2.00\n",
        "44\n40\n43\n04\n00\n03\n34\n30\n33\n", "2\n",
    );
    assert_eq!(said, want);
    let trap = |out: &Output| {
        String::from_utf8_lossy(&out.stderr)
            .lines()
            .filter(|l| l.contains("runtime trap"))
            .map(str::to_string)
            .collect::<Vec<_>>()
    };
    let interpreted = timed(&edits, "run");
    let native = timed(&edits, "jit");
    assert_eq!(native.status.code(), interpreted.status.code());
    let said = trap(&native);
    assert_eq!(said.len(), 1, "{native:?}");
    assert!(said[0].contains("[R1010]"), "{said:?}");
    assert_eq!(said, trap(&interpreted));
}

#[test]
fn an_enum_of_65_537_variants_goes_through_in_linear_time() {
    let names: Vec<String> =
        (0..65_537).map(|n| format!("V{n},")).collect();
    let case = Case::new(&format!(
        "enum Big {{
             {}
         }}
         main() {{
             last as Big = Big::V65536;
             print(\"{{last}} {{last == Big::V0}}\");
         }}",
        names.join("\n")
    ));
    for command in ["run", "jit"] {
        let started = std::time::Instant::now();
        let out = case.run(command);
        let spent = started.elapsed();
        assert_eq!(out.status.code(), Some(0), "{command}: {out:?}");
        let said = String::from_utf8(out.stdout).unwrap();
        assert_eq!(said, "Big::V65536 false\n", "{command}");
        let limit = std::time::Duration::from_secs(30);
        assert!(spent < limit, "{command}: {spent:?}");
    }
}

#[test]
fn a_record_with_a_place_keeps_its_slot() {
    let case = Case::new(
        "struct P { x as mut int; }
         main() {
             p as mut P = P { x = 1 };
             p.x = 2;
             print(p.x);
         }",
    );
    let interpreted = case.run("run");
    assert_eq!(interpreted.status.code(), Some(0));
    assert_eq!(interpreted.stdout, b"2\n");
    let native = case.run("jit");
    assert_eq!(native.status.code(), Some(0), "{native:?}");
    assert_eq!(native.stdout, b"2\n");
    let module = String::from_utf8(case.run("llvm").stdout).unwrap();
    assert!(module.contains("alloca"), "{module}");
}

#[test]
fn a_local_name_without_an_address_lives_in_ssa() {
    let case = Case::new(
        "main() {
             x as mut int = 40;
             x = x + 2;
             print(x);
         }",
    );
    let interpreted = case.run("run");
    assert_eq!(interpreted.status.code(), Some(0));
    let native = case.run("jit");
    assert_eq!(native.status.code(), Some(0), "{native:?}");
    assert_eq!(native.stdout, b"42\n");
    let module = String::from_utf8(case.run("llvm").stdout).unwrap();
    assert!(!module.contains("alloca i64"), "{module}");
}

#[test]
fn a_name_changed_in_two_branches_gets_a_phi() {
    let case = Case::new(
        "choose(x as mut int, flag as bool) as int {
             if flag { x = x + 1; } else { x = x + 2; }
             return x;
         }
         main() {
             print(choose(40, true));
             print(choose(40, false));
         }",
    );
    let interpreted = case.run("run");
    assert_eq!(interpreted.status.code(), Some(0));
    let native = case.run("jit");
    assert_eq!(native.status.code(), Some(0), "{native:?}");
    assert_eq!(native.stdout, b"41\n42\n");
    let module = String::from_utf8(case.run("llvm").stdout).unwrap();
    assert!(module.contains("phi i64"), "{module}");
    assert!(!module.contains("alloca i64"), "{module}");
}

#[test]
fn a_loop_carries_ssa_values_over_its_back_edge() {
    let case = Case::new(
        "sum_to(n as int) as int {
             total as mut int = 0;
             i as mut int = 0;
             while i < n {
                 total = total + i;
                 i = i + 1;
             }
             return total;
         }
         main() { print(sum_to(4)); }",
    );
    let interpreted = case.run("run");
    assert_eq!(interpreted.status.code(), Some(0));
    let native = case.run("jit");
    assert_eq!(native.status.code(), Some(0), "{native:?}");
    assert_eq!(native.stdout, b"6\n");
    let module = String::from_utf8(case.run("llvm").stdout).unwrap();
    assert!(module.contains("phi i64"), "{module}");
    assert!(!module.contains("alloca i64"), "{module}");
}

fn both_answer(source: &str, expected: &str) {
    let case = Case::new(source);
    for command in ["run", "jit"] {
        let out = case.run(command);
        assert_eq!(out.status.code(), Some(0), "{command}: {out:?}");
        let said = String::from_utf8(out.stdout).unwrap();
        assert_eq!(said, expected, "{command}");
    }
}

fn checked_and_both_answer(source: &str, expected: &str) {
    let case = Case::new(source);
    let checked = case.run("check");
    assert_eq!(checked.status.code(), Some(0), "{:?}", checked);
    for command in ["run", "jit"] {
        let out = case.run(command);
        assert_eq!(out.status.code(), Some(0), "{command}: {out:?}");
        let said = String::from_utf8(out.stdout).unwrap();
        assert_eq!(said, expected, "{command}");
    }
}

#[test]
fn a_borrowed_step_answer_keeps_its_owner_alive() {
    let cases = [
        (
            r#"main() {
                   xs as List<string> = ["alpha", "beta"];
                   view as Ref<List<string>> = xs.ref();
                   s as string = view.at(0).then { |r| r.copy() }
                       .or("none");
                   print(s);
               }"#,
            "alpha\n",
        ),
        (
            r#"use std::text;
               main() {
                   parts as List<string> =
                       text::split(",alpha,,beta,", ",");
                   view as Ref<List<string>> = parts.ref();
                   s as string = view.at(1).then { |r| r.copy() }
                       .or("none");
                   print(s);
               }"#,
            "alpha\n",
        ),
        (
            r#"main() {
                   xs as List<string> = ["alpha", "beta"];
                   view as Ref<List<string>> = xs.ref();
                   s as string = view.at(5).then { |r| r.copy() }
                       .or("none");
                   print(s);
               }"#,
            "none\n",
        ),
        (
            r#"main() {
                   xs as List<string> = ["alpha", "beta"];
                   view as Ref<List<string>> = xs.ref();
                   s as string = view.last().then { |r| r.copy() }
                       .or("none");
                   print(s);
               }"#,
            "beta\n",
        ),
        (
            r#"main() {
                   xs as List<string> = ["alpha", "beta"];
                   view as Ref<List<string>> = xs.ref();
                   n as int = view.at(0).then { |r| r.len() }.or(-1);
                   print("{n}");
               }"#,
            "5\n",
        ),
        (
            r#"main() {
                   xs as mut List<string> = ["alpha", "beta"];
                   ml as MutRef<List<string>> = xs.mut_ref();
                   s as string = ml.at(0).then { |r| r.copy() }
                       .or("none");
                   print(s);
               }"#,
            "alpha\n",
        ),
        (
            r#"main() {
                   m as mut Map<string, string> = Map();
                   m.put("k", "value");
                   view as Ref<Map<string, string>> = m.ref();
                   s as string = view.get("k").then { |r| r.copy() }
                       .or("none");
                   print(s);
               }"#,
            "value\n",
        ),
        (
            r#"main() {
                   m as mut Map<string, string> = Map();
                   m.put("k", "value");
                   view as Ref<Map<string, string>> = m.ref();
                   s as string = view.get("miss").then { |r| r.copy() }
                       .or("none");
                   print(s);
               }"#,
            "none\n",
        ),
    ];
    for (source, expected) in cases {
        checked_and_both_answer(source, expected);
    }
}

#[test]
fn a_view_is_equal_when_it_views_the_same_slots() {
    checked_and_both_answer(
        r#"main() {
               arena(bytes(16), "t") { |a|
                   one as Span<int> = a.alloc(1);
                   same as Span<int> = one;
                   other as Span<int> = a.alloc(2);
                   print("{one == same} {one == other} {one != other}");
               };
           }"#,
        "true false true\n",
    );
    checked_and_both_answer(
        r#"main() {
               arena(bytes(32), "t") { |a|
                   one as MutSpan<int> = a.alloc_zeroed(2);
                   same as MutSpan<int> = one;
                   other as MutSpan<int> = a.alloc_zeroed(2);
                   print("{one == same} {one == other} {one != other}");
               };
           }"#,
        "true false true\n",
    );
    checked_and_both_answer(
        r#"main() {
               arena(bytes(16), "t") { |a|
                   one as Span<u8> = a.alloc(7);
                   same as Span<u8> = one;
                   print("{one == same} {one != same}");
               };
           }"#,
        "true false\n",
    );
}

#[test]
#[cfg(all(windows, target_env = "msvc"))]
fn a_built_program_agrees_on_steps_and_views() {
    let cases = [
        (
            r#"use std::text;
               main() {
                   parts as List<string> =
                       text::split(",alpha,,beta,", ",");
                   view as Ref<List<string>> = parts.ref();
                   s as string = view.at(1).then { |r| r.copy() }
                       .or("none");
                   print(s);
               }"#,
            "alpha\n",
        ),
        (
            r#"main() {
                   arena(bytes(32), "t") { |a|
                       one as MutSpan<int> = a.alloc_zeroed(2);
                       same as MutSpan<int> = one;
                       other as MutSpan<int> = a.alloc_zeroed(2);
                       print("{one == same} {one == other}");
                   };
               }"#,
            "true false\n",
        ),
    ];
    for (source, expected) in cases {
        let case = Case::new(source);
        let run = case.run("run");
        assert_eq!(run.status.code(), Some(0), "{run:?}");
        let said = String::from_utf8(run.stdout).unwrap();
        assert_eq!(said, expected);
        let built = case.run("build");
        assert_eq!(built.status.code(), Some(0), "{built:?}");
        let ran = Command::new(case.0.join("main.exe"))
            .current_dir(&case.0)
            .env("PATH", "")
            .output()
            .unwrap();
        assert_eq!(ran.status.code(), Some(0), "{ran:?}");
        let text = String::from_utf8(ran.stdout).unwrap();
        assert_eq!(text, expected);
        assert_eq!(text, said);
    }
}

#[test]
fn quoted_text_reparses_and_prints_the_same_bytes() {
    let literal = r#""a'\"\\\n\t\r\0\{ж\}😀\\n ""#;
    let raw = "a'\"\\\n\t\r\0{ж}😀\\n ";
    let source = format!(
        "main() {{ xs as List<string> = [{literal}, \"\"]; \
         print(xs); print(\"{{xs}}\"); \
         saved as string = \"<{{xs}}>\"; print(saved); \
         print(xs[0]); }}"
    );
    let list = format!("[{literal}, \"\"]");
    both_answer(
        &source,
        &format!("{list}\n{list}\n<{list}>\n{raw}\n"),
    );

    let case = Case::new(&source);
    let report = case.run("run");
    let output = String::from_utf8(report.stdout).unwrap();
    let shown = output.lines().next().unwrap();
    let again = format!(
        "main() {{ xs as List<string> = {shown}; print(xs[0]); }}"
    );
    both_answer(&again, &format!("{raw}\n"));

    let chars = r#"['\"', '\'', '\\', '\n', '\t', '\r', '\0', '\{', '\}', 'ю', '😀']"#;
    let show = format!(
        "main() {{ cs as List<char> = {chars}; print(cs); \
         print(cs[6]); }}"
    );
    both_answer(&show, &format!("{chars}\n\0\n"));
}

#[test]
fn quoted_chunks_preserve_unicode_and_escape_boundaries() {
    for n in 247..=253 {
        let leaf =
            format!("{}😀\\nж{}", "a".repeat(n), r"\0".repeat(260));
        let case = format!(
            "main() {{ s as string = \"{leaf}\"; \
             xs as List<string> = [\"{{s}}\"]; \
             print(xs); copy as string = \"{{xs}} {{xs}}\"; \
             print(copy); }}"
        );
        let list = format!("[\"{leaf}\"]");
        both_answer(&case, &format!("{list}\n{list} {list}\n"));
    }
}

#[test]
fn quotes_follow_the_type_of_fields_and_map_entries() {
    both_answer(
        r#"struct S { s as string; n as int; c as char; }
           entity E { v as string; }
           enum V { One(s as string), End }
           main() {
               s as S = S { s = "1", n = 1, c = '1' };
               print(s);
               e as E = E { v = "x" }; print(e);
               v as V = V::One { s = "x" }; print(v);
               m as mut Map<char, string> = Map();
               print(m); m.put('!', "x"); print(m);
               print(m['!']);
               xs as List<List<string>> = [["a, b"], ["a", "b"]];
               print(xs);
           }"#,
        "S { s = \"1\", n = 1, c = '1' }\nE { v = \"x\" }\n\
         V::One { s = \"x\" }\nMap {}\nMap { '!' = \"x\" }\nx\n\
         [[\"a, b\"], [\"a\", \"b\"]]\n",
    );
}

#[test]
fn absent_fields_are_checked_before_display() {
    let cases = [
        ("", "x as ~string = \"s\";"),
        ("", "x as List<~string> = [];"),
        ("", "x as Map<string, ~string> = Map();"),
        ("struct S { p as ~string; }", "x as S = S { p = \"s\" };"),
        ("entity E { p as ~string; }", "x as E = E { p = \"s\" };"),
        ("enum V { A, B(p as ~string) }", "x as V = V::A;"),
        ("struct S { p as ~(~string); }", "x as S = S { p~ };"),
        ("entity Node { next as ~Node; }",
         "x as Node = Node { next~ };"),
    ];
    for (decl, bind) in cases {
        for show in ["print(x);", "print(\"{x}\");"] {
            let source = format!("{decl} main() {{ {bind} {show} }}");
            let out = Case::new(&source).run("check");
            assert!(!out.status.success(), "{source}");
            let err = String::from_utf8(out.stderr).unwrap();
            assert!(err.contains("error[E4006]"), "{source}\n{err}");
        }
    }

    both_answer(
        r#"main() {
            a as ~char = 'x'; b as ~char = 'y';
            xs as List<~char> = [a, b];
            print(xs.found());
            ys as ~List<char> = xs.all();
            print(ys.or_else { [] });
        }"#,
        "['x', 'y']\n['x', 'y']\n",
    );
}

#[test]
fn optional_constant_fields_keep_the_cause_and_quote_the_payload() {
    let case = Case::new(
        r#"struct Note { text as ~string; }
           const A as Note = Note { text = "a\nb" };
           const B as Note = Note { text~ };
           main() {}"#,
    );
    let out = case.run("const");
    assert!(out.status.success(), "{out:?}");
    let text = String::from_utf8(out.stdout).unwrap();
    assert!(text.contains(r#"Note { text = "a\nb" }"#), "{text}");
    assert!(text.contains("text = empty (R1021 FieldUnset"), "{text}");
    assert!(text.contains("main.lang:3"), "{text}");
}

#[test]
fn quoted_composites_respect_the_no_alloc_contract() {
    both_answer(
        r#"show_it(xs as List<string>) (no_alloc) {
               print(xs);
               print("{xs}");
           }
           main() {
               xs as List<string> = ["a, b", "c"];
               show_it(xs);
           }"#,
        "[\"a, b\", \"c\"]\n[\"a, b\", \"c\"]\n",
    );
    let case = Case::new(
        r#"show_it(xs as List<string>) as string (no_alloc) {
               return "{xs}";
           }
           main() {}"#,
    );
    let out = case.run("check");
    assert!(!out.status.success(), "{out:?}");
    let err = String::from_utf8(out.stderr).unwrap();
    assert!(err.contains("error[E6002]"), "{err}");
}

const COPIED_ENUMS: &str = "enum I { X(v as int), Y }
    enum O { P(i as I, w as bool), R }
    enum Q { H(m as ~I), N }
    struct S { o as O; k as mut int; }
    ";

#[test]
fn a_variant_copies_by_word_in_machine_code() {
    both_answer(
        &format!(
            "{COPIED_ENUMS}
            main() {{
                a as O = O::P {{ i = I::X {{ v = 7 }}, w = true }};
                b as O = a.copy();
                c as I = I::Y;
                d as I = c.copy();
                print(\"{{b}} {{d}} {{a}}\");
                e as mut O = a.copy();
                e = O::R;
                print(\"{{e}} {{a}}\");
            }}"
        ),
        "O::P { i = I::X { v = 7 }, w = true } I::Y \
         O::P { i = I::X { v = 7 }, w = true }\n\
         O::R O::P { i = I::X { v = 7 }, w = true }\n",
    );
}

#[test]
fn a_maybe_over_a_variant_copies_in_machine_code() {
    both_answer(
        &format!(
            "{COPIED_ENUMS}
            main() {{
                a as ~I = I::X {{ v = 1 }};
                b as ~I = a.copy();
                n_from as List<I> = []; n as ~I = n_from.first();
                c as ~I = n.copy();
                print(\"{{b.or(I::Y)}} {{c.or(I::Y)}}\");
                q as Q = Q::H {{ m = I::X {{ v = 3 }} }};
                r as Q = q.copy();
                print(match r {{
                    Q::H(m) => m.or(I::Y) == I::X {{ v = 3 }},
                    Q::N => false,
                }});
            }}"
        ),
        "I::X { v = 1 } I::Y\ntrue\n",
    );
}

#[test]
fn a_record_and_a_list_of_variants_copy_in_machine_code() {
    both_answer(
        &format!(
            "{COPIED_ENUMS}
            main() {{
                s as mut S = S {{ o = O::R, k = 1 }};
                t as S = s.copy();
                s.k = 2;
                f as O = s.o.copy();
                print(\"{{t}} {{f}} {{s.k}}\");
                xs as List<I> = [I::X {{ v = 1 }}, I::Y];
                ys as mut List<I> = xs.copy();
                ys.push(xs[0].copy());
                print(\"{{xs}} {{ys}}\");
                no_is as List<I> = [];
                ms as List<~I> = [I::Y, no_is.first()];
                ns as List<~I> = ms.copy();
                print(ns.len());
            }}"
        ),
        "S { o = O::R, k = 1 } O::R 2\n\
         [I::X { v = 1 }, I::Y] [I::X { v = 1 }, I::Y, I::X { v = 1 }]\n\
         2\n",
    );
}

#[test]
fn a_copy_through_a_mut_ref_reads_the_place() {
    both_answer(
        &format!(
            "{COPIED_ENUMS}
            main() {{
                a as mut I = I::X {{ v = 1 }};
                ra as MutRef<I> = a.mut_ref();
                b as I = ra.copy();
                m as mut ~I = I::Y;
                rm as MutRef<~I> = m.mut_ref();
                n as ~I = rm.copy();
                s as mut S = S {{ o = O::R, k = 1 }};
                rs as MutRef<S> = s.mut_ref();
                t as S = rs.copy();
                w as mut string = \"{{1}}a\";
                rw as MutRef<string> = w.mut_ref();
                x as string = rw.copy();
                o as mut ~string = \"{{2}}b\";
                ro as MutRef<~string> = o.mut_ref();
                p as ~string = ro.copy();
                print(\"{{b}} {{n.or(a)}} {{t}} {{x}} {{p.or(w)}}\");
            }}"
        ),
        "I::X { v = 1 } I::Y S { o = O::R, k = 1 } 1a 2b\n",
    );
}

#[test]
fn a_variant_with_memory_of_its_own_stays_refused_by_the_check() {
    let case = Case::new(
        "enum T { W(s as string), N }
         main() {
             a as T = T::N;
             b as T = a.copy();
             print(\"{b}\");
         }",
    );
    for command in ["run", "jit"] {
        let out = case.run(command);
        assert_eq!(out.status.code(), Some(1), "{command}");
        let said = String::from_utf8(out.stderr).unwrap();
        assert!(said.contains("E5016"), "{command}: {said}");
    }
}

#[test]
fn a_join_frees_the_parts_computed_for_it() {
    both_answer(
        "name(n as int) as string {
             return \"n{n}\";
         }
         struct P { x as int; y as string; }
         main() {
             a as string = \"{name(1)} {name(2)}\";
             print(a);
             p as P = P { x = 1, y = name(3) };
             b as string = \"{p}\";
             print(b);
         }",
        "n1 n2\nP { x = 1, y = \"n3\" }\n",
    );
}

#[cfg(all(windows, target_env = "msvc"))]
fn listed(case: &Case) -> Vec<String> {
    let mut names: Vec<String> = fs::read_dir(&case.0)
        .unwrap()
        .map(|e| e.unwrap().file_name().into_string().unwrap())
        .collect();
    names.sort();
    names
}

#[test]
#[cfg(all(windows, target_env = "msvc"))]
fn the_build_command_writes_a_program_that_runs_alone() {
    let case = Case::new("main() { print(\"готово\"); }");
    fs::write(case.0.join("main.o"), "мой").unwrap();
    let built = case.run("build");
    assert_eq!(built.status.code(), Some(0), "{built:?}");
    let told = String::from_utf8(built.stdout).unwrap();
    assert!(told.starts_with("written "), "{told}");
    assert!(told.trim_end().ends_with("main.exe"), "{told}");
    assert_eq!(listed(&case), ["main.exe", "main.lang", "main.o"]);
    let mine = fs::read_to_string(case.0.join("main.o")).unwrap();
    assert_eq!(mine, "мой");
    let ran = Command::new(case.0.join("main.exe"))
        .env("PATH", "")
        .output()
        .unwrap();
    assert_eq!(String::from_utf8(ran.stdout).unwrap(), "готово\n");
}

#[test]
#[cfg(all(windows, target_env = "msvc"))]
fn a_linker_refusal_carries_what_the_linker_said() {
    let case = Case::new("main() { print(\"готово\"); }");
    fs::create_dir(case.0.join("main.exe")).unwrap();
    let built = case.run("build");
    assert_eq!(built.status.code(), Some(1), "{built:?}");
    let text = String::from_utf8(built.stderr).unwrap();
    assert!(text.contains("error[E0006]"), "{text}");
    assert!(text.contains("LNK"), "{text}");
    assert_eq!(listed(&case), ["main.exe", "main.lang"]);
}

#[test]
#[cfg(not(all(windows, target_env = "msvc")))]
fn the_build_command_refuses_on_a_target_it_does_not_link_for() {
    let case = Case::new("main() { print(\"готово\"); }");
    let built = case.run("build");
    assert_eq!(built.status.code(), Some(1), "{built:?}");
    let text = String::from_utf8(built.stderr).unwrap();
    assert!(text.contains("error[E0006]"), "{text}");
    assert!(text.contains("lang jit"), "{text}");
    assert!(!case.0.join("main.exe").exists());
    let left = fs::read_dir(&case.0).unwrap().count();
    assert_eq!(left, 1, "временный объектный файл остался");
}

#[test]
fn the_build_command_refuses_a_form_as_the_object_command_does() {
    for source in [
        "f() { print(\"нет точки входа\"); }",
        "struct Box { n as int;
                      len() as int { return state.n; } }
         main() {
             b as Box = Box { n = 1 };
             print(b.len());
         }",
    ] {
        let case = Case::new(source);
        let object = case.run("object");
        let built = case.run("build");
        assert_eq!(built.status.code(), Some(1), "{built:?}");
        assert_eq!(built.stderr, object.stderr, "{built:?}");
        let left = fs::read_dir(&case.0).unwrap().count();
        assert_eq!(left, 1, "рядом с исходником что-то осталось");
    }
}

#[test]
fn numbers_change_their_kind_by_a_method() {
    both_answer(
        "main() {
             x as i32 = 100;
             y as i64 = x.to_i64();
             b as byte = 200;
             n as int = b.to_i64();
             s as ~i8 = n.to_i8();
             k as ~u8 = n.to_u8();
             f as f64 = n.to_f64();
             d as decimal = n.to_decimal();
             m as f64 = -2.7;
             g as ~i64 = m.to_i64();
             u as ~u8 = m.to_u8();
             c as decimal = 2.75d;
             q as ~i32 = c.to_i32();
             w as f64 = c.to_f64();
             print(\"{y} {n} {s.or(-1)} {k.or(0)} {f} {d}\");
             print(\"{g.or(0)} {u.or(9)} {q.or(0)} {w}\");
         }",
        "100 200 -1 200 200 200.00\n-2 9 2 2.75\n",
    );
}

#[test]
fn a_fraction_does_not_become_a_decimal() {
    let result = Case::new(
        "main() {
             x as f64 = 0.1;
             d as decimal = x.to_decimal();
             print(\"{d}\");
         }",
    )
    .run("check");
    assert_eq!(result.status.code(), Some(1), "{:?}", result);
    let text = String::from_utf8(result.stderr).unwrap();
    assert!(text.contains("error[E4012]"), "{text}");
    assert!(text.contains("does not turn into a decimal"), "{text}");
}

#[test]
fn a_part_of_a_temporary_record_is_freed_in_machine_code() {
    let makers = "struct P {\n    x as mut int;\n    y as string;\n}\n\
        mk() as P {\n    n as int = 2;\n    return P { x = 1, \
        y = \"{n}b\" };\n}\n";
    both_answer(
        &format!("{makers}main() {{\n    print(\"{{mk().y}}\");\n}}"),
        "2b\n",
    );
    both_answer(
        &format!(
            "{makers}main() {{\n    n as int = mk().x;\n    \
             print(\"{{n}}\");\n}}"
        ),
        "1\n",
    );
    both_answer(
        &format!(
            "{makers}main() {{\n    s as string = mk().y;\n    \
             print(s);\n}}"
        ),
        "2b\n",
    );
    let lists = "mk() as List<string> {\n    n as int = 2;\n    \
        return [\"{n}b\", \"{n}c\"];\n}\n";
    both_answer(
        &format!("{lists}main() {{\n    print(\"{{mk()[0]}}\");\n}}"),
        "2b\n",
    );
    both_answer(
        &format!(
            "{lists}main() {{\n    s as string = mk()[0];\n    \
             print(s);\n}}"
        ),
        "2b\n",
    );
}

#[test]
fn a_map_question_frees_its_temporary_in_machine_code() {
    let map = "m as mut Map<string, int> = Map();\n    \
        m.put(\"k\", 1);\n";
    both_answer(
        &format!(
            "main() {{\n    {map}    \
             f as int = m.get(\"{{1}}a\").or(0);\n    \
             print(\"{{f}}\");\n}}"
        ),
        "0\n",
    );
    both_answer(
        &format!(
            "main() {{\n    m as mut Map<string, int> = Map();\n    \
             m.put(\"{{1}}a\", 1);\n    f as int = \
             m[\"{{1}}a\"];\n    print(\"{{f}}\");\n}}"
        ),
        "1\n",
    );
    both_answer(
        &format!(
            "main() {{\n    {map}    \
             if \"{{1}}k\" within m {{\n        \
             print(\"yes\");\n    }}\n    print(\"end\");\n}}"
        ),
        "end\n",
    );
    let mkl = "mkl() as List<int> {\n    return [1, 2];\n}\n";
    both_answer(
        &format!(
            "{mkl}main() {{\n    e as bool = mkl().is_empty();\n    \
             print(\"{{e}}\");\n}}"
        ),
        "false\n",
    );
    let mkm = "mkm() as Map<string, int> {\n    m as mut \
        Map<string, int> = Map();\n    \
        m.put(\"{1}k\", 7);\n    return m;\n}\n";
    both_answer(
        &format!(
            "{mkm}main() {{\n    f as ~int = \
             mkm().get(\"{{1}}k\");\n    n as int = f.or(0);\n    \
             print(\"{{n}}\");\n}}"
        ),
        "7\n",
    );
}

#[test]
fn a_name_lives_while_any_of_its_reads_is_used() {
    both_answer(
        "main() {\n    g as List<int> = [7, 8];\n    \
         print(\"{g} {g.len()}\");\n}",
        "[7, 8] 2\n",
    );
    let os = "os() as ~string {\n    return \"{1}a\";\n}\n";
    both_answer(
        &format!(
            "{os}main() {{\n    x as ~string = os();\n    \
             print(x.or(\"no\"));\n}}"
        ),
        "1a\n",
    );
}

#[test]
fn or_over_a_part_of_a_temporary_owns_it_in_machine_code() {
    let list = "mk() as List<~string> {\n    n as int = 2;\n    \
        nothing as List<string> = [];\n    \
        return [\"{n}a\", nothing.first()];\n}\n";
    both_answer(
        &format!(
            "{list}main() {{\n    print(mk()[0].or(\"no\"));\n}}"
        ),
        "2a\n",
    );
    let rec = "struct P {\n    o as ~string;\n    t as string;\n}\n\
        mk() as P {\n    n as int = 2;\n    return P { o = \"{n}o\", \
        t = \"{n}t\" };\n}\n";
    both_answer(
        &format!(
            "{rec}main() {{\n    print(mk().o.or(\"no\"));\n}}"
        ),
        "2o\n",
    );
}

#[test]
fn a_found_value_of_a_temporary_map_is_taken_in_machine_code() {
    let strings = "mkm() as Map<int, string> {\n    m as mut \
        Map<int, string> = Map();\n    m.put(1, \"{1}a\");\n    \
        return m;\n}\n";
    let lists = "mkml() as Map<int, List<string>> {\n    m as mut \
        Map<int, List<string>> = Map();\n    m.put(1, [\"{1}a\", \
        \"b\"]);\n    return m;\n}\n";
    let ints = "mkmi() as Map<int, int> {\n    m as mut \
        Map<int, int> = Map();\n    m.put(1, 9);\n    \
        return m;\n}\n";
    both_answer(
        &format!(
            "{strings}{lists}{ints}main() {{
    print(mkm()[1]);
    print(\"{{mkm()[1]}}\");
    n as int = mkm()[1].len();
    print(\"{{n}}\");
    print(\"{{mkml()[1].len()}}\");
    print(\"{{mkmi().get(1).or(0)}}\");
}}"
        ),
        "1a\n1a\n2\n2\n9\n",
    );
}

#[test]
fn map_keys_compare_by_content_in_machine_code() {
    let k_struct = "struct K {\n    a as int;\n    d as decimal;\n}\n";
    let src = format!(
        "{k_struct}main() {{
    m as mut Map<decimal, int> = Map();
    m.put(1.50d, 1);
    print(\"{{m.get(1.5d).or(0)}}\");
    l as mut Map<List<int>, int> = Map();
    l.put([1, 2], 3);
    print(\"{{l.get([1, 2]).or(0)}}\");
    o as mut Map<~int, int> = Map();
    nothing as List<int> = [];
    o.put(nothing.first(), 4);
    print(\"{{o.get(nothing.first()).or(0)}}\");
    r as mut Map<K, int> = Map();
    r.put(K {{ a = 1, d = 2.0d }}, 5);
    k as K = K {{ a = 1, d = 2.00d }};
    print(\"{{r.get(k).or(0)}}\");
    s as mut Map<List<string>, int> = Map();
    s.put([\"{{1}}a\"], 6);
    print(\"{{s.get([\"{{1}}a\"]).or(0)}}\");
}}"
    );
    both_answer(&src, "1\n3\n4\n5\n6\n");
}

#[test]
fn the_help_and_the_explanation_name_the_build_command() {
    let lang = env!("CARGO_BIN_EXE_lang");
    let help = Command::new(lang).arg("--help").output().unwrap();
    let help = String::from_utf8(help.stdout).unwrap();
    for cmd in ["object", "build"] {
        let named = help
            .lines()
            .any(|l| l.trim_start().starts_with(cmd));
        assert!(named, "{help}");
    }
    let why =
        Command::new(lang).args(["--explain", "E0006"]).output();
    let why = String::from_utf8(why.unwrap().stdout).unwrap();
    let why = why.split_whitespace().collect::<Vec<_>>().join(" ");
    for said in ["Visual Studio", "Windows SDK", "`lang jit`"] {
        assert!(why.contains(said), "{why}");
    }
    assert!(why.contains("`lang object`"), "{why}");
}

#[test]
fn cost_shows_search_walk_forms() {
    let case = Case::new(
        "main() {
             xs as List<int> = [1, 4, 9];
             rows as List<List<int>> = [[1, 2], [3, 10]];
             a as ~int = xs.find[v](v > 3);
             b as bool = xs.any(10..);
             c as int = xs.count[v](v % 2 == 1);
             d as ~List<int> = rows.find[r](r.any(10..));
             print(\"{a.or(-1)} {b} {c} {d.or([]).len()}\");
         }",
    );
    let result = case.run("cost");
    assert!(result.status.success(), "{result:?}");
    let text = String::from_utf8(result.stdout).unwrap();
    assert!(
        text.contains("search find; walk: up to first match (0..n)"),
        "{text}"
    );
    assert!(
        text.contains("search any; walk: up to first match (0..n)"),
        "{text}"
    );
    assert!(
        text.contains("search count; walk: all elements (n)"),
        "{text}"
    );
}

#[test]
fn undeclared_search_rule_name_suggests_slot() {
    let case = Case::new(
        "main() {
             xs as List<int> = [1, 4];
             a as ~int = xs.find(v);
             print(\"{a.or(-1)}\");
         }",
    );
    let result = case.run("check");
    assert!(!result.status.success(), "{result:?}");
    let err = String::from_utf8(result.stderr).unwrap();
    assert!(err.contains("E3001"), "{err}");
    assert!(err.contains("find[v](...)"), "{err}");
}

#[test]
fn search_predicates_run_and_jit_agree() {
    let src = "
        is_even(n as int) as bool { return n % 2 == 0; }
        has_big(r as Ref<List<int>>) as bool { return r.any(10..); }
        long_word(s as Ref<string>) as bool { return s.len() > 3; }
        struct Pair { x as int; y as int; }
        wide_pair(p as Ref<Pair>) as bool { return p.x + p.y > 5; }
        main() {
            xs as List<int> = [1, 4, 9, 12];
            rows as List<List<int>> = [[1, 2], [3, 10], [20]];
            words as List<string> = [\"hi\", \"{1}teas\"];
            ps as List<Pair> = [Pair { x = 1, y = 2 }, Pair { x = 3, y
            = 4 }];
            print(\"{xs.find(is_even).or(-1)}\");
            print(\"{xs.any(is_even)} {xs.count(is_even)}\");
            print(\"{rows.any(has_big)} {rows.count(has_big)}\");
            found as ~List<int> = rows.find(has_big);
            print(\"{found.or([]).len()}\");
            w as ~string = words.find(long_word);
            print(\"{w.or(\"no\")}\");
            z as Pair = Pair { x = 0, y = 0 };
            px as int = ps.find(wide_pair).or(z).x;
            print(\"{px}\");
        }
    ";
    both_answer(src, "4\ntrue 2\ntrue 2\n2\n1teas\n3\n");
}

#[test]
fn search_predicate_ownership_and_signature_are_checked() {
    let owned = Case::new(
        "take_row(r as List<int>) as bool { return r.len() > 0; }
         main() {
             rows as List<List<int>> = [[1], [2]];
             a as bool = rows.any(take_row);
             print(\"{a}\");
         }",
    )
    .run("check");
    assert!(!owned.status.success(), "{owned:?}");
    let err = String::from_utf8(owned.stderr).unwrap();
    assert!(err.contains("E4042"), "{err}");
    assert!(err.contains("Ref<List<i64>>"), "{err}");

    let wrong = Case::new(
        "bad(x as int) as int { return x + 1; }
         main() {
             xs as List<int> = [1, 2];
             a as bool = xs.any(bad);
             print(\"{a}\");
         }",
    )
    .run("check");
    assert!(!wrong.status.success(), "{wrong:?}");
    let err = String::from_utf8(wrong.stderr).unwrap();
    assert!(err.contains("E4042"), "{err}");
}

#[test]
fn search_predicate_respects_pure_and_lint_used() {
    let impure = Case::new(
        "noisy(n as int) as bool { print(\"{n}\"); return n > 0; }
         f(xs as Ref<List<int>>) as bool (pure) { return
         xs.any(noisy); }
         main() { xs as List<int> = [1]; print(\"{f(xs.ref())}\"); }",
    )
    .run("check");
    assert!(!impure.status.success(), "{impure:?}");
    let err = String::from_utf8(impure.stderr).unwrap();
    assert!(err.contains("noisy"), "{err}");

    let used = Case::new(
        "is_pos(n as int) as bool { return n > 0; }
         main() { xs as List<int> = [1]; print(\"{xs.any(is_pos)}\");
         }",
    )
    .run("check");
    assert!(used.status.success(), "{used:?}");
    let out = String::from_utf8(used.stderr).unwrap();
    assert!(!out.contains("W1003"), "{out}");
}

#[test]
fn search_data_patterns_run_and_jit_agree() {
    let src = "
        struct Rect { width as int; height as int; }
        struct Person {
            id as int;
            name as string;
            age as int;
            exp as int;
            active as bool;
        }
        enum Shape {
            Dot,
            Circle(r as int),
            Box(frame as Rect),
        }
        classify(n as int) as string {
            return match n {
                0 => \"zero\",
                1..10 => \"small\",
                10.. => \"big\",
                _ => \"neg\",
            };
        }
        make_people() as List<Person> {
            return [
                Person { id = 1, name = \"Bo\", age = 16, exp = 1,
                active = true },
                Person { id = 2, name = \"Ann\", age = 25, exp = 5,
                active = false },
                Person { id = 3, name = \"Boris\", age = 30, exp = 15,
                active = true },
            ];
        }
        main() {
            people as List<Person> = make_people();
            fallback as Person = Person {
                id = 0, name = \"\", age = 0, exp = 0, active = false
            };
            n_adult as int = people.count(Person { age = 18.., .. });
            print(\"{n_adult}\");
            adult_named as bool = people.any[Person { name, age, ..
            }](name.len() > 3 && age >= 18);
            print(\"{adult_named}\");
            target_id as int = 2;
            by_id as ~Person = make_people().find(Person { id =
            target_id, .. });
            print(\"{by_id.or(fallback).age}\");
            senior as ~Person = make_people().find[Person { active =
            true, age, exp, .. }](age + exp > 40);
            print(\"{senior.or(fallback).name}\");
            adult as ~Person = people.find(Person { age = 18.., active
            = true, .. });
            print(\"{adult.or(fallback).id}\");

            shapes as List<Shape> = [
                Shape::Dot,
                Shape::Circle { r = 5 },
                Shape::Circle { r = 14 },
                Shape::Box { frame = Rect { width = 6, height = 4 } },
            ];
            expected_r as int = 5;
            has_r as bool = shapes.any(Shape::Circle(expected_r));
            has_range as bool = shapes.any(Shape::Circle(10..20));
            big_box as bool = shapes.any[Shape::Box(Rect { width,
            height = 3.., .. })](width > 4);
            c_any as ~Shape = shapes.copy().find(Shape::Circle(_));
            c_wide as ~Shape = shapes.find[Shape::Circle(r)](r > 10);
            print(\"{c_any.or(Shape::Dot)}\");
            print(\"{c_wide.or(Shape::Dot)}\");
            print(\"{has_r} {has_range} {big_box}\");

            print(\"{classify(-1)} {classify(0)} {classify(5)} {classify(12)}\");
            p as Person = Person { id = 9, name = \"Kate\", age = 22,
            exp = 4, active = true };
            msg as string = match p {
                Person { age = 18.., name, .. } => name,
                _ => \"kid\",
            };
            print(msg);
            sh as Shape = Shape::Circle { r = 7 };
            sz as string = match sh {
                Shape::Circle(1..10) => \"mid\",
                Shape::Circle(_) => \"other\",
                Shape::Box(Rect { width = 5.., .. }) => \"wide\",
                Shape::Box(_) => \"narrow\",
                Shape::Dot => \"dot\",
            };
            print(sz);
        }
    ";
    both_answer(
        src,
        "2\ntrue\n25\nBoris\n3\nShape::Circle { r = 5 }\nShape::Circle { r = 14 }\ntrue true true\nneg zero small big\nKate\nmid\n",
    );
}

#[test]
fn search_data_pattern_errors() {
    let list_pat = Case::new(
        "main() {
             rows as List<List<int>> = [[1, 12]];
             print(\"{rows.any([.., 10..])}\");
         }",
    )
    .run("check");
    assert!(!list_pat.status.success(), "{list_pat:?}");
    let err = String::from_utf8(list_pat.stderr).unwrap();
    assert!(err.contains("E2021"), "{err}");

    let no_bind = Case::new(
        "enum Shape { Dot, Circle(r as int) }
         main() {
             xs as List<Shape> = [Shape::Dot];
             print(\"{xs.any[Shape::Circle(_)](true)}\");
         }",
    )
    .run("check");
    assert!(!no_bind.status.success(), "{no_bind:?}");
    let err = String::from_utf8(no_bind.stderr).unwrap();
    assert!(err.contains("E2020"), "{err}");

    let shorthand_no_slot = Case::new(
        "struct Person { age as int; }
         main() {
             ps as List<Person> = [Person { age = 20 }];
             print(\"{ps.any(Person { age, .. })}\");
         }",
    )
    .run("check");
    assert!(!shorthand_no_slot.status.success(), "{shorthand_no_slot:?}");
    let err = String::from_utf8(shorthand_no_slot.stderr).unwrap();
    assert!(err.contains("E2020"), "{err}");

    let dup_bind = Case::new(
        "enum Pair { Both(a as int, b as int) }
         main() {
             ps as List<Pair> = [Pair::Both { a = 1, b = 2 }];
             print(\"{ps.any[Pair::Both(a, b)](a == b)}\");
         }
         struct Two { x as int; y as int; }",
    )
    .run("check");
    assert!(dup_bind.status.success(), "{dup_bind:?}");

    let dup_rec = Case::new(
        "struct Outer { a as int; b as Inner; }
         struct Inner { a as int; }
         main() {
             xs as List<Outer> = [Outer { a = 1, b = Inner { a = 2 }
             }];
             hit as bool = xs.any[Outer { a, b = Inner { a, .. }, ..
             }](a > 0);
             print(\"{hit}\");
         }",
    )
    .run("check");
    assert!(!dup_rec.status.success(), "{dup_rec:?}");
    let err = String::from_utf8(dup_rec.stderr).unwrap();
    assert!(err.contains("E3003"), "{err}");
}
