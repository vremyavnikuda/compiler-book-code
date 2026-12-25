use lang_check::{Layout, Size, SpendKind, check, spending};
use lang_diagnostics::{Code, Diagnostic, Sink, SourceFile, codes};
use lang_lexer::Lexer;
use lang_parser::parse;
use lang_tree::Program;

fn run(src: &str) -> (Program, Vec<Diagnostic>) {
    let file = SourceFile::new(0, "pointers", src);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = parse(tokens, &mut sink);
    assert!(
        !sink.has_errors(),
        "синтаксическая ошибка: {:?}",
        sink.diagnostics()
    );
    check(&program, &mut sink);
    let diags = sink.diagnostics().to_vec();
    (program, diags)
}

fn ok(src: &str) -> Program {
    let (program, diags) = run(src);
    let errs: Vec<_> = diags
        .iter()
        .filter(|d| {
            d.severity == lang_diagnostics::Severity::Error
        })
        .collect();
    assert!(errs.is_empty(), "ожидалось без ошибок: {errs:#?}");
    program
}

fn fails_code(src: &str, code: Code, needle: &str) {
    let (_, diags) = run(src);
    let matched = diags.iter().any(|d| {
        d.code == code
            && (d.message.contains(needle)
                || d.notes.iter().any(|n| n.contains(needle)))
    });
    assert!(
        matched,
        "ожидался код {code} с фрагментом `{needle}`, получено:\n\
         {diags:#?}"
    );
}

#[test]
fn a1_a2_a3_a4_a6_canonical_pointer_programs_pass() {
    ok("show(p as *int) as int { return *p; }
        main() {
            n as int = 42;
            print(show(&n));
        }");

    ok("zero(p as *mut int) { *p = 0; }
        main() {
            n as mut int = 7;
            zero(&mut n);
            print(n);
        }");

    ok("read_only(q as *int) as int { return *q; }
        add_one(q as *mut int) { *q += 1; }
        increment(p as *mut int) {
            print(read_only(&*p));
            add_one(&mut *p);
            *p += 1;
        }
        main() {
            count as mut int = 0;
            increment(&mut count);
            print(count);
        }");

    ok("read(p as *int) as int { return *p; }
        main() {
            n as mut int = 1;
            n = 2;
            print(read(&n));
        }");

    ok("main() {
            n as mut int = 1;
            p as *mut int = &mut n;
            *p += 1;
            print(n);
        }");
}

#[test]
fn a7_s3_pointer_escape_and_nested_pointer_rejected() {
    fails_code(
        "struct Box { at as *int; n as int; }
         main() { }",
        codes::E5018,
        "does not leave",
    );
    fails_code(
        "give(p as *int) as *int { return p; }
         main() { }",
        codes::E5018,
        "does not leave",
    );
    fails_code(
        "main() { xs as List<*int> = []; }",
        codes::E5018,
        "does not leave",
    );
    fails_code(
        "main() { n as int = 1; [&n]~; }",
        codes::E5018,
        "cannot be placed in a list",
    );
    fails_code(
        "main() { x as ~(*int) = empty; }",
        codes::E5018,
        "does not leave",
    );
    fails_code(
        "id<T>(x as T) as T { return x; }
         main() { n as int = 1; id(&n)~; }",
        codes::E5018,
        "does not go into",
    );
    fails_code(
        "f(pp as **int) { }
         main() { }",
        codes::E5018,
        "nested pointers",
    );
    fails_code(
        "main() {
             n as int = 1;
             p as *int = &n;
             (&p)~;
         }",
        codes::E5018,
        "nested pointers",
    );
    fails_code(
        "main() {
             a as int = 1;
             b as int = 2;
             p as mut *int = &a;
             p = &b;
         }",
        codes::E5005,
        "cannot be reassigned",
    );
}

#[test]
fn l2_mut_on_a_pointer_binding_is_refused() {
    fails_code(
        "main() {
             n as mut int = 1;
             p as mut *mut int = &mut n;
             *p = 2;
         }",
        codes::E5005,
        "cannot be reassigned",
    );
    fails_code(
        "take(p as mut *int) { print(*p); }
         main() {
             n as int = 1;
             take(&n);
         }",
        codes::E5005,
        "cannot be reassigned",
    );
    ok("main() {
            n as mut int = 1;
            p as *mut int = &mut n;
            *p = 2;
        }");
}

#[test]
fn a8_no_auto_deref() {
    ok("struct Point { x as mut int; }
        bump(p as *mut Point) { (*p).x += 1; }
        main() {
            pt as mut Point = Point { x = 1 };
            bump(&mut pt);
            print(pt.x);
        }");
    let src = "struct Point { x as mut int; }
         bump(p as *mut Point) { *p.x += 1; }
         main() { }";
    fails_code(src, codes::E4010, "has no fields");
    let (_, diags) = run(src);
    let said = diags.iter().filter(|d| d.code == codes::E4010).count();
    assert_eq!(said, 1, "{diags:#?}");
    fails_code(
        "struct Point { x as int; }
         read(p as *Point) as int { return p.x; }
         main() { }",
        codes::E4010,
        "has no fields",
    );
}

#[test]
fn s4_a9_and_s8_temporaries_and_generic_addr_rejected() {
    for src in [
        "main() { p as *int = &42; }",
        "main() { a as int = 1; p as *int = &(a + 2); }",
        "f() as int { return 1; }
         main() { p as *int = &f(); }",
    ] {
        fails_code(src, codes::E4017, "requires a place");
    }
    fails_code(
        "take<T>(x as T) { (&x)~; }
         main() { take(1); }",
        codes::E4017,
        "type parameter `T`",
    );
    fails_code(
        "cell C { make() as State { State { } } }
         f(p as *Addr<C>) { }
         main() { }",
        codes::E5019,
        "not allowed",
    );
    fails_code(
        "cell C { make() as State { State { } } }
         f(p as *Cell<C>) { }
         main() { }",
        codes::E5019,
        "cell owner",
    );
}

#[test]
fn r1_to_r6_coexistence_with_ref_and_mut_ref() {
    fails_code(
        "main() { x as int = 1; r as Ref<int> = x.ref(); }",
        codes::E5019,
        "is copied by reading",
    );
    fails_code(
        "f(r as Ref<List<int>>) { }
         main() { xs as List<int> = [1]; f(xs.ref()); }",
        codes::E5017,
        "declaration",
    );

    ok("len_of(p as *List<int>) as int { return (*p).len(); }
        main() {
            xs as mut List<int> = [1, 2];
            r as std::Ref<List<int>> = xs.ref();
            print(len_of(&xs));
            print(r.len());
        }");

    fails_code(
        "len_of(p as *List<int>) as int { return (*p).len(); }
         main() {
             xs as mut List<int> = [1, 2];
             r as MutRef<List<int>> = xs.mut_ref();
             print(len_of(&xs));
             r.push(3);
         }",
        codes::E5020,
        "lent",
    );
    fails_code(
        "add(p as *mut List<int>) { (*p).push(3); }
         main() {
             xs as mut List<int> = [1, 2];
             r as Ref<List<int>> = xs.ref();
             add(&mut xs);
             print(r.len());
         }",
        codes::E5020,
        "lent",
    );

    fails_code(
        "struct Pair { x as mut int; }
         main() {
             a as mut Pair = Pair { x = 1 };
             r as Ref<Pair> = a.ref();
             (&r)~;
         }",
        codes::E4017,
        "cannot take a pointer through",
    );
    fails_code(
        "struct Pair { x as mut int; }
         main() {
             a as mut Pair = Pair { x = 1 };
             r as Ref<Pair> = a.ref();
             (&r.x)~;
         }",
        codes::E4017,
        "cannot take a pointer through",
    );
    fails_code(
        "f(p as *List<int>) { r as Ref<List<int>> = (*p).ref(); }
         main() { }",
        codes::E5017,
        "reference is made to a place",
    );
    fails_code(
        "f(p as *List<int>) { r as Ref<List<int>> = p.ref(); }
         main() { }",
        codes::E5018,
        "does not apply to pointer",
    );

    ok("inspect(p as *List<int>) as int { return (*p).len(); }
        append(p as *mut List<int>) { (*p).push(1); }
        main() {
            xs as mut List<int> = [1, 2];
            append(&mut xs);
            print(inspect(&xs));
        }");

    fails_code(
        "steal(p as *List<int>) { xs as List<int> = *p; }
         main() { }",
        codes::E5015,
        "out of a pointer",
    );
    fails_code(
        "f(r as Ref<*int>) { }
         main() { }",
        codes::E5018,
        "pointer",
    );
    fails_code(
        "f(p as *Ref<List<int>>) { }
         main() { }",
        codes::E5018,
        "does not leave",
    );
}

#[test]
fn l1_to_l12_loans_mutability_control_flow_and_pure() {
    fails_code(
        "swap(a as *mut int, b as *mut int) {
             t as int = *a;
             *a = *b;
             *b = t;
         }
         main() {
             n as mut int = 1;
             swap(&mut n, &mut n);
         }",
        codes::E5020,
        "borrowed",
    );

    fails_code(
        "f(p as *mut int, v as int) { *p = v; }
         main() { x as mut int = 1; f(&mut x, x); }",
        codes::E5020,
        "borrowed",
    );
    fails_code(
        "f(p as *mut int, q as *int) { *p = *q; }
         main() { x as mut int = 1; f(&mut x, &x); }",
        codes::E5020,
        "borrowed",
    );

    ok("struct Pair { a as mut int; b as mut int; }
        swap(x as *mut int, y as *mut int) {
            t as int = *x;
            *x = *y;
            *y = t;
        }
        main() {
            s as mut Pair = Pair { a = 1, b = 2 };
            swap(&mut s.a, &mut s.b);
            print(s.a);
        }");

    fails_code(
        "swap(a as *mut int, b as *mut int) {
             t as int = *a;
             *a = *b;
             *b = t;
         }
         main() {
             xs as mut List<int> = [1, 2];
             swap(&mut xs[0], &mut xs[1]);
         }",
        codes::E5020,
        "borrowed",
    );

    fails_code(
        "main() {
             xs as mut List<int> = [1, 2];
             p as *int = &xs[0];
             xs.push(3);
             print(*p);
         }",
        codes::E5020,
        "lent",
    );

    fails_code(
        "take(xs as List<int>) { print(xs.len()); }
         main() {
             xs as List<int> = [1, 2];
             p as *int = &xs[0];
             take(xs);
             print(*p);
         }",
        codes::E5020,
        "lent",
    );

    fails_code(
        "swap(a as *mut int, b as *mut int) {
             t as int = *a;
             *a = *b;
             *b = t;
         }
         bad(p as *mut int) { swap(&mut *p, &mut *p); }
         main() { }",
        codes::E5020,
        "borrowed",
    );
    fails_code(
        "f(a as *mut int, v as int) { *a = v; }
         bad(p as *mut int) { f(&mut *p, *p); }
         main() { }",
        codes::E5020,
        "borrowed",
    );

    fails_code(
        "main() { x as int = 1; p as *mut int = &mut x; }",
        codes::E5005,
        "mutable place",
    );
    fails_code(
        "write(p as *int) { *p = 2; }
         main() { }",
        codes::E5005,
        "read-only",
    );

    fails_code(
        "consume(p as *int) { print(*p); }
         main() {
             n as int = 1;
             p as *int = &n;
             if n > 0 {
                 consume(p);
             }
             print(*p);
         }",
        codes::E5001,
        "moved",
    );

    ok("check_loop(limit as int) as int {
            n as mut int = 0;
            i as mut int = 0;
            while i < limit {
                p as *mut int = &mut n;
                *p += 1;
                if i == 2 {
                    return n;
                }
                i += 1;
            }
            return n;
        }
        main() { print(check_loop(5)); }");

    fails_code(
        "bad(p as *mut int) (pure) { *p = 1; }
         main() { }",
        codes::E6002,
        "pure",
    );
    fails_code(
        "helper(p as *mut int) { *p = 1; }
         bad(p as *mut int) (pure) { helper(&mut *p); }
         main() { }",
        codes::E6002,
        "pure",
    );
}

#[test]
fn copying_a_view_keeps_the_loan() {
    fails_code(
        "main() {
             s as mut string = \"a\";
             r as Ref<string> = s.ref();
             r2 as Ref<string> = r;
             s = \"b\";
             print(\"{r2}\");
         }",
        codes::E5020,
        "lent",
    );
    fails_code(
        "main() {
             s as mut string = \"a\";
             r as Ref<string> = s.ref();
             r2 as Ref<string> = r;
             r3 as Ref<string> = r2;
             s = \"b\";
             print(\"{r3}\");
         }",
        codes::E5020,
        "lent",
    );
    fails_code(
        "mutate_both(a as MutRef<List<string>>,
                     b as MutRef<List<string>>) {
             a.push(\"x\");
             b.push(\"y\");
         }
         main() {
             xs as mut List<string> = [\"a\"];
             r as MutRef<List<string>> = xs.mut_ref();
             r2 as MutRef<List<string>> = r;
             mutate_both(r, r2);
         }",
        codes::E5020,
        "passed twice",
    );
}

#[test]
fn a_ref_parameter_copy_keeps_aliases_apart() {
    fails_code(
        "clash(a as MutRef<List<string>>,
                 b as MutRef<List<string>>) {
             a.push(\"x\");
             b.push(\"y\");
         }
         f(r as MutRef<List<string>>) {
             q as MutRef<List<string>> = r;
             clash(r, q);
         }
         main() { }",
        codes::E5020,
        "passed twice",
    );
    fails_code(
        "clash(a as MutRef<List<string>>,
                 b as MutRef<List<string>>) { }
         f(r as MutRef<List<string>>) {
             q as MutRef<List<string>> = r;
             q2 as MutRef<List<string>> = q;
             clash(r, q2);
         }
         main() { }",
        codes::E5020,
        "passed twice",
    );
    fails_code(
        "f(r as MutRef<List<string>>) {
             q as MutRef<List<string>> = r;
             r.push(\"a\");
             q.push(\"b\");
         }
         main() { }",
        codes::E5020,
        "lent",
    );
    ok("f(r as MutRef<List<string>>) {
            q as MutRef<List<string>> = r;
            q.push(\"a\");
            r.push(\"b\");
        }
        main() { }");
}

#[test]
fn a_view_inside_a_step_still_lends() {
    fails_code(
        "main() {
             s as mut string = \"a\";
             opt as ~int = 1;
             opt.then { |_v|
                 r as Ref<string> = s.ref();
                 s = \"b\";
                 print(\"{r}\");
                 0
             }~;
         }",
        codes::E5020,
        "lent",
    );
    fails_code(
        "main() {
             xs as mut List<string> = [\"a\"];
             arena(bytes(64), \"a\") { |_a|
                 p as *string = &xs[0];
                 xs.push(\"b\");
                 print(\"{*p}\");
             };
         }",
        codes::E5020,
        "lent",
    );
    fails_code(
        "main() {
             s as mut string = \"a\";
             m as ~int = 1;
             match m {
                 v as int => {
                     r as Ref<string> = s.ref();
                     s = \"b\";
                     print(\"{r}\");
                 },
                 ~ => {},
             };
         }",
        codes::E5020,
        "lent",
    );
}

#[test]
fn an_assignment_holds_its_place_to_the_end() {
    fails_code(
        "consume(xs as List<int>) as int { return xs.len(); }
         main() {
             xs as mut List<int> = [1];
             r as MutRef<List<int>> = xs.mut_ref();
             r[0] = consume(xs);
         }",
        codes::E5020,
        "lent",
    );
    fails_code(
        "grow(xs as *mut List<int>) as int {
             (*xs).push(1);
             return 0;
         }
         main() {
             xs as mut List<int> = [1];
             p as *mut int = &mut xs[0];
             *p = grow(&mut xs);
         }",
        codes::E5020,
        "lent",
    );
}

#[test]
fn pop_needs_a_mutable_view() {
    fails_code(
        "main() {
             xs as mut List<int> = [1];
             r as Ref<List<int>> = xs.ref();
             r.pop();
         }",
        codes::E5015,
        "behind a reference",
    );
    ok("main() {
            xs as mut List<int> = [1];
            r as MutRef<List<int>> = xs.mut_ref();
            v as ~int = r.pop();
        }");
}

#[test]
fn o3_pointer_size_is_word_and_has_no_heap_cost() {
    let program = ok(
        "show(p as *int) as int { return *p; }
         main() {
             n as int = 42;
             p as *int = &n;
             print(show(&*p));
         }",
    );
    let layout = Layout::new(&program);
    let ptr_ty = layout.resolve("*int").expect("*int");
    let mut_ptr_ty = layout.resolve("*mut int").expect("*mut int");
    assert_eq!(layout.size_of(&ptr_ty), Size::Fixed(8));
    assert_eq!(layout.size_of(&mut_ptr_ty), Size::Fixed(8));
    let allocs = spending(&program)
        .iter()
        .filter(|s| s.kind == SpendKind::Allocation)
        .count();
    assert_eq!(allocs, 0, "указатель не должен давать heap-выделение");
}
