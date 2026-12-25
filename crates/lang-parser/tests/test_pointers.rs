use lang_diagnostics::{Sink, SourceFile, Span};
use lang_lexer::Lexer;
use lang_parser::{parse, parse_type};
use lang_tree::{BinOp, ExprKind, Program, Step, Stmt, TypeExprKind, UnOp};

fn build(src: &str) -> (Program, usize) {
    let file = SourceFile::new(0, "pointers", src);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = parse(tokens, &mut sink);
    (program, sink.error_count())
}

#[test]
fn s1_pointer_types_in_params_and_locals() {
    let (prog, errors) = build(
        "f(a as *int, b as *mut int, c as *List<int>) {
             p as *int = a;
             q as *mut int = b;
             r as ~(*int) = empty;
             xs as List<*int> = [];
         }
         main() { }",
    );
    assert_eq!(errors, 0);
    assert_eq!(prog.functions[0].params[0].ty.to_string(), "*int");
    assert_eq!(prog.functions[0].params[1].ty.to_string(), "*mut int");
    assert_eq!(prog.functions[0].params[2].ty.to_string(), "*List<int>");
    let stmts = &prog.functions[0].body.statements;
    let Stmt::Let(l0) = &stmts[0] else {
        panic!("ожидалось объявление p");
    };
    assert_eq!(l0.ty.to_string(), "*int");
    let Stmt::Let(l1) = &stmts[1] else {
        panic!("ожидалось объявление q");
    };
    assert_eq!(l1.ty.to_string(), "*mut int");
    let Stmt::Let(l2) = &stmts[2] else {
        panic!("ожидалось объявление r");
    };
    assert_eq!(l2.ty.to_string(), "~(*int)");
    let Stmt::Let(l3) = &stmts[3] else {
        panic!("ожидалось объявление xs");
    };
    assert_eq!(l3.ty.to_string(), "List<*int>");
}

#[test]
fn nested_type_spans_include_only_their_own_delimiters() {
    let source = "Map<string, ~((List<List<имя::T>>))>";
    let fragment = |at: Span| &source[at.start as usize..at.end as usize];
    let ty = parse_type(source).unwrap();
    assert_eq!(ty.to_string(), "Map<string, ~List<List<имя::T>>>");
    assert_eq!(fragment(ty.span), source);

    let TypeExprKind::Named { args, .. } = &ty.kind else {
        panic!("ожидался Map");
    };
    let TypeExprKind::Optional(group) = &args[1].kind else {
        panic!("ожидался необязательный тип");
    };
    assert_eq!(fragment(group.span), "((List<List<имя::T>>))");
    let TypeExprKind::Named { args, .. } = &group.ungrouped().kind else {
        panic!("ожидался List");
    };
    assert_eq!(fragment(args[0].span), "List<имя::T>");
    args[0].visit_names(&mut |name, at| assert_eq!(fragment(at), name));
}

#[test]
fn s2_deref_reborrow_and_place_assignments() {
    let (prog, errors) = build(
        "f(p as *mut int, pt as *mut Point, xs as *mut List<int>) {
             a as int = *p;
             b as int = (*pt).x;
             c as *int = &*p;
             d as *mut int = &mut *p;
             *p = 1;
             *p += 2;
             (*pt).x = 3;
             (*pt).x += 4;
             (*xs)[0] = 5;
         }
         main() { }",
    );
    assert_eq!(errors, 0);
    let stmts = &prog.functions[0].body.statements;

    let Stmt::Let(lc) = &stmts[2] else {
        panic!("ожидалось объявление c");
    };
    assert!(matches!(
        &lc.value.kind,
        ExprKind::Unary { op: UnOp::Addr, value }
            if matches!(
                &value.kind,
                ExprKind::Unary { op: UnOp::Deref, .. }
            )
    ));

    let Stmt::Let(ld) = &stmts[3] else {
        panic!("ожидалось объявление d");
    };
    assert!(matches!(
        &ld.value.kind,
        ExprKind::Unary { op: UnOp::AddrMut, value }
            if matches!(
                &value.kind,
                ExprKind::Unary { op: UnOp::Deref, .. }
            )
    ));

    let Stmt::Assign(a0) = &stmts[4] else {
        panic!("ожидалось *p = 1");
    };
    assert!(a0.deref.is_some());
    assert!(a0.path.is_empty());

    let Stmt::Assign(a1) = &stmts[5] else {
        panic!("ожидалось *p += 2");
    };
    assert!(a1.deref.is_some());
    assert_eq!(a1.op, Some(BinOp::Add));
    assert!(a1.path.is_empty());

    let Stmt::Assign(a2) = &stmts[6] else {
        panic!("ожидалось (*pt).x = 3");
    };
    assert!(a2.deref.is_some());
    assert!(matches!(
        a2.path.as_slice(),
        [Step::Field(f, _)] if f == "x"
    ));

    let Stmt::Assign(a3) = &stmts[7] else {
        panic!("ожидалось (*pt).x += 4");
    };
    assert!(a3.deref.is_some());
    assert!(matches!(
        a3.path.as_slice(),
        [Step::Field(f, _)] if f == "x"
    ));

    let Stmt::Assign(a4) = &stmts[8] else {
        panic!("ожидалось (*xs)[0] = 5");
    };
    assert!(a4.deref.is_some());
    assert!(matches!(a4.path.as_slice(), [Step::Index(_)]));
}

#[test]
fn s5_precedence_and_lexer_tokens_stay_intact() {
    let (prog, errors) = build(
        "main() {
             a as int = x * *p;
             b as int = *p.x;
             c as int = x & y;
             d as bool = u && v;
             m as mut int = 2;
             m *= 3;
             m &= 7;
         }",
    );
    assert_eq!(errors, 0);
    let stmts = &prog.functions[0].body.statements;

    let Stmt::Let(la) = &stmts[0] else {
        panic!("ожидалось объявление a");
    };
    assert!(matches!(
        &la.value.kind,
        ExprKind::Binary { op: BinOp::Mul, right, .. }
            if matches!(
                &right.kind,
                ExprKind::Unary { op: UnOp::Deref, .. }
            )
    ));

    let Stmt::Let(lb) = &stmts[1] else {
        panic!("ожидалось объявление b");
    };
    assert!(matches!(
        &lb.value.kind,
        ExprKind::Unary { op: UnOp::Deref, value }
            if matches!(
                &value.kind,
                ExprKind::Member { name, .. } if name == "x"
            )
    ));

    let Stmt::Let(lc) = &stmts[2] else {
        panic!("ожидалось объявление c");
    };
    assert!(matches!(
        lc.value.kind,
        ExprKind::Binary { op: BinOp::BitAnd, .. }
    ));

    let Stmt::Let(ld) = &stmts[3] else {
        panic!("ожидалось объявление d");
    };
    assert!(matches!(
        ld.value.kind,
        ExprKind::Binary { op: BinOp::And, .. }
    ));
}
