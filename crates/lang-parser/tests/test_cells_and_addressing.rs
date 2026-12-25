use lang_diagnostics::{Sink, SourceFile};
use lang_lexer::Lexer;
use lang_parser::parse;
use lang_tree::{BinOp, ExprKind, Program, Stmt, UnOp};

fn build(src: &str) -> (Program, usize) {
    let file = SourceFile::new(0, "cells", src);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = parse(tokens, &mut sink);
    (program, sink.error_count())
}

#[test]
fn b1_and_s6_qualified_addr_types_parse() {
    let (prog, errors) = build(
        "cell Counter {
             n as mut int = 0;
             make() as State { State { n = 0 } }
             bump() mut { state.n += 1; }
             get() as int { return state.n; }
         }
         read(a as Addr<Counter>) as int {
             return a.ask().get();
         }
         forward(a as std::cell::Addr<Counter>)
             as std::cell::Addr<Counter>
         {
             return a;
         }
         main() {
             owner as Cell<Counter> = create Counter();
             a as std::cell::Addr<Counter> = &owner;
             owner.post().bump();
             print(read(forward(a)));
         }",
    );
    assert_eq!(errors, 0);
    assert_eq!(prog.functions[1].params[0].ty.to_string(), "std::cell::Addr<Counter>");
    assert_eq!(
        prog.functions[1].result.as_ref().map(ToString::to_string).as_deref(),
        Some("std::cell::Addr<Counter>")
    );
    let Stmt::Let(a_let) = &prog.functions[2].body.statements[1] else {
        panic!("ожидалось объявление `a`");
    };
    assert_eq!(a_let.ty.to_string(), "std::cell::Addr<Counter>");
    assert!(matches!(
        a_let.value.kind,
        ExprKind::Unary { op: UnOp::Addr, .. }
    ));
}

#[test]
fn b2_peer_ring_with_optional_addr_parses() {
    let (_prog, errors) = build(
        "cell Peer {
             other as mut ~Addr<Peer>;
             make() as State { State { other~ } }
             meet(p as Addr<Peer>) mut { state.other = p; }
             ping() as int { return 1; }
         }
         main() {
             a as Cell<Peer> = create Peer();
             b as Cell<Peer> = create Peer();
             a.post().meet(&b);
             b.post().meet(&a);
             print(a.ask().ping());
         }",
    );
    assert_eq!(errors, 0);
}

#[test]
fn s7_qualified_ref_and_mut_ref_types_parse() {
    let (prog, errors) = build(
        "struct Point { x as int; }
         show(r as std::Ref<Point>, m as std::MutRef<Point>) {
             a as Ref<Point> = r;
             b as MutRef<Point> = m;
         }
         main() { }",
    );
    assert_eq!(errors, 0);
    assert_eq!(prog.functions[0].params[0].ty.to_string(), "std::Ref<Point>");
    assert_eq!(prog.functions[0].params[1].ty.to_string(), "std::MutRef<Point>");
}

#[test]
fn unary_addr_precedence_keeps_bitwise_and_logical_intact() {
    let (prog, errors) = build(
        "main() {
             a as int = &x.y;
             b as int = &mut x.y;
             c as int = x & y;
             d as bool = p && q;
             e as mut int = 1;
             e &= 3;
         }",
    );
    assert_eq!(errors, 0);
    let stmts = &prog.functions[0].body.statements;
    let Stmt::Let(l0) = &stmts[0] else {
        panic!("ожидалось объявление");
    };
    assert!(matches!(
        &l0.value.kind,
        ExprKind::Unary { op: UnOp::Addr, value }
            if matches!(value.kind, ExprKind::Member { .. })
    ));
    let Stmt::Let(l1) = &stmts[1] else {
        panic!("ожидалось объявление");
    };
    assert!(matches!(
        &l1.value.kind,
        ExprKind::Unary { op: UnOp::AddrMut, value }
            if matches!(value.kind, ExprKind::Member { .. })
    ));
    let Stmt::Let(l2) = &stmts[2] else {
        panic!("ожидалось объявление");
    };
    assert!(matches!(
        &l2.value.kind,
        ExprKind::Binary { op: BinOp::BitAnd, .. }
    ));
    let Stmt::Let(l3) = &stmts[3] else {
        panic!("ожидалось объявление");
    };
    assert!(matches!(
        &l3.value.kind,
        ExprKind::Binary { op: BinOp::And, .. }
    ));
    assert!(build("main() { a as int = &&x; }").1 > 0);
}

#[test]
fn create_has_no_block_pipe_form() {
    let (_prog, errors) = build(
        "cell C { make() as State { State { } } }
         main() { create C() { |c| print(\"no\"); }; }",
    );
    assert!(errors > 0);
}
