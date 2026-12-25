use std::collections::BTreeSet;

use lang_diagnostics::{Sink, SourceFile, Span};
use lang_lexer::Lexer;
use lang_tree::{BindingKind, Resolution, Stmt};

fn program(src: &str) -> lang_tree::Program {
    let file = SourceFile::new(0, "bindings", src);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = lang_parser::parse(tokens, &mut sink);
    assert!(sink.diagnostics().is_empty(), "{:?}", sink.diagnostics());
    program
}

#[test]
fn graph_shadow_declarations_have_distinct_identities() {
    let p = program(
        "main() { x as int = 1;
             if x == 1 { shadow x as int = 2; print(\"{x}\"); }
             print(\"{x}\"); }",
    );
    let resolution = lang_tree::Resolution::resolve(&p);
    let graph =
        lang_graph::lower(&p.functions[0], &resolution).unwrap();
    let text = lang_graph::print_graph(&graph);
    assert!(text.contains("x#1 <-"), "{text}");
    assert!(text.contains("x#2 <-"), "{text}");
}

#[test]
fn unresolved_names_and_declarations_refuse_at_source_span() {
    let p = program("main() { print(missing); }");
    let r = Resolution::resolve(&p);
    let Stmt::Expr(e) = &p.functions[0].body.statements[0] else {
        panic!()
    };
    let lang_tree::ExprKind::Call { args, .. } = &e.kind else {
        panic!()
    };
    assert_eq!(
        lang_graph::lower(&p.functions[0], &r).unwrap_err().0,
        args[0].span
    );

    let p = program("main() { x as int = 1; }");
    let Stmt::Let(l) = &p.functions[0].body.statements[0] else {
        panic!()
    };
    assert_eq!(
        lang_graph::lower(&p.functions[0], &Resolution::default())
            .unwrap_err()
            .0,
        l.name_span
    );
}

#[test]
fn lexical_uses_follow_param_loop_and_arena_scopes() {
    let p = program(
        "f(x as int) {
             if true { shadow x as int = x; print(x); }
             for x in x..3 { print(x); }
             arena(x, 1) { |a| print(a); }~;
             print(x); }",
    );
    let r = Resolution::resolve(&p);
    let f = &p.functions[0];
    let parameter = r.declared_at(f.params[0].name_span, "x").unwrap();
    let Stmt::If(i) = &f.body.statements[0] else {
        panic!()
    };
    let Stmt::Let(l) = &i.then_block.statements[0] else {
        panic!()
    };
    assert_eq!(r.use_at(l.value.span), Some(parameter));
    let local = r.declared_at(l.name_span, "x").unwrap();
    assert_ne!(local, parameter);
    let Stmt::For(f) = &f.body.statements[1] else {
        panic!()
    };
    let loop_id = r.declared_at(f.name_span, "x").unwrap();
    assert_ne!(loop_id, local);
    assert_ne!(loop_id, parameter);
    assert_eq!(
        r.binding(loop_id).unwrap().kind,
        BindingKind::Iteration
    );
    assert!(r
        .bindings
        .iter()
        .any(|b| b.kind == BindingKind::Arena && b.name == "a"));
}

#[test]
fn writes_inside_arena_and_match_use_binding_identity() {
    let p = program(
        "main() { n as mut int = 1;
             if true { shadow n as mut int = 2; n = 3; }
             match 1 {
                 1 => arena(16, 1) { |a| n = 0; },
                 _ => 0 }~; }",
    );
    let r = Resolution::resolve(&p);
    let statements = &p.functions[0].body.statements;
    let outer = r.bindings[0].id;
    let inner = r.bindings[1].id;
    assert!(!lang_tree::writes_binding(&statements[1..2], outer, &r));
    assert!(lang_tree::writes_binding(&statements[1..2], inner, &r));
    assert!(lang_tree::writes_binding(&statements[2..], outer, &r));
    assert!(!lang_tree::writes_binding(&statements[2..], inner, &r));
}

#[test]
fn scenario_lifetimes_and_symbol_names_are_distinct() {
    let p = program(
        "const TOP as int = 7; enum E { X }
         scenario s { n as int = TOP;
             if true { local as int = n; E::X~; } }",
    );
    let r = Resolution::resolve(&p);
    let root = r.scope_at(p.tests[0].body.span).unwrap();
    let constant = r
        .binding(r.declared_at(p.consts[0].name_span, "TOP").unwrap())
        .unwrap();
    assert!(r.scope_contains(constant.scope, root));
    let local = r.bindings.iter().find(|b| b.name == "local").unwrap();
    assert!(!r.scope_contains(local.scope, root));
    let Stmt::If(i) = &p.tests[0].body.statements[1] else {
        panic!()
    };
    let Stmt::Discard(e) = &i.then_block.statements[1] else {
        panic!()
    };
    let lang_tree::ExprKind::Member { base, .. } = &e.kind else {
        panic!()
    };
    assert!(r.is_symbol_at(base.span));
    assert_eq!(r.use_at(base.span), None);
    assert_eq!(r.scope_at(Span::new(999, 0, 0)), None);
}

#[test]
fn make_has_no_receiver_and_a_method_has_its_own() {
    let p = program(
        "struct Box { n as int;
             make(n as int) as State { State { n = n } }
             get(n as int) as int { return state.n + n; } }
         main() {}",
    );
    let r = Resolution::resolve(&p);
    let make = p.types[0].make.as_ref().unwrap();
    assert_eq!(r.declared_at(make.span, "state"), None);
    let method = &p.types[0].methods[0];
    let method_receiver =
        r.declared_at(method.name_span, "state").unwrap();
    assert_eq!(
        r.binding(method_receiver).unwrap().kind,
        BindingKind::Receiver
    );
    let Stmt::Return(ret) = &method.body.statements[0] else {
        panic!()
    };
    let lang_tree::ExprKind::Binary { left, right, .. } =
        &ret.value.as_ref().unwrap().kind
    else {
        panic!()
    };
    let lang_tree::ExprKind::Member { base, .. } = &left.kind else {
        panic!()
    };
    assert_eq!(r.use_at(base.span), Some(method_receiver));
    assert_eq!(
        r.use_at(right.span),
        r.declared_at(method.params[0].name_span, "n")
    );
}

#[test]
fn variant_fields_sharing_a_span_keep_separate_bindings() {
    let mut p = program(
        "enum E { V(left as int, right as int) }
         main() { left as int = 99;
             match (E::V { left = 1, right = 2 }) {
                 E::V(left, right) => left + right }~;
             print(left); }",
    );
    let Stmt::Discard(e) = &mut p.functions[0].body.statements[1]
    else {
        panic!()
    };
    let lang_tree::ExprKind::Match(m) = &mut e.kind else {
        panic!()
    };
    let lang_tree::Pattern::VariantWith { args, .. } =
        &mut m.arms[0].pattern
    else {
        panic!()
    };
    let span = match &args[0] {
        lang_tree::Pattern::Bind { span, .. } => *span,
        _ => panic!(),
    };
    if let lang_tree::Pattern::Bind { span: s2, .. } = &mut args[1] {
        *s2 = span;
    } else {
        panic!();
    }
    let r = Resolution::resolve(&p);
    let left = r.declared_at(span, "left").unwrap();
    let right = r.declared_at(span, "right").unwrap();
    assert_ne!(left, right);
    assert_eq!(
        r.binding(left).unwrap().kind,
        BindingKind::PatternBinding
    );
    assert_eq!(
        r.binding(right).unwrap().kind,
        BindingKind::PatternBinding
    );
    let Stmt::Discard(e) = &p.functions[0].body.statements[1] else {
        panic!()
    };
    let lang_tree::ExprKind::Match(m) = &e.kind else {
        panic!()
    };
    let lang_tree::ExprKind::Binary {
        left: l, right: rr, ..
    } = &m.arms[0].value.kind
    else {
        panic!()
    };
    assert_eq!(r.use_at(l.span), Some(left));
    assert_eq!(r.use_at(rr.span), Some(right));
    let Stmt::Expr(e) = &p.functions[0].body.statements[2] else {
        panic!()
    };
    let lang_tree::ExprKind::Call { args, .. } = &e.kind else {
        panic!()
    };
    assert_eq!(r.use_at(args[0].span), Some(r.bindings[0].id));
}

#[test]
fn every_match_binding_stays_within_its_arm() {
    let p = program(
        "enum E { V(n as int), W }
         main() { n as int = 9; match E::V(n) {
             E::V(m) => m, E::W => n }~; print(n); }",
    );
    let r = Resolution::resolve(&p);
    let outer = r.bindings[0].id;
    let Stmt::Discard(e) = &p.functions[0].body.statements[1] else {
        panic!()
    };
    let lang_tree::ExprKind::Match(m) = &e.kind else {
        panic!()
    };
    for arm in &m.arms[..1] {
        let id = r.use_at(arm.value.span).unwrap();
        assert_ne!(id, outer);
        assert_eq!(
            r.binding(id).unwrap().kind,
            BindingKind::PatternBinding
        );
        assert_eq!(
            r.binding(id).unwrap().scope,
            r.scope_at(arm.span).unwrap()
        );
    }
    assert_eq!(r.use_at(m.arms[1].value.span), Some(outer));
}

#[test]
fn inner_store_cannot_end_the_outer_binding_lifetime() {
    let p = program(
        "main() { x as int = 1;
             if true { shadow x as int = 2; print(x); }
             print(x); }",
    );
    let r = Resolution::resolve(&p);
    let outer = r.bindings[0].id;
    let inner = r.bindings[1].id;
    let graph = lang_graph::lower(&p.functions[0], &r).unwrap();
    let reach = lang_graph::reachable(&graph);
    assert!(reach.into[1].contains(&outer));
    assert!(reach.out[1].contains(&outer));
    assert!(!reach.out[1].contains(&inner));
    let outer_set = BTreeSet::from([outer]);
    let outer_last =
        lang_graph::last_needed(&graph, &reach, &outer_set);
    let inner_set = BTreeSet::from([inner]);
    let inner_last =
        lang_graph::last_needed(&graph, &reach, &inner_set);
    assert_eq!(
        outer_last.iter().map(|(b, _)| b.0).collect::<Vec<_>>(),
        [3]
    );
    assert_eq!(
        inner_last.iter().map(|(b, _)| b.0).collect::<Vec<_>>(),
        [1]
    );
    let text = lang_graph::print_reach(&graph, &reach);
    assert!(text.contains("x#1 ends: block 3"), "{text}");
    assert!(text.contains("x#2 ends: block 1"), "{text}");
}
