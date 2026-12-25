use lang_diagnostics::{codes, Diagnostic, Sink};
use lang_tree::{
    Block, Expr, ExprKind, Pattern, Program, Resolution,
    SearchHead, Step, Stmt, StrPart,
};

pub(super) fn no_invariant_program(
    program: &Program,
    sink: &mut Sink,
) {
    for f in &program.functions {
        no_invariant(&f.body.statements, sink);
    }
    for c in &program.consts {
        no_invariant_expression(&c.value, sink);
    }
    for d in &program.types {
        for field in &d.fields {
            if let Some(e) = &field.default {
                no_invariant_expression(e, sink);
            }
        }
        if let Some(m) = &d.make {
            no_invariant(&m.body.statements, sink);
        }
        for m in &d.methods {
            no_invariant(&m.body.statements, sink);
        }
    }
    for d in &program.enums {
        for v in &d.variants {
            for field in &v.fields {
                if let Some(e) = &field.default {
                    no_invariant_expression(e, sink);
                }
            }
        }
    }
    lang_tree::walk::blocks(program, &mut |b| {
        for s in &b.statements {
            if let Stmt::Fn(f) = s {
                statements(&f.body.statements, &mut |stmt| {
                    reject_nested_invariant(stmt, sink)
                });
            }
        }
    });
    lang_tree::walk::expressions(program, &mut |e| {
        if let ExprKind::Fn(f) = &e.kind {
            statements(&f.function.body.statements, &mut |stmt| {
                reject_anonymous_invariant(stmt, sink)
            });
        }
    });
}

pub(super) fn no_invariant(body: &[Stmt], sink: &mut Sink) {
    statements(body, &mut |stmt| reject_invariant(stmt, sink));
}

fn no_invariant_expression(e: &Expr, sink: &mut Sink) {
    expression(e, &mut |stmt| reject_invariant(stmt, sink));
}

fn reject_invariant(stmt: &Stmt, sink: &mut Sink) {
    if let Stmt::Invariant(e) = stmt {
        sink.push(
            Diagnostic::error(
                codes::E5011,
                "`invariant` only appears in a scenario",
                e.span,
            )
            .with_note("to check here and now write `assert`"),
        );
    }
}

fn reject_nested_invariant(stmt: &Stmt, sink: &mut Sink) {
    if let Stmt::Invariant(e) = stmt {
        sink.push(
            Diagnostic::error(
                codes::E5011,
                "`invariant` cannot appear in a nested function",
                e.span,
            )
            .with_note(
                "a nested function has its own body and does not see \
                 the state of the scenario",
            )
            .with_note("to check here and now write `assert`"),
        );
    }
}

fn reject_anonymous_invariant(stmt: &Stmt, sink: &mut Sink) {
    if let Stmt::Invariant(e) = stmt {
        sink.push(
            Diagnostic::error(
                codes::E5011,
                "`invariant` cannot appear in an anonymous function",
                e.span,
            )
            .with_note(
                "an anonymous function has its own body and does not \
                 see the state of the scenario",
            )
            .with_note("to check here and now write `assert`"),
        );
    }
}

pub(super) fn short_lived(
    body: &Block,
    resolution: &Resolution,
    sink: &mut Sink,
) {
    let Some(root) = resolution.scope_at(body.span) else {
        return;
    };
    statements(&body.statements, &mut |stmt| {
        let Stmt::Invariant(condition) = stmt else {
            return;
        };
        super::expr_where(condition, &mut |e| {
            check_fn_captures(
                e,
                root,
                condition.span,
                resolution,
                sink,
            );
            let ExprKind::Name(name) = &e.kind else {
                return None;
            };
            let Some(binding) = resolution
                .use_at(e.span)
                .and_then(|id| resolution.binding(id))
            else {
                return None;
            };
            let temporary = binding.span.file == condition.span.file
                && binding.span.start >= condition.span.start
                && binding.span.end <= condition.span.end;
            if !temporary
                && !resolution.scope_contains(binding.scope, root)
            {
                sink.push(
                    Diagnostic::error(
                        codes::E5004,
                        format!(
                            "the check condition outlives the name \
                             `{name}`"
                        ),
                        e.span,
                    )
                    .with_note(
                        "declare the name in the scenario itself or \
                         check the condition with `assert`",
                    ),
                );
            }
            None
        });
    });
}

fn check_fn_captures(
    e: &Expr,
    root: lang_tree::ScopeId,
    condition_span: lang_diagnostics::Span,
    resolution: &Resolution,
    sink: &mut Sink,
) {
    let ExprKind::Fn(f) = &e.kind else {
        return;
    };
    for c in &f.captures {
        let Some(binding) = resolution
            .use_at(c.name_span)
            .and_then(|id| resolution.binding(id))
        else {
            continue;
        };
        let temporary = binding.span.file == condition_span.file
            && binding.span.start >= condition_span.start
            && binding.span.end <= condition_span.end;
        if !temporary
            && !resolution.scope_contains(binding.scope, root)
        {
            sink.push(
                Diagnostic::error(
                    codes::E5004,
                    format!(
                        "the check condition outlives the name `{}`",
                        c.name
                    ),
                    c.name_span,
                )
                .with_note(
                    "declare the name in the scenario itself or \
                     check the condition with `assert`",
                ),
            );
        }
    }
}

fn statements(body: &[Stmt], visit: &mut dyn FnMut(&Stmt)) {
    for stmt in body {
        visit(stmt);
        match stmt {
            Stmt::Let(l) => expression(&l.value, visit),
            Stmt::Assign(a) => {
                if let Some(ptr) = &a.deref {
                    expression(ptr, visit);
                }
                for step in &a.path {
                    if let Step::Index(at) = step {
                        expression(at, visit);
                    }
                }
                expression(&a.value, visit);
            }
            Stmt::Expr(e)
            | Stmt::Discard(e)
            | Stmt::Post(e)
            | Stmt::Drain(e)
            | Stmt::Emit(e)
            | Stmt::Assert(e)
            | Stmt::Invariant(e) => expression(e, visit),
            Stmt::Return(r) => {
                if let Some(e) = &r.value {
                    expression(e, visit);
                }
            }
            Stmt::If(i) => {
                expression(&i.cond, visit);
                statements(&i.then_block.statements, visit);
                if let Some(b) = &i.else_block {
                    statements(&b.statements, visit);
                }
            }
            Stmt::While(w) => {
                expression(&w.cond, visit);
                statements(&w.body.statements, visit);
            }
            Stmt::Undo(b) => statements(&b.statements, visit),
            Stmt::For(f) => {
                expression(&f.source, visit);
                statements(&f.body.statements, visit);
            }
            Stmt::Break(_) | Stmt::Continue(_) => {}
            Stmt::Fn(_) => {}
        }
    }
}

fn expression(e: &Expr, visit: &mut dyn FnMut(&Stmt)) {
    match &e.kind {
        ExprKind::Arena(a) => {
            expression(&a.cap, visit);
            expression(&a.site, visit);
            statements(&a.body.statements, visit);
        }
        ExprKind::Block(b) => statements(&b.statements, visit),
        ExprKind::ChainCall { base, block, .. } => {
            expression(base, visit);
            statements(&block.body.statements, visit);
        }
        ExprKind::SearchCall { base, head, .. } => {
            expression(base, visit);
            match &**head {
                SearchHead::Arg(e) => expression(e, visit),
                SearchHead::Pattern { pattern, .. } => {
                    pattern.visit_exprs(&mut |e| expression(e, visit));
                }
                SearchHead::Bind { pattern, cond, .. } => {
                    pattern.visit_exprs(&mut |e| expression(e, visit));
                    expression(cond, visit);
                }
            }
        }
        ExprKind::Call { args, .. }
        | ExprKind::Create { args, .. }
        | ExprKind::ListLit(args) => {
            for arg in args {
                expression(arg, visit);
            }
        }
        ExprKind::Range { start, end } => {
            expression(start, visit);
            if let Some(end) = end {
                expression(end, visit);
            }
        }
        ExprKind::CallValue { callee: base, args }
        | ExprKind::MethodCall { base, args, .. } => {
            expression(base, visit);
            for arg in args {
                expression(arg, visit);
            }
        }
        ExprKind::Maybe { base, .. } => {
            expression(base, visit);
        }
        ExprKind::Unary { value, .. }
        | ExprKind::Ask(value)
        | ExprKind::Member { base: value, .. } => {
            expression(value, visit)
        }
        ExprKind::Binary { left, right, .. } => {
            expression(left, visit);
            expression(right, visit);
        }
        ExprKind::Chain { first, rest } => {
            expression(first, visit);
            for (_, e) in rest {
                expression(e, visit);
            }
        }
        ExprKind::Index { base, at } => {
            expression(base, visit);
            expression(at, visit);
        }
        ExprKind::Within { at, list } => {
            expression(at, visit);
            expression(list, visit);
        }
        ExprKind::OrReturn { base } => {
            expression(base, visit);
        }
        ExprKind::VariantLit { base, fields, .. } => {
            expression(base, visit);
            for (_, _, e) in fields {
                expression(e, visit);
            }
        }
        ExprKind::StructLit { fields, .. } => {
            for (_, _, e) in fields {
                expression(e, visit);
            }
        }
        ExprKind::Str(parts) => {
            for part in parts {
                if let StrPart::Expr(e) = part {
                    expression(e, visit);
                }
            }
        }
        ExprKind::Match(m) => {
            expression(&m.scrutinee, visit);
            for arm in &m.arms {
                if let Pattern::Literal(e) = &arm.pattern {
                    expression(e, visit);
                }
                expression(&arm.value, visit);
            }
        }
        ExprKind::Int(_)
        | ExprKind::Dec(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Char(_)
        | ExprKind::Name(_)
        | ExprKind::Empty
        | ExprKind::Fn(_) => {}
    }
}
