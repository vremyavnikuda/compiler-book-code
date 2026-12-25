use lang_diagnostics::{Diagnostic, Span, codes};
use lang_tree::{
    BindingKind, BinOp, Block, Expr, ExprKind, Function, Step, Stmt,
};

use crate::walk;
use crate::{LintContext, LintWriter};

pub fn unconditional(
    ctx: &LintContext<'_>,
    writer: &mut LintWriter<'_>,
) {
    for f in &ctx.program.functions {
        report(ctx, f, writer);
    }
    let mut nested: Vec<&Function> = Vec::new();
    walk::blocks(ctx.program, &mut |b| {
        for s in &b.statements {
            if let Stmt::Fn(f) = s {
                nested.push(f);
            }
        }
    });
    for f in nested {
        report(ctx, f, writer);
    }
}

fn report(
    ctx: &LintContext<'_>,
    f: &Function,
    writer: &mut LintWriter<'_>,
) {
    let Fate::Calls(at) = block(&f.body, f, ctx) else {
        return;
    };
    writer.emit(
        Diagnostic::warning(
            codes::W2002,
            format!(
                "function `{}` calls itself on every path",
                f.name
            ),
            at,
        )
        .with_label("this call is reached before any way out")
        .with_place(f.name_span, "the function never returns")
        .with_help(format!(
            "add a branch that returns without calling `{}`",
            f.name
        ))
        .with_note(
            "every run stops at the call-depth limit with R1003",
        ),
    );
}

enum Fate {
    Calls(Span),
    Exits,
    Through,
}

fn block(b: &Block, f: &Function, ctx: &LintContext<'_>) -> Fate {
    for s in &b.statements {
        match statement(s, f, ctx) {
            Fate::Through => {}
            other => return other,
        }
    }
    Fate::Through
}

fn calls_self(
    ctx: &LintContext<'_>,
    f: &Function,
    name: &str,
    span: Span,
) -> bool {
    if name != f.name {
        return false;
    }
    match ctx.resolution.use_at(span) {
        None => ctx.resolution.function_name(name, span),
        Some(id) => ctx.resolution.binding(id).is_some_and(|b| {
            b.kind == BindingKind::Function && b.span == f.name_span
        }),
    }
}

fn statement(
    s: &Stmt,
    f: &Function,
    ctx: &LintContext<'_>,
) -> Fate {
    let evaluated = |e: &Expr| {
        if leaves(e) {
            return Fate::Exits;
        }
        match call_in(e, f, ctx) {
            Some(at) => Fate::Calls(at),
            None => Fate::Through,
        }
    };
    match s {
        Stmt::Let(l) => evaluated(&l.value),
        Stmt::Expr(e)
        | Stmt::Discard(e)
        | Stmt::Drain(e)
        | Stmt::Emit(e)
        | Stmt::Post(e)
        | Stmt::Assert(e)
        | Stmt::Invariant(e) => evaluated(e),
        Stmt::Assign(a) => {
            if let Some(ptr) = &a.deref {
                if leaves(ptr) {
                    return Fate::Exits;
                }
                if let Some(at) = call_in(ptr, f, ctx) {
                    return Fate::Calls(at);
                }
            }
            let mut indices =
                a.path.iter().filter_map(|step| match step {
                    Step::Index(e) => Some(e),
                    Step::Field(..) => None,
                });
            if indices.any(leaves) {
                return Fate::Exits;
            }
            let indexed = a.path.iter().find_map(|step| match step {
                Step::Index(e) => call_in(e, f, ctx),
                Step::Field(..) => None,
            });
            if let Some(at) = indexed {
                return Fate::Calls(at);
            }
            evaluated(&a.value)
        }
        Stmt::Return(r) => match &r.value {
            Some(e) if leaves(e) => Fate::Exits,
            Some(e) => match call_in(e, f, ctx) {
                Some(at) => Fate::Calls(at),
                None => Fate::Exits,
            },
            None => Fate::Exits,
        },
        Stmt::If(i) => {
            if leaves(&i.cond) {
                return Fate::Exits;
            }
            if let Some(at) = call_in(&i.cond, f, ctx) {
                return Fate::Calls(at);
            }
            let Some(other) = &i.else_block else {
                return match block(&i.then_block, f, ctx) {
                    Fate::Through => Fate::Through,
                    _ => Fate::Exits,
                };
            };
            match (
                block(&i.then_block, f, ctx),
                block(other, f, ctx),
            ) {
                (Fate::Calls(at), Fate::Calls(_)) => Fate::Calls(at),
                (Fate::Through, Fate::Through) => Fate::Through,
                _ => Fate::Exits,
            }
        }
        Stmt::While(w) if leaves(&w.cond) => Fate::Exits,
        Stmt::While(w) => match call_in(&w.cond, f, ctx) {
            Some(at) => Fate::Calls(at),
            None => match block(&w.body, f, ctx) {
                Fate::Through => Fate::Through,
                _ => Fate::Exits,
            },
        },
        Stmt::For(l) if leaves(&l.source) => Fate::Exits,
        Stmt::For(l) => match call_in(&l.source, f, ctx) {
            Some(at) => Fate::Calls(at),
            None => match block(&l.body, f, ctx) {
                Fate::Through => Fate::Through,
                _ => Fate::Exits,
            },
        },
        Stmt::Fn(_) => Fate::Through,
        _ => Fate::Exits,
    }
}

fn call_in(
    e: &Expr,
    f: &Function,
    ctx: &LintContext<'_>,
) -> Option<Span> {
    match &e.kind {
        ExprKind::Call { callee, args, .. } => {
            if let Some(at) = first(args, f, ctx) {
                return Some(at);
            }
            let head = Expr::call_head(callee, e.span);
            calls_self(ctx, f, callee, head.span).then_some(e.span)
        }
        ExprKind::Unary { value, .. } => call_in(value, f, ctx),
        ExprKind::Binary { op, left, right } => {
            if let Some(at) = call_in(left, f, ctx) {
                return Some(at);
            }
            if matches!(op, BinOp::And | BinOp::Or) {
                return None;
            }
            call_in(right, f, ctx)
        }
        ExprKind::Chain { first, rest } => call_in(first, f, ctx)
            .or_else(|| {
                rest.first()
                    .and_then(|(_, e)| call_in(e, f, ctx))
            }),
        ExprKind::CallValue { callee: base, args } => {
            if let ExprKind::Name(name) = &base.kind
                && calls_self(ctx, f, name, base.span)
            {
                return Some(e.span);
            }
            call_in(base, f, ctx)
                .or_else(|| first(args, f, ctx))
        }
        ExprKind::MethodCall { base, args, .. } => call_in(base, f, ctx)
            .or_else(|| first(args, f, ctx)),
        ExprKind::Index { base, at } => {
            call_in(base, f, ctx).or_else(|| call_in(at, f, ctx))
        }
        ExprKind::Member { base, .. } => call_in(base, f, ctx),
        ExprKind::ListLit(items) => first(items, f, ctx),
        ExprKind::Range { start, end } => {
            first(std::iter::once(&**start).chain(end.as_deref()), f, ctx)
        }
        ExprKind::StructLit { fields, .. } => {
            first(fields.iter().map(|(_, _, e)| e), f, ctx)
        }
        ExprKind::Create { args, .. } => first(args, f, ctx),
        ExprKind::Match(m) => call_in(&m.scrutinee, f, ctx),
        _ => None,
    }
}

fn first<'a>(
    items: impl IntoIterator<Item = &'a Expr>,
    f: &Function,
    ctx: &LintContext<'_>,
) -> Option<Span> {
    items.into_iter().find_map(|item| call_in(item, f, ctx))
}

fn leaves(e: &Expr) -> bool {
    let mut found = false;
    walk::expression_with(e, &mut |part| {
        found |= matches!(
            part.kind,
            ExprKind::OrReturn { .. }
                | ExprKind::Arena(_)
        );
    });
    found
}
