use std::collections::{HashMap, HashSet};

use lang_diagnostics::{codes, Diagnostic, Sink};
use lang_tree::{walk, AssignStmt, Expr, ExprKind, Program, Resolution, Stmt};

use crate::Ty;

type Typed = HashMap<(u32, u32, u32), Ty>;

fn ty_at<'a>(typed: &'a Typed, e: &Expr) -> Option<&'a Ty> {
    typed.get(&(e.span.file, e.span.start, e.span.end))
}

fn carries(ty: &Ty) -> bool {
    matches!(ty, Ty::Optional(inner) if **inner != Ty::Unit)
}

pub(crate) fn check(
    program: &Program,
    typed: &Typed,
    resolution: &Resolution,
    sink: &mut Sink,
) {
    let mut answers = HashSet::new();
    walk::expressions(program, &mut |e| {
        let body = match &e.kind {
            ExprKind::ChainCall { block, .. } => Some(&block.body),
            ExprKind::Arena(a) => Some(&a.body),
            ExprKind::Block(b) => Some(&**b),
            _ => None,
        };
        if let Some(body) = body
            && body.tail
            && let Some(Stmt::Expr(t)) = body.statements.last()
        {
            answers.insert((t.span.file, t.span.start, t.span.end));
        }
    });
    walk::blocks(program, &mut |block| {
        for stmt in &block.statements {
            let Stmt::Expr(e) = stmt else {
                continue;
            };
            if answers.contains(&(e.span.file, e.span.start, e.span.end))
                || leaves(e, typed)
            {
                continue;
            }
            let Some(ty) = ty_at(typed, e).filter(|t| carries(t)) else {
                continue;
            };
            sink.push(
                Diagnostic::error(
                    codes::E7010,
                    "the absence is thrown away",
                    e.span,
                )
                .with_label("this value is never used")
                .with_note(format!(
                    "its type is `{}`: the value or the reason why \
                     there is none is lost",
                    ty.name()
                ))
                .with_help(
                    "store the result, handle the absence, or end it \
                     on purpose: `expression~;`",
                ),
            );
        }
    });
    overwritten(typed, resolution, program, sink);
}

fn leaves(e: &Expr, typed: &Typed) -> bool {
    match &e.kind {
        ExprKind::OrReturn { .. } => true,
        ExprKind::MethodCall { base, name, .. } => {
            name == "or_stop"
                && ty_at(typed, base).is_some_and(|t| {
                    matches!(t, Ty::Optional(_))
                })
        }
        _ => false,
    }
}

fn overwritten(
    typed: &Typed,
    resolution: &Resolution,
    program: &Program,
    sink: &mut Sink,
) {
    walk::blocks(program, &mut |block| {
        for (i, stmt) in block.statements.iter().enumerate() {
            let Stmt::Assign(assign) = stmt else {
                continue;
            };
            if assign.deref.is_some()
                || !assign.path.is_empty()
                || assign.op.is_some()
            {
                continue;
            }
            let Some(target) = resolution.use_at(assign.name_span) else {
                continue;
            };
            let earlier = block.statements[..i].iter().enumerate().rev();
            let found = earlier.into_iter().find(|(_, prev)| match prev {
                Stmt::Let(l) => {
                    resolution.declared_at(l.name_span, &l.name)
                        == Some(target)
                }
                Stmt::Assign(a)
                    if a.deref.is_none() && a.path.is_empty() =>
                {
                    resolution.use_at(a.name_span) == Some(target)
                }
                _ => false,
            });
            let Some((prev_idx, prev)) = found else {
                continue;
            };
            let mut named = false;
            let mut mark = |e: &Expr| {
                if matches!(&e.kind, ExprKind::Name(_))
                    && resolution.use_at(e.span) == Some(target)
                {
                    named = true;
                }
            };
            walk::statements_with(
                &block.statements[prev_idx + 1..i],
                &mut mark,
            );
            walk::expression_with(&assign.value, &mut mark);
            if named {
                continue;
            }
            let Some(ty) = written(typed, prev, assign) else {
                continue;
            };
            sink.push(
                Diagnostic::error(
                    codes::E7010,
                    "the absence is overwritten unread",
                    prev.span(),
                )
                .with_label("this value is never read")
                .with_place(stmt.span(), "overwritten here")
                .with_note(format!(
                    "its type is `{}`: the value or the reason why \
                     there is none is lost",
                    ty.name()
                ))
                .with_help(
                    "read it first, or end it on purpose before \
                     writing: `name~;`",
                ),
            );
        }
    });
}

fn written<'a>(
    typed: &'a Typed,
    first: &Stmt,
    assign: &AssignStmt,
) -> Option<&'a Ty> {
    let value = match first {
        Stmt::Let(l) => &l.value,
        Stmt::Assign(a) => &a.value,
        _ => return None,
    };
    ty_at(typed, value)
        .or_else(|| ty_at(typed, &assign.value))
        .filter(|t| carries(t))
}
