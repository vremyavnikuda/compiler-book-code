use lang_diagnostics::{Diagnostic, codes};
use lang_tree::{BinOp, Expr, ExprKind, Stmt};

use crate::walk;
use crate::{LintContext, LintWriter};

pub fn conditions(ctx: &LintContext<'_>, writer: &mut LintWriter<'_>) {
    walk::blocks(ctx.program, &mut |block| {
        for stmt in &block.statements {
            match stmt {
                Stmt::If(i) => {
                    let ExprKind::Bool(value) = &i.cond.kind else {
                        continue;
                    };
                    writer.emit(
                        Diagnostic::warning(
                            codes::W3001,
                            "constant condition",
                            i.cond.span,
                        )
                        .with_label(format!("always `{value}`"))
                        .with_help(
                            "remove the condition or make it \
                             depend on a value",
                        ),
                    );
                }
                Stmt::While(w) => {
                    let ExprKind::Bool(false) = &w.cond.kind else {
                        continue;
                    };
                    writer.emit(
                        Diagnostic::warning(
                            codes::W3001,
                            "constant condition",
                            w.cond.span,
                        )
                        .with_label("always `false`")
                        .with_help(
                            "remove the loop or make the \
                             condition depend on a value",
                        ),
                    );
                }
                _ => {}
            }
        }
    });
}

pub fn comparisons(
    ctx: &LintContext<'_>,
    writer: &mut LintWriter<'_>,
) {
    walk::expressions(ctx.program, &mut |e| match &e.kind {
        ExprKind::Binary { op, left, right } if compares(*op) => {
            compare(ctx, writer, left, right);
        }
        ExprKind::Chain { first, rest } => {
            let mut left = first.as_ref();
            for (op, right) in rest {
                if compares(*op) {
                    compare(ctx, writer, left, right);
                }
                left = right;
            }
        }
        _ => {}
    });
}

fn compares(op: BinOp) -> bool {
    matches!(
        op,
        BinOp::Eq
            | BinOp::Ne
            | BinOp::Lt
            | BinOp::Le
            | BinOp::Gt
            | BinOp::Ge
    )
}

fn compare(
    ctx: &LintContext<'_>,
    writer: &mut LintWriter<'_>,
    left: &Expr,
    right: &Expr,
) {
    let (ExprKind::Name(name), ExprKind::Name(_)) =
        (&left.kind, &right.kind)
    else {
        return;
    };
    let Some(id) = ctx.resolution.use_at(left.span) else {
        return;
    };
    if ctx.resolution.use_at(right.span) != Some(id) {
        return;
    }
    writer.emit(
        Diagnostic::warning(
            codes::W3002,
            format!("`{name}` is compared with itself"),
            left.span.to(right.span),
        )
        .with_help(
            "compare two different values, or remove the comparison",
        ),
    );
}
