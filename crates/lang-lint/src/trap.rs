use lang_diagnostics::{Diagnostic, Span, codes};
use lang_tree::{BinOp, Expr, ExprKind, Stmt, UnOp};

use crate::walk;
use crate::{LintContext, LintWriter};

pub fn unconditional(
    ctx: &LintContext<'_>,
    writer: &mut LintWriter<'_>,
) {
    let dead = dead_parts(ctx);
    walk::expressions(ctx.program, &mut |e| {
        let ExprKind::Binary { op, right, .. } = &e.kind else {
            return;
        };
        if !matches!(op, BinOp::Div | BinOp::Rem) || !is_zero(right) {
            return;
        }
        if dead.iter().any(|d| within(e.span, *d)) {
            return;
        }
        let what = if *op == BinOp::Div {
            "division"
        } else {
            "remainder"
        };
        writer.emit(
            Diagnostic::warning(
                codes::W3004,
                format!(
                    "this {what} by zero always stops the program"
                ),
                e.span,
            )
            .with_label("the divisor is the literal zero")
            .with_note(
                "at run time it is the trap R1002 DivisionByZero",
            )
            .with_help(
                "divide by a value that can be other than zero",
            ),
        );
    });
}

fn dead_parts(ctx: &LintContext<'_>) -> Vec<Span> {
    let mut dead = Vec::new();
    walk::blocks(ctx.program, &mut |block| {
        for stmt in &block.statements {
            match stmt {
                Stmt::If(i) => match &i.cond.kind {
                    ExprKind::Bool(false) => {
                        dead.push(i.then_block.span);
                    }
                    ExprKind::Bool(true) => {
                        if let Some(other) = &i.else_block {
                            dead.push(other.span);
                        }
                    }
                    _ => {}
                },
                Stmt::While(w) => {
                    if let ExprKind::Bool(false) = &w.cond.kind {
                        dead.push(w.body.span);
                    }
                }
                _ => {}
            }
        }
    });
    walk::expressions(ctx.program, &mut |e| {
        let ExprKind::Binary { op, left, right } = &e.kind else {
            return;
        };
        let skipped = matches!(
            (op, &left.kind),
            (BinOp::And, ExprKind::Bool(false))
                | (BinOp::Or, ExprKind::Bool(true))
        );
        if skipped {
            dead.push(right.span);
        }
    });
    dead
}

fn within(part: Span, whole: Span) -> bool {
    part.file == whole.file
        && part.start >= whole.start
        && part.end <= whole.end
}

fn is_zero(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Int(text)
        | ExprKind::Float(text)
        | ExprKind::Dec(text) => {
            let digits: Vec<char> =
                text.chars().filter(char::is_ascii_digit).collect();
            !digits.is_empty()
                && digits.iter().all(|c| *c == '0')
                && !text.contains(['e', 'E', 'x', 'b', 'o'])
        }
        ExprKind::Unary {
            op: UnOp::Neg,
            value,
        } => is_zero(value),
        _ => false,
    }
}
