use lang_diagnostics::{Diagnostic, codes};
use lang_tree::Stmt;

use crate::walk;
use crate::{LintContext, LintWriter};

pub fn unreachable(
    ctx: &LintContext<'_>,
    writer: &mut LintWriter<'_>,
) {
    walk::blocks(ctx.program, &mut |block| {
        let mut after_exit = false;
        for stmt in &block.statements {
            if after_exit {
                writer.emit(
                    Diagnostic::warning(
                        codes::W2001,
                        "unreachable statement",
                        stmt.span(),
                    )
                    .with_help(
                        "remove this statement or move it before the \
                         exit",
                    ),
                );
            }
            after_exit |= matches!(
                stmt,
                Stmt::Return(_) | Stmt::Break(_) | Stmt::Continue(_)
            );
        }
    });
}
