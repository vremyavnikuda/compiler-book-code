use lang_tree::{Expr, ExprKind, SearchHead, Step, Stmt, StrPart};

pub(super) fn statements(
    statements: &[Stmt],
    visit: &mut impl FnMut(&Expr),
) {
    for s in statements {
        statement(s, visit);
    }
}

fn statement(s: &Stmt, visit: &mut impl FnMut(&Expr)) {
    match s {
        Stmt::Let(l) => expression(&l.value, visit),
        Stmt::Expr(e)
        | Stmt::Discard(e)
        | Stmt::Drain(e)
        | Stmt::Emit(e)
        | Stmt::Post(e)
        | Stmt::Assert(e)
        | Stmt::Invariant(e) => expression(e, visit),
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
        Stmt::Assign(a) => {
            if let Some(ptr) = &a.deref {
                expression(ptr, visit);
            }
            for step in &a.path {
                if let Step::Index(e) = step {
                    expression(e, visit);
                }
            }
            expression(&a.value, visit);
        }
        Stmt::Return(r) => {
            if let Some(e) = &r.value {
                expression(e, visit);
            }
        }
        Stmt::Fn(_) | Stmt::Break(_) | Stmt::Continue(_) => {}
    }
}

pub(super) fn expression(
    e: &Expr,
    visit: &mut impl FnMut(&Expr),
) {
    visit(e);
    match &e.kind {
        ExprKind::Str(parts) => {
            for part in parts {
                if let StrPart::Expr(e) = part {
                    expression(e, visit);
                }
            }
        }
        ExprKind::Unary { value, .. }
        | ExprKind::Ask(value) => expression(value, visit),
        ExprKind::Member { base, .. } => expression(base, visit),
        ExprKind::Binary { left, right, .. } => {
            expression(left, visit);
            expression(right, visit);
        }
        ExprKind::Within { at, list } => {
            expression(at, visit);
            expression(list, visit);
        }
        ExprKind::Index { base, at } => {
            expression(base, visit);
            expression(at, visit);
        }
        ExprKind::Chain { first, rest } => {
            expression(first, visit);
            for (_, e) in rest {
                expression(e, visit);
            }
        }
        ExprKind::Call { args, .. }
        | ExprKind::Create { args, .. }
        | ExprKind::ListLit(args) => {
            for e in args {
                expression(e, visit);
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
            for e in args {
                expression(e, visit);
            }
        }
        ExprKind::Maybe { base, .. } => expression(base, visit),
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
        ExprKind::OrReturn { base } => expression(base, visit),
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
                    pattern.visit_exprs(&mut |e| {
                        expression(e, visit)
                    });
                }
                SearchHead::Bind { pattern, cond, .. } => {
                    pattern.visit_exprs(&mut |e| {
                        expression(e, visit)
                    });
                    expression(cond, visit);
                }
            }
        }
        ExprKind::Match(m) => {
            expression(&m.scrutinee, visit);
            for arm in &m.arms {
                arm.pattern
                    .visit_exprs(&mut |e| expression(e, visit));
                expression(&arm.value, visit);
            }
        }
        ExprKind::Fn(_)
        | ExprKind::Int(_)
        | ExprKind::Dec(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Char(_)
        | ExprKind::Name(_)
        | ExprKind::Empty => {}
    }
}
