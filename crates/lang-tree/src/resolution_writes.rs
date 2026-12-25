use crate::*;

pub fn writes_binding(
    statements: &[Stmt],
    binding: BindingId,
    resolution: &Resolution,
) -> bool {
    statements.iter().any(|s| statement(s, binding, resolution))
}

fn statement(s: &Stmt, id: BindingId, r: &Resolution) -> bool {
    match s {
        Stmt::Let(l) => expression(&l.value, id, r),
        Stmt::Fn(_) => false,
        Stmt::Assign(a) => {
            let target = match &a.deref {
                Some(ptr) => expression(ptr, id, r),
                None => r.use_at(a.name_span) == Some(id),
            };
            target
                || a.path.iter().any(|step| {
                    matches!(step,
                        Step::Index(e) if expression(e, id, r))
                })
                || expression(&a.value, id, r)
        }
        Stmt::Discard(e) if r.is_reset(e.span) => {
            as_place(e)
                .is_some_and(|(_, at, _)| r.use_at(at) == Some(id))
                || expression(e, id, r)
        }
        Stmt::Expr(e)
        | Stmt::Discard(e)
        | Stmt::Drain(e)
        | Stmt::Emit(e)
        | Stmt::Post(e)
        | Stmt::Assert(e)
        | Stmt::Invariant(e) => expression(e, id, r),
        Stmt::If(i) => {
            expression(&i.cond, id, r)
                || writes_binding(&i.then_block.statements, id, r)
                || i.else_block.as_ref().is_some_and(|b| {
                    writes_binding(&b.statements, id, r)
                })
        }
        Stmt::While(w) => {
            expression(&w.cond, id, r)
                || writes_binding(&w.body.statements, id, r)
        }
        Stmt::Undo(b) => writes_binding(&b.statements, id, r),
        Stmt::For(f) => {
            expression(&f.source, id, r)
                || writes_binding(&f.body.statements, id, r)
        }
        Stmt::Return(ret) => {
            ret.value.as_ref().is_some_and(|e| expression(e, id, r))
        }
        Stmt::Break(_) | Stmt::Continue(_) => false,
    }
}

fn expression(e: &Expr, id: BindingId, r: &Resolution) -> bool {
    match &e.kind {
        ExprKind::Str(parts) => parts.iter().any(
            |p| matches!(p, StrPart::Expr(e) if expression(e, id, r)),
        ),
        ExprKind::Unary {
            op: UnOp::AddrMut,
            value,
        } => {
            as_place(value)
                .is_some_and(|(_, at, _)| r.use_at(at) == Some(id))
                || expression(value, id, r)
        }
        ExprKind::Unary { value, .. } | ExprKind::Ask(value) => {
            expression(value, id, r)
        }
        ExprKind::Member { base, .. } => expression(base, id, r),
        ExprKind::Binary { left, right, .. } => {
            expression(left, id, r) || expression(right, id, r)
        }
        ExprKind::Within { at, list } => {
            expression(at, id, r) || expression(list, id, r)
        }
        ExprKind::Index { base, at } => {
            expression(base, id, r) || expression(at, id, r)
        }
        ExprKind::Chain { first, rest } => {
            expression(first, id, r)
                || rest.iter().any(|(_, e)| expression(e, id, r))
        }
        ExprKind::Call { args, .. }
        | ExprKind::Create { args, .. }
        | ExprKind::ListLit(args) => {
            args.iter().any(|e| expression(e, id, r))
        }
        ExprKind::Range { start, end } => {
            expression(start, id, r)
                || end.as_ref().is_some_and(|e| expression(e, id, r))
        }
        ExprKind::CallValue { callee: base, args }
        | ExprKind::MethodCall { base, args, .. } => {
            expression(base, id, r)
                || args.iter().any(|e| expression(e, id, r))
        }
        ExprKind::Fn(_) => false,
        ExprKind::Maybe { base, .. } | ExprKind::OrReturn { base } => {
            expression(base, id, r)
        }
        ExprKind::VariantLit { base, fields, .. } => {
            expression(base, id, r)
                || fields.iter().any(|(_, _, e)| expression(e, id, r))
        }
        ExprKind::StructLit { fields, .. } => {
            fields.iter().any(|(_, _, e)| expression(e, id, r))
        }
        ExprKind::Arena(a) => {
            expression(&a.cap, id, r)
                || expression(&a.site, id, r)
                || writes_binding(&a.body.statements, id, r)
        }
        ExprKind::Block(b) => writes_binding(&b.statements, id, r),
        ExprKind::ChainCall { base, block, .. } => {
            expression(base, id, r)
                || writes_binding(&block.body.statements, id, r)
        }
        ExprKind::SearchCall { base, head, .. } => {
            expression(base, id, r)
                || match &**head {
                    SearchHead::Arg(e) => expression(e, id, r),
                    SearchHead::Pattern { pattern, .. } => {
                        let mut hit = false;
                        pattern.visit_exprs(&mut |e| {
                            hit = hit || expression(e, id, r);
                        });
                        hit
                    }
                    SearchHead::Bind { pattern, cond, .. } => {
                        let mut hit = false;
                        pattern.visit_exprs(&mut |e| {
                            hit = hit || expression(e, id, r);
                        });
                        hit || expression(cond, id, r)
                    }
                }
        }
        ExprKind::Match(m) => {
            expression(&m.scrutinee, id, r)
                || m.arms.iter().any(|a| {
                    let mut pat = false;
                    a.pattern.visit_exprs(&mut |e| {
                        pat = pat || expression(e, id, r);
                    });
                    pat || expression(&a.value, id, r)
                })
        }
        ExprKind::Name(_)
        | ExprKind::Int(_)
        | ExprKind::Dec(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Char(_)
        | ExprKind::Empty => false,
    }
}
