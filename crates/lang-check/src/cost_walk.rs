use super::{Cost, Spend, SpendKind};
use crate::{Size, Ty};
use lang_tree::{
    Expr, ExprKind, SearchHead, SearchOp, Stmt,
    StrPart,
};

pub(super) fn spend_in(
    statements: &[Stmt],
    ctx: &Cost,
    out: &mut Vec<Spend>,
) {
    for s in statements {
        match s {
            Stmt::Let(l) => spend_expr(&l.value, ctx, out),
            Stmt::Expr(e)
            | Stmt::Discard(e)
            | Stmt::Post(e)
            | Stmt::Drain(e)
            | Stmt::Emit(e)
            | Stmt::Assert(e)
            | Stmt::Invariant(e) => spend_expr(e, ctx, out),
            Stmt::Assign(a) => {
                if let Some(ptr) = &a.deref {
                    spend_expr(ptr, ctx, out);
                }
                for step in &a.path {
                    if let lang_tree::Step::Index(at) = step {
                        spend_expr(at, ctx, out);
                    }
                }
                if a.op.is_some() {
                    ctx.place_read_at(a.name_span, out);
                }
                spend_expr(&a.value, ctx, out);
            }
            Stmt::Return(r) => {
                if let Some(e) = &r.value {
                    spend_expr(e, ctx, out);
                }
            }
            Stmt::If(i) => {
                spend_expr(&i.cond, ctx, out);
                spend_in(&i.then_block.statements, ctx, out);
                if let Some(b) = &i.else_block {
                    spend_in(&b.statements, ctx, out);
                }
            }
            Stmt::While(w) => {
                spend_expr(&w.cond, ctx, out);
                spend_in(&w.body.statements, ctx, out);
            }
            Stmt::Undo(b) => spend_in(&b.statements, ctx, out),
            Stmt::For(f) => {
                spend_expr(&f.source, ctx, out);
                spend_in(&f.body.statements, ctx, out);
            }
            Stmt::Break(_) | Stmt::Continue(_) => {}
            Stmt::Fn(_) => {}
        }
    }
}

pub(super) fn spend_expr(e: &Expr, ctx: &Cost, out: &mut Vec<Spend>) {
    let alloc = SpendKind::Allocation;
    match &e.kind {
        ExprKind::ListLit(items) => {
            ctx.add(
                e,
                alloc,
                "list",
                ctx.ty(e),
                Some(Size::Dynamic),
                out,
            );
            for item in items {
                spend_expr(item, ctx, out);
            }
        }
        ExprKind::StructLit { name, fields, .. } => {
            let ty = ctx.ty(e);
            if ctx.shared(&ty) {
                ctx.add(e, alloc, "reference", ty, None, out);
            }
            ctx.defaults(e, name, fields, out);
            for (_, _, value) in fields {
                spend_expr(value, ctx, out);
            }
        }
        ExprKind::Str(parts) => {
            if parts.iter().any(|p| matches!(p, StrPart::Expr(_))) {
                ctx.add(
                    e,
                    alloc,
                    "string",
                    Ty::Str,
                    Some(Size::Dynamic),
                    out,
                );
            }
            for p in parts {
                if let StrPart::Expr(x) = p {
                    spend_expr(x, ctx, out);
                }
            }
        }
        ExprKind::MethodCall {
            base, name, args, ..
        } => {
            let owner = ctx.ty(base).behind().clone();
            let ty = ctx.ty(e);
            match (&owner, name.trim_end_matches('~')) {
                (Ty::List(_), "push") | (Ty::Map(_, _), "put") => {
                    ctx.add(
                        e,
                        alloc,
                        "growth",
                        owner.clone(),
                        Some(Size::Dynamic),
                        out,
                    );
                }
                (Ty::List(_), "copy" | "all" | "found")
                | (Ty::Str | Ty::Data(_, _), "copy")
                | (Ty::Enum(_) | Ty::Optional(_), "copy")
                | (Ty::Map(_, _), "keys" | "copy")
                | (Ty::Arena, "copy_out") => {
                    ctx.add(
                        e,
                        SpendKind::Copy,
                        "copy",
                        ty.clone(),
                        Some(Size::Dynamic),
                        out,
                    );
                }
                (Ty::Arena, "alloc" | "alloc_zeroed") => {
                    if let Ty::Span(item) | Ty::MutSpan(item) = &ty {
                        let mut size = match ctx.layout.size_of(item) {
                            Size::Fixed(n) => Size::Fixed(n.max(1)),
                            size => size,
                        };
                        if name == "alloc_zeroed" {
                            size = match (
                                size,
                                args.first()
                                    .and_then(|e| ctx.integer(e)),
                            ) {
                                (Size::Fixed(n), Some(count)) => n
                                    .checked_mul(count)
                                    .map(Size::Fixed)
                                    .unwrap_or(Size::Unknown),
                                (Size::Unknown, _) => Size::Unknown,
                                _ => Size::Dynamic,
                            };
                        }
                        ctx.add(
                            e,
                            alloc,
                            "placement",
                            *item.clone(),
                            Some(size),
                            out,
                        );
                    }
                }
                (_, "ref" | "mut_ref") => {
                    ctx.add(
                        e,
                        SpendKind::Indirection,
                        "reference",
                        ty.clone(),
                        Some(Size::Fixed(8)),
                        out,
                    );
                }
                _ => {}
            }
            if matches!(
                (&owner, name.as_str()),
                (Ty::List(_), "first" | "last" | "at")
                    | (Ty::Map(_, _), "get")
                    | (Ty::Span(_) | Ty::MutSpan(_), "get")
            ) {
                ctx.place_read(e, out);
            }
            spend_expr(base, ctx, out);
            for a in args {
                spend_expr(a, ctx, out);
            }
        }
        ExprKind::CallValue { callee, args } => {
            spend_expr(callee, ctx, out);
            for arg in args {
                spend_expr(arg, ctx, out);
            }
        }
        ExprKind::Call { callee, args, .. } => {
            if callee == "Map"
                || ctx.shared(&ctx.ty(e))
                    && ctx.types.contains_key(callee.as_str())
            {
                ctx.add(
                    e,
                    alloc,
                    if callee == "Map" { "map" } else { "reference" },
                    ctx.ty(e),
                    None,
                    out,
                );
            }
            ctx.defaults(e, callee, &[], out);
            if let Some(p) = crate::primitive(callee) {
                if p.alloc == Some(crate::PrimAlloc::String) {
                    ctx.add(
                        e,
                        alloc,
                        "string",
                        Ty::Str,
                        Some(Size::Dynamic),
                        out,
                    );
                }
            }
            if callee == "print" && args.len() == 1 {
                if let ExprKind::Str(parts) = &args[0].kind {
                    for p in parts {
                        if let StrPart::Expr(inner) = p {
                            spend_expr(inner, ctx, out);
                        }
                    }
                    return;
                }
            }
            for a in args {
                spend_expr(a, ctx, out);
            }
        }
        ExprKind::Name(_) => ctx.place_read(e, out),
        ExprKind::Binary { left, right, .. } => {
            spend_expr(left, ctx, out);
            spend_expr(right, ctx, out);
        }
        ExprKind::Range { start, end } => {
            spend_expr(start, ctx, out);
            if let Some(end) = end {
                spend_expr(end, ctx, out);
            }
        }
        ExprKind::Unary { op, value } => {
            if matches!(
                op,
                lang_tree::UnOp::Addr | lang_tree::UnOp::AddrMut
            ) {
                let ty = ctx.ty(e);
                if matches!(ty, Ty::Ptr(_) | Ty::MutPtr(_)) {
                    ctx.add(
                        e,
                        SpendKind::Indirection,
                        "pointer",
                        ty,
                        Some(Size::Fixed(8)),
                        out,
                    );
                }
            }
            spend_expr(value, ctx, out);
        }
        ExprKind::Index { base, at } => {
            spend_expr(base, ctx, out);
            spend_expr(at, ctx, out);
            ctx.place_read(e, out);
        }
        ExprKind::Within { at, list } => {
            spend_expr(at, ctx, out);
            spend_expr(list, ctx, out);
        }
        ExprKind::Member { base, .. } => {
            spend_expr(base, ctx, out);
            ctx.place_read(e, out);
        }
        ExprKind::Maybe { base, .. } => {
            spend_expr(base, ctx, out);
            ctx.place_read(e, out);
        }
        ExprKind::VariantLit { fields, .. } => {
            for (_, _, v) in fields {
                spend_expr(v, ctx, out);
            }
        }
        ExprKind::Chain { first, rest } => {
            spend_expr(first, ctx, out);
            for (_, x) in rest {
                spend_expr(x, ctx, out);
            }
        }
        ExprKind::Match(m) => {
            spend_expr(&m.scrutinee, ctx, out);
            for a in &m.arms {
                a.pattern.visit_exprs(&mut |e| spend_expr(e, ctx, out));
                spend_expr(&a.value, ctx, out);
            }
        }
        ExprKind::Ask(x) => {
            if matches!(&e.kind, ExprKind::Ask(_)) {
                ctx.add(e, alloc, "request", ctx.ty(e), None, out);
            }
            spend_expr(x, ctx, out);
        }
        ExprKind::OrReturn { base } => {
            spend_expr(base, ctx, out);
        }
        ExprKind::Arena(a) => {
            let size = ctx
                .resource(&a.cap)
                .map(Size::Fixed)
                .unwrap_or(Size::Dynamic);
            ctx.add(e, alloc, "arena", Ty::Arena, Some(size), out);
            spend_expr(&a.cap, ctx, out);
            spend_expr(&a.site, ctx, out);
            spend_in(&a.body.statements, ctx, out);
        }
        ExprKind::Block(b) => spend_in(&b.statements, ctx, out),
        ExprKind::ChainCall { base, block, .. } => {
            spend_expr(base, ctx, out);
            spend_in(&block.body.statements, ctx, out);
        }
        ExprKind::SearchCall { base, op, head, .. } => {
            if *op == SearchOp::Find {
                ctx.place_read(e, out);
            }
            spend_expr(base, ctx, out);
            match &**head {
                SearchHead::Arg(e) => {
                    if !matches!(&e.kind, ExprKind::Name(_))
                        || ctx.resolution.use_at(e.span).is_some()
                    {
                        spend_expr(e, ctx, out);
                    }
                }
                SearchHead::Pattern { pattern, .. } => {
                    pattern.visit_exprs(&mut |e| spend_expr(e, ctx, out));
                }
                SearchHead::Bind { pattern, cond, .. } => {
                    pattern.visit_exprs(&mut |e| spend_expr(e, ctx, out));
                    spend_expr(cond, ctx, out);
                }
            }
        }
        ExprKind::Create { name, args } => {
            ctx.add(e, alloc, "cell", ctx.ty(e), None, out);
            ctx.defaults(e, name, &[], out);
            for a in args {
                spend_expr(a, ctx, out);
            }
        }
        ExprKind::Int(_)
        | ExprKind::Dec(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Char(_)
        | ExprKind::Empty => {}
        ExprKind::Fn(f) => {
            if f.captures.is_empty() {
                return;
            }
            let size = f.captures.iter().try_fold(8u64, |acc, c| {
                let slot = ctx
                    .ty_at(c.span)
                    .and_then(|ty| ctx.layout.slot_size(&ty))?;
                acc.checked_add(slot)
            });
            ctx.add(
                e,
                alloc,
                "closure",
                ctx.ty(e),
                Some(size.map_or(Size::Unknown, Size::Fixed)),
                out,
            );
            for c in &f.captures {
                if c.copy {
                    if let Some(ty) = ctx.ty_at(c.span) {
                        ctx.add_at(
                            c.span,
                            SpendKind::Copy,
                            "copy",
                            ty,
                            None,
                            out,
                        );
                    }
                } else {
                    ctx.place_read_at(c.name_span, out);
                }
            }
        }
    }
}
