use crate::{ConstScalars, Layout, Size, Ty};
use lang_diagnostics::{codes, Sink, Span};
use lang_tree::{
    ArenaExpr, BindingId, Expr, ExprKind, Program, Resolution,
    SearchHead, Stmt, StrPart,
};
use std::collections::HashMap;

pub(crate) fn integer(e: &Expr) -> Option<u64> {
    let ExprKind::Int(text) = &e.kind else {
        return None;
    };
    let text = text.replace('_', "");
    for (prefix, radix) in [("0x", 16), ("0b", 2), ("0o", 8)] {
        if let Some(digits) = text.strip_prefix(prefix) {
            return u64::from_str_radix(digits, radix).ok();
        }
    }
    text.parse().ok()
}

pub(crate) fn check(
    program: &Program,
    typed: &HashMap<(u32, u32, u32), Ty>,
    sink: &mut Sink,
) {
    check_constants(program, typed, &ConstScalars::new(), sink);
}

pub fn check_constants(
    program: &Program,
    typed: &HashMap<(u32, u32, u32), Ty>,
    constants: &ConstScalars,
    sink: &mut Sink,
) {
    let ctx = Capacity {
        typed,
        constants,
        layout: Layout::new(program),
        resolution: Resolution::resolve(program),
    };
    let mut visit = |e: &Expr| {
        if let ExprKind::Arena(a) = &e.kind {
            ctx.arena(a, e.span, sink);
        }
        if let ExprKind::MethodCall { base, name, .. } = &e.kind {
            if matches!(ctx.ty(base), Some(Ty::Arena))
                && matches!(name.as_str(), "alloc" | "alloc_zeroed")
            {
                if let Some(Ty::Span(t) | Ty::MutSpan(t)) = ctx.ty(e) {
                    if ctx.layout.size_of(t) == Size::Unknown {
                        sink.error(
                            codes::E5008,
                            format!(
                                "size of `{}` for placement in an \
                             arena is not proven",
                                t.name()
                            ),
                            e.span,
                        );
                    }
                }
            }
        }
        None
    };
    for (_, b) in crate::bodies(program) {
        crate::first_where(&b.statements, &mut visit);
    }
    for t in &program.tests {
        crate::first_where(&t.body.statements, &mut visit);
    }
    for c in &program.consts {
        crate::expr_where(&c.value, &mut visit);
    }
    for d in &program.types {
        for f in &d.fields {
            if let Some(e) = &f.default {
                crate::expr_where(e, &mut visit);
            }
        }
    }
}

struct Capacity<'a> {
    typed: &'a HashMap<(u32, u32, u32), Ty>,
    constants: &'a ConstScalars,
    layout: Layout,
    resolution: Resolution,
}

impl Capacity<'_> {
    fn ty(&self, e: &Expr) -> Option<&Ty> {
        self.typed.get(&(e.span.file, e.span.start, e.span.end))
    }

    fn arena(&self, a: &ArenaExpr, span: Span, sink: &mut Sink) {
        let Some(cap) = crate::const_scalars::resource(
            &a.cap,
            self.constants,
            &self.resolution,
        ) else {
            return;
        };
        let Some(binding) =
            self.resolution.declared_at(a.binding_span, &a.binding)
        else {
            return;
        };
        let used = self.block(&a.body.statements, binding);
        if used > u128::from(cap) {
            sink.error(
                codes::E5009,
                format!(
                    "arena capacity {cap} bytes is less than \
                 placements: at least {used} bytes required"
                ),
                span,
            );
        }
    }

    fn block(&self, statements: &[Stmt], arena: BindingId) -> u128 {
        let mut used = 0u128;
        for s in statements {
            used = used.saturating_add(match s {
                Stmt::Let(l) => self.expr(&l.value, arena),
                Stmt::Expr(e)
                | Stmt::Discard(e)
                | Stmt::Post(e)
                | Stmt::Drain(e)
                | Stmt::Emit(e)
                | Stmt::Assert(e)
                | Stmt::Invariant(e) => self.expr(e, arena),
                Stmt::Assign(a) if exits(s) => 0,
                Stmt::Assign(a) => {
                    let deref_cost = a
                        .deref
                        .as_ref()
                        .map_or(0, |p| self.expr(p, arena));
                    self.expr(&a.value, arena)
                        .saturating_add(deref_cost)
                        .saturating_add(
                            a.path
                                .iter()
                                .map(|p| match p {
                                    lang_tree::Step::Index(e) => {
                                        self.expr(e, arena)
                                    }
                                    lang_tree::Step::Field { .. } => 0,
                                })
                                .sum::<u128>(),
                        )
                }
                Stmt::Return(r) => r
                    .value
                    .as_ref()
                    .map(|e| self.expr(e, arena))
                    .unwrap_or(0),
                Stmt::If(i) if expression_exit(&i.cond) => 0,
                Stmt::If(i) => {
                    let yes =
                        self.block(&i.then_block.statements, arena);
                    let no = i
                        .else_block
                        .as_ref()
                        .map(|b| self.block(&b.statements, arena))
                        .unwrap_or(0);
                    let branch = match &i.cond.kind {
                        ExprKind::Bool(true) => yes,
                        ExprKind::Bool(false) => no,
                        _ => yes.min(no),
                    };
                    self.expr(&i.cond, arena).saturating_add(branch)
                }
                Stmt::While(w) => self.expr(&w.cond, arena),
                Stmt::Undo(_) => 0,
                Stmt::For(f) => self.expr(&f.source, arena),
                Stmt::Break(_) | Stmt::Continue(_) => 0,
                Stmt::Fn(_) => 0,
            });
            if exits(s) {
                break;
            }
        }
        used
    }

    fn expr(&self, e: &Expr, arena: BindingId) -> u128 {
        if expression_exit(e) {
            return 0;
        }
        let many = |xs: &[Expr]| {
            xs.iter().map(|x| self.expr(x, arena)).sum::<u128>()
        };
        match &e.kind {
            ExprKind::MethodCall {
                base, name, args, ..
            } => {
                let mut used = self.expr(base, arena) + many(args);
                if self.resolution.use_at(base.span) == Some(arena) {
                    if let Some(Ty::Span(t) | Ty::MutSpan(t)) =
                        self.ty(e)
                    {
                        let unit =
                            self.layout.least(t).map(|n| n.max(1));
                        let cost = match name.as_str() {
                            "alloc_zeroed" => unit
                                .zip(args.first().and_then(|e| {
                                    crate::const_scalars::integer(
                                        e,
                                        self.constants,
                                        &self.resolution,
                                    )
                                }))
                                .map(|(n, count)| {
                                    u128::from(n) * u128::from(count)
                                }),
                            "alloc" => {
                                unit.map(u128::from).or_else(|| {
                                    args.first()
                                        .and_then(|e| {
                                            self.placement_bytes(e)
                                        })
                                        .map(|n| u128::from(n.max(1)))
                                })
                            }
                            _ => None,
                        };
                        used = used.saturating_add(cost.unwrap_or(0));
                    }
                }
                used
            }
            ExprKind::CallValue { callee, args } => {
                self.expr(callee, arena) + many(args)
            }
            ExprKind::Call { args, .. }
            | ExprKind::Create { args, .. }
            | ExprKind::ListLit(args) => many(args),
            ExprKind::Range { start, end } => {
                self.expr(start, arena)
                    + end.as_ref().map_or(0, |e| self.expr(e, arena))
            }
            ExprKind::Binary { op, left, right } => {
                let lhs = self.expr(left, arena);
                if matches!(
                    op,
                    lang_tree::BinOp::And | lang_tree::BinOp::Or
                ) {
                    lhs
                } else {
                    lhs + self.expr(right, arena)
                }
            }
            ExprKind::Unary { value, .. } => self.expr(value, arena),
            ExprKind::Index { base, at } => {
                self.expr(base, arena) + self.expr(at, arena)
            }
            ExprKind::Within { at, list } => {
                self.expr(at, arena) + self.expr(list, arena)
            }
            ExprKind::Member { base, .. } => self.expr(base, arena),
            ExprKind::Maybe { base, .. } => self.expr(base, arena),
            ExprKind::StructLit { fields, .. }
            | ExprKind::VariantLit { fields, .. } => fields
                .iter()
                .map(|(_, _, e)| self.expr(e, arena))
                .sum(),
            ExprKind::Str(parts) => parts
                .iter()
                .map(|p| match p {
                    StrPart::Expr(e) => self.expr(e, arena),
                    StrPart::Text(_) | StrPart::Why(_) => 0,
                })
                .sum(),
            ExprKind::Chain { first, .. } => self.expr(first, arena),
            ExprKind::Match(m) => {
                self.expr(&m.scrutinee, arena)
                    + m.arms
                        .iter()
                        .map(|a| self.expr(&a.value, arena))
                        .min()
                        .unwrap_or(0)
            }
            ExprKind::Ask(x) => self.expr(x, arena),
            ExprKind::OrReturn { base } => self.expr(base, arena),
            ExprKind::Arena(a) => {
                self.expr(&a.cap, arena)
                    + self.expr(&a.site, arena)
                    + self.block(&a.body.statements, arena)
            }
            ExprKind::Block(b) => self.block(&b.statements, arena),
            ExprKind::ChainCall { base, .. } => self.expr(base, arena),
            ExprKind::SearchCall { base, head, .. } => {
                let inner = match &**head {
                    SearchHead::Arg(e) => self.expr(e, arena),
                    SearchHead::Pattern { pattern, .. } => {
                        let mut sum = 0;
                        pattern.visit_exprs(&mut |e| {
                            sum += self.expr(e, arena);
                        });
                        sum
                    }
                    SearchHead::Bind { .. } => 0,
                };
                self.expr(base, arena) + inner
            }
            ExprKind::Int(_)
            | ExprKind::Dec(_)
            | ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::Char(_)
            | ExprKind::Name(_)
            | ExprKind::Empty
            | ExprKind::Fn(_) => 0,
        }
    }

    fn placement_bytes(&self, e: &Expr) -> Option<u64> {
        if let Some(crate::ConstScalar::TextBytes(n)) =
            crate::const_scalars::known(
                e,
                self.constants,
                &self.resolution,
            )
        {
            return Some(*n);
        }
        match &e.kind {
            ExprKind::Str(parts) => {
                parts.iter().try_fold(0u64, |n, p| match p {
                    StrPart::Text(t) => n.checked_add(t.len() as u64),
                    StrPart::Expr(_) | StrPart::Why(_) => None,
                })
            }
            _ => None,
        }
    }
}

fn exits(s: &Stmt) -> bool {
    exits_in(s, false)
}

fn exits_in(s: &Stmt, in_loop: bool) -> bool {
    match s {
        Stmt::Return(_) => true,
        Stmt::Break(_) | Stmt::Continue(_) => !in_loop,
        Stmt::If(i) => {
            expression_exit_in(&i.cond, in_loop)
                || i.then_block
                    .statements
                    .iter()
                    .any(|s| exits_in(s, in_loop))
                || i.else_block.as_ref().is_some_and(|b| {
                    b.statements
                        .iter()
                        .any(|s| exits_in(s, in_loop))
                })
        }
        Stmt::While(w) => {
            expression_exit_in(&w.cond, in_loop)
                || w.body
                    .statements
                    .iter()
                    .any(|s| exits_in(s, true))
        }
        Stmt::Undo(_) => false,
        Stmt::For(f) => {
            expression_exit_in(&f.source, in_loop)
                || f.body
                    .statements
                    .iter()
                    .any(|s| exits_in(s, true))
        }
        Stmt::Let(l) => expression_exit_in(&l.value, in_loop),
        Stmt::Assign(a) => {
            expression_exit_in(&a.value, in_loop)
                || a.deref
                    .as_ref()
                    .is_some_and(|p| expression_exit_in(p, in_loop))
                || a.path.iter().any(|p| match p {
                    lang_tree::Step::Index(e) => {
                        expression_exit_in(e, in_loop)
                    }
                    lang_tree::Step::Field { .. } => false,
                })
        }
        Stmt::Expr(e)
        | Stmt::Discard(e)
        | Stmt::Post(e)
        | Stmt::Drain(e)
        | Stmt::Emit(e)
        | Stmt::Assert(e)
        | Stmt::Invariant(e) => expression_exit_in(e, in_loop),
        Stmt::Fn(_) => false,
    }
}

fn expression_exit(e: &Expr) -> bool {
    expression_exit_in(e, false)
}

fn expression_exit_in(e: &Expr, in_loop: bool) -> bool {
    let mut found = false;
    crate::expr_where(e, &mut |e| {
        match &e.kind {
            ExprKind::OrReturn { .. } => found = true,
            ExprKind::Block(b) => {
                found |= b
                    .statements
                    .iter()
                    .any(|s| exits_in(s, in_loop));
            }
            ExprKind::Arena(a) => {
                found |= a
                    .body
                    .statements
                    .iter()
                    .any(|s| exits_in(s, in_loop));
            }
            ExprKind::ChainCall { block, .. } => {
                found |= block
                    .body
                    .statements
                    .iter()
                    .any(|s| exits_in(s, in_loop));
            }
            _ => {}
        }
        None
    });
    found
}
