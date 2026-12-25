use std::cell::RefCell;
use std::collections::HashMap;

use crate::{expression_types, ConstScalars, Layout, Size, Ty};

#[path = "cost_walk.rs"]
mod walk;
use lang_diagnostics::Span;
use lang_tree::{
    walk as tree_walk, BindingKind, Expr, ExprKind, Program, Resolution,
    SearchOp, Stmt, TypeDecl, TypeKind,
};
use walk::{spend_expr, spend_in};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SearchWalk {
    pub span: Span,
    pub op: SearchOp,
}

pub fn search_walks(program: &Program) -> Vec<SearchWalk> {
    let mut out = Vec::new();
    let mut collect = |e: &Expr| {
        if let ExprKind::SearchCall { op, .. } = &e.kind {
            out.push(SearchWalk {
                span: e.span,
                op: *op,
            });
        }
    };
    for f in &program.functions {
        tree_walk::statements_with(&f.body.statements, &mut collect);
    }
    for d in &program.types {
        if let Some(m) = &d.make {
            tree_walk::statements_with(&m.body.statements, &mut collect);
        }
        for m in &d.methods {
            tree_walk::statements_with(&m.body.statements, &mut collect);
        }
    }
    for t in &program.tests {
        tree_walk::statements_with(&t.body.statements, &mut collect);
    }
    out.sort_by_key(|w| (w.span.file, w.span.start));
    out
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SpendKind {
    Allocation,
    Copy,
    Indirection,
}

impl SpendKind {
    pub fn requests_memory(self) -> bool {
        matches!(self, Self::Allocation | Self::Copy)
    }
}

#[derive(Debug, Clone)]
pub struct Spend {
    pub span: Span,
    pub what: &'static str,
    pub kind: SpendKind,
    pub ty: Ty,
    pub size: Size,
    pub declared: Option<(TypeKind, Span)>,
}

pub fn spending(program: &Program) -> Vec<Spend> {
    spending_with_constants(
        program,
        &expression_types(program),
        &ConstScalars::new(),
    )
}

pub fn spending_with_constants(
    program: &Program,
    typed: &crate::Types,
    constants: &ConstScalars,
) -> Vec<Spend> {
    let mut ctx = Cost::with_types(program, typed.clone());
    ctx.constants = constants.clone();
    let mut out = Vec::new();
    for f in &program.functions {
        spend_in(&f.body.statements, &ctx, &mut out);
    }
    for d in &program.types {
        if let Some(m) = &d.make {
            spend_in(&m.body.statements, &ctx, &mut out);
        }
        for m in &d.methods {
            spend_in(&m.body.statements, &ctx, &mut out);
        }
    }
    for t in &program.tests {
        spend_in(&t.body.statements, &ctx, &mut out);
    }
    let mut anonymous = Vec::new();
    tree_walk::expressions(program, &mut |e| {
        if let ExprKind::Fn(f) = &e.kind {
            anonymous.push(&f.function.body);
        }
    });
    for body in anonymous {
        spend_in(&body.statements, &ctx, &mut out);
    }
    out.sort_by_key(|s| (s.span.file, s.span.start));
    out
}

pub fn spending_in(
    statements: &[Stmt],
    program: &Program,
) -> Vec<Spend> {
    spending_in_with(statements, &Cost::of(program))
}

pub(super) fn spending_in_with(
    statements: &[Stmt],
    ctx: &Cost,
) -> Vec<Spend> {
    let mut out = Vec::new();
    spend_in(statements, ctx, &mut out);
    out.sort_by_key(|s| (s.span.file, s.span.start));
    out
}

pub(super) struct Cost<'a> {
    types: HashMap<&'a str, &'a TypeDecl>,
    typed: HashMap<(u32, u32, u32), Ty>,
    layout: Layout,
    constants: ConstScalars,
    pub(super) resolution: Resolution,
    unfolding: RefCell<Vec<*const Expr>>,
}

impl<'a> Cost<'a> {
    fn of(program: &'a Program) -> Self {
        Self::with_types(program, expression_types(program))
    }

    pub(super) fn with_types(
        program: &'a Program,
        typed: HashMap<(u32, u32, u32), Ty>,
    ) -> Self {
        Self {
            types: program
                .types
                .iter()
                .map(|d| (d.name.as_str(), d))
                .collect(),
            typed,
            layout: Layout::new(program),
            constants: ConstScalars::new(),
            resolution: Resolution::resolve(program),
            unfolding: RefCell::new(Vec::new()),
        }
    }

    pub(super) fn ty(&self, e: &Expr) -> Ty {
        self.typed
            .get(&(e.span.file, e.span.start, e.span.end))
            .cloned()
            .unwrap_or_else(|| Ty::Var("?".into()))
    }

    pub(super) fn ty_at(&self, span: Span) -> Option<Ty> {
        self.typed
            .get(&(span.file, span.start, span.end))
            .cloned()
    }

    pub(super) fn callback(&self, e: &Expr) -> Option<crate::FnType> {
        let ty = match &e.kind {
            ExprKind::CallValue { callee, .. } => self.ty(callee),
            ExprKind::Call { callee, .. } => {
                let head = self.resolution.local_call(callee, e.span)?;
                let id = self.resolution.use_at(head.span)?;
                if self.resolution.binding(id)?.kind == BindingKind::Function {
                    return None;
                }
                self.ty(&head)
            }
            _ => return None,
        };
        match ty {
            Ty::Fn(sig) => Some(sig),
            _ => None,
        }
    }

    pub(super) fn integer(&self, e: &Expr) -> Option<u64> {
        crate::const_scalars::integer(
            e,
            &self.constants,
            &self.resolution,
        )
    }

    pub(super) fn resource(&self, e: &Expr) -> Option<u64> {
        crate::const_scalars::resource(
            e,
            &self.constants,
            &self.resolution,
        )
    }

    fn shared(&self, ty: &Ty) -> bool {
        match ty {
            Ty::Str | Ty::List(_) | Ty::Map(_, _) | Ty::Cell(_) => {
                true
            }
            Ty::Data(n, _) => self
                .types
                .get(n.as_str())
                .is_some_and(|d| d.kind != TypeKind::Struct),
            Ty::Optional(t) => self.shared(t),
            _ => false,
        }
    }

    fn declared(&self, ty: &Ty) -> Option<(TypeKind, Span)> {
        match ty {
            Ty::Data(n, _) => self
                .types
                .get(n.as_str())
                .filter(|d| d.kind != TypeKind::Struct)
                .map(|d| (d.kind, d.name_span)),
            Ty::Optional(t) => self.declared(t),
            _ => None,
        }
    }

    fn add(
        &self,
        e: &Expr,
        kind: SpendKind,
        what: &'static str,
        ty: Ty,
        size: Option<Size>,
        out: &mut Vec<Spend>,
    ) {
        self.add_at(e.span, kind, what, ty, size, out);
    }

    fn add_at(
        &self,
        span: lang_diagnostics::Span,
        kind: SpendKind,
        what: &'static str,
        ty: Ty,
        size: Option<Size>,
        out: &mut Vec<Spend>,
    ) {
        let size = size.unwrap_or_else(|| self.layout.size_of(&ty));
        let declared = self.declared(&ty);
        out.push(Spend {
            span,
            what,
            kind,
            ty,
            size,
            declared,
        });
    }

    fn place_read(&self, e: &Expr, out: &mut Vec<Spend>) {
        self.place_read_at(e.span, out);
    }

    fn place_read_at(
        &self,
        span: lang_diagnostics::Span,
        out: &mut Vec<Spend>,
    ) {
        let key = (span.file, span.start, span.end);
        let Some(ty) = self.typed.get(&key).cloned() else {
            return;
        };
        if self.shared(&ty) {
            self.add_at(
                span,
                SpendKind::Indirection,
                "indirection",
                ty,
                None,
                out,
            );
        }
    }

    fn defaults(
        &self,
        e: &Expr,
        name: &str,
        written: &[(String, Span, Expr)],
        out: &mut Vec<Spend>,
    ) {
        if let Some(d) = self.types.get(name) {
            for field in &d.fields {
                if written.iter().any(|(n, _, _)| n == &field.name) {
                    continue;
                }
                if let Some(def) = &field.default {
                    let key: *const Expr = def;
                    if self.unfolding.borrow().contains(&key) {
                        continue;
                    }
                    self.unfolding.borrow_mut().push(key);
                    let mut inner = Vec::new();
                    spend_expr(def, self, &mut inner);
                    self.unfolding.borrow_mut().pop();
                    for mut hidden in inner {
                        hidden.span = e.span;
                        out.push(hidden);
                    }
                }
            }
        }
    }
}
