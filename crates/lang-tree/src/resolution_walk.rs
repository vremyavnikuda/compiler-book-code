use super::*;

pub(super) fn resolve(program: &Program) -> Resolution {
    let cell_types: BTreeSet<String> = program
        .types
        .iter()
        .filter(|t| t.kind == TypeKind::Cell)
        .map(|t| t.name.clone())
        .collect();
    let mut r = Resolver {
        table: Resolution::default(),
        frames: Vec::new(),
        floors: Vec::new(),
        symbols: BTreeSet::new(),
        cell_types,
    };
    r.open(Span::new(0, 0, 0));
    r.table.functions.extend(program.functions.iter().map(|f| f.name.clone()));
    r.symbols.extend(r.table.functions.iter().cloned());
    r.symbols
        .extend(program.types.iter().map(|t| t.name.clone()));
    r.symbols
        .extend(program.enums.iter().map(|e| e.name.clone()));
    r.symbols.extend(["Thread", "Scope"].map(str::to_owned));
    for c in &program.consts {
        r.declare(&c.name, c.name_span, BindingKind::Constant);
    }
    for c in &program.consts {
        r.expr(&c.value);
    }
    for f in &program.functions {
        r.function(&f.params, &f.requires, &f.body, None);
        if !f.requires.is_empty() {
            let entry = Entry {
                params: f
                    .params
                    .iter()
                    .map(|p| (p.name.clone(), p.name_span))
                    .collect(),
                conditions: f.requires.clone(),
            };
            r.table.note_entry(&f.name, entry);
        }
    }
    for t in &program.types {
        for field in &t.fields {
            if let Some(e) = &field.default {
                r.expr(e);
            }
        }
        if let Some(m) = &t.make {
            r.function(&m.params, &[], &m.body, None);
        }
        for m in &t.methods {
            r.function(&m.params, &[], &m.body, Some(m.name_span));
        }
    }
    for e in &program.enums {
        for v in &e.variants {
            for field in &v.fields {
                if let Some(e) = &field.default {
                    r.expr(e);
                }
            }
        }
    }
    for t in &program.tests {
        r.function(&[], &[], &t.body, None);
    }
    r.table
}

struct Resolver {
    table: Resolution,
    frames: Vec<(ScopeId, BTreeMap<String, BindingId>)>,
    floors: Vec<usize>,
    symbols: BTreeSet<String>,
    cell_types: BTreeSet<String>,
}

impl Resolver {
    fn is_cell_type(&self, ty: &TypeExpr) -> bool {
        let name = match &ty.ungrouped().kind {
            TypeExprKind::Named { name, args, .. } => match args.as_slice() {
                [] => Some(name.as_str()),
                [inner] if name == "Cell" => inner.plain_name(),
                _ => None,
            },
            _ => None,
        };
        name.is_some_and(|name| self.cell_types.contains(name))
    }

    fn mark_cell_type(&mut self, id: BindingId, ty: &TypeExpr) {
        if self.is_cell_type(ty) {
            self.table.cell_owners.insert(id);
        } else if let TypeExprKind::Optional(inner) = &ty.kind
            && self.is_cell_type(inner)
        {
            self.table.optional_cell_owners.insert(id);
        }
    }
    fn open(&mut self, span: Span) {
        let id = ScopeId(self.table.scopes.len() as u32);
        let parent = self.frames.last().map(|f| f.0);
        self.table.scopes.push(ScopeInfo { id, parent, span });
        self.table.block_scopes.insert(site(span), id);
        self.frames.push((id, BTreeMap::new()));
    }
    fn close(&mut self) {
        self.frames.pop();
    }
    fn declare(
        &mut self,
        name: &str,
        span: Span,
        kind: BindingKind,
    ) -> BindingId {
        let id = BindingId(self.table.bindings.len() as u32 + 1);
        let frame = self
            .frames
            .last_mut()
            .expect("resolver always has a root scope");
        self.table.bindings.push(BindingInfo {
            id,
            name: name.into(),
            span,
            scope: frame.0,
            kind,
        });
        self.table
            .declarations
            .insert((site(span), name.into()), id);
        frame.1.insert(name.into(), id);
        id
    }
    fn name(&mut self, name: &str, span: Span) {
        let floor = self.floors.last().copied();
        let found = self
            .frames
            .iter()
            .enumerate()
            .rev()
            .filter(|(i, _)| match floor {
                None => true,
                Some(floor) => *i >= floor || *i == 0,
            })
            .find_map(|(_, f)| f.1.get(name))
            .copied();
        if let Some(id) = found {
            self.table.uses.insert(site(span), id);
        } else if self.symbols.contains(name) {
            self.table.symbols.insert(site(span));
        }
    }

    fn nested_function(&mut self, f: &Function) {
        let outer = self
            .frames
            .len()
            .checked_sub(1)
            .expect("resolver always has a root scope");
        self.open(f.body.span);
        self.floors.push(self.frames.len() - 1);
        let id = self.declare(&f.name, f.name_span, BindingKind::Function);
        self.frames[outer].1.insert(f.name.clone(), id);
        for p in &f.params {
            self.declare(&p.name, p.name_span, BindingKind::Parameter);
        }
        self.statements(&f.body.statements);
        self.floors.pop();
        self.close();
    }
    fn anonymous_function(&mut self, f: &Anonymous) {
        for c in &f.captures {
            self.name(&c.name, c.name_span);
        }
        self.open(f.function.body.span);
        self.floors.push(self.frames.len() - 1);
        for c in &f.captures {
            self.declare(&c.name, c.name_span, BindingKind::Capture);
        }
        for p in &f.function.params {
            self.declare(&p.name, p.name_span, BindingKind::Parameter);
        }
        self.statements(&f.function.body.statements);
        self.floors.pop();
        self.close();
    }
    fn function(
        &mut self,
        params: &[Param],
        requires: &[Expr],
        body: &Block,
        receiver: Option<Span>,
    ) {
        self.open(body.span);
        if let Some(span) = receiver {
            self.declare("state", span, BindingKind::Receiver);
        }
        for p in params {
            self.declare(&p.name, p.name_span, BindingKind::Parameter);
        }
        for c in requires {
            self.expr(c);
        }
        self.statements(&body.statements);
        self.close();
    }
    fn branch(&mut self, body: &Block) {
        self.open(body.span);
        self.statements(&body.statements);
        self.close();
    }
    fn statements(&mut self, statements: &[Stmt]) {
        for s in statements {
            match s {
                Stmt::Let(l) => {
                    self.expr(&l.value);
                    let id = self.declare(
                        &l.name,
                        l.name_span,
                        BindingKind::Local,
                    );
                    self.mark_cell_type(id, &l.ty);
                }
                Stmt::Fn(f) => self.nested_function(f),
                Stmt::Assign(a) => {
                    if let Some(ptr) = &a.deref {
                        self.expr(ptr);
                    } else {
                        self.name(&a.name, a.name_span);
                    }
                    for step in &a.path {
                        if let Step::Index(e) = step {
                            self.expr(e);
                        }
                    }
                    self.expr(&a.value);
                }
                Stmt::Expr(e)
                | Stmt::Discard(e)
                | Stmt::Drain(e)
                | Stmt::Emit(e)
                | Stmt::Post(e)
                | Stmt::Assert(e)
                | Stmt::Invariant(e) => self.expr(e),
                Stmt::If(i) => {
                    self.expr(&i.cond);
                    self.branch(&i.then_block);
                    if let Some(b) = &i.else_block {
                        self.branch(b);
                    }
                }
                Stmt::While(w) => {
                    self.expr(&w.cond);
                    self.branch(&w.body);
                }
                Stmt::Undo(b) => self.branch(b),
                Stmt::For(f) => {
                    self.expr(&f.source);
                    self.open(f.body.span);
                    self.declare(
                        &f.name,
                        f.name_span,
                        BindingKind::Iteration,
                    );
                    self.statements(&f.body.statements);
                    self.close();
                }
                Stmt::Return(r) => {
                    if let Some(e) = &r.value {
                        self.expr(e);
                    }
                }
                Stmt::Break(_) | Stmt::Continue(_) => {}
            }
        }
    }
    fn pattern(&mut self, pattern: &Pattern, kind: BindingKind) {
        match pattern {
            Pattern::Literal(e) => self.expr(e),
            Pattern::Range { start, end, .. } => {
                self.expr(start);
                if let Some(end) = end {
                    self.expr(end);
                }
            }
            Pattern::Bind { name, span } => {
                self.declare(name, *span, kind);
            }
            Pattern::Record { fields, .. } => {
                for f in fields {
                    self.pattern(&f.pattern, kind);
                }
            }
            Pattern::VariantWith { base, args, .. } => {
                self.expr(base);
                for a in args {
                    self.pattern(a, kind);
                }
            }
            Pattern::Typed {
                name,
                name_span,
                ty,
                ..
            } => {
                let id = self.declare(name, *name_span, kind);
                self.mark_cell_type(id, ty);
            }
            Pattern::Wildcard | Pattern::Absent(_) => {}
        }
    }
    fn expr(&mut self, e: &Expr) {
        match &e.kind {
            ExprKind::Name(name) => self.name(name, e.span),
            ExprKind::Str(parts) => {
                for p in parts {
                    if let StrPart::Expr(e) = p {
                        self.expr(e);
                    }
                }
            }
            ExprKind::Unary { value, .. } | ExprKind::Ask(value) => {
                self.expr(value)
            }
            ExprKind::Member { base, .. } => self.expr(base),
            ExprKind::Binary { left, right, .. } => {
                self.expr(left);
                self.expr(right);
            }
            ExprKind::Within { at, list } => {
                self.expr(at);
                self.expr(list);
            }
            ExprKind::Index { base, at } => {
                self.expr(base);
                self.expr(at);
            }
            ExprKind::Chain { first, rest } => {
                self.expr(first);
                for (_, e) in rest {
                    self.expr(e);
                }
            }
            ExprKind::Call { callee, args, .. } => {
                self.name(callee, Expr::call_head(callee, e.span).span);
                for arg in args {
                    self.expr(arg);
                }
            }
            ExprKind::Create { args, .. }
            | ExprKind::ListLit(args) => {
                for e in args {
                    self.expr(e);
                }
            }
            ExprKind::Range { start, end } => {
                self.expr(start);
                if let Some(end) = end {
                    self.expr(end);
                }
            }
            ExprKind::CallValue { callee: base, args }
            | ExprKind::MethodCall { base, args, .. } => {
                self.expr(base);
                for e in args {
                    self.expr(e);
                }
            }
            ExprKind::Fn(f) => self.anonymous_function(f),
            ExprKind::Maybe { base, .. }
            | ExprKind::OrReturn { base } => self.expr(base),
            ExprKind::VariantLit { base, fields, .. } => {
                self.expr(base);
                for (_, _, e) in fields {
                    self.expr(e);
                }
            }
            ExprKind::StructLit { fields, .. } => {
                for (_, _, e) in fields {
                    self.expr(e);
                }
            }
            ExprKind::Arena(a) => {
                self.expr(&a.cap);
                self.expr(&a.site);
                self.open(a.body.span);
                self.declare(
                    &a.binding,
                    a.binding_span,
                    BindingKind::Arena,
                );
                self.statements(&a.body.statements);
                self.close();
            }
            ExprKind::Block(b) => {
                self.open(b.span);
                self.statements(&b.statements);
                self.close();
            }
            ExprKind::ChainCall {
                base, op, block, ..
            } => {
                self.expr(base);
                let yields_cell = *op == ChainOp::Then
                    && match &base.kind {
                        ExprKind::Create { .. } => true,
                        ExprKind::Name(_) => self
                            .table
                            .use_at(base.span)
                            .is_some_and(|id| {
                                self.table.is_optional_cell_owner(id)
                            }),
                        _ => false,
                    };
                self.open(block.body.span);
                for (i, (name, at)) in block.params.iter().enumerate() {
                    let id =
                        self.declare(name, *at, BindingKind::BlockParam);
                    if i == 0 && yields_cell {
                        self.table.cell_owners.insert(id);
                    }
                }
                self.statements(&block.body.statements);
                self.close();
            }
            ExprKind::SearchCall { base, head, .. } => {
                self.expr(base);
                match &**head {
                    SearchHead::Arg(e) => self.expr(e),
                    SearchHead::Pattern { pattern, .. } => {
                        self.pattern(pattern, BindingKind::BlockParam);
                    }
                    SearchHead::Bind { pattern, cond, .. } => {
                        self.open(cond.span);
                        self.pattern(pattern, BindingKind::BlockParam);
                        self.expr(cond);
                        self.close();
                    }
                }
            }
            ExprKind::Match(m) => {
                self.expr(&m.scrutinee);
                for a in &m.arms {
                    self.open(a.span);
                    self.pattern(
                        &a.pattern,
                        BindingKind::PatternBinding,
                    );
                    self.expr(&a.value);
                    self.close();
                }
            }
            ExprKind::Int(_)
            | ExprKind::Dec(_)
            | ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::Char(_)
            | ExprKind::Empty => {}
        }
    }
}
