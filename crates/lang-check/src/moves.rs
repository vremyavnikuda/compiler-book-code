use crate::{
    first_where, moves_whole, reaches, Checker, Ty, TypeInfo,
};
use lang_diagnostics::{codes, Diagnostic, Sink, Span};
use lang_tree::{
    BindingId, Block, ChainOp, Expr, ExprKind, LetStmt,
    Pattern, Program, Resolution, SearchHead, SearchOp, Step, Stmt, StrPart,
    TypeKind, UnOp,
};
use std::collections::{HashMap, HashSet};

#[derive(Clone, Copy, PartialEq, Eq)]
enum Hand {
    Read,
    Give,
}
struct GiveCheck<'a> {
    typed: &'a HashMap<(u32, u32, u32), Ty>,
    resolution: &'a Resolution,
    types: &'a HashMap<String, TypeInfo>,
    payloads: &'a HashMap<String, Vec<(String, Ty)>>,
    said: HashSet<(u32, u32, u32)>,
    walks: HashSet<(u32, u32, u32)>,
    loans: Vec<Loan>,
    call_loans: Vec<TempLoan>,
    lent_said: HashSet<(u32, u32, u32)>,
    walking: Vec<Walk>,
    letters: HashSet<(u32, u32, u32)>,
    cell: bool,
    leaving: bool,
    looking: HashSet<BindingId>,
    in_capture_list: bool,
    undo_names: Vec<(BindingId, Span)>,
}

#[derive(Clone)]
struct Moved {
    path: Vec<String>,
    span: Span,
    text: String,
}

type Given = HashMap<BindingId, Vec<Moved>>;

pub(crate) fn check_given(
    program: &Program,
    typed: &HashMap<(u32, u32, u32), Ty>,
    resolution: &Resolution,
    types: &HashMap<String, TypeInfo>,
    payloads: &HashMap<String, Vec<(String, Ty)>>,
    sink: &mut Sink,
) {
    let mut m = GiveCheck {
        typed,
        resolution,
        types,
        payloads,
        said: HashSet::new(),
        walks: HashSet::new(),
        loans: Vec::new(),
        call_loans: Vec::new(),
        lent_said: HashSet::new(),
        walking: Vec::new(),
        letters: HashSet::new(),
        cell: false,
        leaving: false,
        looking: HashSet::new(),
        in_capture_list: false,
        undo_names: Vec::new(),
    };
    let mut bodies: Vec<(&Block, bool)> = Vec::new();
    for f in &program.functions {
        bodies.push((&f.body, false));
    }
    for d in &program.types {
        if let Some(make) = &d.make {
            bodies.push((&make.body, false));
        }
        for method in &d.methods {
            bodies.push((&method.body, d.kind == TypeKind::Cell));
        }
    }
    for t in &program.tests {
        bodies.push((&t.body, false));
    }
    for f in crate::nested_functions(program) {
        bodies.push((&f.body, false));
    }
    for (body, cell) in bodies {
        m.cell = cell;
        m.loans = loans_in(body, resolution, typed);
        m.call_loans.clear();
        let mut given = Given::new();
        m.block(body, &mut given, sink);
    }
}

impl GiveCheck<'_> {
    fn ty(&self, e: &Expr) -> Option<&Ty> {
        self.typed.get(&(e.span.file, e.span.start, e.span.end))
    }

    fn whole(&self, ty: &Ty) -> bool {
        moves_whole(ty, self.types, self.payloads)
    }

    fn block(
        &mut self,
        b: &Block,
        given: &mut Given,
        sink: &mut Sink,
    ) {
        for s in &b.statements {
            self.statement(s, given, sink);
        }
    }

    fn statement(
        &mut self,
        s: &Stmt,
        given: &mut Given,
        sink: &mut Sink,
    ) {
        match s {
            Stmt::Let(l) => {
                self.expr(&l.value, Hand::Give, given, sink);
                if let Some(id) =
                    self.resolution.declared_at(l.name_span, &l.name)
                {
                    if let ExprKind::Name(_) = &l.value.kind {
                        if let (
                            Some(Ty::Cell(cell)),
                            Some(src_id),
                        ) = (
                            self.ty(&l.value),
                            self.resolution.use_at(l.value.span),
                        ) {
                            let same_scope = self
                                .resolution
                                .binding(id)
                                .zip(self.resolution.binding(src_id))
                                .is_some_and(|(a, b)| a.scope == b.scope);
                            if !same_scope {
                                sink.push(
                                    Diagnostic::error(
                                        codes::E5018,
                                        format!(
                                            "cell owner `Cell<{cell}>` \
                                             stays in its block"
                                        ),
                                        l.value.span,
                                    )
                                    .with_note(
                                        "move a cell owner only within \
                                         the same block, or pass `&c` \
                                         as `Addr<...>`",
                                    ),
                                );
                            }
                        }
                    }
                    given.remove(&id);
                }
            }
            Stmt::Discard(e) if self.resolution.is_reset(e.span) => {
                if let Some((name, name_span, path)) = lang_tree::as_place(e) {
                    let write = Stmt::Assign(lang_tree::AssignStmt {
                        name,
                        name_span,
                        deref: None,
                        path,
                        op: None,
                        ends: Vec::new(),
                        value: Expr {
                            kind: ExprKind::Empty,
                            span: e.span,
                        },
                    });
                    self.statement(&write, given, sink);
                }
            }
            Stmt::Assign(a) => {
                if a.op.is_some() {
                    self.reread(a, given, sink);
                }
                if let Some(ptr) = &a.deref {
                    self.expr(&a.value, Hand::Give, given, sink);
                    for step in &a.path {
                        if let Step::Index(at) = step {
                            self.expr(at, Hand::Give, given, sink);
                        }
                    }
                    self.expr(ptr, Hand::Read, given, sink);
                    let root = place_root(ptr);
                    if let Some(id) = self.resolution.use_at(root.span)
                    {
                        self.lent_path(
                            id,
                            &assign_path(a),
                            a.name_span,
                            Touch::Write,
                            sink,
                        );
                    }
                    return;
                }
                self.expr(&a.value, Hand::Give, given, sink);
                for step in &a.path {
                    if let Step::Index(at) = step {
                        self.expr(at, Hand::Give, given, sink);
                    }
                }
                let target = self.resolution.use_at(a.name_span);
                let touch = if a.path.is_empty() {
                    Touch::Replace
                } else {
                    Touch::Write
                };
                if let Some(id) = target {
                    let path = assign_path(a);
                    self.lent_path(id, &path, a.name_span, touch, sink);
                    if !a.path.is_empty() {
                        self.walk_replaced(id, &path, a, sink);
                    }
                }
                if a.path.is_empty() {
                    if let Some(id) = target {
                        given.remove(&id);
                    }
                } else if let Some(id) = target {
                    let (path, indexed) = assigned_field_path(a);
                    let blocked = given.get(&id).is_some_and(|list| {
                        list.iter().any(|m| {
                            m.path.len() < path.len()
                                && path.starts_with(&m.path)
                        })
                    });
                    if blocked || indexed {
                        self.still_here(
                            id,
                            &path,
                            a.name_span,
                            given,
                            sink,
                        );
                    } else if let Some(list) = given.get_mut(&id) {
                        list.retain(|m| !m.path.starts_with(&path));
                        if list.is_empty() {
                            given.remove(&id);
                        }
                    }
                }
            }
            Stmt::Discard(e) if matches!(e.kind, ExprKind::Name(_)) => {
                self.expr(e, Hand::Give, given, sink)
            }
            Stmt::Expr(e)
            | Stmt::Discard(e)
            | Stmt::Drain(e)
            | Stmt::Emit(e)
            | Stmt::Assert(e)
            | Stmt::Invariant(e)
            | Stmt::Post(e) => self.expr(e, Hand::Read, given, sink),
            Stmt::Return(r) => {
                if let Some(v) = &r.value {
                    let was = self.leaving;
                    self.leaving = self.cell;
                    self.expr(v, Hand::Give, given, sink);
                    self.leaving = was;
                }
            }
            Stmt::If(i) => {
                self.expr(&i.cond, Hand::Read, given, sink);
                let mut then = given.clone();
                self.block(&i.then_block, &mut then, sink);
                let mut other = given.clone();
                if let Some(e) = &i.else_block {
                    self.block(e, &mut other, sink);
                }
                let gone = leaves(&i.then_block);
                let other_gone =
                    i.else_block.as_ref().is_some_and(leaves);
                *given = match (gone, other_gone) {
                    (true, false) => other,
                    (false, true) => then,
                    _ => {
                        let mut both = then;
                        merge_given(&mut both, other);
                        both
                    }
                };
            }
            Stmt::While(w) => {
                self.looped(&w.body, &[], Some(&w.cond), given, sink);
            }
            Stmt::Undo(b) => self.undo_reads(b),
            Stmt::Fn(_) => {}
            Stmt::For(f) => {
                let gave = self.walked(&f.source, given, sink);
                let item =
                    self.resolution.declared_at(f.name_span, &f.name);
                let held = !gave && self.hold_walk(&f.source, f.body.span);
                let items: Vec<BindingId> = item.into_iter().collect();
                self.looped(&f.body, &items, None, given, sink);
                if held {
                    self.walking.pop();
                }
            }
            Stmt::Break(_) | Stmt::Continue(_) => {}
        }
    }

    fn looped(
        &mut self,
        body: &Block,
        items: &[BindingId],
        cond: Option<&Expr>,
        given: &mut Given,
        sink: &mut Sink,
    ) {
        let mut first = given.clone();
        if let Some(c) = cond {
            self.expr(c, Hand::Read, &mut first, sink);
        }
        self.block(body, &mut first, sink);
        let mut second = given.clone();
        merge_given(&mut second, first);
        for id in items {
            second.remove(id);
        }
        if let Some(c) = cond {
            self.expr(c, Hand::Read, &mut second, sink);
        }
        self.block(body, &mut second, sink);
        merge_given(given, second);
        if let Some(c) = cond {
            self.expr(c, Hand::Read, given, sink);
        }
    }

    fn walked(
        &mut self,
        source: &Expr,
        given: &mut Given,
        sink: &mut Sink,
    ) -> bool {
        let parts = matches!(
            self.ty(source),
            Some(Ty::List(item)) if self.whole(item)
        );
        if parts && is_place(source) {
            let s = source.span;
            self.walks.insert((s.file, s.start, s.end));
            self.give_part(source, given, sink);
            true
        } else {
            self.expr(source, Hand::Read, given, sink);
            false
        }
    }

    fn give_part(
        &mut self,
        part: &Expr,
        given: &mut Given,
        sink: &mut Sink,
    ) {
        self.read_place_indices(part, given, sink);
        if let Some(ptr) = deref_root(part) {
            self.expr(ptr, Hand::Read, given, sink);
            self.refuse_part(
                part.span,
                "cannot move an owned value out of a pointer"
                    .to_string(),
                &place_text(part),
                sink,
            );
            return;
        }
        let root = place_root(part);
        if place_text(root) == "state" {
            self.refuse_part(
                part.span,
                "a part of `state` stays with its \
                 owner".to_string(),
                &place_text(part),
                sink,
            );
            return;
        }
        if let Some(id) = self.resolution.use_at(root.span) {
            self.lent_path(
                id,
                &place_path(part),
                root.span,
                Touch::Give,
                sink,
            );
            if self.looking.contains(&id) {
                self.refuse_looking(part, root, sink);
                return;
            }
            if self.captured(id) {
                self.refuse_capture(part.span, &place_text(part), sink);
                return;
            }
        }
        if matches!(self.ty(root), Some(Ty::Ref(_) | Ty::MutRef(_))) {
            self.refuse_part(
                part.span,
                format!(
                    "what is behind `{}` stays with its owner",
                    place_text(root)
                ),
                &place_text(part),
                sink,
            );
            return;
        }
        let Some(id) = self.resolution.use_at(root.span) else {
            return;
        };
        let path = static_field_path(part);
        self.still_here(id, &path, part.span, given, sink);
        self.gone_before_undo(id, part.span, sink);
        record_moved(
            given,
            id,
            Moved {
                path,
                span: part.span,
                text: place_text(part),
            },
        );
    }

    fn undo_reads(&mut self, b: &Block) {
        let mut read = Vec::new();
        lang_tree::walk::statements_with(&b.statements, &mut |e| {
            if let ExprKind::Name(_) = &e.kind {
                read.push(e.span);
            }
        });
        for at in read {
            if let Some(id) = self.resolution.use_at(at) {
                self.undo_names.push((id, b.span));
            }
        }
    }

    fn gone_before_undo(&mut self, id: BindingId, at: Span, sink: &mut Sink) {
        let Some((_, undo)) =
            self.undo_names.iter().find(|(n, _)| *n == id).copied()
        else {
            return;
        };
        if !self.said.insert((at.file, at.start, at.end)) {
            return;
        }
        let name = self.name_of(id);
        sink.push(
            Diagnostic::error(
                codes::E5022,
                format!("`{name}` is gone before the rollback reads \
                         it"),
                at,
            )
            .with_place(undo, "this rollback reads it on an absence")
            .with_help(
                "read a copy in the rollback, or arm it after the last \
                 change of the name",
            ),
        );
    }

    fn expr(
        &mut self,
        e: &Expr,
        how: Hand,
        given: &mut Given,
        sink: &mut Sink,
    ) {
        let whole = self.ty(e).is_some_and(|t| self.whole(t));
        match &e.kind {
            ExprKind::Name(_) => {
                let Some(id) = self.resolution.use_at(e.span) else {
                    return;
                };
                let touch = if how == Hand::Give && whole {
                    Touch::Give
                } else {
                    Touch::Read
                };
                self.lent(id, e.span, touch, sink);
                self.still_here(id, &[], e.span, given, sink);
                if how == Hand::Give && whole {
                    if self.looking.contains(&id) {
                        self.refuse_looking(e, e, sink);
                    } else if self.captured(id) {
                        self.refuse_capture(e.span, &place_text(e), sink);
                    } else if place_text(e) == "state" {
                        self.refuse_part(
                            e.span,
                            "`state` stays with its \
                             owner".to_string(),
                            "state",
                            sink,
                        );
                    } else {
                        self.gone_before_undo(id, e.span, sink);
                        record_whole(given, id, e.span);
                    }
                }
            }
            ExprKind::Member { base, .. }
            | ExprKind::Index { base, .. } => {
                let variant = matches!(base.kind, ExprKind::Name(_))
                    && self.resolution.use_at(base.span).is_none();
                if how == Hand::Give
                    && whole
                    && !variant
                    && (is_place(base) || deref_root(base).is_some())
                {
                    self.give_part(e, given, sink);
                } else if !variant && named_place_root(e).is_some() {
                    self.read_place_indices(e, given, sink);
                    let root = place_root(e);
                    if let Some(id) = self.resolution.use_at(root.span)
                    {
                        let path = place_path(e);
                        self.lent_path(
                            id,
                            &path,
                            e.span,
                            Touch::Read,
                            sink,
                        );
                        self.still_here(
                            id,
                            &static_field_path(e),
                            e.span,
                            given,
                            sink,
                        );
                    }
                } else {
                    if let ExprKind::Index { at, .. } = &e.kind {
                        self.expr(at, Hand::Read, given, sink);
                    }
                    self.expr(base, Hand::Read, given, sink);
                }
            }
            ExprKind::Maybe { base, .. }
            | ExprKind::OrReturn { base } => {
                if how == Hand::Give && whole && is_place(base) {
                    self.give_part(base, given, sink);
                } else if how == Hand::Give && whole {
                    self.expr(base, Hand::Give, given, sink);
                } else {
                    self.expr(base, Hand::Read, given, sink);
                }
            }
            ExprKind::MethodCall {
                base, name, args, ..
            } => {
                let owned = matches!(
                    self.ty(base),
                    Some(
                        Ty::Data(_, _)
                            | Ty::Enum(_)
                            | Ty::Cell(_)
                            | Ty::Addr(_)
                    )
                );
                let keeps =
                    matches!(name.trim_end_matches('~'), "push" | "put");
                let spare = name == "or"
                    && matches!(
                        self.ty(base).map(Ty::behind),
                        Some(Ty::Optional(_))
                    );
                let taken = how == Hand::Give && whole;
                let arg = if owned || keeps || (spare && taken) {
                    Hand::Give
                } else {
                    Hand::Read
                };
                let writes = name == "mut_ref"
                    || match self.ty(base).map(Ty::behind) {
                        Some(Ty::List(_)) => matches!(
                            name.trim_end_matches('~'),
                            "push" | "pop"
                        ),
                        Some(Ty::Map(_, _)) => name.trim_end_matches('~') == "put",
                        Some(Ty::Data(t, _)) => self
                            .types
                            .get(t)
                            .and_then(|i| i.methods.get(name.as_str()))
                            .is_some_and(|m| m.writes),
                        _ => false,
                    };
                if writes {
                    let touch = match self.ty(base).map(Ty::behind) {
                        Some(Ty::List(_) | Ty::Map(_, _))
                            if name != "mut_ref" =>
                        {
                            Touch::Update
                        }
                        _ => Touch::Write,
                    };
                    if let Some(ptr) = deref_root(base) {
                        let root = place_root(ptr);
                        if let Some(id) =
                            self.resolution.use_at(root.span)
                        {
                            self.lent_path(
                                id,
                                &place_path_after_deref(base),
                                base.span,
                                touch,
                                sink,
                            );
                        }
                    } else {
                        let root = place_root(base);
                        if let Some(id) =
                            self.resolution.use_at(root.span)
                        {
                            self.lent_path(
                                id,
                                &place_path(base),
                                root.span,
                                touch,
                                sink,
                            );
                        }
                    }
                }
                if name.trim_end_matches('~') == "pop"
                    && matches!(
                        self.ty(base).map(Ty::behind),
                        Some(Ty::List(_))
                    )
                {
                    let root = place_root(base);
                    if let Some(id) =
                        self.resolution.use_at(root.span)
                    {
                        self.walk_popped(id, base.span, sink);
                    }
                }
                self.twice(args, sink);
                let asks = matches!(
                    (self.ty(base).map(Ty::behind), name.as_str()),
                    (Some(Ty::List(_)), "first" | "last" | "at")
                        | (Some(Ty::Map(_, _)), "get")
                        | (Some(Ty::Optional(_)), "or" | "or_stop")
                );
                let took = how == Hand::Give
                    && whole
                    && asks
                    && (is_place(base) || deref_root(base).is_some());
                if took {
                    self.give_part(base, given, sink);
                } else if how == Hand::Give && whole && asks {
                    self.expr(base, Hand::Give, given, sink);
                } else {
                    self.expr(base, Hand::Read, given, sink);
                }
                let letter = matches!(
                    self.ty(base),
                    Some(Ty::Cell(_) | Ty::Addr(_))
                );
                let outer = self.call_loans.len();
                if !args.is_empty() {
                    self.hold_operand(base, TempLoanKind::Receiver);
                }
                let mark = self.call_loans.len();
                for a in args {
                    if letter {
                        let s = a.span;
                        self.letters.insert((s.file, s.start, s.end));
                    }
                    self.expr(a, arg, given, sink);
                    self.push_call_loans(a, true, sink);
                }
                if self.call_loans.len() > mark {
                    let touch =
                        if writes { Touch::Write } else { Touch::Read };
                    if let Some(ptr) = deref_root(base) {
                        let root = place_root(ptr);
                        if let Some(id) =
                            self.resolution.use_at(root.span)
                        {
                            self.lent_in_call(
                                id,
                                &place_path_after_deref(base),
                                base.span,
                                touch,
                                mark,
                                sink,
                            );
                        }
                    } else if is_place(base) {
                        let root = place_root(base);
                        if let Some(id) =
                            self.resolution.use_at(root.span)
                        {
                            self.lent_in_call(
                                id,
                                &place_path(base),
                                base.span,
                                touch,
                                mark,
                                sink,
                            );
                        }
                    }
                }
                self.call_loans.truncate(outer);
                if spare && !taken {
                    self.or_over_view(e, base, args, sink);
                }
                if !took && is_place(base) {
                    let root = place_root(base);
                    if let Some(id) = self.resolution.use_at(root.span)
                    {
                        self.still_here(
                            id,
                            &static_field_path(base),
                            root.span,
                            given,
                            sink,
                        );
                    }
                }
            }
            ExprKind::CallValue { callee, args } => {
                self.indirect_call(callee, args, given, sink);
            }
            ExprKind::Call { callee, args, .. } => {
                if let Some(head) = self.resolution.local_call(callee, e.span) {
                    self.indirect_call(&head, args, given, sink);
                    return;
                }
                self.twice(args, sink);
                let mark = self.call_loans.len();
                for (i, a) in args.iter().enumerate() {
                    let hand = if crate::builtin_reads(callee, i) {
                        Hand::Read
                    } else {
                        Hand::Give
                    };
                    self.expr(a, hand, given, sink);
                    if hand == Hand::Read && i + 1 < args.len() {
                        self.hold_operand(a, TempLoanKind::Operand);
                    }
                    self.push_call_loans(a, hand == Hand::Give, sink);
                }
                self.call_loans.truncate(mark);
            }
            ExprKind::Create { args, .. }
            | ExprKind::ListLit(args) => {
                for a in args {
                    self.expr(a, Hand::Give, given, sink);
                }
            }
            ExprKind::StructLit { fields, .. }
            | ExprKind::VariantLit { fields, .. } => {
                for (_, _, v) in fields {
                    self.expr(v, Hand::Give, given, sink);
                }
            }
            ExprKind::ChainCall {
                base, op, block, ..
            } => {
                let inner = match self.ty(base) {
                    Some(Ty::Optional(t)) => self.whole(t),
                    Some(Ty::Ref(_) | Ty::MutRef(_)) | None => false,
                    Some(t) => *op == ChainOp::When && self.whole(t),
                };
                let behind = matches!(
                    self.ty(base),
                    Some(Ty::Ref(_) | Ty::MutRef(_))
                ) && !matches!(op, ChainOp::Then)
                    && how == Hand::Give
                    && whole;
                if behind {
                    self.give_part(base, given, sink);
                } else if inner {
                    self.expr(base, Hand::Give, given, sink);
                } else {
                    self.expr(base, Hand::Read, given, sink);
                }
                let asks = matches!(op, ChainOp::When);
                for (name, at) in &block.params {
                    let id = self.resolution.declared_at(*at, name);
                    if let Some(id) = id {
                        given.remove(&id);
                        if asks {
                            self.looking.insert(id);
                        }
                    }
                }
                self.block(&block.body, given, sink);
            }
            ExprKind::SearchCall { base, op, head, .. } => {
                let found = *op == SearchOp::Find
                    && how == Hand::Give
                    && whole
                    && is_place(base);
                if found {
                    self.give_part(base, given, sink);
                } else {
                    self.expr(base, Hand::Read, given, sink);
                }
                let (pattern, cond) = match &**head {
                    SearchHead::Arg(arg) => {
                        self.expr(arg, Hand::Read, given, sink);
                        return;
                    }
                    SearchHead::Pattern { pattern, .. } => (pattern, None),
                    SearchHead::Bind { pattern, cond, .. } => {
                        (pattern, Some(cond.as_ref()))
                    }
                };
                let held = !found && self.hold_walk(base, e.span);
                pattern.visit_exprs(&mut |e| {
                    self.expr(e, Hand::Read, given, sink);
                });
                if let Some(cond) = cond {
                    let mut items = Vec::new();
                    for (name, span) in pattern.bindings() {
                        if let Some(id) =
                            self.resolution.declared_at(span, &name)
                        {
                            given.remove(&id);
                            self.looking.insert(id);
                            items.push(id);
                        }
                    }
                    let empty = Block {
                        statements: Vec::new(),
                        span: cond.span,
                        tail: false,
                    };
                    self.looped(&empty, &items, Some(cond), given, sink);
                }
                if held {
                    self.walking.pop();
                }
            }
            ExprKind::Match(m) => {
                let inner = self
                    .ty(&m.scrutinee)
                    .is_some_and(|t| self.whole(t));
                let how = if inner { Hand::Give } else { Hand::Read };
                self.expr(&m.scrutinee, how, given, sink);
                let before = given.clone();
                for arm in &m.arms {
                    let mut branch = before.clone();
                    for (name, at) in arm.pattern.bindings() {
                        if let Some(id) =
                            self.resolution.declared_at(at, &name)
                        {
                            branch.remove(&id);
                        }
                    }
                    self.expr(
                        &arm.value,
                        Hand::Give,
                        &mut branch,
                        sink,
                    );
                    merge_given(given, branch);
                }
            }
            ExprKind::Str(parts) => {
                for p in parts {
                    if let StrPart::Expr(x) = p {
                        self.expr(x, Hand::Read, given, sink);
                    }
                }
            }
            ExprKind::Unary {
                op: UnOp::Deref,
                value,
            } => {
                self.expr(value, Hand::Read, given, sink);
                if how == Hand::Give && whole {
                    self.refuse_part(
                        e.span,
                        "cannot move an owned value out of a pointer"
                            .to_string(),
                        &place_text(e),
                        sink,
                    );
                }
            }
            ExprKind::Unary {
                op: op @ (UnOp::Addr | UnOp::AddrMut),
                value,
            } => {
                if matches!(self.ty(e), Some(Ty::Addr(_))) {
                    self.expr(value, Hand::Read, given, sink);
                    return;
                }
                let touch = if *op == UnOp::AddrMut {
                    Touch::Write
                } else {
                    Touch::Read
                };
                self.read_place_indices(value, given, sink);
                if let Some(ptr) = deref_root(value) {
                    self.expr(ptr, Hand::Read, given, sink);
                    let root = place_root(ptr);
                    if let Some(id) = self.resolution.use_at(root.span)
                    {
                        self.lent_path(
                            id,
                            &place_path_after_deref(value),
                            e.span,
                            touch,
                            sink,
                        );
                    }
                } else if named_place_root(value).is_some() {
                    let root = place_root(value);
                    if let Some(id) = self.resolution.use_at(root.span)
                    {
                        self.lent_path(
                            id,
                            &place_path(value),
                            e.span,
                            touch,
                            sink,
                        );
                        self.still_here(
                            id,
                            &static_field_path(value),
                            value.span,
                            given,
                            sink,
                        );
                    }
                } else {
                    self.expr(value, Hand::Read, given, sink);
                }
            }
            ExprKind::Unary { value, .. } | ExprKind::Ask(value) => {
                self.expr(value, Hand::Read, given, sink)
            }
            ExprKind::Binary { left, right, .. } => {
                self.expr(left, Hand::Read, given, sink);
                let mark = self.call_loans.len();
                self.hold_operand(left, TempLoanKind::Operand);
                self.expr(right, Hand::Read, given, sink);
                self.call_loans.truncate(mark);
            }
            ExprKind::Chain { first, rest } => {
                self.expr(first, Hand::Read, given, sink);
                for (_, x) in rest {
                    self.expr(x, Hand::Read, given, sink);
                }
            }
            ExprKind::Within { at, list } => {
                self.expr(at, Hand::Read, given, sink);
                let mark = self.call_loans.len();
                self.hold_operand(at, TempLoanKind::Operand);
                self.expr(list, Hand::Read, given, sink);
                self.call_loans.truncate(mark);
            }
            ExprKind::Range { start, end } => {
                self.expr(start, Hand::Read, given, sink);
                if let Some(end) = end {
                    self.expr(end, Hand::Read, given, sink);
                }
            }
            ExprKind::Arena(a) => {
                self.expr(&a.cap, Hand::Read, given, sink);
                self.expr(&a.site, Hand::Read, given, sink);
                self.block(&a.body, given, sink);
            }
            ExprKind::Block(b) => self.block(b, given, sink),
            ExprKind::Int(_)
            | ExprKind::Dec(_)
            | ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::Char(_)
            | ExprKind::Empty => {}
            ExprKind::Fn(f) => {
                let saved = self.in_capture_list;
                self.in_capture_list = true;
                for c in &f.captures {
                    let name = Expr {
                        kind: ExprKind::Name(c.name.clone()),
                        span: c.name_span,
                    };
                    let how = if c.copy { Hand::Read } else { Hand::Give };
                    self.expr(&name, how, given, sink);
                }
                self.in_capture_list = saved;
            }
        }
    }

    fn still_here(
        &mut self,
        id: BindingId,
        path: &[String],
        at: Span,
        given: &Given,
        sink: &mut Sink,
    ) {
        let Some(m) = given.get(&id).and_then(|list| {
            list.iter().find(|m| field_paths_overlap(&m.path, path))
        }) else {
            return;
        };
        let (gone, part) = (m.span, m.text.clone());
        if !self.said.insert((gone.file, gone.start, gone.end)) {
            return;
        }
        let what = if part.is_empty() {
            self.name_of(id)
        } else {
            part.clone()
        };
        let ty = [gone, at]
            .into_iter()
            .find_map(|s| self.typed.get(&(s.file, s.start, s.end)))
            .map_or_else(|| "T".to_string(), Ty::name);
        let walk = (gone.file, gone.start, gone.end);
        let is_ptr = [gone, at]
            .into_iter()
            .find_map(|s| self.typed.get(&(s.file, s.start, s.end)))
            .is_some_and(|t| matches!(t, Ty::Ptr(_) | Ty::MutPtr(_)));
        let function = [gone, at]
            .into_iter()
            .find_map(|s| self.typed.get(&(s.file, s.start, s.end)))
            .is_some_and(|t| {
                matches!(t, Ty::Fn(sig) if !sig.has("no_capture"))
            });
        let cell_owner = [gone, at]
            .into_iter()
            .find_map(|s| self.typed.get(&(s.file, s.start, s.end)))
            .and_then(|mut t| {
                let mut optional = false;
                loop {
                    match t.behind() {
                        Ty::Cell(cell) => {
                            return Some((cell.clone(), optional));
                        }
                        Ty::Optional(inner) => {
                            optional = true;
                            t = inner;
                        }
                        _ => return None,
                    }
                }
            });
        let note = if is_ptr {
            format!(
                "a pointer is moved on use; reborrow with `&*{what}` \
                 or `&mut *{what}`"
            )
        } else if let Some((cell, false)) = cell_owner {
            format!(
                "`Cell<{cell}>` has one owner and no copy: take a \
                 copyable address with `&{what}` (`Addr<{cell}>`)"
            )
        } else if let Some((cell, true)) = cell_owner {
            format!(
                "`~Cell<{cell}>` holds a cell owner and has no copy: \
                 unwrap it first, then take a copyable address \
                 (`Addr<{cell}>`)"
            )
        } else if self.walks.contains(&walk) {
            format!(
                "the walk gives the elements away, and the list \
                 with them; walk it through a reference: \
                 `items as Ref<{ty}> = {what}.ref();`"
            )
        } else if function {
            format!(
                "a function value is moved on use, not copied; only a \
                 function without captures, declared `{ty} \
                 (no_capture)`, copies"
            )
        } else if let Some(lacks) = self.no_copy(gone, &ty) {
            if self.holds_cell(gone) {
                format!(
                    "{lacks}: unwrap the cell owner and take a \
                     copyable address (`Addr<...>`)"
                )
            } else if self.letters.contains(&walk) {
                format!(
                    "{lacks}, and a reference does not cross into a \
                     cell: build a new value for each letter"
                )
            } else {
                format!(
                    "{lacks}: look at it through a reference, \
                     `view as Ref<{ty}> = {what}.ref();`"
                )
            }
        } else {
            format!(
                "a copy must be asked for by name: `{what}.copy()`"
            )
        };
        sink.push(
            Diagnostic::error(
                codes::E5001,
                "value was moved; name still needed".to_string(),
                gone,
            )
            .with_place(at, "and it is still needed here")
            .with_note(note),
        );
    }

    fn captured(&self, id: BindingId) -> bool {
        self.resolution
            .binding(id)
            .is_some_and(|b| b.kind == lang_tree::BindingKind::Capture)
    }

    fn refuse_capture(&mut self, at: Span, what: &str, sink: &mut Sink) {
        if !self.said.insert((at.file, at.start, at.end)) {
            return;
        }
        let function = self
            .typed
            .get(&(at.file, at.start, at.end))
            .is_some_and(|t| {
                matches!(t, Ty::Fn(sig) if !sig.has("no_capture"))
            });
        let help = if function {
            "a closure with captures has no `.copy()`: copy the values \
             it holds, or keep a function without captures"
                .to_string()
        } else if self.in_capture_list {
            format!(
                "copy it where it is owned and capture the copy: \
                 `capture({what}.copy())`"
            )
        } else {
            format!(
                "use `{what}.copy()` inside the body if you need an \
                 owned value"
            )
        };
        sink.push(
            Diagnostic::error(
                codes::E5001,
                format!(
                    "`{what}` is borrowed from the closure's \
                     environment"
                ),
                at,
            )
            .with_note(
                "the closure owns what it captured; the body only reads \
                 it",
            )
            .with_help(help),
        );
    }

    fn refuse_part(
        &mut self,
        at: Span,
        said: String,
        name: &str,
        sink: &mut Sink,
    ) {
        if !self.said.insert((at.file, at.start, at.end)) {
            return;
        }
        let typed = self.typed.get(&(at.file, at.start, at.end));
        let behind = matches!(typed, Some(Ty::Ref(_) | Ty::MutRef(_)));
        let ty = typed.map_or_else(
            || "T".to_string(),
            |t| t.behind().name(),
        );
        let help = match self.no_copy(at, &ty) {
            Some(lacks) if behind => format!(
                "{lacks}: look inside with a step, \
                 `{name}.then {{ |v| ... }}`"
            ),
            Some(lacks) if self.holds_cell(at) => format!(
                "{lacks}: a reference to a cell owner is not allowed; \
                 take a copyable address (`Addr<...>`)"
            ),
            Some(lacks) if self.leaving => format!(
                "{lacks}, and a reference does not leave the cell: \
                 build a new value from its parts"
            ),
            Some(lacks) => format!(
                "{lacks}: leave it there and look at it through a \
                 reference, `view as Ref<{ty}> = {name}.ref();`"
            ),
            None => format!("copy it: `{name}.copy()`"),
        };
        sink.push(
            Diagnostic::error(codes::E5015, said, at).with_help(help),
        );
    }

    fn refuse_looking(
        &mut self,
        e: &Expr,
        root: &Expr,
        sink: &mut Sink,
    ) {
        self.refuse_part(
            e.span,
            format!(
                "`{}` only looks at the value the step asks about: \
                 the value stays with the answer",
                place_text(root)
            ),
            &place_text(e),
            sink,
        );
    }

    fn or_over_view(
        &mut self,
        e: &Expr,
        base: &Expr,
        args: &[Expr],
        sink: &mut Sink,
    ) {
        let new = args.iter().any(|a| {
            !self.viewed(a) && !matches!(a.kind, ExprKind::Empty)
        });
        if !new || !self.viewed(base) {
            return;
        }
        let ty = self.ty(e).map_or_else(|| "T".to_string(), Ty::name);
        let Some(lacks) = self.no_copy(e.span, &ty) else {
            return;
        };
        if !self.said.insert((e.span.file, e.span.start, e.span.end)) {
            return;
        }
        sink.push(
            Diagnostic::error(
                codes::E5016,
                format!(
                    "the answer of `.or` would be a copy: {lacks}"
                ),
                e.span,
            )
            .with_note(
                "the value stays with its owner, and the default is \
                 new: the answer would be one or the other",
            )
            .with_help(format!(
                "name the default, `spare as {ty} = ...;`, and ask \
                 `.or(spare)`: the answer then looks at one of the two"
            )),
        );
    }

    fn viewed(&self, e: &Expr) -> bool {
        let (base, name) = match &e.kind {
            ExprKind::MethodCall { base, name, .. } => (base, name),
            ExprKind::Maybe { base, .. } => return self.viewed(base),
            ExprKind::ChainCall { base, op, .. } => {
                return match op {
                    ChainOp::When => {
                        !is_place(base) && self.viewed(base)
                    }
                    _ => false,
                };
            }
            ExprKind::SearchCall { base, op, .. } => {
                return match op {
                    SearchOp::Find => self.viewed(base),
                    _ => false,
                };
            }
            _ => return is_place(e),
        };
        let asks = matches!(
            (self.ty(base).map(Ty::behind), name.as_str()),
            (Some(Ty::List(_)), "first" | "last" | "at")
                | (Some(Ty::Map(_, _)), "get")
                | (Some(Ty::Optional(_)), "or" | "or_stop")
        );
        asks && self.viewed(base)
    }

    fn no_copy(&self, at: Span, ty: &str) -> Option<String> {
        if self.holds_cell(at) {
            Some("a cell has one owner and no copy".to_string())
        } else if self.holds_object(at) {
            Some("an object has no copy".to_string())
        } else if self.holds_var(at) {
            Some("a value of a type parameter has no copy".to_string())
        } else if self.copy_refused(at) {
            Some(format!("one word does not copy `{ty}`"))
        } else {
            None
        }
    }

    fn holds_cell(&self, at: Span) -> bool {
        let key = (at.file, at.start, at.end);
        self.typed.get(&key).is_some_and(|t| {
            reaches(t, self.types, self.payloads, &|x| {
                matches!(x, Ty::Cell(_))
            })
        })
    }

    fn copy_refused(&self, at: Span) -> bool {
        let key = (at.file, at.start, at.end);
        let Some(t) = self.typed.get(&key) else {
            return false;
        };
        let t = match t.behind() {
            Ty::Optional(inner) if **inner == Ty::Str => &Ty::Str,
            t => t,
        };
        let inside: Vec<&Ty> = match t {
            Ty::Str => return false,
            Ty::List(item) => vec![item],
            Ty::Map(k, v) => vec![k, v],
            t => vec![t],
        };
        let storage = |x: &Ty| {
            matches!(
                x,
                Ty::Str
                    | Ty::List(_)
                    | Ty::Map(_, _)
                    | Ty::Arena
                    | Ty::Span(_)
                    | Ty::MutSpan(_)
            ) || matches!(x, Ty::Fn(sig) if !sig.has("no_capture"))
        };
        inside.into_iter().any(|x| {
            reaches(x, self.types, self.payloads, &storage)
                || Checker::ring_in(
                    x,
                    self.types,
                    self.payloads,
                    &mut Vec::new(),
                )
                .is_some()
        })
    }

    fn holds_var(&self, at: Span) -> bool {
        let key = (at.file, at.start, at.end);
        self.typed.get(&key).is_some_and(|t| {
            reaches(t, self.types, self.payloads, &|x| {
                matches!(x, Ty::Var(_))
            })
        })
    }

    fn holds_object(&self, at: Span) -> bool {
        let key = (at.file, at.start, at.end);
        self.typed.get(&key).is_some_and(|t| {
            reaches(t, self.types, self.payloads, &|x| {
                matches!(x, Ty::Data(n, _) if self.types.get(n)
                    .is_some_and(|i| i.kind == TypeKind::Entity))
            })
        })
    }
}

fn leaves(b: &Block) -> bool {
    b.statements.iter().any(|s| match s {
        Stmt::Return(_) => true,
        Stmt::If(i) => {
            leaves(&i.then_block)
                && i.else_block.as_ref().is_some_and(leaves)
        }
        _ => false,
    })
}

fn is_place(e: &Expr) -> bool {
    matches!(
        e.kind,
        ExprKind::Name(_)
            | ExprKind::Member { .. }
            | ExprKind::Index { .. }
    )
}

fn place_root(e: &Expr) -> &Expr {
    match &e.kind {
        ExprKind::Member { base, .. }
        | ExprKind::Index { base, .. } => place_root(base),
        _ => e,
    }
}

fn assigned_field_path(a: &lang_tree::AssignStmt) -> (Vec<String>, bool) {
    let mut path = Vec::new();
    for step in &a.path {
        match step {
            Step::Field(name, _) => path.push(name.clone()),
            Step::Index(_) => return (path, true),
        }
    }
    (path, false)
}

fn static_field_path(e: &Expr) -> Vec<String> {
    fn first_index(e: &Expr) -> Option<&Expr> {
        match &e.kind {
            ExprKind::Member { base, .. } => first_index(base),
            ExprKind::Index { base, .. } => first_index(base).or(Some(base)),
            _ => None,
        }
    }
    fn fields(e: &Expr) -> Vec<String> {
        match &e.kind {
            ExprKind::Member { base, name, .. } => {
                let mut path = fields(base);
                path.push(name.clone());
                path
            }
            _ => Vec::new(),
        }
    }
    fields(first_index(e).unwrap_or(e))
}

fn field_paths_overlap(a: &[String], b: &[String]) -> bool {
    a.iter().zip(b).all(|(x, y)| x == y)
}

fn record_moved(given: &mut Given, id: BindingId, m: Moved) {
    let list = given.entry(id).or_default();
    if list.iter().any(|old| old.path == m.path) {
        return;
    }
    list.retain(|old| !old.path.starts_with(&m.path));
    if list.iter().any(|old| m.path.starts_with(&old.path)) {
        return;
    }
    list.push(m);
}

fn record_whole(given: &mut Given, id: BindingId, span: Span) {
    record_moved(
        given,
        id,
        Moved {
            path: Vec::new(),
            span,
            text: String::new(),
        },
    );
}

fn merge_given(dst: &mut Given, src: Given) {
    for (id, list) in src {
        for m in list {
            record_moved(dst, id, m);
        }
    }
}

fn place_text(e: &Expr) -> String {
    match &e.kind {
        ExprKind::Name(n) => n.clone(),
        ExprKind::Unary {
            op: UnOp::Deref,
            value,
        } => format!("(*{})", place_text(value)),
        ExprKind::Member { base, name, .. } => {
            format!("{}.{name}", place_text(base))
        }
        ExprKind::Index { base, .. } => {
            format!("{}[…]", place_text(base))
        }
        _ => "the value".to_string(),
    }
}

fn named_place_root(e: &Expr) -> Option<&Expr> {
    match &e.kind {
        ExprKind::Name(_) => Some(e),
        ExprKind::Member { base, .. }
        | ExprKind::Index { base, .. } => named_place_root(base),
        _ => None,
    }
}

fn deref_root(e: &Expr) -> Option<&Expr> {
    match &e.kind {
        ExprKind::Unary {
            op: UnOp::Deref,
            value,
        } => Some(value),
        ExprKind::Member { base, .. }
        | ExprKind::Index { base, .. } => deref_root(base),
        _ => None,
    }
}

fn place_path_after_deref(e: &Expr) -> Vec<PathStep> {
    match &e.kind {
        ExprKind::Unary {
            op: UnOp::Deref, ..
        } => Vec::new(),
        ExprKind::Member { base, name, .. } => {
            let mut path = place_path_after_deref(base);
            path.push(PathStep::Field(name.clone()));
            path
        }
        ExprKind::Index { base, at } => {
            let mut path = place_path_after_deref(base);
            path.push(index_step(at));
            path
        }
        _ => Vec::new(),
    }
}

fn paths_overlap(a: &[PathStep], b: &[PathStep]) -> bool {
    for (x, y) in a.iter().zip(b.iter()) {
        match (x, y) {
            (PathStep::Field(fa), PathStep::Field(fb)) => {
                if fa != fb {
                    return false;
                }
            }
            (PathStep::Field(_), _) | (_, PathStep::Field(_)) => {
                return false;
            }
            _ => return true,
        }
    }
    true
}

struct TempLoan {
    root: BindingId,
    path: Vec<PathStep>,
    kind: TempLoanKind,
    made: Span,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum TempLoanKind {
    Shared,
    Exclusive,
    Operand,
    Receiver,
}

struct Loan {
    by: BindingId,
    root: BindingId,
    path: Vec<PathStep>,
    change: bool,
    made: Span,
    from: u32,
    until: u32,
    uses: Vec<(Span, u32)>,
    loops: Vec<(u32, u32)>,
    forks: Vec<Vec<(u32, u32)>>,
}

impl Loan {
    fn holds_at(&self, at: u32) -> Option<Span> {
        if at < self.from || at > self.until {
            return None;
        }
        let in_loop = |s: u32| {
            self.loops.iter().any(|(a, b)| *a <= at && at <= *b
                && *a <= s && s <= *b)
        };
        let apart = |s: u32| {
            self.forks.iter().any(|arms| {
                let arm = |x: u32| {
                    arms.iter().position(|(a, b)| *a <= x && x <= *b)
                };
                let (here, there) = (arm(at), arm(s));
                matches!((here, there), (Some(i), Some(j)) if i != j)
            })
        };
        self.uses
            .iter()
            .find(|(u, end)| {
                in_loop(u.start) || (*end >= at && !apart(u.start))
            })
            .map(|(u, _)| *u)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Touch {
    Read,
    Write,
    Update,
    Replace,
    Give,
}

struct Walk {
    root: BindingId,
    path: Vec<PathStep>,
    frozen: Vec<(BindingId, Vec<PathStep>)>,
    source: Span,
    from: u32,
    until: u32,
}

#[derive(Clone, PartialEq)]
enum PathStep {
    Field(String),
    Number(String),
    Computed,
}

fn index_step(at: &Expr) -> PathStep {
    match &at.kind {
        ExprKind::Int(text) => PathStep::Number(text.clone()),
        _ => PathStep::Computed,
    }
}

fn place_path(e: &Expr) -> Vec<PathStep> {
    match &e.kind {
        ExprKind::Member { base, name, .. } => {
            let mut path = place_path(base);
            path.push(PathStep::Field(name.clone()));
            path
        }
        ExprKind::Index { base, at } => {
            let mut path = place_path(base);
            path.push(index_step(at));
            path
        }
        _ => Vec::new(),
    }
}

fn assign_path(a: &lang_tree::AssignStmt) -> Vec<PathStep> {
    a.path
        .iter()
        .map(|step| match step {
            Step::Field(name, _) => PathStep::Field(name.clone()),
            Step::Index(at) => index_step(at),
        })
        .collect()
}

fn replaces(written: &[PathStep], walked: &[PathStep]) -> bool {
    written.len() <= walked.len()
        && written.iter().zip(walked).all(|(w, k)| match (w, k) {
            (PathStep::Field(a), PathStep::Field(b)) => a == b,
            (PathStep::Number(a), PathStep::Number(b)) => a == b,
            (PathStep::Field(_), _) | (_, PathStep::Field(_)) => false,
            _ => true,
        })
}

fn loan_places<'a>(
    loans: &'a [Loan],
    id: BindingId,
    path: &'a [PathStep],
) -> impl Iterator<Item = (BindingId, Vec<PathStep>)> + 'a {
    std::iter::once((id, path.to_vec())).chain(
        loans.iter().filter(move |l| l.by == id).map(move |l| {
            let mut full = l.path.clone();
            full.extend_from_slice(path);
            (l.root, full)
        }),
    )
}

enum LoanStart<'a> {
    Let(&'a LetStmt),
    Pattern {
        by: BindingId,
        root: BindingId,
        path: Vec<PathStep>,
        change: bool,
        made: Span,
    },
}

fn pattern_loans<'a>(
    pattern: &Pattern,
    root: BindingId,
    path: &mut Vec<PathStep>,
    resolution: &Resolution,
    typed: &crate::Types,
    starts: &mut Vec<LoanStart<'a>>,
) {
    match pattern {
        Pattern::Bind { name, span } => {
            let ty = typed.get(&(span.file, span.start, span.end));
            if matches!(ty, Some(Ty::Ref(_) | Ty::MutRef(_)))
                && let Some(by) = resolution.declared_at(*span, name)
            {
                starts.push(LoanStart::Pattern {
                    by,
                    root,
                    path: path.clone(),
                    change: matches!(ty, Some(Ty::MutRef(_))),
                    made: *span,
                });
            }
        }
        Pattern::Record { fields, .. } => {
            for field in fields {
                path.push(PathStep::Field(field.name.clone()));
                pattern_loans(
                    &field.pattern, root, path, resolution, typed, starts,
                );
                path.pop();
            }
        }
        Pattern::VariantWith { variant_span, args, .. } => {
            if let Some(fields) = resolution.variant_fields(*variant_span) {
                for (field, arg) in fields.iter().zip(args) {
                    path.push(PathStep::Field(field.clone()));
                    pattern_loans(
                        arg, root, path, resolution, typed, starts,
                    );
                    path.pop();
                }
            }
        }
        _ => {}
    }
}

fn loans_in(
    body: &Block,
    resolution: &Resolution,
    typed: &HashMap<(u32, u32, u32), Ty>,
) -> Vec<Loan> {
    let mut lets = Vec::new();
    let mut loops = Vec::new();
    let mut forks = Vec::new();
    let mut assigns = Vec::new();
    statements_of(
        &body.statements,
        &mut lets,
        &mut loops,
        &mut forks,
        &mut assigns,
    );
    let mut starts: Vec<_> = lets.into_iter().map(LoanStart::Let).collect();
    let mut over: Vec<(Span, u32)> = Vec::new();
    let is_borrow_ty = |span: Span| {
        matches!(
            typed.get(&(span.file, span.start, span.end)),
            Some(
                Ty::Ref(_)
                    | Ty::MutRef(_)
                    | Ty::Ptr(_)
                    | Ty::MutPtr(_)
            )
        )
    };
    first_where(&body.statements, &mut |e| {
        match &e.kind {
            ExprKind::ChainCall { base, .. } => {
                over.push((base.span, e.span.end));
                if let Some(view) = query_root(base) {
                    over.push((view, e.span.end));
                }
            }
            ExprKind::SearchCall { base, .. } => {
                over.push((base.span, e.span.end));
                if let Some(view) = query_root(base) {
                    over.push((view, e.span.end));
                }
            }
            ExprKind::Match(m) => {
                over.push((m.scrutinee.span, e.span.end));
                let place = &m.scrutinee;
                let s = place.span;
                if is_place(place)
                    && matches!(
                        typed.get(&(s.file, s.start, s.end)),
                        Some(Ty::Ref(_) | Ty::MutRef(_))
                    )
                {
                    if let Some(root) =
                        resolution.use_at(place_root(place).span)
                    {
                        let mut path = place_path(place);
                        for arm in &m.arms {
                            pattern_loans(
                                &arm.pattern, root, &mut path,
                                resolution, typed, &mut starts,
                            );
                        }
                    }
                }
                if let Some(view) = query_root(&m.scrutinee) {
                    over.push((view, e.span.end));
                }
                forks.push(
                    m.arms
                        .iter()
                        .map(|a| (a.span.start, a.span.end))
                        .collect(),
                );
            }
            ExprKind::Call { args, .. } | ExprKind::CallValue { args, .. } => {
                if let ExprKind::CallValue { callee, .. } = &e.kind {
                    over.push((callee.span, e.span.end));
                    if let Some(view) = query_root(callee) {
                        over.push((view, e.span.end));
                    }
                }
                for a in args {
                    if matches!(a.kind, ExprKind::Name(_))
                        || is_borrow_ty(a.span)
                    {
                        over.push((a.span, e.span.end));
                    }
                }
            }
            ExprKind::MethodCall { base, args, .. } => {
                for a in args.iter().chain([&**base]) {
                    if matches!(a.kind, ExprKind::Name(_))
                        || is_borrow_ty(a.span)
                    {
                        over.push((a.span, e.span.end));
                    }
                }
            }
            _ => {}
        }
        None
    });
    over.extend(assigns);
    starts.sort_by_key(|start| match start {
        LoanStart::Let(l) => l.value.span.end,
        LoanStart::Pattern { made, .. } => made.end,
    });
    let mut out: Vec<Loan> = Vec::new();
    for start in starts {
        let (by, made, sources) = match start {
            LoanStart::Pattern { by, root, path, change, made } => {
                let sources = loan_places(&out, root, &path)
                    .map(|(root, path)| (root, path, change))
                    .collect();
                (by, made, sources)
            }
            LoanStart::Let(l) => {
                let Some(by) = resolution.declared_at(l.name_span, &l.name)
                else {
                    continue;
                };
                (by, l.value.span, let_loan_sources(l, resolution, typed, &out))
            }
        };
        let last = resolution.last_use(by).unwrap_or(made);
        let mut until = last.end;
        let mut uses = Vec::new();
        for u in resolution.uses_at(by) {
            let mut end = u.end;
            for (base, over_end) in &over {
                if base.file == u.file
                    && base.start <= u.start
                    && u.end <= base.end
                {
                    end = end.max(*over_end);
                }
            }
            until = until.max(end);
            uses.push((u, end));
        }
        let mut held_loops = Vec::new();
        for (start, end) in &loops {
            let holds_last = *start <= last.start && last.end <= *end;
            let holds_made = *start <= made.end && made.end <= *end;
            if holds_last && !holds_made {
                until = until.max(*end);
                held_loops.push((*start, *end));
            }
        }
        for (root, path, change) in sources {
            out.push(Loan {
                by,
                root,
                path,
                change,
                made,
                from: made.end,
                until,
                uses: uses.clone(),
                loops: held_loops.clone(),
                forks: forks.clone(),
            });
        }
    }
    out
}

fn let_loan_sources(
    l: &LetStmt,
    resolution: &Resolution,
    typed: &crate::Types,
    out: &[Loan],
) -> Vec<(BindingId, Vec<PathStep>, bool)> {
    let val_key = (
        l.value.span.file,
        l.value.span.start,
        l.value.span.end,
    );
    let val_ty = typed.get(&val_key);
    let mut sources: Vec<(BindingId, Vec<PathStep>, bool)> =
        Vec::new();
    match &l.value.kind {
        ExprKind::MethodCall {
            base, name, args, ..
        } if args.is_empty()
            && matches!(name.as_str(), "ref" | "mut_ref") =>
        {
            if let Some(root) =
                resolution.use_at(place_root(base).span)
            {
                let path = place_path(base);
                let change = name == "mut_ref";
                sources.extend(
                    loan_places(out, root, &path)
                        .map(|(root, path)| (root, path, change)),
                );
            }
        }
        ExprKind::Unary {
            op: op @ (UnOp::Addr | UnOp::AddrMut),
            value,
        } if matches!(val_ty, Some(Ty::Ptr(_) | Ty::MutPtr(_))) => {
            let change = *op == UnOp::AddrMut;
            if let Some(ptr) = deref_root(value) {
                let suffix = place_path_after_deref(value);
                if let Some(p_id) =
                    resolution.use_at(place_root(ptr).span)
                {
                    sources.push((p_id, suffix.clone(), change));
                    for o in out {
                        if o.by == p_id {
                            let mut full = o.path.clone();
                            full.extend(suffix.clone());
                            sources.push((o.root, full, change));
                        }
                    }
                }
            } else if named_place_root(value).is_some() {
                if let Some(root) =
                    resolution.use_at(place_root(value).span)
                {
                    sources.push((
                        root,
                        place_path(value),
                        change,
                    ));
                }
            }
        }
        ExprKind::Name(_)
            if matches!(
                val_ty,
                Some(
                    Ty::Ref(_)
                        | Ty::MutRef(_)
                        | Ty::Ptr(_)
                        | Ty::MutPtr(_)
                )
            ) =>
        {
            if let Some(src) = resolution.use_at(l.value.span) {
                let change = matches!(
                    val_ty,
                    Some(Ty::MutRef(_) | Ty::MutPtr(_))
                );
                let mut found = false;
                for o in out {
                    if o.by == src {
                        sources.push((
                            o.root,
                            o.path.clone(),
                            o.change,
                        ));
                        found = true;
                    }
                }
                if !found {
                    sources.push((src, Vec::new(), change));
                }
            }
        }
        _ => {
            if let Some(o) = query_root(&l.value)
                .and_then(|view| resolution.use_at(view))
                .and_then(|view| out.iter().find(|o| o.by == view))
            {
                sources.push((o.root, o.path.clone(), false));
            }
        }
    }
    sources
}

fn query_root(e: &Expr) -> Option<Span> {
    match &e.kind {
        ExprKind::OrReturn { base } => query_root(base),
        ExprKind::MethodCall { base, name, .. }
            if matches!(name.as_str(), "or" | "or_stop") =>
        {
            query_root(base)
        }
        ExprKind::MethodCall { base, name, .. }
            if matches!(name.as_str(), "get" | "at" | "first" | "last") =>
        {
            match &base.kind {
                ExprKind::Name(_) => Some(base.span),
                _ => None,
            }
        }
        _ => None,
    }
}

fn statements_of<'a>(
    statements: &'a [Stmt],
    lets: &mut Vec<&'a LetStmt>,
    loops: &mut Vec<(u32, u32)>,
    forks: &mut Vec<Vec<(u32, u32)>>,
    assigns: &mut Vec<(Span, u32)>,
) {
    for s in statements {
        match s {
            Stmt::Let(l) => {
                lets.push(l);
                expr_statements(
                    &l.value, lets, loops, forks, assigns,
                );
            }
            Stmt::Expr(e)
            | Stmt::Discard(e)
            | Stmt::Drain(e)
            | Stmt::Emit(e)
            | Stmt::Post(e)
            | Stmt::Assert(e)
            | Stmt::Invariant(e) => {
                expr_statements(e, lets, loops, forks, assigns);
            }
            Stmt::Assign(a) => {
                assigns.push((a.name_span, a.value.span.end));
                if let Some(ptr) = &a.deref {
                    assigns.push((ptr.span, a.value.span.end));
                    expr_statements(
                        ptr, lets, loops, forks, assigns,
                    );
                }
                for step in &a.path {
                    if let Step::Index(at) = step {
                        expr_statements(
                            at, lets, loops, forks, assigns,
                        );
                    }
                }
                expr_statements(
                    &a.value, lets, loops, forks, assigns,
                );
            }
            Stmt::Return(r) => {
                if let Some(v) = &r.value {
                    expr_statements(
                        v, lets, loops, forks, assigns,
                    );
                }
            }
            Stmt::If(i) => {
                expr_statements(
                    &i.cond, lets, loops, forks, assigns,
                );
                let then = &i.then_block;
                let mut arms = vec![(then.span.start, then.span.end)];
                statements_of(
                    &then.statements,
                    lets,
                    loops,
                    forks,
                    assigns,
                );
                if let Some(e) = &i.else_block {
                    arms.push((e.span.start, e.span.end));
                    statements_of(
                        &e.statements,
                        lets,
                        loops,
                        forks,
                        assigns,
                    );
                }
                forks.push(arms);
            }
            Stmt::While(w) => {
                expr_statements(
                    &w.cond, lets, loops, forks, assigns,
                );
                loops.push((w.cond.span.start, w.body.span.end));
                statements_of(
                    &w.body.statements,
                    lets,
                    loops,
                    forks,
                    assigns,
                );
            }
            Stmt::For(f) => {
                expr_statements(
                    &f.source, lets, loops, forks, assigns,
                );
                loops.push((f.source.span.start, f.body.span.end));
                statements_of(
                    &f.body.statements,
                    lets,
                    loops,
                    forks,
                    assigns,
                );
            }
            Stmt::Undo(b) => {
                statements_of(
                    &b.statements,
                    lets,
                    loops,
                    forks,
                    assigns,
                );
            }
            Stmt::Break(_) | Stmt::Continue(_) => {}
            Stmt::Fn(_) => {}
        }
    }
}

fn expr_statements<'a>(
    e: &'a Expr,
    lets: &mut Vec<&'a LetStmt>,
    loops: &mut Vec<(u32, u32)>,
    forks: &mut Vec<Vec<(u32, u32)>>,
    assigns: &mut Vec<(Span, u32)>,
) {
    match &e.kind {
        ExprKind::Block(b) => statements_of(
            &b.statements,
            lets,
            loops,
            forks,
            assigns,
        ),
        ExprKind::ChainCall { base, block, .. } => {
            expr_statements(base, lets, loops, forks, assigns);
            statements_of(
                &block.body.statements,
                lets,
                loops,
                forks,
                assigns,
            );
        }
        ExprKind::Arena(a) => {
            expr_statements(&a.cap, lets, loops, forks, assigns);
            expr_statements(&a.site, lets, loops, forks, assigns);
            statements_of(
                &a.body.statements,
                lets,
                loops,
                forks,
                assigns,
            );
        }
        ExprKind::Match(m) => {
            expr_statements(
                &m.scrutinee, lets, loops, forks, assigns,
            );
            let mut arms = Vec::new();
            for arm in &m.arms {
                arms.push((arm.span.start, arm.span.end));
                arm.pattern.visit_exprs(&mut |x| {
                    expr_statements(
                        x, lets, loops, forks, assigns,
                    )
                });
                expr_statements(
                    &arm.value, lets, loops, forks, assigns,
                );
            }
            forks.push(arms);
        }
        ExprKind::SearchCall { base, head, .. } => {
            expr_statements(base, lets, loops, forks, assigns);
            match &**head {
                SearchHead::Arg(x) => {
                    expr_statements(
                        x, lets, loops, forks, assigns,
                    );
                }
                SearchHead::Pattern { pattern, .. } => {
                    pattern.visit_exprs(&mut |x| {
                        expr_statements(
                            x, lets, loops, forks, assigns,
                        )
                    });
                }
                SearchHead::Bind { pattern, cond, .. } => {
                    pattern.visit_exprs(&mut |x| {
                        expr_statements(
                            x, lets, loops, forks, assigns,
                        )
                    });
                    expr_statements(
                        cond, lets, loops, forks, assigns,
                    );
                }
            }
        }
        ExprKind::Call { args, .. }
        | ExprKind::Create { args, .. }
        | ExprKind::ListLit(args) => {
            for a in args {
                expr_statements(
                    a, lets, loops, forks, assigns,
                );
            }
        }
        ExprKind::CallValue { callee: base, args }
        | ExprKind::MethodCall { base, args, .. } => {
            expr_statements(base, lets, loops, forks, assigns);
            for a in args {
                expr_statements(
                    a, lets, loops, forks, assigns,
                );
            }
        }
        ExprKind::Binary { left, right, .. } => {
            expr_statements(left, lets, loops, forks, assigns);
            expr_statements(right, lets, loops, forks, assigns);
        }
        ExprKind::Unary { value, .. }
        | ExprKind::Ask(value) => {
            expr_statements(
                value, lets, loops, forks, assigns,
            );
        }
        ExprKind::Member { base, .. }
        | ExprKind::Maybe { base, .. }
        | ExprKind::OrReturn { base } => {
            expr_statements(
                base, lets, loops, forks, assigns,
            );
        }
        ExprKind::Str(parts) => {
            for p in parts {
                if let StrPart::Expr(x) = p {
                    expr_statements(
                        x, lets, loops, forks, assigns,
                    );
                }
            }
        }
        ExprKind::StructLit { fields, .. }
        | ExprKind::VariantLit { fields, .. } => {
            for (_, _, v) in fields {
                expr_statements(
                    v, lets, loops, forks, assigns,
                );
            }
        }
        ExprKind::Index { base, at } => {
            expr_statements(base, lets, loops, forks, assigns);
            expr_statements(at, lets, loops, forks, assigns);
        }
        ExprKind::Within { at, list } => {
            expr_statements(at, lets, loops, forks, assigns);
            expr_statements(list, lets, loops, forks, assigns);
        }
        ExprKind::Chain { first, rest } => {
            expr_statements(first, lets, loops, forks, assigns);
            for (_, x) in rest {
                expr_statements(x, lets, loops, forks, assigns);
            }
        }
        ExprKind::Range { start, end } => {
            expr_statements(start, lets, loops, forks, assigns);
            if let Some(end) = end {
                expr_statements(
                    end, lets, loops, forks, assigns,
                );
            }
        }
        _ => {}
    }
}

impl GiveCheck<'_> {
    fn read_place_indices(
        &mut self,
        e: &Expr,
        given: &mut Given,
        sink: &mut Sink,
    ) {
        match &e.kind {
            ExprKind::Member { base, .. } => {
                self.read_place_indices(base, given, sink);
            }
            ExprKind::Index { base, at } => {
                self.read_place_indices(base, given, sink);
                let mark = self.call_loans.len();
                self.hold_operand(base, TempLoanKind::Operand);
                self.expr(at, Hand::Read, given, sink);
                self.call_loans.truncate(mark);
            }
            _ => {}
        }
    }

    fn hold_operand(&mut self, e: &Expr, kind: TempLoanKind) {
        if !self.ty(e).is_some_and(|t| self.whole(t.behind())) {
            return;
        }
        let (place, path) = if let Some(ptr) = deref_root(e) {
            (named_place_root(ptr), place_path_after_deref(e))
        } else {
            (named_place_root(e), place_path(e))
        };
        if let Some(root) = place.and_then(|p| self.resolution.use_at(p.span)) {
            self.call_loans.push(TempLoan {
                root,
                path,
                kind,
                made: e.span,
            });
        }
    }

    fn indirect_call(
        &mut self,
        callee: &Expr,
        args: &[Expr],
        given: &mut Given,
        sink: &mut Sink,
    ) {
        self.twice(args, sink);
        self.expr(callee, Hand::Read, given, sink);
        let mark = self.call_loans.len();
        if is_place(callee) {
            let root = place_root(callee);
            if let Some(id) = self.resolution.use_at(root.span) {
                self.call_loans.push(TempLoan {
                    root: id,
                    path: place_path(callee),
                    kind: TempLoanKind::Shared,
                    made: callee.span,
                });
            }
        }
        for arg in args {
            self.expr(arg, Hand::Give, given, sink);
            self.push_call_loans(arg, true, sink);
        }
        self.call_loans.truncate(mark);
    }

    fn push_call_loans(
        &mut self,
        a: &Expr,
        may_write: bool,
        sink: &mut Sink,
    ) {
        if may_write && matches!(self.ty(a), Some(Ty::MutRef(_))) {
            let place = place_root(a);
            if let Some(root) = self.resolution.use_at(place.span) {
                self.walk_held(
                    root, &place_path(a), a.span, Touch::Write, sink,
                );
            }
        }
        match &a.kind {
            ExprKind::Unary {
                op: op @ (UnOp::Addr | UnOp::AddrMut),
                value,
            } if matches!(self.ty(a), Some(Ty::Ptr(_) | Ty::MutPtr(_))) =>
            {
                let kind = if *op == UnOp::AddrMut {
                    TempLoanKind::Exclusive
                } else {
                    TempLoanKind::Shared
                };
                if let Some(ptr) = deref_root(value) {
                    let suffix = place_path_after_deref(value);
                    if let Some(p_id) =
                        self.resolution.use_at(place_root(ptr).span)
                    {
                        self.call_loans.push(TempLoan {
                            root: p_id,
                            path: suffix.clone(),
                            kind,
                            made: a.span,
                        });
                        let extra: Vec<TempLoan> = self
                            .loans
                            .iter()
                            .filter(|o| o.by == p_id)
                            .map(|o| {
                                let mut full = o.path.clone();
                                full.extend(suffix.clone());
                                TempLoan {
                                    root: o.root,
                                    path: full,
                                    kind,
                                    made: a.span,
                                }
                            })
                            .collect();
                        self.call_loans.extend(extra);
                    }
                } else if named_place_root(value).is_some() {
                    if let Some(root) =
                        self.resolution.use_at(place_root(value).span)
                    {
                        self.call_loans.push(TempLoan {
                            root,
                            path: place_path(value),
                            kind,
                            made: a.span,
                        });
                    }
                }
            }
            ExprKind::Name(_)
                if matches!(
                    self.ty(a),
                    Some(
                        Ty::Ref(_)
                            | Ty::MutRef(_)
                            | Ty::Ptr(_)
                            | Ty::MutPtr(_)
                    )
                ) =>
            {
                if let Some(id) = self.resolution.use_at(a.span) {
                    let extra: Vec<TempLoan> = self
                        .loans
                        .iter()
                        .filter(|o| o.by == id)
                        .map(|o| TempLoan {
                            root: o.root,
                            path: o.path.clone(),
                            kind: if o.change {
                                TempLoanKind::Exclusive
                            } else {
                                TempLoanKind::Shared
                            },
                            made: a.span,
                        })
                        .collect();
                    self.call_loans.extend(extra);
                }
            }
            _ => {}
        }
    }

    fn lent_in_call(
        &mut self,
        id: BindingId,
        path: &[PathStep],
        at: Span,
        touch: Touch,
        from: usize,
        sink: &mut Sink,
    ) -> bool {
        let hit = self.call_loans[from..].iter().find(|l| {
            if l.root != id || !paths_overlap(&l.path, path) {
                return false;
            }
            match (l.kind, touch) {
                (TempLoanKind::Exclusive, _) => true,
                (TempLoanKind::Receiver, Touch::Give) => false,
                (TempLoanKind::Operand | TempLoanKind::Receiver,
                    Touch::Update) => path.len() < l.path.len(),
                (_, touch) => touch != Touch::Read,
            }
        });
        let Some(loan) = hit else {
            return false;
        };
        let (kind, made) = (loan.kind, loan.made);
        if !self.lent_said.insert((at.file, at.start, at.end)) {
            return true;
        }
        let root = self.name_of(id);
        let said = if kind == TempLoanKind::Exclusive {
            format!(
                "`{root}` is already borrowed mutably in this call: \
                 nothing else touches it at the same time"
            )
        } else {
            format!(
                "`{root}` is already borrowed for reading in this \
                 call: it cannot change at the same time"
            )
        };
        sink.push(
            Diagnostic::error(codes::E5020, said, at)
                .with_place(made, "borrowed here")
                .with_note(
                    "one place cannot have an exclusive borrow \
                     alongside another access",
                ),
        );
        true
    }

    fn lent(
        &mut self,
        id: BindingId,
        at: Span,
        touch: Touch,
        sink: &mut Sink,
    ) {
        self.lent_path(id, &[], at, touch, sink);
    }

    fn lent_path(
        &mut self,
        id: BindingId,
        path: &[PathStep],
        at: Span,
        touch: Touch,
        sink: &mut Sink,
    ) {
        self.walk_held(id, path, at, touch, sink);
        if self.lent_in_call(id, path, at, touch, 0, sink) {
            return;
        }
        let hit = self.loans.iter().find_map(|l| {
            let wanted = l.root == id
                && paths_overlap(&l.path, path)
                && (l.change || touch != Touch::Read);
            if !wanted {
                return None;
            }
            l.holds_at(at.start).map(|last| (l, last))
        });
        let Some((loan, last)) = hit else {
            return;
        };
        let (by, change, made) = (loan.by, loan.change, loan.made);
        if !self.lent_said.insert((at.file, at.start, at.end)) {
            return;
        }
        let by = self.name_of(by);
        let mut root = self.name_of(id);
        for step in &loan.path {
            match step {
                PathStep::Field(name) => {
                    root.push('.');
                    root.push_str(name);
                }
                PathStep::Number(n) => {
                    root.push('[');
                    root.push_str(n);
                    root.push(']');
                }
                PathStep::Computed => root.push_str("[…]"),
            }
        }
        let said = if change {
            format!(
                "`{root}` is lent to `{by}`, which changes it: \
                 nothing else touches it while `{by}` lives"
            )
        } else {
            format!(
                "`{root}` is lent to `{by}` for reading: it does not \
                 change while `{by}` lives"
            )
        };
        sink.push(
            Diagnostic::error(codes::E5020, said, at)
                .with_place(made, "lent here")
                .with_place(last, format!("`{by}` is still used here"))
                .with_note("a reference lives until its last use"),
        );
    }

    fn reread(
        &mut self,
        a: &lang_tree::AssignStmt,
        given: &mut Given,
        sink: &mut Sink,
    ) {
        if let Some(ptr) = &a.deref {
            self.expr(ptr, Hand::Read, given, sink);
            let root = place_root(ptr);
            if let Some(id) = self.resolution.use_at(root.span) {
                self.lent_path(
                    id,
                    &assign_path(a),
                    a.name_span,
                    Touch::Read,
                    sink,
                );
            }
            return;
        }
        for step in &a.path {
            if let Step::Index(at) = step {
                self.expr(at, Hand::Read, given, sink);
            }
        }
        let Some(id) = self.resolution.use_at(a.name_span) else {
            return;
        };
        self.lent_path(
            id,
            &assign_path(a),
            a.name_span,
            Touch::Read,
            sink,
        );
        self.still_here(
            id,
            &assigned_field_path(a).0,
            a.name_span,
            given,
            sink,
        );
    }

    fn hold_walk(&mut self, source: &Expr, body: Span) -> bool {
        if !is_place(source) {
            return false;
        }
        let Some(root) = self.resolution.use_at(place_root(source).span)
        else {
            return false;
        };
        let path = place_path(source);
        let fixed = matches!(
            self.ty(source),
            Some(Ty::Ref(t) | Ty::MutRef(t))
                if matches!(t.as_ref(), Ty::Map(..))
                    || matches!(t.as_ref(), Ty::List(item) if self.whole(item))
        );
        self.walking.push(Walk {
            root,
            frozen: if fixed {
                loan_places(&self.loans, root, &path).collect()
            } else {
                Vec::new()
            },
            path,
            source: source.span,
            from: body.start,
            until: body.end,
        });
        true
    }

    fn walk_held(
        &mut self,
        id: BindingId,
        path: &[PathStep],
        at: Span,
        touch: Touch,
        sink: &mut Sink,
    ) {
        if touch == Touch::Read {
            return;
        }
        let hit = self.walking.iter().find_map(|w| {
            if at.start < w.from || at.start > w.until {
                return None;
            }
            if !w.frozen.is_empty()
                && loan_places(&self.loans, id, path).any(|(root, path)| {
                    w.frozen.iter().any(|(owner, walked)| {
                        *owner == root && paths_overlap(&path, walked)
                    })
                })
            {
                Some((w, "changed"))
            } else if w.root == id
                && matches!(touch, Touch::Give | Touch::Replace)
            {
                Some((w, "given away or replaced"))
            } else {
                None
            }
        });
        let Some((walk, action)) = hit else {
            return;
        };
        let source = walk.source;
        if !self.lent_said.insert((at.file, at.start, at.end)) {
            return;
        }
        let root = self.name_of(id);
        sink.push(
            Diagnostic::error(
                codes::E5020,
                format!(
                    "`{root}` is walked: it is not {action} until the \
                     walk ends"
                ),
                at,
            )
            .with_place(source, "walked here")
            .with_note(
                "a walk holds its place to the end of the loop",
            ),
        );
    }

    fn walk_popped(
        &mut self,
        id: BindingId,
        at: Span,
        sink: &mut Sink,
    ) {
        let hit = self.walking.iter().find(|w| {
            w.root == id && w.from <= at.start && at.start <= w.until
        });
        let Some(walk) = hit else {
            return;
        };
        if !self.lent_said.insert((at.file, at.start, at.end)) {
            return;
        }
        let root = self.name_of(id);
        sink.push(
            Diagnostic::error(
                codes::E5020,
                format!(
                    "`{root}` is walked: its length does not change \
                     until the walk ends"
                ),
                at,
            )
            .with_place(walk.source, "walked here")
            .with_note("a walk visits every element it started with"),
        );
    }

    fn walk_replaced(
        &mut self,
        id: BindingId,
        written: &[PathStep],
        a: &lang_tree::AssignStmt,
        sink: &mut Sink,
    ) {
        let at = a.name_span;
        let hit = self.walking.iter().find(|w| {
            w.root == id
                && w.from <= at.start
                && at.start <= w.until
                && replaces(written, &w.path)
        });
        let Some(walk) = hit else {
            return;
        };
        let source = walk.source;
        if !self.lent_said.insert((at.file, at.start, at.end)) {
            return;
        }
        let mut place = a.name.clone();
        for step in &a.path {
            match step {
                Step::Field(name, _) => {
                    place.push('.');
                    place.push_str(name);
                }
                Step::Index(_) => place.push_str("[…]"),
            }
        }
        sink.push(
            Diagnostic::error(
                codes::E5020,
                format!(
                    "`{place}` is walked: it is not replaced until the \
                     walk ends"
                ),
                at,
            )
            .with_place(source, "walked here")
            .with_note(
                "a walk holds its place to the end of the loop; an \
                 element may be written, the whole place may not",
            ),
        );
    }

    fn twice(&mut self, args: &[Expr], sink: &mut Sink) {
        let mut seen: Vec<(BindingId, BindingId, &[PathStep])> =
            Vec::new();
        for a in args {
            if !matches!(self.ty(a), Some(Ty::MutRef(_))) {
                continue;
            }
            let Some(id) = self.resolution.use_at(a.span) else {
                continue;
            };
            let mut places: Vec<_> = self
                .loans
                .iter()
                .filter(|l| l.by == id)
                .map(|l| (l.root, l.path.as_slice()))
                .collect();
            if places.is_empty() {
                places.push((id, &[]));
            }
            let fight = seen.iter().any(|(other, root, path)| {
                *other == id
                    || places.iter().any(|(base, suffix)| {
                        root == base && paths_overlap(path, suffix)
                    })
            });
            if fight {
                let name = self.name_of(id);
                sink.push(
                    Diagnostic::error(
                        codes::E5020,
                        format!(
                            "`{name}` is passed twice: two names \
                             would change one place"
                        ),
                        a.span,
                    )
                    .with_note(
                        "one place has one name that changes it",
                    ),
                );
            }
            seen.extend(places.into_iter().map(|(root, path)| {
                (id, root, path)
            }));
        }
    }

    fn name_of(&self, id: BindingId) -> String {
        self.resolution
            .bindings
            .iter()
            .find(|b| b.id == id)
            .map(|b| b.name.clone())
            .unwrap_or_default()
    }
}

#[cfg(test)]
mod tests {
    use crate::tests::{diagnostics, ok};
    use lang_diagnostics::{codes, Code};

    const POINT: &str = "struct Point { x as mut int; y as int; }
        struct Line { start as Point; end as Point; }
        take(p as Point) { print(\"{p.x}\"); }";

    fn said(body: &str) -> Vec<Code> {
        diagnostics(&format!("{POINT} main() {{ {body} }}"))
            .iter()
            .map(|d| d.code)
            .collect()
    }

    fn fine(body: &str) {
        ok(&format!("{POINT} main() {{ {body} }}"));
    }

    const P: &str = "p as mut Point = Point { x = 1, y = 2 };";

    #[test]
    fn assignment_gives_the_value_away() {
        assert_eq!(
            said(&format!("{P} q as Point = p; print(\"{{p.x}}\");")),
            vec![codes::E5001]
        );
    }

    #[test]
    fn one_move_is_refused_once() {
        assert_eq!(
            said(&format!(
                "{P} q as Point = p; print(\"{{p.x}}\");
                 print(\"{{p.y}}\");"
            )),
            vec![codes::E5001]
        );
    }

    #[test]
    fn a_receiver_is_needed_in_its_own_call() {
        let found: Vec<Code> = diagnostics(
            "entity Node { next as mut ~Node;
                 make() as State { State { next~ } }
                 hold(n as Node) mut { state.next = n; } }
             main() { a as mut Node = Node(); a.hold(a); }",
        )
        .iter()
        .map(|d| d.code)
        .collect();
        assert_eq!(found, vec![codes::E5001]);
    }

    #[test]
    fn a_copy_is_asked_for_by_name() {
        fine(&format!(
            "{P} q as mut Point = p.copy(); q.x = 5;
             print(\"{{p.x}} {{q.x}}\");"
        ));
    }

    #[test]
    fn an_argument_gives_the_value_away() {
        assert_eq!(
            said(&format!("{P} take(p); print(\"{{p.x}}\");")),
            vec![codes::E5001]
        );
        fine(&format!("{P} take(p.copy()); print(\"{{p.x}}\");"));
    }

    #[test]
    fn push_gives_the_value_away() {
        assert_eq!(
            said(&format!(
                "{P} ps as mut List<Point> = []; ps.push(p);
                 print(\"{{p.x}}\");"
            )),
            vec![codes::E5001]
        );
    }

    #[test]
    fn a_map_key_goes_into_the_map() {
        assert_eq!(
            said(&format!(
                "{P} m as mut Map<Point, int> = Map(); m[p] = 1;
                 print(\"{{p.x}}\");"
            )),
            vec![codes::E5001]
        );
        fine(&format!(
            "{P} m as mut Map<Point, int> = Map(); m[p.copy()] = 1;
             print(\"{{p.x}}\");"
        ));
    }

    #[test]
    fn giving_a_part_gives_only_that_part() {
        let line = "line as Line = Line {
            start = Point { x = 1, y = 2 },
            end = Point { x = 3, y = 4 } };";
        fine(&format!(
            "{line} s as Point = line.start;
             print(\"{{s.x}} {{line.end.x}}\");"
        ));
        assert_eq!(
            said(&format!(
                "{line} s as Point = line.start;
                 print(\"{{line.start.x}}\");"
            )),
            vec![codes::E5001]
        );
        assert_eq!(
            said(&format!(
                "{line} s as Point = line.start;
                 q as Line = line;"
            )),
            vec![codes::E5001]
        );
        fine(&format!(
            "{line} s as Point = line.start.copy();
             print(\"{{s.x}} {{line.end.x}}\");"
        ));
    }

    #[test]
    fn a_part_of_the_receiver_stays_with_the_caller() {
        assert_eq!(
            diagnostics(
                "struct Point { x as mut int; y as int; }
                 struct Line { start as Point; end as Point;
                     first() as Point { return state.start; } }
                 main() {}"
            )
            .iter()
            .map(|d| d.code)
            .collect::<Vec<_>>(),
            vec![codes::E5015]
        );
    }

    #[test]
    fn a_condition_parameter_only_looks() {
        let c = "c as ~Point = Point { x = 1, y = 2 };";
        let ps = "ps as List<Point> = [Point { x = 1, y = 2 }];";
        assert_eq!(
            said(&format!(
                "{c} d as ~Point = c.when {{ |p| r as Point = p;
                     r.x > 0 }};"
            )),
            vec![codes::E5015]
        );
        let eat = "eat(p as Point) as bool { print(\"{p.x}\"); return
                   true; }";
        let got: Vec<Code> = diagnostics(&format!(
            "{POINT} {eat} main() {{ {ps} q as ~Point =
             ps.find[p](eat(p)); }}"
        ))
        .iter()
        .map(|d| d.code)
        .collect();
        assert!(got.contains(&codes::E5015), "{got:?}");
        fine(&format!(
            "{c} d as ~Point = c.when {{ |p| p.x > 0 }};"
        ));
    }

    #[test]
    fn a_walk_gives_the_elements_away() {
        let ps = "ps as List<Point> = [Point { x = 1, y = 2 }];";
        fine(&format!("{ps} for p in ps {{ take(p); }}"));
        assert_eq!(
            said(&format!(
                "{ps} for p in ps {{ take(p); }}
                 print(\"{{ps.len()}}\");"
            )),
            vec![codes::E5001]
        );
        fine(&format!(
            "{ps} for p in ps.copy() {{ take(p); }}
             print(\"{{ps.len()}}\");"
        ));
    }

    #[test]
    fn a_question_to_a_list_gives_the_list_away() {
        let ps = "ps as List<Point> = [Point { x = 1, y = 2 }];";
        assert_eq!(
            said(&format!(
                "{ps} p as ~Point = ps.first();
                 print(\"{{ps.len()}}\");"
            )),
            vec![codes::E5001]
        );
        fine(&format!(
            "{ps} p as ~Point = ps.copy().first();
             print(\"{{ps.len()}}\");"
        ));
    }

    #[test]
    fn a_branch_that_gives_gives_for_good() {
        assert_eq!(
            said(&format!(
                "{P} if p.x > 0 {{ take(p); }} print(\"{{p.x}}\");"
            )),
            vec![codes::E5001]
        );
    }

    #[test]
    fn a_loop_gives_on_its_first_pass() {
        assert_eq!(
            said(&format!(
                "{P} n as mut int = 0;
                 while n < 2 {{ take(p); n = n + 1; }}"
            )),
            vec![codes::E5001]
        );
    }

    #[test]
    fn a_loop_condition_gives_on_every_pass() {
        let found: Vec<Code> = diagnostics(
            "struct Point { x as mut int; y as int; }
             eats(p as Point) as bool { return p.x > 5; }
             main() {
                 p as mut Point = Point { x = 1, y = 2 };
                 n as mut int = 0;
                 while n < 2 && !eats(p) { n = n + 1; }
             }",
        )
        .iter()
        .map(|d| d.code)
        .collect();
        assert_eq!(found, vec![codes::E5001]);
    }

    #[test]
    fn a_loop_condition_that_reads_is_fine() {
        fine(&format!(
            "{P} while p.x < 5 {{ p.x = p.x + 1; }}"
        ));
    }

    #[test]
    fn a_new_value_makes_the_name_good_again() {
        fine(&format!(
            "{P} take(p); p = Point {{ x = 7, y = 8 }};
             print(\"{{p.x}}\");"
        ));
    }

    #[test]
    fn a_copy_stops_at_storage_of_its_own() {
        assert_eq!(
            said(
                "outer as List<List<int>> = [[1]];
                 twin as List<List<int>> = outer.copy();"
            ),
            vec![codes::E5016]
        );
        assert_eq!(
            diagnostics(
                "struct Holder { items as List<int>; tag as int; }
                 main() {
                     h as Holder = Holder { items = [1], tag = 7 };
                     g as Holder = h.copy();
                 }"
            )
            .iter()
            .map(|d| d.code)
            .collect::<Vec<_>>(),
            vec![codes::E5016]
        );
        fine(
            "line as Line = Line { start = Point { x = 1, y = 2 },
                                   end = Point { x = 3, y = 4 } };
             twin as Line = line.copy(); print(\"{line.start.x}\");",
        );
        ok("struct Box<T> { value as T; }
            main() {
                b as Box<int> = Box { value = 2 };
                c as Box<int> = b.copy();
                print(\"{b.value}\");
            }");
    }

    #[test]
    fn an_enum_holding_itself_moves_and_has_no_word_copy() {
        const SELF_HOLDING: &str =
            "enum E { X(n as ~E), Y(k as int) }";
        let codes = |body: &str| {
            diagnostics(&format!("{SELF_HOLDING} main() {{ {body} }}"))
                .iter()
                .map(|d| d.code)
                .collect::<Vec<_>>()
        };
        let a = "a as E = E::Y { k = 5 };";
        assert_eq!(
            codes(&format!(
                "{a} b as E = E::X {{ n = a }};
                 c as E = E::X {{ n = a }};"
            )),
            vec![codes::E5001]
        );
        assert_eq!(
            codes(&format!("{a} b as E = a.copy();")),
            vec![codes::E5016]
        );
    }

    const LEND: &str = "struct Box { n as mut int; }
        bump(w as MutRef<Box>) { w.n = w.n + 1; }
        two(a as MutRef<Box>, b as MutRef<Box>) { a.n = b.n; }
        put(w as MutRef<Box>, b as Box) { w.n = b.n; }";

    fn lend(body: &str) -> Vec<Code> {
        diagnostics(&format!("{LEND} main() {{ {body} }}"))
            .iter()
            .map(|d| d.code)
            .collect()
    }

    const HELD: &str = "b as mut Box = Box { n = 1 };";

    #[test]
    fn a_mut_ref_keeps_the_place_to_itself() {
        assert_eq!(
            lend(&format!(
                "{HELD} w as MutRef<Box> = b.mut_ref();
                 print(\"{{b.n}}\"); bump(w);"
            )),
            vec![codes::E5020]
        );
    }

    #[test]
    fn a_reference_to_an_element_holds_the_list() {
        assert_eq!(
            lend(
                "xs as mut List<Box> = [Box { n = 1 }];
                 v as Ref<Box> = xs[0].ref();
                 xs.push(Box { n = 2 }); print(\"{v.n}\");"
            ),
            vec![codes::E5020]
        );
    }

    #[test]
    fn a_ref_keeps_the_place_unchanged() {
        assert_eq!(
            lend(&format!(
                "{HELD} r as Ref<Box> = b.ref(); print(\"{{b.n}}\");
                 b.n = 5; print(\"{{r.n}}\");"
            )),
            vec![codes::E5020]
        );
    }

    #[test]
    fn an_argument_holds_the_place_to_the_end_of_the_call() {
        assert_eq!(
            lend(&format!(
                "{HELD} w as MutRef<Box> = b.mut_ref(); put(w, b);"
            )),
            vec![codes::E5020]
        );
    }

    #[test]
    fn after_the_last_use_the_place_is_free() {
        assert!(lend(&format!(
            "{HELD} w as MutRef<Box> = b.mut_ref(); bump(w);
             print(\"{{b.n}}\");"
        ))
        .is_empty());
    }

    #[test]
    fn a_reference_in_a_loop_holds_to_its_end() {
        assert_eq!(
            lend(&format!(
                "{HELD} w as MutRef<Box> = b.mut_ref();
                 n as mut int = 0;
                 while n < 2 {{
                     bump(w);
                     print(\"{{b.n}}\");
                     n = n + 1;
                 }}"
            )),
            vec![codes::E5020]
        );
    }

    #[test]
    fn a_use_in_the_other_branch_does_not_hold_this_one() {
        assert!(lend(&format!(
            "{HELD} w as MutRef<Box> = b.mut_ref();
             c as bool = true;
             if c {{
                 bump(w);
                 print(\"{{b.n}}\");
             }} else {{
                 bump(w);
             }}"
        ))
        .is_empty());
    }

    #[test]
    fn a_use_after_the_branches_holds_both() {
        assert_eq!(
            lend(&format!(
                "{HELD} w as MutRef<Box> = b.mut_ref();
                 c as bool = true;
                 if c {{
                     print(\"{{b.n}}\");
                 }}
                 bump(w);"
            )),
            vec![codes::E5020]
        );
    }

    #[test]
    fn in_a_loop_the_other_branch_is_reached_next_time() {
        assert_eq!(
            lend(&format!(
                "{HELD} w as MutRef<Box> = b.mut_ref();
                 n as mut int = 0;
                 while n < 2 {{
                     if n == 0 {{
                         print(\"{{b.n}}\");
                     }} else {{
                         bump(w);
                     }}
                     n = n + 1;
                 }}"
            )),
            vec![codes::E5020]
        );
    }

    #[test]
    fn a_mut_ref_is_not_passed_twice() {
        assert_eq!(
            lend(&format!(
                "{HELD} w as MutRef<Box> = b.mut_ref(); two(w, w);"
            )),
            vec![codes::E5020]
        );
    }

    #[test]
    fn taking_out_of_an_own_optional_gives_it_away() {
        let f = "found as ~Point = Point { x = 1, y = 2 };";
        assert_eq!(
            said(&format!(
                "{f} p as Point = found.or(Point {{ x = 0, y = 0 }});
                 q as Point = found.or(p);"
            )),
            vec![codes::E5001]
        );
    }

    #[test]
    fn what_is_behind_a_reference_stays_with_its_owner() {
        let f = "found as ~Point = Point { x = 1, y = 2 };
                 view as Ref<~Point> = found.ref();";
        assert_eq!(
            said(&format!(
                "{f} p as Point = view.or(Point {{ x = 0, y = 0 }});"
            )),
            vec![codes::E5015]
        );
    }

    #[test]
    fn a_step_holds_the_place_to_its_end() {
        assert_eq!(
            lend(
                "f as mut ~Box = Box { n = 1 };
                 z as Box = Box { n = 0 };
                 w as MutRef<~Box> = f.mut_ref();
                 w.then { |b|
                     bump(b);
                     print(\"{f.or(z).n}\");
                 };"
            ),
            vec![codes::E5020]
        );
    }

    #[test]
    fn a_question_over_a_question_gives_the_collection() {
        let m = "m as mut Map<string, string> = Map();
                 m.put(\"a\", \"x\");";
        assert_eq!(
            said(&format!("{m} s as ~string = m.get(\"a\");")),
            vec![codes::E5028]
        );
        let xs = "xs as List<string> = [\"x\"];";
        assert_eq!(
            said(&format!(
                "{xs} s as string = xs.first().or(\"\");
                 print(\"{{xs}}\");"
            )),
            vec![codes::E5001]
        );
        fine(&format!(
            "{xs} s as string = xs.first().copy().or(\"\");
             print(\"{{s}} {{xs}}\");"
        ));
    }

    #[test]
    fn the_default_goes_where_the_answer_goes() {
        let x = "x_from as List<Point> = []; x as ~Point =
                 x_from.first();
                 spare as Point = Point { x = 0, y = 0 };";
        assert_eq!(
            said(&format!(
                "{x} p as Point = x.or(spare);
                 print(\"{{spare.x}}\");"
            )),
            vec![codes::E5001]
        );
        fine(&format!(
            "{x} print(\"{{x.or(spare).y}}\");
             print(\"{{spare.x}}\");"
        ));
    }

    #[test]
    fn an_answer_read_over_a_view_is_not_copied_deep() {
        let names = "names as List<List<string>> = [[\"а\"]];";
        assert_eq!(
            said(&format!(
                "{names} print(\"{{names.at(0).or([\"б\"]).len()}}\");"
            )),
            vec![codes::E5016]
        );
        let got = advice(&format!(
            "main() {{ {names}
                 n as int = names.at(0).or([\"б\"]).len(); }}"
        ));
        let named = got.iter().any(|n| n.contains(".or(spare)"));
        assert!(named, "{got:?}");
        fine(&format!(
            "{names} spare as List<string> = [\"б\"];
             print(\"{{names.at(0).or(spare).len()}} {{names}}\");"
        ));
        fine(&format!(
            "{names} got as List<string> = names.at(0).or([\"б\"]);
             print(\"{{got}}\");"
        ));
        fine(
            "words as List<string> = [\"а\"]; k as int = 1;
             nums as List<List<int>> = [[1]];
             print(\"{words.at(5).or(\"{k} б\")}\");
             print(\"{nums.at(0).or([2]).len()} {words} {nums}\");",
        );
    }

    #[test]
    fn a_walk_holds_its_place() {
        let xs = "xs as mut List<int> = [1, 2];";
        assert_eq!(
            said(&format!("{xs} for x in xs {{ xs = [9]; }}")),
            vec![codes::E5020]
        );
        fine(&format!(
            "{xs} for x in xs {{ xs[0] = x + 1; }}
             xs = [9]; print(\"{{xs}}\");"
        ));
    }

    #[test]
    fn a_walk_through_a_view_protects_the_collection() {
        let maps = [
            ("string", "view.put(\"b\", 2);"),
            ("int", "view.put(2, 2);"),
            ("string", "view[\"b\"] = 2;"),
            ("int", "view[k] += 1;"),
            ("string", "edit(view);"),
        ];
        for (key, edit) in maps {
            let source = format!(
                "edit(m as MutRef<Map<string, int>>) {{
                     m.put(\"b\", 2);
                 }}
                 walk(view as MutRef<Map<{key}, int>>) {{
                     for k in view {{
                         {edit}
                         print(\"{{k}}\");
                     }}
                 }}
                 main() {{}}"
            );
            let found = diagnostics(&source);
            assert!(
                found.iter().any(|d| d.code == codes::E5020),
                "{edit}: {found:?}"
            );
        }
        assert_eq!(
            said(
                "xs as mut List<string> = [\"a\"];
                 view as MutRef<List<string>> = xs.mut_ref();
                 for s in view { view.push(\"b\"); print(s); }",
            ),
            vec![codes::E5020]
        );
        fine(
            "xs as mut List<string> = [\"a\"];
             view as MutRef<List<string>> = xs.mut_ref();
             for s in view { print(view); print(s); }",
        );
    }

    #[test]
    fn a_walk_protects_a_field_through_other_views() {
        for (edit, rejected) in [
            ("alias.put(\"b\", 2);", true),
            ("edit(alias);", true),
            ("s.m.put(\"b\", 2);", true),
            ("edit_box(s);", true),
            ("s.other.put(\"b\", 2);", false),
        ] {
            let source = format!(
                "struct Box {{
                     m as mut Map<string, int>;
                     other as mut Map<string, int>;
                 }}
                 edit(m as MutRef<Map<string, int>>) {{
                     m.put(\"b\", 2);
                 }}
                 edit_box(s as MutRef<Box>) {{ s.m.put(\"b\", 2); }}
                 walk(s as MutRef<Box>) {{
                     view as MutRef<Map<string, int>> = s.m.mut_ref();
                     alias as MutRef<Map<string, int>> = view;
                     for k in view {{
                         {edit}
                         print(\"{{k}}\");
                     }}
                 }}
                 main() {{}}"
            );
            let found = diagnostics(&source);
            assert_eq!(
                !found.is_empty(),
                rejected,
                "{edit}: {found:?}"
            );
            assert!(
                found.iter().all(|d| d.code == codes::E5020),
                "{edit}: {found:?}"
            );
        }
    }

    fn refuses_walk_change(source: &str) {
        let found = diagnostics(source);
        assert!(
            found.iter().any(|d| {
                d.code == codes::E5020
                    && d.secondary.iter().any(|place| {
                        place.text == "walked here"
                    })
            }),
            "{source}\n{found:?}"
        );
    }

    #[test]
    fn a_walk_holds_a_list_bound_by_match() {
        for edit in [r#"r.ys.push("z");"#, r#"r.ys[0] = "z";"#] {
            let src = format!(
                r#"struct Bag {{ ys as mut List<string>; }}
                main() {{
                    b as mut Bag = Bag {{ ys = ["alpha", "beta"] }};
                    r as MutRef<Bag> = b.mut_ref();
                    u as int = match r {{
                        Bag {{ ys }} => {{
                            for s in ys {{
                                {edit}
                                print("{{s.len()}}");
                            }}
                            1
                        }},
                        _ => 0,
                    }};
                    print("{{b.ys.len()}} {{u}}");
                }}"#
            );
            refuses_walk_change(&src);
        }
    }

    #[test]
    fn a_walk_holds_a_map_bound_by_match_through_either_alias() {
        let before = "v as MutRef<Map<string, string>> =
                      r.m.mut_ref();";
        for (decl, walk, edit) in [
            ("", "m", r#"r.m.put("a", "changed");"#),
            (before, "v", r#"m.put("a", "changed");"#),
            (before, "m", r#"v.put("a", "changed");"#),
        ] {
            let src = format!(
                r#"struct Bag {{ m as mut Map<string, string>; }}
                main() {{
                    b as mut Bag = Bag {{ m = Map() }};
                    b.m.put("a", "original");
                    r as MutRef<Bag> = b.mut_ref();
                    u as int = match r {{
                        Bag {{ m }} => {{
                            {decl}
                            for k in {walk} {{
                                {edit}
                                print(k);
                            }}
                            1
                        }},
                        _ => 0,
                    }};
                    print(u);
                }}"#
            );
            refuses_walk_change(&src);
        }
    }

    #[test]
    fn a_walk_holds_only_the_matched_field_until_the_walk_ends() {
        let source = r#"struct Bag {
            a as mut Map<string, int>;
            b as mut Map<string, int>;
        }
        main() {
            bag as mut Bag = Bag { a = Map(), b = Map() };
            bag.a.put("a", 1);
            r as MutRef<Bag> = bag.mut_ref();
            u as int = match r {
                Bag { a, b } => {
                    for k in a {
                        b.put("b", 2);
                        print(k);
                    }
                    r.a.put("a", 4);
                    1
                },
                _ => 0,
            };
            print(u);
        }"#;
        ok(source);
    }

    #[test]
    fn a_walk_holds_a_nested_variant_field_bound_by_match() {
        refuses_walk_change(
            r#"struct Bag { xs as mut List<string>; }
            enum Wrap { Empty, Full(bag as Bag), }
            struct Slot { wrap as mut Wrap; }
            main() {
                slot as mut Slot = Slot {
                    wrap = Wrap::Full { bag = Bag { xs = ["x"] } },
                };
                r as Ref<Slot> = slot.ref();
                u as int = match r {
                    Slot { wrap = Wrap::Full(Bag { xs }) } => {
                        for s in xs {
                            slot.wrap = Wrap::Empty;
                            print("{s.len()}");
                        }
                        1
                    },
                    _ => 0,
                };
                print(u);
            }"#,
        );
    }

    #[test]
    fn a_search_holds_the_buffer_of_a_borrowed_list() {
        refuses_walk_change(
            r#"grow(v as MutRef<List<string>>) as bool {
                v.push("z");
                return true;
            }
            main() {
                xs as mut List<string> = ["x"];
                v as MutRef<List<string>> = xs.mut_ref();
                hit as bool = v.any[s](grow(v) && s.len() > 0);
                print(hit);
            }"#,
        );
    }

    #[test]
    fn a_search_pattern_holds_the_buffer_of_a_borrowed_list() {
        refuses_walk_change(
            r#"struct Word { text as string; tag as int; }
            query(v as MutRef<List<Word>>) as int { return v.len(); }
            main() {
                xs as mut List<Word> = [Word { text = "1", tag = 0 }];
                v as MutRef<List<Word>> = xs.mut_ref();
                hit as bool = v.any(Word { text = "{query(v)}", .. });
                print(hit);
            }"#,
        );
    }

    #[test]
    fn an_element_yielded_by_reference_excludes_indexed_writes() {
        assert_eq!(
            said(
                "xs as mut List<Point> = [Point { x = 1, y = 2 }];
                 v as MutRef<List<Point>> = xs.mut_ref();
                 for item in v { v[0].x = 9; item.x = 8; }",
            ),
            vec![codes::E5020],
        );
        fine(
            "xs as mut List<int> = [1, 2];
             for n in xs { xs[0] = 9; print(n); }
             v as MutRef<List<int>> = xs.mut_ref();
             for n in v { v[0] = 9; print(n); }",
        );
    }

    #[test]
    fn numbers_are_copied_by_reading() {
        fine("a as int = 1; b as int = a; print(\"{a} {b}\");");
    }

    #[test]
    fn a_string_is_given_away_like_a_list() {
        assert_eq!(
            said("a as string = \"x\"; b as string = a; print(a);"),
            vec![codes::E5001]
        );
        fine(
            "a as string = \"x\"; b as string = a.copy();
             print(\"{a} {b}\");",
        );
    }

    fn notes(body: &str) -> Vec<String> {
        diagnostics(&format!("{POINT} main() {{ {body} }}"))
            .into_iter()
            .filter(|d| d.code == codes::E5001)
            .flat_map(|d| d.notes)
            .collect()
    }

    #[test]
    fn the_note_copies_the_part_that_was_given() {
        let got = notes(
            "l as Line = Line { start = Point { x = 1, y = 2 },
                               end = Point { x = 3, y = 4 } };
             s as Point = l.start;
             take(s);
             print(\"{l.start.x}\");",
        );
        assert!(
            got.iter().any(|n| n.contains("`l.start.copy()`")),
            "{got:?}"
        );
    }

    #[test]
    fn the_note_after_a_walk_offers_a_reference() {
        let got = notes(
            "ps as List<Point> = [Point { x = 1, y = 2 }];
             for p in ps { take(p); }
             print(\"{ps.len()}\");",
        );
        assert!(
            got.iter().any(|n| n.contains(
                "`items as Ref<List<Point>> = ps.ref();`"
            )),
            "{got:?}"
        );
    }

    #[test]
    fn a_part_of_a_type_parameter_is_offered_a_reference() {
        let found = diagnostics(
            "struct Pair<A> { left as A;
                 first() as A { return state.left; } }
             main() { p as Pair<int> = Pair { left = 1 };
                 print(\"{p.first()}\"); }",
        );
        let help: Vec<&String> = found
            .iter()
            .filter(|d| d.code == codes::E5015)
            .flat_map(|d| &d.help)
            .collect();
        assert!(
            help.iter().any(|h| h.contains("Ref<A>")),
            "{help:?}"
        );
        assert!(
            help.iter().all(|h| !h.contains(".copy()")),
            "{help:?}"
        );
    }

    #[test]
    fn the_note_names_no_assignment() {
        let got = notes(&format!("{P} take(p); print(\"{{p.x}}\");"));
        assert!(
            got.iter().any(|n| n.contains("`p.copy()`")),
            "{got:?}"
        );
        assert!(
            got.iter().all(|n| !n.contains("assignment")),
            "{got:?}"
        );
    }

    fn advice(src: &str) -> Vec<String> {
        diagnostics(src)
            .into_iter()
            .flat_map(|d| d.notes.into_iter().chain(d.help))
            .collect()
    }

    #[test]
    fn no_copy_is_offered_where_one_word_does_not_copy() {
        let got = advice(
            "struct Holder { items as List<int>; tag as int; }
             keep(h as Holder) { print(\"{h.tag}\"); }
             main() {
                 h as Holder = Holder { items = [1], tag = 7 };
                 keep(h);
                 print(\"{h.tag}\");
             }",
        );
        assert!(
            got.iter().any(|n| n.contains("`view as Ref<Holder>")),
            "{got:?}"
        );
        assert!(got.iter().all(|n| !n.contains(".copy()")), "{got:?}");
        let got = advice(
            "main() {
                 a as ~List<int> = [1];
                 b as ~List<int> = a;
                 print(\"{a.or([])}\");
             }",
        );
        assert!(got.iter().all(|n| !n.contains(".copy()")), "{got:?}");
        let got = advice(
            "struct Holder { items as List<int>; tag as int; }
             main() {
                 f as ~Holder = Holder { items = [1], tag = 7 };
                 view as Ref<~Holder> = f.ref();
                 h as Holder = view.or(Holder { items = [], tag = 0 });
             }",
        );
        assert!(
            got.iter().any(|n| n.contains("`view.then")),
            "{got:?}"
        );
    }

    #[test]
    fn no_copy_is_offered_for_cell_owner() {
        let got = advice(
            "cell Worker {
                 seen as mut int = 0;
                 tick() mut { state.seen = state.seen + 1; }
             }
             main() {
                 w as Cell<Worker> = create Worker();
                 w2 as Cell<Worker> = w;
                 w.drain();
                 w2.drain();
             }",
        );
        assert!(
            got.iter().any(|n| n.contains("Addr<Worker>")),
            "{got:?}"
        );
        assert!(got.iter().all(|n| !n.contains(".copy()")), "{got:?}");
        assert!(got.iter().all(|n| !n.contains(".ref()")), "{got:?}");
    }

    #[test]
    fn no_copy_or_ref_is_offered_for_optional_cell_owner() {
        let got = advice(
            "cell Worker {
                 seen as mut int = 0;
                 tick() mut { state.seen = state.seen + 1; }
             }
             main() {
                 w as ~Cell<Worker> = create Worker();
                 w2 as ~Cell<Worker> = w;
                 w3 as ~Cell<Worker> = w;
                 w2~;
                 w3~;
             }",
        );
        assert!(
            got.iter().any(|n| n.contains("Addr<Worker>")),
            "{got:?}"
        );
        assert!(got.iter().all(|n| !n.contains(".copy()")), "{got:?}");
        assert!(got.iter().all(|n| !n.contains(".ref()")), "{got:?}");
    }

    const SHARED: &str = "entity Shared { n as mut int; }";

    #[test]
    fn a_reference_is_not_offered_across_a_cell() {
        let got = advice(&format!(
            "{SHARED}
             cell Worker {{
                 seen as mut int = 0;
                 take(s as Shared) mut {{ state.seen = 1; }}
             }}
             main() {{
                 w as Cell<Worker> = create Worker();
                 s as Shared = Shared {{ n = 1 }};
                 w.post().take(s);
                 w.post().take(s);
                 w.drain();
             }}"
        ));
        assert!(
            got.iter().any(|n| n.contains("for each letter")),
            "{got:?}"
        );
        assert!(got.iter().all(|n| !n.contains(".ref()")), "{got:?}");
        let got = advice(&format!(
            "{SHARED}
             cell Keeper {{
                 kept as Shared = Shared {{ n = 1 }};
                 give() as Shared {{ return state.kept; }}
             }}
             main() {{ }}"
        ));
        assert!(
            got.iter().any(|n| n.contains("does not leave the cell")),
            "{got:?}"
        );
        assert!(got.iter().all(|n| !n.contains(".ref()")), "{got:?}");
        ok(&format!(
            "{SHARED}
             cell Keeper {{
                 kept as Shared = Shared {{ n = 1 }};
                 give() as Shared {{
                     return Shared {{ n = state.kept.n }};
                 }}
             }}
             main() {{
                 w as Cell<Keeper> = create Keeper();
                 s as Shared = w.ask().give();
                 print(\"{{s.n}}\");
                 w.drain();
             }}"
        ));
    }

    const GROUP: &str = "struct Group { items as mut List<int>;
                         other as mut List<int>; }";

    fn walk(body: &str) -> Vec<Code> {
        diagnostics(&format!("{GROUP} main() {{ {body} }}"))
            .iter()
            .map(|d| d.code)
            .collect()
    }

    const BOX: &str =
        "b as mut Group = Group { items = [1, 2], other = [] };";

    #[test]
    fn a_walked_field_is_not_replaced() {
        assert_eq!(
            walk(&format!(
                "{BOX} for n in b.items {{ print(\"{{n}}\");
                 b.items = [7, 8]; }}"
            )),
            vec![codes::E5020]
        );
    }

    #[test]
    fn find_holds_the_place_it_walks() {
        assert_eq!(
            walk(
                "xs as mut List<int> = [1, 2];
                 f as ~int = xs.find[n]((Group { items = xs,
                     other = [] }).items.len() > n);
                 print(\"{f.or(-1)}\");"
            ),
            vec![codes::E5020, codes::E5001]
        );
        assert_eq!(
            walk(&format!(
                "{BOX} f as ~int = b.items.find[n]((Group {{
                 items = b.items, other = [] }}).items.len() > n);
                 print(\"{{f.or(-1)}}\");"
            )),
            vec![codes::E5020, codes::E5001]
        );
    }

    #[test]
    fn a_walk_lets_its_element_and_neighbours_be_written() {
        assert_eq!(
            walk(&format!(
                "{BOX} for n in b.items {{ b.items[1] = 8; b.other = [n]; }}
                 b.items = [7]; print(\"{{b.items.len()}} {{b.other.len()}}\");"
            )),
            vec![]
        );
    }

    #[test]
    fn numbers_written_apart_are_different_places() {
        assert_eq!(
            walk(
                "rows as mut List<List<int>> = [[1, 2], [3]];
                 for n in rows[0] { rows[1] = [n]; }
                 print(\"{rows.len()}\");"
            ),
            vec![]
        );
        assert_eq!(
            walk(
                "rows as mut List<List<int>> = [[1, 2], [3]];
                 i as int = 0;
                 for n in rows[i] { rows[1] = [n]; }
                 print(\"{rows.len()}\");"
            ),
            vec![codes::E5020]
        );
    }
}
