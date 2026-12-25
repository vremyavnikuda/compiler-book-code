use std::collections::HashMap;

use lang_check::type_names;
use lang_diagnostics::{codes, Diagnostic, FileId, Sink, Span};
use lang_tree::*;

pub(crate) struct Link {
    pub user: FileId,
    pub name: String,
    pub path: String,
    pub target: FileId,
    pub span: Span,
    pub written: bool,
}

pub(crate) struct Modules {
    pub paths: Vec<Option<String>>,
    pub links: Vec<Link>,
}

pub(crate) fn link(
    program: &mut Program,
    modules: &Modules,
    sink: &mut Sink,
) {
    let names = Names::new(program, modules);
    for f in &mut program.functions {
        f.name = names.canonical(f.name_span.file, &f.name);
    }
    for d in &mut program.types {
        d.name = names.canonical(d.name_span.file, &d.name);
    }
    for e in &mut program.enums {
        e.name = names.canonical(e.name_span.file, &e.name);
    }
    for c in &mut program.consts {
        c.name = names.canonical(c.name_span.file, &c.name);
    }
    rewrite(program, &names, sink);
}

fn rewrite(program: &mut Program, names: &Names<'_>, sink: &mut Sink) {
    let bindings = Resolution::resolve(program);
    let variants = program
        .enums
        .iter()
        .flat_map(|e| {
            e.variants.iter().map(|v| {
                let fields =
                    v.fields.iter().map(|f| f.name.clone()).collect();
                ((e.name.clone(), v.name.clone()), fields)
            })
        })
        .collect();
    let mut walk = Rewrite {
        names,
        bindings: &bindings,
        variants,
        file: 0,
        generics: Vec::new(),
        sink,
    };
    for f in &mut program.functions {
        walk.file = f.name_span.file;
        walk.generics = type_names(&f.generics);
        walk.signature(&mut f.params, &mut f.result);
        for e in &mut f.requires {
            walk.expr(e);
        }
        walk.block(&mut f.body);
    }
    for d in &mut program.types {
        walk.file = d.name_span.file;
        walk.generics =
            d.generics.iter().map(|(g, _)| g.clone()).collect();
        for f in &mut d.fields {
            walk.field(f);
        }
        if let Some(m) = &mut d.make {
            walk.signature(&mut m.params, &mut m.result);
            walk.block(&mut m.body);
        }
        for m in &mut d.methods {
            walk.signature(&mut m.params, &mut m.result);
            walk.block(&mut m.body);
        }
    }
    walk.generics.clear();
    for d in &mut program.enums {
        walk.file = d.name_span.file;
        for v in &mut d.variants {
            for f in &mut v.fields {
                walk.field(f);
            }
        }
    }
    for c in &mut program.consts {
        walk.file = c.name_span.file;
        walk.ty(&mut c.ty);
        walk.expr(&mut c.value);
    }
    for t in &mut program.tests {
        walk.file = t.name_span.file;
        walk.block(&mut t.body);
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Function,
    Type,
    Enum,
    Const,
}

struct Names<'a> {
    homes: HashMap<String, Vec<(FileId, Kind)>>,
    modules: &'a Modules,
}

impl<'a> Names<'a> {
    fn new(program: &Program, modules: &'a Modules) -> Self {
        let builtins = lang_check::builtins();
        let mut names = Self {
            homes: HashMap::new(),
            modules,
        };
        let mut add = |name: &str, at: Span, kind| {
            let homes =
                names.homes.entry(name.to_string()).or_default();
            if !homes.contains(&(at.file, kind)) {
                homes.push((at.file, kind));
            }
        };
        for f in &program.functions {
            if !builtins.contains_key(f.name.as_str())
                && f.name != "main"
            {
                add(&f.name, f.name_span, Kind::Function);
            }
        }
        for d in &program.types {
            add(&d.name, d.name_span, Kind::Type);
        }
        for e in &program.enums {
            add(&e.name, e.name_span, Kind::Enum);
        }
        for c in &program.consts {
            add(&c.name, c.name_span, Kind::Const);
        }
        names
    }

    fn files(
        &self,
        name: &str,
        accept: impl Fn(Kind) -> bool,
    ) -> Vec<FileId> {
        let mut files = Vec::new();
        for &(file, kind) in self.homes.get(name).into_iter().flatten()
        {
            if accept(kind) && !files.contains(&file) {
                files.push(file);
            }
        }
        files
    }

    fn links(&self, file: FileId, module: &str) -> Vec<&Link> {
        let mut hits: Vec<&Link> = Vec::new();
        for l in self.used_by(file) {
            if (l.path == module
                || !module.contains("::") && l.name == module)
                && !hits.iter().any(|h| h.target == l.target)
            {
                hits.push(l);
            }
        }
        hits
    }

    fn canonical(&self, file: FileId, bare: &str) -> String {
        match &self.modules.paths[file as usize] {
            Some(module) => format!("{module}::{bare}"),
            None => bare.to_string(),
        }
    }

    fn used_by(&self, file: FileId) -> impl Iterator<Item = &Link> {
        self.modules.links.iter().filter(move |l| l.user == file)
    }
}

struct Rewrite<'a, 's> {
    names: &'a Names<'a>,
    file: FileId,
    bindings: &'a Resolution,
    variants: HashMap<(String, String), Vec<String>>,
    generics: Vec<String>,
    sink: &'s mut Sink,
}

impl Rewrite<'_, '_> {
    fn resolve(
        &mut self,
        name: &str,
        at: Span,
        accept: impl Fn(Kind) -> bool,
    ) -> Option<String> {
        if let Some((module, bare)) = name.rsplit_once("::") {
            return self.qualified(module, bare, at, accept);
        }
        let files = self.names.files(name, accept);
        if files.is_empty() {
            return None;
        }
        if files.contains(&self.file) {
            return Some(self.names.canonical(self.file, name));
        }
        self.unqualified(name, &files, at);
        None
    }

    fn unqualified(
        &mut self,
        name: &str,
        files: &[FileId],
        at: Span,
    ) {
        let mut near: Vec<&Link> = Vec::new();
        for l in self.names.used_by(self.file) {
            if files.contains(&l.target)
                && !near.iter().any(|other| other.target == l.target)
            {
                near.push(l);
            }
        }
        let module_path = |file: FileId| {
            self.names.modules.paths[file as usize]
                .clone()
                .unwrap_or_else(|| "main".to_string())
        };
        let (message, note) = match near.as_slice() {
            [only] => {
                let short =
                    self.names.links(self.file, &only.name);
                let prefix = if !only.name.is_empty()
                    && short.len() == 1
                {
                    &only.name
                } else {
                    &only.path
                };
                (
                    format!(
                        "`{name}` belongs to module `{}`",
                        only.path
                    ),
                    format!(
                        "qualify imported names with their module: \
                         `{prefix}::{name}`"
                    ),
                )
            }
            [] => {
                let path = module_path(files[0]);
                let short =
                    path.rsplit("::").next().unwrap_or(&path);
                (
                    format!(
                        "`{name}` belongs to module `{path}`, which \
                         this file does not `use`"
                    ),
                    format!(
                        "add `use {path};` and write \
                         `{short}::{name}`"
                    ),
                )
            }
            many => {
                let examples: Vec<String> = many
                    .iter()
                    .map(|l| format!("`{}::{name}`", l.path))
                    .collect();
                (
                    format!("`{name}` belongs to multiple modules"),
                    format!(
                        "qualify with the module name, for example {}",
                        examples.join(" or ")
                    ),
                )
            }
        };
        self.sink.push(
            Diagnostic::error(codes::E8017, message, at)
                .with_note(note),
        );
    }

    fn qualified(
        &mut self,
        module: &str,
        bare: &str,
        at: Span,
        accept: impl Fn(Kind) -> bool,
    ) -> Option<String> {
        let hits = self.names.links(self.file, module);
        if hits.len() > 1 {
            let paths: Vec<String> =
                hits.iter().map(|l| format!("`{}`", l.path)).collect();
            let calls: Vec<String> = hits
                .iter()
                .map(|l| format!("`{}::{bare}`", l.path))
                .collect();
            self.sink.push(
                Diagnostic::error(
                    codes::E8012,
                    format!(
                        "`{module}` names two modules: {}",
                        paths.join(" and ")
                    ),
                    at,
                )
                .with_note(format!(
                    "write the full path: {}",
                    calls.join(" or ")
                )),
            );
            return None;
        }
        let Some(target) = hits.first().map(|l| l.target) else {
            self.sink.push(
                Diagnostic::error(
                    codes::E8010,
                    format!(
                        "`{module}` is not a module this file uses"
                    ),
                    at,
                )
                .with_note(
                    "a module is named by the last word of its `use`",
                ),
            );
            return None;
        };
        let declared =
            self.names.files(bare, accept).contains(&target);
        if !declared {
            self.sink.push(
                Diagnostic::error(
                    codes::E8011,
                    format!(
                        "module `{module}` does not declare \
                             `{bare}`"
                    ),
                    at,
                )
                .with_note(
                    "a module declares functions, types, enums \
                            and constants",
                ),
            );
            return None;
        }
        Some(self.names.canonical(target, bare))
    }

    fn primitive(&mut self, callee: &str, hint: &str, at: Span) {
        let home = &self.names.modules.paths[self.file as usize];
        if home.as_ref().is_some_and(|p| p.starts_with("std::")) {
            return;
        }
        self.sink.push(
            Diagnostic::error(
                codes::E8013,
                format!(
                    "`{callee}` is a primitive of the standard library"
                ),
                at,
            )
            .with_note(format!("call `{hint}`")),
        );
    }

    fn ty(&mut self, written: &mut TypeExpr) {
        let at = written.span;
        written.map_names(&mut |name, _| {
            if matches!(
                name,
                "std::cell::Addr" | "std::Ref" | "std::MutRef"
            ) || self.generics.iter().any(|g| g == name)
            {
                return None;
            }
            self.resolve(name, at, |k| {
                matches!(k, Kind::Type | Kind::Enum)
            })
        });
    }

    fn signature(
        &mut self,
        params: &mut [Param],
        result: &mut Option<TypeExpr>,
    ) {
        for p in params {
            self.ty(&mut p.ty);
        }
        if let Some(result) = result {
            self.ty(result);
        }
    }

    fn field(&mut self, f: &mut Field) {
        self.ty(&mut f.ty);
        if let Some(e) = &mut f.default {
            self.expr(e);
        }
    }

    fn pattern(&mut self, pattern: &mut Pattern) {
        match pattern {
            Pattern::Record {
                name,
                name_span,
                fields,
                rest,
                span,
            } => {
                if !*rest
                    && let Some((head, variant)) =
                        name.rsplit_once("::")
                    && self.names.links(self.file, head).is_empty()
                    && self.enum_candidate(head)
                    && let Some(written) = fields
                        .iter()
                        .map(|f| {
                            let Pattern::Literal(value) = &f.pattern
                            else {
                                return None;
                            };
                            Some((
                                f.name.clone(),
                                f.name_span,
                                value.clone(),
                            ))
                        })
                        .collect()
                {
                    let mut value = Expr {
                        kind: ExprKind::VariantLit {
                            base: Box::new(Expr {
                                kind: ExprKind::Name(head.to_string()),
                                span: *name_span,
                            }),
                            variant: variant.to_string(),
                            variant_span: *name_span,
                            generic_args: Vec::new(),
                            fields: written,
                        },
                        span: *span,
                    };
                    self.expr(&mut value);
                    *pattern = Pattern::Literal(value);
                    return;
                }
                if let Some(canonical) =
                    self.resolve(name, *name_span, |k| k == Kind::Type)
                {
                    *name = canonical;
                }
                for f in fields {
                    self.pattern(&mut f.pattern);
                }
            }
            Pattern::VariantWith { base, args, .. } => {
                self.enum_base(base);
                for p in args {
                    self.pattern(p);
                }
            }
            Pattern::Typed { ty, .. } => self.ty(ty),
            Pattern::Literal(e) => self.expr(e),
            Pattern::Range { start, end, .. } => {
                self.expr(start);
                if let Some(end) = end {
                    self.expr(end);
                }
            }
            Pattern::Wildcard
            | Pattern::Bind { .. }
            | Pattern::Absent(_) => {}
        }
    }

    fn enum_base(&mut self, base: &mut Expr) {
        if let ExprKind::Name(name) = &mut base.kind {
            if let Some(canonical) =
                self.resolve(name, base.span, |k| k == Kind::Enum)
            {
                *name = canonical;
            }
        } else {
            self.expr(base);
        }
    }

    fn enum_candidate(&self, name: &str) -> bool {
        let Some((module, bare)) = name.rsplit_once("::") else {
            return !self
                .names
                .files(name, |k| k == Kind::Enum)
                .is_empty();
        };
        !self.names.links(self.file, module).is_empty()
            && self.names.homes.get(bare).is_some_and(|homes| {
                homes.iter().any(|(_, kind)| *kind == Kind::Enum)
            })
    }

    fn block(&mut self, block: &mut Block) {
        for s in &mut block.statements {
            match s {
                Stmt::Let(l) => {
                    self.ty(&mut l.ty);
                    self.expr(&mut l.value);
                }
                Stmt::Fn(f) => {
                    self.signature(&mut f.params, &mut f.result);
                    self.block(&mut f.body);
                }
                Stmt::Assign(a) => {
                    if a.deref.is_none()
                        && self.constant_at(a.name_span)
                        && let Some(name) =
                            self.resolve(&a.name, a.name_span, |k| {
                                k == Kind::Const
                            })
                    {
                        a.name = name;
                    }
                    if let Some(ptr) = &mut a.deref {
                        self.expr(ptr);
                    }
                    for step in &mut a.path {
                        if let Step::Index(e) = step {
                            self.expr(e);
                        }
                    }
                    self.expr(&mut a.value);
                }
                Stmt::If(i) => {
                    self.expr(&mut i.cond);
                    self.block(&mut i.then_block);
                    if let Some(b) = &mut i.else_block {
                        self.block(b);
                    }
                }
                Stmt::While(w) => {
                    self.expr(&mut w.cond);
                    self.block(&mut w.body);
                }
                Stmt::Undo(b) => self.block(b),
                Stmt::For(f) => {
                    self.expr(&mut f.source);
                    self.block(&mut f.body);
                }
                Stmt::Expr(e)
                | Stmt::Discard(e)
                | Stmt::Post(e)
                | Stmt::Drain(e)
                | Stmt::Emit(e)
                | Stmt::Assert(e)
                | Stmt::Invariant(e) => self.expr(e),
                Stmt::Return(r) => {
                    if let Some(e) = &mut r.value {
                        self.expr(e);
                    }
                }
                Stmt::Break(_) | Stmt::Continue(_) => {}
            }
        }
    }

    fn expr(&mut self, expr: &mut Expr) {
        match &mut expr.kind {
            ExprKind::Call {
                callee,
                generic_args,
                args,
            } => {
                for written in generic_args.iter_mut() {
                    self.ty(written);
                }
                if let Some(head) = self.bindings.local_call(callee, expr.span) {
                    if !generic_args.is_empty() {
                        for arg in args.iter_mut() {
                            self.expr(arg);
                        }
                        return;
                    }
                    let nested = self
                        .bindings
                        .use_at(head.span)
                        .and_then(|id| self.bindings.binding(id))
                        .is_some_and(|b| {
                            b.kind == BindingKind::Function
                        });
                    if !nested {
                        for arg in args.iter_mut() {
                            self.expr(arg);
                        }
                        expr.kind = ExprKind::CallValue {
                            callee: Box::new(head),
                            args: std::mem::take(args),
                        };
                        return;
                    }
                    for arg in args.iter_mut() {
                        self.expr(arg);
                    }
                    return;
                }
                if let Some(p) = lang_check::primitive(callee) {
                    self.primitive(callee, p.public_hint, expr.span);
                }
                for e in args.iter_mut() {
                    self.expr(e);
                }
                if let Some((head, variant)) = callee.rsplit_once("::")
                    && self.names.links(self.file, head).is_empty()
                    && self.enum_candidate(head)
                {
                    let Some(name) =
                        self.resolve(head, expr.span, |k| {
                            k == Kind::Enum
                        })
                    else {
                        return;
                    };
                    let variant = variant.to_string();
                    let names = self
                        .variants
                        .get(&(name.clone(), variant.clone()));
                    let fields = std::mem::take(args)
                        .into_iter()
                        .enumerate()
                        .map(|(i, e)| {
                            let field = names
                                .and_then(|n| n.get(i))
                                .cloned()
                                .unwrap_or_else(|| format!("#{i}"));
                            (field, e.span, e)
                        })
                        .collect();
                    self.reject_variant_type_args(
                        generic_args,
                        expr.span,
                    );
                    expr.kind = ExprKind::VariantLit {
                        base: Box::new(Expr {
                            kind: ExprKind::Name(name),
                            span: expr.span,
                        }),
                        variant,
                        variant_span: expr.span,
                        generic_args: Vec::new(),
                        fields,
                    };
                } else if let Some(name) =
                    self.resolve(callee, expr.span, |k| {
                        matches!(k, Kind::Function | Kind::Type)
                    })
                {
                    *callee = name;
                }
            }
            ExprKind::Unary { value, .. } | ExprKind::Ask(value) => {
                self.expr(value);
            }
            ExprKind::Fn(f) => {
                self.signature(
                    &mut f.function.params,
                    &mut f.function.result,
                );
                self.block(&mut f.function.body);
            }
            ExprKind::Binary { left, right, .. } => {
                self.expr(left);
                self.expr(right);
            }
            ExprKind::Chain { first, rest } => {
                self.expr(first);
                for (_, e) in rest {
                    self.expr(e);
                }
            }
            ExprKind::Str(parts) => {
                for part in parts {
                    if let StrPart::Expr(e) = part {
                        self.expr(e);
                    }
                }
            }
            ExprKind::Create { name, args } => {
                if let Some(canonical) =
                    self.resolve(name, expr.span, |k| k == Kind::Type)
                {
                    *name = canonical;
                }
                for e in args {
                    self.expr(e);
                }
            }
            ExprKind::ListLit(args) => {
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
            ExprKind::Maybe { base, .. }
            | ExprKind::OrReturn { base } => self.expr(base),
            ExprKind::Member {
                base, name, path, ..
            } => {
                if *path && let ExprKind::Name(head) = &base.kind {
                    if !self.names.links(self.file, head).is_empty()
                        || !self.enum_candidate(head)
                    {
                        if let Some(canonical) = self.qualified(
                            head,
                            name,
                            expr.span,
                            |k| matches!(k, Kind::Const | Kind::Function),
                        ) {
                            expr.kind = ExprKind::Name(canonical);
                        }
                    } else {
                        self.enum_base(base);
                    }
                } else {
                    self.expr(base);
                }
            }
            ExprKind::StructLit {
                name,
                generic_args,
                fields,
            } => {
                for written in generic_args.iter_mut() {
                    self.ty(written);
                }
                if let Some(canonical) =
                    self.resolve(name, expr.span, |k| k == Kind::Type)
                {
                    *name = canonical;
                }
                for (_, _, e) in fields {
                    self.expr(e);
                }
            }
            ExprKind::VariantLit {
                base,
                variant,
                generic_args,
                fields,
                ..
            } => {
                for written in generic_args.iter_mut() {
                    self.ty(written);
                }
                for (_, _, e) in fields.iter_mut() {
                    self.expr(e);
                }
                if let ExprKind::Name(head) = &base.kind
                    && (!self.names.links(self.file, head).is_empty()
                        || !self.enum_candidate(head))
                {
                    if let Some(name) =
                        self.qualified(head, variant, expr.span, |k| {
                            k == Kind::Type
                        })
                    {
                        expr.kind = ExprKind::StructLit {
                            name,
                            generic_args: std::mem::take(generic_args),
                            fields: std::mem::take(fields),
                        };
                    }
                } else {
                    self.reject_variant_type_args(
                        generic_args,
                        expr.span,
                    );
                    self.enum_base(base);
                }
            }
            ExprKind::Index { base, at } => {
                self.expr(base);
                self.expr(at);
            }
            ExprKind::Within { at, list } => {
                self.expr(at);
                self.expr(list);
            }
            ExprKind::Arena(a) => {
                self.expr(&mut a.cap);
                self.expr(&mut a.site);
                self.block(&mut a.body);
            }
            ExprKind::Block(b) => self.block(b),
            ExprKind::ChainCall { base, block, .. } => {
                self.expr(base);
                self.block(&mut block.body);
            }
            ExprKind::SearchCall { base, head, .. } => {
                self.expr(base);
                match &mut **head {
                    SearchHead::Arg(e) => {
                        if let ExprKind::Name(name) = &mut e.kind
                            && self.bindings.use_at(e.span).is_none()
                        {
                            if let Some(canonical) =
                                self.resolve(name, e.span, |k| {
                                    matches!(
                                        k,
                                        Kind::Const | Kind::Function
                                    )
                                })
                            {
                                *name = canonical;
                            }
                        } else {
                            self.expr(e);
                        }
                    }
                    SearchHead::Pattern { pattern, .. } => {
                        self.pattern(pattern);
                    }
                    SearchHead::Bind { pattern, cond, .. } => {
                        self.pattern(pattern);
                        self.expr(cond);
                    }
                }
            }
            ExprKind::Match(m) => {
                self.expr(&mut m.scrutinee);
                for arm in &mut m.arms {
                    self.pattern(&mut arm.pattern);
                    self.expr(&mut arm.value);
                }
            }
            ExprKind::Name(name) => {
                if self.constant_at(expr.span)
                    && let Some(canonical) =
                        self.resolve(name, expr.span, |k| {
                            matches!(k, Kind::Const | Kind::Function)
                        })
                {
                    *name = canonical;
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

    fn reject_variant_type_args(
        &mut self,
        generic_args: &mut Vec<TypeExpr>,
        span: Span,
    ) {
        if generic_args.is_empty() {
            return;
        }
        self.sink.push(
            Diagnostic::error(
                codes::E4004,
                "a variant takes no type arguments",
                span,
            )
            .with_note("the variant is named by its enum"),
        );
        generic_args.clear();
    }

    fn constant_at(&self, span: Span) -> bool {
        self.bindings
            .use_at(span)
            .and_then(|id| self.bindings.binding(id))
            .is_none_or(|b| b.kind == BindingKind::Constant)
    }
}

#[cfg(test)]
mod tests {
    use lang_diagnostics::Sink;
    use lang_tree::{ExprKind, Program, Stmt};

    fn load(
        name: &str,
        files: &[(&str, &str)],
    ) -> (Sink, Option<Program>) {
        let root = std::env::temp_dir()
            .join(format!("lang-link-{name}-{}", std::process::id()));
        let _ = std::fs::remove_dir_all(&root);
        for (path, text) in files {
            let file = root.join(path);
            std::fs::create_dir_all(file.parent().unwrap()).unwrap();
            std::fs::write(file, text).unwrap();
        }
        let mut sink = Sink::new();
        let entry = root.join("main.lang").display().to_string();
        let (_, program) = crate::load(&entry, &mut sink);
        let _ = std::fs::remove_dir_all(&root);
        (sink, program.ok())
    }

    fn callee(program: &Program, of: &str) -> String {
        let f = program.functions.iter().find(|f| f.name == of);
        let body = &f.expect("функция есть").body.statements;
        let e = match &body[0] {
            Stmt::Return(r) => r.value.as_ref().unwrap(),
            Stmt::Expr(e) => e,
            other => panic!("ждали вызов: {other:?}"),
        };
        let ExprKind::Call { callee, .. } = &e.kind else {
            panic!("ждали вызов: {e:?}");
        };
        callee.clone()
    }

    fn codes(sink: &Sink) -> Vec<String> {
        sink.diagnostics().iter().map(|d| d.code.to_string()).collect()
    }

    const IN_A: &str = "parse() as int { return 1; }";
    const IN_B: &str = "parse() as int { return 2; }";

    #[test]
    fn every_imported_declaration_gets_the_module() {
        let main = "use a; main() { a::parse(); }";
        let files = [("a.lang", IN_A), ("main.lang", main)];
        let (_, p) = load("plain", &files);
        let p = p.expect("собирается");
        assert!(p.functions.iter().any(|f| f.name == "a::parse"));
        assert_eq!(callee(&p, "main"), "a::parse");
    }

    #[test]
    fn shared_names_get_the_module() {
        let m = "use a; use b; main() { b::parse(); }";
        let files =
            [("a.lang", IN_A), ("b.lang", IN_B), ("main.lang", m)];
        let (_, p) = load("shared", &files);
        let p = p.expect("собирается");
        assert_eq!(callee(&p, "main"), "b::parse");
    }

    #[test]
    fn own_function_first() {
        let b = "parse() as int { return 2; }
            own() as int { return parse(); }";
        let m = "use a; use b; main() { b::own(); }";
        let files =
            [("a.lang", IN_A), ("b.lang", b), ("main.lang", m)];
        let (_, p) = load("own", &files);
        let p = p.expect("собирается");
        assert_eq!(callee(&p, "b::own"), "b::parse");
    }

    #[test]
    fn a_bare_foreign_function_is_refused() {
        let main = "use a; main() { parse(); }";
        let files = [("a.lang", IN_A), ("main.lang", main)];
        let (sink, _) = load("e8017", &files);
        assert_eq!(codes(&sink), ["E8017"]);
        let said = &sink.diagnostics()[0];
        assert_eq!(said.message, "`parse` belongs to module `a`");
        assert_eq!(
            said.notes,
            ["qualify imported names with their module: `a::parse`"]
        );
    }

    #[test]
    fn a_builtin_call_is_left_to_the_check() {
        let m = "print(x as int) as int { return x; }";
        let main = "use a; use b; main() { print(\"hi\"); }";
        let files =
            [("a.lang", m), ("b.lang", m), ("main.lang", main)];
        let (sink, p) = load("builtin", &files);
        assert_eq!(codes(&sink), Vec::<String>::new());
        let p = p.expect("связывание молчит");
        assert!(p.functions.iter().any(|f| f.name == "a::print"));
        assert_eq!(callee(&p, "main"), "print");
    }

    #[test]
    fn two_modules_with_one_name_are_refused() {
        let m = "use a; use b; main() { parse(); }";
        let files =
            [("a.lang", IN_A), ("b.lang", IN_B), ("main.lang", m)];
        let (sink, _) = load("e8017-many", &files);
        assert_eq!(codes(&sink), ["E8017"]);
        let said = &sink.diagnostics()[0];
        assert_eq!(
            said.message,
            "`parse` belongs to multiple modules"
        );
        assert_eq!(
            said.notes,
            ["qualify with the module name, for example \
              `a::parse` or `b::parse`"]
        );
    }

    #[test]
    fn a_bare_name_of_an_unused_module_is_refused() {
        let c = "use a; other() { a::parse(); }";
        let main = "use c; main() { parse(); }";
        let files = [
            ("a.lang", IN_A),
            ("c.lang", c),
            ("main.lang", main),
        ];
        let (sink, _) = load("e8017-unused", &files);
        assert_eq!(codes(&sink), ["E8017"]);
        let said = &sink.diagnostics()[0];
        assert_eq!(
            said.message,
            "`parse` belongs to module `a`, which this file does \
             not `use`"
        );
        assert_eq!(said.notes, ["add `use a;` and write `a::parse`"]);
    }

    #[test]
    fn bare_types_enums_and_constants_are_refused() {
        let a = "public struct Entry { public n as int; }
            public enum Mode { Fast }
            public const LIMIT as int = 5;";
        let main = "use a;
            main() {
                x as Entry = a::Entry { n = 1 };
                m as Mode = a::Mode::Fast;
                n as int = LIMIT;
                print(\"{x.n}{n}\");
            }";
        let files = [("a.lang", a), ("main.lang", main)];
        let (sink, _) = load("e8017-kinds", &files);
        assert_eq!(codes(&sink), ["E8017", "E8017", "E8017"]);
        let said: Vec<&str> = sink
            .diagnostics()
            .iter()
            .map(|d| d.message.as_str())
            .collect();
        assert_eq!(
            said,
            [
                "`Entry` belongs to module `a`",
                "`Mode` belongs to module `a`",
                "`LIMIT` belongs to module `a`",
            ]
        );
    }

    #[test]
    fn the_module_must_be_used() {
        let main = "main() { a::parse(); }";
        let (sink, _) = load("e8010", &[("main.lang", main)]);
        assert_eq!(codes(&sink), ["E8010"]);
    }

    #[test]
    fn the_function_must_be_declared() {
        let main = "use a; main() { a::missing(); }";
        let files = [("a.lang", IN_A), ("main.lang", main)];
        let (sink, _) = load("e8011", &files);
        assert_eq!(codes(&sink), ["E8011"]);
    }

    const SHOP: (&str, &str) =
        ("shop/cart.lang", "total() as int { return 1; }");
    const BANK: (&str, &str) =
        ("bank/cart.lang", "total() as int { return 2; }");

    #[test]
    fn two_modules_may_share_a_short_name() {
        let files = [
            SHOP,
            BANK,
            ("sa.lang", "use shop::cart; fa() { cart::total(); }"),
            ("sb.lang", "use bank::cart; fb() { cart::total(); }"),
            ("main.lang", "use sa; use sb; main() { sa::fa(); }"),
        ];
        let (sink, p) = load("short", &files);
        assert_eq!(codes(&sink), Vec::<String>::new());
        let p = p.expect("собирается");
        assert_eq!(callee(&p, "sa::fa"), "shop::cart::total");
        assert_eq!(callee(&p, "sb::fb"), "bank::cart::total");
    }

    #[test]
    fn a_short_name_of_two_modules_is_refused() {
        let uses = "use shop::cart; use bank::cart;";
        let full = format!("{uses} main() {{ bank::cart::total(); }}");
        let (sink, p) = load("full", &[SHOP, BANK, ("main.lang", &full)]);
        assert_eq!(codes(&sink), Vec::<String>::new());
        assert_eq!(
            callee(&p.expect("собирается"), "main"),
            "bank::cart::total"
        );

        let short = format!("{uses} main() {{ cart::total(); }}");
        let (sink, _) =
            load("e8012", &[SHOP, BANK, ("main.lang", &short)]);
        assert_eq!(codes(&sink), ["E8012"]);
    }

    #[test]
    fn the_library_is_named_by_its_path() {
        let call = "std::io::line(bytes(8))";
        let main = format!("main() {{ {call}; }}");
        let (sink, p) = load("std", &[("main.lang", &main)]);
        assert_eq!(codes(&sink), Vec::<String>::new());
        assert_eq!(
            callee(&p.expect("собирается"), "main"),
            "std::io::line"
        );

        let short = "main() { io::line(bytes(8)); }";
        let (sink, _) = load("std-short", &[("main.lang", short)]);
        assert_eq!(codes(&sink), ["E8010"]);

        let used = "use std::io; main() { io::line(bytes(8)); }";
        let (sink, _) = load("std-use", &[("main.lang", used)]);
        assert_eq!(codes(&sink), Vec::<String>::new());
    }

    #[test]
    fn a_primitive_is_for_the_library() {
        let main = "main() { read_line(bytes(8)); }";
        let (sink, _) = load("e8013", &[("main.lang", main)]);
        assert_eq!(codes(&sink), ["E8013"]);
    }

    #[test]
    fn every_primitive_names_its_library_call() {
        let main = "main() {
            n as int = utf8_byte_len(\"a\");
            b as u8 = utf8_byte_at(\"a\", 0).or(0);
            c as char = utf8_char_at(\"a\", 0).or('x');
            xs as List<u8> = [65];
            s as string = utf8_from_bytes(xs).or(\"\");
            q as ~(~string) = read_line(bytes(1));
            d as f64 = ieee_div_f64(1.0, 2.0);
            r as f64 = ieee_sqrt_f64(4.0);
            f as ~f64 = parse_f64(\"1.5\");
            stdin_byte();
            stdin_char();
            write_text(\"w\");
            ewrite_text(\"e\");
            resource_bytes(bytes(1));
            pool_next_id();
            stale_handle();
            print(n); print(b); print(c); print(s);
            print(d); print(r); print(f.or(0.0));
        }";
        let (sink, _) = load("e8013-all", &[("main.lang", main)]);
        assert_eq!(sink.diagnostics().len(), 15);
        let want = [
            ("utf8_byte_len", "call `std::text::byte_len(...)`"),
            ("utf8_byte_at", "call `std::text::byte_at(...)`"),
            ("utf8_char_at", "call `std::text::char_at(...)`"),
            (
                "utf8_from_bytes",
                "call `std::text::from_bytes(...)`",
            ),
            ("read_line", "call `std::io::line(...)`"),
            ("ieee_div_f64", "call `std::math::div_f64(...)`"),
            ("ieee_sqrt_f64", "call `std::math::sqrt_f64(...)`"),
            ("parse_f64", "call `std::parse::float(...)`"),
            ("stdin_byte", "call `std::io::byte()`"),
            ("stdin_char", "call `std::io::char()`"),
            ("write_text", "call `std::io::write(...)`"),
            ("ewrite_text", "call `std::io::eprint(...)`"),
            ("resource_bytes", "call `bytes(...)`"),
            ("pool_next_id", "call `std::pool::Pool()`"),
            ("stale_handle", "call `std::pool`"),
        ];
        for (name, hint) in want {
            let said = sink.diagnostics().iter().find(|d| {
                d.message.starts_with(&format!("`{name}` "))
            });
            let said = said.unwrap_or_else(|| {
                panic!(
                    "нет отказа про {name}: {:?}",
                    sink.diagnostics()
                )
            });
            assert_eq!(said.notes, [hint.to_string()], "{name}");
        }
    }

    #[test]
    fn qualified_declarations_survive_checking_and_execution() {
        let a = "public {
            struct Entry { public n as int; }
            enum Mode { Fast, Wrap(n as int) }
            const LIMIT as int = 5;
            cell Counter {
                n as int = 3;
                public make() as State { State {} }
                public read() as int { return state.n; }
            }
        }";
        let b = "public struct Entry { public n as int; }
                 public enum Mode { Fast }
                 public const LIMIT as int = 7;";
        let main = "use a; use b;
            main() {
                left as a::Entry = a::Entry { n = a::LIMIT };
                right as b::Entry = b::Entry { n = b::LIMIT };
                mode as a::Mode = a::Mode::Wrap(right.n);
                fast as b::Mode = b::Mode::Fast;
                c as Cell<a::Counter> = create a::Counter();
                print(match left { a::Entry { n } => n, _ => 0 });
                print(match mode {
                    a::Mode::Fast => 0,
                    a::Mode::Wrap(n) => n,
                });
                print(match fast { b::Mode::Fast => 1 });
                print(c.ask().read());
            }";
        let (mut sink, p) = load(
            "qualified-values",
            &[("main.lang", main), ("a.lang", a), ("b.lang", b)],
        );
        let p = p.unwrap();
        assert_eq!(p.imported_files, [1, 2]);
        let ready = crate::prepare(&p, &mut sink);
        assert!(ready.is_some(), "{:?}", sink.diagnostics());
        let mut lines = Vec::new();
        lang_interp::run(&p, &mut lines).unwrap();
        assert_eq!(lines, ["5", "7", "1", "3"]);
    }

    #[test]
    fn qualified_type_arguments_and_local_shadowing_are_preserved() {
        let module = "public struct T {} public cell C {}
                      public const LIMIT as int = 1;";
        let main = "use a; use b;
            sample(xs as List<a::T>, maybe as ~a::T,
                r as std::Ref<a::T>, w as std::MutRef<a::T>,
                ptr as *a::T, wptr as *mut a::T, c as Cell<a::C>,
                addr as std::cell::Addr<a::C>, m as Map<int, a::T>) {}
            main() { LIMIT as int = 8; print(LIMIT); }";
        let (sink, program) = load(
            "qualified-types",
            &[
                ("main.lang", main),
                ("a.lang", module),
                ("b.lang", module),
            ],
        );
        assert_eq!(codes(&sink), Vec::<String>::new());
        let p = program.unwrap();
        let main =
            p.functions.iter().find(|f| f.name == "main").unwrap();
        let Stmt::Expr(output) = &main.body.statements[1] else {
            panic!("expected print");
        };
        let ExprKind::Call { args, .. } = &output.kind else {
            panic!("expected print");
        };
        assert!(
            matches!(&args[0].kind, ExprKind::Name(n) if n == "LIMIT")
        );
        let sample =
            p.functions.iter().find(|f| f.name == "sample").unwrap();
        let types: Vec<_> =
            sample.params.iter().map(|p| p.ty.to_string()).collect();
        assert_eq!(
            types,
            [
                "List<a::T>",
                "~a::T",
                "std::Ref<a::T>",
                "std::MutRef<a::T>",
                "*a::T",
                "*mut a::T",
                "Cell<a::C>",
                "std::cell::Addr<a::C>",
                "Map<int, a::T>",
            ]
        );
    }

    #[test]
    fn geo_body_errors_stay_in_geo() {
        let main = "use geo;
                    total() as int (pure) { return geo::area(); }
                    main() { print(total()); }";
        let geo =
            "public area() as int (pure) { print(1); return 1; }";
        let (mut sink, p) =
            load("geo", &[("main.lang", main), ("geo.lang", geo)]);
        lang_check::check(&p.unwrap(), &mut sink);
        assert_eq!(codes(&sink), ["E6002"]);
        assert_eq!(sink.diagnostics()[0].span().unwrap().file, 1);
    }

    #[test]
    fn bare_types_and_constants_need_the_module() {
        let module = "public struct T {} public const N as int = 1;";
        let main = "use a; use b; main() { x as T = T {}; print(N); }";
        let (sink, _) = load(
            "ambiguous-types",
            &[
                ("main.lang", main),
                ("a.lang", module),
                ("b.lang", module),
            ],
        );
        assert_eq!(codes(&sink), ["E8017", "E8017", "E8017"]);
        assert_eq!(
            sink.diagnostics()[0].message,
            "`T` belongs to multiple modules"
        );
    }
}
