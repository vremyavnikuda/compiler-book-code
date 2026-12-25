use std::collections::HashSet;

use lang_diagnostics::FileId;
use lang_tree::walk;

use super::*;

pub(super) fn check_consts(
    program: &Program,
    resolution: &Resolution,
    enums: &HashMap<String, Vec<String>>,
    types: &HashMap<String, TypeInfo>,
    payloads: &HashMap<String, Vec<(String, Ty)>>,
    sink: &mut Sink,
) -> HashMap<String, Binding> {
    let mut known = HashMap::new();
    let mut names = BTreeSet::new();
    for c in &program.consts {
        let bare = c.name.rsplit("::").next().unwrap_or(&c.name);
        if !shouting(bare) {
            sink.push(
                Diagnostic::error(
                    codes::E9006,
                    format!(
                        "a constant name `{}` is written in capitals",
                        c.name
                    ),
                    c.name_span,
                )
                .with_note("so the value is computed before the run"),
            );
        }
        if !names.insert((c.name_span.file, &c.name)) {
            sink.error(
                codes::E9004,
                format!("constant `{}` is already declared", c.name),
                c.name_span,
            );
            continue;
        }
        let Some(ty) = resolve_ty(&c.ty, enums, types) else {
            sink.error(
                codes::E4002,
                format!("unknown type `{}`", c.ty),
                c.ty.span,
            );
            known.insert(
                c.name.clone(),
                Binding {
                    ty: Ty::Unit,
                    is_mut: false,
                    kind: BindKind::Refused,
                },
            );
            continue;
        };
        if !constant_type(&ty, types, payloads, &mut Vec::new()) {
            sink.error(
                codes::E9009,
                format!(
                    "constant type `{}` is not allowed: it must be \
                     an immutable value without runtime resources or \
                     an opaque cause",
                    c.ty
                ),
                c.ty.span,
            );
        }
        before_run(
            &c.value,
            &known,
            &BTreeSet::new(),
            program,
            resolution,
            sink,
            &mut BTreeSet::new(),
            c.name_span.file,
        );
        known.insert(
            c.name.clone(),
            Binding {
                ty,
                is_mut: false,
                kind: BindKind::Const,
            },
        );
    }
    known
}

fn constant_type(
    ty: &Ty,
    types: &HashMap<String, TypeInfo>,
    payloads: &HashMap<String, Vec<(String, Ty)>>,
    seen: &mut Vec<Ty>,
) -> bool {
    match ty {
        Ty::Bool
        | Ty::Int(_)
        | Ty::Float(_)
        | Ty::Decimal
        | Ty::Char
        | Ty::Str
        | Ty::Resource => true,
        Ty::Optional(inner) => {
            constant_type(inner, types, payloads, seen)
        }
        Ty::Data(name, args) => {
            if seen.contains(ty) {
                return true;
            }
            if seen.iter().any(|prior| {
                matches!(prior, Ty::Data(n, _) if n == name)
                    && type_complexity(ty) >= type_complexity(prior)
            }) {
                return false;
            }
            let Some(info) = types.get(name) else {
                return false;
            };
            if info.kind != TypeKind::Struct {
                return false;
            }
            let bound = info
                .generics
                .iter()
                .cloned()
                .zip(args.iter().cloned())
                .collect();
            seen.push(ty.clone());
            let allowed =
                info.fields.iter().all(|(_, field, mutable)| {
                    !mutable
                        && constant_type(
                            &Checker::substitute(field, &bound),
                            types,
                            payloads,
                            seen,
                        )
                });
            seen.pop();
            allowed
        }
        Ty::Enum(name) => {
            if seen.contains(ty) {
                return true;
            }
            seen.push(ty.clone());
            let allowed = payloads
                .iter()
                .filter(|(variant, _)| {
                    variant.starts_with(&format!("{name}."))
                })
                .all(|(_, fields)| {
                    fields.iter().all(|(_, field)| {
                        constant_type(field, types, payloads, seen)
                    })
                });
            seen.pop();
            allowed
        }
        _ => false,
    }
}

fn shouting(name: &str) -> bool {
    name.chars().any(|c| c.is_alphabetic())
        && !name.chars().any(|c| c.is_lowercase())
}

fn before_run(
    e: &Expr,
    known: &HashMap<String, Binding>,
    locals: &BTreeSet<String>,
    program: &Program,
    resolution: &Resolution,
    sink: &mut Sink,
    defaults: &mut BTreeSet<String>,
    current_file: FileId,
) {
    let visit = |e: &Expr,
                 sink: &mut Sink,
                 defaults: &mut BTreeSet<String>| {
        before_run(
            e, known, locals, program, resolution, sink, defaults,
            current_file,
        )
    };
    let enum_base = |e: &Expr| {
        matches!(&e.kind, ExprKind::Name(n)
            if program.enums.iter().any(|d| &d.name == n))
    };
    match &e.kind {
        ExprKind::Int(_)
        | ExprKind::Dec(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Char(_)
        | ExprKind::Empty => {}
        ExprKind::Str(parts) => {
            for part in parts {
                if let StrPart::Expr(e) = part {
                    visit(e, sink, defaults);
                }
            }
        }
        ExprKind::Name(name) => {
            if !known.contains_key(name) && !locals.contains(name) {
                sink.push(
                    Diagnostic::error(
                        codes::E9007,
                        format!(
                            "`{name}` is not a constant declared above"
                        ),
                        e.span,
                    )
                    .with_note(
                        "only what is declared earlier is known \
                         before run",
                    ),
                );
            }
        }
        ExprKind::Unary { value, .. } => visit(value, sink, defaults),
        ExprKind::Binary { left, right, .. } => {
            visit(left, sink, defaults);
            visit(right, sink, defaults);
        }
        ExprKind::Chain { first, rest } => {
            visit(first, sink, defaults);
            for (_, value) in rest {
                visit(value, sink, defaults);
            }
        }
        ExprKind::Call { callee, args, .. } => {
            let pure = callee == "bytes"
                || crate::is_pure_primitive(callee)
                || program.functions.iter().any(|f| {
                    &f.name == callee
                        && crate::declared_effects(f)
                            .iter()
                            .any(|(p, _)| p == "pure")
                });
            if !pure {
                sink.push(
                    Diagnostic::error(
                        codes::E9008,
                        format!("`{callee}` is not declared `pure`"),
                        e.span,
                    )
                    .with_note(
                        "before run, only ordinary functions with a \
                         checked `pure` contract are called",
                    ),
                );
            }
            if pure && callee != "bytes" {
                check_indirect_consts(
                    callee, program, resolution, current_file, known,
                    e.span, sink,
                );
            }
            for arg in args {
                visit(arg, sink, defaults);
            }
        }
        ExprKind::Member { base, .. } => {
            if !enum_base(base) {
                visit(base, sink, defaults);
            }
        }
        ExprKind::VariantLit { base, fields, .. } => {
            if !enum_base(base) {
                visit(base, sink, defaults);
            }
            for (_, _, value) in fields {
                visit(value, sink, defaults);
            }
        }
        ExprKind::StructLit { name, fields, .. } => {
            for (_, _, value) in fields {
                visit(value, sink, defaults);
            }
            if defaults.insert(name.clone()) {
                if let Some(decl) =
                    program.types.iter().find(|d| &d.name == name)
                {
                    for field in &decl.fields {
                        if !fields
                            .iter()
                            .any(|(n, _, _)| n == &field.name)
                        {
                            if let Some(value) = &field.default {
                                before_run(
                                    value,
                                    known,
                                    &BTreeSet::new(),
                                    program,
                                    resolution,
                                    sink,
                                    defaults,
                                    current_file,
                                );
                            }
                        }
                    }
                }
                defaults.remove(name);
            }
        }
        ExprKind::Match(m) => {
            visit(&m.scrutinee, sink, defaults);
            for arm in &m.arms {
                let mut bound = locals.clone();
                arm.pattern.visit_exprs(&mut |e| {
                    let is_enum =
                        matches!(arm.pattern, Pattern::VariantWith { .. })
                            && enum_base(e);
                    if !is_enum {
                        visit(e, sink, defaults);
                    }
                });
                for (name, _) in arm.pattern.bindings() {
                    bound.insert(name);
                }
                before_run(
                    &arm.value, known, &bound, program, resolution,
                    sink, defaults, current_file,
                );
            }
        }
        ExprKind::ChainCall { op, .. } => {
            later(&format!("`.{}`", op.name()), e.span, sink)
        }
        ExprKind::MethodCall { name, .. } => {
            later(&format!("`.{name}(...)`"), e.span, sink)
        }
        ExprKind::Maybe { name, .. } => {
            later(&format!("`?.{name}`"), e.span, sink)
        }
        ExprKind::Arena(_) => later("`arena`", e.span, sink),
        _ => sink.push(
            Diagnostic::error(
                codes::E9003,
                "this expression is not computed before run",
                e.span,
            )
            .with_note(
                "allowed: immutable values, operations on them and \
                 ordinary `pure` functions",
            ),
        ),
    }
}

fn check_indirect_consts(
    callee: &str,
    program: &Program,
    resolution: &Resolution,
    current_file: FileId,
    known: &HashMap<String, Binding>,
    at: Span,
    sink: &mut Sink,
) {
    let known_names: HashSet<&str> =
        known.keys().map(String::as_str).collect();
    scan_indirect_call(
        callee,
        program,
        resolution,
        None,
        current_file,
        &known_names,
        at,
        sink,
    );
}

pub(super) fn check_indirect_method_consts(
    program: &Program,
    resolution: &Resolution,
    typed: &Types,
    sink: &mut Sink,
) {
    let mut known: HashSet<&str> = HashSet::new();
    let mut seen_decls: BTreeSet<(FileId, &str)> = BTreeSet::new();
    for c in &program.consts {
        if !seen_decls.insert((c.name_span.file, &c.name)) {
            continue;
        }
        let mut defaults = BTreeSet::new();
        scan_const_value_calls(
            &c.value,
            program,
            resolution,
            typed,
            c.name_span.file,
            &known,
            &mut defaults,
            sink,
        );
        known.insert(&c.name);
    }
}

#[allow(clippy::too_many_arguments)]
fn scan_const_value_calls(
    e: &Expr,
    program: &Program,
    resolution: &Resolution,
    typed: &Types,
    current_file: FileId,
    known: &HashSet<&str>,
    defaults: &mut BTreeSet<String>,
    sink: &mut Sink,
) {
    walk::expression_with(e, &mut |sub| match &sub.kind {
        ExprKind::Call { callee, .. } => {
            let pure = callee != "bytes"
                && !crate::is_pure_primitive(callee)
                && program.functions.iter().any(|f| {
                    &f.name == callee
                        && crate::declared_effects(f)
                            .iter()
                            .any(|(p, _)| p == "pure")
                });
            if pure {
                scan_indirect_call(
                    callee,
                    program,
                    resolution,
                    Some(typed),
                    current_file,
                    known,
                    sub.span,
                    sink,
                );
            }
        }
        ExprKind::StructLit { name, fields, .. } => {
            if defaults.insert(name.clone()) {
                if let Some(decl) =
                    program.types.iter().find(|d| &d.name == name)
                {
                    for field in &decl.fields {
                        if !fields
                            .iter()
                            .any(|(n, _, _)| n == &field.name)
                        {
                            if let Some(value) = &field.default {
                                scan_const_value_calls(
                                    value,
                                    program,
                                    resolution,
                                    typed,
                                    current_file,
                                    known,
                                    defaults,
                                    sink,
                                );
                            }
                        }
                    }
                }
                defaults.remove(name);
            }
        }
        _ => {}
    });
}

#[allow(clippy::too_many_arguments)]
fn scan_indirect_call(
    callee: &str,
    program: &Program,
    resolution: &Resolution,
    typed: Option<&Types>,
    current_file: FileId,
    known: &HashSet<&str>,
    at: Span,
    sink: &mut Sink,
) {
    let Some(f) = program
        .functions
        .iter()
        .find(|f| f.name == callee && f.name_span.file == current_file)
    else {
        return;
    };
    ConstScan {
        program,
        resolution,
        typed,
        file: current_file,
        known,
        at,
        visited: HashSet::new(),
        reported: HashSet::new(),
        defaults: HashSet::new(),
    }
    .reads_consts(f, sink);
}

struct ConstScan<'a> {
    program: &'a Program,
    resolution: &'a Resolution,
    typed: Option<&'a Types>,
    file: FileId,
    known: &'a HashSet<&'a str>,
    at: Span,
    visited: HashSet<String>,
    reported: HashSet<String>,
    defaults: HashSet<String>,
}

impl<'a> ConstScan<'a> {
    fn reads_consts(&mut self, f: &Function, sink: &mut Sink) {
        if !self.visited.insert(format!("fn:{}", f.name)) {
            return;
        }
        for req in &f.requires {
            walk::expression_with(req, &mut |e| {
                self.check_expr(e, &f.name, sink);
            });
        }
        walk::statements_with(&f.body.statements, &mut |e| {
            self.check_expr(e, &f.name, sink);
        });
    }

    fn reads_make(
        &mut self,
        owner: &str,
        body: &Block,
        sink: &mut Sink,
    ) {
        if !self.visited.insert(format!("make:{owner}")) {
            return;
        }
        walk::statements_with(&body.statements, &mut |e| {
            self.check_expr(e, owner, sink);
        });
    }

    fn reads_method(
        &mut self,
        owner: &str,
        method: &str,
        body: &Block,
        sink: &mut Sink,
    ) {
        let key = format!("method:{owner}.{method}");
        if !self.visited.insert(key) {
            return;
        }
        let label = format!("{owner}.{method}");
        walk::statements_with(&body.statements, &mut |e| {
            self.check_expr(e, &label, sink);
        });
    }

    fn method_owner(&self, at: Span) -> Option<&'a TypeDecl> {
        let typed = self.typed?;
        let mut ty = typed.get(&(at.file, at.start, at.end))?;
        while let Ty::Optional(inner)
        | Ty::Ptr(inner)
        | Ty::MutPtr(inner) = ty
        {
            ty = inner;
        }
        let owner = match ty.behind() {
            Ty::Data(n, _) | Ty::Cell(n) | Ty::Addr(n) => n,
            _ => return None,
        };
        self.program
            .types
            .iter()
            .find(|d| d.name == *owner && d.name_span.file == self.file)
    }

    fn check_expr(&mut self, e: &Expr, fn_name: &str, sink: &mut Sink) {
        match &e.kind {
            ExprKind::Name(n) => {
                let is_const = self
                    .resolution
                    .use_at(e.span)
                    .and_then(|id| self.resolution.binding(id))
                    .is_some_and(|b| {
                        b.kind == lang_tree::BindingKind::Constant
                    });
                let constant = self.program.consts.iter().any(|k| {
                    k.name == *n && k.name_span.file == self.file
                });
                if !is_const
                    || self.known.contains(n.as_str())
                    || !constant
                    || !self.reported.insert(n.clone())
                {
                    return;
                }
                let expected_msg =
                    format!("`{n}` is not a constant declared above");
                if sink.diagnostics().iter().any(|d| {
                    d.code == codes::E9007
                        && d.span() == Some(self.at)
                        && d.message == expected_msg
                }) {
                    return;
                }
                sink.push(
                    Diagnostic::error(
                        codes::E9007,
                        expected_msg,
                        self.at,
                    )
                    .with_note(format!(
                        "`{fn_name}` reads constant `{n}`, which is \
                         not declared above"
                    )),
                );
            }
            ExprKind::Call { callee, .. } => {
                if callee == "bytes"
                    || crate::is_pure_primitive(callee)
                {
                    return;
                }
                if let Some(g) = self.program.functions.iter().find(|g| {
                    &g.name == callee && g.name_span.file == self.file
                }) {
                    self.reads_consts(g, sink);
                    return;
                }
                if let Some(decl) = self.program.types.iter().find(|d| {
                    &d.name == callee && d.name_span.file == self.file
                }) {
                    if let Some(make) = &decl.make {
                        self.reads_make(&decl.name, &make.body, sink);
                    }
                }
            }
            ExprKind::MethodCall { base, name, .. } => {
                if let Some(decl) = self.method_owner(base.span) {
                    if let Some(method) =
                        decl.methods.iter().find(|m| &m.name == name)
                    {
                        self.reads_method(
                            &decl.name,
                            &method.name,
                            &method.body,
                            sink,
                        );
                    }
                }
            }
            ExprKind::StructLit { name, fields, .. } => {
                if !self.defaults.insert(name.clone()) {
                    return;
                }
                if let Some(decl) =
                    self.program.types.iter().find(|d| &d.name == name)
                {
                    for field in &decl.fields {
                        if !fields
                            .iter()
                            .any(|(n, _, _)| n == &field.name)
                        {
                            if let Some(value) = &field.default {
                                walk::expression_with(
                                    value,
                                    &mut |sub| {
                                        self.check_expr(
                                            sub, fn_name, sink,
                                        );
                                    },
                                );
                            }
                        }
                    }
                }
                self.defaults.remove(name);
            }
            _ => {}
        }
    }
}

fn later(form: &str, at: Span, sink: &mut Sink) {
    sink.push(
        Diagnostic::error(
            codes::E9003,
            format!("{form} is not computed before run"),
            at,
        )
        .with_note(
            "compute it at run time: in `main` or in a function that \
             `main` calls",
        ),
    );
}
