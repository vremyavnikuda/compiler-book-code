use std::collections::HashSet;

use lang_check::Ty;
use lang_diagnostics::{Diagnostic, Span, codes};
use lang_tree::{
    BinOp, BindingId, BindingKind, Expr, ExprKind, Param, Pattern,
    Program, Step, Stmt, StrPart,
};

use crate::walk;
use crate::{LintContext, LintWriter};

pub fn variables(ctx: &LintContext<'_>, writer: &mut LintWriter<'_>) {
    for binding in &ctx.resolution.bindings {
        let checked = matches!(
            binding.kind,
            BindingKind::Local
                | BindingKind::Parameter
                | BindingKind::Iteration
        );
        if !checked || binding.name.starts_with('_') {
            continue;
        }
        if ctx.resolution.uses_of(binding.id) > 0 {
            continue;
        }
        let said =
            format!("variable `{}` is never used", binding.name);
        writer.emit(
            Diagnostic::warning(codes::W1001, said, binding.span)
                .with_help(
                    "prefix the name with `_` if the binding is \
                     deliberate",
                ),
        );
    }
}

pub fn mutability(ctx: &LintContext<'_>, writer: &mut LintWriter<'_>) {
    let program = ctx.program;
    let mut writing: HashSet<&str> =
        HashSet::from(["push", "pop", "put", "mut_ref"]);
    for t in &program.types {
        for m in t.methods.iter().filter(|m| m.writes) {
            writing.insert(&m.name);
        }
    }
    let mut written: HashSet<BindingId> = HashSet::new();
    let mut declared: Vec<(Span, &str)> = Vec::new();
    walk::blocks(program, &mut |b| {
        for s in &b.statements {
            match s {
                Stmt::Let(l) if l.is_mut => {
                    declared.push((l.name_span, &l.name));
                }
                Stmt::Assign(a) if a.deref.is_none() => {
                    written.extend(ctx.resolution.use_at(a.name_span));
                }
                Stmt::Discard(e)
                    if ctx.resolution.is_reset(e.span) =>
                {
                    let at = root(e).span;
                    written.extend(ctx.resolution.use_at(at));
                }
                _ => {}
            }
        }
    });
    walk::expressions(program, &mut |e| {
        if let ExprKind::MethodCall { base, name, .. } = &e.kind
            && writing.contains(name.trim_end_matches('~'))
        {
            let root = root(base);
            written.extend(ctx.resolution.use_at(root.span));
        }
        if let ExprKind::Unary {
            op: lang_tree::UnOp::AddrMut,
            value,
        } = &e.kind
        {
            let r = root(value);
            written.extend(ctx.resolution.use_at(r.span));
        }
    });
    let mut params: Vec<&Param> = Vec::new();
    for f in &program.functions {
        params.extend(&f.params);
    }
    for t in &program.types {
        if let Some(m) = &t.make {
            params.extend(&m.params);
        }
        for m in &t.methods {
            params.extend(&m.params);
        }
    }
    for p in params.into_iter().filter(|p| p.is_mut) {
        declared.push((p.name_span, &p.name));
    }
    for (span, name) in declared {
        let Some(id) = ctx.resolution.declared_at(span, name) else {
            continue;
        };
        if written.contains(&id) || name.starts_with('_') {
            continue;
        }
        writer.emit(
            Diagnostic::warning(
                codes::W1004,
                format!(
                    "`{name}` is declared `mut` but never written"
                ),
                span,
            )
            .with_help("remove `mut`"),
        );
    }
}

fn root(e: &Expr) -> &Expr {
    match &e.kind {
        ExprKind::Member { base, .. }
        | ExprKind::Index { base, .. } => root(base),
        _ => e,
    }
}

fn base_span(a: &lang_tree::AssignStmt) -> Span {
    let rest = a.ends.split_last().map(|(_, rest)| rest);
    match rest.and_then(|rest| rest.last()) {
        Some(end) => a.name_span.to(*end),
        None => a.name_span,
    }
}

fn linked<'a>(
    e: &'a Expr,
    todo: &mut Vec<&'a str>,
    ctx: &LintContext<'_>,
) {
    if let ExprKind::Call { callee, .. } = &e.kind
        && ctx.resolution.local_call(callee, e.span).is_none()
    {
        todo.push(callee);
    } else if let ExprKind::Name(name) = &e.kind
        && ctx.resolution.function_name(name, e.span)
    {
        todo.push(name);
    } else if let ExprKind::SearchCall { head, .. } = &e.kind
        && let lang_tree::SearchHead::Arg(arg) = &**head
        && let ExprKind::Name(name) = &arg.kind
        && ctx.resolution.predicate_at(arg.span).is_some()
    {
        todo.push(name);
    }
}

fn starts_with_underscore(name: &str) -> bool {
    name.rsplit("::").next().is_some_and(|n| n.starts_with('_'))
}

pub fn items(ctx: &LintContext<'_>, writer: &mut LintWriter<'_>) {
    let program = ctx.program;
    for b in &ctx.resolution.bindings {
        if b.kind != BindingKind::Constant
            || starts_with_underscore(&b.name)
            || program
                .consts
                .iter()
                .any(|c| c.name == b.name && c.vis.is_public())
            || ctx.resolution.uses_of(b.id) > 0
        {
            continue;
        }
        writer.emit(Diagnostic::warning(
            codes::W1003,
            format!("constant `{}` is never used", b.name),
            b.span,
        ));
    }
    if !program.functions.iter().any(|f| f.name == "main") {
        return;
    }
    let mut todo: Vec<&str> = program
        .functions
        .iter()
        .filter(|f| f.name == "main" || f.vis.is_public())
        .map(|f| f.name.as_str())
        .collect();
    let mut roots = |e| linked(e, &mut todo, ctx);
    walk::beyond_functions(program, &mut roots);
    let mut reached: HashSet<&str> = HashSet::new();
    while let Some(name) = todo.pop() {
        if !reached.insert(name) {
            continue;
        }
        for f in program.functions.iter().filter(|f| f.name == name) {
            for req in &f.requires {
                walk::expression_with(req, &mut |e| {
                    linked(e, &mut todo, ctx);
                });
            }
            walk::statements_with(&f.body.statements, &mut |e| {
                linked(e, &mut todo, ctx);
            });
        }
    }
    for f in &program.functions {
        if reached.contains(f.name.as_str())
            || starts_with_underscore(&f.name)
        {
            continue;
        }
        writer.emit(
            Diagnostic::warning(
                codes::W1003,
                format!("function `{}` is never used", f.name),
                f.name_span,
            )
            .with_note(
                "it is not reachable from `main`, a test, a method \
                 or a `public` function",
            ),
        );
    }
    nested_functions(ctx, writer);
    types(ctx, writer);
}

fn nested_functions(ctx: &LintContext<'_>, writer: &mut LintWriter<'_>) {
    let mut found: Vec<&lang_tree::Function> = Vec::new();
    walk::blocks(ctx.program, &mut |b| {
        for s in &b.statements {
            if let Stmt::Fn(f) = s {
                found.push(f);
            }
        }
    });
    for f in found {
        if starts_with_underscore(&f.name) {
            continue;
        }
        let Some(id) = ctx.resolution.declared_at(f.name_span, &f.name)
        else {
            continue;
        };
        let used = ctx
            .resolution
            .uses_at(id)
            .into_iter()
            .any(|at| !inside(at, f.body.span));
        if used {
            continue;
        }
        writer.emit(
            Diagnostic::warning(
                codes::W1003,
                format!("nested function `{}` is never used", f.name),
                f.name_span,
            )
            .with_note("its own call does not count as a use")
            .with_help(
                "call it, take it as a value, or prefix the name \
                 with `_`",
            ),
        );
    }
}

pub fn types(ctx: &LintContext<'_>, writer: &mut LintWriter<'_>) {
    let program = ctx.program;
    if !program.functions.iter().any(|f| f.name == "main") {
        return;
    }
    let mut used_types: HashSet<String> = HashSet::new();
    let mut read_fields: HashSet<(&str, &str)> = HashSet::new();
    let mut unknown_type_fields: HashSet<&str> = HashSet::new();

    for f in &program.functions {
        for p in &f.params {
            p.ty.visit_names(&mut |w, _| {
                used_types.insert(w.to_string());
            });
        }
        if let Some(r) = &f.result {
            r.visit_names(&mut |w, _| {
                used_types.insert(w.to_string());
            });
        }
    }
    for c in &program.consts {
        c.ty.visit_names(&mut |w, _| {
            used_types.insert(w.to_string());
        });
    }
    for e in &program.enums {
        for v in &e.variants {
            for f in &v.fields {
                f.ty.visit_names(&mut |w, _| {
                    used_types.insert(w.to_string());
                });
            }
        }
    }
    for t in &program.types {
        let mut words_in_t = HashSet::new();
        for f in &t.fields {
            f.ty.visit_names(&mut |w, _| {
                words_in_t.insert(w);
            });
        }
        if let Some(m) = &t.make {
            for p in &m.params {
                p.ty.visit_names(&mut |w, _| {
                    words_in_t.insert(w);
                });
            }
        }
        for m in &t.methods {
            for p in &m.params {
                p.ty.visit_names(&mut |w, _| {
                    words_in_t.insert(w);
                });
            }
            if let Some(r) = &m.result {
                r.visit_names(&mut |w, _| {
                    words_in_t.insert(w);
                });
            }
        }
        for w in words_in_t {
            if w != t.name {
                used_types.insert(w.to_string());
            }
        }
    }

    walk::blocks(program, &mut |b| {
        for s in &b.statements {
            match s {
                Stmt::Let(l) => {
                    l.ty.visit_names(&mut |w, _| {
                        if !is_inside_own_type(b.span, w, program) {
                            used_types.insert(w.to_string());
                        }
                    });
                }
                Stmt::Assign(a) => {
                    if a.path.len() > 1 {
                        for step in &a.path[..a.path.len() - 1] {
                            if let Step::Field(name, _) = step {
                                unknown_type_fields
                                    .insert(name.as_str());
                            }
                        }
                    }
                    if a.op.is_some()
                        && let Some(Step::Field(name, _)) = a.path.last()
                    {
                        let base = base_span(a);
                        match ctx.facts.ty(base).map(unwrap_ty) {
                            Some(
                                Ty::Data(t, _)
                                | Ty::Cell(t)
                                | Ty::Addr(t),
                            ) => {
                                read_fields
                                    .insert((t.as_str(), name.as_str()));
                            }
                            _ => {
                                unknown_type_fields
                                    .insert(name.as_str());
                            }
                        }
                    }
                }
                _ => {}
            }
        }
    });

    let known_enums: HashSet<&str> =
        program.enums.iter().map(|e| e.name.as_str()).collect();
    let known_types_or_enums: HashSet<&str> = program
        .types
        .iter()
        .map(|t| t.name.as_str())
        .chain(known_enums.iter().copied())
        .collect();

    walk::expressions(program, &mut |e| {
        match &e.kind {
            ExprKind::StructLit { name, .. }
            | ExprKind::Create { name, .. } => {
                if !is_inside_own_type(e.span, name, program) {
                    used_types.insert(name.clone());
                }
            }
            ExprKind::Call { callee, .. } => {
                let bare = callee
                    .split_once("::")
                    .map(|(_, f)| f)
                    .unwrap_or(callee.as_str());
                if known_types_or_enums.contains(bare)
                    && !is_inside_own_type(e.span, bare, program)
                {
                    used_types.insert(bare.to_string());
                }
            }
            ExprKind::Member { base, name, .. }
            | ExprKind::Maybe { base, name, .. } => {
                let base_name = note_type_base(
                    base,
                    ctx,
                    program,
                    &mut used_types,
                );
                let is_enum = base_name.is_some_and(|n| {
                    known_enums.contains(n.as_str())
                });
                if !is_enum {
                    if let Some(ty) = ctx.facts.ty(base.span) {
                        let unwrapped = unwrap_ty(ty);
                        if let Ty::Data(t, _)
                        | Ty::Cell(t)
                        | Ty::Addr(t) = unwrapped
                        {
                            read_fields.insert((
                                t.as_str(),
                                name.as_str(),
                            ));
                        } else {
                            unknown_type_fields.insert(name.as_str());
                        }
                    } else {
                        unknown_type_fields.insert(name.as_str());
                    }
                }
            }
            ExprKind::VariantLit { base, .. } => {
                note_type_base(base, ctx, program, &mut used_types);
            }
            ExprKind::SearchCall { head, .. } => {
                match &**head {
                    lang_tree::SearchHead::Pattern { pattern, .. }
                    | lang_tree::SearchHead::Bind { pattern, .. } => {
                        mark_pattern_uses(
                            pattern,
                            ctx,
                            program,
                            &mut used_types,
                            &mut read_fields,
                        );
                    }
                    lang_tree::SearchHead::Arg(_) => {}
                }
            }
            ExprKind::Match(m) => {
                for arm in &m.arms {
                    mark_pattern_uses(
                        &arm.pattern,
                        ctx,
                        program,
                        &mut used_types,
                        &mut read_fields,
                    );
                }
            }
            ExprKind::Str(parts) => {
                for part in parts {
                    if let StrPart::Expr(sub_e) = part {
                        if let Some(ty) = ctx.facts.ty(sub_e.span) {
                            mark_ty_fields(
                                ty,
                                program,
                                &mut read_fields,
                                &mut HashSet::new(),
                            );
                        }
                    }
                }
            }
            _ => {}
        }
        if let ExprKind::Call { callee, args, .. } = &e.kind {
            if callee == "print" {
                for arg in args {
                    if let Some(ty) = ctx.facts.ty(arg.span) {
                        mark_ty_fields(
                            ty,
                            program,
                            &mut read_fields,
                            &mut HashSet::new(),
                        );
                    }
                }
            }
        }
        if let ExprKind::Binary { op, left, right } = &e.kind {
            if matches!(op, BinOp::Eq | BinOp::Ne) {
                let l_ty = ctx.facts.ty(left.span);
                let r_ty = ctx.facts.ty(right.span);
                if let (Some(t1), Some(t2)) = (l_ty, r_ty) {
                    if t1 == t2 {
                        mark_ty_fields(
                            t1,
                            program,
                            &mut read_fields,
                            &mut HashSet::new(),
                        );
                    }
                }
            }
        }
        if let Some(ty) = ctx.facts.ty(e.span) {
            if let Ty::Map(key, _) = unwrap_ty(ty) {
                mark_ty_fields(
                    key,
                    program,
                    &mut read_fields,
                    &mut HashSet::new(),
                );
            }
        }
    });

    for t in &program.types {
        if !starts_with_underscore(&t.name)
            && !t.vis.is_public()
            && !used_types.contains(&t.name)
        {
            writer.emit(
                Diagnostic::warning(
                    codes::W1003,
                    format!("type `{}` is never used", t.name),
                    t.name_span,
                )
                .with_note(
                    "it is named nowhere outside its own declaration",
                ),
            );
        }
    }
    for e in &program.enums {
        if !starts_with_underscore(&e.name)
            && !e.vis.is_public()
            && !used_types.contains(&e.name)
        {
            writer.emit(
                Diagnostic::warning(
                    codes::W1003,
                    format!("enum `{}` is never used", e.name),
                    e.name_span,
                )
                .with_note(
                    "it is named nowhere outside its own declaration",
                ),
            );
        }
    }

    for t in &program.types {
        if !t.vis.is_public() && !used_types.contains(&t.name) {
            continue;
        }
        for f in &t.fields {
            if f.name.starts_with('_')
                || t.vis.is_public() && f.vis.is_public()
                || read_fields
                    .contains(&(t.name.as_str(), f.name.as_str()))
                || unknown_type_fields.contains(f.name.as_str())
            {
                continue;
            }
            writer.emit(
                Diagnostic::warning(
                    codes::W1003,
                    format!(
                        "field `{}` of `{}` is never read",
                        f.name, t.name
                    ),
                    f.name_span,
                )
                .with_note(
                    "it is written but never read, shown or compared",
                ),
            );
        }
    }
}

fn unwrap_ty(mut ty: &Ty) -> &Ty {
    while let Ty::Optional(inner)
    | Ty::Ref(inner)
    | Ty::MutRef(inner) = ty
    {
        ty = inner;
    }
    ty
}

fn inside(inner: Span, outer: Span) -> bool {
    inner.file == outer.file
        && inner.start >= outer.start
        && inner.end <= outer.end
}

fn is_inside_own_type(
    span: Span,
    type_name: &str,
    program: &Program,
) -> bool {
    let Some(t) = program.types.iter().find(|t| t.name == type_name)
    else {
        return false;
    };
    if let Some(m) = &t.make {
        if inside(span, m.body.span) {
            return true;
        }
    }
    for m in &t.methods {
        if inside(span, m.body.span) {
            return true;
        }
    }
    for f in &t.fields {
        if let Some(d) = &f.default {
            if inside(span, d.span) {
                return true;
            }
        }
    }
    false
}

fn note_type_base(
    base: &Expr,
    ctx: &LintContext<'_>,
    program: &Program,
    used_types: &mut HashSet<String>,
) -> Option<String> {
    if let ExprKind::Name(n) = &base.kind {
        if ctx.resolution.use_at(base.span).is_none() {
            if !is_inside_own_type(base.span, n, program) {
                used_types.insert(n.clone());
            }
            return Some(n.clone());
        }
    }
    None
}

fn mark_ty_fields<'a>(
    ty: &Ty,
    program: &'a Program,
    read_fields: &mut HashSet<(&'a str, &'a str)>,
    visited: &mut HashSet<&'a str>,
) {
    match ty {
        Ty::Data(name, args) => {
            mark_all_fields(
                name.as_str(),
                program,
                read_fields,
                visited,
            );
            for arg in args {
                mark_ty_fields(arg, program, read_fields, visited);
            }
        }
        Ty::Enum(name) => {
            mark_all_fields(
                name.as_str(),
                program,
                read_fields,
                visited,
            );
        }
        Ty::List(elem)
        | Ty::Optional(elem)
        | Ty::Span(elem)
        | Ty::MutSpan(elem)
        | Ty::Ref(elem)
        | Ty::MutRef(elem) => {
            mark_ty_fields(elem, program, read_fields, visited);
        }
        Ty::Map(k, v) => {
            mark_ty_fields(k, program, read_fields, visited);
            mark_ty_fields(v, program, read_fields, visited);
        }
        _ => {}
    }
}

fn mark_all_fields<'a>(
    type_name: &str,
    program: &'a Program,
    read_fields: &mut HashSet<(&'a str, &'a str)>,
    visited: &mut HashSet<&'a str>,
) {
    let type_decl =
        program.types.iter().find(|t| t.name == type_name);
    if let Some(t) = type_decl {
        if !visited.insert(t.name.as_str()) {
            return;
        }
        for f in &t.fields {
            read_fields.insert((t.name.as_str(), f.name.as_str()));
            f.ty.visit_names(&mut |w, _| {
                mark_all_fields(w, program, read_fields, visited);
            });
        }
    }
    let enum_decl =
        program.enums.iter().find(|e| e.name == type_name);
    if let Some(e) = enum_decl {
        if !visited.insert(e.name.as_str()) {
            return;
        }
        for v in &e.variants {
            for f in &v.fields {
                f.ty.visit_names(&mut |w, _| {
                    mark_all_fields(w, program, read_fields, visited);
                });
            }
        }
    }
}

pub fn imports(ctx: &LintContext<'_>, writer: &mut LintWriter<'_>) {
    let program = ctx.program;
    for u in &program.uses {
        let wanted = format!("{}.lang", u.path.join("/"));
        let Some(module) = ctx.files.iter().find(|f| {
            f.name == wanted || f.name.ends_with(&format!("/{wanted}"))
        }) else {
            continue;
        };
        let here = |at: Span| at.file == module.id;
        let mut names: Vec<&str> = Vec::new();
        names.extend(
            program
                .functions
                .iter()
                .filter(|f| here(f.name_span))
                .map(|f| f.name.as_str()),
        );
        names.extend(
            program
                .types
                .iter()
                .filter(|t| here(t.name_span))
                .map(|t| t.name.as_str()),
        );
        names.extend(
            program
                .enums
                .iter()
                .filter(|e| here(e.name_span))
                .map(|e| e.name.as_str()),
        );
        names.extend(
            program
                .consts
                .iter()
                .filter(|c| here(c.name_span))
                .map(|c| c.name.as_str()),
        );
        if names.is_empty() {
            continue;
        }
        let taken =
            ctx.files.iter().filter(|f| f.id != module.id).any(|f| {
                names.iter().any(|name| {
                    let bare =
                        name.rsplit("::").next().unwrap_or(name);
                    has_word(&f.src, bare)
                })
            });
        if taken {
            continue;
        }
        writer.emit(
            Diagnostic::warning(
                codes::W1002,
                format!(
                    "module `{}` is used for nothing",
                    u.path.join("::")
                ),
                u.span,
            )
            .with_note("no name it declares is named in another file")
            .with_help("remove the `use`"),
        );
    }
}

fn has_word(text: &str, name: &str) -> bool {
    let part = |c: char| c.is_alphanumeric() || c == '_';
    text.match_indices(name).any(|(at, _)| {
        let before = text[..at].chars().next_back();
        let after = text[at + name.len()..].chars().next();
        !before.is_some_and(part) && !after.is_some_and(part)
    })
}

fn mark_pattern_uses<'a>(
    pattern: &'a Pattern,
    ctx: &LintContext<'_>,
    program: &'a Program,
    used_types: &mut HashSet<String>,
    read_fields: &mut HashSet<(&'a str, &'a str)>,
) {
    match pattern {
        Pattern::VariantWith { base, args, .. } => {
            note_type_base(base, ctx, program, used_types);
            for a in args {
                mark_pattern_uses(a, ctx, program, used_types, read_fields);
            }
        }
        Pattern::Record {
            name, fields, ..
        } => {
            used_types.insert(name.clone());
            for f in fields {
                read_fields.insert((name.as_str(), f.name.as_str()));
                mark_pattern_uses(
                    &f.pattern,
                    ctx,
                    program,
                    used_types,
                    read_fields,
                );
            }
        }
        Pattern::Literal(lit) => {
            if let ExprKind::Member { base, .. } = &lit.kind {
                note_type_base(base, ctx, program, used_types);
            }
        }
        Pattern::Typed { ty, .. } => {
            ty.visit_names(&mut |w, _| {
                used_types.insert(w.to_string());
            });
        }
        Pattern::Range { .. }
        | Pattern::Bind { .. }
        | Pattern::Wildcard
        | Pattern::Absent(_) => {}
    }
}

#[cfg(test)]
mod tests {
    use lang_diagnostics::{SourceFile, codes};
    use lang_lexer::Lexer;

    fn unused(src: &str) -> Vec<String> {
        let file = SourceFile::new(0, "проба", src);
        let mut sink = lang_diagnostics::Sink::new();
        let tokens = Lexer::new(&file, &mut sink).tokenize();
        let program = lang_parser::parse(tokens, &mut sink);
        let checked = lang_check::check_artifact(&program, &mut sink);
        let mut out = lang_diagnostics::Sink::new();
        crate::run(
            &program,
            &checked.resolution,
            &checked,
            &[file],
            &crate::Settings::default(),
            &mut out,
        );
        out.diagnostics()
            .iter()
            .filter(|d| d.code == codes::W1003)
            .map(|d| d.message.clone())
            .collect()
    }

    #[test]
    fn a_self_recursive_nested_function_is_unused() {
        let said = unused(
            "main() {
                spin() as int { return spin(); }
                print(1);
             }",
        );
        assert!(
            said.iter().any(|m| m
                == "nested function `spin` is never used"),
            "{said:?}"
        );
    }

    #[test]
    fn a_nested_function_taken_as_a_value_is_used() {
        let said = unused(
            "main() {
                inc(x as int) as int { x + 1 }
                f as (int) as int = inc;
                print(\"{f(1)}\");
             }",
        );
        assert!(said.is_empty(), "{said:?}");
    }
}
