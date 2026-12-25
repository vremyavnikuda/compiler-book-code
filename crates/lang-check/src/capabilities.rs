use std::collections::HashMap;

use lang_diagnostics::{codes, Diagnostic, Sink, Span};
use lang_tree::{
    Block, Capability, Caps, Expr, ExprKind, GenericParam,
    GenericParamKind, Pattern, Stmt, StrPart, TypeExpr, TypeKind,
};

use crate::{
    bind_of, carried, holds_cell, holds_ptr, holds_ref, moves_whole,
    reaches_with_growth, resolve_in, substituted, type_complexity, Carries,
    Tables, Ty, Types,
};

pub(crate) fn caps_of(
    params: &[GenericParam],
) -> HashMap<String, Caps> {
    let mut out = HashMap::new();
    for p in params {
        let GenericParamKind::Type { bounds } = &p.kind else {
            continue;
        };
        let caps = bounds
            .iter()
            .fold(Caps::NONE, |acc, b| acc.with(b.capability));
        if caps != Caps::NONE {
            out.insert(p.name.clone(), caps);
        }
    }
    out
}

pub(crate) fn has_capability(
    ty: &Ty,
    capability: Capability,
    env: &dyn Fn(&str) -> Caps,
    tables: &Tables,
) -> bool {
    match capability {
        Capability::Ordered => match ty {
            Ty::Var(name) => env(name).has(Capability::Ordered),
            other => other.is_ordered(),
        },
        Capability::Equatable => {
            equatable(ty, env, tables, &mut Vec::new())
        }
        Capability::Copyable => {
            copyable(ty, env, tables, &mut Vec::new())
        }
        Capability::Printable => {
            printable(ty, env, tables, &mut Vec::new())
        }
    }
}

pub(crate) fn check_bound(
    name: &str,
    caps: Caps,
    ty: &Ty,
    env: &dyn Fn(&str) -> Caps,
    at: Span,
    tables: &Tables,
    sink: &mut Sink,
) {
    let mut ordered_failed = false;
    for capability in [
        Capability::Ordered,
        Capability::Equatable,
        Capability::Copyable,
        Capability::Printable,
    ] {
        if !caps.has(capability)
            || (capability == Capability::Equatable && ordered_failed)
            || has_capability(ty, capability, env, tables)
        {
            continue;
        }
        if capability == Capability::Ordered {
            ordered_failed = true;
        }
        let word = capability.word();
        let hint = format!("declare the parameter as `<{name}: \
                            {word}>`");
        let said = match capability {
            Capability::Ordered => Diagnostic::error(
                codes::E4019,
                format!(
                    "`{}` is not ordered, and `{name}` is declared \
                     `{word}`",
                    ty.name()
                ),
                at,
            )
            .with_note(hint)
            .with_note("order compares numbers, chars and strings"),
            Capability::Equatable => {
                let says = if holds_fn(ty, tables) {
                    "function values cannot be compared".to_string()
                } else {
                    format!(
                        "`{}` cannot be compared, and `{name}` is \
                         declared `{word}`",
                        ty.name()
                    )
                };
                Diagnostic::error(codes::E4019, says, at)
                    .with_note(hint)
                    .with_note(
                        "equality needs a machine comparison for every \
                         part",
                    )
            }
            Capability::Copyable => Diagnostic::error(
                codes::E5016,
                format!(
                    "`{}` is not copied in one word, and `{name}` is \
                     declared `{word}`",
                    ty.name()
                ),
                at,
            )
            .with_note(hint),
            Capability::Printable => Diagnostic::error(
                codes::E4006,
                format!(
                    "`{}` has no printed form, and `{name}` is \
                     declared `{word}`",
                    ty.name()
                ),
                at,
            )
            .with_note(hint),
        };
        sink.push(said);
    }
}

pub(crate) fn missing(
    ty: &Ty,
    capability: Capability,
    env: &dyn Fn(&str) -> Caps,
    tables: &Tables,
) -> Option<String> {
    missing_in(ty, capability, env, tables, &mut Vec::new())
}

fn missing_in(
    ty: &Ty,
    capability: Capability,
    env: &dyn Fn(&str) -> Caps,
    tables: &Tables,
    seen: &mut Vec<Ty>,
) -> Option<String> {
    match ty {
        Ty::Var(name) => {
            (!env(name).has(capability)).then(|| name.clone())
        }
        Ty::Optional(inner) => {
            if matches!(capability, Capability::Printable) {
                return None;
            }
            missing_in(inner, capability, env, tables, seen)
        }
        Ty::List(inner) => match capability {
            Capability::Equatable | Capability::Printable => {
                missing_in(inner, capability, env, tables, seen)
            }
            _ => None,
        },
        Ty::Span(_) | Ty::MutSpan(_) => None,
        Ty::Map(key, value) => missing_in(key, capability, env, tables, seen)
            .or_else(|| {
                missing_in(value, capability, env, tables, seen)
            }),
        Ty::Ref(inner) | Ty::MutRef(inner) => {
            if matches!(capability, Capability::Printable) {
                missing_in(inner, capability, env, tables, seen)
            } else {
                None
            }
        }
        Ty::Enum(name) => {
            let mut found = None;
            enum_parts(name, tables, seen, true, &mut |field, seen| {
                found = missing_in(field, capability, env, tables, seen);
                found.is_none()
            });
            found
        }
        Ty::Data(name, args) => {
            if matches!(capability, Capability::Ordered)
                || seen.contains(ty)
                || grows(ty, seen, tables)
            {
                return None;
            }
            seen.push(ty.clone());
            let mut found = None;
            data_fields(name, args, tables, |field| {
                found = missing_in(field, capability, env, tables, seen);
                found.is_none()
            });
            seen.pop();
            found
        }
        _ => None,
    }
}

fn equatable(
    ty: &Ty,
    env: &dyn Fn(&str) -> Caps,
    tables: &Tables,
    seen: &mut Vec<Ty>,
) -> bool {
    match ty {
        Ty::Bool
        | Ty::Int(_)
        | Ty::Float(_)
        | Ty::Decimal
        | Ty::Char
        | Ty::Str
        | Ty::Range(_)
        | Ty::Addr(_)
        | Ty::Resource => true,
        Ty::Var(name) => env(name).has(Capability::Equatable),
        Ty::Optional(inner) | Ty::List(inner) => {
            equatable(inner, env, tables, seen)
        }
        Ty::Map(key, value) => {
            equatable(key, env, tables, seen)
                && equatable(value, env, tables, seen)
        }
        Ty::Span(_) | Ty::MutSpan(_) => true,
        Ty::Enum(name) => enum_parts(
            name,
            tables,
            seen,
            true,
            &mut |field, seen| equatable(field, env, tables, seen),
        ),
        Ty::Data(name, args) => {
            if tables.types.get(name).is_none() {
                return false;
            }
            if seen.contains(ty) {
                return true;
            }
            if grows(ty, seen, tables) {
                return false;
            }
            seen.push(ty.clone());
            let all = data_fields(name, args, tables, |field| {
                equatable(field, env, tables, seen)
            })
            .unwrap_or(false);
            seen.pop();
            all
        }
        _ => false,
    }
}

pub(crate) fn grows_in(ty: &Ty, tables: &Tables) -> bool {
    grows_walk(ty, tables, &mut Vec::new())
}

fn grows_walk(ty: &Ty, tables: &Tables, seen: &mut Vec<Ty>) -> bool {
    match ty {
        Ty::Optional(inner) | Ty::List(inner) => {
            grows_walk(inner, tables, seen)
        }
        Ty::Map(k, v) => {
            grows_walk(k, tables, seen) || grows_walk(v, tables, seen)
        }
        Ty::Enum(name) => !enum_parts(
            name,
            tables,
            seen,
            true,
            &mut |field, seen| !grows_walk(field, tables, seen),
        ),
        Ty::Data(name, args) => {
            if seen.contains(ty) {
                return false;
            }
            if grows(ty, seen, tables) {
                return true;
            }
            let Some(info) = tables.types.get(name) else {
                return false;
            };
            seen.push(ty.clone());
            let bound = bind_of(&info.generics, args);
            let bad = info.fields.iter().any(|(_, field, _)| {
                grows_walk(&substituted(field, &bound), tables, seen)
            });
            seen.pop();
            bad
        }
        _ => false,
    }
}

fn is_recursive_type(target: &str, tables: &Tables) -> bool {
    let mut todo = vec![target];
    let mut visited = Vec::new();
    let mut visited_enums = Vec::new();
    while let Some(name) = todo.pop() {
        let Some(info) = tables.types.get(name) else {
            continue;
        };
        for (_, field, _) in &info.fields {
            if collect_data_names(
                field,
                target,
                tables,
                &mut visited,
                &mut visited_enums,
                &mut todo,
            ) {
                return true;
            }
        }
    }
    false
}

fn collect_data_names<'a>(
    ty: &'a Ty,
    target: &str,
    tables: &'a Tables,
    visited: &mut Vec<&'a str>,
    visited_enums: &mut Vec<&'a str>,
    todo: &mut Vec<&'a str>,
) -> bool {
    match ty {
        Ty::Data(name, args) => {
            if name == target {
                return true;
            }
            if !visited.contains(&name.as_str()) {
                visited.push(name.as_str());
                todo.push(name.as_str());
            }
            args.iter().any(|a| {
                collect_data_names(
                    a,
                    target,
                    tables,
                    visited,
                    visited_enums,
                    todo,
                )
            })
        }
        Ty::Optional(t) | Ty::List(t) => collect_data_names(
            t,
            target,
            tables,
            visited,
            visited_enums,
            todo,
        ),
        Ty::Map(k, v) => {
            collect_data_names(
                k,
                target,
                tables,
                visited,
                visited_enums,
                todo,
            ) || collect_data_names(
                v,
                target,
                tables,
                visited,
                visited_enums,
                todo,
            )
        }
        Ty::Enum(name) => {
            if visited_enums.contains(&name.as_str()) {
                return false;
            }
            visited_enums.push(name.as_str());
            let head = format!("{name}.");
            for (variant, fields) in tables.payloads {
                if !variant.starts_with(&head) {
                    continue;
                }
                for (_, field) in fields {
                    if collect_data_names(
                        field,
                        target,
                        tables,
                        visited,
                        visited_enums,
                        todo,
                    ) {
                        return true;
                    }
                }
            }
            false
        }
        _ => false,
    }
}

fn grows(ty: &Ty, seen: &[Ty], tables: &Tables) -> bool {
    let Ty::Data(name, _) = ty else {
        return false;
    };
    if !is_recursive_type(name, tables) {
        return false;
    }
    let size = type_complexity(ty);
    seen.iter()
        .filter(|prev| {
            matches!(prev, Ty::Data(n, _) if n == name)
                && size > type_complexity(prev)
        })
        .count()
        >= 2
}

fn copyable(
    ty: &Ty,
    env: &dyn Fn(&str) -> Caps,
    tables: &Tables,
    seen: &mut Vec<Ty>,
) -> bool {
    match ty {
        Ty::Bool
        | Ty::Int(_)
        | Ty::Float(_)
        | Ty::Decimal
        | Ty::Char
        | Ty::Range(_)
        | Ty::Addr(_)
        | Ty::Resource => true,
        Ty::Var(name) => env(name).has(Capability::Copyable),
        Ty::Fn(sig) => sig.has("no_capture"),
        Ty::Optional(inner) => copyable(inner, env, tables, seen),
        Ty::Enum(name) => enum_parts(
            name,
            tables,
            seen,
            false,
            &mut |field, seen| copyable(field, env, tables, seen),
        ),
        Ty::Data(name, args) => {
            let Some(info) = tables.types.get(name) else {
                return false;
            };
            if info.kind != TypeKind::Struct
                || seen.contains(ty)
                || grows(ty, seen, tables)
            {
                return false;
            }
            seen.push(ty.clone());
            let all = data_fields(name, args, tables, |field| {
                copyable(field, env, tables, seen)
            })
            .unwrap_or(false);
            seen.pop();
            all
        }
        _ => false,
    }
}

fn printable(
    ty: &Ty,
    env: &dyn Fn(&str) -> Caps,
    tables: &Tables,
    seen: &mut Vec<Ty>,
) -> bool {
    match ty {
        Ty::Bool
        | Ty::Int(_)
        | Ty::Float(_)
        | Ty::Decimal
        | Ty::Char
        | Ty::Str
        | Ty::Range(_)
        | Ty::Addr(_)
        | Ty::Resource
        | Ty::Fn(_)
        | Ty::Cause => true,
        Ty::Var(name) => env(name).has(Capability::Printable),
        Ty::List(inner) => printable(inner, env, tables, seen),
        Ty::Map(key, value) => {
            printable(key, env, tables, seen)
                && printable(value, env, tables, seen)
        }
        Ty::Ref(inner) => printable(inner, env, tables, seen),
        Ty::MutRef(inner) => {
            matches!(
                &**inner,
                Ty::Data(..) | Ty::Enum(_) | Ty::List(_) | Ty::Map(_, _)
            ) && printable(inner, env, tables, seen)
        }
        Ty::Enum(name) => enum_parts(
            name,
            tables,
            seen,
            true,
            &mut |field, seen| printable(field, env, tables, seen),
        ),
        Ty::Data(name, args) => {
            if tables.types.get(name).is_none() {
                return false;
            }
            if seen.contains(ty) {
                return true;
            }
            if grows(ty, seen, tables) {
                return false;
            }
            seen.push(ty.clone());
            let all = data_fields(name, args, tables, |field| {
                printable(field, env, tables, seen)
            })
            .unwrap_or(false);
            seen.pop();
            all
        }
        _ => false,
    }
}

fn enum_parts(
    name: &str,
    tables: &Tables,
    seen: &mut Vec<Ty>,
    closed: bool,
    field: &mut dyn FnMut(&Ty, &mut Vec<Ty>) -> bool,
) -> bool {
    let whole = Ty::Enum(name.to_string());
    if seen.contains(&whole) {
        return closed;
    }
    seen.push(whole);
    let head = format!("{name}.");
    let mut all = true;
    for (variant, fields) in tables.payloads {
        if !variant.starts_with(&head) {
            continue;
        }
        for (_, ty) in fields {
            if !field(ty, seen) {
                all = false;
                break;
            }
        }
        if !all {
            break;
        }
    }
    seen.pop();
    all
}

fn data_fields(
    name: &str,
    args: &[Ty],
    tables: &Tables,
    mut field: impl FnMut(&Ty) -> bool,
) -> Option<bool> {
    let info = tables.types.get(name)?;
    let bound = bind_of(&info.generics, args);
    Some(
        info.fields
            .iter()
            .all(|(_, ty, _)| field(&substituted(ty, &bound))),
    )
}

pub(crate) fn holds_fn(ty: &Ty, tables: &Tables) -> bool {
    fn visit(ty: &Ty, tables: &Tables, seen: &mut Vec<Ty>) -> bool {
        match ty {
            Ty::Fn(_) => true,
            Ty::Span(_) | Ty::MutSpan(_) => false,
            Ty::Optional(t)
            | Ty::List(t)
            | Ty::Ref(t)
            | Ty::MutRef(t)
            | Ty::Ptr(t)
            | Ty::MutPtr(t) => visit(t, tables, seen),
            Ty::Map(k, v) => {
                visit(k, tables, seen) || visit(v, tables, seen)
            }
            Ty::Data(name, args) => {
                if seen.contains(ty) {
                    return false;
                }
                if seen.iter().any(|prev| {
                    matches!(prev, Ty::Data(n, _) if n == name)
                        && type_complexity(ty) >= type_complexity(prev)
                }) {
                    return args.iter().any(|arg| visit(arg, tables, seen));
                }
                seen.push(ty.clone());
                let found = data_fields(name, args, tables, |field| {
                    !visit(field, tables, seen)
                })
                .is_some_and(|all| !all);
                seen.pop();
                found
            }
            Ty::Enum(name) => !enum_parts(
                name,
                tables,
                seen,
                true,
                &mut |field, seen| !visit(field, tables, seen),
            ),
            _ => false,
        }
    }
    visit(ty, tables, &mut Vec::new())
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum RefIssue {
    Function,
    Kept,
    Pointer,
    CellOwner,
    Copied,
}

impl RefIssue {
    pub(crate) fn diagnostic(self, ty: &Ty, span: Span) -> Diagnostic {
        let inner = behind(ty);
        match self {
            RefIssue::Function => Diagnostic::error(
                codes::E5019,
                "a reference to a function value is not allowed",
                span,
            ),
            RefIssue::Kept => Diagnostic::error(
                codes::E5018,
                format!(
                    "a reference does not leave its block: `{}` \
                     would keep it",
                    ty.name()
                ),
                span,
            ),
            RefIssue::Pointer => Diagnostic::error(
                codes::E5018,
                format!(
                    "`{}`: a reference to a pointer is not allowed",
                    ty.name()
                ),
                span,
            ),
            RefIssue::CellOwner => Diagnostic::error(
                codes::E5019,
                format!(
                    "`{}`: a reference to cell owner `{}` is not \
                     allowed",
                    ty.name(),
                    inner.name()
                ),
                span,
            )
            .with_note("take a copyable address with `&c` \
                        (`Addr<C>`)"),
            RefIssue::Copied => Diagnostic::error(
                codes::E5019,
                format!(
                    "`{}`: `{}` is copied by reading, a reference to \
                     it is not needed",
                    ty.name(),
                    inner.name()
                ),
                span,
            )
            .with_note(
                "a reference is made to a value that is given away \
                 whole: a record, a list, a map",
            ),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) enum PtrIssue {
    Function,
    Reference,
    Nested,
    CellOwner,
    Forbidden,
}

impl PtrIssue {
    pub(crate) fn diagnostic(self, ty: &Ty, span: Span) -> Diagnostic {
        let inner = behind(ty);
        match self {
            PtrIssue::Function => Diagnostic::error(
                codes::E5019,
                "a pointer to a function value is not allowed",
                span,
            ),
            PtrIssue::Reference => Diagnostic::error(
                codes::E5018,
                format!(
                    "`{}`: a pointer to a reference is not allowed",
                    ty.name()
                ),
                span,
            ),
            PtrIssue::Nested => Diagnostic::error(
                codes::E5018,
                format!(
                    "`{}`: nested pointers are not supported in this \
                     version",
                    ty.name()
                ),
                span,
            ),
            PtrIssue::CellOwner => Diagnostic::error(
                codes::E5019,
                format!(
                    "`{}`: a pointer to cell owner `{}` is not \
                     allowed",
                    ty.name(),
                    inner.name()
                ),
                span,
            )
            .with_note("take a copyable address with `&c` \
                        (`Addr<C>`)"),
            PtrIssue::Forbidden => Diagnostic::error(
                codes::E5019,
                format!(
                    "`{}`: a pointer to `{}` is not allowed in this \
                     version",
                    ty.name(),
                    inner.name()
                ),
                span,
            ),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(crate) enum ArenaIssue {
    Closure,
    Heap,
    View,
    Unknown(String),
}

impl ArenaIssue {
    pub(crate) fn diagnostic(
        self,
        ty: &Ty,
        span: Span,
    ) -> Diagnostic {
        match self {
            ArenaIssue::Closure => Diagnostic::error(
                codes::E5010,
                "an arena value holds a function that may capture",
                span,
            )
            .with_note("store a function with `(no_capture)`"),
            ArenaIssue::Heap => Diagnostic::error(
                codes::E5010,
                format!(
                    "an arena value holds heap memory: `{}` would \
                     leak",
                    ty.name()
                ),
                span,
            )
            .with_note(
                "the arena frees its own block and its strings; \
                 store a flat value, `string` or `~string`",
            ),
            ArenaIssue::View => Diagnostic::error(
                codes::E5010,
                format!(
                    "an arena value holds a view: `{}` does not \
                     outlive the arena",
                    ty.name()
                ),
                span,
            )
            .with_note(
                "a view lives no longer than the arena it looks into",
            ),
            ArenaIssue::Unknown(what) => Diagnostic::error(
                codes::E5010,
                format!(
                    "the checker does not know type `{what}`, and it \
                     decides what the arena would free"
                ),
                span,
            )
            .with_note("declare the type or write the record without \
                        it"),
        }
    }
}

fn unwrap_optional(mut ty: &Ty) -> &Ty {
    while let Ty::Optional(inner) = ty {
        ty = inner.as_ref();
    }
    ty
}

pub(crate) fn ref_issue(ty: &Ty, tables: &Tables) -> Option<RefIssue> {
    let inner = match ty {
        Ty::Ref(inner) | Ty::MutRef(inner) => inner.as_ref(),
        _ => return None,
    };
    if matches!(unwrap_optional(inner), Ty::Fn(_)) {
        return Some(RefIssue::Function);
    }
    if holds_ref(inner) {
        return Some(RefIssue::Kept);
    }
    if holds_ptr(inner) {
        return Some(RefIssue::Pointer);
    }
    if holds_cell(inner) {
        return Some(RefIssue::CellOwner);
    }
    if !moves_whole(inner, tables.types, tables.payloads) {
        return Some(RefIssue::Copied);
    }
    None
}

pub(crate) fn ptr_issue(ty: &Ty) -> Option<PtrIssue> {
    let inner = match ty {
        Ty::Ptr(inner) | Ty::MutPtr(inner) => inner.as_ref(),
        _ => return None,
    };
    if matches!(unwrap_optional(inner), Ty::Fn(_)) {
        return Some(PtrIssue::Function);
    }
    if holds_ref(inner) {
        return Some(PtrIssue::Reference);
    }
    if holds_ptr(inner) {
        return Some(PtrIssue::Nested);
    }
    if holds_cell(inner) {
        return Some(PtrIssue::CellOwner);
    }
    if matches!(
        inner,
        Ty::Addr(_)
            | Ty::Span(_)
            | Ty::MutSpan(_)
            | Ty::Arena
            | Ty::Range(_)
            | Ty::Unit
            | Ty::Cause
            | Ty::Resource
    ) {
        return Some(PtrIssue::Forbidden);
    }
    None
}

pub(crate) fn arena_issue(
    ty: &Ty,
    tables: &Tables,
) -> Option<ArenaIssue> {
    if matches!(ty, Ty::Str) {
        return None;
    }
    if let Ty::Optional(inner) = ty
        && **inner == Ty::Str
    {
        return None;
    }
    match carried(ty, tables) {
        Carries::Nothing => None,
        Carries::View => Some(ArenaIssue::View),
        Carries::Unknown(what) => Some(ArenaIssue::Unknown(what)),
        Carries::Owned => Some(if has_capture(ty, tables) {
            ArenaIssue::Closure
        } else {
            ArenaIssue::Heap
        }),
    }
}

fn has_capture(ty: &Ty, tables: &Tables) -> bool {
    reaches_with_growth(
        ty,
        tables.types,
        tables.payloads,
        false,
        &|t| matches!(t, Ty::Fn(sig) if !sig.has("no_capture")),
    )
}

fn behind(ty: &Ty) -> &Ty {
    match ty {
        Ty::Ref(inner) | Ty::MutRef(inner) => inner,
        Ty::Ptr(inner) | Ty::MutPtr(inner) => inner,
        other => other,
    }
}

pub(crate) fn written_here<'a>(
    statements: &'a [Stmt],
    out: &mut Vec<(&'a TypeExpr, Span)>,
) {
    for s in statements {
        statement(s, out);
    }
}

fn statement<'a>(s: &'a Stmt, out: &mut Vec<(&'a TypeExpr, Span)>) {
    match s {
        Stmt::Let(l) => {
            out.push((&l.ty, l.ty.span));
            written_expr(&l.value, out);
        }
        Stmt::Fn(f) => {
            for p in &f.params {
                out.push((&p.ty, p.ty.span));
            }
            written_here(&f.body.statements, out);
        }
        Stmt::Expr(e)
        | Stmt::Discard(e)
        | Stmt::Drain(e)
        | Stmt::Emit(e)
        | Stmt::Post(e)
        | Stmt::Assert(e)
        | Stmt::Invariant(e) => written_expr(e, out),
        Stmt::If(i) => {
            written_expr(&i.cond, out);
            written_here(&i.then_block.statements, out);
            if let Some(b) = &i.else_block {
                written_here(&b.statements, out);
            }
        }
        Stmt::While(w) => {
            written_expr(&w.cond, out);
            written_here(&w.body.statements, out);
        }
        Stmt::For(f) => {
            written_expr(&f.source, out);
            written_here(&f.body.statements, out);
        }
        Stmt::Undo(b) => written_here(&b.statements, out),
        Stmt::Assign(a) => {
            if let Some(ptr) = &a.deref {
                written_expr(ptr, out);
            }
            for step in &a.path {
                if let lang_tree::Step::Index(at) = step {
                    written_expr(at, out);
                }
            }
            written_expr(&a.value, out);
        }
        Stmt::Return(r) => {
            if let Some(e) = &r.value {
                written_expr(e, out);
            }
        }
        Stmt::Break(_) | Stmt::Continue(_) => {}
    }
}

fn block<'a>(b: &'a Block, out: &mut Vec<(&'a TypeExpr, Span)>) {
    written_here(&b.statements, out);
}

pub(crate) fn written_expr<'a>(
    e: &'a Expr,
    out: &mut Vec<(&'a TypeExpr, Span)>,
) {
    match &e.kind {
        ExprKind::Int(_)
        | ExprKind::Dec(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Char(_)
        | ExprKind::Name(_)
        | ExprKind::Empty => {}
        ExprKind::Str(parts) => {
            for p in parts {
                if let StrPart::Expr(x) = p {
                    written_expr(x, out);
                }
            }
        }
        ExprKind::Unary { value, .. }
        | ExprKind::Ask(value)
        | ExprKind::OrReturn { base: value } => written_expr(value, out),
        ExprKind::Member { base, .. }
        | ExprKind::Maybe { base, .. } => written_expr(base, out),
        ExprKind::Binary { left, right, .. } => {
            written_expr(left, out);
            written_expr(right, out);
        }
        ExprKind::Within { at, list } => {
            written_expr(at, out);
            written_expr(list, out);
        }
        ExprKind::Index { base, at } => {
            written_expr(base, out);
            written_expr(at, out);
        }
        ExprKind::Chain { first, rest } => {
            written_expr(first, out);
            for (_, x) in rest {
                written_expr(x, out);
            }
        }
        ExprKind::Call {
            generic_args,
            args,
            ..
        } => {
            for ty in generic_args {
                out.push((ty, ty.span));
            }
            for x in args {
                written_expr(x, out);
            }
        }
        ExprKind::Create { args, .. } | ExprKind::ListLit(args) => {
            for x in args {
                written_expr(x, out);
            }
        }
        ExprKind::Range { start, end } => {
            written_expr(start, out);
            if let Some(end) = end {
                written_expr(end, out);
            }
        }
        ExprKind::CallValue { callee, args }
        | ExprKind::MethodCall {
            base: callee,
            args,
            ..
        } => {
            written_expr(callee, out);
            for x in args {
                written_expr(x, out);
            }
        }
        ExprKind::VariantLit { base, fields, .. } => {
            written_expr(base, out);
            for (_, _, x) in fields {
                written_expr(x, out);
            }
        }
        ExprKind::StructLit {
            generic_args,
            fields,
            ..
        } => {
            for ty in generic_args {
                out.push((ty, ty.span));
            }
            for (_, _, x) in fields {
                written_expr(x, out);
            }
        }
        ExprKind::Arena(a) => {
            written_expr(&a.cap, out);
            written_expr(&a.site, out);
            block(&a.body, out);
        }
        ExprKind::Block(b) => block(b, out),
        ExprKind::ChainCall { base, block: b, .. } => {
            written_expr(base, out);
            block(&b.body, out);
        }
        ExprKind::SearchCall { base, head, .. } => {
            written_expr(base, out);
            match &**head {
                lang_tree::SearchHead::Arg(x) => written_expr(x, out),
                lang_tree::SearchHead::Pattern { pattern, .. } => {
                    pattern_(pattern, out)
                }
                lang_tree::SearchHead::Bind { pattern, cond, .. } => {
                    pattern_(pattern, out);
                    written_expr(cond, out);
                }
            }
        }
        ExprKind::Fn(f) => {
            for p in &f.function.params {
                out.push((&p.ty, p.ty.span));
            }
            if let Some(r) = &f.function.result {
                out.push((r, r.span));
            }
            written_here(&f.function.body.statements, out);
        }
        ExprKind::Match(m) => {
            written_expr(&m.scrutinee, out);
            for arm in &m.arms {
                pattern_(&arm.pattern, out);
                written_expr(&arm.value, out);
            }
        }
    }
}

fn pattern_<'a>(p: &'a Pattern, out: &mut Vec<(&'a TypeExpr, Span)>) {
    match p {
        Pattern::Typed { ty, .. } => out.push((ty, ty.span)),
        Pattern::Literal(e) => written_expr(e, out),
        Pattern::Range { start, end, .. } => {
            written_expr(start, out);
            if let Some(end) = end {
                written_expr(end, out);
            }
        }
        Pattern::Record { fields, .. } => {
            for field in fields {
                pattern_(&field.pattern, out);
            }
        }
        Pattern::VariantWith { base, args, .. } => {
            written_expr(base, out);
            for arg in args {
                pattern_(arg, out);
            }
        }
        Pattern::Wildcard | Pattern::Bind { .. } | Pattern::Absent(_) => {}
    }
}

fn check_ty_refs(
    ty: &Ty,
    span: Span,
    tables: &Tables,
    sink: &mut Sink,
) {
    if let Some(issue) = ref_issue(ty, tables) {
        sink.push(issue.diagnostic(ty, span));
        return;
    }
    if let Some(issue) = ptr_issue(ty) {
        sink.push(issue.diagnostic(ty, span));
        return;
    }
    match ty {
        Ty::Optional(inner)
        | Ty::List(inner)
        | Ty::Span(inner)
        | Ty::MutSpan(inner)
        | Ty::Ref(inner)
        | Ty::MutRef(inner)
        | Ty::Ptr(inner)
        | Ty::MutPtr(inner) => check_ty_refs(inner, span, tables, sink),
        Ty::Map(k, v) => {
            check_ty_refs(k, span, tables, sink);
            check_ty_refs(v, span, tables, sink);
        }
        Ty::Data(_, args) => {
            for arg in args {
                check_ty_refs(arg, span, tables, sink);
            }
        }
        Ty::Fn(sig) => {
            for p in &sig.params {
                check_ty_refs(p, span, tables, sink);
            }
            if let Some(r) = &sig.result {
                check_ty_refs(r, span, tables, sink);
            }
        }
        _ => {}
    }
}

pub(crate) fn check_written(
    written: &[(&TypeExpr, Span)],
    generics: &[String],
    bound: &HashMap<String, Ty>,
    tables: &Tables,
    sink: &mut Sink,
) {
    for (text, span) in written {
        let Some(raw) = resolve_in(
            text,
            tables.enums,
            tables.types,
            generics,
            &[],
        ) else {
            continue;
        };
        let ty = substituted(&raw, bound);
        if ty == raw {
            continue;
        }
        check_ty_refs(&ty, *span, tables, sink);
    }
}

pub(crate) fn check_body(
    body: &Block,
    typed: &Types,
    bound: &HashMap<String, Ty>,
    check_arena: bool,
    tables: &Tables,
    sink: &mut Sink,
) {
    let at = |e: &Expr| {
        typed
            .get(&(e.span.file, e.span.start, e.span.end))
            .map(|ty| substituted(ty, bound))
    };
    lang_tree::walk::statements_with(&body.statements, &mut |e| {
        if let ExprKind::Call { callee, .. } = &e.kind {
            let head = Expr::call_head(callee, e.span);
            if let Some(ty) = at(&head) {
                check_ty_refs(&ty, head.span, tables, sink);
            }
        }
        if let Some(ty) = at(e) {
            check_ty_refs(&ty, e.span, tables, sink);
        }
        if !check_arena {
            return;
        }
        if let ExprKind::MethodCall {
            base,
            name,
            args,
            ..
        } = &e.kind
            && name == "alloc"
            && matches!(at(base), Some(Ty::Arena))
            && let Some(value) = args.first()
            && let Some(ty) = at(value)
            && let Some(issue) = arena_issue(&ty, tables)
        {
            sink.push(issue.diagnostic(&ty, value.span));
        }
    });
}

pub(crate) fn check_all_bodies(
    program: &lang_tree::Program,
    typed: &Types,
    tables: &Tables,
    sink: &mut Sink,
) {
    let empty = HashMap::new();
    let mut body = |b: &Block| {
        check_body(b, typed, &empty, false, tables, sink);
    };
    for f in &program.functions {
        body(&f.body);
    }
    for d in &program.types {
        if let Some(m) = &d.make {
            body(&m.body);
        }
        for m in &d.methods {
            body(&m.body);
        }
    }
    for t in &program.tests {
        body(&t.body);
    }
}
