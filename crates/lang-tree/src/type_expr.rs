use std::fmt;

use lang_diagnostics::Span;

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeExpr {
    pub kind: TypeExprKind,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TypeExprKind {
    Named {
        name: String,
        name_span: Span,
        args: Vec<TypeExpr>,
    },
    Optional(Box<TypeExpr>),
    Ptr {
        mutable: bool,
        inner: Box<TypeExpr>,
    },
    Group(Box<TypeExpr>),
    Fn {
        params: Vec<TypeExpr>,
        result: Option<Box<TypeExpr>>,
        contracts: Option<Vec<(String, Span)>>,
    },
}

impl TypeExpr {
    pub fn named(name: impl Into<String>, span: Span) -> Self {
        Self {
            kind: TypeExprKind::Named {
                name: name.into(),
                name_span: span,
                args: Vec::new(),
            },
            span,
        }
    }

    pub fn ungrouped(&self) -> &Self {
        let mut ty = self;
        while let TypeExprKind::Group(inner) = &ty.kind {
            ty = inner;
        }
        ty
    }

    pub fn optional_inner(&self) -> Option<&Self> {
        match &self.ungrouped().kind {
            TypeExprKind::Optional(inner) => Some(inner.ungrouped()),
            _ => None,
        }
    }

    pub fn plain_name(&self) -> Option<&str> {
        match &self.ungrouped().kind {
            TypeExprKind::Named { name, args, .. } if args.is_empty() => Some(name),
            _ => None,
        }
    }

    pub fn visit_names<'a>(
        &'a self,
        visit: &mut impl FnMut(&'a str, Span),
    ) {
        match &self.kind {
            TypeExprKind::Named { name, name_span, args } => {
                visit(name, *name_span);
                for arg in args {
                    arg.visit_names(visit);
                }
            }
            TypeExprKind::Optional(inner)
            | TypeExprKind::Ptr { inner, .. }
            | TypeExprKind::Group(inner) => inner.visit_names(visit),
            TypeExprKind::Fn { params, result, .. } => {
                for ty in params.iter().chain(result.iter().map(Box::as_ref)) {
                    ty.visit_names(visit);
                }
            }
        }
    }

    pub fn map_names(
        &mut self,
        rename: &mut impl FnMut(&str, Span) -> Option<String>,
    ) {
        match &mut self.kind {
            TypeExprKind::Named { name, name_span, args } => {
                if let Some(canonical) = rename(name, *name_span) {
                    *name = canonical;
                }
                for arg in args {
                    arg.map_names(rename);
                }
            }
            TypeExprKind::Optional(inner)
            | TypeExprKind::Ptr { inner, .. }
            | TypeExprKind::Group(inner) => inner.map_names(rename),
            TypeExprKind::Fn { params, result, .. } => {
                for ty in params.iter_mut().chain(result.iter_mut().map(Box::as_mut)) {
                    ty.map_names(rename);
                }
            }
        }
    }
}

impl fmt::Display for TypeExpr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.kind {
            TypeExprKind::Named { name, args, .. } => {
                f.write_str(name)?;
                if let Some((first, rest)) = args.split_first() {
                    write!(f, "<{first}")?;
                    for arg in rest {
                        write!(f, ", {arg}")?;
                    }
                    f.write_str(">")?;
                }
                Ok(())
            }
            TypeExprKind::Optional(inner) => match &inner.ungrouped().kind {
                TypeExprKind::Optional(_) | TypeExprKind::Ptr { .. }
                | TypeExprKind::Fn { .. } => {
                    write!(f, "~({inner})")
                }
                _ => write!(f, "~{inner}"),
            },
            TypeExprKind::Ptr { mutable, inner } => {
                if *mutable {
                    write!(f, "*mut {inner}")
                } else {
                    write!(f, "*{inner}")
                }
            }
            TypeExprKind::Group(inner) => inner.fmt(f),
            TypeExprKind::Fn { params, result, contracts } => {
                f.write_str("(")?;
                for (index, ty) in params.iter().enumerate() {
                    if index != 0 {
                        f.write_str(", ")?;
                    }
                    ty.fmt(f)?;
                }
                f.write_str(") as ")?;
                match result {
                    Some(ty) if matches!(ty.ungrouped().kind, TypeExprKind::Fn { .. }) => {
                        write!(f, "({ty})")?;
                    }
                    Some(ty) => ty.fmt(f)?,
                    None => f.write_str("()")?,
                }
                if let Some(((first, _), rest)) = contracts
                    .as_deref()
                    .and_then(|c| c.split_first())
                {
                    write!(f, " ({first}")?;
                    for (contract, _) in rest {
                        write!(f, ", {contract}")?;
                    }
                    f.write_str(")")?;
                } else if contracts.is_some() {
                    f.write_str(" ()")?;
                }
                Ok(())
            }
        }
    }
}

pub fn parse_canonical(text: &str) -> Option<TypeExpr> {
    let mut rest = text.trim_start();
    let ty = read_type(&mut rest, 256)?;
    rest.is_empty().then_some(ty)
}

fn take(text: &mut &str, prefix: &str) -> bool {
    let Some(rest) = text.strip_prefix(prefix) else {
        return false;
    };
    *text = rest.trim_start();
    true
}

fn ident_start(c: char) -> bool {
    c == '_' || c.is_alphabetic()
}

fn ident_continue(c: char) -> bool {
    ident_start(c) || c.is_numeric()
}

fn read_ident<'a>(text: &mut &'a str) -> Option<&'a str> {
    if !text.starts_with(ident_start) {
        return None;
    }
    let end = text.find(|c| !ident_continue(c)).unwrap_or(text.len());
    let (name, rest) = text.split_at(end);
    *text = rest.trim_start();
    Some(name)
}

fn read_type(text: &mut &str, depth: u32) -> Option<TypeExpr> {
    let depth = depth.checked_sub(1)?;
    let span = Span::new(0, 0, 0);
    let kind = if take(text, "~") {
        if text.starts_with(['~', '*']) {
            return None;
        }
        TypeExprKind::Optional(Box::new(read_type(text, depth)?))
    } else if take(text, "*") {
        let mutable = text.strip_prefix("mut")
            .is_some_and(|rest| !rest.starts_with(ident_continue));
        if mutable {
            take(text, "mut");
        }
        TypeExprKind::Ptr { mutable, inner: Box::new(read_type(text, depth)?) }
    } else if take(text, "(") {
        read_paren_type(text, depth, span)?
    } else {
        let mut name = read_ident(text)?.to_string();
        while take(text, "::") {
            name.push_str("::");
            name.push_str(read_ident(text)?);
        }
        let mut args = Vec::new();
        if take(text, "<") {
            loop {
                args.push(read_type(text, depth)?);
                if !take(text, ",") {
                    break;
                }
            }
            if !take(text, ">") {
                return None;
            }
        }
        TypeExprKind::Named { name, name_span: span, args }
    };
    Some(TypeExpr { kind, span })
}

fn read_paren_type(text: &mut &str, depth: u32, span: Span) -> Option<TypeExprKind> {
    let mut params = Vec::new();
    if !take(text, ")") {
        loop {
            params.push(read_type(text, depth)?);
            if take(text, ")") {
                break;
            }
            if !take(text, ",") {
                return None;
            }
        }
    }
    if !text.strip_prefix("as").is_some_and(|s| !s.starts_with(ident_continue)) {
        return (params.len() == 1).then(|| TypeExprKind::Group(Box::new(params.remove(0))));
    }
    take(text, "as");
    let result = if take(text, "()") {
        None
    } else {
        Some(Box::new(read_type(text, depth)?))
    };
    let mut contracts = None;
    if take(text, "(") {
        let mut words = Vec::new();
        if !take(text, ")") {
            loop {
                words.push((read_ident(text)?.to_string(), span));
                if take(text, ")") {
                    break;
                }
                if !take(text, ",") {
                    return None;
                }
            }
        }
        contracts = Some(words);
    }
    Some(TypeExprKind::Fn { params, result, contracts })
}

#[cfg(test)]
mod type_expr_tests {
    use super::*;

    #[test]
    fn parses_canonical_types_with_dummy_spans() {
        for (text, shown) in [
            ("~T", "~T"),
            ("*T", "*T"),
            ("*mut T", "*mut T"),
            ("*mutable", "*mutable"),
            ("(a::B)", "a::B"),
            ("Map<string, ~(*mut a::List<b::U>)>",
             "Map<string, ~(*mut a::List<b::U>)>"),
            ("a::Ж2<_T>", "a::Ж2<_T>"),
            ("(int, string) as bool", "(int, string) as bool"),
            ("() as ()", "() as ()"),
            ("(int) as () (pure, \
              no_capture)", "(int) as () (pure, no_capture)"),
            ("~(() as ((int) as int \
              (pure)))", "~(() as ((int) as int (pure)))"),
        ] {
            let ty = parse_canonical(text).unwrap();
            assert_eq!(ty.to_string(), shown);
            assert_eq!(ty.span, Span::new(0, 0, 0));
            ty.visit_names(&mut |_, span| assert_eq!(span, Span::new(0, 0, 0)));
        }
        let group = parse_canonical("(a::B)").unwrap();
        assert!(matches!(group.kind, TypeExprKind::Group(_)));
    }

    #[test]
    fn rejects_malformed_canonical_types() {
        for text in ["", "*mut", "~~T", "~*T", "(T", "List<>", "List<T,>",
                     "List<T", "a::", "9T", "T trailing", "T>"] {
            assert!(parse_canonical(text).is_none(), "{text}");
        }
        assert!(parse_canonical(&format!("{}T", "*".repeat(257))).is_none());
    }

    #[test]
    fn visits_and_renames_nested_type_paths() {
        let at = |start, end| Span::new(1, start, end);
        let named = |name: &str, name_span, args, span| TypeExpr {
            kind: TypeExprKind::Named { name: name.into(), name_span, args },
            span,
        };
        let mut map = named("Map", at(0, 3), vec![
            TypeExpr::named("string", at(4, 10)),
            TypeExpr {
                kind: TypeExprKind::Optional(Box::new(
                    TypeExpr::named("a::T", at(13, 17)),
                )),
                span: at(12, 17),
            },
        ], at(0, 18));
        let mut ptr = TypeExpr {
            kind: TypeExprKind::Ptr {
                mutable: true,
                inner: Box::new(named("List", at(24, 28), vec![
                    TypeExpr::named("b::U", at(29, 33)),
                ], at(24, 34))),
            },
            span: at(19, 34),
        };
        assert_eq!(map.to_string(), "Map<string, ~a::T>");
        assert_eq!(ptr.to_string(), "*mut List<b::U>");
        let mut visited = Vec::new();
        map.visit_names(&mut |name, span| visited.push((name, span)));
        ptr.visit_names(&mut |name, span| visited.push((name, span)));
        assert_eq!(visited, [
            ("Map", at(0, 3)), ("string", at(4, 10)), ("a::T", at(13, 17)),
            ("List", at(24, 28)), ("b::U", at(29, 33)),
        ]);
        let mut rename = |name: &str, span: Span| match (name, span.start) {
            ("a::T", 13) => Some("T".into()),
            ("b::U", 29) => Some("U".into()),
            _ => None,
        };
        map.map_names(&mut rename);
        ptr.map_names(&mut rename);
        assert_eq!(map.to_string(), "Map<string, ~T>");
        assert_eq!(ptr.to_string(), "*mut List<U>");
        map.visit_names(&mut |name, span| {
            if name == "T" {
                assert_eq!(span, at(13, 17));
            }
        });
    }
}
