use super::*;
use lang_tree::{BindingKind, walk};

type Types = HashMap<(u32, u32, u32), Ty>;

struct Visibility<'a> {
    names: HashMap<&'a str, Vec<(Span, Vis)>>,
    data: HashMap<&'a str, &'a TypeDecl>,
    type_homes: HashMap<(u32, &'a str), Vis>,
    program: &'a Program,
    resolution: &'a Resolution,
    typed: &'a Types,
}

fn declarations(
    program: &Program,
) -> impl Iterator<Item = (&str, Span, Vis)> {
    program
        .functions
        .iter()
        .filter(|f| f.name != "main")
        .map(|f| (f.name.as_str(), f.name_span, f.vis))
        .chain(
            program
                .types
                .iter()
                .map(|d| (d.name.as_str(), d.name_span, d.vis)),
        )
        .chain(
            program
                .enums
                .iter()
                .map(|e| (e.name.as_str(), e.name_span, e.vis)),
        )
        .chain(
            program
                .consts
                .iter()
                .map(|c| (c.name.as_str(), c.name_span, c.vis)),
        )
}

pub(super) fn check(
    program: &Program,
    resolution: &Resolution,
    typed: &Types,
    sink: &mut Sink,
) {
    let mut names: HashMap<_, Vec<_>> = HashMap::new();
    for (name, at, vis) in declarations(program) {
        names.entry(name).or_default().push((at, vis));
        if vis == Vis::Unspecified
            && program.imported_files.contains(&at.file)
        {
            sink.push(
                Diagnostic::error(
                    codes::E8014,
                    format!(
                        "imported declaration `{name}` needs \
                             explicit visibility"
                    ),
                    at,
                )
                .with_note(
                    "mark it `public` or `private`, directly \
                            or in a section",
                ),
            );
        }
    }
    let pass =
        Visibility {
            names,
            data: program
                .types
                .iter()
                .map(|d| (d.name.as_str(), d))
                .collect(),
            type_homes: program
                .types
                .iter()
                .map(|d| ((d.name_span.file, d.name.as_str()), d.vis))
                .chain(program.enums.iter().map(|e| {
                    ((e.name_span.file, e.name.as_str()), e.vis)
                }))
                .collect(),
            program,
            resolution,
            typed,
        };
    signatures(program, |name, vis, generics, positions| {
        pass.signature(name, vis, generics, positions, sink);
    });
    walk::expressions(program, &mut |e| pass.expression(e, sink));
    walk::blocks(program, &mut |b| pass.block(b, sink));
}

impl Visibility<'_> {
    fn outside(&self, vis: Vis, at: Span, from: Span) -> bool {
        if at.file != from.file {
            return true;
        }
        let in_scenario = self.program.tests.iter().any(|t| {
            t.kind == TestKind::Scenario
                && t.body.span.file == at.file
                && t.body.span.start <= at.start
                && at.end <= t.body.span.end
        });
        in_scenario
            && (vis == Vis::Private
                || self.program.imported_files.contains(&from.file))
    }

    fn ask(&self, name: &str, at: Span, sink: &mut Sink) {
        let Some(homes) = self.names.get(name) else {
            return;
        };
        let target = homes
            .iter()
            .find(|(from, _)| from.file == at.file)
            .or_else(|| homes.first());
        if let Some(&(from, vis)) = target {
            self.access(name, vis, at, from, sink);
        }
    }

    fn access(
        &self,
        name: &str,
        vis: Vis,
        at: Span,
        from: Span,
        sink: &mut Sink,
    ) {
        if !vis.is_public() && self.outside(vis, at, from) {
            sink.push(
                Diagnostic::error(
                    codes::E8003,
                    format!("`{name}` is private to its module"),
                    at,
                )
                .with_note(
                    "only `public` declarations and members \
                            are visible outside their module",
                ),
            );
        }
    }

    fn typed_at(&self, at: Span) -> Option<&Ty> {
        self.typed.get(&(at.file, at.start, at.end))
    }

    fn owner(&self, at: Span) -> Option<&TypeDecl> {
        let mut ty = self.typed_at(at)?;
        while let Ty::Optional(inner)
        | Ty::Ptr(inner)
        | Ty::MutPtr(inner) = ty
        {
            ty = inner;
        }
        let name = match ty.behind() {
            Ty::Data(n, _) | Ty::Cell(n) | Ty::Addr(n) => n,
            _ => return None,
        };
        self.data.get(name.as_str()).copied()
    }

    fn member(
        &self,
        d: &TypeDecl,
        name: &str,
        at: Span,
        method: bool,
        sink: &mut Sink,
    ) {
        let vis = if method {
            d.methods.iter().find(|m| m.name == name).map(|m| m.vis)
        } else {
            d.fields.iter().find(|f| f.name == name).map(|f| f.vis)
        };
        if let Some(vis) = vis {
            self.access(
                &format!("{}.{name}", d.name),
                vis,
                at,
                d.name_span,
                sink,
            );
        }
    }

    fn make(&self, name: &str, at: Span, sink: &mut Sink) {
        if let Some(d) = self.data.get(name)
            && let Some(m) = &d.make
        {
            self.access(
                &format!("{name}.make"),
                m.vis,
                at,
                d.name_span,
                sink,
            );
        }
    }

    fn expression(&self, e: &Expr, sink: &mut Sink) {
        match &e.kind {
            ExprKind::Call {
                callee,
                generic_args,
                ..
            } => {
                self.ask(callee, e.span, sink);
                self.make(callee, e.span, sink);
                for arg in generic_args {
                    self.written(arg, sink);
                }
            }
            ExprKind::Create { name: callee, .. } => {
                self.ask(callee, e.span, sink);
                self.make(callee, e.span, sink);
            }
            ExprKind::Name(n) => {
                let constant = self
                    .resolution
                    .use_at(e.span)
                    .and_then(|id| self.resolution.binding(id))
                    .is_some_and(|b| b.kind == BindingKind::Constant);
                if constant || self.resolution.function_name(n, e.span) {
                    self.ask(n, e.span, sink);
                }
            }
            ExprKind::Member {
                base,
                name,
                name_span,
                path,
            } => {
                if *path {
                    self.enum_base(base, sink);
                } else if let Some(d) = self.owner(base.span) {
                    self.member(d, name, *name_span, false, sink);
                }
            }
            ExprKind::Maybe {
                base,
                name,
                name_span,
            } => {
                if let Some(d) = self.owner(base.span) {
                    self.member(d, name, *name_span, false, sink);
                }
            }
            ExprKind::MethodCall {
                base,
                name,
                name_span,
                ..
            } => {
                if let Some(d) = self.owner(base.span) {
                    self.member(d, name, *name_span, true, sink);
                }
            }
            ExprKind::StructLit {
                name,
                generic_args,
                fields,
            } => {
                self.ask(name, e.span, sink);
                for arg in generic_args {
                    self.written(arg, sink);
                }
                if let Some(d) = self.data.get(name.as_str()) {
                    for f in &d.fields {
                        let written = fields
                            .iter()
                            .find(|(n, _, _)| *n == f.name);
                        if written.is_some() || f.default.is_none() {
                            let at = written
                                .map_or(e.span, |(_, at, _)| *at);
                            self.member(d, &f.name, at, false, sink);
                        }
                    }
                }
            }
            ExprKind::VariantLit { base, .. } => {
                self.enum_base(base, sink)
            }
            ExprKind::Match(m) => {
                for arm in &m.arms {
                    self.pattern(&arm.pattern, sink);
                }
            }
            ExprKind::SearchCall { head, .. } => match &**head {
                SearchHead::Pattern { pattern, .. }
                | SearchHead::Bind { pattern, .. } => {
                    self.pattern(pattern, sink);
                }
                SearchHead::Arg(arg) => {
                    if let ExprKind::Name(name) = &arg.kind
                        && self.resolution.use_at(arg.span).is_none()
                        && self
                            .program
                            .functions
                            .iter()
                            .any(|f| f.name == *name)
                    {
                        self.ask(name, arg.span, sink);
                    }
                }
            },
            ExprKind::Fn(f) => {
                for c in &f.captures {
                    let constant = self
                        .resolution
                        .use_at(c.name_span)
                        .and_then(|id| self.resolution.binding(id))
                        .is_some_and(|b| {
                            b.kind == BindingKind::Constant
                        });
                    if constant
                        || self
                            .resolution
                            .function_name(&c.name, c.name_span)
                    {
                        self.ask(&c.name, c.name_span, sink);
                    }
                }
                for p in &f.function.params {
                    self.written(&p.ty, sink);
                }
                if let Some(r) = &f.function.result {
                    self.written(r, sink);
                }
            }
            _ => {}
        }
    }

    fn enum_base(&self, base: &Expr, sink: &mut Sink) {
        if let ExprKind::Name(name) = &base.kind {
            self.ask(name, base.span, sink);
        }
    }

    fn pattern(&self, p: &Pattern, sink: &mut Sink) {
        match p {
            Pattern::Record {
                name,
                name_span,
                fields,
                ..
            } => {
                self.ask(name, *name_span, sink);
                for f in fields {
                    if let Some(d) = self.data.get(name.as_str()) {
                        self.member(
                            d,
                            &f.name,
                            f.name_span,
                            false,
                            sink,
                        );
                    }
                    self.pattern(&f.pattern, sink);
                }
            }
            Pattern::VariantWith { base, args, .. } => {
                self.enum_base(base, sink);
                for p in args {
                    self.pattern(p, sink);
                }
            }
            Pattern::Typed { ty, .. } => self.written(ty, sink),
            _ => {}
        }
    }

    fn written(&self, ty: &TypeExpr, sink: &mut Sink) {
        ty.visit_names(&mut |name, at| {
            self.ask_type(name, at, sink);
        });
    }

    fn ask_type(&self, name: &str, at: Span, sink: &mut Sink) {
        if self.data.contains_key(name)
            || self.program.enums.iter().any(|e| e.name == name)
        {
            self.ask(name, at, sink);
        }
    }

    fn block(&self, b: &Block, sink: &mut Sink) {
        for stmt in &b.statements {
            match stmt {
                Stmt::Let(l) => self.written(&l.ty, sink),
                Stmt::Fn(f) => {
                    for p in &f.params {
                        self.written(&p.ty, sink);
                    }
                    if let Some(r) = &f.result {
                        self.written(r, sink);
                    }
                }
                Stmt::Assign(a) => {
                    if self
                        .resolution
                        .use_at(a.name_span)
                        .and_then(|id| self.resolution.binding(id))
                        .is_some_and(|b| {
                            b.kind == BindingKind::Constant
                        })
                    {
                        self.ask(&a.name, a.name_span, sink);
                    }
                    let root = a
                        .deref
                        .as_ref()
                        .map_or(a.name_span, |ptr| ptr.span);
                    let mut receiver = root;
                    for (i, step) in a.path.iter().enumerate() {
                        if let Step::Field(name, at) = step
                            && let Some(d) = self.owner(receiver)
                        {
                            self.member(d, name, *at, false, sink);
                        }
                        receiver = root.to(a
                            .ends
                            .get(i)
                            .copied()
                            .unwrap_or_else(|| step.span()));
                    }
                }
                _ => {}
            }
        }
    }

    fn signature(
        &self,
        owner: &str,
        public: bool,
        generics: &[(String, Span)],
        positions: Vec<&TypeExpr>,
        sink: &mut Sink,
    ) {
        let mut said = BTreeSet::new();
        for ty in positions {
            ty.visit_names(&mut |name, at| {
                if generics.iter().any(|(g, _)| g == name) {
                    return;
                }
                let own_private = self
                    .type_homes
                    .get(&(at.file, name))
                    .is_some_and(|vis| !vis.is_public());
                if public
                    && own_private
                    && said.insert(name.to_string())
                {
                    sink.push(
                        Diagnostic::error(
                            codes::E8009,
                            format!(
                                "public signature of `{owner}` \
                                     uses private type `{name}`"
                            ),
                            ty.span,
                        )
                        .with_note(
                            "make the type `public` or change \
                                    the signature",
                        ),
                    );
                }
                self.ask_type(name, at, sink);
            });
        }
    }
}

fn signature<'a>(
    params: &'a [Param],
    result: &'a Option<TypeExpr>,
) -> Vec<&'a TypeExpr> {
    params
        .iter()
        .map(|p| &p.ty)
        .chain(result.as_ref())
        .collect()
}

fn signatures<'a>(
    program: &'a Program,
    mut visit: impl FnMut(
        &str,
        bool,
        &[(String, Span)],
        Vec<&'a TypeExpr>,
    ),
) {
    for f in &program.functions {
        visit(
            &f.name,
            f.vis.is_public(),
            &crate::type_pairs(&f.generics),
            signature(&f.params, &f.result),
        );
    }
    for d in &program.types {
        let public = d.vis.is_public();
        for f in &d.fields {
            visit(
                &format!("{}.{}", d.name, f.name),
                public && f.vis.is_public(),
                &d.generics,
                vec![&f.ty],
            );
        }
        if let Some(m) = &d.make {
            visit(
                &format!("{}.make", d.name),
                public && m.vis.is_public(),
                &d.generics,
                signature(&m.params, &m.result),
            );
        }
        for m in &d.methods {
            visit(
                &format!("{}.{}", d.name, m.name),
                public && m.vis.is_public(),
                &d.generics,
                signature(&m.params, &m.result),
            );
        }
    }
    for e in &program.enums {
        let fields = e
            .variants
            .iter()
            .flat_map(|v| &v.fields)
            .map(|f| &f.ty)
            .collect();
        visit(&e.name, e.vis.is_public(), &[], fields);
    }
    for c in &program.consts {
        visit(
            &c.name,
            c.vis.is_public(),
            &[],
            vec![&c.ty],
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use lang_diagnostics::{SourceFile, render_files, render_json};
    use lang_lexer::Lexer;

    #[test]
    fn a_private_nested_type_points_to_its_path() {
        let entry = "main() { items as Map<string, ~m::Hidden> \
                     = Map(); }";
        let mut sink = Sink::new();
        let parse = |id, source, sink: &mut Sink| {
            let file = SourceFile::new(id, "visibility", source);
            let tokens = Lexer::new(&file, sink).tokenize();
            lang_parser::parse(tokens, sink)
        };
        let mut program = parse(0, entry, &mut sink);
        let mut module = parse(1, "private struct Hidden \
                                   {}", &mut sink);
        module.types[0].name = "m::Hidden".into();
        program.types.append(&mut module.types);
        program.imported_files.push(1);
        assert!(!sink.has_errors());

        crate::check(&program, &mut sink);
        let diagnostics: Vec<_> = sink.diagnostics().iter()
            .filter(|d| d.code == codes::E8003)
            .cloned()
            .collect();
        assert_eq!(diagnostics.len(), 1);
        let start = entry.find("m::Hidden").unwrap() as u32;
        assert_eq!(diagnostics[0].span(), Some(Span::new(0, start, start + 9)));

        let files = [SourceFile::new(0, "visibility", entry)];
        let text = render_files(&files, &diagnostics);
        assert!(text.contains("--> visibility:1:32"), "{text}");
        let underline = format!(
            "| {}^^^^^^^^^",
            " ".repeat(start as usize),
        );
        assert!(text.lines().any(|line| line.ends_with(&underline)), "{text}");
        let json = render_json(&files, &diagnostics);
        assert!(json.contains("\"primary\":{\"file\":\"visibility\",\"line\":1,\"column\":32,\"length\":9,"), "{json}");
    }
}
