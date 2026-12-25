use lang_diagnostics::Span;
use lang_tree::*;

pub(crate) fn program(
    source: &Program,
    resolution: &Resolution,
) -> Result<Program, Span> {
    let mut result = source.clone();
    let r = Rename { resolution };
    for c in &mut result.consts {
        r.expr(&mut c.value)?;
    }
    for f in &mut result.functions {
        r.params(&mut f.params)?;
        for c in &mut f.requires {
            r.expr(c)?;
        }
        r.block(&mut f.body)?;
    }
    for d in &mut result.types {
        for field in &mut d.fields {
            if let Some(e) = &mut field.default {
                r.expr(e)?;
            }
        }
        if let Some(m) = &mut d.make {
            r.params(&mut m.params)?;
            r.block(&mut m.body)?;
        }
        for m in &mut d.methods {
            r.params(&mut m.params)?;
            r.block(&mut m.body)?;
        }
    }
    for d in &mut result.tests {
        r.block(&mut d.body)?;
    }
    for d in &mut result.enums {
        for v in &mut d.variants {
            for field in &mut v.fields {
                if let Some(e) = &mut field.default {
                    r.expr(e)?;
                }
            }
        }
    }
    Ok(result)
}

struct Rename<'a> {
    resolution: &'a Resolution,
}

impl Rename<'_> {
    fn key(&self, name: &str, id: BindingId) -> Option<String> {
        let info = self.resolution.binding(id)?;
        if matches!(
            info.kind,
            BindingKind::Constant | BindingKind::Receiver
        ) {
            Some(name.to_string())
        } else {
            Some(format!("{name}#{}", id.0))
        }
    }

    fn declaration(
        &self,
        name: &mut String,
        span: Span,
    ) -> Result<(), Span> {
        let id =
            self.resolution.declared_at(span, name).ok_or(span)?;
        *name = self.key(name, id).ok_or(span)?;
        Ok(())
    }

    fn usage(
        &self,
        name: &mut String,
        span: Span,
    ) -> Result<(), Span> {
        if let Some(id) = self.resolution.use_at(span) {
            *name = self.key(name, id).ok_or(span)?;
        } else if !self.resolution.is_symbol_at(span) {
            return Err(span);
        }
        Ok(())
    }

    fn params(&self, params: &mut [Param]) -> Result<(), Span> {
        for p in params {
            self.declaration(&mut p.name, p.name_span)?;
        }
        Ok(())
    }

    fn block(&self, block: &mut Block) -> Result<(), Span> {
        for s in &mut block.statements {
            match s {
                Stmt::Let(l) => {
                    self.expr(&mut l.value)?;
                    self.declaration(&mut l.name, l.name_span)?;
                }
                Stmt::Fn(f) => {
                    self.declaration(&mut f.name, f.name_span)?;
                    self.params(&mut f.params)?;
                    self.block(&mut f.body)?;
                }
                Stmt::Assign(a) => {
                    if let Some(ptr) = &mut a.deref {
                        self.expr(ptr)?;
                    } else {
                        self.usage(&mut a.name, a.name_span)?;
                    }
                    for step in &mut a.path {
                        if let Step::Index(e) = step {
                            self.expr(e)?;
                        }
                    }
                    self.expr(&mut a.value)?;
                }
                Stmt::If(i) => {
                    self.expr(&mut i.cond)?;
                    self.block(&mut i.then_block)?;
                    if let Some(b) = &mut i.else_block {
                        self.block(b)?;
                    }
                }
                Stmt::While(w) => {
                    self.expr(&mut w.cond)?;
                    self.block(&mut w.body)?;
                }
                Stmt::Undo(b) => self.block(b)?,
                Stmt::For(f) => {
                    self.expr(&mut f.source)?;
                    self.declaration(&mut f.name, f.name_span)?;
                    self.block(&mut f.body)?;
                }
                Stmt::Expr(e)
                | Stmt::Discard(e)
                | Stmt::Post(e)
                | Stmt::Drain(e)
                | Stmt::Emit(e)
                | Stmt::Assert(e)
                | Stmt::Invariant(e) => self.expr(e)?,
                Stmt::Return(r) => {
                    if let Some(e) = &mut r.value {
                        self.expr(e)?;
                    }
                }
                Stmt::Break(_) | Stmt::Continue(_) => {}
            }
        }
        Ok(())
    }

    fn expr(&self, expr: &mut Expr) -> Result<(), Span> {
        match &mut expr.kind {
            ExprKind::Name(name) => self.usage(name, expr.span)?,
            ExprKind::Unary { value, .. } | ExprKind::Ask(value) => {
                self.expr(value)?;
            }
            ExprKind::Binary { left, right, .. } => {
                self.expr(left)?;
                self.expr(right)?;
            }
            ExprKind::Chain { first, rest } => {
                self.expr(first)?;
                for (_, e) in rest {
                    self.expr(e)?;
                }
            }
            ExprKind::Str(parts) => {
                for part in parts {
                    if let StrPart::Expr(e) = part {
                        self.expr(e)?;
                    }
                }
            }
            ExprKind::Call { callee, args, .. } => {
                let head = Expr::call_head(callee, expr.span);
                if let Some(id) = self.resolution.use_at(head.span) {
                    *callee = self.key(callee, id).ok_or(expr.span)?;
                }
                for arg in args {
                    self.expr(arg)?;
                }
            }
            ExprKind::Create { args, .. }
            | ExprKind::ListLit(args) => {
                for e in args {
                    self.expr(e)?;
                }
            }
            ExprKind::Range { start, end } => {
                self.expr(start)?;
                if let Some(end) = end {
                    self.expr(end)?;
                }
            }
            ExprKind::CallValue { callee: base, args }
            | ExprKind::MethodCall { base, args, .. } => {
                self.expr(base)?;
                for e in args {
                    self.expr(e)?;
                }
            }
            ExprKind::Fn(f) => {
                for c in &mut f.captures {
                    let id = self
                        .resolution
                        .declared_at(c.name_span, &c.name)
                        .ok_or(c.name_span)?;
                    let mut source = c.name.clone();
                    self.usage(&mut source, c.name_span)?;
                    c.source = source;
                    c.name = self.key(&c.name, id).ok_or(c.name_span)?;
                }
                self.params(&mut f.function.params)?;
                self.block(&mut f.function.body)?;
            }
            ExprKind::Maybe { base, .. }
            | ExprKind::OrReturn { base } => self.expr(base)?,
            ExprKind::StructLit { fields, .. } => {
                for (_, _, e) in fields {
                    self.expr(e)?;
                }
            }
            ExprKind::VariantLit { base, fields, .. } => {
                self.expr(base)?;
                for (_, _, e) in fields {
                    self.expr(e)?;
                }
            }
            ExprKind::Index { base, at } => {
                self.expr(base)?;
                self.expr(at)?;
            }
            ExprKind::Within { at, list } => {
                self.expr(at)?;
                self.expr(list)?;
            }
            ExprKind::Member { base, .. } => self.expr(base)?,
            ExprKind::Arena(a) => {
                self.expr(&mut a.cap)?;
                self.expr(&mut a.site)?;
                self.declaration(&mut a.binding, a.binding_span)?;
                self.block(&mut a.body)?;
            }
            ExprKind::Block(b) => self.block(b)?,
            ExprKind::ChainCall { base, block, .. } => {
                self.expr(base)?;
                for (name, at) in &mut block.params {
                    self.declaration(name, *at)?;
                }
                self.block(&mut block.body)?;
            }
            ExprKind::SearchCall { base, head, .. } => {
                self.expr(base)?;
                match &mut **head {
                    SearchHead::Arg(e) => self.expr(e)?,
                    SearchHead::Pattern { pattern, .. } => {
                        self.pattern(pattern)?;
                    }
                    SearchHead::Bind { pattern, cond, .. } => {
                        self.pattern(pattern)?;
                        self.expr(cond)?;
                    }
                }
            }
            ExprKind::Match(m) => {
                self.expr(&mut m.scrutinee)?;
                for arm in &mut m.arms {
                    self.pattern(&mut arm.pattern)?;
                    self.expr(&mut arm.value)?;
                }
            }
            ExprKind::Int(_)
            | ExprKind::Dec(_)
            | ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::Char(_)
            | ExprKind::Empty => {}
        }
        Ok(())
    }

    fn pattern(&self, pattern: &mut Pattern) -> Result<(), Span> {
        match pattern {
            Pattern::Literal(e) => self.expr(e)?,
            Pattern::Range { start, end, .. } => {
                self.expr(start)?;
                if let Some(end) = end {
                    self.expr(end)?;
                }
            }
            Pattern::Bind { name, span } => {
                self.declaration(name, *span)?;
            }
            Pattern::Record { fields, .. } => {
                for f in fields {
                    self.pattern(&mut f.pattern)?;
                }
            }
            Pattern::VariantWith { base, args, .. } => {
                self.expr(base)?;
                for a in args {
                    self.pattern(a)?;
                }
            }
            Pattern::Typed {
                name, name_span, ..
            } => {
                self.declaration(name, *name_span)?;
            }
            Pattern::Wildcard | Pattern::Absent(_) => {}
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use crate::tests::output;

    #[test]
    fn shadowing_narrowed_parameter_reads_before_and_after() {
        assert_eq!(
            output(
                "main() {
                    x as ~int = 5;
                    x.then { |v|
                        print(\"{v}\");
                        shadow v as int = v + 10;
                        print(\"{v}\");
                    };
                    print(\"{x.or(0)}\");
                }"
            ),
            vec!["5", "15", "5"]
        );
    }
}
