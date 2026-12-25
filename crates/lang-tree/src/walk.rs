use crate::*;

pub fn blocks<'a>(
    program: &'a Program,
    visit: &mut impl FnMut(&'a Block),
) {
    for c in &program.consts {
        expression(&c.value, visit);
    }
    for f in &program.functions {
        for req in &f.requires {
            expression(req, visit);
        }
        block(&f.body, visit);
    }
    for t in &program.types {
        for field in &t.fields {
            if let Some(e) = &field.default {
                expression(e, visit);
            }
        }
        if let Some(m) = &t.make {
            block(&m.body, visit);
        }
        for m in &t.methods {
            block(&m.body, visit);
        }
    }
    for e in &program.enums {
        for variant in &e.variants {
            for field in &variant.fields {
                if let Some(e) = &field.default {
                    expression(e, visit);
                }
            }
        }
    }
    for t in &program.tests {
        block(&t.body, visit);
    }
}

pub fn expressions<'a>(
    program: &'a Program,
    visit: &mut impl FnMut(&'a Expr),
) {
    for f in &program.functions {
        for req in &f.requires {
            expression_with(req, visit);
        }
        statements_with(&f.body.statements, visit);
    }
    beyond_functions(program, visit);
}

pub fn beyond_functions<'a>(
    program: &'a Program,
    visit: &mut impl FnMut(&'a Expr),
) {
    for c in &program.consts {
        expression_with(&c.value, visit);
    }
    for t in &program.types {
        for field in &t.fields {
            if let Some(e) = &field.default {
                expression_with(e, visit);
            }
        }
        if let Some(m) = &t.make {
            statements_with(&m.body.statements, visit);
        }
        for m in &t.methods {
            statements_with(&m.body.statements, visit);
        }
    }
    for e in &program.enums {
        for variant in &e.variants {
            for field in &variant.fields {
                if let Some(e) = &field.default {
                    expression_with(e, visit);
                }
            }
        }
    }
    for t in &program.tests {
        statements_with(&t.body.statements, visit);
    }
}

fn block<'a>(b: &'a Block, visit: &mut impl FnMut(&'a Block)) {
    visit(b);
    for s in &b.statements {
        statement(s, visit);
    }
}

fn statement<'a>(s: &'a Stmt, visit: &mut impl FnMut(&'a Block)) {
    match s {
        Stmt::Let(l) => expression(&l.value, visit),
        Stmt::Fn(f) => block(&f.body, visit),
        Stmt::Expr(e)
        | Stmt::Discard(e)
        | Stmt::Drain(e)
        | Stmt::Emit(e)
        | Stmt::Post(e)
        | Stmt::Assert(e)
        | Stmt::Invariant(e) => expression(e, visit),
        Stmt::If(i) => {
            expression(&i.cond, visit);
            block(&i.then_block, visit);
            if let Some(b) = &i.else_block {
                block(b, visit);
            }
        }
        Stmt::While(w) => {
            expression(&w.cond, visit);
            block(&w.body, visit);
        }
        Stmt::Undo(b) => block(b, visit),
        Stmt::For(f) => {
            expression(&f.source, visit);
            block(&f.body, visit);
        }
        Stmt::Assign(a) => {
            if let Some(ptr) = &a.deref {
                expression(ptr, visit);
            }
            for step in &a.path {
                if let Step::Index(e) = step {
                    expression(e, visit);
                }
            }
            expression(&a.value, visit);
        }
        Stmt::Return(r) => {
            if let Some(e) = &r.value {
                expression(e, visit);
            }
        }
        Stmt::Break(_) | Stmt::Continue(_) => {}
    }
}

fn expression<'a>(e: &'a Expr, visit: &mut impl FnMut(&'a Block)) {
    match &e.kind {
        ExprKind::Str(parts) => {
            for part in parts {
                if let StrPart::Expr(e) = part {
                    expression(e, visit);
                }
            }
        }
        ExprKind::Unary { value, .. }
        | ExprKind::Ask(value) => expression(value, visit),
        ExprKind::Member { base, .. } => expression(base, visit),
        ExprKind::Binary { left, right, .. } => {
            expression(left, visit);
            expression(right, visit);
        }
        ExprKind::Within { at, list } => {
            expression(at, visit);
            expression(list, visit);
        }
        ExprKind::Index { base, at } => {
            expression(base, visit);
            expression(at, visit);
        }
        ExprKind::Chain { first, rest } => {
            expression(first, visit);
            for (_, e) in rest {
                expression(e, visit);
            }
        }
        ExprKind::Call { args, .. }
        | ExprKind::Create { args, .. }
        | ExprKind::ListLit(args) => {
            for e in args {
                expression(e, visit);
            }
        }
        ExprKind::Range { start, end } => {
            expression(start, visit);
            if let Some(end) = end {
                expression(end, visit);
            }
        }
        ExprKind::CallValue { callee: base, args }
        | ExprKind::MethodCall { base, args, .. } => {
            expression(base, visit);
            for e in args {
                expression(e, visit);
            }
        }
        ExprKind::Maybe { base, .. } => expression(base, visit),
        ExprKind::VariantLit { base, fields, .. } => {
            expression(base, visit);
            for (_, _, e) in fields {
                expression(e, visit);
            }
        }
        ExprKind::StructLit { fields, .. } => {
            for (_, _, e) in fields {
                expression(e, visit);
            }
        }
        ExprKind::OrReturn { base } => expression(base, visit),
        ExprKind::Arena(a) => {
            expression(&a.cap, visit);
            expression(&a.site, visit);
            block(&a.body, visit);
        }
        ExprKind::Fn(f) => block(&f.function.body, visit),
        ExprKind::Block(b) => block(b, visit),
        ExprKind::ChainCall { base, block: b, .. } => {
            expression(base, visit);
            block(&b.body, visit);
        }
        ExprKind::SearchCall { base, head, .. } => {
            expression(base, visit);
            match &**head {
                SearchHead::Arg(e) => expression(e, visit),
                SearchHead::Pattern { pattern, .. } => {
                    pattern.visit_exprs(&mut |e| expression(e, visit));
                }
                SearchHead::Bind { pattern, cond, .. } => {
                    pattern.visit_exprs(&mut |e| expression(e, visit));
                    expression(cond, visit);
                }
            }
        }
        ExprKind::Match(m) => {
            expression(&m.scrutinee, visit);
            for arm in &m.arms {
                arm.pattern
                    .visit_exprs(&mut |e| expression(e, visit));
                expression(&arm.value, visit);
            }
        }
        ExprKind::Int(_)
        | ExprKind::Dec(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Char(_)
        | ExprKind::Name(_)
        | ExprKind::Empty => {}
    }
}

pub fn statements_with<'a>(
    statements: &'a [Stmt],
    visit: &mut impl FnMut(&'a Expr),
) {
    for s in statements {
        statement_with(s, visit);
    }
}

fn statement_with<'a>(s: &'a Stmt, visit: &mut impl FnMut(&'a Expr)) {
    match s {
        Stmt::Let(l) => expression_with(&l.value, visit),
        Stmt::Fn(f) => statements_with(&f.body.statements, visit),
        Stmt::Expr(e)
        | Stmt::Discard(e)
        | Stmt::Drain(e)
        | Stmt::Emit(e)
        | Stmt::Post(e)
        | Stmt::Assert(e)
        | Stmt::Invariant(e) => expression_with(e, visit),
        Stmt::If(i) => {
            expression_with(&i.cond, visit);
            statements_with(&i.then_block.statements, visit);
            if let Some(b) = &i.else_block {
                statements_with(&b.statements, visit);
            }
        }
        Stmt::While(w) => {
            expression_with(&w.cond, visit);
            statements_with(&w.body.statements, visit);
        }
        Stmt::Undo(b) => statements_with(&b.statements, visit),
        Stmt::For(f) => {
            expression_with(&f.source, visit);
            statements_with(&f.body.statements, visit);
        }
        Stmt::Assign(a) => {
            if let Some(ptr) = &a.deref {
                expression_with(ptr, visit);
            }
            for step in &a.path {
                if let Step::Index(e) = step {
                    expression_with(e, visit);
                }
            }
            expression_with(&a.value, visit);
        }
        Stmt::Return(r) => {
            if let Some(e) = &r.value {
                expression_with(e, visit);
            }
        }
        Stmt::Break(_) | Stmt::Continue(_) => {}
    }
}

pub fn expression_with<'a>(
    e: &'a Expr,
    visit: &mut impl FnMut(&'a Expr),
) {
    visit(e);
    match &e.kind {
        ExprKind::Str(parts) => {
            for part in parts {
                if let StrPart::Expr(e) = part {
                    expression_with(e, visit);
                }
            }
        }
        ExprKind::Unary { value, .. }
        | ExprKind::Ask(value) => expression_with(value, visit),
        ExprKind::Member { base, .. } => expression_with(base, visit),
        ExprKind::Binary { left, right, .. } => {
            expression_with(left, visit);
            expression_with(right, visit);
        }
        ExprKind::Within { at, list } => {
            expression_with(at, visit);
            expression_with(list, visit);
        }
        ExprKind::Index { base, at } => {
            expression_with(base, visit);
            expression_with(at, visit);
        }
        ExprKind::Chain { first, rest } => {
            expression_with(first, visit);
            for (_, e) in rest {
                expression_with(e, visit);
            }
        }
        ExprKind::Call { args, .. }
        | ExprKind::Create { args, .. }
        | ExprKind::ListLit(args) => {
            for e in args {
                expression_with(e, visit);
            }
        }
        ExprKind::Range { start, end } => {
            expression_with(start, visit);
            if let Some(end) = end {
                expression_with(end, visit);
            }
        }
        ExprKind::CallValue { callee: base, args }
        | ExprKind::MethodCall { base, args, .. } => {
            expression_with(base, visit);
            for e in args {
                expression_with(e, visit);
            }
        }
        ExprKind::Maybe { base, .. } => expression_with(base, visit),
        ExprKind::VariantLit { base, fields, .. } => {
            expression_with(base, visit);
            for (_, _, e) in fields {
                expression_with(e, visit);
            }
        }
        ExprKind::StructLit { fields, .. } => {
            for (_, _, e) in fields {
                expression_with(e, visit);
            }
        }
        ExprKind::OrReturn { base } => expression_with(base, visit),
        ExprKind::Arena(a) => {
            expression_with(&a.cap, visit);
            expression_with(&a.site, visit);
            statements_with(&a.body.statements, visit);
        }
        ExprKind::Fn(f) => statements_with(&f.function.body.statements, visit),
        ExprKind::Block(b) => statements_with(&b.statements, visit),
        ExprKind::ChainCall { base, block, .. } => {
            expression_with(base, visit);
            statements_with(&block.body.statements, visit);
        }
        ExprKind::SearchCall { base, head, .. } => {
            expression_with(base, visit);
            match &**head {
                SearchHead::Arg(e) => expression_with(e, visit),
                SearchHead::Pattern { pattern, .. } => {
                    pattern.visit_exprs(&mut |e| {
                        expression_with(e, visit)
                    });
                }
                SearchHead::Bind { pattern, cond, .. } => {
                    pattern.visit_exprs(&mut |e| {
                        expression_with(e, visit)
                    });
                    expression_with(cond, visit);
                }
            }
        }
        ExprKind::Match(m) => {
            expression_with(&m.scrutinee, visit);
            for arm in &m.arms {
                arm.pattern
                    .visit_exprs(&mut |e| expression_with(e, visit));
                expression_with(&arm.value, visit);
            }
        }
        ExprKind::Int(_)
        | ExprKind::Dec(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Char(_)
        | ExprKind::Name(_)
        | ExprKind::Empty => {}
    }
}
