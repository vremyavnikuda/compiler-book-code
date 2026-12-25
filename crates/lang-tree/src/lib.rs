use lang_diagnostics::{FileId, Span};

mod resolution;
pub mod text_show;
pub mod walk;
pub use resolution::{
    writes_binding, BindingId,
    BindingInfo,
    BindingKind, Resolution, ScopeId, ScopeInfo,
};

mod type_expr;
pub use type_expr::{TypeExpr, TypeExprKind, parse_canonical};

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct Program {
    pub functions: Vec<Function>,
    pub enums: Vec<EnumDecl>,
    pub types: Vec<TypeDecl>,
    pub uses: Vec<UseDecl>,
    pub imported_files: Vec<FileId>,
    pub tests: Vec<TestDecl>,
    pub consts: Vec<ConstDecl>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ConstDecl {
    pub vis: Vis,
    pub name: String,
    pub name_span: Span,
    pub ty: TypeExpr,
    pub value: Expr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TestDecl {
    pub kind: TestKind,
    pub name: String,
    pub name_span: Span,
    pub body: Block,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TestKind {
    Test,
    Scenario,
}

impl TestKind {
    pub fn word(self) -> &'static str {
        match self {
            TestKind::Test => "test",
            TestKind::Scenario => "scenario",
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum Vis {
    #[default]
    Unspecified,
    Public,
    Private,
}

impl Vis {
    pub fn is_public(self) -> bool {
        self == Self::Public
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct UseDecl {
    pub path: Vec<String>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TypeDecl {
    pub vis: Vis,
    pub kind: TypeKind,
    pub name: String,
    pub name_span: Span,
    pub generics: Vec<(String, Span)>,
    pub fields: Vec<Field>,
    pub make: Option<Make>,
    pub methods: Vec<Method>,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TypeKind {
    Struct,
    Entity,
    Cell,
}

impl TypeKind {
    pub fn word(self) -> &'static str {
        match self {
            TypeKind::Struct => "struct",
            TypeKind::Entity => "entity",
            TypeKind::Cell => "cell",
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Field {
    pub vis: Vis,
    pub name: String,
    pub name_span: Span,
    pub is_mut: bool,
    pub ty: TypeExpr,
    pub default: Option<Expr>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Make {
    pub vis: Vis,
    pub params: Vec<Param>,
    pub result: Option<TypeExpr>,
    pub effects: Option<Vec<(String, Span)>>,
    pub body: Block,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Method {
    pub vis: Vis,
    pub name: String,
    pub name_span: Span,
    pub params: Vec<Param>,
    pub result: Option<TypeExpr>,
    pub writes: bool,
    pub atomic: bool,
    pub effects: Option<Vec<(String, Span)>>,
    pub body: Block,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct EnumDecl {
    pub vis: Vis,
    pub name: String,
    pub name_span: Span,
    pub variants: Vec<Variant>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Variant {
    pub name: String,
    pub name_span: Span,
    pub fields: Vec<Field>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct GenericParam {
    pub name: String,
    pub span: Span,
    pub kind: GenericParamKind,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum GenericParamKind {
    Type { bounds: Vec<Bound> },
    Contract,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Capability {
    Ordered,
    Equatable,
    Copyable,
    Printable,
}

impl Capability {
    pub fn word(self) -> &'static str {
        match self {
            Capability::Ordered => "ordered",
            Capability::Equatable => "equatable",
            Capability::Copyable => "copyable",
            Capability::Printable => "printable",
        }
    }

    pub fn named(word: &str) -> Option<Capability> {
        match word {
            "ordered" => Some(Capability::Ordered),
            "equatable" => Some(Capability::Equatable),
            "copyable" => Some(Capability::Copyable),
            "printable" => Some(Capability::Printable),
            _ => None,
        }
    }

    fn bit(self) -> u8 {
        match self {
            Capability::Ordered => 1,
            Capability::Equatable => 2,
            Capability::Copyable => 4,
            Capability::Printable => 8,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct Caps(u8);

impl Caps {
    pub const NONE: Caps = Caps(0);

    pub fn has(self, capability: Capability) -> bool {
        self.0 & capability.bit() != 0
    }

    pub fn with(self, capability: Capability) -> Caps {
        Caps(self.0 | capability.bit()).elaborate()
    }

    pub fn elaborate(self) -> Caps {
        if self.has(Capability::Ordered) {
            Caps(self.0 | Capability::Equatable.bit())
        } else {
            self
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Bound {
    pub capability: Capability,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Function {
    pub vis: Vis,
    pub name: String,
    pub effects: Option<Vec<(String, Span)>>,
    pub requires: Vec<Expr>,
    pub generics: Vec<GenericParam>,
    pub name_span: Span,
    pub params: Vec<Param>,
    pub result: Option<TypeExpr>,
    pub body: Block,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Anonymous {
    pub captures: Vec<Capture>,
    pub function: Function,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Capture {
    pub name: String,
    pub source: String,
    pub name_span: Span,
    pub copy: bool,
    pub span: Span,
}

impl Anonymous {
    pub fn lifted(&self) -> Function {
        self.function.clone()
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Param {
    pub name: String,
    pub name_span: Span,
    pub is_mut: bool,
    pub ty: TypeExpr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Block {
    pub statements: Vec<Stmt>,
    pub span: Span,
    pub tail: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Stmt {
    Let(LetStmt),
    Expr(Expr),
    Fn(Box<Function>),
    If(IfStmt),
    While(WhileStmt),
    For(ForStmt),
    Break(Span),
    Continue(Span),
    Assign(AssignStmt),
    Return(ReturnStmt),
    Discard(Expr),
    Drain(Expr),
    Emit(Expr),
    Assert(Expr),
    Invariant(Expr),
    Post(Expr),
    Undo(Block),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct LetStmt {
    pub name: String,
    pub name_span: Span,
    pub is_mut: bool,
    pub is_shadow: bool,
    pub ty: TypeExpr,
    pub value: Expr,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Expr {
    pub kind: ExprKind,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ExprKind {
    Int(String),
    Dec(String),
    Float(String),
    Bool(bool),
    Char(char),
    Str(Vec<StrPart>),
    Name(String),
    Unary {
        op: UnOp,
        value: Box<Expr>,
    },
    MethodCall {
        base: Box<Expr>,
        name: String,
        name_span: Span,
        args: Vec<Expr>,
    },
    VariantLit {
        base: Box<Expr>,
        variant: String,
        variant_span: Span,
        generic_args: Vec<TypeExpr>,
        fields: Vec<(String, Span, Expr)>,
    },
    Within {
        at: Box<Expr>,
        list: Box<Expr>,
    },
    Create {
        name: String,
        args: Vec<Expr>,
    },
    Arena(Box<ArenaExpr>),
    Block(Box<Block>),
    ChainCall {
        base: Box<Expr>,
        op: ChainOp,
        op_span: Span,
        block: Box<InlineBlock>,
    },
    SearchCall {
        base: Box<Expr>,
        op: SearchOp,
        op_span: Span,
        head: Box<SearchHead>,
    },
    Index {
        base: Box<Expr>,
        at: Box<Expr>,
    },
    ListLit(Vec<Expr>),
    Range {
        start: Box<Expr>,
        end: Option<Box<Expr>>,
    },
    StructLit {
        name: String,
        generic_args: Vec<TypeExpr>,
        fields: Vec<(String, Span, Expr)>,
    },
    Binary {
        op: BinOp,
        left: Box<Expr>,
        right: Box<Expr>,
    },
    Chain {
        first: Box<Expr>,
        rest: Vec<(BinOp, Expr)>,
    },
    Call {
        callee: String,
        generic_args: Vec<TypeExpr>,
        args: Vec<Expr>,
    },
    CallValue {
        callee: Box<Expr>,
        args: Vec<Expr>,
    },
    Fn(Box<Anonymous>),
    Match(MatchExpr),
    Empty,
    Member {
        base: Box<Expr>,
        name: String,
        name_span: Span,
        path: bool,
    },
    Maybe {
        base: Box<Expr>,
        name: String,
        name_span: Span,
    },
    OrReturn { base: Box<Expr> },
    Ask(Box<Expr>),
}

impl Expr {
    pub fn call_head(name: &str, span: Span) -> Self {
        Self {
            kind: ExprKind::Name(name.to_owned()),
            span: Span::new(span.file, span.start, span.start + name.len() as u32),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct InlineBlock {
    pub params: Vec<(String, Span)>,
    pub body: Block,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ChainOp {
    Then,
    When,
    OrElse,
}

impl ChainOp {
    pub const ALL: [ChainOp; 3] =
        [ChainOp::Then, ChainOp::When, ChainOp::OrElse];

    pub fn name(self) -> &'static str {
        match self {
            ChainOp::Then => "then",
            ChainOp::When => "when",
            ChainOp::OrElse => "or_else",
        }
    }

    pub fn from_name(name: &str) -> Option<ChainOp> {
        ChainOp::ALL.into_iter().find(|op| op.name() == name)
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SearchOp {
    Find,
    Any,
    Count,
}

impl SearchOp {
    pub const ALL: [SearchOp; 3] =
        [SearchOp::Find, SearchOp::Any, SearchOp::Count];

    pub fn name(self) -> &'static str {
        match self {
            SearchOp::Find => "find",
            SearchOp::Any => "any",
            SearchOp::Count => "count",
        }
    }

    pub fn from_name(name: &str) -> Option<SearchOp> {
        SearchOp::ALL.into_iter().find(|op| op.name() == name)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum SearchHead {
    Arg(Expr),
    Pattern {
        pattern: Pattern,
        span: Span,
    },
    Bind {
        pattern: Pattern,
        pattern_span: Span,
        cond: Box<Expr>,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StrPart {
    Text(String),
    Expr(Expr),
    Why(Span),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnOp {
    Neg,
    Not,
    Addr,
    AddrMut,
    Deref,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BinOp {
    Add,
    Sub,
    Mul,
    Div,
    Rem,
    Shl,
    Shr,
    BitAnd,
    BitXor,
    BitOr,
    And,
    Or,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
}

impl BinOp {
    pub fn direction(self) -> Option<bool> {
        match self {
            BinOp::Lt | BinOp::Le => Some(true),
            BinOp::Gt | BinOp::Ge => Some(false),
            _ => None,
        }
    }

    pub fn from_method(name: &str) -> Option<BinOp> {
        Some(match name {
            "add" => BinOp::Add,
            "sub" => BinOp::Sub,
            "mul" => BinOp::Mul,
            "div" => BinOp::Div,
            "rem" => BinOp::Rem,
            "shl" => BinOp::Shl,
            "shr" => BinOp::Shr,
            _ => return None,
        })
    }

    pub fn name(self) -> &'static str {
        match self {
            BinOp::Add => "+",
            BinOp::Sub => "-",
            BinOp::Mul => "*",
            BinOp::Div => "/",
            BinOp::Rem => "%",
            BinOp::Shl => "<<",
            BinOp::Shr => ">>",
            BinOp::BitAnd => "&",
            BinOp::BitXor => "^",
            BinOp::BitOr => "|",
            BinOp::And => "&&",
            BinOp::Or => "||",
            BinOp::Eq => "==",
            BinOp::Ne => "!=",
            BinOp::Lt => "<",
            BinOp::Le => "<=",
            BinOp::Gt => ">",
            BinOp::Ge => ">=",
        }
    }
}

impl Stmt {
    pub fn span(&self) -> Span {
        match self {
            Stmt::Let(l) => l.name_span.to(l.value.span),
            Stmt::Expr(e) => e.span,
            Stmt::Fn(f) => f.name_span.to(f.body.span),
            Stmt::If(i) => i.cond.span,
            Stmt::While(w) => w.cond.span,
            Stmt::Undo(b) => b.span,
            Stmt::For(f) => f.name_span.to(f.source.span),
            Stmt::Break(s) | Stmt::Continue(s) => *s,
            Stmt::Assign(a) => a.name_span.to(a.value.span),
            Stmt::Return(r) => r.span,
            Stmt::Discard(e)
            | Stmt::Post(e)
            | Stmt::Drain(e)
            | Stmt::Emit(e)
            | Stmt::Assert(e)
            | Stmt::Invariant(e) => e.span,
        }
    }
}

pub fn print_tree(program: &Program) -> String {
    let mut out = String::new();
    for f in &program.functions {
        out.push_str(&format!("{} {}\n", "function", f.name));
        for p in &f.params {
            out.push_str(&format!(
                "  {} {} as {}\n",
                "parameter", p.name, p.ty
            ));
        }
        for s in &f.body.statements {
            print_stmt(s, 1, &mut out);
        }
    }
    out
}

fn print_stmt(s: &Stmt, depth: usize, out: &mut String) {
    let pad = "  ".repeat(depth);
    match s {
        Stmt::Let(l) => {
            let m = if l.is_mut { " mut" } else { "" };
            out.push_str(&format!(
                "{pad}{}{m} {} as {}\n",
                "variable", l.name, l.ty
            ));
            print_expr(&l.value, depth + 1, out);
        }
        Stmt::Expr(e) => print_expr(e, depth, out),
        Stmt::Fn(f) => {
            out.push_str(&format!("{pad}{} {}\n", "function", f.name));
            for p in &f.params {
                out.push_str(&format!(
                    "{pad}  {} {} as {}\n",
                    "parameter", p.name, p.ty
                ));
            }
            for s in &f.body.statements {
                print_stmt(s, depth + 1, out);
            }
        }
        Stmt::If(i) => {
            out.push_str(&format!("{pad}{}\n", "if"));
            print_expr(&i.cond, depth + 1, out);
            out.push_str(&format!("{pad}  {}\n", "then"));
            for s in &i.then_block.statements {
                print_stmt(s, depth + 2, out);
            }
            if let Some(b) = &i.else_block {
                out.push_str(&format!("{pad}  {}\n", "else"));
                for s in &b.statements {
                    print_stmt(s, depth + 2, out);
                }
            }
        }
        Stmt::While(w) => {
            out.push_str(&format!("{pad}{}\n", "while"));
            print_expr(&w.cond, depth + 1, out);
            for s in &w.body.statements {
                print_stmt(s, depth + 1, out);
            }
        }
        Stmt::Undo(b) => {
            out.push_str(&format!("{pad}{}\n", "undo"));
            for s in &b.statements {
                print_stmt(s, depth + 1, out);
            }
        }
        Stmt::For(f) => {
            out.push_str(&format!("{pad}{} {}\n", "for", f.name));
            print_expr(&f.source, depth + 1, out);
            for s in &f.body.statements {
                print_stmt(s, depth + 1, out);
            }
        }
        Stmt::Assign(a) => {
            if let Some(ptr) = &a.deref {
                out.push_str(&format!("{pad}{} *\n", "assign"));
                print_expr(ptr, depth + 1, out);
            } else {
                out.push_str(&format!(
                    "{pad}{} {}\n",
                    "assign", a.name
                ));
            }
            print_expr(&a.value, depth + 1, out);
        }
        Stmt::Discard(e) => {
            out.push_str(&format!("{pad}{}\n", "discard"));
            print_expr(e, depth + 1, out);
        }
        Stmt::Post(e) => {
            out.push_str(&format!("{pad}{}\n", "post"));
            print_expr(e, depth + 1, out);
        }
        Stmt::Drain(e) => {
            out.push_str(&format!("{pad}{}\n", "drain"));
            print_expr(e, depth + 1, out);
        }
        Stmt::Emit(e) => {
            out.push_str(&format!("{pad}{}\n", "emit"));
            print_expr(e, depth + 1, out);
        }
        Stmt::Assert(e) => {
            out.push_str(&format!("{pad}{}\n", "assert"));
            print_expr(e, depth + 1, out);
        }
        Stmt::Invariant(e) => {
            out.push_str(&format!("{pad}{}\n", "invariant"));
            print_expr(e, depth + 1, out);
        }
        Stmt::Return(r) => {
            out.push_str(&format!("{pad}{}\n", "return"));
            if let Some(v) = &r.value {
                print_expr(v, depth + 1, out);
            }
        }
        Stmt::Break(_) => {
            out.push_str(&format!("{pad}{}\n", "break"))
        }
        Stmt::Continue(_) => {
            out.push_str(&format!("{pad}{}\n", "continue"))
        }
    }
}

fn print_expr(e: &Expr, depth: usize, out: &mut String) {
    let pad = "  ".repeat(depth);
    match &e.kind {
        ExprKind::Int(v) => {
            out.push_str(&format!("{pad}{} {v}\n", "int"))
        }
        ExprKind::Dec(v) => {
            out.push_str(&format!("{pad}{} {v}\n", "decimal"))
        }
        ExprKind::Float(v) => {
            out.push_str(&format!("{pad}{} {v}\n", "float"))
        }
        ExprKind::Bool(v) => {
            out.push_str(&format!("{pad}{} {v}\n", "bool"))
        }
        ExprKind::Char(v) => {
            out.push_str(&format!("{pad}{} {v:?}\n", "char"))
        }
        ExprKind::Name(v) => {
            out.push_str(&format!("{pad}{} {v}\n", "name"))
        }
        ExprKind::Empty => {
            out.push_str(&format!("{pad}{}\n", "empty"))
        }
        ExprKind::Member { base, name, .. } => {
            out.push_str(&format!("{pad}{} {name}\n", "member"));
            print_expr(base, depth + 1, out);
        }
        ExprKind::Maybe { base, name, .. } => {
            let said = "through empty";
            out.push_str(&format!("{pad}{said} {name}\n"));
            print_expr(base, depth + 1, out);
        }
        ExprKind::MethodCall {
            base, name, args, ..
        } => {
            out.push_str(&format!("{pad}{} {name}\n", "method"));
            print_expr(base, depth + 1, out);
            for a in args {
                print_expr(a, depth + 1, out);
            }
        }
        ExprKind::VariantLit {
            variant, fields, ..
        } => {
            out.push_str(&format!("{pad}{} {variant}\n", "variant"));
            for (field, _, value) in fields {
                out.push_str(&format!("{pad}  {} {field}\n", "field"));
                print_expr(value, depth + 2, out);
            }
        }
        ExprKind::Create { name, args } => {
            out.push_str(&format!(
                "{pad}{} {name}
",
                "create"
            ));
            for a in args {
                print_expr(a, depth + 1, out);
            }
        }
        ExprKind::Arena(a) => {
            out.push_str(&format!(
                "{pad}{} {}
",
                "arena", a.binding
            ));
            print_expr(&a.cap, depth + 1, out);
            print_expr(&a.site, depth + 1, out);
            for st in &a.body.statements {
                print_stmt(st, depth + 1, out);
            }
        }
        ExprKind::Block(b) => {
            out.push_str(&format!("{pad}{}
", "block"));
            for st in &b.statements {
                print_stmt(st, depth + 1, out);
            }
        }
        ExprKind::ChainCall {
            base, op, block, ..
        } => {
            let names: Vec<&str> =
                block.params.iter().map(|(n, _)| n.as_str()).collect();
            out.push_str(&format!(
                "{pad}{} {} |{}|\n",
                "step",
                op.name(),
                names.join(", ")
            ));
            print_expr(base, depth + 1, out);
            for st in &block.body.statements {
                print_stmt(st, depth + 1, out);
            }
        }
        ExprKind::SearchCall {
            base, op, head, ..
        } => {
            out.push_str(&format!("{pad}{} {}\n", "search", op.name()));
            print_expr(base, depth + 1, out);
            match &**head {
                SearchHead::Arg(e) => print_expr(e, depth + 1, out),
                SearchHead::Pattern { pattern, .. } => {
                    print_pattern(pattern, depth + 1, out);
                }
                SearchHead::Bind { pattern, cond, .. } => {
                    out.push_str(&format!("{pad}  {}\n", "slot"));
                    print_pattern(pattern, depth + 2, out);
                    print_expr(cond, depth + 2, out);
                }
            }
        }
        ExprKind::Within { at, list } => {
            out.push_str(&format!("{pad}{}\n", "within"));
            print_expr(at, depth + 1, out);
            print_expr(list, depth + 1, out);
        }
        ExprKind::Index { base, at } => {
            out.push_str(&format!("{pad}{}\n", "at"));
            print_expr(base, depth + 1, out);
            print_expr(at, depth + 1, out);
        }
        ExprKind::ListLit(items) => {
            out.push_str(&format!("{pad}{}\n", "list"));
            for item in items {
                print_expr(item, depth + 1, out);
            }
        }
        ExprKind::Range { start, end } => {
            out.push_str(&format!("{pad}{}\n", "range"));
            print_expr(start, depth + 1, out);
            if let Some(end) = end {
                print_expr(end, depth + 1, out);
            }
        }
        ExprKind::StructLit { name, fields, .. } => {
            out.push_str(&format!(
                "{pad}{} {name}\n",
                "record"
            ));
            for (field, _, value) in fields {
                out.push_str(&format!("{pad}  {} {field}\n", "field"));
                print_expr(value, depth + 2, out);
            }
        }
        ExprKind::Ask(inner) => {
            out.push_str(&format!("{pad}{}\n", "ask"));
            print_expr(inner, depth + 1, out);
        }
        ExprKind::OrReturn { base } => {
            out.push_str(&format!("{pad}{}\n", "or return"));
            print_expr(base, depth + 1, out);
        }
        ExprKind::Str(parts) => {
            out.push_str(&format!("{pad}{}\n", "string"));
            for p in parts {
                match p {
                    StrPart::Text(t) => out.push_str(&format!(
                        "{pad}  {} {t:?}\n",
                        "text"
                    )),
                    StrPart::Expr(x) => print_expr(x, depth + 1, out),
                    StrPart::Why(_) => {
                        out.push_str(&format!("{pad}  {}
", "why"))
                    }
                }
            }
        }
        ExprKind::Unary { op, value } => {
            let name = match op {
                UnOp::Neg => "-",
                UnOp::Not => "!",
                UnOp::Addr => "&",
                UnOp::AddrMut => "&mut",
                UnOp::Deref => "*",
            };
            out.push_str(&format!("{pad}{} {name}\n", "unary"));
            print_expr(value, depth + 1, out);
        }
        ExprKind::Binary { op, left, right } => {
            out.push_str(&format!(
                "{pad}{} {}\n",
                "binary",
                op.name()
            ));
            print_expr(left, depth + 1, out);
            print_expr(right, depth + 1, out);
        }
        ExprKind::Chain { first, rest } => {
            out.push_str(&format!("{pad}{}\n", "chain"));
            print_expr(first, depth + 1, out);
            for (op, e) in rest {
                out.push_str(&format!(
                    "{pad}  {} {}\n",
                    "link",
                    op.name()
                ));
                print_expr(e, depth + 2, out);
            }
        }
        ExprKind::Call { callee, args, .. } => {
            out.push_str(&format!("{pad}{} {callee}\n", "call"));
            for a in args {
                print_expr(a, depth + 1, out);
            }
        }
        ExprKind::CallValue { callee, args } => {
            out.push_str(&format!("{pad}call-value\n"));
            print_expr(callee, depth + 1, out);
            for a in args {
                print_expr(a, depth + 1, out);
            }
        }
        ExprKind::Fn(f) => {
            let mut head = String::from("function");
            if !f.captures.is_empty() {
                let names: Vec<String> = f
                    .captures
                    .iter()
                    .map(|c| {
                        if c.copy {
                            format!("{}.copy()", c.name)
                        } else {
                            c.name.clone()
                        }
                    })
                    .collect();
                head.push_str(&format!(" capture({})", names.join(", ")));
            }
            let params: Vec<String> = f
                .function
                .params
                .iter()
                .map(|p| {
                    let m = if p.is_mut { "mut " } else { "" };
                    format!("{} as {m}{}", p.name, p.ty)
                })
                .collect();
            head.push_str(&format!(" ({})", params.join(", ")));
            if let Some(result) = &f.function.result {
                head.push_str(&format!(" as {result}"));
            }
            out.push_str(&format!("{pad}{head}\n"));
            for st in &f.function.body.statements {
                print_stmt(st, depth + 1, out);
            }
        }
        ExprKind::Match(m) => {
            out.push_str(&format!("{pad}{}\n", "match"));
            print_expr(&m.scrutinee, depth + 1, out);
            for arm in &m.arms {
                print_pattern(&arm.pattern, depth + 1, out);
                print_expr(&arm.value, depth + 2, out);
            }
        }
    }
}

fn print_pattern(pattern: &Pattern, depth: usize, out: &mut String) {
    let pad = "  ".repeat(depth);
    match pattern {
        Pattern::Wildcard => out.push_str(&format!("{pad}{}\n", "else")),
        Pattern::Absent(_) => {
            out.push_str(&format!("{pad}{}\n", "absent"))
        }
        Pattern::Typed { name, ty, .. } => {
            out.push_str(&format!("{pad}{} {name} as {ty}\n", "typed"))
        }
        Pattern::Bind { name, .. } => {
            out.push_str(&format!("{pad}bind {name}\n"))
        }
        Pattern::Range { start, end, .. } => {
            out.push_str(&format!("{pad}range\n"));
            print_expr(start, depth + 1, out);
            if let Some(end) = end {
                print_expr(end, depth + 1, out);
            }
        }
        Pattern::Record { name, fields, rest, .. } => {
            out.push_str(&format!("{pad}record {name} rest={rest}\n"));
            for f in fields {
                print_pattern(&f.pattern, depth + 1, out);
            }
        }
        Pattern::VariantWith { variant, args, .. } => {
            out.push_str(&format!("{pad}{} {variant}\n", "variant"));
            for a in args {
                print_pattern(a, depth + 1, out);
            }
        }
        Pattern::Literal(v) => {
            out.push_str(&format!("{pad}{}\n", "pattern"));
            print_expr(v, depth + 1, out);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn hello() -> Program {
        let at = Span::new(0, 0, 0);
        let text = StrPart::Text("Привет".to_string());
        let arg = Expr {
            kind: ExprKind::Str(vec![text]),
            span: at,
        };
        let call = ExprKind::Call {
            callee: "print".to_string(),
            generic_args: Vec::new(),
            args: vec![arg],
        };
        Program {
            functions: vec![Function {
                vis: Vis::Unspecified,
                name: "main".to_string(),
                effects: None,
                requires: Vec::new(),
                generics: Vec::new(),
                name_span: at,
                params: Vec::new(),
                result: None,
                body: Block {
                    statements: vec![Stmt::Expr(Expr {
                        kind: call,
                        span: at,
                    })],
                    span: at,
                    tail: false,
                },
            }],
            enums: Vec::new(),
            types: Vec::new(),
            uses: Vec::new(),
            imported_files: Vec::new(),
            tests: Vec::new(),
            consts: Vec::new(),
        }
    }

    #[test]
    fn printed_tree_shows_nesting_by_indent() {
        assert_eq!(
            print_tree(&hello()),
            concat!(
                "function main\n",
                "  call print\n",
                "    string\n",
                "      text \"Привет\"\n",
            )
        );
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Numeric {
    Int { bits: u32, signed: bool },
    Float(u32),
    Decimal,
}

impl Numeric {
    pub fn from_method(name: &str) -> Option<Numeric> {
        let int = |bits, signed| Numeric::Int { bits, signed };
        Some(match name {
            "to_i8" => int(8, true),
            "to_i16" => int(16, true),
            "to_i32" => int(32, true),
            "to_i64" => int(64, true),
            "to_i128" => int(128, true),
            "to_u8" => int(8, false),
            "to_u16" => int(16, false),
            "to_u32" => int(32, false),
            "to_u64" => int(64, false),
            "to_f32" => Numeric::Float(32),
            "to_f64" => Numeric::Float(64),
            "to_decimal" => Numeric::Decimal,
            _ => return None,
        })
    }

    pub fn reaches(self, from: Numeric) -> bool {
        !matches!(
            (from, self),
            (Numeric::Float(_) | Numeric::Decimal, Numeric::Decimal)
        )
    }

    pub fn holds(self, from: Numeric) -> bool {
        match (from, self) {
            (
                Numeric::Int { bits: a, signed: sa },
                Numeric::Int { bits: b, signed: sb },
            ) => (sa == sb && a <= b) || (!sa && sb && a < b),
            (Numeric::Int { .. }, _) => true,
            (Numeric::Float(a), Numeric::Float(b)) => a <= b,
            (Numeric::Decimal, Numeric::Float(_)) => true,
            _ => false,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct IfStmt {
    pub cond: Expr,
    pub then_block: Block,
    pub else_block: Option<Block>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct WhileStmt {
    pub cond: Expr,
    pub body: Block,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct AssignStmt {
    pub name: String,
    pub name_span: Span,
    pub deref: Option<Box<Expr>>,
    pub path: Vec<Step>,
    pub op: Option<BinOp>,
    pub ends: Vec<Span>,
    pub value: Expr,
}

impl AssignStmt {
    pub fn place_span(&self) -> Span {
        match self.ends.last() {
            Some(end) => self.name_span.to(*end),
            None => self.name_span,
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Step {
    Field(String, Span),
    Index(Expr),
}

impl Step {
    pub fn span(&self) -> Span {
        match self {
            Step::Field(_, span) => *span,
            Step::Index(e) => e.span,
        }
    }
}

pub fn as_place(e: &Expr) -> Option<(String, Span, Vec<Step>)> {
    match &e.kind {
        ExprKind::Name(name) => Some((name.clone(), e.span, Vec::new())),
        ExprKind::Member {
            base,
            name,
            name_span,
            ..
        } => {
            let (root, at, mut path) = as_place(base)?;
            path.push(Step::Field(name.clone(), *name_span));
            Some((root, at, path))
        }
        ExprKind::Index { base, at } => {
            let (root, root_at, mut path) = as_place(base)?;
            path.push(Step::Index((**at).clone()));
            Some((root, root_at, path))
        }
        _ => None,
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ForStmt {
    pub name: String,
    pub name_span: Span,
    pub source: Expr,
    pub body: Block,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReturnStmt {
    pub value: Option<Expr>,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct MatchExpr {
    pub scrutinee: Box<Expr>,
    pub arms: Vec<Arm>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Arm {
    pub pattern: Pattern,
    pub value: Expr,
    pub span: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Pattern {
    Literal(Expr),
    Range {
        start: Box<Expr>,
        end: Option<Box<Expr>>,
        span: Span,
    },
    Wildcard,
    Bind {
        name: String,
        span: Span,
    },
    Record {
        name: String,
        name_span: Span,
        fields: Vec<FieldPattern>,
        rest: bool,
        span: Span,
    },
    VariantWith {
        base: Expr,
        variant: String,
        variant_span: Span,
        args: Vec<Pattern>,
    },
    Absent(Span),
    Typed {
        name: String,
        name_span: Span,
        ty: TypeExpr,
    },
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FieldPattern {
    pub name: String,
    pub name_span: Span,
    pub pattern: Pattern,
}

pub fn pattern_span(pattern: &Pattern) -> Option<Span> {
    match pattern {
        Pattern::Literal(e) => Some(e.span),
        Pattern::Range { span, .. }
        | Pattern::Bind { span, .. }
        | Pattern::Record { span, .. }
        | Pattern::Absent(span) => Some(*span),
        Pattern::VariantWith { variant_span, .. } => {
            Some(*variant_span)
        }
        Pattern::Typed { name_span, .. } => Some(*name_span),
        Pattern::Wildcard => None,
    }
}

impl Pattern {
    pub fn bindings(&self) -> Vec<(String, Span)> {
        let mut out = Vec::new();
        self.collect_bindings(&mut out);
        out
    }

    pub fn collect_bindings(&self, out: &mut Vec<(String, Span)>) {
        match self {
            Pattern::Bind { name, span } => {
                out.push((name.clone(), *span));
            }
            Pattern::Record { fields, .. } => {
                for f in fields {
                    f.pattern.collect_bindings(out);
                }
            }
            Pattern::VariantWith { args, .. } => {
                for a in args {
                    a.collect_bindings(out);
                }
            }
            Pattern::Typed {
                name, name_span, ..
            } => out.push((name.clone(), *name_span)),
            Pattern::Literal(_)
            | Pattern::Range { .. }
            | Pattern::Wildcard
            | Pattern::Absent(_) => {}
        }
    }

    pub fn is_irrefutable(&self) -> bool {
        match self {
            Pattern::Wildcard | Pattern::Bind { .. } => true,
            Pattern::Record { .. }
            | Pattern::VariantWith { .. }
            | Pattern::Literal(_)
            | Pattern::Range { .. }
            | Pattern::Absent(_)
            | Pattern::Typed { .. } => false,
        }
    }

    pub fn visit_exprs<'a>(&'a self, f: &mut dyn FnMut(&'a Expr)) {
        match self {
            Pattern::Literal(e) => f(e),
            Pattern::Range { start, end, .. } => {
                f(start);
                if let Some(end) = end {
                    f(end);
                }
            }
            Pattern::Record { fields, .. } => {
                for field in fields {
                    field.pattern.visit_exprs(f);
                }
            }
            Pattern::VariantWith { base, args, .. } => {
                f(base);
                for arg in args {
                    arg.visit_exprs(f);
                }
            }
            Pattern::Wildcard
            | Pattern::Bind { .. }
            | Pattern::Absent(_)
            | Pattern::Typed { .. } => {}
        }
    }

    pub fn visit_exprs_mut(&mut self, f: &mut dyn FnMut(&mut Expr)) {
        match self {
            Pattern::Literal(e) => f(e),
            Pattern::Range { start, end, .. } => {
                f(start);
                if let Some(end) = end {
                    f(end);
                }
            }
            Pattern::Record { fields, .. } => {
                for field in fields {
                    field.pattern.visit_exprs_mut(f);
                }
            }
            Pattern::VariantWith { base, args, .. } => {
                f(base);
                for arg in args {
                    arg.pattern_visit_mut(f);
                }
            }
            Pattern::Wildcard
            | Pattern::Bind { .. }
            | Pattern::Absent(_)
            | Pattern::Typed { .. } => {}
        }
    }

    fn pattern_visit_mut(&mut self, f: &mut dyn FnMut(&mut Expr)) {
        self.visit_exprs_mut(f);
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ArenaExpr {
    pub cap: Expr,
    pub site: Expr,
    pub binding: String,
    pub binding_span: Span,
    pub body: Block,
}
