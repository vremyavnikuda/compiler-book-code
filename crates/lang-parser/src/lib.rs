use lang_diagnostics::{Diagnostic, Sink, SourceFile, Span, codes};
use lang_lexer::{Keyword, Lexer, StrPart as LexPart, Token, TokenKind};
use lang_tree::{
    Anonymous, ArenaExpr, Arm, AssignStmt, BinOp, Block, Bound, Capture,
    Capability, ChainOp,
    ConstDecl,
    EnumDecl, Expr, ExprKind, Field, FieldPattern, ForStmt, Function,
    GenericParam, GenericParamKind,
    IfStmt, InlineBlock, LetStmt, Make, MatchExpr, Method, Param,
    Pattern, Program, ReturnStmt, SearchHead, SearchOp, Step, Stmt,
    StrPart, TestDecl, TestKind, TypeDecl, TypeExpr, TypeExprKind,
    TypeKind, UnOp, UseDecl, Variant, Vis, WhileStmt,
};

pub fn parse(tokens: Vec<Token>, sink: &mut Sink) -> Program {
    parser(tokens, sink).program()
}

fn parser(tokens: Vec<Token>, sink: &mut Sink) -> Parser<'_> {
    Parser {
        tokens,
        pos: 0,
        sink,
        depth: 0,
        peak: 0,
        no_struct_lit: false,
        no_bare_block: false,
        in_substitution: false,
        dropped_arm: false,
        tail_ok: false,
        tail_statement: false,
        enclosing: None,
    }
}

pub fn parse_type(source: &str) -> Option<TypeExpr> {
    let mut sink = Sink::new();
    let file = SourceFile::new(0, "", source);
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let mut parser = parser(tokens, &mut sink);
    let ty = parser.type_name("type name")?;
    (parser.at(&TokenKind::Eof) && !sink.has_errors()).then_some(ty)
}

struct Parser<'a> {
    tokens: Vec<Token>,
    pos: usize,
    sink: &'a mut Sink,
    depth: u32,
    peak: u32,
    no_struct_lit: bool,
    no_bare_block: bool,
    in_substitution: bool,
    dropped_arm: bool,
    tail_ok: bool,
    tail_statement: bool,
    enclosing: Option<(String, Vec<String>)>,
}

impl<'a> Parser<'a> {
    fn program(&mut self) -> Program {
        let mut program = Program::default();
        let mut section = None;
        while !self.at(&TokenKind::Eof) {
            if section.is_some() && self.eat(&TokenKind::RBrace) {
                section = None;
                continue;
            }
            let Some(vis) = self.visibility(&mut section, false)
            else {
                continue;
            };
            if !self.top_declaration(&mut program, vis) {
                self.recover_to_declaration(i64::from(
                    section.is_some(),
                ));
            }
        }
        if section.is_some() {
            self.expect(&TokenKind::RBrace, "`}`");
        }
        program
    }

    fn top_declaration(&mut self, p: &mut Program, vis: Vis) -> bool {
        let at = self.peek().span;
        let proof = match self.peek().kind {
            TokenKind::Keyword(Keyword::Test) => Some(TestKind::Test),
            TokenKind::Keyword(Keyword::Scenario) => {
                Some(TestKind::Scenario)
            }
            _ => None,
        };
        if let Some(kind) = proof {
            self.forbid_visibility(vis, at);
            return self
                .test_decl(kind)
                .map(|d| p.tests.push(d))
                .is_some();
        }
        if self.at(&TokenKind::Keyword(Keyword::Use)) {
            self.forbid_visibility(vis, at);
            return self.use_decl().map(|u| p.uses.push(u)).is_some();
        }
        if self.at_word("surface") && self.next_is(&TokenKind::LBrace)
        {
            self.removed(
                at,
                "`surface { ... }` was removed",
                "use `public` or `private` on declarations or \
                 sections",
            );
            self.bump();
            self.skip_braces();
            return true;
        }
        if self.at_word("const") {
            if self.const_follows_a_name() {
                return self
                    .const_decl(vis)
                    .map(|c| p.consts.push(c))
                    .is_some();
            }
            self.sink.push(
                Diagnostic::error(
                    codes::E2016,
                    "`const` before a function is not allowed: \
                     declare an ordinary function with `pure`",
                    at,
                )
                .with_label(
                    "`const` declares a constant, not a \
                             function",
                )
                .with_help("write `pure` on an ordinary function"),
            );
            self.bump();
            return self.function(vis).is_some();
        }
        if self.at_word("struct")
            || self.at_word("entity")
            || self.at_word("cell")
        {
            let made = self.type_decl(vis);
            self.enclosing = None;
            return made.map(|t| p.types.push(t)).is_some();
        }
        if self.at(&TokenKind::Keyword(Keyword::Enum)) {
            return self
                .enum_decl(vis)
                .map(|e| p.enums.push(e))
                .is_some();
        }
        if self.at_word("main") {
            self.forbid_visibility(vis, at);
        }
        self.function(vis).map(|f| p.functions.push(f)).is_some()
    }

    fn visibility(
        &mut self,
        section: &mut Option<Vis>,
        member: bool,
    ) -> Option<Vis> {
        let next = self.tokens.get(self.pos + 1).map(|t| &t.kind);
        let modifier = matches!(next, Some(TokenKind::LBrace))
            || if member {
                matches!(
                    next,
                    Some(TokenKind::Keyword(Keyword::Atomic))
                ) || matches!(next, Some(TokenKind::Ident(n)) if n == "make")
                    || matches!(next, Some(TokenKind::Ident(_)))
                        && self.tokens.get(self.pos + 2).is_some_and(
                            |t| {
                                matches!(
                                    t.kind,
                                    TokenKind::Keyword(Keyword::As)
                                        | TokenKind::LParen
                                )
                            },
                        )
            } else {
                matches!(
                    next,
                    Some(
                        TokenKind::Ident(_)
                            | TokenKind::Keyword(
                                Keyword::Enum
                                    | Keyword::Use
                                    | Keyword::Test
                                    | Keyword::Scenario
                            )
                    )
                )
            };
        let Some(vis) = self.visibility_word().filter(|_| modifier)
        else {
            return Some(section.unwrap_or_default());
        };
        let at = self.bump().span;
        if section.is_some() {
            self.forbid_visibility(vis, at);
            if self.at(&TokenKind::LBrace) {
                self.skip_braces();
                return None;
            }
            return *section;
        }
        if self.eat(&TokenKind::LBrace) {
            *section = Some(vis);
            return None;
        }
        Some(vis)
    }

    fn visibility_word(&self) -> Option<Vis> {
        if self.at_word("public") {
            Some(Vis::Public)
        } else if self.at_word("private") {
            Some(Vis::Private)
        } else {
            None
        }
    }

    fn forbid_visibility(&mut self, vis: Vis, at: Span) {
        if vis != Vis::Unspecified {
            self.sink.push(
                Diagnostic::error(
                    codes::E8015,
                    "a visibility modifier is not allowed here",
                    at,
                )
                .with_note(
                    "put visibility on an eligible declaration \
                            or in a section of its own level",
                ),
            );
        }
    }

    fn skip_braces(&mut self) {
        self.bump();
        let mut depth = 1;
        while depth != 0 && !self.at(&TokenKind::Eof) {
            match self.bump().kind {
                TokenKind::LBrace => depth += 1,
                TokenKind::RBrace => depth -= 1,
                _ => {}
            }
        }
    }

    fn test_decl(&mut self, kind: TestKind) -> Option<TestDecl> {
        self.bump();
        let (name, name_span) = self.ident("check name")?;
        let body = self.block()?;
        Some(TestDecl {
            kind,
            name,
            name_span,
            body,
        })
    }

    fn use_decl(&mut self) -> Option<UseDecl> {
        let start = self.peek().span;
        self.bump();
        let mut path = Vec::new();
        let mut dotted = None;
        loop {
            let (name, at) = self.ident("module name")?;
            path.push(name);
            if self.eat(&TokenKind::ColonColon) {
                continue;
            }
            if self.eat(&TokenKind::Dot) {
                dotted.get_or_insert(at);
                continue;
            }
            break;
        }
        let end = self.expect(&TokenKind::Semi, "`;`")?;
        if let Some(at) = dotted {
            self.removed(
                at.to(end),
                "`use a.b` was removed",
                "a module path is written with `::`: `use a::b;`",
            );
        }
        Some(UseDecl {
            path,
            span: start.to(end),
        })
    }
    fn const_follows_a_name(&self) -> bool {
        let mut at = self.pos + 2;
        if matches!(
            self.tokens.get(at).map(|t| &t.kind),
            Some(TokenKind::Lt)
        ) {
            let mut deep = 0usize;
            while let Some(kind) = self.tokens.get(at).map(|t| &t.kind)
            {
                match kind {
                    TokenKind::Lt => deep += 1,
                    TokenKind::Gt => deep -= 1,
                    TokenKind::Shr => deep = deep.saturating_sub(2),
                    _ => {}
                }
                at += 1;
                if deep == 0 {
                    break;
                }
            }
        }
        !matches!(
            self.tokens.get(at).map(|t| &t.kind),
            Some(TokenKind::LParen)
        )
    }

    fn const_decl(&mut self, vis: Vis) -> Option<ConstDecl> {
        self.bump();
        let (name, name_span) = self.ident("constant name")?;
        self.expect(&TokenKind::Keyword(Keyword::As), "`as`")?;
        let ty = self.type_name("type name")?;
        self.expect(&TokenKind::Eq, "`=`")?;
        let value = self.expression()?;
        self.expect(&TokenKind::Semi, "`;`")?;
        Some(ConstDecl {
            vis,
            name,
            name_span,
            ty,
            value,
        })
    }
    fn function(&mut self, vis: Vis) -> Option<Function> {
        let (name, name_span) = self.ident("function name")?;
        let generics = self.generic_params()?;
        self.expect(&TokenKind::LParen, "`(`")?;
        let params = self.params()?;
        self.expect(&TokenKind::RParen, "`)`")?;
        let result = if self.eat(&TokenKind::Keyword(Keyword::As)) {
            Some(self.result_type()?)
        } else {
            None
        };
        let (effects, requires) = self.effects()?;
        let body = self.body(result.is_some())?;
        Some(Function {
            vis,
            name,
            name_span,
            params,
            generics,
            effects,
            requires,
            result,
            body,
        })
    }

    fn skip_capability_bounds(&mut self) {
        while !self.at(&TokenKind::Comma)
            && !self.at(&TokenKind::Gt)
            && !self.at(&TokenKind::Shr)
            && !self.at(&TokenKind::Eof)
        {
            self.bump();
        }
    }

    fn generic_params(&mut self) -> Option<Vec<GenericParam>> {
        let mut out: Vec<GenericParam> = Vec::new();
        if !self.eat(&TokenKind::Lt) {
            return Some(out);
        }
        loop {
            let (name, span, kind) = if self.eat(&TokenKind::LParen) {
                let (name, span) = self.ident("contract parameter \
                                               name")?;
                self.expect(&TokenKind::RParen, "`)`")?;
                if self.eat(&TokenKind::Colon) {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E2001,
                            "an effect parameter takes no capability \
                             bounds",
                            span,
                        )
                        .with_note(
                            "bounds belong to a type parameter: \
                             `<T: ordered>`",
                        ),
                    );
                    self.skip_capability_bounds();
                }
                (name, span, GenericParamKind::Contract)
            } else {
                let (name, span) = self.ident("type parameter name")?;
                let bounds = if self.eat(&TokenKind::Colon) {
                    self.capabilities(&name)?
                } else {
                    Vec::new()
                };
                (name, span, GenericParamKind::Type { bounds })
            };
            if out.iter().any(|g| g.name == name) {
                self.sink.push(
                    Diagnostic::error(
                        codes::E3003,
                        format!(
                            "`{name}` is already in the family"
                        ),
                        span,
                    )
                    .with_label("this parameter is declared twice")
                    .with_note(
                        "each name in `<...>` stands for one \
                         parameter",
                    ),
                );
            } else {
                out.push(GenericParam { name, span, kind });
            }
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.close_angle()?;
        Some(out)
    }

    fn capabilities(&mut self, name: &str) -> Option<Vec<Bound>> {
        let mut out: Vec<Bound> = Vec::new();
        loop {
            let (word, at) = self.ident("capability name")?;
            let Some(capability) = Capability::named(&word) else {
                self.sink.push(
                    Diagnostic::error(
                        codes::E4002,
                        format!(
                            "`{word}` is not a capability: \
                             ordered, equatable, copyable, printable"
                        ),
                        at,
                    )
                    .with_label("this word is not in the list"),
                );
                if !self.eat(&TokenKind::Plus) {
                    break;
                }
                continue;
            };
            if out.iter().any(|b| b.capability == capability) {
                self.sink.push(
                    Diagnostic::error(
                        codes::E3003,
                        format!(
                            "`{word}` is already a bound on `{name}`"
                        ),
                        at,
                    )
                    .with_label("this capability is written twice")
                    .with_note(
                        "one capability is written once in `<...>`",
                    ),
                );
            } else {
                out.push(Bound { capability });
            }
            if !self.eat(&TokenKind::Plus) {
                break;
            }
        }
        Some(out)
    }

    fn looks_like_anonymous_function(&self) -> bool {
        self.anonymous_at(self.pos)
    }

    fn anonymous_at(&self, open: usize) -> bool {
        if self.tokens.get(open).map(|t| &t.kind)
            != Some(&TokenKind::LParen)
        {
            return false;
        }
        let Some(close) = self.matching(open) else {
            return false;
        };
        if close > open + 1 && !self.params_until(open + 1, close) {
            return false;
        }
        match self.tokens.get(close + 1).map(|t| &t.kind) {
            Some(TokenKind::LBrace) => true,
            Some(TokenKind::Keyword(Keyword::As)) => {
                self.brace_after_type(close + 2)
            }
            Some(TokenKind::LParen) => {
                self.contracts_end(close + 1).is_some_and(|after| {
                    matches!(
                        self.tokens.get(after).map(|t| &t.kind),
                        Some(TokenKind::LBrace)
                    )
                })
            }
            _ => false,
        }
    }

    fn params_until(&self, from: usize, close: usize) -> bool {
        let mut at = from;
        loop {
            if at >= close {
                return true;
            }
            if !matches!(
                self.tokens.get(at).map(|t| &t.kind),
                Some(TokenKind::Ident(_))
            ) || self.tokens.get(at + 1).map(|t| &t.kind)
                != Some(&TokenKind::Keyword(Keyword::As))
            {
                return false;
            }
            at += 2;
            if self.tokens.get(at).map(|t| &t.kind)
                == Some(&TokenKind::Keyword(Keyword::Mut))
            {
                at += 1;
            }
            let start = at;
            let mut deep = 0i32;
            while at < close {
                match &self.tokens[at].kind {
                    TokenKind::LParen | TokenKind::Lt => deep += 1,
                    TokenKind::RParen => {
                        if deep == 0 {
                            return false;
                        }
                        deep -= 1;
                    }
                    TokenKind::Gt => {
                        if deep == 0 {
                            return false;
                        }
                        deep -= 1;
                    }
                    TokenKind::Shr => {
                        if deep < 2 {
                            return false;
                        }
                        deep -= 2;
                    }
                    TokenKind::Comma if deep == 0 => break,
                    TokenKind::Eof => return false,
                    _ => {}
                }
                at += 1;
            }
            if at == start {
                return false;
            }
            if at >= close {
                return true;
            }
            at += 1;
        }
    }

    fn anonymous_function(&mut self) -> Option<Expr> {
        let opening = self.peek().span;
        self.expect(&TokenKind::LParen, "`(`")?;
        let params = self.params()?;
        self.expect(&TokenKind::RParen, "`)`")?;
        let result = if self.eat(&TokenKind::Keyword(Keyword::As)) {
            Some(self.result_type()?)
        } else {
            None
        };
        let (effects, requires) = self.effects()?;
        if let Some(c) = requires.first() {
            self.sink.push(
                Diagnostic::error(
                    codes::E2001,
                    "an anonymous function has no `requires`",
                    c.span,
                )
                .with_note(
                    "check the argument in the body or at the call",
                ),
            );
        }
        let body = self.body(result.is_some())?;
        let span = opening.to(body.span);
        Some(Expr {
            kind: ExprKind::Fn(Box::new(Anonymous {
                captures: Vec::new(),
                function: Function {
                    vis: Vis::Unspecified,
                    name: "(anonymous)".to_string(),
                    name_span: span,
                    effects,
                    requires: Vec::new(),
                    generics: Vec::new(),
                    params,
                    result,
                    body,
                },
            })),
            span,
        })
    }

    fn capture_starts_anonymous(&self) -> bool {
        if !matches!(&self.peek().kind, TokenKind::Ident(name) if name == "capture")
        {
            return false;
        }
        let open = self.pos + 1;
        if self.tokens.get(open).map(|t| &t.kind)
            != Some(&TokenKind::LParen)
        {
            return false;
        }
        let Some(close) = self.matching(open) else {
            return false;
        };
        self.anonymous_at(close + 1)
    }

    fn capture_list(&mut self) -> Option<Vec<Capture>> {
        let opening = self.peek().span;
        if !self.at_word("capture") {
            self.unexpected("`capture`");
            return None;
        }
        self.bump();
        self.expect(&TokenKind::LParen, "`(`")?;
        let mut captures: Vec<Capture> = Vec::new();
        if self.at(&TokenKind::RParen) {
            self.sink.push(
                Diagnostic::error(
                    codes::E2001,
                    "an empty `capture()` captures nothing",
                    opening.to(self.peek().span),
                )
                .with_note(
                    "name the outer values the body reads: \
                     `capture(a, b.copy())`",
                ),
            );
        }
        while !self.at(&TokenKind::RParen) && !self.at(&TokenKind::Eof)
        {
            let (name, name_span) = self.ident("captured name")?;
            let mut span = name_span;
            let copy = if self.eat(&TokenKind::Dot) {
                let (word, word_span) = self.ident("capture form")?;
                if word != "copy" {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E2001,
                            "a capture is `name` or `name.copy()`",
                            word_span,
                        )
                        .with_note(
                            "a copied value stays with its owner",
                        ),
                    );
                }
                self.expect(&TokenKind::LParen, "`(`")?;
                let close =
                    self.expect(&TokenKind::RParen, "`)`")?;
                span = span.to(close);
                true
            } else {
                false
            };
            if captures.iter().any(|c| c.name == name) {
                self.sink.push(
                    Diagnostic::error(
                        codes::E2001,
                        format!("`{name}` is captured twice"),
                        span,
                    )
                    .with_note(
                        "one name in a capture list is one local of \
                         the body",
                    ),
                );
            }
            captures.push(Capture {
                name: name.clone(),
                source: name,
                name_span,
                copy,
                span,
            });
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.expect(&TokenKind::RParen, "`)`")?;
        Some(captures)
    }

    fn capture_function(&mut self) -> Option<Expr> {
        let start = self.peek().span;
        let captures = self.capture_list()?;
        let mut f = self.anonymous_function()?;
        let span = start.to(f.span);
        if let ExprKind::Fn(a) = &mut f.kind {
            a.captures = captures;
            a.function.name_span = span;
        }
        f.span = span;
        Some(f)
    }

    fn looks_like_nested_function(&self) -> bool {
        if !matches!(self.peek().kind, TokenKind::Ident(_))
            || !self.next_is(&TokenKind::LParen)
        {
            return false;
        }
        let open = self.pos + 1;
        let Some(close) = self.matching(open) else {
            return false;
        };
        if close > open + 1 && !self.looks_like_params(open + 1) {
            return false;
        }
        match self.tokens.get(close + 1).map(|t| &t.kind) {
            Some(TokenKind::LBrace) => true,
            Some(TokenKind::LParen) => {
                self.contracts_end(close + 1).is_some_and(|after| {
                    matches!(
                        self.tokens.get(after).map(|t| &t.kind),
                        Some(TokenKind::LBrace)
                    )
                })
            }
            Some(TokenKind::Keyword(Keyword::As)) => {
                self.brace_after_type(close + 2)
            }
            _ => false,
        }
    }

    fn matching(&self, open: usize) -> Option<usize> {
        let mut deep = 0usize;
        for at in open..self.tokens.len() {
            match self.tokens[at].kind {
                TokenKind::LParen => deep += 1,
                TokenKind::RParen => {
                    deep = deep.checked_sub(1)?;
                    if deep == 0 {
                        return Some(at);
                    }
                }
                TokenKind::Eof => return None,
                _ => {}
            }
        }
        None
    }

    fn looks_like_params(&self, from: usize) -> bool {
        let mut at = from;
        if !matches!(
            self.tokens.get(at).map(|t| &t.kind),
            Some(TokenKind::Ident(_))
        ) || self.tokens.get(at + 1).map(|t| &t.kind)
            != Some(&TokenKind::Keyword(Keyword::As))
        {
            return false;
        }
        at += 2;
        if self.tokens.get(at).map(|t| &t.kind)
            == Some(&TokenKind::Keyword(Keyword::Mut))
        {
            at += 1;
        }
        matches!(
            self.tokens.get(at).map(|t| &t.kind),
            Some(
                TokenKind::Ident(_)
                    | TokenKind::LParen
                    | TokenKind::Tilde
                    | TokenKind::Star
            )
        )
    }

    fn contracts_end(&self, open: usize) -> Option<usize> {
        let mut at = open + 1;
        if self.tokens.get(at).map(|t| &t.kind)
            == Some(&TokenKind::RParen)
        {
            return Some(at + 1);
        }
        loop {
            let requires = matches!(
                self.tokens.get(at).map(|t| &t.kind),
                Some(TokenKind::Ident(name)) if name == "requires"
            ) && self.tokens.get(at + 1).map(|t| &t.kind)
                == Some(&TokenKind::LParen);
            if requires {
                at = self.matching(at + 1)? + 1;
            } else if matches!(
                self.tokens.get(at).map(|t| &t.kind),
                Some(TokenKind::Ident(_))
            ) {
                at += 1;
            } else {
                return None;
            }
            match self.tokens.get(at).map(|t| &t.kind) {
                Some(TokenKind::Comma) => at += 1,
                Some(TokenKind::RParen) => return Some(at + 1),
                _ => return None,
            }
        }
    }

    fn brace_after_type(&self, from: usize) -> bool {
        let mut at = from;
        let mut deep = 0i32;
        while let Some(token) = self.tokens.get(at) {
            match &token.kind {
                TokenKind::Eof => return false,
                TokenKind::LParen => {
                    if deep == 0
                        && let Some(after) = self.contracts_end(at)
                        && matches!(
                            self.tokens.get(after).map(|t| &t.kind),
                            Some(TokenKind::LBrace)
                        )
                    {
                        return true;
                    }
                    deep += 1;
                }
                TokenKind::Lt => deep += 1,
                TokenKind::RParen => {
                    if deep == 0 {
                        return false;
                    }
                    deep -= 1;
                }
                TokenKind::Gt => {
                    if deep == 0 {
                        return false;
                    }
                    deep -= 1;
                }
                TokenKind::Shr => {
                    if deep < 2 {
                        return false;
                    }
                    deep -= 2;
                }
                TokenKind::LBrace => {
                    if deep == 0 {
                        return true;
                    }
                }
                TokenKind::Ident(_)
                | TokenKind::ColonColon
                | TokenKind::Tilde
                | TokenKind::Star
                | TokenKind::Comma
                | TokenKind::Keyword(Keyword::Mut)
                | TokenKind::Keyword(Keyword::As) => {}
                _ => return false,
            }
            at += 1;
        }
        false
    }

    fn nested_function(&mut self) -> Option<Stmt> {
        let (name, name_span) = self.ident("function name")?;
        self.expect(&TokenKind::LParen, "`(`")?;
        let params = self.params()?;
        self.expect(&TokenKind::RParen, "`)`")?;
        let result = if self.eat(&TokenKind::Keyword(Keyword::As)) {
            Some(self.result_type()?)
        } else {
            None
        };
        let (effects, requires) = self.effects()?;
        if let Some(c) = requires.first() {
            self.sink.push(
                Diagnostic::error(
                    codes::E2001,
                    "a nested function has no `requires`",
                    c.span,
                )
                .with_note(
                    "check the argument in the body or at the call",
                ),
            );
        }
        let body = self.body(result.is_some())?;
        Some(Stmt::Fn(Box::new(Function {
            vis: Vis::Unspecified,
            name,
            name_span,
            params,
            generics: Vec::new(),
            effects,
            requires: Vec::new(),
            result,
            body,
        })))
    }

    fn params(&mut self) -> Option<Vec<Param>> {
        let mut params = Vec::new();
        while !self.at(&TokenKind::RParen) && !self.at(&TokenKind::Eof)
        {
            let (name, name_span) = self.ident("parameter name")?;
            self.expect(&TokenKind::Keyword(Keyword::As), "`as`")?;
            let is_mut = self.eat(&TokenKind::Keyword(Keyword::Mut));
            let ty = self.type_name("type name")?;
            params.push(Param {
                name,
                name_span,
                is_mut,
                ty,
            });
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        Some(params)
    }

    fn block(&mut self) -> Option<Block> {
        self.braced(false)
    }

    fn braced(&mut self, tail: bool) -> Option<Block> {
        let open = self.expect(&TokenKind::LBrace, "`{`")?;
        self.deeper()?;
        let outer = std::mem::replace(&mut self.tail_ok, tail);
        let mut statements = Vec::new();
        while !self.at(&TokenKind::RBrace) && !self.at(&TokenKind::Eof)
        {
            let from = self.pos;
            match self.statement() {
                Some(s) => statements.push(s),
                None => self.recover_to_statement(from),
            }
        }
        self.tail_ok = outer;
        self.depth -= 1;
        let close = self.expect(&TokenKind::RBrace, "`}`")?;
        let tail = tail
            && self.tail_statement
            && matches!(statements.last(), Some(Stmt::Expr(_)));
        Some(Block {
            statements,
            span: open.to(close),
            tail,
        })
    }

    fn statement(&mut self) -> Option<Stmt> {
        if matches!(self.peek().kind, TokenKind::Keyword(_))
            && self.next_is(&TokenKind::Keyword(Keyword::As))
        {
            self.ident("variable name");
            return None;
        }
        if self.at(&TokenKind::Keyword(Keyword::If)) {
            return self.if_stmt();
        }
        if self.at(&TokenKind::Keyword(Keyword::While)) {
            return self.while_stmt();
        }
        if self.at(&TokenKind::Keyword(Keyword::For)) {
            return self.for_stmt();
        }
        if self.at(&TokenKind::Keyword(Keyword::Return)) {
            return self.return_stmt();
        }
        if self.at_removed("fail") {
            return self.fail_stmt();
        }
        if self.at(&TokenKind::Tilde) && self.next_is(&TokenKind::LBrace) {
            self.bump();
            let body = self.block()?;
            return Some(Stmt::Undo(body));
        }
        if self.at_removed("post") || self.at_removed("drain") {
            return self.removed_message();
        }
        if self.eat(&TokenKind::Keyword(Keyword::Assert)) {
            let value = self.expression()?;
            self.end_statement();
            return Some(Stmt::Assert(value));
        }
        if self.eat(&TokenKind::Keyword(Keyword::Invariant)) {
            let value = self.expression()?;
            self.end_statement();
            return Some(Stmt::Invariant(value));
        }
        if self.eat(&TokenKind::Keyword(Keyword::Emit)) {
            let value = self.expression()?;
            self.end_statement();
            return Some(Stmt::Emit(value));
        }
        if let Some(s) = self.jump_stmt() {
            return Some(s);
        }
        if self.looks_like_nested_function() {
            return self.nested_function();
        }
        if self.looks_like_assignment() {
            return self.assignment();
        }
        if self.looks_like_declaration() {
            return self.declaration();
        }
        let value = self.expression()?;
        if self.at(&TokenKind::Tilde) {
            return self.end_of_value(value);
        }
        let stmt = Self::message(value);
        self.tail_statement = self.tail_ok
            && matches!(stmt, Stmt::Expr(_))
            && self.at(&TokenKind::RBrace);
        if !self.tail_statement {
            self.end_statement();
        }
        Some(stmt)
    }

    fn expression(&mut self) -> Option<Expr> {
        self.deeper()?;
        let result = self.range();
        self.depth -= 1;
        result
    }

    fn deeper(&mut self) -> Option<()> {
        if self.depth >= MAX_NESTING {
            self.too_deep();
            return None;
        }
        self.depth += 1;
        self.peak = self.peak.max(self.depth);
        Some(())
    }

    fn too_deep(&mut self) {
        self.sink.push(
            Diagnostic::error(
                codes::E2013,
                "nested too deeply",
                self.peek().span,
            )
            .with_label("the nesting limit is reached here")
            .with_note("split this into parts"),
        );
    }

    fn measured(
        &mut self,
        next: fn(&mut Parser<'a>) -> Option<Expr>,
    ) -> (Option<Expr>, u32) {
        let outer = std::mem::replace(&mut self.peak, self.depth);
        let result = next(self);
        let bottom = self.peak;
        self.peak = outer.max(bottom);
        (result, bottom)
    }

    fn or(&mut self) -> Option<Expr> {
        self.left_assoc(
            Parser::and,
            &[(TokenKind::PipePipe, BinOp::Or)],
        )
    }

    fn and(&mut self) -> Option<Expr> {
        self.left_assoc(
            Parser::equality,
            &[(TokenKind::AmpAmp, BinOp::And)],
        )
    }

    fn equality(&mut self) -> Option<Expr> {
        let left = self.bit_or()?;
        let op = if self.eat(&TokenKind::EqEq) {
            BinOp::Eq
        } else if self.eat(&TokenKind::BangEq) {
            BinOp::Ne
        } else {
            return Some(left);
        };
        let mut right = self.bit_or()?;
        if self.at(&TokenKind::EqEq) || self.at(&TokenKind::BangEq) {
            let span = self.peek().span;
            self.sink.push(
                Diagnostic::error(
                    codes::E2009,
                    "equality does not chain",
                    span,
                )
                .with_label("a second comparison follows")
                .with_note("write `a == b && b == c`"),
            );
            while self.eat(&TokenKind::EqEq)
                || self.eat(&TokenKind::BangEq)
            {
                right = self.bit_or()?;
            }
        }
        let span = left.span.to(right.span);
        Some(Expr {
            kind: ExprKind::Binary {
                op,
                left: Box::new(left),
                right: Box::new(right),
            },
            span,
        })
    }

    fn bit_or(&mut self) -> Option<Expr> {
        self.left_assoc(
            Parser::bit_xor,
            &[(TokenKind::Pipe, BinOp::BitOr)],
        )
    }

    fn bit_xor(&mut self) -> Option<Expr> {
        self.left_assoc(
            Parser::bit_and,
            &[(TokenKind::Caret, BinOp::BitXor)],
        )
    }

    fn bit_and(&mut self) -> Option<Expr> {
        self.left_assoc(
            Parser::comparison,
            &[(TokenKind::Amp, BinOp::BitAnd)],
        )
    }

    fn shift(&mut self) -> Option<Expr> {
        self.left_assoc(
            Parser::sum,
            &[
                (TokenKind::Shl, BinOp::Shl),
                (TokenKind::Shr, BinOp::Shr),
            ],
        )
    }

    fn sum(&mut self) -> Option<Expr> {
        self.left_assoc(
            Parser::product,
            &[
                (TokenKind::Plus, BinOp::Add),
                (TokenKind::Minus, BinOp::Sub),
            ],
        )
    }

    fn product(&mut self) -> Option<Expr> {
        self.left_assoc(
            Parser::unary,
            &[
                (TokenKind::Star, BinOp::Mul),
                (TokenKind::Slash, BinOp::Div),
                (TokenKind::Percent, BinOp::Rem),
            ],
        )
    }

    fn left_assoc(
        &mut self,
        next: fn(&mut Parser<'a>) -> Option<Expr>,
        ops: &[(TokenKind, BinOp)],
    ) -> Option<Expr> {
        let (left, mut bottom) = self.measured(next);
        let mut left = left?;
        'outer: loop {
            for (token, op) in ops {
                if self.eat(token) {
                    if bottom >= MAX_NESTING {
                        self.too_deep();
                        return None;
                    }
                    bottom += 1;
                    self.depth += 1;
                    let (right, below) = self.measured(next);
                    self.depth -= 1;
                    bottom = bottom.max(below);
                    self.peak = self.peak.max(bottom);
                    let right = right?;
                    let span = left.span.to(right.span);
                    left = Expr {
                        kind: ExprKind::Binary {
                            op: *op,
                            left: Box::new(left),
                            right: Box::new(right),
                        },
                        span,
                    };
                    continue 'outer;
                }
            }
            return Some(left);
        }
    }

    fn unary(&mut self) -> Option<Expr> {
        let start = self.peek().span;
        let op = if self.eat(&TokenKind::Minus) {
            UnOp::Neg
        } else if self.eat(&TokenKind::Bang) {
            UnOp::Not
        } else if self.eat(&TokenKind::Amp) {
            if self.eat(&TokenKind::Keyword(Keyword::Mut)) {
                UnOp::AddrMut
            } else {
                UnOp::Addr
            }
        } else if self.eat(&TokenKind::Star) {
            UnOp::Deref
        } else {
            return self.primary();
        };
        self.deeper()?;
        let value = self.unary();
        self.depth -= 1;
        let value = value?;
        let span = start.to(value.span);
        Some(Expr {
            kind: ExprKind::Unary {
                op,
                value: Box::new(value),
            },
            span,
        })
    }

    fn primary(&mut self) -> Option<Expr> {
        if self.at_removed("ask") {
            let start = self.bump().span;
            self.removed(
                start,
                "`ask` before a call was removed",
                "ask as a link of the chain: `c.ask().query(args)`",
            );
            let inner = self.primary()?;
            return Some(Expr {
                span: start.to(inner.span),
                kind: ExprKind::Ask(Box::new(inner)),
            });
        }
        let span = self.peek().span;
        let kind = match self.peek().kind.clone() {
            TokenKind::Int(v) => {
                self.bump();
                ExprKind::Int(v)
            }
            TokenKind::Dec(v) => {
                self.bump();
                ExprKind::Dec(v)
            }
            TokenKind::Float(v) => {
                self.bump();
                ExprKind::Float(v)
            }
            TokenKind::Char(v) => {
                self.bump();
                ExprKind::Char(v)
            }
            TokenKind::Keyword(Keyword::True) => {
                self.bump();
                ExprKind::Bool(true)
            }
            TokenKind::Keyword(Keyword::False) => {
                self.bump();
                ExprKind::Bool(false)
            }
            TokenKind::Str(parts) => {
                self.bump();
                return self.string(parts, span);
            }
            TokenKind::LParen if self.looks_like_anonymous_function() => {
                let f = self.anonymous_function()?;
                return self.members(f);
            }
            TokenKind::LParen => {
                self.bump();
                let outer = self.lift();
                let inner = self.expression();
                self.restore(outer);
                let mut inner = inner?;
                let close = self.expect(&TokenKind::RParen, "`)`")?;
                inner.span = span.to(close);
                return self.members(inner);
            }
            TokenKind::Ident(_) if self.at_removed("try") => {
                return self.try_expr();
            }
            TokenKind::Ident(name)
                if name == "capture"
                    && self.capture_starts_anonymous() =>
            {
                let f = self.capture_function()?;
                return self.members(f);
            }
            TokenKind::Ident(_) => return self.name_or_call(),
            TokenKind::Keyword(Keyword::Match) => {
                return self.match_expr();
            }
            TokenKind::LBracket => return self.list_lit(),
            TokenKind::Keyword(Keyword::Arena) => {
                return self.arena_expr();
            }
            TokenKind::Keyword(Keyword::Create) => {
                return self.create_expr();
            }
            _ => {
                self.unexpected("expression");
                return None;
            }
        };
        Some(Expr { kind, span })
    }

    fn struct_lit(
        &mut self,
        name: String,
        name_span: Span,
        generic_args: Vec<TypeExpr>,
    ) -> Option<Expr> {
        self.expect(&TokenKind::LBrace, "`{`")?;
        let mut fields = Vec::new();
        let outer = self.lift();
        while !self.at(&TokenKind::RBrace) && !self.at(&TokenKind::Eof)
        {
            let (field, field_span) = self.ident("field name")?;
            let value = self.field_value(field_span)?;
            fields.push((field, field_span, value));
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.restore(outer);
        let close = self.expect(&TokenKind::RBrace, "`}`")?;
        Some(Expr {
            kind: ExprKind::StructLit {
                name,
                generic_args,
                fields,
            },
            span: name_span.to(close),
        })
    }

    fn header_expr(&mut self, condition: bool) -> Option<Expr> {
        let outer = (
            std::mem::replace(&mut self.no_struct_lit, true),
            std::mem::replace(&mut self.no_bare_block, true),
        );
        let e = if condition {
            self.condition()
        } else {
            self.expression()
        };
        self.restore(outer);
        e
    }

    fn named_argument_ahead(&self) -> bool {
        matches!(self.peek().kind, TokenKind::Ident(_))
            && self.tokens.get(self.pos + 1).map(|t| &t.kind)
                == Some(&TokenKind::Eq)
    }

    fn argument(&mut self, said: &mut bool) -> Option<Expr> {
        if self.named_argument_ahead() {
            if !*said {
                self.sink.push(
                    Diagnostic::error(
                        codes::E2008,
                        "call arguments have no names: the name is \
                         in the declaration",
                        self.peek().span,
                    )
                    .with_label("this argument has a name"),
                );
                *said = true;
            }
            self.bump();
            self.bump();
        }
        let outer = self.lift();
        let e = self.expression();
        self.restore(outer);
        e
    }

    fn lift(&mut self) -> (bool, bool) {
        (
            std::mem::replace(&mut self.no_struct_lit, false),
            std::mem::replace(&mut self.no_bare_block, false),
        )
    }

    fn restore(&mut self, (lit, bare): (bool, bool)) {
        self.no_struct_lit = lit;
        self.no_bare_block = bare;
    }

    fn name_or_call(&mut self) -> Option<Expr> {
        let (mut name, name_span) = self.ident("name")?;
        if name == "State" {
            if self.type_args_ahead() {
                if self.enclosing.is_some() {
                    self.no_type_args(name_span);
                }
                self.type_args()?;
            }
            name = self.own_name(name_span);
        }
        if self.at(&TokenKind::ColonColon) {
            return self.qualified(name, name_span);
        }
        if self.at(&TokenKind::LBrace) && !self.no_struct_lit {
            return self.struct_lit(name, name_span, Vec::new());
        }
        if !self.at(&TokenKind::LParen) {
            let base = Expr {
                kind: ExprKind::Name(name),
                span: name_span,
            };
            return self.members(base);
        }
        let (args, close) = self.call_args()?;
        let call = Expr {
            kind: ExprKind::Call {
                callee: name,
                generic_args: Vec::new(),
                args,
            },
            span: name_span.to(close),
        };
        self.members(call)
    }

    fn type_args_ahead(&self) -> bool {
        self.at(&TokenKind::ColonColon)
            && self.tokens.get(self.pos + 1).map(|t| &t.kind)
                == Some(&TokenKind::Lt)
    }

    fn no_type_args(&mut self, at: Span) {
        self.sink.push(
            Diagnostic::error(
                codes::E3006,
                "`State` already names the enclosing type",
                at,
            )
            .with_label("`State` takes no type arguments")
            .with_note("write `State` alone"),
        );
    }

    fn type_args(&mut self) -> Option<Vec<TypeExpr>> {
        if !self.type_args_ahead() {
            return Some(Vec::new());
        }
        self.pos += 2;
        let mut args = Vec::new();
        loop {
            args.push(self.type_name("type argument")?);
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.close_angle()?;
        Some(args)
    }

    fn call_args(&mut self) -> Option<(Vec<Expr>, Span)> {
        self.bump();
        let mut args = Vec::new();
        let mut said = false;
        if !self.at(&TokenKind::RParen) {
            loop {
                args.push(self.argument(&mut said)?);
                if !self.eat(&TokenKind::Comma)
                    || self.at(&TokenKind::RParen)
                {
                    break;
                }
            }
        }
        let close = self.expect(&TokenKind::RParen, "`)`")?;
        Some((args, close))
    }

    fn string(
        &mut self,
        parts: Vec<LexPart>,
        span: Span,
    ) -> Option<Expr> {
        let mut out = Vec::new();
        for part in parts {
            match part {
                LexPart::Text(t) => out.push(StrPart::Text(t)),
                LexPart::Expr(text, at) if text.trim() == "~" => {
                    out.push(StrPart::Why(at));
                }
                LexPart::Expr(text, at) => {
                    match parse_fragment(
                        &text,
                        at,
                        self.sink,
                        self.depth,
                        self.enclosing.clone(),
                    ) {
                        Some((e, bottom)) => {
                            self.peak = self.peak.max(bottom);
                            out.push(StrPart::Expr(e));
                        }
                        None => return None,
                    }
                }
            }
        }
        Some(Expr {
            kind: ExprKind::Str(out),
            span,
        })
    }

    fn peek(&self) -> &Token {
        &self.tokens[self.pos.min(self.tokens.len() - 1)]
    }

    fn at(&self, kind: &TokenKind) -> bool {
        &self.peek().kind == kind
    }

    fn eat(&mut self, kind: &TokenKind) -> bool {
        if self.at(kind) {
            self.bump();
            return true;
        }
        false
    }

    fn bump(&mut self) -> Token {
        let t = self.peek().clone();
        if self.pos < self.tokens.len() - 1 {
            self.pos += 1;
        }
        t
    }

    fn expect(
        &mut self,
        kind: &TokenKind,
        what: &str,
    ) -> Option<Span> {
        if self.at(kind) {
            return Some(self.bump().span);
        }
        self.unexpected(what);
        None
    }

    fn ident(&mut self, what: &str) -> Option<(String, Span)> {
        if let TokenKind::Ident(name) = &self.peek().kind {
            let name = name.clone();
            return Some((name, self.bump().span));
        }
        if let TokenKind::Keyword(k) = &self.peek().kind {
            let word = keyword_word(*k);
            self.sink.push(
                Diagnostic::error(
                    codes::E2004,
                    format!(
                        "`{word}` is a language word and cannot be a \
                            name"
                    ),
                    self.peek().span,
                )
                .with_label("this word is reserved by the language")
                .with_note("choose another name"),
            );
            self.bump();
            return None;
        }
        self.unexpected(what);
        None
    }

    fn unexpected(&mut self, expected: &str) {
        let token = self.peek().clone();
        let got = describe(&token.kind);
        self.sink.error(
            codes::E2001,
            format!("expected {expected}, found {got}"),
            token.span,
        );
    }

    fn recover_to_statement(&mut self, from: usize) {
        let mut open: i64 = self.tokens[from..self.pos]
            .iter()
            .map(|t| match t.kind {
                TokenKind::LBrace => 1,
                TokenKind::RBrace => -1,
                _ => 0,
            })
            .sum();
        while !self.at(&TokenKind::Eof) {
            if self.at(&TokenKind::LBrace) {
                open += 1;
            }
            if self.at(&TokenKind::RBrace) {
                if open <= 0 {
                    return;
                }
                open -= 1;
                if open == 0 {
                    self.bump();
                    let ended = self.eat(&TokenKind::Semi)
                        || self.starts_statement();
                    if ended {
                        return;
                    }
                    continue;
                }
            }
            if self.at(&TokenKind::Semi) && open <= 0 {
                self.bump();
                return;
            }
            self.bump();
        }
    }

    fn end_of_value(&mut self, value: Expr) -> Option<Stmt> {
        let tilde = self.bump().span;
        if tilde.start != value.span.end {
            self.detached_tilde(tilde);
        }
        self.end_statement();
        Some(Stmt::Discard(value))
    }

    fn field_value(&mut self, field_span: Span) -> Option<Expr> {
        if self.at(&TokenKind::Tilde) {
            let tilde = self.bump().span;
            if tilde.start != field_span.end {
                self.detached_tilde(tilde);
            }
            return Some(Expr {
                kind: ExprKind::Empty,
                span: field_span.to(tilde),
            });
        }
        self.expect(&TokenKind::Eq, "`=`")?;
        self.expression()
    }

    fn detached_tilde(&mut self, at: Span) {
        self.sink.push(
            Diagnostic::error(
                codes::E2018,
                "`~` is separated from what it ends",
                at,
            )
            .with_label("write it right after the name, without a \
                         space")
            .with_note("`~` belongs to the name it touches: `next~`"),
        );
    }

    fn end_statement(&mut self) {
        if self.expect(&TokenKind::Semi, "`;`").is_none()
            && !self.starts_statement()
        {
            self.recover_to_statement(self.pos);
        }
    }

    fn starts_statement(&self) -> bool {
        match &self.peek().kind {
            TokenKind::Keyword(k) => *k != Keyword::Else,
            TokenKind::Ident(_)
            | TokenKind::RBrace
            | TokenKind::Eof => true,
            _ => false,
        }
    }

    fn recover_to_declaration(&mut self, level: i64) {
        let mut open: i64 = self.tokens[..self.pos]
            .iter()
            .map(|t| match t.kind {
                TokenKind::LBrace => 1,
                TokenKind::RBrace => -1,
                _ => 0,
            })
            .sum();
        while !self.at(&TokenKind::Eof) {
            if self.at(&TokenKind::LBrace) {
                open += 1;
            }
            if self.at(&TokenKind::RBrace) {
                if level != 0 && open == level {
                    return;
                }
                open -= 1;
                if open <= level {
                    self.bump();
                    return;
                }
            }
            self.bump();
        }
    }
}

fn describe(kind: &TokenKind) -> String {
    match kind {
        TokenKind::Ident(n) => format!("name `{n}`"),
        TokenKind::Keyword(_) => "keyword".to_string(),
        TokenKind::Str(_) => "string".to_string(),
        TokenKind::Int(_) => "integer".to_string(),
        TokenKind::Dec(_) => "decimal".to_string(),
        TokenKind::Float(_) => "float".to_string(),
        TokenKind::Char(_) => "char".to_string(),
        TokenKind::Eof => "end of file".to_string(),
        other => format!("`{}`", sign(other)),
    }
}

fn sign(kind: &TokenKind) -> &'static str {
    match kind {
        TokenKind::LParen => "(",
        TokenKind::RParen => ")",
        TokenKind::LBrace => "{",
        TokenKind::RBrace => "}",
        TokenKind::LBracket => "[",
        TokenKind::RBracket => "]",
        TokenKind::Semi => ";",
        TokenKind::Comma => ",",
        TokenKind::Plus => "+",
        TokenKind::Minus => "-",
        TokenKind::Star => "*",
        TokenKind::Slash => "/",
        TokenKind::Percent => "%",
        TokenKind::Shl => "<<",
        TokenKind::Shr => ">>",
        TokenKind::Amp => "&",
        TokenKind::Caret => "^",
        TokenKind::Pipe => "|",
        TokenKind::AmpAmp => "&&",
        TokenKind::PipePipe => "||",
        TokenKind::Bang => "!",
        TokenKind::Eq => "=",
        TokenKind::EqEq => "==",
        TokenKind::BangEq => "!=",
        TokenKind::Lt => "<",
        TokenKind::LtEq => "<=",
        TokenKind::Gt => ">",
        TokenKind::GtEq => ">=",
        TokenKind::Tilde => "~",
        TokenKind::Dot => ".",
        TokenKind::DotDot => "..",
        TokenKind::ColonColon => "::",
        TokenKind::Colon => ":",
        TokenKind::FatArrow => "=>",
        TokenKind::Question => "?",
        TokenKind::PlusEq => "+=",
        TokenKind::MinusEq => "-=",
        TokenKind::StarEq => "*=",
        TokenKind::SlashEq => "/=",
        TokenKind::PercentEq => "%=",
        TokenKind::AmpEq => "&=",
        TokenKind::PipeEq => "|=",
        TokenKind::CaretEq => "^=",
        TokenKind::ShlEq => "<<=",
        TokenKind::ShrEq => ">>=",
        _ => "unknown symbol",
    }
}

fn assigns(kind: &TokenKind) -> bool {
    *kind == TokenKind::Eq || compound_op(kind).is_some()
}

fn compound_op(kind: &TokenKind) -> Option<BinOp> {
    Some(match kind {
        TokenKind::PlusEq => BinOp::Add,
        TokenKind::MinusEq => BinOp::Sub,
        TokenKind::StarEq => BinOp::Mul,
        TokenKind::SlashEq => BinOp::Div,
        TokenKind::PercentEq => BinOp::Rem,
        TokenKind::AmpEq => BinOp::BitAnd,
        TokenKind::PipeEq => BinOp::BitOr,
        TokenKind::CaretEq => BinOp::BitXor,
        TokenKind::ShlEq => BinOp::Shl,
        TokenKind::ShrEq => BinOp::Shr,
        _ => return None,
    })
}

enum PlaceRoot {
    Named(String, Span),
    Deref(Box<Expr>, Span),
}

#[cfg(test)]
mod tests {
    use super::*;
    use lang_diagnostics::SourceFile;
    use lang_lexer::Lexer;

    pub(super) fn build(src: &str) -> (Program, usize) {
        const ROOM: usize = 64 * 1024 * 1024;
        std::thread::scope(|s| {
            std::thread::Builder::new()
                .stack_size(ROOM)
                .spawn_scoped(s, || {
                    let file = SourceFile::new(0, "проба", src);
                    let mut sink = Sink::new();
                    let tokens =
                        Lexer::new(&file, &mut sink).tokenize();
                    let program = parse(tokens, &mut sink);
                    (program, sink.error_count())
                })
                .expect("parse thread")
                .join()
                .expect("parsing does not panic")
        })
    }

    fn found_codes(src: &str) -> Vec<lang_diagnostics::Code> {
        let file = SourceFile::new(0, "проба", src);
        let mut sink = Sink::new();
        let tokens = Lexer::new(&file, &mut sink).tokenize();
        parse(tokens, &mut sink);
        sink.diagnostics().iter().map(|d| d.code).collect()
    }

    #[test]
    fn every_syntax_failure_names_its_rule() {
        let deep = format!(
            "main() {{ a as bool = {}true; }}",
            "!".repeat(300)
        );
        let cases = [
            ("main() { return 1 }", codes::E2001),
            ("main() { mut as int = 1; }", codes::E2004),
            ("main() { if as int = 1; }", codes::E2004),
            ("main() { return as int = 1; }", codes::E2004),
            ("main() { shadow as int = 1; }", codes::E2004),
            ("main() { x.map { |v| v }; }", codes::E2005),
            ("main() { if p.or_else { 0 } > 5 { } }", codes::E2005),
            ("main() { f(x = 1); }", codes::E2008),
            ("main() { a as bool = b == c == d; }", codes::E2009),
            ("main() { a as bool = 0 < i > n; }", codes::E2010),
            ("main() { print(\"{}\"); }", codes::E2011),
            ("main() { print(\"{a b}\"); }", codes::E2012),
            (deep.as_str(), codes::E2013),
            ("main() { n as int = f()?; }", codes::E2014),
            ("main() { x as int = try f(); }", codes::E2015),
            (
                "const double(n as int) as int (pure) { return n * \
                 2; } main() {}",
                codes::E2016,
            ),
            (
                "entity Pair { x as int; make() as State { State { x =
                 1 } } \
                 make() as State { State { x = 2 } } }",
                codes::E2017,
            ),
        ];
        for (src, wanted) in cases {
            let found = found_codes(src);
            assert!(
                found.contains(&wanted),
                "{src:?} дал {found:?}, а не {wanted}"
            );
        }
    }

    #[test]
    fn a_method_through_the_question_dot_is_named_once() {
        let (program, errors) =
            build("main() { x as int = p?.field; }");
        assert_eq!(errors, 0);
        let Stmt::Let(l) = &program.functions[0].body.statements[0]
        else {
            panic!("ожидалось объявление")
        };
        assert!(matches!(l.value.kind, ExprKind::Maybe { .. }));

        let file =
            SourceFile::new(0, "проба", "main() { p?.m(1); }");
        let mut sink = Sink::new();
        let tokens = Lexer::new(&file, &mut sink).tokenize();
        parse(tokens, &mut sink);
        let found: Vec<_> = sink
            .diagnostics()
            .iter()
            .filter(|d| d.code == codes::E2007)
            .collect();
        assert_eq!(found.len(), 1, "{:?}", sink.diagnostics());
        assert!(
            found[0].notes.iter().any(|n| n.contains(".then")),
            "{:?}",
            found[0]
        );
    }

    fn assigned(src: &str) -> AssignStmt {
        let (program, errors) = build(&format!("main() {{ {src} }}"));
        assert_eq!(errors, 0, "не разобралось: {src}");
        match &program.functions[0].body.statements[0] {
            Stmt::Assign(a) => a.clone(),
            other => panic!("ожидалось присваивание: {other:?}"),
        }
    }

    #[test]
    fn compound_assignment_keeps_its_operation() {
        let a = assigned("x += 1;");
        assert_eq!(a.op, Some(BinOp::Add));
        assert!(a.path.is_empty());
        assert!(a.ends.is_empty());
        assert!(matches!(&a.value.kind, ExprKind::Int(v) if v == "1"));

        let a = assigned("xs[i].n <<= 2;");
        assert_eq!(a.path.len(), 2);
        assert_eq!(a.ends.len(), 2);
        assert_eq!(a.op, Some(BinOp::Shl));

        let a = assigned("x = 1;");
        assert_eq!(a.op, None);

        let (_, errors) = build("main() { a = b += 1; }");
        assert!(errors > 0);
    }

    #[test]
    fn a_call_of_a_returned_function_is_not_a_declaration() {
        let (program, errors) = build("main() { maker()(5); }");
        assert_eq!(errors, 0, "не разобралось");
        let statements = &program.functions[0].body.statements;
        assert_eq!(statements.len(), 1, "{statements:?}");
        let Stmt::Expr(e) = &statements[0] else {
            panic!("ожидалась инструкция-вызов: {statements:?}");
        };
        assert!(
            matches!(e.kind, ExprKind::CallValue { .. }),
            "{:?}",
            e.kind
        );

        let (program, errors) = build("main() { give()(); }");
        assert_eq!(errors, 0, "не разобралось");
        let Stmt::Expr(e) = &program.functions[0].body.statements[0]
        else {
            panic!("ожидалась инструкция-вызов");
        };
        assert!(
            matches!(e.kind, ExprKind::CallValue { .. }),
            "{:?}",
            e.kind
        );

        let (program, errors) = build(
            "main() { f(x as int) as int (pure) { return x; } }",
        );
        assert_eq!(errors, 0, "не разобралось");
        assert!(matches!(
            program.functions[0].body.statements[0],
            Stmt::Fn(_)
        ));
    }

    #[test]
    fn a_place_step_ends_at_the_closing_bracket() {
        let src = "main() {\n    m[\"x\"] += 1;\n}";
        let (program, errors) = build(src);
        assert_eq!(errors, 0, "не разобралось: {src}");
        let Stmt::Assign(a) = &program.functions[0].body.statements[0]
        else {
            panic!("ожидалось присваивание");
        };
        assert_eq!(
            a.ends[0].end,
            (src.find(']').unwrap() + 1) as u32
        );

        let src = "main() {\n    a.b[i].c += 1;\n}";
        let (program, errors) = build(src);
        assert_eq!(errors, 0, "не разобралось: {src}");
        let Stmt::Assign(a) = &program.functions[0].body.statements[0]
        else {
            panic!("ожидалось присваивание");
        };
        assert_eq!(a.ends.len(), a.path.len());
        let last = a.ends.last().expect("шаги есть");
        assert_eq!(last.end, (src.find(".c").unwrap() + 2) as u32);
    }

    pub(super) fn shape(src: &str) -> String {
        let (program, errors) =
            build(&format!("main() {{ x as int = {src}; }}"));
        assert_eq!(errors, 0, "не разобралось: {src}");
        let Stmt::Let(l) = &program.functions[0].body.statements[0]
        else {
            panic!("ожидалось объявление");
        };
        render(&l.value)
    }

    fn render(e: &Expr) -> String {
        match &e.kind {
            ExprKind::Int(v) => v.clone(),
            ExprKind::Name(v) => v.clone(),
            ExprKind::Unary { op, value } => {
                let s = match op {
                    UnOp::Neg => "-",
                    UnOp::Not => "!",
                    UnOp::Addr => "&",
                    UnOp::AddrMut => "&mut",
                    UnOp::Deref => "*",
                };
                format!("({s} {})", render(value))
            }
            ExprKind::Binary { op, left, right } => {
                format!(
                    "({} {} {})",
                    op.name(),
                    render(left),
                    render(right)
                )
            }
            ExprKind::Chain { first, rest } => {
                let mut s = format!("({} {}", "цепь", render(first));
                for (op, e) in rest {
                    s.push_str(&format!(
                        " {} {}",
                        op.name(),
                        render(e)
                    ));
                }
                s + ")"
            }
            other => format!("{other:?}"),
        }
    }

    #[test]
    fn hello_builds_tree() {
        let (program, errors) = build("main() { print(\"Привет\"); }");
        assert_eq!(errors, 0);
        assert_eq!(program.functions.len(), 1);
        assert_eq!(program.functions[0].name, "main");
    }

    #[test]
    fn missing_semicolon_reported() {
        let (_, errors) = build("main() { print(\"a\") }");
        assert_eq!(errors, 1);
    }

    #[test]
    fn parsing_continues_after_error() {
        let (_, errors) =
            build("main() { print(\"a\") print(\"b\") }");
        assert_eq!(errors, 2);
    }

    #[test]
    fn broken_function_does_not_block_next() {
        let (program, errors) =
            build("broken( { } main() { print(\"a\"); }");
        assert!(errors > 0);
        assert!(program.functions.iter().any(|f| f.name == "main"));
    }

    #[test]
    fn a_break_inside_braces_stays_inside() {
        let (program, errors) = build(
            "main() { x as int = match 1 { 1 => , }; print(\"a\"); }
             other() { }",
        );
        assert_eq!(errors, 1);
        assert_eq!(program.functions[0].body.statements.len(), 1);
        assert!(program.functions.iter().any(|f| f.name == "other"));
    }

    #[test]
    fn a_broken_branch_keeps_the_next_statement() {
        let (program, errors) =
            build("main() { if a b { print(\"x\"); } y as int = 1; }");
        assert_eq!(errors, 1);
        assert_eq!(program.functions[0].body.statements.len(), 1);
    }

    #[test]
    fn the_rest_of_a_statement_is_not_a_new_one() {
        let (program, errors) =
            build("main() { x as int = 1.; print(\"a\"); }");
        assert_eq!(errors, 1);
        assert_eq!(program.functions[0].body.statements.len(), 2);
    }

    #[test]
    fn a_trailing_comma_closes_a_call_too() {
        let (_, errors) = build("main() { f(1, 2,); }");
        assert_eq!(errors, 0);
        let (_, errors) = build("main() { f(,); }");
        assert_eq!(errors, 1);
    }

    fn value_of(src: &str) -> Expr {
        let (program, errors) =
            build(&format!("main() {{ x as int = {src}; }}"));
        assert_eq!(errors, 0, "не разобралось: {src}");
        let Stmt::Let(l) = &program.functions[0].body.statements[0]
        else {
            panic!("ожидалось объявление");
        };
        l.value.clone()
    }

    fn step(e: &Expr) -> (ChainOp, Vec<String>) {
        let ExprKind::ChainCall { op, block, .. } = &e.kind else {
            panic!("ожидался шаг: {e:?}");
        };
        let names = block.params.iter().map(|(n, _)| n.clone());
        (*op, names.collect())
    }

    #[test]
    fn three_names_take_a_block() {
        let e = value_of("p.then { |v| v * 2 }");
        assert_eq!(step(&e), (ChainOp::Then, vec!["v".into()]));
        let e = value_of("p.when { |v| v > 0 }");
        assert_eq!(step(&e).0, ChainOp::When);
        let e = value_of("p.or_else { 0 }");
        assert_eq!(step(&e), (ChainOp::OrElse, vec![]));
        let e = value_of("a.with(b).then { |x, y| x + y }");
        assert_eq!(step(&e).1, ["x", "y"]);
    }

    #[test]
    fn a_block_body_has_statements_and_an_answer() {
        let e = value_of("p.then { |v| w as int = v + 1; w * 2 }");
        let ExprKind::ChainCall { block, .. } = &e.kind else {
            panic!("ожидался шаг");
        };
        assert_eq!(block.body.statements.len(), 2);
    }

    #[test]
    fn steps_chain_one_after_another() {
        let e = value_of("p.then { |v| v + 1 }.or_else { 0 }");
        let ExprKind::ChainCall { base, op, .. } = &e.kind else {
            panic!("ожидался шаг");
        };
        assert_eq!(*op, ChainOp::OrElse);
        assert_eq!(step(base).0, ChainOp::Then);
    }

    #[test]
    fn brackets_let_a_block_into_a_header() {
        let (_, errors) =
            build("main() { if (p.or_else { 0 }) > 5 { } }");
        assert_eq!(errors, 0);
        let src = "main() { while (xs.find[x](x > 0).or(1)) < 9 {
            } }";
        let (_, errors) = build(src);
        assert_eq!(errors, 0);
        let (_, errors) = build("main() { if f(p.or_else { 0 }) {}}");
        assert_eq!(errors, 0);
    }

    #[test]
    fn a_header_block_is_reported_once_and_parsed() {
        let src = "main() { if p.or_else { 0 } > 5 { } }";
        let found = found_codes(src);
        assert_eq!(found, [codes::E2005]);
    }

    #[test]
    fn a_block_is_not_written_inside_a_substitution() {
        let src = "main() { a as ~int = 7;
                    print(\"{a.then { |v| v * 2 }.or(0)}\"); }";
        let found = found_codes(src);
        assert_eq!(found, [codes::E2005]);
        let lit = "struct Rect { width as int; }
                   main() { print(\"{Rect { width = 1 }}\"); }";
        assert_eq!(found_codes(lit), [codes::E2005]);
        let var = "enum Shape { Circle(r as int) }
                   main() { print(\"{Shape::Circle { r = 1 }}\"); }";
        assert_eq!(found_codes(var), [codes::E2005]);
    }

    #[test]
    fn calls_without_blocks_still_fit_a_substitution() {
        let src = "main() { xs as List<int> = [1, 2];
                    a as ~int = 7;
                    print(\"{xs.len()} {a.or(0)}\");
                    print(\"{xs.any(10..)} {xs.find[v](v > 1).or(-1)}\");
                    }";
        let (_, errors) = build(src);
        assert_eq!(errors, 0);
    }

    #[test]
    fn another_name_with_a_block_is_one_error() {
        let found = found_codes("main() { x.map { |v| v * 2 }; }");
        assert_eq!(found, [codes::E2005]);
    }

    #[test]
    fn a_variant_with_data_is_still_a_literal() {
        let e = value_of("Shape::Circle { r = 1 }");
        let literal = matches!(e.kind, ExprKind::VariantLit { .. });
        assert!(literal, "{e:?}");
    }

    #[test]
    fn every_anonymous_form_is_recognized_before_a_group() {
        let src = r#"main() {
            a as (int) as int = (x as int) as int { x + 1 };
            b as () as int = () as int { 42 };
            c as (int) as () = (x as int) { print("{x}"); };
            d as () as () = () (pure) { };
            e as int = ((x as int) as int { x + 1 })(5);
            f as int = (x as int) as int { x + 1 }(5);
            g as int = (x as int, y as int) as int {
                return x + y;
            }(1, 2);
        }"#;
        let (program, errors) = build(src);
        assert_eq!(errors, 0, "{program:#?}");
    }

    #[test]
    fn parentheses_without_a_body_stay_a_group() {
        let sum = value_of("(1 + 2) * 3");
        assert!(
            matches!(sum.kind, ExprKind::Binary { .. }),
            "{sum:?}"
        );
        let field = value_of("(s.cb)(3)");
        let ExprKind::CallValue { callee, .. } = &field.kind else {
            panic!("ожидался вызов значения: {field:?}");
        };
        assert!(matches!(callee.kind, ExprKind::Member { .. }));
        let made = value_of("(maker())(5)");
        let ExprKind::CallValue { callee, .. } = &made.kind else {
            panic!("ожидался вызов значения: {made:?}");
        };
        assert!(matches!(callee.kind, ExprKind::Call { .. }));
    }

    #[test]
    fn an_anonymous_expression_is_a_function_node() {
        let e = value_of("(x as int) as int { x + 1 }");
        let ExprKind::Fn(f) = &e.kind else {
            panic!("ожидалась анонимная функция: {e:?}");
        };
        assert_eq!(f.function.params.len(), 1);
        assert!(f.function.result.is_some());
        assert!(f.captures.is_empty());
    }
}

impl<'a> Parser<'a> {
    fn looks_like_declaration(&self) -> bool {
        if self.at(&TokenKind::Keyword(Keyword::Shadow)) {
            return true;
        }
        matches!(
            self.peek().kind,
            TokenKind::Ident(_) | TokenKind::Keyword(_)
        ) && self.tokens.get(self.pos + 1).map(|t| &t.kind)
            == Some(&TokenKind::Keyword(Keyword::As))
    }

    fn declaration(&mut self) -> Option<Stmt> {
        let is_shadow = self.eat(&TokenKind::Keyword(Keyword::Shadow));
        let (name, name_span) = self.ident("variable name")?;
        self.expect(&TokenKind::Keyword(Keyword::As), "`as`")?;
        let is_mut = self.eat(&TokenKind::Keyword(Keyword::Mut));
        let ty = self.type_name("type name")?;
        self.expect(&TokenKind::Eq, "`=`")?;
        let value = self.expression()?;
        self.end_statement();
        Some(Stmt::Let(LetStmt {
            name,
            name_span,
            is_mut,
            is_shadow,
            ty,
            value,
        }))
    }
}

fn keyword_word(k: Keyword) -> &'static str {
    match k {
        Keyword::As => "as",
        Keyword::Mut => "mut",
        Keyword::Shadow => "shadow",
        Keyword::True => "true",
        Keyword::False => "false",
        Keyword::If => "if",
        Keyword::Else => "else",
        Keyword::While => "while",
        Keyword::For => "for",
        Keyword::In => "in",
        Keyword::Break => "break",
        Keyword::Continue => "continue",
        Keyword::Return => "return",
        Keyword::Match => "match",
        Keyword::Enum => "enum",
        Keyword::Arena => "arena",
        Keyword::Create => "create",
        Keyword::Atomic => "atomic",
        Keyword::Emit => "emit",
        Keyword::Use => "use",
        Keyword::Test => "test",
        Keyword::Scenario => "scenario",
        Keyword::Assert => "assert",
        Keyword::Invariant => "invariant",
    }
}

impl<'a> Parser<'a> {
    fn comparison(&mut self) -> Option<Expr> {
        let first = self.shift()?;
        let mut rest: Vec<(BinOp, Expr)> = Vec::new();
        loop {
            let op = if self.eat(&TokenKind::Lt) {
                BinOp::Lt
            } else if self.eat(&TokenKind::LtEq) {
                BinOp::Le
            } else if self.eat(&TokenKind::Gt) {
                BinOp::Gt
            } else if self.eat(&TokenKind::GtEq) {
                BinOp::Ge
            } else {
                break;
            };
            let op_span = self.tokens[self.pos - 1].span;
            if let Some((prev, _)) = rest.last() {
                if prev.direction() != op.direction() {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E2010,
                            "chain links point opposite ways",
                            op_span,
                        )
                        .with_label("this link points the other way")
                        .with_note(
                            "split into two comparisons with `&&`",
                        ),
                    );
                }
            }
            rest.push((op, self.shift()?));
        }
        if rest.is_empty() {
            return Some(first);
        }
        if rest.len() == 1 {
            let (op, right) = rest.pop().unwrap();
            let span = first.span.to(right.span);
            return Some(Expr {
                kind: ExprKind::Binary {
                    op,
                    left: Box::new(first),
                    right: Box::new(right),
                },
                span,
            });
        }
        let span = first.span.to(rest.last().unwrap().1.span);
        Some(Expr {
            kind: ExprKind::Chain {
                first: Box::new(first),
                rest,
            },
            span,
        })
    }
}

#[cfg(test)]
mod shape_tests {
    use super::tests::{build, shape};
    use super::*;

    #[test]
    fn multiplication_binds_tighter_than_addition() {
        assert_eq!(shape("1 + 2 * 3"), "(+ 1 (* 2 3))");
        assert_eq!(shape("1 * 2 + 3"), "(+ (* 1 2) 3)");
    }

    #[test]
    fn parentheses_override_precedence() {
        assert_eq!(shape("(1 + 2) * 3"), "(* (+ 1 2) 3)");
    }

    #[test]
    fn shift_binds_looser_than_addition() {
        assert_eq!(shape("1 + 2 << 3"), "(<< (+ 1 2) 3)");
    }

    #[test]
    fn same_level_goes_left_to_right() {
        assert_eq!(shape("1 - 2 - 3"), "(- (- 1 2) 3)");
    }

    #[test]
    fn comparison_chain_is_one_node() {
        assert_eq!(
            shape("0 <= 1 < 2"),
            format!("({} 0 <= 1 < 2)", "цепь")
        );
        assert_eq!(shape("0 <= 1"), "(<= 0 1)");
    }

    #[test]
    fn chain_directions_must_agree() {
        let (_, errors) = build("main() { x as bool = 0 < 1 > 2; }");
        assert_eq!(errors, 1);
    }

    #[test]
    fn equality_does_not_chain() {
        let (_, errors) = build("main() { x as bool = 1 == 1 == 1; }");
        assert_eq!(errors, 1);
    }

    #[test]
    fn declaration_is_told_from_expression_by_the_second_token() {
        let (program, errors) =
            build("main() { a as int = 1; print(\"{a}\"); }");
        assert_eq!(errors, 0);
        assert!(matches!(
            program.functions[0].body.statements[0],
            Stmt::Let(_)
        ));
        assert!(matches!(
            program.functions[0].body.statements[1],
            Stmt::Expr(_)
        ));
    }

    #[test]
    fn substitution_becomes_an_expression() {
        let (program, errors) =
            build("main() { print(\"итого: {1 + 2}\"); }");
        assert_eq!(errors, 0);
        let Stmt::Expr(e) = &program.functions[0].body.statements[0]
        else {
            panic!()
        };
        let ExprKind::Call { args, .. } = &e.kind else {
            panic!()
        };
        let ExprKind::Str(parts) = &args[0].kind else {
            panic!()
        };
        assert_eq!(parts.len(), 2);
        assert!(matches!(&parts[1], StrPart::Expr(_)));
    }

    #[test]
    fn an_empty_substitution_is_one_message() {
        let (_, errors) = build("main() { print(\"{}\"); }");
        assert_eq!(errors, 1);
    }

    #[test]
    fn a_bracket_belongs_to_its_expression() {
        let src = "main() { x as i8 = -(-128); }";
        let (program, errors) = build(src);
        assert_eq!(errors, 0);
        let Stmt::Let(l) = &program.functions[0].body.statements[0]
        else {
            panic!("ожидалось объявление");
        };
        let span = &l.value.span;
        let at = span.start as usize..span.end as usize;
        assert_eq!(&src[at], "-(-128)");
    }
}

fn parse_fragment(
    text: &str,
    at: Span,
    sink: &mut Sink,
    depth: u32,
    enclosing: Option<(String, Vec<String>)>,
) -> Option<(Expr, u32)> {
    let file = lang_diagnostics::SourceFile::new(
        at.file,
        "substitution",
        text,
    );
    let mut inner = Sink::new();
    let tokens: Vec<Token> = lang_lexer::Lexer::new(&file, &mut inner)
        .tokenize()
        .into_iter()
        .map(|t| {
            let span = Span::new(
                at.file,
                at.start + t.span.start,
                at.start + t.span.end,
            );
            let kind = match t.kind {
                TokenKind::Str(parts) => TokenKind::Str(
                    parts
                        .into_iter()
                        .map(|p| match p {
                            LexPart::Text(text) => LexPart::Text(text),
                            LexPart::Expr(text, sp) => LexPart::Expr(
                                text,
                                Span::new(
                                    at.file,
                                    at.start + sp.start,
                                    at.start + sp.end,
                                ),
                            ),
                        })
                        .collect(),
                ),
                other => other,
            };
            Token { kind, span }
        })
        .collect();
    let collected: Vec<_> = inner.diagnostics().to_vec();
    for mut d in collected {
        if let Some(primary) = d.primary.as_mut() {
            primary.span = Span::new(
                at.file,
                at.start + primary.span.start,
                at.start + primary.span.end,
            );
        }
        for label in &mut d.secondary {
            label.span = Span::new(
                at.file,
                at.start + label.span.start,
                at.start + label.span.end,
            );
        }
        sink.push(d);
    }
    sink.absorb_hidden(&inner);
    let mut inner = Parser {
        tokens,
        pos: 0,
        sink,
        depth,
        peak: depth,
        no_struct_lit: false,
        no_bare_block: false,
        in_substitution: true,
        dropped_arm: false,
        tail_ok: false,
        tail_statement: false,
        enclosing,
    };
    if inner.at(&TokenKind::Eof) {
        inner.sink.push(
            Diagnostic::error(codes::E2011, "empty substitution", at)
                .with_label("this substitution is empty")
                .with_note("write an expression between the braces"),
        );
        return None;
    }
    if let Some(brace) = inner
        .tokens
        .iter()
        .find(|t| matches!(t.kind, TokenKind::LBrace))
    {
        inner.sink.push(
            Diagnostic::error(
                codes::E2005,
                "braces `{ ... }` are not written inside a string \
                 substitution",
                brace.span,
            )
            .with_label("nested braces start here")
            .with_note(
                "take the value into a name first: \
                 `v as ... = ...; print(\"{v}\")`",
            ),
        );
    }
    let result = inner.expression()?;
    if !inner.at(&TokenKind::Eof) {
        inner.sink.push(
            Diagnostic::error(
                codes::E2012,
                "extra text in the substitution",
                inner.peek().span,
            )
            .with_label("this text is outside the expression")
            .with_note("only one expression fits between the braces"),
        );
        return None;
    }
    Some((result, inner.peak))
}

impl<'a> Parser<'a> {
    fn if_stmt(&mut self) -> Option<Stmt> {
        self.expect(&TokenKind::Keyword(Keyword::If), "`if`")?;
        let cond = self.header_expr(true)?;
        let then_block = self.block()?;
        let else_block =
            if self.eat(&TokenKind::Keyword(Keyword::Else)) {
                if self.at(&TokenKind::Keyword(Keyword::If)) {
                    self.deeper()?;
                    let inner = self.if_stmt();
                    self.depth -= 1;
                    let inner = inner?;
                    let span = inner.span();
                    Some(Block {
                        statements: vec![inner],
                        span,
                        tail: false,
                    })
                } else {
                    Some(self.block()?)
                }
            } else {
                None
            };
        Some(Stmt::If(IfStmt {
            cond,
            then_block,
            else_block,
        }))
    }
}

impl<'a> Parser<'a> {
    fn while_stmt(&mut self) -> Option<Stmt> {
        self.expect(&TokenKind::Keyword(Keyword::While), "`while`")?;
        let cond = self.header_expr(true)?;
        let body = self.block()?;
        Some(Stmt::While(WhileStmt { cond, body }))
    }

    fn for_stmt(&mut self) -> Option<Stmt> {
        self.expect(&TokenKind::Keyword(Keyword::For), "`for`")?;
        let (name, name_span) = self.ident("loop variable name")?;
        self.expect(&TokenKind::Keyword(Keyword::In), "`in`")?;
        let source = self.header_expr(false)?;
        let body = self.block()?;
        Some(Stmt::For(ForStmt {
            name,
            name_span,
            source,
            body,
        }))
    }

    fn looks_like_assignment(&self) -> bool {
        self.scan_place(self.pos)
            .and_then(|at| self.tokens.get(at))
            .is_some_and(|t| assigns(&t.kind))
    }

    fn skip_balanced(
        &self,
        mut at: usize,
        open: &TokenKind,
        close: &TokenKind,
    ) -> Option<usize> {
        let mut depth = 0usize;
        loop {
            match self.tokens.get(at).map(|t| &t.kind) {
                Some(k) if k == open => depth += 1,
                Some(k) if k == close => depth -= 1,
                Some(TokenKind::Eof) | None => return None,
                _ => {}
            }
            at += 1;
            if depth == 0 {
                return Some(at);
            }
        }
    }

    fn scan_unary_place(&self, mut at: usize) -> Option<usize> {
        loop {
            match self.tokens.get(at).map(|t| &t.kind) {
                Some(
                    TokenKind::Minus
                    | TokenKind::Bang
                    | TokenKind::Star,
                ) => at += 1,
                Some(TokenKind::Amp) => {
                    at += 1;
                    if matches!(
                        self.tokens.get(at).map(|t| &t.kind),
                        Some(TokenKind::Keyword(Keyword::Mut))
                    ) {
                        at += 1;
                    }
                }
                _ => break,
            }
        }
        at = match self.tokens.get(at).map(|t| &t.kind) {
            Some(TokenKind::Ident(_)) => at + 1,
            Some(TokenKind::LParen) => self.skip_balanced(
                at,
                &TokenKind::LParen,
                &TokenKind::RParen,
            )?,
            _ => return None,
        };
        loop {
            match self.tokens.get(at).map(|t| &t.kind) {
                Some(TokenKind::Dot) => {
                    if !matches!(
                        self.tokens.get(at + 1).map(|t| &t.kind),
                        Some(TokenKind::Ident(_))
                    ) {
                        return None;
                    }
                    at += 2;
                }
                Some(TokenKind::ColonColon) => {
                    if !matches!(
                        self.tokens.get(at + 1).map(|t| &t.kind),
                        Some(TokenKind::Ident(_))
                    ) {
                        return None;
                    }
                    at += 2;
                }
                Some(TokenKind::LBracket) => {
                    at = self.skip_balanced(
                        at,
                        &TokenKind::LBracket,
                        &TokenKind::RBracket,
                    )?;
                }
                Some(TokenKind::LParen) => {
                    at = self.skip_balanced(
                        at,
                        &TokenKind::LParen,
                        &TokenKind::RParen,
                    )?;
                }
                _ => return Some(at),
            }
        }
    }

    fn scan_place(&self, at: usize) -> Option<usize> {
        let mut at = match self.tokens.get(at).map(|t| &t.kind) {
            Some(TokenKind::Ident(_)) => at + 1,
            Some(TokenKind::Star) => self.scan_unary_place(at + 1)?,
            Some(TokenKind::LParen) => {
                let end = self.scan_place(at + 1)?;
                if !matches!(
                    self.tokens.get(end).map(|t| &t.kind),
                    Some(TokenKind::RParen)
                ) {
                    return None;
                }
                end + 1
            }
            _ => return None,
        };
        loop {
            match self.tokens.get(at).map(|t| &t.kind) {
                Some(TokenKind::Dot) => {
                    if !matches!(
                        self.tokens.get(at + 1).map(|t| &t.kind),
                        Some(TokenKind::Ident(_))
                    ) {
                        return None;
                    }
                    at += 2;
                }
                Some(TokenKind::LBracket) => {
                    at = self.skip_balanced(
                        at,
                        &TokenKind::LBracket,
                        &TokenKind::RBracket,
                    )?;
                }
                _ => return Some(at),
            }
        }
    }

    fn assign_place(
        &mut self,
    ) -> Option<(PlaceRoot, Vec<Step>, Vec<Span>)> {
        let (root, mut path, mut ends) =
            if self.eat(&TokenKind::LParen) {
                self.deeper()?;
                let inner = self.assign_place();
                self.depth -= 1;
                let inner = inner?;
                self.expect(&TokenKind::RParen, "`)`")?;
                inner
            } else if self.at(&TokenKind::Star) {
                let star = self.bump().span;
                self.deeper()?;
                let ptr = self.unary();
                self.depth -= 1;
                let ptr = ptr?;
                let span = star.to(ptr.span);
                (
                    PlaceRoot::Deref(Box::new(ptr), span),
                    Vec::new(),
                    Vec::new(),
                )
            } else {
                let (name, name_span) = self.ident("variable name")?;
                (
                    PlaceRoot::Named(name, name_span),
                    Vec::new(),
                    Vec::new(),
                )
            };
        loop {
            if self.eat(&TokenKind::Dot) {
                let (field, at) = self.ident("field name")?;
                path.push(Step::Field(field, at));
                ends.push(at);
                continue;
            }
            if self.at(&TokenKind::LBracket) {
                self.bump();
                path.push(Step::Index(self.expression()?));
                let end = self.expect(&TokenKind::RBracket, "`]`")?;
                ends.push(end);
                continue;
            }
            break;
        }
        Some((root, path, ends))
    }

    fn assignment(&mut self) -> Option<Stmt> {
        let (root, path, ends) = self.assign_place()?;
        let op = compound_op(&self.peek().kind);
        if op.is_some() {
            self.bump();
        } else {
            self.expect(&TokenKind::Eq, "`=`")?;
        }
        let value = self.expression()?;
        self.end_statement();
        let (name, name_span, deref) = match root {
            PlaceRoot::Named(name, at) => (name, at, None),
            PlaceRoot::Deref(ptr, at) => {
                (String::new(), at, Some(ptr))
            }
        };
        Some(Stmt::Assign(AssignStmt {
            name,
            name_span,
            deref,
            path,
            op,
            ends,
            value,
        }))
    }

    fn jump_stmt(&mut self) -> Option<Stmt> {
        let span = self.peek().span;
        if self.eat(&TokenKind::Keyword(Keyword::Break)) {
            self.end_statement();
            return Some(Stmt::Break(span));
        }
        if self.eat(&TokenKind::Keyword(Keyword::Continue)) {
            self.end_statement();
            return Some(Stmt::Continue(span));
        }
        None
    }
}

impl<'a> Parser<'a> {
    fn range(&mut self) -> Option<Expr> {
        let start = self.or()?;
        if !self.eat(&TokenKind::DotDot) {
            return Some(start);
        }
        let dots = self.tokens[self.pos - 1].span;
        let end = if self.range_ends_here() {
            None
        } else {
            Some(Box::new(self.or()?))
        };
        let last = end.as_ref().map_or(dots, |e| e.span);
        Some(Expr {
            span: start.span.to(last),
            kind: ExprKind::Range {
                start: Box::new(start),
                end,
            },
        })
    }

    fn range_ends_here(&self) -> bool {
        matches!(
            self.peek().kind,
            TokenKind::LBrace
                | TokenKind::RBrace
                | TokenKind::Semi
                | TokenKind::RParen
                | TokenKind::RBracket
                | TokenKind::Comma
                | TokenKind::FatArrow
                | TokenKind::Eof
        )
    }
}

#[cfg(test)]
mod range_tests {
    use super::tests::build;
    use super::*;

    fn bounds(src: &str) -> (Expr, Option<Expr>) {
        let (program, errors) =
            build(&format!("main() {{ x as int = {src}; }}"));
        assert_eq!(errors, 0, "не разобралось: {src}");
        let Stmt::Let(l) = &program.functions[0].body.statements[0]
        else {
            panic!("ожидалось объявление");
        };
        let ExprKind::Range { start, end } = &l.value.kind else {
            panic!("ожидался диапазон: {src}");
        };
        (*start.clone(), end.as_ref().map(|e| *e.clone()))
    }

    #[test]
    fn a_range_binds_loosest() {
        let (start, end) = bounds("0..n + 1");
        assert_eq!(start.kind, ExprKind::Int("0".into()));
        let end = end.expect("правая граница");
        let ExprKind::Binary { op, .. } = &end.kind else {
            panic!("ожидалась сумма: {end:?}");
        };
        assert_eq!(*op, BinOp::Add);
    }

    #[test]
    fn an_open_range_has_no_end() {
        let (_, end) = bounds("low..");
        assert!(end.is_none());
        let (_, errors) = build("main() { for b in low.. { } }");
        assert_eq!(errors, 0);
    }

    #[test]
    fn ranges_do_not_chain() {
        let (_, errors) = build("main() { x as int = 0..1..2; }");
        assert_eq!(errors, 1);
    }
}

#[cfg(test)]
mod search_tests {
    use super::tests::build;
    use super::*;

    fn search(src: &str) -> (SearchOp, SearchHead) {
        let (program, errors) =
            build(&format!("main() {{ x as int = {src}; }}"));
        assert_eq!(errors, 0, "не разобралось: {src}");
        let Stmt::Let(l) = &program.functions[0].body.statements[0]
        else {
            panic!("ожидалось объявление");
        };
        let ExprKind::SearchCall { op, head, .. } = l.value.kind.clone()
        else {
            panic!("ожидался поиск: {src}");
        };
        (op, *head)
    }

    #[test]
    fn a_slot_binds_the_element_name() {
        let (op, head) = search("xs.find[v](v > 3)");
        assert_eq!(op, SearchOp::Find);
        let SearchHead::Bind { pattern, .. } = head else {
            panic!("ожидался слот");
        };
        let Pattern::Bind { name, .. } = pattern else {
            panic!("ожидалось имя");
        };
        assert_eq!(name, "v");
    }

    #[test]
    fn a_rule_is_one_expression() {
        let (op, head) = search("xs.any(10..)");
        assert_eq!(op, SearchOp::Any);
        let SearchHead::Arg(arg) = head else {
            panic!("ожидалось правило");
        };
        assert!(matches!(arg.kind, ExprKind::Range { .. }));
    }

    #[test]
    fn count_takes_the_same_forms() {
        let (op, _) = search("xs.count[v](v % 2 == 0)");
        assert_eq!(op, SearchOp::Count);
    }

    #[test]
    fn a_field_named_find_still_indexes() {
        let (program, errors) = build(
            "main() { x as int = b.find[0]; }",
        );
        assert_eq!(errors, 0);
        let Stmt::Let(l) = &program.functions[0].body.statements[0]
        else {
            panic!("ожидалось объявление");
        };
        assert!(matches!(l.value.kind, ExprKind::Index { .. }));
    }

    #[test]
    fn a_slot_without_a_name_is_refused() {
        let (_, errors) =
            build("main() { x as int = xs.find[_](true); }");
        assert_eq!(errors, 1);
    }

    #[test]
    fn a_search_takes_one_rule() {
        let (_, errors) =
            build("main() { x as int = xs.find(1, 2); }");
        assert_eq!(errors, 1);
    }

    #[test]
    fn empty_parens_stay_a_method_call() {
        let (program, errors) =
            build("main() { x as int = c.count(); }");
        assert_eq!(errors, 0);
        let Stmt::Let(l) = &program.functions[0].body.statements[0]
        else {
            panic!("ожидалось объявление");
        };
        assert!(matches!(l.value.kind, ExprKind::MethodCall { .. }));
    }
}

impl<'a> Parser<'a> {
    fn return_stmt(&mut self) -> Option<Stmt> {
        let span = self.peek().span;
        self.expect(&TokenKind::Keyword(Keyword::Return), "`return`")?;
        let value = if self.at(&TokenKind::Semi) {
            None
        } else {
            Some(self.expression()?)
        };
        self.end_statement();
        Some(Stmt::Return(ReturnStmt { value, span }))
    }
}

impl<'a> Parser<'a> {
    fn body(&mut self, answers: bool) -> Option<Block> {
        let mut body = self.braced(true)?;
        if !body.tail {
            return Some(body);
        }
        body.tail = false;
        let Some(Stmt::Expr(value)) = body.statements.pop() else {
            unreachable!("хвост — всегда выражение");
        };
        if answers {
            let span = value.span;
            body.statements.push(Stmt::Return(ReturnStmt {
                value: Some(value),
                span,
            }));
            return Some(body);
        }
        self.sink.push(
            Diagnostic::error(
                codes::E2001,
                "expected `;`, found `}`",
                self.tokens[self.pos - 1].span,
            )
            .with_note(
                "no result without `as`: add `;` or declare the type",
            ),
        );
        body.statements.push(Stmt::Expr(value));
        Some(body)
    }
}

impl<'a> Parser<'a> {
    fn match_expr(&mut self) -> Option<Expr> {
        let start = self.peek().span;
        self.expect(&TokenKind::Keyword(Keyword::Match), "`match`")?;
        let scrutinee = self.header_expr(false)?;
        self.expect(&TokenKind::LBrace, "`{`")?;
        let mut arms = Vec::new();
        while !self.at(&TokenKind::RBrace) && !self.at(&TokenKind::Eof)
        {
            let arm = self.arm()?;
            if !std::mem::take(&mut self.dropped_arm) {
                arms.push(arm);
            }
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        let close = self.expect(&TokenKind::RBrace, "`}`")?;
        Some(Expr {
            kind: ExprKind::Match(MatchExpr {
                scrutinee: Box::new(scrutinee),
                arms,
            }),
            span: start.to(close),
        })
    }

    fn arm(&mut self) -> Option<Arm> {
        let start = self.peek().span;
        let removed = self.at_word("ok")
            && self.next_is(&TokenKind::LParen)
            || self.at_removed("fail");
        let pattern = if self.at_wildcard() {
            self.pos += 1;
            Pattern::Wildcard
        } else if self.at(&TokenKind::Tilde)
            && self.next_is(&TokenKind::FatArrow)
        {
            Pattern::Absent(self.bump().span)
        } else if matches!(self.peek().kind, TokenKind::Ident(_))
            && self.next_is(&TokenKind::Keyword(Keyword::As))
        {
            let (name, name_span) = self.ident("name")?;
            self.bump();
            let ty = self.type_name("type of the value")?;
            Pattern::Typed {
                name,
                name_span,
                ty,
            }
        } else if removed {
            self.removed(
                start,
                "this pattern was removed",
                "an absence is handled by steps: `.then`, `.or`, \
                 `.or_else`; `match` is for ordinary values",
            );
            while !self.at(&TokenKind::FatArrow)
                && !self.at(&TokenKind::Eof)
            {
                self.bump();
            }
            self.dropped_arm = true;
            Pattern::Wildcard
        } else {
            self.parse_pattern(true, false, false)?
        };
        self.expect(&TokenKind::FatArrow, "`=>`")?;
        if self.at_removed("fail") {
            let at = self.bump().span;
            self.removed(
                at,
                "`fail` was removed",
                "an absence comes from a step: `.when { ... }`, \
                 `.first()` or `.or_return()`",
            );
        }
        let value = if self.at(&TokenKind::LBrace) {
            let block = self.braced(true)?;
            Expr {
                span: block.span,
                kind: ExprKind::Block(Box::new(block)),
            }
        } else {
            self.expression()?
        };
        let span = start.to(value.span);
        Some(Arm {
            pattern,
            value,
            span,
        })
    }

    fn at_wildcard(&self) -> bool {
        self.at_word("_")
    }

    fn at_word(&self, word: &str) -> bool {
        let TokenKind::Ident(name) = &self.peek().kind else {
            return false;
        };
        name == word
    }
}

const MAX_NESTING: u32 = 256;

#[cfg(test)]
mod nesting_tests {
    use super::tests::build;

    #[test]
    fn too_deep_is_reported_not_crashed() {
        let deep = format!(
            "main() {{ a as int = {}1{}; }}",
            "(".repeat(2000),
            ")".repeat(2000)
        );
        let (_program, errors) = build(&deep);
        assert!(
            errors > 0,
            "глубокая вложенность обязана быть замечена"
        );
    }

    #[test]
    fn a_long_row_is_deep_too() {
        let row = format!(
            "main() {{ a as int = {}1; }}",
            "1 + ".repeat(5000)
        );
        let (_program, errors) = build(&row);
        assert!(errors > 0, "длинный ряд обязан быть замечен");
    }

    #[test]
    fn a_tower_of_nots_is_deep_too() {
        let tower = format!(
            "main() {{ a as bool = {}true; }}",
            "!".repeat(5000)
        );
        let (_program, errors) = build(&tower);
        assert!(errors > 0, "башня отрицаний обязана быть замечена");
    }

    #[test]
    fn nested_blocks_are_deep_too() {
        let blocks = format!(
            "main() {{ {} print(\"да\"); {} }}",
            "if true {".repeat(1000),
            "}".repeat(1000)
        );
        let (_program, errors) = build(&blocks);
        assert_eq!(errors, 1, "вложенные блоки обязаны быть замечены");
    }

    #[test]
    fn a_mixture_is_counted_as_one_tree() {
        let mut row = String::from("1");
        for _ in 0..50 {
            row = format!("({row}{})", " + 1".repeat(10));
        }
        let (_program, errors) =
            build(&format!("main() {{ a as int = {row}; }}"));
        assert!(
            errors > 0,
            "смесь скобок и ряда обязана быть \
                             замечена"
        );

        let chain = format!(
            "main() {{ a as int = {}a{}; }}",
            "(".repeat(50),
            ").b.b.b.b.b.b".repeat(50)
        );
        let (_program, errors) = build(&chain);
        assert!(
            errors > 0,
            "смесь скобок и цепочки обязана быть \
                             замечена"
        );

        let layers = format!(
            "main() {{ a as {}int{} = []; }}",
            "List<~(".repeat(300),
            ")>".repeat(300)
        );
        let (_program, errors) = build(&layers);
        assert!(errors > 0, "слои внутри типа обязаны быть замечены");
        let brackets =
            format!("main() {{ a as ~{}int{} = 1; }}",
                "(".repeat(5000), ")".repeat(5000));
        let (_program, errors) = build(&brackets);
        assert!(errors > 0, "скобки типа обязаны быть замечены");
    }

    #[test]
    fn else_if_and_substitution_are_levels_too() {
        let chain = format!(
            "main() {{ if true {{ }}{} }}",
            " else if true { }".repeat(1000)
        );
        let (_program, errors) = build(&chain);
        assert!(errors > 0, "цепочка else if обязана быть замечена");

        let nested = format!(
            "main() {{ print({}x{}); }}",
            "\"{".repeat(1000),
            "}\"".repeat(1000)
        );
        let (_program, errors) = build(&nested);
        assert!(
            errors > 0,
            "вложенные подстановки обязаны быть \
                             замечены"
        );
    }

    #[test]
    fn a_wide_row_is_not_deep() {
        let wide = format!(
            "main() {{ a as List<int> = [{}0]; }}",
            "p.x + q.y, ".repeat(300)
        );
        let (_program, errors) = build(&wide);
        assert_eq!(errors, 0);
    }

    #[test]
    fn a_row_of_reasonable_length_passes() {
        let row = format!(
            "main() {{ a as int = {}1; }}",
            "1 + ".repeat(249)
        );
        let (_program, errors) = build(&row);
        assert_eq!(errors, 0);
    }

    #[test]
    fn normal_nesting_passes() {
        let (_program, errors) =
            build("main() { a as int = ((1 + 2) * (3 - 4)); }");
        assert_eq!(errors, 0);
    }
}

impl<'a> Parser<'a> {
    fn type_name(&mut self, what: &str) -> Option<TypeExpr> {
        let entry = self.depth;
        self.deeper()?;
        let got = self.type_name_inner(what);
        self.depth = entry;
        got
    }

    fn type_name_inner(&mut self, what: &str) -> Option<TypeExpr> {
        let start = self.peek().span;
        if self.eat(&TokenKind::Tilde) {
            if self.at(&TokenKind::Tilde) {
                self.double_optional();
                return None;
            }
            let inner = if self.at(&TokenKind::LParen) {
                self.paren_type(what)?
            } else {
                self.type_path(what)?
            };
            return Some(TypeExpr {
                span: start.to(inner.span),
                kind: TypeExprKind::Optional(Box::new(inner)),
            });
        }
        if self.eat(&TokenKind::Star) {
            let mutable = self.eat(&TokenKind::Keyword(Keyword::Mut));
            let inner = self.type_name(what)?;
            return Some(TypeExpr {
                span: start.to(inner.span),
                kind: TypeExprKind::Ptr {
                    mutable,
                    inner: Box::new(inner),
                },
            });
        }
        if self.at(&TokenKind::LParen) {
            return self.paren_type(what);
        }
        self.type_path(what)
    }

    fn type_path(&mut self, what: &str) -> Option<TypeExpr> {
        let start = self.peek().span;
        let (mut name, mut span) = self.ident(what)?;
        let mut has_path = false;
        while self.eat(&TokenKind::ColonColon) {
            has_path = true;
            let (part, part_span) = self.ident("type name")?;
            name.push_str("::");
            name.push_str(&part);
            span = part_span;
        }
        if !has_path && name == "State" {
            return self.own_type(span);
        }
        if !has_path && name == "Outcome" && self.at(&TokenKind::Lt) {
            let (inner, at) = self.outcome_type(start)?;
            self.removed(
                at,
                "`Outcome` was removed",
                "a result that may be absent is `~T`",
            );
            return Some(TypeExpr {
                span: at,
                kind: TypeExprKind::Optional(Box::new(inner)),
            });
        }
        let name_span = start.to(span);
        let mut args = Vec::new();
        if self.eat(&TokenKind::Lt) {
            loop {
                args.push(self.type_name("argument type")?);
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            span = self.close_angle()?;
        }
        Some(TypeExpr {
            kind: TypeExprKind::Named { name, name_span, args },
            span: start.to(span),
        })
    }

    fn own_type(&mut self, at: Span) -> Option<TypeExpr> {
        let Some((name, generics)) = self.enclosing.clone() else {
            self.outside_state(at);
            return Some(TypeExpr::named("State", at));
        };
        let full = TypeExpr {
            kind: TypeExprKind::Named {
                name,
                name_span: at,
                args: generics
                    .into_iter()
                    .map(|name| TypeExpr::named(name, at))
                    .collect(),
            },
            span: at,
        };
        if self.at(&TokenKind::Lt) {
            self.sink.push(
                Diagnostic::error(
                    codes::E3006,
                    format!("`State` already names `{full}`"),
                    at,
                )
                .with_label("`State` takes no type arguments")
                .with_note("write `State` alone"),
            );
        }
        Some(full)
    }

    fn own_name(&mut self, at: Span) -> String {
        match self.enclosing.clone() {
            Some((name, _)) => name,
            None => {
                self.outside_state(at);
                "State".to_string()
            }
        }
    }

    fn outside_state(&mut self, at: Span) {
        self.sink.push(
            Diagnostic::error(
                codes::E3006,
                "`State` names a type only inside its own declaration",
                at,
            )
            .with_label("there is no type around this")
            .with_note(
                "outside a `struct`, `entity` or `cell`, name the \
                 type itself",
            ),
        );
    }

    fn result_type(&mut self) -> Option<TypeExpr> {
        let ty = self.type_name("result type")?;
        if matches!(ty.kind, TypeExprKind::Fn { .. }) {
            self.sink.push(
                Diagnostic::error(
                    codes::E2001,
                    "a function result of function type needs \
                     parentheses",
                    ty.span,
                )
                .with_note(format!("write `as ({ty})`")),
            );
        }
        Some(ty)
    }

    fn paren_type(&mut self, what: &str) -> Option<TypeExpr> {
        let opening = self.pos;
        let open = self.expect(&TokenKind::LParen, "`(`")?;
        let mut params = Vec::new();
        while !self.at(&TokenKind::RParen) {
            params.push(self.type_name(what)?);
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        let close = self.expect(&TokenKind::RParen, "`)`")?;
        if self.at(&TokenKind::Minus) && self.next_is(&TokenKind::Gt) {
            self.pos = opening;
            self.unexpected(what);
            return None;
        }
        if !self.eat(&TokenKind::Keyword(Keyword::As)) {
            if params.len() != 1 {
                self.expect(&TokenKind::Keyword(Keyword::As), "`as`")?;
                return None;
            }
            return Some(TypeExpr {
                kind: TypeExprKind::Group(Box::new(params.remove(0))),
                span: open.to(close),
            });
        }
        let result = if self.at(&TokenKind::LParen) && self.next_is(&TokenKind::RParen) {
            self.bump();
            self.bump();
            None
        } else {
            Some(Box::new(self.type_name("function result type")?))
        };
        let mut contracts = None;
        if self.eat(&TokenKind::LParen) {
            let mut words = Vec::new();
            if !self.eat(&TokenKind::RParen) {
                loop {
                    words.push(self.ident("contract name")?);
                    if !self.eat(&TokenKind::Comma) {
                        break;
                    }
                }
                self.expect(&TokenKind::RParen, "`)`")?;
            }
            contracts = Some(words);
        }
        Some(TypeExpr {
            kind: TypeExprKind::Fn { params, result, contracts },
            span: open.to(self.tokens[self.pos - 1].span),
        })
    }

    fn double_optional(&mut self) {
        self.sink.push(
            Diagnostic::error(
                codes::E2006,
                "two optional layers need brackets",
                self.peek().span,
            )
            .with_label("a second `~` right after the first")
            .with_note(
                "write `~(~T)`: the bracket shows where the outer \
                 layer ends",
            ),
        );
    }

    fn close_angle(&mut self) -> Option<Span> {
        if self.at(&TokenKind::Shr) {
            let span = self.peek().span;
            self.tokens[self.pos].kind = TokenKind::Gt;
            self.tokens[self.pos].span.start += 1;
            return Some(Span::new(span.file, span.start, span.start + 1));
        }
        self.expect(&TokenKind::Gt, "`>`")
    }

    fn outcome_type(&mut self, start: Span) -> Option<(TypeExpr, Span)> {
        self.expect(&TokenKind::Lt, "`<`")?;
        let inner = self.type_name("result type")?;
        if self.eat(&TokenKind::Comma) {
            self.type_name("error type")?;
            let end = self.close_angle()?;
            return Some((inner, start.to(end)));
        }
        self.expect(&TokenKind::Bang, "`!`")?;
        let mut names = Vec::new();
        loop {
            let (name, _) = self.ident("enum name")?;
            names.push(name);
            if !self.eat(&TokenKind::Pipe) {
                break;
            }
        }
        let end = self.close_angle()?;
        let _ = names;
        Some((inner, start.to(end)))
    }
}

impl<'a> Parser<'a> {
    fn condition(&mut self) -> Option<Expr> {
        self.check()
    }

    fn check(&mut self) -> Option<Expr> {
        let subject = self.expression()?;
        if self.at_word("within") {
            self.pos += 1;
            let list = self.expression()?;
            let span = subject.span.to(list.span);
            return Some(Expr {
                kind: ExprKind::Within {
                    at: Box::new(subject),
                    list: Box::new(list),
                },
                span,
            });
        }
        Some(subject)
    }
}

impl<'a> Parser<'a> {
    fn inline_block(&mut self) -> Option<InlineBlock> {
        let open = self.expect(&TokenKind::LBrace, "`{`")?;
        let mut params = Vec::new();
        if self.eat(&TokenKind::Pipe) {
            loop {
                params.push(self.ident("block parameter name")?);
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(&TokenKind::Pipe, "`|`")?;
        }
        let body = self.block_body(open)?;
        Some(InlineBlock { params, body })
    }

    fn chain_step(
        &mut self,
        base: Expr,
        op: ChainOp,
        op_span: Span,
    ) -> Option<Expr> {
        if !self.in_substitution && self.no_bare_block {
            self.sink.push(
                Diagnostic::error(
                    codes::E2005,
                    "a step with a block in a header needs round \
                     brackets",
                    op_span,
                )
                .with_label("this step takes a block")
                .with_note(
                    "write the expression in brackets: \
                     `if (p.or_else { 0 }) > 5 { ... }`",
                ),
            );
        }
        let block = self.inline_block()?;
        let span = base.span.to(block.body.span);
        Some(Expr {
            kind: ExprKind::ChainCall {
                base: Box::new(base),
                op,
                op_span,
                block: Box::new(block),
            },
            span,
        })
    }

    fn slot_ahead(&self) -> bool {
        let mut depth = 0usize;
        for (i, t) in self.tokens[self.pos..].iter().enumerate() {
            match t.kind {
                TokenKind::LBracket => depth += 1,
                TokenKind::RBracket => {
                    depth -= 1;
                    if depth == 0 {
                        return self
                            .tokens
                            .get(self.pos + i + 1)
                            .is_some_and(|n| {
                                n.kind == TokenKind::LParen
                            });
                    }
                }
                TokenKind::Eof => return false,
                _ => {}
            }
        }
        false
    }

    fn search_arg(
        &mut self,
        base: Expr,
        op: SearchOp,
        op_span: Span,
    ) -> Option<Expr> {
        self.expect(&TokenKind::LParen, "`(`")?;
        let head = if self.at(&TokenKind::LBracket)
            && self.next_is(&TokenKind::DotDot)
        {
            self.list_pattern_rejected()?;
            return None;
        } else if self.at_wildcard() {
            let span = self.bump().span;
            SearchHead::Pattern {
                pattern: Pattern::Wildcard,
                span,
            }
        } else if let Some(pattern) = self.variant_pattern_mode(false) {
            let span = pattern_span(&pattern, op_span);
            SearchHead::Pattern { pattern, span }
        } else if self.record_follows()
        {
            let start = self.pos;
            let pattern = self.record_pattern(false)?;
            if record_has_pattern(&pattern) {
                let span = pattern_span(&pattern, op_span);
                SearchHead::Pattern { pattern, span }
            } else {
                self.pos = start;
                SearchHead::Arg(self.expression()?)
            }
        } else {
            SearchHead::Arg(self.expression()?)
        };
        if self.at(&TokenKind::Comma) {
            self.sink.push(
                Diagnostic::error(
                    codes::E2001,
                    "a search takes one rule".to_string(),
                    self.peek().span,
                )
                .with_label("second argument here")
                .with_note(
                    "the rule is one value, one range or \
                     `find[name](condition)`",
                ),
            );
            return None;
        }
        let close = self.expect(&TokenKind::RParen, "`)`")?;
        let span = base.span.to(close);
        Some(Expr {
            kind: ExprKind::SearchCall {
                base: Box::new(base),
                op,
                op_span,
                head: Box::new(head),
            },
            span,
        })
    }

    fn search_slot(
        &mut self,
        base: Expr,
        op: SearchOp,
        op_span: Span,
    ) -> Option<Expr> {
        let open = self.expect(&TokenKind::LBracket, "`[`")?;
        let outer = self.lift();
        let pattern = self.parse_pattern(true, true, true);
        self.restore(outer);
        let pattern = pattern?;
        let close_b = self.expect(&TokenKind::RBracket, "`]`")?;
        let pattern_span = match &pattern {
            Pattern::Bind { span, .. } => *span,
            _ => open.to(close_b),
        };
        if pattern.bindings().is_empty() {
            self.sink.push(
                Diagnostic::error(
                    codes::E2020,
                    "a search slot binds a name".to_string(),
                    pattern_span,
                )
                .with_label("this names nothing")
                .with_help(
                    "name an element or field: `find[v](v > 3)`, or \
                     drop the brackets: `find(2)`",
                ),
            );
        }
        self.expect(&TokenKind::LParen, "`(`")?;
        let cond = self.expression()?;
        let close = self.expect(&TokenKind::RParen, "`)`")?;
        let span = base.span.to(close);
        Some(Expr {
            kind: ExprKind::SearchCall {
                base: Box::new(base),
                op,
                op_span,
                head: Box::new(SearchHead::Bind {
                    pattern,
                    pattern_span,
                    cond: Box::new(cond),
                }),
            },
            span,
        })
    }

    fn block_not_allowed(&mut self, name: &str, at: Span) {
        if self.in_substitution {
            return;
        }
        self.sink.push(
            Diagnostic::error(
                codes::E2005,
                format!("`.{name}` does not take a block"),
                at,
            )
            .with_label("a block follows this name")
            .with_note(
                "a block follows only `then`, `when` and `or_else`; \
                 other methods take arguments in round brackets",
            ),
        );
    }
}

impl<'a> Parser<'a> {
    fn at_removed(&self, word: &str) -> bool {
        if !self.at_word(word) {
            return false;
        }
        let Some(next) = self.tokens.get(self.pos + 1) else {
            return false;
        };
        match &next.kind {
            TokenKind::Ident(after) => {
                after != "within"
            }
            TokenKind::Int(_)
            | TokenKind::Dec(_)
            | TokenKind::Float(_)
            | TokenKind::Char(_)
            | TokenKind::Str(_)
            | TokenKind::Keyword(Keyword::True)
            | TokenKind::Keyword(Keyword::False) => true,
            TokenKind::LBrace => word == "try" && !self.no_struct_lit,
            _ => false,
        }
    }

    fn fail_stmt(&mut self) -> Option<Stmt> {
        let span = self.bump().span;
        self.removed(
            span,
            "`fail` was removed",
            "a function that may not answer returns `~T`: leave \
             with `.or_return()` or answer with `.when { ... }`",
        );
        let value = self.expression()?;
        self.end_statement();
        Some(Stmt::Discard(value))
    }

    fn removed(&mut self, at: Span, what: &str, instead: &str) {
        self.sink.push(
            Diagnostic::error(codes::E2015, what.to_string(), at)
                .with_label("this form is not in the language")
                .with_note(instead.to_string()),
        );
    }

    fn unwrap_call(
        &mut self,
        base: Expr,
        name: &str,
        at: Span,
    ) -> Option<Expr> {
        self.expect(&TokenKind::LParen, "`(`")?;
        let value = if self.at(&TokenKind::RParen) {
            None
        } else {
            Some(self.expression()?)
        };
        let close = self.expect(&TokenKind::RParen, "`)`")?;
        let span = base.span.to(close);
        let whole = at.to(close);
        match (name, value) {
            ("or_return", None) => Some(Expr {
                kind: ExprKind::OrReturn {
                    base: Box::new(base),
                },
                span,
            }),
            ("or_return", Some(_)) => {
                self.removed(
                    whole,
                    "`.or_return(value)` was removed",
                    "`.or_return()` leaves with the same absence; a \
                     replacement is `.or(value)`",
                );
                Some(base)
            }
            ("or_value", Some(d)) => {
                self.removed(
                    whole,
                    "`.or_value(...)` was removed",
                    "the replacement is written `.or(...)`",
                );
                Some(Expr {
                    kind: ExprKind::MethodCall {
                        base: Box::new(base),
                        name: "or".to_string(),
                        name_span: at,
                        args: vec![d],
                    },
                    span,
                })
            }
            _ => {
                self.removed(
                    whole,
                    "`.or_fail()` was removed",
                    "an absence leaves the function with \
                     `.or_return()`",
                );
                Some(base)
            }
        }
    }

    fn try_expr(&mut self) -> Option<Expr> {
        let start = self.bump().span;
        self.removed(
            start,
            "`try` was removed",
            "a call that may not answer returns `~T`: \
             `f().or_return()` or a chain",
        );
        if !self.eat(&TokenKind::LBrace) {
            return self.primary();
        }
        let inner = self.expression()?;
        self.expect(&TokenKind::RBrace, "`}`")?;
        self.members(inner)
    }
}

#[cfg(test)]
mod removed_tests {
    use super::*;
    use lang_diagnostics::SourceFile;
    use lang_lexer::Lexer;

    fn messages(src: &str) -> Vec<String> {
        let file = SourceFile::new(0, "проба", src);
        let mut sink = Sink::new();
        let tokens = Lexer::new(&file, &mut sink).tokenize();
        parse(tokens, &mut sink);
        sink.diagnostics()
            .iter()
            .map(|d| format!("{}: {}", d.code, d.message))
            .collect()
    }

    #[test]
    fn removed_forms_get_one_answer_each() {
        let cases = [
            ("f() { fail E::X; }", "`fail` was removed"),
            ("f() { fail \"no\"; }", "`fail` was removed"),
            ("f() { n as int = try { g() }; }", "`try` was removed"),
            ("f() { n as int = try g(); }", "`try` was removed"),
            (
                "f() { n as int = match e { fail E::X => 1 }; }",
                "this pattern was removed",
            ),
            (
                "f() { n as int = match e { E::X => fail E::Y }; }",
                "`fail` was removed",
            ),
            ("f() { post c.tick(); \
              }", "`post` before a call was removed"),
            ("f() { drain c; }", "`drain` before a cell was removed"),
            ("use shop.cart;", "`use a.b` was removed"),
            ("f() as Outcome<int ! E> { }", "`Outcome` was removed"),
            ("f() as Outcome<int, E> { }", "`Outcome` was removed"),
            (
                "f() { n as int = ask c.count(); }",
                "`ask` before a call was removed",
            ),
        ];
        for (src, wanted) in cases {
            let found = messages(src);
            assert_eq!(
                found,
                vec![format!("E2015: {wanted}")],
                "{src:?}"
            );
        }
    }

    #[test]
    fn fail_and_try_are_plain_names() {
        for src in [
            "f() { fail as int = 1; try as mut int = 2; }",
            "f() { try = fail + 1; print(\"{try} {fail}\"); }",
            "f() { fail(1); x = try.next; }",
            "f() { n as int = match k { fail => 1, _ => 2 }; }",
            "f() { while try { try = false; } }",
            "f() { if try within xs { } }",
            "fail(n as int) as int { return n; }",
        ] {
            assert_eq!(messages(src), Vec::<String>::new(), "{src:?}");
        }
    }

    #[test]
    fn a_message_is_a_link_of_the_chain() {
        let tree = |src: &str| {
            let file = SourceFile::new(0, "проба", src);
            let mut sink = Sink::new();
            let tokens = Lexer::new(&file, &mut sink).tokenize();
            let program = parse(tokens, &mut sink);
            assert!(sink.diagnostics().is_empty(), "{src:?}");
            program.functions[0].body.statements.clone()
        };
        let said = tree("f() { c.post().tick(1); c.drain(); }");
        assert!(matches!(&said[0], Stmt::Post(e)
            if matches!(&e.kind, ExprKind::MethodCall { name, .. }
                if name == "tick")));
        assert!(matches!(&said[1], Stmt::Drain(_)));
        let said = tree("f() { n as int = c.ask().count().or(0); }");
        let Stmt::Let(decl) = &said[0] else {
            panic!("{said:?}");
        };
        let ExprKind::MethodCall { base, name, .. } = &decl.value.kind
        else {
            panic!("{decl:?}");
        };
        assert_eq!(name, "or");
        assert!(matches!(&base.kind, ExprKind::Ask(_)));
    }
}

impl<'a> Parser<'a> {
    fn type_decl(&mut self, vis: Vis) -> Option<TypeDecl> {
        let kind = if self.at_word("struct") {
            TypeKind::Struct
        } else if self.at_word("cell") {
            TypeKind::Cell
        } else {
            TypeKind::Entity
        };
        self.pos += 1;
        let (name, name_span) = self.ident("type name")?;
        let mut generics = Vec::new();
        if self.eat(&TokenKind::Lt) {
            loop {
                let (param, param_span) =
                    self.ident("type parameter name")?;
                if self.eat(&TokenKind::Colon) {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E2001,
                            "a type declaration takes no capability \
                             bounds",
                            param_span,
                        )
                        .with_note(
                            "bounds belong to a free function's \
                             `<T: ...>`",
                        ),
                    );
                    self.skip_capability_bounds();
                }
                generics.push((param, param_span));
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.close_angle()?;
        }
        self.enclosing = Some((
            name.clone(),
            generics.iter().map(|(g, _)| g.clone()).collect(),
        ));
        self.expect(&TokenKind::LBrace, "`{`")?;
        let mut fields = Vec::new();
        let mut make: Option<Make> = None;
        let mut methods = Vec::new();
        let mut section = None;
        while !self.at(&TokenKind::Eof) {
            if self.at(&TokenKind::RBrace) {
                if section.take().is_some() {
                    self.bump();
                    continue;
                }
                break;
            }
            let Some(vis) = self.visibility(&mut section, true) else {
                continue;
            };
            if self.at_word("make") && self.next_is(&TokenKind::LParen)
            {
                let m = self.make_decl(vis)?;
                if let Some(first) = &make {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E2017,
                            "constructor is already taken",
                            m.span,
                        )
                        .with_label("this is the second constructor")
                        .with_place(
                            first.span,
                            "the first constructor is here",
                        ),
                    );
                } else {
                    make = Some(m);
                }
                continue;
            }
            if self.at(&TokenKind::Keyword(Keyword::Atomic))
                || self.next_is(&TokenKind::LParen)
            {
                methods.push(self.method(vis)?);
                continue;
            }
            let mut vis = vis;
            if kind == TypeKind::Cell {
                self.forbid_visibility(vis, self.peek().span);
                vis = Vis::Unspecified;
            }
            fields.push(self.field(vis)?);
        }
        self.expect(&TokenKind::RBrace, "`}`")?;
        Some(TypeDecl {
            vis,
            kind,
            name,
            name_span,
            generics,
            fields,
            make,
            methods,
        })
    }

}

impl<'a> Parser<'a> {
    fn next_is(&self, kind: &TokenKind) -> bool {
        self.tokens.get(self.pos + 1).map(|t| &t.kind) == Some(kind)
    }

    fn make_decl(&mut self, vis: Vis) -> Option<Make> {
        let start = self.peek().span;
        self.pos += 1;
        self.expect(&TokenKind::LParen, "`(`")?;
        let params = self.params()?;
        self.expect(&TokenKind::RParen, "`)`")?;
        let result = if self.eat(&TokenKind::Keyword(Keyword::As)) {
            Some(self.result_type()?)
        } else {
            None
        };
        let effects = self.signed_effects()?;
        let body = self.body(result.is_some())?;
        Some(Make {
            vis,
            params,
            result,
            effects,
            body,
            span: start,
        })
    }

    fn method(&mut self, vis: Vis) -> Option<Method> {
        let atomic = self.eat(&TokenKind::Keyword(Keyword::Atomic));
        let (name, name_span) = self.ident("method name")?;
        self.expect(&TokenKind::LParen, "`(`")?;
        let params = self.params()?;
        self.expect(&TokenKind::RParen, "`)`")?;
        let result = if self.eat(&TokenKind::Keyword(Keyword::As)) {
            Some(self.result_type()?)
        } else {
            None
        };
        let writes = self.eat(&TokenKind::Keyword(Keyword::Mut));
        let effects = self.signed_effects()?;
        let body = self.body(result.is_some())?;
        Some(Method {
            vis,
            name,
            name_span,
            params,
            result,
            writes,
            atomic,
            effects,
            body,
        })
    }

}

impl<'a> Parser<'a> {
    fn field(&mut self, vis: Vis) -> Option<Field> {
        let (name, name_span) = self.ident("field name")?;
        self.expect(&TokenKind::Keyword(Keyword::As), "`as`")?;
        let is_mut = self.eat(&TokenKind::Keyword(Keyword::Mut));
        let ty = self.type_name("type name")?;
        let default = if self.eat(&TokenKind::Eq) {
            Some(self.expression()?)
        } else {
            None
        };
        self.end_statement();
        Some(Field {
            vis,
            name,
            name_span,
            is_mut,
            ty,
            default,
        })
    }
}

impl<'a> Parser<'a> {
    fn method_call(
        &mut self,
        base: Expr,
        name: String,
        at: Span,
    ) -> Option<Expr> {
        self.expect(&TokenKind::LParen, "`(`")?;
        let mut args = Vec::new();
        let mut said = false;
        if !self.at(&TokenKind::RParen) {
            loop {
                args.push(self.argument(&mut said)?);
                if !self.eat(&TokenKind::Comma)
                    || self.at(&TokenKind::RParen)
                {
                    break;
                }
            }
        }
        let close = self.expect(&TokenKind::RParen, "`)`")?;
        let span = base.span.to(close);
        Some(Expr {
            kind: ExprKind::MethodCall {
                base: Box::new(base),
                name,
                name_span: at,
                args,
            },
            span,
        })
    }
}
impl<'a> Parser<'a> {
    fn members(&mut self, mut base: Expr) -> Option<Expr> {
        if self.at(&TokenKind::Question) && !self.dot_follows() {
            self.sink.push(
                Diagnostic::error(
                    codes::E2014,
                    "the language has no postfix `?`",
                    self.peek().span,
                )
                .with_label("this operator does not exist")
                .with_note(
                    "handle the absence with `.or(...)`, \
                     `.or_return()` or `.then { |v| ... }`",
                ),
            );
            self.bump();
        }
        let mut bottom = self.peak.max(self.depth);
        loop {
            bottom = bottom.max(self.peak);
            self.peak = bottom;
            let link = self.at(&TokenKind::LBracket)
                || self.at(&TokenKind::LParen)
                || self.at(&TokenKind::Dot)
                || (self.at(&TokenKind::Question)
                    && self.dot_follows());
            if !link {
                break;
            }
            if bottom >= MAX_NESTING {
                self.too_deep();
                return None;
            }
            bottom += 1;
            if self.at(&TokenKind::LParen) {
                let (args, close) = self.call_args()?;
                base = Expr {
                    span: base.span.to(close),
                    kind: ExprKind::CallValue {
                        callee: Box::new(base),
                        args,
                    },
                };
                continue;
            }
            if self.at(&TokenKind::LBracket) {
                base = self.index_at(base)?;
                continue;
            }
            if self.eat(&TokenKind::Question) {
                self.bump();
                base = self.maybe_link(base)?;
                continue;
            }
            let dot = self.peek().span;
            if !self.eat(&TokenKind::Dot) {
                break;
            }
            let (name, name_span) =
                self.ident("name after the dot")?;
            let unwraps = matches!(
                name.as_str(),
                "or_fail" | "or_value" | "or_return"
            );
            if unwraps {
                base = self.unwrap_call(base, &name, name_span)?;
                continue;
            }
            if let Some(op) = ChainOp::from_name(&name)
                && self.at(&TokenKind::LBrace)
            {
                base = self.chain_step(base, op, dot.to(name_span))?;
                continue;
            }
            if let Some(op) = SearchOp::from_name(&name) {
                if self.at(&TokenKind::LBrace) {
                    if !self.in_substitution {
                        self.sink.push(
                            Diagnostic::error(
                                codes::E2005,
                                format!(
                                    "`.{}` no longer takes a block",
                                    op.name()
                                ),
                                name_span,
                            )
                            .with_label("a block follows this name")
                            .with_help(
                                "write the condition in brackets: \
                                 `find[x](x > 3)`, the rule in brackets: \
                                 `find(2)`, `any(10..)`",
                            ),
                        );
                    }
                    self.inline_block()?;
                    continue;
                }
                if self.at(&TokenKind::LBracket) && self.slot_ahead() {
                    base = self.search_slot(
                        base,
                        op,
                        dot.to(name_span),
                    )?;
                    continue;
                }
                if self.at(&TokenKind::LParen)
                    && self.tokens.get(self.pos + 1).is_some_and(|t| {
                        t.kind != TokenKind::RParen
                    })
                {
                    base = self.search_arg(
                        base,
                        op,
                        dot.to(name_span),
                    )?;
                    continue;
                }
            }
            if self.at(&TokenKind::LBrace)
                && self.next_is(&TokenKind::Pipe)
            {
                self.block_not_allowed(&name, name_span);
                self.inline_block()?;
                continue;
            }
            if self.at(&TokenKind::LBrace) && !self.no_struct_lit {
                self.removed(
                    name_span,
                    "`Type.Variant { ... }` was removed",
                    "a variant is built with `::`: `Type::Variant { \
                     ... }`",
                );
                base = self.variant_lit(
                    base,
                    name,
                    name_span,
                    Vec::new(),
                )?;
                continue;
            }
            let (name, name_span) = if self.at(&TokenKind::Tilde)
                && self.next_is(&TokenKind::LParen)
                && self.peek().span.start == name_span.end
            {
                let tilde = self.bump().span;
                (format!("{name}~"), name_span.to(tilde))
            } else {
                (name, name_span)
            };
            if self.at(&TokenKind::LParen) {
                let asks = name == "ask";
                base = self.method_call(base, name, name_span)?;
                if asks {
                    base = self.ask_link(base)?;
                }
                continue;
            }
            let span = base.span.to(name_span);
            base = Expr {
                kind: ExprKind::Member {
                    base: Box::new(base),
                    name,
                    name_span,
                    path: false,
                },
                span,
            };
        }
        Some(base)
    }

    fn dot_follows(&self) -> bool {
        self.tokens.get(self.pos + 1).map(|t| &t.kind)
            == Some(&TokenKind::Dot)
    }

    fn maybe_link(&mut self, base: Expr) -> Option<Expr> {
        let (name, name_span) = self.ident("name after `?.`")?;
        if self.at(&TokenKind::LParen) {
            let receiver = base.clone();
            let call =
                self.method_call(base, name.clone(), name_span)?;
            self.sink.push(
                Diagnostic::error(
                    codes::E2007,
                    format!(
                        "`?.{name}(...)` calls a method through \
                         `?.`"
                    ),
                    call.span,
                )
                .with_label("only a field is read through `?.`")
                .with_note(format!(
                    "call it in a step: \
                     `.then {{ |q| q.{name}(...) }}`"
                )),
            );
            return Some(receiver);
        }
        let span = base.span.to(name_span);
        Some(Expr {
            kind: ExprKind::Maybe {
                base: Box::new(base),
                name,
                name_span,
            },
            span,
        })
    }

}

impl<'a> Parser<'a> {
    fn enum_decl(&mut self, vis: Vis) -> Option<EnumDecl> {
        self.expect(&TokenKind::Keyword(Keyword::Enum), "`enum`")?;
        let (name, name_span) = self.ident("enum name")?;
        self.expect(&TokenKind::LBrace, "`{`")?;
        let mut variants = Vec::new();
        while !self.at(&TokenKind::RBrace) && !self.at(&TokenKind::Eof)
        {
            if let Some(vis) = self.visibility_word() {
                if self.next_is(&TokenKind::LBrace) {
                    let at = self.bump().span;
                    self.forbid_visibility(vis, at);
                    self.skip_braces();
                    self.eat(&TokenKind::Comma);
                    continue;
                }
                if matches!(
                    self.tokens.get(self.pos + 1).map(|t| &t.kind),
                    Some(TokenKind::Ident(_))
                ) {
                    let at = self.bump().span;
                    self.forbid_visibility(vis, at);
                }
            }
            variants.push(self.variant()?);
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.expect(&TokenKind::RBrace, "`}`")?;
        Some(EnumDecl {
            vis,
            name,
            name_span,
            variants,
        })
    }

}

impl<'a> Parser<'a> {
    fn variant_pattern(&mut self) -> Option<Pattern> {
        self.variant_pattern_mode(true)
    }

    fn variant_pattern_mode(&mut self, bind: bool) -> Option<Pattern> {
        let start = self.pos;
        let Some((mut head, head_span)) = self.try_ident() else {
            return None;
        };
        let dot = self.eat(&TokenKind::Dot);
        if !dot && !self.eat(&TokenKind::ColonColon) {
            self.pos = start;
            return None;
        }
        let Some((mut variant, mut variant_span)) = self.try_ident()
        else {
            self.pos = start;
            return None;
        };
        while !dot && self.eat(&TokenKind::ColonColon) {
            head.push_str("::");
            head.push_str(&variant);
            let Some(next) = self.try_ident() else {
                self.pos = start;
                return None;
            };
            (variant, variant_span) = next;
        }
        if !self.at(&TokenKind::LParen) {
            self.pos = start;
            return None;
        }
        self.bump();
        let outer = self.lift();
        let mut args = Vec::new();
        while !self.at(&TokenKind::RParen) && !self.at(&TokenKind::Eof)
        {
            match self.parse_pattern(bind, false, bind) {
                Some(p) => args.push(p),
                None => {
                    self.restore(outer);
                    self.pos = start;
                    return None;
                }
            }
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.restore(outer);
        if !self.eat(&TokenKind::RParen) {
            self.pos = start;
            return None;
        }
        if dot {
            self.removed(
                variant_span,
                "`Type.Variant(...)` in a pattern was removed",
                "a variant is named with `::`: `Type::Variant(...)`",
            );
        }
        Some(Pattern::VariantWith {
            base: Expr {
                kind: ExprKind::Name(head),
                span: head_span,
            },
            variant,
            variant_span,
            args,
        })
    }

    fn record_follows(&self) -> bool {
        let mut end = self.pos;
        while matches!(
            self.tokens.get(end).map(|t| &t.kind),
            Some(TokenKind::Ident(_))
        ) {
            match self.tokens.get(end + 1).map(|t| &t.kind) {
                Some(TokenKind::LBrace) => return true,
                Some(TokenKind::ColonColon) => end += 2,
                _ => break,
            }
        }
        false
    }

    fn record_pattern(&mut self, bind: bool) -> Option<Pattern> {
        let (name, name_span) = self.name_path("type name")?;
        self.expect(&TokenKind::LBrace, "`{`")?;
        let outer = self.lift();
        let mut fields = Vec::new();
        let mut rest = false;
        while !self.at(&TokenKind::RBrace) && !self.at(&TokenKind::Eof)
        {
            if self.eat(&TokenKind::DotDot) {
                rest = true;
                self.eat(&TokenKind::Comma);
                break;
            }
            let Some((fname, fspan)) = self.try_ident() else {
                self.restore(outer);
                self.ident("field name")?;
                return None;
            };
            let pattern = if self.eat(&TokenKind::Eq) {
                let Some(p) = self.parse_pattern(bind, false, false)
                else {
                    self.restore(outer);
                    return None;
                };
                p
            } else {
                if !bind {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E2020,
                            "a search without `[...]` cannot bind \
                             names",
                            fspan,
                        )
                        .with_label("field name without `=`")
                        .with_help(
                            "compare with `field = val` or bind in \
                             brackets: `find[Type { field, ..
                             }](...)`",
                        ),
                    );
                }
                Pattern::Bind {
                    name: fname.clone(),
                    span: fspan,
                }
            };
            fields.push(FieldPattern {
                name: fname,
                name_span: fspan,
                pattern,
            });
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.restore(outer);
        let close = self.expect(&TokenKind::RBrace, "`}`")?;
        Some(Pattern::Record {
            name,
            name_span,
            fields,
            rest,
            span: name_span.to(close),
        })
    }

    fn parse_pattern(
        &mut self,
        bind: bool,
        top_bind: bool,
        bind_bare: bool,
    ) -> Option<Pattern> {
        if self.at(&TokenKind::LBracket) {
            self.list_pattern_rejected()?;
            return None;
        }
        if self.at_wildcard() {
            self.pos += 1;
            return Some(Pattern::Wildcard);
        }
        if self.record_follows()
        {
            return self.record_pattern(bind);
        }
        let variant_pat = if bind {
            self.variant_pattern()
        } else {
            self.variant_pattern_mode(false)
        };
        if let Some(p) = variant_pat {
            return Some(p);
        }
        if (top_bind || bind_bare)
            && matches!(self.peek().kind, TokenKind::Ident(_))
            && self.tokens.get(self.pos + 1).is_some_and(|t| {
                matches!(
                    t.kind,
                    TokenKind::RBracket
                        | TokenKind::Comma
                        | TokenKind::RParen
                )
            })
        {
            let (name, span) = self.ident("name")?;
            return Some(Pattern::Bind { name, span });
        }
        let expr = self.expression()?;
        if let ExprKind::Range { start, end } = expr.kind {
            Some(Pattern::Range {
                start,
                end,
                span: expr.span,
            })
        } else {
            Some(Pattern::Literal(expr))
        }
    }

    fn list_pattern_rejected(&mut self) -> Option<()> {
        let open = self.expect(&TokenKind::LBracket, "`[`")?;
        let mut depth = 1usize;
        let mut end = open;
        while depth > 0 && !self.at(&TokenKind::Eof) {
            let t = self.bump();
            end = t.span;
            match t.kind {
                TokenKind::LBracket => depth += 1,
                TokenKind::RBracket => depth -= 1,
                _ => {}
            }
        }
        self.sink.push(
            Diagnostic::error(
                codes::E2021,
                "list pattern is not supported".to_string(),
                open.to(end),
            )
            .with_help(
                "check nested lists explicitly: \
                 `rows.find[r](r.any(10..))`",
            ),
        );
        Some(())
    }
}

fn pattern_span(pattern: &Pattern, fallback: Span) -> Span {
    match pattern {
        Pattern::Literal(e) => e.span,
        Pattern::Range { span, .. }
        | Pattern::Bind { span, .. }
        | Pattern::Record { span, .. }
        | Pattern::Absent(span) => *span,
        Pattern::VariantWith {
            base, variant_span, ..
        } => base.span.to(*variant_span),
        Pattern::Typed {
            name_span, ty, ..
        } => name_span.to(ty.span),
        Pattern::Wildcard => fallback,
    }
}

fn record_has_pattern(pattern: &Pattern) -> bool {
    let Pattern::Record { fields, rest, .. } = pattern else {
        return false;
    };
    *rest
        || fields.iter().any(|f| !matches!(f.pattern, Pattern::Literal(_)))
}

impl<'a> Parser<'a> {
    fn try_ident(&mut self) -> Option<(String, Span)> {
        let TokenKind::Ident(name) = &self.peek().kind else {
            return None;
        };
        let name = name.clone();
        let span = self.peek().span;
        self.pos += 1;
        Some((name, span))
    }
}
impl<'a> Parser<'a> {
    fn variant_lit(
        &mut self,
        base: Expr,
        variant: String,
        at: Span,
        generic_args: Vec<TypeExpr>,
    ) -> Option<Expr> {
        self.expect(&TokenKind::LBrace, "`{`")?;
        let outer = self.lift();
        let mut fields = Vec::new();
        while !self.at(&TokenKind::RBrace) && !self.at(&TokenKind::Eof)
        {
            let (field, field_span) = self.ident("field name")?;
            let value = self.field_value(field_span)?;
            fields.push((field, field_span, value));
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.restore(outer);
        let close = self.expect(&TokenKind::RBrace, "`}`")?;
        let span = base.span.to(close);
        Some(Expr {
            kind: ExprKind::VariantLit {
                base: Box::new(base),
                variant,
                variant_span: at,
                generic_args,
                fields,
            },
            span,
        })
    }
}

impl<'a> Parser<'a> {
    fn variant(&mut self) -> Option<Variant> {
        let (name, name_span) = self.ident("variant name")?;
        let mut fields = Vec::new();
        if self.eat(&TokenKind::LParen) {
            while !self.at(&TokenKind::RParen)
                && !self.at(&TokenKind::Eof)
            {
                fields.push(self.variant_field()?);
                if !self.eat(&TokenKind::Comma) {
                    break;
                }
            }
            self.expect(&TokenKind::RParen, "`)`")?;
        }
        Some(Variant {
            name,
            name_span,
            fields,
        })
    }

    fn variant_field(&mut self) -> Option<Field> {
        if let Some(vis) = self.visibility_word() {
            if matches!(
                self.tokens.get(self.pos + 1).map(|t| &t.kind),
                Some(TokenKind::Ident(_))
            ) {
                let at = self.bump().span;
                self.forbid_visibility(vis, at);
            }
        }
        let (name, name_span) = self.ident("field name")?;
        self.expect(&TokenKind::Keyword(Keyword::As), "`as`")?;
        let ty = self.type_name("type name")?;
        Some(Field {
            name,
            name_span,
            vis: Vis::Unspecified,
            is_mut: false,
            ty,
            default: None,
        })
    }

    fn variant_path(
        &mut self,
        mut path: Vec<String>,
        head_span: Span,
        name_span: Span,
        generic_args: Vec<TypeExpr>,
    ) -> Option<Expr> {
        let name = path.pop().unwrap();
        let base = Expr {
            kind: ExprKind::Name(path.join("::")),
            span: head_span,
        };
        if self.at(&TokenKind::LBrace) && !self.no_struct_lit {
            let lit =
                self.variant_lit(base, name, name_span, generic_args)?;
            return self.members(lit);
        }
        let member = Expr {
            kind: ExprKind::Member {
                base: Box::new(base),
                name,
                name_span,
                path: true,
            },
            span: head_span.to(name_span),
        };
        self.members(member)
    }
}
impl<'a> Parser<'a> {
    fn list_lit(&mut self) -> Option<Expr> {
        let start = self.peek().span;
        self.expect(&TokenKind::LBracket, "`[`")?;
        let outer = self.lift();
        let mut items = Vec::new();
        while !self.at(&TokenKind::RBracket)
            && !self.at(&TokenKind::Eof)
        {
            if self.at(&TokenKind::DotDot) {
                let at = self.bump().span;
                self.sink.push(
                    Diagnostic::error(
                        codes::E2021,
                        "list pattern is not supported".to_string(),
                        at,
                    )
                    .with_help(
                        "check nested lists explicitly: \
                         `rows.find[r](r.any(10..))`",
                    ),
                );
                if !self.eat(&TokenKind::Comma) {
                    continue;
                }
                continue;
            }
            items.push(self.expression()?);
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.restore(outer);
        let close = self.expect(&TokenKind::RBracket, "`]`")?;
        Some(Expr {
            kind: ExprKind::ListLit(items),
            span: start.to(close),
        })
    }
}

impl<'a> Parser<'a> {
    fn index_at(&mut self, base: Expr) -> Option<Expr> {
        self.expect(&TokenKind::LBracket, "`[`")?;
        let outer = self.lift();
        let at = self.expression()?;
        self.restore(outer);
        let close = self.expect(&TokenKind::RBracket, "`]`")?;
        let span = base.span.to(close);
        Some(Expr {
            kind: ExprKind::Index {
                base: Box::new(base),
                at: Box::new(at),
            },
            span,
        })
    }
}

impl<'a> Parser<'a> {
    fn effects(&mut self) -> Option<Written> {
        let mut out = Vec::new();
        let mut requires = Vec::new();
        let open = self.eat(&TokenKind::LParen);
        if !open || self.eat(&TokenKind::RParen) {
            return Some((open.then(Vec::new), Vec::new()));
        }
        loop {
            let word = (self.peek().kind
                == TokenKind::Ident("requires".to_string()))
                && self.next_is(&TokenKind::LParen);
            if word {
                self.bump();
                self.bump();
                requires.push(self.expression()?);
                self.expect(&TokenKind::RParen, "`)`")?;
            } else {
                out.push(self.ident("contract name")?);
            }
            if !self.eat(&TokenKind::Comma) {
                break;
            }
        }
        self.expect(&TokenKind::RParen, "`)`")?;
        Some((written_list(out, &requires), requires))
    }

    fn signed_effects(&mut self) -> Option<Option<Vec<(String, Span)>>> {
        let (out, requires) = self.effects()?;
        if let Some(c) = requires.first() {
            self.sink.push(
                Diagnostic::error(
                    codes::E2001,
                    "`requires` is written on a function",
                    c.span,
                )
                .with_note(
                    "a method checks its arguments itself: \
                     `x.when { |v| ... }.or_return()`",
                ),
            );
        }
        Some(out)
    }
}

type Written = (Option<Vec<(String, Span)>>, Vec<Expr>);

fn written_list(
    words: Vec<(String, Span)>,
    requires: &[Expr],
) -> Option<Vec<(String, Span)>> {
    if words.is_empty() && !requires.is_empty() {
        None
    } else {
        Some(words)
    }
}

impl<'a> Parser<'a> {
    fn arena_expr(&mut self) -> Option<Expr> {
        let start = self.peek().span;
        self.bump();
        self.expect(&TokenKind::LParen, "`(`")?;
        let cap = self.expression()?;
        self.expect(&TokenKind::Comma, "`,`")?;
        let site = self.expression()?;
        self.expect(&TokenKind::RParen, "`)`")?;

        self.expect(&TokenKind::LBrace, "`{`")?;
        self.expect(&TokenKind::Pipe, "`|`")?;
        let (binding, binding_span) = self.ident("arena name")?;
        self.expect(&TokenKind::Pipe, "`|`")?;
        let body = self.block_body(binding_span)?;
        let close = body.span;
        Some(Expr {
            kind: ExprKind::Arena(Box::new(ArenaExpr {
                cap,
                site,
                binding,
                binding_span,
                body,
            })),
            span: start.to(close),
        })
    }
}

impl<'a> Parser<'a> {
    fn block_body(&mut self, from: Span) -> Option<Block> {
        self.deeper()?;
        let tail = std::mem::replace(&mut self.tail_ok, true);
        let outer = self.lift();
        let mut statements = Vec::new();
        while !self.at(&TokenKind::RBrace) && !self.at(&TokenKind::Eof)
        {
            let at = self.pos;
            match self.statement() {
                Some(st) => statements.push(st),
                None => self.recover_to_statement(at),
            }
        }
        self.tail_ok = tail;
        self.restore(outer);
        self.depth -= 1;
        let close = self.expect(&TokenKind::RBrace, "`}`")?;
        let tail = matches!(statements.last(), Some(Stmt::Expr(_)))
            && self.tail_statement;
        Some(Block {
            statements,
            span: from.to(close),
            tail,
        })
    }
}

impl<'a> Parser<'a> {
    fn create_expr(&mut self) -> Option<Expr> {
        let start = self.peek().span;
        self.bump();
        let (name, _) = self.name_path("cell name")?;
        self.expect(&TokenKind::LParen, "`(`")?;
        let mut args = Vec::new();
        if !self.at(&TokenKind::RParen) {
            loop {
                args.push(self.expression()?);
                if !self.eat(&TokenKind::Comma)
                    || self.at(&TokenKind::RParen)
                {
                    break;
                }
            }
        }
        let close = self.expect(&TokenKind::RParen, "`)`")?;
        Some(Expr {
            kind: ExprKind::Create { name, args },
            span: start.to(close),
        })
    }
}

impl<'a> Parser<'a> {
    fn message(expr: Expr) -> Stmt {
        let ExprKind::MethodCall {
            base,
            name,
            name_span,
            args,
        } = expr.kind
        else {
            return Stmt::Expr(expr);
        };
        if name == "drain" && args.is_empty() {
            return Stmt::Drain(*base);
        }
        if name == "post" && args.is_empty() {
            return Stmt::Post(*base);
        }
        let ExprKind::MethodCall {
            base: cell,
            name: link,
            args: none,
            ..
        } = &base.kind
        else {
            return Stmt::Expr(Expr {
                kind: ExprKind::MethodCall {
                    base,
                    name,
                    name_span,
                    args,
                },
                span: expr.span,
            });
        };
        if link == "post" && none.is_empty() {
            return Stmt::Post(Expr {
                span: cell.span.to(expr.span),
                kind: ExprKind::MethodCall {
                    base: cell.clone(),
                    name,
                    name_span,
                    args,
                },
            });
        }
        Stmt::Expr(Expr {
            kind: ExprKind::MethodCall {
                base,
                name,
                name_span,
                args,
            },
            span: expr.span,
        })
    }

    fn ask_link(&mut self, asked: Expr) -> Option<Expr> {
        let ExprKind::MethodCall { base, args, .. } = &asked.kind
        else {
            return Some(asked);
        };
        if !args.is_empty() {
            return Some(asked);
        }
        let cell = (**base).clone();
        if !self.at(&TokenKind::Dot) {
            return Some(Expr {
                span: asked.span,
                kind: ExprKind::Ask(Box::new(cell)),
            });
        }
        self.bump();
        let (name, name_span) = self.ident("handler after `.ask()`")?;
        let call = self.method_call(cell, name, name_span)?;
        Some(Expr {
            span: asked.span.to(call.span),
            kind: ExprKind::Ask(Box::new(call)),
        })
    }

    fn removed_message(&mut self) -> Option<Stmt> {
        let word = if self.at_word("post") { "post" } else { "drain" };
        let span = self.bump().span;
        let (what, instead) = match word {
            "post" => (
                "`post` before a call was removed",
                "send the message as a link of the chain: \
                 `c.post().handler(args);`",
            ),
            _ => (
                "`drain` before a cell was removed",
                "drain the queue with a method: `c.drain();`",
            ),
        };
        self.removed(span, what, instead);
        let value = self.expression()?;
        self.end_statement();
        Some(if word == "post" {
            Stmt::Post(value)
        } else {
            Stmt::Drain(value)
        })
    }
}

impl<'a> Parser<'a> {
    fn qualified(
        &mut self,
        module: String,
        module_span: Span,
    ) -> Option<Expr> {
        let mut path = vec![module];
        let mut last = module_span;
        while self.at(&TokenKind::ColonColon) && !self.type_args_ahead()
        {
            self.bump();
            let (name, at) = self.ident("function name")?;
            last = at;
            path.push(name);
        }
        let args = self.type_args()?;
        self.qualified_tail(path, module_span, last, args)
    }

    fn qualified_tail(
        &mut self,
        path: Vec<String>,
        head_span: Span,
        last: Span,
        generic_args: Vec<TypeExpr>,
    ) -> Option<Expr> {
        if self.at(&TokenKind::LParen) {
            let (args, close) = self.call_args()?;
            let call = Expr {
                kind: ExprKind::Call {
                    callee: path.join("::"),
                    generic_args,
                    args,
                },
                span: head_span.to(close),
            };
            return self.members(call);
        }
        if !generic_args.is_empty() {
            if self.at(&TokenKind::LBrace) && self.no_struct_lit {
                self.sink.push(
                    Diagnostic::error(
                        codes::E2001,
                        "a literal is not allowed in a header",
                        self.peek().span,
                    )
                    .with_help("wrap the literal in parentheses"),
                );
                let base = Expr {
                    kind: ExprKind::Name(path.join("::")),
                    span: head_span.to(last),
                };
                return Some(base);
            }
            if self.at(&TokenKind::LBrace) && path.len() == 1 {
                let name = path.into_iter().next().unwrap();
                let lit = self.struct_lit(name, head_span, generic_args)?;
                return self.members(lit);
            }
            if self.at(&TokenKind::LBrace) {
                return self.variant_path(
                    path,
                    head_span,
                    last,
                    generic_args,
                );
            }
            self.sink.push(
                Diagnostic::error(
                    codes::E2001,
                    "type arguments need a call or a literal",
                    self.peek().span,
                )
                .with_note(
                    "continue with `(...)` or `{ field = value }`",
                ),
            );
            return None;
        }
        self.variant_path(path, head_span, last, Vec::new())
    }

    fn name_path(&mut self, what: &str) -> Option<(String, Span)> {
        let (mut name, start) = self.ident(what)?;
        let mut end = start;
        while self.eat(&TokenKind::ColonColon) {
            let (part, at) = self.ident(what)?;
            name.push_str("::");
            name.push_str(&part);
            end = at;
        }
        Some((name, start.to(end)))
    }
}

#[cfg(test)]
mod qualified_tests {
    use super::tests::build;
    use super::*;

    #[test]
    fn a_module_call_is_a_call() {
        let (prog, errors) = build("main() { a::parse(\"z\"); }");
        assert_eq!(errors, 0);
        let Stmt::Expr(e) = &prog.functions[0].body.statements[0]
        else {
            panic!("ждали выражение");
        };
        let ExprKind::Call { callee, args, .. } = &e.kind else {
            panic!("ждали вызов: {e:?}");
        };
        assert_eq!(callee, "a::parse");
        assert_eq!(args.len(), 1);
    }

    #[test]
    fn a_qualified_value_needs_no_parentheses() {
        assert_eq!(build("main() { x as int = a::f; }").1, 0);
        assert_eq!(build("main() { x as int = a::b::f; }").1, 0);
    }

    #[test]
    fn a_variant_is_named_with_a_path() {
        let (prog, errors) = build("main() { c as Color = Color::Red;
                                    }");
        assert_eq!(errors, 0);
        let Stmt::Let(l) = &prog.functions[0].body.statements[0] else {
            panic!("ждали объявление");
        };
        let ExprKind::Member { name, path, .. } = &l.value.kind else {
            panic!("ждали обращение: {:?}", l.value);
        };
        assert_eq!((name.as_str(), *path), ("Red", true));
    }

    #[test]
    fn a_module_path_is_as_long_as_written() {
        let (prog, errors) = build("main() { a::b::c::f(1); }");
        assert_eq!(errors, 0);
        let Stmt::Expr(e) = &prog.functions[0].body.statements[0]
        else {
            panic!("ждали выражение");
        };
        let ExprKind::Call { callee, .. } = &e.kind else {
            panic!("ждали вызов: {e:?}");
        };
        assert_eq!(callee, "a::b::c::f");
    }
}
