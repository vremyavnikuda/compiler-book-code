use lang_diagnostics::{codes, Diagnostic, Sink, Span};
use lang_tree::{
    Block, Expr, ExprKind, Function, Pattern, Program, Stmt,
    StrPart, TypeExpr, TypeExprKind,
};

#[derive(
    Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Default,
)]
pub struct EffectMask(u32);

impl EffectMask {
    pub const EMPTY: Self = Self(0);
    pub const ALL_OBSERVABLE: Self = Self((1 << 20) - 1);
    pub const ALL: Self = Self((1 << 21) - 1);

    pub fn union(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    pub fn contains(self, other: Self) -> bool {
        self.0 & other.0 == other.0
    }

    pub fn without(self, other: Self) -> Self {
        Self(self.0 & !other.0)
    }

    pub fn is_empty(self) -> bool {
        self.0 == 0
    }

    pub(crate) fn bits(self) -> u32 {
        self.0
    }

    fn bit(index: usize) -> Self {
        Self(1 << index)
    }
}

pub fn effect_bit(name: &str) -> Option<EffectMask> {
    if let Some(index) = crate::OBSERVABLE.iter().position(|w| *w == name)
    {
        return Some(EffectMask::bit(index));
    }
    (name == crate::WRITE)
        .then(|| EffectMask::bit(crate::OBSERVABLE.len()))
}

pub fn is_effect_word(name: &str) -> bool {
    crate::OBSERVABLE.contains(&name)
}

pub fn contract_word(name: &str) -> Option<&'static str> {
    if name == "no_capture" {
        return Some("no_capture");
    }
    crate::CONTRACT_WORDS
        .iter()
        .find_map(|(word, _)| (*word == name).then_some(*word))
}

pub fn contract_forbids(word: &str) -> EffectMask {
    let mut mask = EffectMask::EMPTY;
    for (index, effect) in crate::OBSERVABLE.iter().enumerate() {
        if crate::forbidden(word, effect) {
            mask = mask.union(EffectMask::bit(index));
        }
    }
    if crate::forbidden(word, crate::WRITE) {
        mask = mask.union(EffectMask::bit(crate::OBSERVABLE.len()));
    }
    mask
}

#[derive(
    Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash,
)]
pub struct EffectParamId {
    pub file: u32,
    pub start: u32,
    pub index: u32,
}

pub type EffectScope = [(String, EffectParamId)];

pub type EffectSubst =
    std::collections::BTreeMap<EffectParamId, EffectSet>;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Default)]
pub struct EffectSet {
    pub mask: EffectMask,
    pub vars: std::collections::BTreeSet<EffectParamId>,
    pub settled: bool,
}

impl EffectSet {
    pub fn empty() -> Self {
        Self::default()
    }

    pub fn union(&self, other: &Self) -> Self {
        Self {
            mask: self.mask.union(other.mask),
            vars: self.vars.union(&other.vars).copied().collect(),
            settled: self.settled && other.settled,
        }
    }

    pub fn contains(&self, other: &Self) -> bool {
        self.mask.contains(other.mask)
            && other.vars.iter().all(|v| self.vars.contains(v))
    }

    pub fn without(&self, mask: EffectMask) -> Self {
        Self {
            mask: self.mask.without(mask),
            vars: self.vars.clone(),
            settled: self.settled,
        }
    }

    pub fn facts(&self) -> impl Iterator<Item = &'static str> {
        crate::OBSERVABLE.iter().copied().filter(|word| {
            effect_bit(word).is_some_and(|bit| self.mask.contains(bit))
        })
    }
}

fn widen(bit: EffectMask) -> EffectMask {
    let mut out = bit;
    loop {
        let mut grew = false;
        for (wide, narrow) in crate::WIDER {
            let Some(wide) = effect_bit(wide) else { continue };
            let Some(narrow) = effect_bit(narrow) else { continue };
            if out.contains(wide) && !out.contains(narrow) {
                out = out.union(narrow);
                grew = true;
            }
        }
        if !grew {
            return out;
        }
    }
}

pub(crate) fn write_bit() -> EffectMask {
    effect_bit(crate::WRITE).expect("write is a trace bit")
}

pub fn effect_scope(
    generics: &[lang_tree::GenericParam],
    at: Span,
) -> Vec<(String, EffectParamId)> {
    use lang_tree::GenericParamKind;
    generics
        .iter()
        .filter(|g| matches!(g.kind, GenericParamKind::Contract))
        .enumerate()
        .map(|(index, g)| {
            (
                g.name.clone(),
                EffectParamId {
                    file: at.file,
                    start: at.start,
                    index: index as u32,
                },
            )
        })
        .collect()
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct ContractSpec {
    pub mask: EffectMask,
    words: u8,
    pub no_capture: bool,
    pub trace: Option<EffectSet>,
}

impl ContractSpec {
    pub fn from_words(words: impl Iterator<Item = &'static str>) -> Self {
        let mut spec = Self::default();
        for word in words {
            spec.add(word);
        }
        spec
    }

    pub fn from_effects(
        effects: Option<&[(String, Span)]>,
        scope: &EffectScope,
    ) -> Self {
        let Some(effects) = effects else {
            return Self::default();
        };
        let mut spec = Self::default();
        let mut positive = EffectMask::EMPTY;
        let mut vars = std::collections::BTreeSet::new();
        let mut boundary_word = false;
        for (name, _) in effects {
            if is_effect_word(name) {
                boundary_word = true;
                if let Some(bit) = effect_bit(name) {
                    positive = positive.union(bit);
                }
            } else if contract_word(name).is_some() {
                spec.add(name);
            } else if let Some((_, id)) =
                scope.iter().find(|(word, _)| word == name)
            {
                boundary_word = true;
                vars.insert(*id);
            }
        }
        spec.trace = (effects.is_empty() || boundary_word).then(|| {
            EffectSet {
                mask: positive.without(spec.mask),
                vars,
                settled: false,
            }
        });
        spec
    }

    pub fn boundary(&self) -> EffectSet {
        match &self.trace {
            None => EffectSet {
                mask: EffectMask::ALL.without(self.mask),
                vars: std::collections::BTreeSet::new(),
                settled: false,
            },
            Some(trace) => {
                let mut mask = match trace.settled {
                    true => trace.mask,
                    false => widen(trace.mask),
                };
                if trace.vars.is_empty() && !trace.settled {
                    mask = mask.union(write_bit());
                }
                EffectSet {
                    mask: mask.without(self.mask),
                    vars: trace.vars.clone(),
                    settled: trace.settled,
                }
            }
        }
    }

    pub fn substituted(&self, subst: &EffectSubst) -> Self {
        let Some(trace) = &self.trace else {
            return self.clone();
        };
        let mut mask = match trace.settled {
            true => trace.mask,
            false => widen(trace.mask),
        };
        let mut vars = std::collections::BTreeSet::new();
        let mut replaced = false;
        for id in &trace.vars {
            match subst.get(id) {
                Some(set) => {
                    replaced = true;
                    mask = mask.union(set.mask);
                    vars.extend(set.vars.iter().copied());
                }
                None => {
                    vars.insert(*id);
                }
            }
        }
        if !replaced {
            return self.clone();
        }
        let mut out = self.clone();
        out.trace = Some(EffectSet {
            mask: mask.without(self.mask),
            vars,
            settled: true,
        });
        out
    }

    fn add(&mut self, word: &str) {
        if word == "no_capture" {
            self.no_capture = true;
            return;
        }
        if let Some(index) = contract_index(word) {
            self.words |= 1 << index;
            self.mask = self.mask.union(contract_forbids(word));
        }
    }

    fn explicit(&self, word: &str) -> bool {
        contract_index(word).is_some_and(|i| self.words & (1 << i) != 0)
    }

    pub fn words(&self) -> Vec<&'static str> {
        let mut out: Vec<&'static str> = crate::CONTRACT_WORDS
            .iter()
            .map(|(word, _)| *word)
            .filter(|word| self.explicit(word))
            .collect();
        if self.no_capture {
            out.push("no_capture");
        }
        out.sort_unstable();
        out
    }

    pub fn has(&self, word: &str) -> bool {
        match word {
            "no_capture" => self.no_capture,
            "no_alloc" => {
                self.explicit("no_alloc") || self.explicit("pure")
            }
            "thread_safe" => {
                self.explicit("thread_safe") || self.explicit("parallel")
            }
            other => self.explicit(other),
        }
    }

    pub fn permits(&self, effect: &str) -> bool {
        match effect_bit(effect) {
            Some(bit) => self.boundary().mask.contains(bit),
            None => false,
        }
    }

    pub fn forbids(&self, effect: &str) -> bool {
        effect_bit(effect).is_some_and(|bit| self.mask.contains(bit))
    }

    pub fn accepts(&self, actual: &Self) -> bool {
        crate::CONTRACT_WORDS
            .iter()
            .all(|(word, _)| !self.has(word) || actual.has(word))
            && (!self.no_capture || actual.no_capture)
            && match (&self.trace, &actual.trace) {
                (None, _) => true,
                (Some(want), None) => {
                    !want.vars.is_empty()
                        || self.boundary().contains(&actual.boundary())
                }
                (Some(want), Some(got)) => match want.vars.is_empty() {
                    true => {
                        got.vars.is_empty()
                            && self.boundary().contains(&actual.boundary())
                    }
                    false => got.vars.is_subset(&want.vars),
                },
            }
    }

    pub(crate) fn key(&self) -> String {
        let trace = match &self.trace {
            None => "none".to_string(),
            Some(trace) => {
                let vars: Vec<String> = trace
                    .vars
                    .iter()
                    .map(|id| {
                        format!("{}:{}:{}", id.file, id.start, id.index)
                    })
                    .collect();
                format!(
                    "{}:{}:{}",
                    trace.mask.bits(),
                    vars.join(","),
                    trace.settled
                )
            }
        };
        format!(
            "{}|{}|{}|{}",
            self.words().join(","),
            self.mask.bits(),
            self.no_capture,
            trace
        )
    }

    pub fn common(&self, other: &Self) -> Self {
        let mut common = Self {
            mask: EffectMask::EMPTY,
            words: 0,
            no_capture: self.no_capture && other.no_capture,
            trace: match (&self.trace, &other.trace) {
                (Some(a), Some(b)) => {
                    let mut merged = a.union(b);
                    let write = write_bit();
                    if self.boundary().mask.contains(write)
                        || other.boundary().mask.contains(write)
                    {
                        merged.mask = merged.mask.union(write);
                    }
                    Some(merged)
                }
                _ => None,
            },
        };
        for (index, (word, _)) in crate::CONTRACT_WORDS.iter().enumerate()
        {
            if (self.explicit(word) || other.explicit(word))
                && self.has(word)
                && other.has(word)
            {
                common.words |= 1 << index;
                common.mask =
                    common.mask.union(contract_forbids(word));
            }
        }
        common
    }
}

fn contract_index(word: &str) -> Option<usize> {
    crate::CONTRACT_WORDS
        .iter()
        .position(|(known, _)| *known == word)
}

pub(crate) fn check_program(program: &Program, sink: &mut Sink) {
    for c in &program.consts {
        check_type(&c.ty, &[], sink);
        check_expr(&c.value, &[], sink);
    }
    for f in &program.functions {
        check_function(f, sink);
    }
    for d in &program.types {
        for field in &d.fields {
            check_type(&field.ty, &[], sink);
            if let Some(default) = &field.default {
                check_expr(default, &[], sink);
            }
        }
        if let Some(m) = &d.make {
            params(&m.params, &[], sink);
            check_block(&m.body, &[], sink);
        }
        for m in &d.methods {
            params(&m.params, &[], sink);
            if let Some(r) = &m.result {
                check_type(r, &[], sink);
            }
            check_block(&m.body, &[], sink);
        }
    }
    for e in &program.enums {
        for v in &e.variants {
            for field in &v.fields {
                check_type(&field.ty, &[], sink);
            }
        }
    }
    for t in &program.tests {
        check_block(&t.body, &[], sink);
    }
}

fn check_generics(f: &Function, sink: &mut Sink) {
    for g in &f.generics {
        let word = is_effect_word(&g.name)
            || contract_word(&g.name).is_some()
            || g.name == crate::WRITE
            || g.name == "requires";
        if word {
            sink.push(
                Diagnostic::error(
                    codes::E3003,
                    format!(
                        "`{}` is a word of the language and \
                         cannot name a parameter",
                        g.name
                    ),
                    g.span,
                )
                .with_label("this name already means something")
                .with_note("give the parameter another name"),
            );
        }
    }
}

fn check_function(f: &Function, sink: &mut Sink) {
    check_generics(f, sink);
    let scope = effect_scope(&f.generics, f.name_span);
    check_function_in(f, &scope, sink);
}

fn check_function_in(
    f: &Function,
    scope: &EffectScope,
    sink: &mut Sink,
) {
    params(&f.params, scope, sink);
    if let Some(r) = &f.result {
        check_type(r, scope, sink);
    }
    for c in &f.requires {
        check_expr(c, scope, sink);
    }
    check_block(&f.body, scope, sink);
}

fn params(
    ps: &[lang_tree::Param],
    scope: &EffectScope,
    sink: &mut Sink,
) {
    for p in ps {
        check_type(&p.ty, scope, sink);
    }
}

fn check_block(b: &Block, scope: &EffectScope, sink: &mut Sink) {
    for s in &b.statements {
        check_statement(s, scope, sink);
    }
}

fn check_statement(s: &Stmt, scope: &EffectScope, sink: &mut Sink) {
    match s {
        Stmt::Let(l) => {
            check_type(&l.ty, scope, sink);
            check_expr(&l.value, scope, sink);
        }
        Stmt::Fn(f) => check_function_in(f, scope, sink),
        Stmt::Expr(e)
        | Stmt::Discard(e)
        | Stmt::Drain(e)
        | Stmt::Emit(e)
        | Stmt::Post(e)
        | Stmt::Assert(e)
        | Stmt::Invariant(e) => check_expr(e, scope, sink),
        Stmt::If(i) => {
            check_expr(&i.cond, scope, sink);
            check_block(&i.then_block, scope, sink);
            if let Some(b) = &i.else_block {
                check_block(b, scope, sink);
            }
        }
        Stmt::While(w) => {
            check_expr(&w.cond, scope, sink);
            check_block(&w.body, scope, sink);
        }
        Stmt::For(f) => {
            check_expr(&f.source, scope, sink);
            check_block(&f.body, scope, sink);
        }
        Stmt::Undo(b) => check_block(b, scope, sink),
        Stmt::Assign(a) => {
            if let Some(ptr) = &a.deref {
                check_expr(ptr, scope, sink);
            }
            for step in &a.path {
                if let lang_tree::Step::Index(at) = step {
                    check_expr(at, scope, sink);
                }
            }
            check_expr(&a.value, scope, sink);
        }
        Stmt::Return(r) => {
            if let Some(e) = &r.value {
                check_expr(e, scope, sink);
            }
        }
        Stmt::Break(_) | Stmt::Continue(_) => {}
    }
}

fn check_expr(e: &Expr, scope: &EffectScope, sink: &mut Sink) {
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
                if let StrPart::Expr(e) = p {
                    check_expr(e, scope, sink);
                }
            }
        }
        ExprKind::Unary { value, .. }
        | ExprKind::Ask(value)
        | ExprKind::OrReturn { base: value } => {
            check_expr(value, scope, sink)
        }
        ExprKind::Member { base, .. }
        | ExprKind::Maybe { base, .. } => {
            check_expr(base, scope, sink)
        }
        ExprKind::Binary { left, right, .. } => {
            check_expr(left, scope, sink);
            check_expr(right, scope, sink);
        }
        ExprKind::Within { at, list } => {
            check_expr(at, scope, sink);
            check_expr(list, scope, sink);
        }
        ExprKind::Index { base, at } => {
            check_expr(base, scope, sink);
            check_expr(at, scope, sink);
        }
        ExprKind::Chain { first, rest } => {
            check_expr(first, scope, sink);
            for (_, e) in rest {
                check_expr(e, scope, sink);
            }
        }
        ExprKind::Call {
            generic_args,
            args,
            ..
        } => {
            for ty in generic_args {
                check_type(ty, scope, sink);
            }
            for e in args {
                check_expr(e, scope, sink);
            }
        }
        ExprKind::Create { args, .. } | ExprKind::ListLit(args) => {
            for e in args {
                check_expr(e, scope, sink);
            }
        }
        ExprKind::Range { start, end } => {
            check_expr(start, scope, sink);
            if let Some(end) = end {
                check_expr(end, scope, sink);
            }
        }
        ExprKind::CallValue { callee, args }
        | ExprKind::MethodCall {
            base: callee,
            args,
            ..
        } => {
            check_expr(callee, scope, sink);
            for e in args {
                check_expr(e, scope, sink);
            }
        }
        ExprKind::VariantLit { base, fields, .. } => {
            check_expr(base, scope, sink);
            for (_, _, e) in fields {
                check_expr(e, scope, sink);
            }
        }
        ExprKind::StructLit {
            generic_args,
            fields,
            ..
        } => {
            for ty in generic_args {
                check_type(ty, scope, sink);
            }
            for (_, _, e) in fields {
                check_expr(e, scope, sink);
            }
        }
        ExprKind::Arena(a) => {
            check_expr(&a.cap, scope, sink);
            check_expr(&a.site, scope, sink);
            check_block(&a.body, scope, sink);
        }
        ExprKind::Block(b) => check_block(b, scope, sink),
        ExprKind::ChainCall { base, block, .. } => {
            check_expr(base, scope, sink);
            check_block(&block.body, scope, sink);
        }
        ExprKind::SearchCall { base, head, .. } => {
            check_expr(base, scope, sink);
            match &**head {
                lang_tree::SearchHead::Arg(e) => {
                    check_expr(e, scope, sink)
                }
                lang_tree::SearchHead::Pattern { pattern, .. } => {
                    check_pattern(pattern, scope, sink)
                }
                lang_tree::SearchHead::Bind { pattern, cond, .. } => {
                    check_pattern(pattern, scope, sink);
                    check_expr(cond, scope, sink);
                }
            }
        }
        ExprKind::Fn(f) => check_function_in(&f.function, scope, sink),
        ExprKind::Match(m) => {
            check_expr(&m.scrutinee, scope, sink);
            for arm in &m.arms {
                check_pattern(&arm.pattern, scope, sink);
                check_expr(&arm.value, scope, sink);
            }
        }
    }
}

fn check_pattern(p: &Pattern, scope: &EffectScope, sink: &mut Sink) {
    match p {
        Pattern::Typed { ty, .. } => check_type(ty, scope, sink),
        Pattern::Literal(e) => check_expr(e, scope, sink),
        Pattern::Range { start, end, .. } => {
            check_expr(start, scope, sink);
            if let Some(end) = end {
                check_expr(end, scope, sink);
            }
        }
        Pattern::Record { fields, .. } => {
            for field in fields {
                check_pattern(&field.pattern, scope, sink);
            }
        }
        Pattern::VariantWith { base, args, .. } => {
            check_expr(base, scope, sink);
            for arg in args {
                check_pattern(arg, scope, sink);
            }
        }
        Pattern::Wildcard | Pattern::Bind { .. } | Pattern::Absent(_) => {}
    }
}

fn check_type(ty: &TypeExpr, scope: &EffectScope, sink: &mut Sink) {
    match &ty.kind {
        TypeExprKind::Named { args, .. } => {
            for arg in args {
                check_type(arg, scope, sink);
            }
        }
        TypeExprKind::Optional(inner) | TypeExprKind::Group(inner) => {
            check_type(inner, scope, sink)
        }
        TypeExprKind::Ptr { inner, .. } => {
            check_type(inner, scope, sink)
        }
        TypeExprKind::Fn {
            params,
            result,
            contracts,
        } => {
            for p in params {
                check_type(p, scope, sink);
            }
            if let Some(r) = result {
                check_type(r, scope, sink);
            }
            let mut vars = 0;
            for (name, span) in contracts.as_deref().unwrap_or(&[]) {
                if scope.iter().any(|(word, _)| word == name) {
                    vars += 1;
                    if vars > 1 {
                        sink.push(
                            Diagnostic::error(
                                codes::E4002,
                                "one functional type takes one \
                                 effect parameter",
                                *span,
                            )
                            .with_note(
                                "two symbols in one type would need \
                                 a relation between them",
                            ),
                        );
                        return;
                    }
                    continue;
                }
                if is_effect_word(name) {
                    sink.push(
                        Diagnostic::error(
                            codes::E4002,
                            format!(
                                "`{name}` is an effect, not a \
                                 contract word"
                            ),
                            *span,
                        )
                        .with_note(
                            "a function type takes only contract \
                             words: pure, no_alloc, stateless, \
                             idempotent, thread_safe, parallel, \
                             reentrant, no_capture",
                        )
                        .with_note(
                            "an effect describes what the body does; \
                             declare it on the function, not in its \
                             type",
                        ),
                    );
                } else if contract_word(name).is_none() {
                    sink.push(
                        Diagnostic::error(
                            codes::E4002,
                            format!("unknown contract word `{name}`"),
                            *span,
                        )
                        .with_note(
                            "these words are allowed: pure, no_alloc, \
                             stateless, idempotent, thread_safe, \
                             parallel, reentrant, no_capture",
                        ),
                    );
                }
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_mask_covers_the_catalog_and_write() {
        assert!(EffectMask::ALL.contains(EffectMask::ALL_OBSERVABLE));
        assert!(!EffectMask::ALL_OBSERVABLE.contains(EffectMask::ALL));
        assert!(
            EffectMask::ALL.contains(effect_bit(crate::WRITE).unwrap())
        );
        assert!(EffectMask::EMPTY.is_empty());
        assert_eq!(
            EffectMask::ALL.without(EffectMask::ALL),
            EffectMask::EMPTY
        );
    }

    #[test]
    fn effects_are_not_contract_words() {
        for word in ["alloc", "io", "panic", "nondet"] {
            assert!(is_effect_word(word), "{word}");
            assert!(!is_effect_word(crate::WRITE), "{word}");
            assert!(contract_forbids(word).is_empty(), "{word}");
        }
        for word in ["pure", "no_alloc", "no_capture"] {
            assert!(!is_effect_word(word), "{word}");
            assert!(contract_word(word).is_some(), "{word}");
        }
        assert!(contract_word("write").is_none());
    }

    #[test]
    fn pure_forbids_everything_but_panic() {
        let pure = ContractSpec::from_words(["pure"].into_iter());
        assert!(pure.has("no_alloc"));
        assert!(!pure.has("parallel"));
        assert!(pure.permits("panic"));
        for effect in crate::OBSERVABLE.iter().filter(|e| **e != "panic")
        {
            assert!(!pure.permits(effect), "{effect}");
        }
        assert!(!pure.permits(crate::WRITE));
    }

    #[test]
    fn a_contract_accepts_what_it_requires() {
        let pure = ContractSpec::from_words(["pure"].into_iter());
        let no_alloc = ContractSpec::from_words(["no_alloc"].into_iter());
        let none = ContractSpec::default();
        assert!(no_alloc.accepts(&pure));
        assert!(!pure.accepts(&no_alloc));
        assert!(none.accepts(&pure));
        assert!(!pure.accepts(&none));
        assert_eq!(pure.common(&no_alloc).words(), ["no_alloc"]);
        assert!(pure.common(&no_alloc).has("no_alloc"));
    }

    #[test]
    fn closure_capture_is_its_own_bit() {
        let plain = ContractSpec::from_words(["no_capture"].into_iter());
        assert!(plain.no_capture);
        assert!(plain.has("no_capture"));
        assert!(plain.words().contains(&"no_capture"));
        let empty = ContractSpec::default();
        assert!(!plain.accepts(&empty));
        assert!(empty.accepts(&plain));
    }

    #[test]
    fn substituted_widens_static_effects_and_keeps_identity() {
        let id = EffectParamId {
            file: 0,
            start: 0,
            index: 0,
        };
        let scope = vec![("E".to_string(), id)];
        let span = Span::new(0, 0, 0);
        let raw = vec![
            ("io".to_string(), span),
            ("E".to_string(), span),
        ];
        let spec = ContractSpec::from_effects(Some(&raw), &scope);

        assert_eq!(spec.substituted(&EffectSubst::new()), spec);

        let mut subst = EffectSubst::new();
        subst.insert(
            id,
            EffectSet {
                mask: EffectMask::EMPTY,
                vars: std::collections::BTreeSet::new(),
                settled: true,
            },
        );
        let applied = spec.substituted(&subst);
        assert!(applied.permits("io"));
        assert!(applied.permits("fs"));
        assert!(applied.permits("net"));
        assert!(!applied.permits("alloc"));

        let raw_ffi = vec![
            ("no_alloc".to_string(), span),
            ("ffi".to_string(), span),
            ("E".to_string(), span),
        ];
        let ffi_spec =
            ContractSpec::from_effects(Some(&raw_ffi), &scope);
        let applied_ffi = ffi_spec.substituted(&subst);
        assert!(applied_ffi.permits("ffi"));
        assert!(applied_ffi.permits("io"));
        assert!(applied_ffi.permits("fs"));
        assert!(!applied_ffi.permits("alloc"));

        let callee_raw = vec![
            ("ffi".to_string(), span),
            ("no_alloc".to_string(), span),
        ];
        let callee =
            ContractSpec::from_effects(Some(&callee_raw), &[]);
        let callee_bound = callee.boundary();
        assert!(!callee_bound.settled);
        let mut callee_subst = EffectSubst::new();
        callee_subst.insert(id, callee_bound);
        let poly_raw = vec![("E".to_string(), span)];
        let poly =
            ContractSpec::from_effects(Some(&poly_raw), &scope);
        let applied_poly = poly.substituted(&callee_subst);
        assert!(applied_poly.permits("ffi"));
        assert!(applied_poly.permits("fs"));
        assert!(!applied_poly.permits("alloc"));
    }

    #[test]
    fn common_keeps_write_when_one_branch_allows_it() {
        let span = Span::new(0, 0, 0);
        let id = EffectParamId {
            file: 0,
            start: 0,
            index: 0,
        };
        let scope = vec![("E".to_string(), id)];
        let empty = ContractSpec::from_effects(Some(&[]), &[]);
        let sym = ContractSpec::from_effects(
            Some(&[("E".to_string(), span)]),
            &scope,
        );
        assert!(empty.boundary().mask.contains(write_bit()));
        assert!(!sym.boundary().mask.contains(write_bit()));
        assert!(
            empty.common(&sym).boundary().mask.contains(write_bit())
        );
        assert!(
            sym.common(&empty).boundary().mask.contains(write_bit())
        );

        let io = ContractSpec::from_effects(
            Some(&[("io".to_string(), span)]),
            &[],
        );
        assert!(io.boundary().mask.contains(write_bit()));
        assert!(io.common(&sym).boundary().mask.contains(write_bit()));
        assert!(sym.common(&io).boundary().mask.contains(write_bit()));
    }

    #[test]
    fn explicit_effect_boundaries_subtract_contract_words() {
        let span = Span::new(0, 0, 0);
        let ffi = ContractSpec::from_effects(
            Some(&[
                ("no_alloc".to_string(), span),
                ("ffi".to_string(), span),
            ]),
            &[],
        );
        assert!(ffi.permits("ffi"));
        assert!(ffi.permits("io"));
        assert!(ffi.permits("fs"));
        assert!(ffi.permits("net"));
        assert!(ffi.permits("panic"));
        assert!(!ffi.permits("alloc"));

        let stateless_io = ContractSpec::from_effects(
            Some(&[
                ("stateless".to_string(), span),
                ("io".to_string(), span),
            ]),
            &[],
        );
        assert!(stateless_io.permits("io"));
        assert!(!stateless_io.permits("fs"));
        assert!(!stateless_io.permits("net"));
    }
}
