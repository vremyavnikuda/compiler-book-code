use std::collections::{BTreeMap, BTreeSet};

use crate::*;
use lang_diagnostics::Span;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct BindingId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ScopeId(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BindingKind {
    Constant,
    Parameter,
    Local,
    Iteration,
    PatternBinding,
    Arena,
    Receiver,
    BlockParam,
    Function,
    Capture,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct BindingInfo {
    pub id: BindingId,
    pub name: String,
    pub span: Span,
    pub scope: ScopeId,
    pub kind: BindingKind,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ScopeInfo {
    pub id: ScopeId,
    pub parent: Option<ScopeId>,
    pub span: Span,
}

type Site = (u32, u32, u32);
fn site(span: Span) -> Site {
    (span.file, span.start, span.end)
}

#[derive(Debug, Clone, Default)]
pub struct Resolution {
    pub bindings: Vec<BindingInfo>,
    pub scopes: Vec<ScopeInfo>,
    uses: BTreeMap<Site, BindingId>,
    declarations: BTreeMap<(Site, String), BindingId>,
    block_scopes: BTreeMap<Site, ScopeId>,
    symbols: BTreeSet<Site>,
    functions: BTreeSet<String>,
    resets: BTreeSet<Site>,
    peels: BTreeMap<Site, usize>,
    entries: BTreeMap<String, Entry>,
    settled: BTreeSet<Site>,
    shown: BTreeSet<Site>,
    lazy_stops: BTreeSet<Site>,
    predicates: BTreeMap<Site, bool>,
    variant_fields: BTreeMap<Site, Vec<String>>,
    pub(crate) cell_owners: BTreeSet<BindingId>,
    pub(crate) optional_cell_owners: BTreeSet<BindingId>,
}

#[derive(Debug, Clone)]
pub struct Entry {
    pub params: Vec<(String, Span)>,
    pub conditions: Vec<Expr>,
}

impl Resolution {
    pub fn guarded(&self, function: &str) -> bool {
        self.entries.contains_key(function)
    }
    pub fn entry(&self, function: &str) -> Option<&Entry> {
        self.entries.get(function)
    }
    pub(crate) fn note_entry(&mut self, function: &str, entry: Entry) {
        self.entries.insert(function.to_string(), entry);
    }
    pub fn checks_entry(&self, function: &str, call: Span) -> bool {
        self.guarded(function) && !self.settled.contains(&site(call))
    }
    pub fn shows_reason(&self, arm: Span) -> bool {
        self.shown.contains(&site(arm))
    }
    pub fn mark_shown(&mut self, at: (u32, u32, u32)) {
        self.shown.insert(at);
    }
    pub fn is_lazy_stop(&self, at: Span) -> bool {
        self.lazy_stops.contains(&site(at))
    }
    pub fn mark_lazy_stop(&mut self, at: (u32, u32, u32)) {
        self.lazy_stops.insert(at);
    }
    pub fn mark_settled(&mut self, at: (u32, u32, u32)) {
        self.settled.insert(at);
    }
    pub fn use_at(&self, span: Span) -> Option<BindingId> {
        self.uses.get(&site(span)).copied()
    }
    pub fn declared_at(
        &self,
        span: Span,
        name: &str,
    ) -> Option<BindingId> {
        self.declarations
            .get(&(site(span), name.to_owned()))
            .copied()
    }
    pub fn binding(&self, id: BindingId) -> Option<&BindingInfo> {
        id.0.checked_sub(1)
            .and_then(|i| self.bindings.get(i as usize))
    }
    pub fn scope_at(&self, span: Span) -> Option<ScopeId> {
        self.block_scopes.get(&site(span)).copied()
    }
    pub fn local_call(&self, name: &str, span: Span) -> Option<Expr> {
        let callee = Expr::call_head(name, span);
        let id = self.use_at(callee.span)?;
        (self.binding(id)?.kind != BindingKind::Constant).then_some(callee)
    }

    pub fn function_name(&self, name: &str, span: Span) -> bool {
        self.use_at(span).is_none() && self.functions.contains(name)
    }

    pub fn is_symbol_at(&self, span: Span) -> bool {
        self.symbols.contains(&site(span))
    }
    pub fn is_cell_owner(&self, id: BindingId) -> bool {
        self.cell_owners.contains(&id)
    }
    pub fn is_optional_cell_owner(&self, id: BindingId) -> bool {
        self.optional_cell_owners.contains(&id)
    }
    pub fn is_reset(&self, span: Span) -> bool {
        self.resets.contains(&site(span))
    }
    pub fn mark_reset(&mut self, at: (u32, u32, u32)) {
        self.resets.insert(at);
    }
    pub fn peel_at(&self, span: Span) -> Option<usize> {
        self.peels.get(&site(span)).copied()
    }
    pub fn mark_peel(&mut self, at: (u32, u32, u32), layers: usize) {
        self.peels.insert(at, layers);
    }
    pub fn mark_predicate(
        &mut self,
        at: (u32, u32, u32),
        takes_ref: bool,
    ) {
        self.predicates.insert(at, takes_ref);
    }
    pub fn predicate_at(&self, span: Span) -> Option<bool> {
        self.predicates.get(&site(span)).copied()
    }
    pub fn predicates(&self) -> &BTreeMap<(u32, u32, u32), bool> {
        &self.predicates
    }
    pub fn mark_variant_fields(
        &mut self,
        at: (u32, u32, u32),
        fields: Vec<String>,
    ) {
        self.variant_fields.insert(at, fields);
    }
    pub fn variant_fields(&self, span: Span) -> Option<&[String]> {
        self.variant_fields.get(&site(span)).map(Vec::as_slice)
    }
    pub fn resets(&self) -> &BTreeSet<(u32, u32, u32)> {
        &self.resets
    }
    pub fn scope_contains(
        &self,
        outer: ScopeId,
        mut inner: ScopeId,
    ) -> bool {
        loop {
            if outer == inner {
                return true;
            }
            let Some(parent) = self
                .scopes
                .get(inner.0 as usize)
                .and_then(|s| s.parent)
            else {
                return false;
            };
            inner = parent;
        }
    }
}

impl Resolution {
    pub fn resolve(program: &Program) -> Self {
        walk::resolve(program)
    }
}

#[path = "resolution_walk.rs"]
mod walk;
#[path = "resolution_writes.rs"]
mod writes;
pub use writes::writes_binding;

impl Resolution {
    pub fn uses_of(&self, id: BindingId) -> usize {
        self.uses.values().filter(|&&used| used == id).count()
    }
}

impl Resolution {
    pub fn reads_within(&self, span: Span, id: BindingId) -> bool {
        let (file, start, end) = site(span);
        self.uses
            .range((file, start, start)..=(file, end, end))
            .any(|(at, used)| *used == id && at.2 <= end)
    }
}

impl Resolution {
    pub fn last_use(&self, id: BindingId) -> Option<Span> {
        self.uses_at(id).into_iter().max_by_key(|at| at.end)
    }

    pub fn uses_at(&self, id: BindingId) -> Vec<Span> {
        let mut out: Vec<Span> = self
            .uses
            .iter()
            .filter(|(_, used)| **used == id)
            .map(|((file, start, end), _)| Span {
                file: *file,
                start: *start,
                end: *end,
            })
            .collect();
        out.sort_by_key(|s| s.start);
        out
    }
}
