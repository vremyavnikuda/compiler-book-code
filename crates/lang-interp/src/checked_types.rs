use std::cell::{Cell, RefCell};

use crate::fast_hash::FastMap;
use lang_check::{CheckArtifact, SiteTable, Ty, Types};
use lang_diagnostics::Span;
use lang_trap::Reason;

struct Table {
    types: FastMap<(u32, u32, u32), Ty>,
    injections: FastMap<(u32, u32, u32), Ty>,
    sites: SiteTable,
    resets: std::collections::BTreeSet<(u32, u32, u32)>,
    predicates: std::collections::BTreeMap<(u32, u32, u32), bool>,
}

thread_local! {
    static CURRENT: RefCell<Option<Table>> =
        const { RefCell::new(None) };
    static INJECTS: Cell<bool> = const { Cell::new(false) };
}

pub(crate) struct Guard(Option<Table>, bool);

impl Drop for Guard {
    fn drop(&mut self) {
        CURRENT.with(|current| {
            *current.borrow_mut() = self.0.take();
        });
        INJECTS.with(|i| i.set(self.1));
    }
}

pub(crate) fn enter(checked: &CheckArtifact) -> Guard {
    let table = Table {
        types: fast(&checked.types),
        injections: fast(&checked.injections),
        sites: checked.sites.clone(),
        resets: checked.resolution.resets().clone(),
        predicates: checked.resolution.predicates().clone(),
    };
    let some = !checked.injections.is_empty();
    let had = INJECTS.with(|i| i.replace(some));
    let old = CURRENT.with(|c| c.borrow_mut().replace(table));
    Guard(old, had)
}

fn fast(types: &Types) -> FastMap<(u32, u32, u32), Ty> {
    types.iter().map(|(k, v)| (*k, v.clone())).collect()
}

pub(crate) fn is_reset(span: Span) -> bool {
    CURRENT.with(|current| {
        current.borrow().as_ref().is_some_and(|table| {
            table.resets.contains(&(span.file, span.start, span.end))
        })
    })
}

pub(crate) fn site(span: Span, reason: Reason) -> Option<u32> {
    CURRENT.with(|current| {
        current.borrow().as_ref()?.sites.index_of(span, reason)
    })
}

pub(crate) fn shown(cause: lang_trap::Cause) -> String {
    CURRENT.with(|current| match current.borrow().as_ref() {
        Some(table) => table.sites.show(cause),
        None => SiteTable::default().show(cause),
    })
}

pub(crate) fn injected(span: Span) -> bool {
    if !INJECTS.with(Cell::get) {
        return false;
    }
    CURRENT.with(|current| {
        current.borrow().as_ref().is_some_and(|table| {
            table
                .injections
                .contains_key(&(span.file, span.start, span.end))
        })
    })
}

pub(crate) fn of(span: Span) -> Option<Ty> {
    CURRENT.with(|current| {
        let current = current.borrow();
        current
            .as_ref()?
            .types
            .get(&(span.file, span.start, span.end))
            .cloned()
    })
}

pub(crate) fn predicate(span: Span) -> Option<bool> {
    CURRENT.with(|current| {
        current
            .borrow()
            .as_ref()?
            .predicates
            .get(&(span.file, span.start, span.end))
            .copied()
    })
}
