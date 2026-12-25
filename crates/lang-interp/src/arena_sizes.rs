use std::cell::RefCell;

use lang_check::{Layout, Size, Ty};
use lang_diagnostics::Span;
use lang_tree::Program;

use crate::{Fault, Outcome, Value};

struct Metadata {
    layout: Layout,
}

thread_local! {
    static CURRENT: RefCell<Option<Metadata>> =
        const { RefCell::new(None) };
}

pub(crate) struct Guard(Option<Metadata>);

impl Drop for Guard {
    fn drop(&mut self) {
        CURRENT.with(|current| {
            *current.borrow_mut() = self.0.take();
        });
    }
}

pub(crate) fn enter(program: &Program) -> Guard {
    let metadata = Metadata {
        layout: Layout::new(program),
    };
    Guard(
        CURRENT.with(|current| current.borrow_mut().replace(metadata)),
    )
}

pub(crate) fn element_type(span: Span) -> Outcome<Ty> {
    match crate::checked_types::of(span) {
        Some(Ty::Span(item) | Ty::MutSpan(item)) => Ok(*item),
        _ => Err(Fault::ArenaSizeUnknown.into()),
    }
}

pub(crate) fn cost(ty: &Ty, value: &Value) -> Outcome<i128> {
    CURRENT.with(|current| {
        let current = current.borrow();
        let current =
            current.as_ref().ok_or(Fault::ArenaSizeUnknown)?;
        Ok(measure(&current.layout, ty, value)?.max(1))
    })
}

fn add(left: i128, right: i128) -> Outcome<i128> {
    left.checked_add(right)
        .ok_or_else(|| Fault::ArenaExhausted.into())
}

fn measure(layout: &Layout, ty: &Ty, value: &Value) -> Outcome<i128> {
    match layout.size_of(ty) {
        Size::Fixed(bytes) => return Ok(i128::from(bytes)),
        Size::Unknown => return Err(Fault::ArenaSizeUnknown.into()),
        Size::Dynamic => {}
    }
    match (ty, value) {
        (Ty::Str, Value::Str(text)) => Ok(text.len() as i128),
        (Ty::Optional(inner), Value::Opt(value)) => match value {
            crate::Opt::Some(value) => {
                add(1, measure(layout, inner, value)?)
            }
            crate::Opt::Empty(_) => Ok(1),
        },
        (Ty::Data(_, _), Value::Struct { fields, .. }) => {
            let types = layout
                .field_types(ty)
                .ok_or(Fault::ArenaSizeUnknown)?;
            field_cost(layout, &types, fields)
        }
        (
            Ty::Enum(name),
            Value::Variant {
                variant, fields, ..
            },
        ) => {
            let types = layout
                .variant_types(name, variant)
                .ok_or(Fault::ArenaSizeUnknown)?;
            field_cost(layout, &types, fields)
        }
        (
            Ty::Span(_) | Ty::MutSpan(_),
            Value::Span {
                store, from, len, ..
            },
        ) => {
            let store = store.borrow();
            let end =
                from.checked_add(*len).ok_or(Fault::ArenaExhausted)?;
            let costs = store
                .costs
                .get(*from..end)
                .ok_or(Fault::EscapedArena)?;
            costs.iter().try_fold(0, |sum, cost| add(sum, *cost))
        }
        _ => Err(Fault::ArenaSizeUnknown.into()),
    }
}

fn field_cost(
    layout: &Layout,
    types: &[(String, Ty)],
    fields: &[(String, Value)],
) -> Outcome<i128> {
    let mut total = 0;
    for (name, ty) in types {
        let (_, value) = fields
            .iter()
            .find(|(field, _)| field == name)
            .ok_or(Fault::ArenaSizeUnknown)?;
        total = add(total, measure(layout, ty, value)?)?;
    }
    Ok(total)
}

pub(crate) fn zero(ty: &Ty) -> Outcome<Value> {
    Ok(match ty {
        Ty::Int(width) => Value::Int(0, *width),
        Ty::Float(bits) => Value::Float(0.0, *bits),
        Ty::Decimal => Value::Dec(crate::Decimal::from_int(0)),
        Ty::Resource => Value::Resource(0),
        _ => return Err(Fault::ArenaSizeUnknown.into()),
    })
}
