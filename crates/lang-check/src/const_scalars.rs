use lang_tree::{BindingKind, Expr, ExprKind, Resolution};
use std::collections::HashMap;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum ConstScalar {
    Int(i128),
    Resource(i128),
    TextBytes(u64),
}

pub type ConstScalars = HashMap<String, ConstScalar>;

pub(crate) fn known<'a>(
    e: &Expr,
    values: &'a ConstScalars,
    resolution: &Resolution,
) -> Option<&'a ConstScalar> {
    let binding = resolution.binding(resolution.use_at(e.span)?)?;
    if binding.kind != BindingKind::Constant {
        return None;
    }
    values.get(&binding.name)
}

pub(crate) fn integer(
    e: &Expr,
    values: &ConstScalars,
    resolution: &Resolution,
) -> Option<u64> {
    crate::static_arena::integer(e).or_else(|| {
        match known(e, values, resolution)? {
            ConstScalar::Int(n) => u64::try_from(*n).ok(),
            _ => None,
        }
    })
}

pub(crate) fn resource(
    e: &Expr,
    values: &ConstScalars,
    resolution: &Resolution,
) -> Option<u64> {
    if let Some(ConstScalar::Resource(n)) =
        known(e, values, resolution)
    {
        return u64::try_from(*n).ok();
    }
    if let ExprKind::Call { callee, args, .. } = &e.kind {
        if callee == "bytes" {
            return args
                .first()
                .and_then(|e| integer(e, values, resolution));
        }
    }
    None
}
