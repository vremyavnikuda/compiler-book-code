use std::cell::RefCell;
use std::collections::{HashMap, HashSet};

use lang_diagnostics::Sink;
use lang_tree::{Program, TypeExpr, TypeKind};

use crate::{Checker, Ty, TypeInfo};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Size {
    Fixed(u64),
    Dynamic,
    Unknown,
}

impl Size {
    fn add(self, other: Self) -> Self {
        match (self, other) {
            (Self::Unknown, _) | (_, Self::Unknown) => Self::Unknown,
            (Self::Dynamic, _) | (_, Self::Dynamic) => Self::Dynamic,
            (Self::Fixed(a), Self::Fixed(b)) => a
                .checked_add(b)
                .map(Self::Fixed)
                .unwrap_or(Self::Unknown),
        }
    }

    fn max(self, other: Self) -> Self {
        match (self, other) {
            (Self::Unknown, _) | (_, Self::Unknown) => Self::Unknown,
            (Self::Dynamic, _) | (_, Self::Dynamic) => Self::Dynamic,
            (Self::Fixed(a), Self::Fixed(b)) => Self::Fixed(a.max(b)),
        }
    }
}

pub struct Layout {
    enums: HashMap<String, Vec<String>>,
    types: HashMap<String, TypeInfo>,
    fields: HashMap<String, Fields>,
    variants: HashMap<String, HashMap<String, Fields>>,
    cache: RefCell<HashMap<String, Size>>,
}

type Fields = Vec<(String, Option<Ty>)>;

impl Layout {
    pub fn new(program: &Program) -> Self {
        let mut sink = Sink::new();
        let enums = crate::collect_enums(program, &mut sink);
        let types = crate::collect_types(program, &enums, &mut sink);
        let fields = program
            .types
            .iter()
            .map(|decl| {
                let generics: Vec<String> = decl
                    .generics
                    .iter()
                    .map(|(name, _)| name.clone())
                    .collect();
                let fields = decl
                    .fields
                    .iter()
                    .map(|field| {
                        let ty = crate::resolve_in(
                            &field.ty, &enums, &types, &generics, &[],
                        );
                        (field.name.clone(), ty)
                    })
                    .collect();
                (decl.name.clone(), fields)
            })
            .collect();
        let variants = program
            .enums
            .iter()
            .map(|decl| {
                let variants = decl
                    .variants
                    .iter()
                    .map(|variant| {
                        let fields = variant
                            .fields
                            .iter()
                            .map(|field| {
                                let ty = crate::resolve_ty(
                                    &field.ty, &enums, &types,
                                );
                                (field.name.clone(), ty)
                            })
                            .collect();
                        (variant.name.clone(), fields)
                    })
                    .collect();
                (decl.name.clone(), variants)
            })
            .collect();
        Self {
            enums,
            types,
            fields,
            variants,
            cache: RefCell::new(HashMap::new()),
        }
    }

    pub fn resolve(&self, name: &str) -> Option<Ty> {
        self.resolve_expr(&lang_tree::parse_canonical(name)?)
    }

    pub fn resolve_expr(&self, ty: &TypeExpr) -> Option<Ty> {
        crate::resolve_ty(ty, &self.enums, &self.types)
    }

    pub fn size_of(&self, ty: &Ty) -> Size {
        self.measure(ty, &mut Vec::new(), false)
    }

    pub(crate) fn slot_size(&self, ty: &Ty) -> Option<u64> {
        match self.measure(ty, &mut Vec::new(), true) {
            Size::Fixed(n) => Some(n),
            _ => None,
        }
    }

    pub fn least(&self, ty: &Ty) -> Option<u64> {
        match self.size_of(ty) {
            Size::Fixed(n) => Some(n),
            Size::Dynamic if matches!(ty, Ty::Optional(_)) => Some(1),
            _ => None,
        }
    }

    pub fn field_types(&self, ty: &Ty) -> Option<Vec<(String, Ty)>> {
        let Ty::Data(name, args) = ty else {
            return None;
        };
        let info = self.types.get(name)?;
        if info.generics.len() != args.len() {
            return None;
        }
        let bound = crate::bind_of(&info.generics, args);
        Self::resolved_fields(self.fields.get(name)?, &bound)
    }

    pub fn variant_types(
        &self,
        enum_name: &str,
        variant_name: &str,
    ) -> Option<Vec<(String, Ty)>> {
        let fields =
            self.variants.get(enum_name)?.get(variant_name)?;
        Self::resolved_fields(fields, &HashMap::new())
    }

    fn resolved_fields(
        fields: &Fields,
        bound: &HashMap<String, Ty>,
    ) -> Option<Vec<(String, Ty)>> {
        fields
            .iter()
            .map(|(name, ty)| {
                Some((
                    name.clone(),
                    Checker::substitute(ty.as_ref()?, bound),
                ))
            })
            .collect()
    }

    fn measure(
        &self,
        ty: &Ty,
        active: &mut Vec<(Ty, String)>,
        slot: bool,
    ) -> Size {
        let key = format!("{ty:?}");
        if !slot
            && let Some(size) = self.cache.borrow().get(&key).copied()
        {
            return size;
        }
        if active.iter().any(|(previous, previous_key)| {
            if previous_key == &key {
                return true;
            }
            matches!((previous, ty),
                (Ty::Data(a, _), Ty::Data(b, _))
                if a == b && key.len() >= previous_key.len())
        }) {
            return Size::Unknown;
        }
        active.push((ty.clone(), key.clone()));
        let size = self.uncached(ty, active, slot);
        active.pop();
        if !slot {
            self.cache.borrow_mut().insert(key, size);
        }
        size
    }

    fn uncached(
        &self,
        ty: &Ty,
        active: &mut Vec<(Ty, String)>,
        slot: bool,
    ) -> Size {
        match ty {
            Ty::Bool => Size::Fixed(1),
            Ty::Int(width) => {
                if matches!(width.bits, 8 | 16 | 32 | 64)
                    || width.bits == 128 && width.signed
                {
                    Size::Fixed(u64::from(width.bits / 8))
                } else {
                    Size::Unknown
                }
            }
            Ty::Float(bits) if matches!(bits, 32 | 64) => {
                Size::Fixed(u64::from(bits / 8))
            }
            Ty::Float(_) => Size::Unknown,
            Ty::Decimal => Size::Fixed(20),
            Ty::Char => Size::Fixed(4),
            Ty::Resource | Ty::Cause => Size::Fixed(8),
            Ty::List(_)
            | Ty::Map(_, _)
            | Ty::Cell(_)
            | Ty::Addr(_)
            | Ty::Ref(_)
            | Ty::MutRef(_)
            | Ty::Ptr(_)
            | Ty::MutPtr(_) => Size::Fixed(8),
            Ty::Fn(_) => Size::Fixed(2 * 8),
            Ty::Str if slot => Size::Fixed(8),
            Ty::Span(_) | Ty::MutSpan(_) if slot => Size::Fixed(24),
            Ty::Range(_) if slot => Size::Fixed(17),
            Ty::Str | Ty::Span(_) | Ty::MutSpan(_) => Size::Dynamic,
            Ty::Optional(inner) => {
                match self.measure(inner, active, slot) {
                    Size::Fixed(n) => {
                        Size::Fixed(n.max(8)).add(Size::Fixed(1))
                    }
                    other => other.add(Size::Fixed(1)),
                }
            }
            Ty::Enum(name) => self.enum_size(name, active, slot),
            Ty::Data(name, args) => {
                self.data_size(name, args, active, slot)
            }
            Ty::Unit => Size::Fixed(0),
            Ty::Range(_) | Ty::Arena | Ty::Var(_) => {
                Size::Unknown
            }
        }
    }

    fn data_size(
        &self,
        name: &str,
        args: &[Ty],
        active: &mut Vec<(Ty, String)>,
        slot: bool,
    ) -> Size {
        let Some(info) = self.types.get(name) else {
            return Size::Unknown;
        };
        if info.generics.len() != args.len() {
            return Size::Unknown;
        }
        if matches!(info.kind, TypeKind::Entity | TypeKind::Cell) {
            return Size::Fixed(8);
        }
        let Some(fields) = self.fields.get(name) else {
            return Size::Unknown;
        };
        let bound = crate::bind_of(&info.generics, args);
        self.field_sum(fields, &bound, active, slot)
    }

    fn enum_size(
        &self,
        name: &str,
        active: &mut Vec<(Ty, String)>,
        slot: bool,
    ) -> Size {
        let Some(variants) = self.variants.get(name) else {
            return Size::Unknown;
        };
        let data =
            variants.values().fold(Size::Fixed(0), |size, fields| {
                let cost = self.field_sum(
                    fields,
                    &HashMap::new(),
                    active,
                    slot,
                );
                size.max(cost)
            });
        data.add(Size::Fixed(tag_bytes(variants.len())))
    }

    fn field_sum(
        &self,
        fields: &Fields,
        bound: &HashMap<String, Ty>,
        active: &mut Vec<(Ty, String)>,
        slot: bool,
    ) -> Size {
        fields.iter().fold(Size::Fixed(0), |size, (_, field)| {
            let cost = field.as_ref().map_or(Size::Unknown, |ty| {
                let ty = Checker::substitute(ty, bound);
                self.measure(&ty, active, slot)
            });
            size.add(cost)
        })
    }

    pub fn constructor_types(
        &self,
        name: &str,
    ) -> Option<(Vec<Ty>, Ty)> {
        let info = self.types.get(name)?;
        let params = info.make.as_ref()?.clone();
        let own =
            info.generics.iter().map(|g| Ty::Var(g.clone())).collect();
        let target = Ty::Data(name.to_string(), own);
        let result = if info.make_leaves {
            Ty::Optional(Box::new(target))
        } else {
            target
        };
        Some((params, result))
    }

    pub fn method_types(
        &self,
        type_name: &str,
        method_name: &str,
    ) -> Option<(Vec<Ty>, Option<Ty>)> {
        let info = self.types.get(type_name)?;
        let sig = info.methods.get(method_name)?;
        let own =
            info.generics.iter().map(|g| Ty::Var(g.clone())).collect();
        let mut params = vec![Ty::Data(type_name.to_string(), own)];
        params.extend(sig.params.clone());
        Some((params, sig.result.clone()))
    }
}

pub fn tag_bytes(variants: usize) -> u64 {
    match variants {
        0 | 1 => 0,
        2..=256 => 1,
        257..=65_536 => 2,
        _ => 4,
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Place {
    pub field: String,
    pub at: u64,
    pub size: Size,
}

impl Layout {
    pub fn offsets(&self, ty: &Ty) -> Option<Vec<Place>> {
        let fields = self.field_types(ty)?;
        let mut out = Vec::new();
        let mut at = 0u64;
        for (field, field_ty) in fields {
            let size = self.size_of(&field_ty);
            out.push(Place { field, at, size });
            let Size::Fixed(bytes) = size else {
                break;
            };
            let Some(next) = at.checked_add(bytes) else {
                break;
            };
            at = next;
        }
        Some(out)
    }
}

impl Layout {
    pub fn handle(&self, ty: &Ty) -> bool {
        match ty {
            Ty::List(_) | Ty::Map(_, _) | Ty::Cell(_) => true,
            Ty::Resource => true,
            Ty::Data(name, _) => {
                self.types.get(name).is_some_and(|info| {
                    matches!(
                        info.kind,
                        TypeKind::Entity | TypeKind::Cell
                    )
                })
            }
            _ => false,
        }
    }
}

impl Layout {
    fn reaches_with(
        &self,
        ty: &Ty,
        target: &str,
        visited: &mut HashSet<String>,
    ) -> bool {
        match ty {
            Ty::Enum(name) => {
                if name == target {
                    return true;
                }
                if !visited.insert(name.clone()) {
                    return false;
                }
                if let Some(vars) = self.enums.get(name) {
                    for var in vars {
                        if let Some(fields) =
                            self.variant_types(name, var)
                        {
                            for (_, f_ty) in fields {
                                if self.reaches_with(
                                    &f_ty, target, visited,
                                ) {
                                    return true;
                                }
                            }
                        }
                    }
                }
                false
            }
            Ty::Data(name, _) => {
                if name == target {
                    return true;
                }
                if self.handle(ty) {
                    return false;
                }
                if !visited.insert(name.clone()) {
                    return false;
                }
                if let Some(fields) = self.field_types(ty) {
                    for (_, f_ty) in fields {
                        if self.reaches_with(&f_ty, target, visited) {
                            return true;
                        }
                    }
                }
                false
            }
            Ty::Optional(inner) => {
                self.reaches_with(inner, target, visited)
            }
            _ => false,
        }
    }

    pub fn is_boxed_field(&self, owner: &Ty, field: &Ty) -> bool {
        let Ty::Optional(inner) = field else {
            return false;
        };
        if self.handle(owner) {
            return false;
        }
        let target = match owner {
            Ty::Data(name, _) => name,
            Ty::Enum(name) => name,
            _ => return false,
        };
        self.reaches_with(inner, target, &mut HashSet::new())
    }
}
