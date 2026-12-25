mod body;
mod run;

pub use body::{Body, CellMessage, EnvField, define, module};
pub use run::{jit, jit_before, object};

use std::num::NonZeroU32;

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Held {
    Flat,
    Closure,
    Text,
    List(Kind, Box<Held>),
    Record(u32, Vec<Held>),
    Variant(u32, Vec<Vec<Held>>),
    Maybe(Box<Held>),
    Object(u32, Vec<Held>),
    Map(Kind, Kind, Box<Held>, Box<Held>),
    Again(u32),
    Boxed(u32),
}

impl Held {
    pub fn field(&self, idx: usize) -> Option<Held> {
        match self {
            Held::Object(id, fields) => {
                fields.get(idx).map(|f| f.again_as(*id, self))
            }
            Held::Record(_, fields) => fields.get(idx).cloned(),
            _ => None,
        }
    }

    fn again_as(&self, id: u32, whole: &Held) -> Held {
        let sub = |h: &Held| h.again_as(id, whole);
        match self {
            Held::Again(i) if *i == id => whole.clone(),
            Held::List(kind, h) => Held::List(*kind, Box::new(sub(h))),
            Held::Maybe(h) => Held::Maybe(Box::new(sub(h))),
            Held::Map(k, v, kh, vh) => {
                Held::Map(*k, *v, Box::new(sub(kh)), Box::new(sub(vh)))
            }
            Held::Record(r, fs) => {
                Held::Record(*r, fs.iter().map(sub).collect())
            }
            Held::Variant(r, cs) => Held::Variant(
                *r,
                cs.iter()
                    .map(|c| c.iter().map(sub).collect())
                    .collect(),
            ),
            Held::Object(i, fs) if *i != id => {
                Held::Object(*i, fs.iter().map(sub).collect())
            }
            other => other.clone(),
        }
    }

    pub fn kind(&self) -> Option<Kind> {
        match self {
            Held::Flat => None,
            Held::Closure => Some(Kind::Closure),
            Held::Text => Some(Kind::Text),
            Held::List(..)
            | Held::Map(..)
            | Held::Object(..)
            | Held::Again(_)
            | Held::Boxed(_) => Some(Kind::Handle),
            Held::Record(id, _) => Some(Kind::Record(*id)),
            Held::Variant(id, _) => Some(Kind::Variant(*id)),
            Held::Maybe(inner) => {
                Inner::from_kind(inner.kind()?).map(Kind::Maybe)
            }
        }
    }
}

use inkwell::AddressSpace;
use inkwell::OptimizationLevel;
use inkwell::context::Context;
use inkwell::module::Linkage;
use inkwell::targets::{
    CodeModel, InitializationConfig, RelocMode, Target, TargetData,
    TargetMachine,
};
use inkwell::types::{
    BasicMetadataTypeEnum, BasicType, BasicTypeEnum, IntType,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Inner {
    Int { bits: u32, signed: bool },
    Float { bits: u32 },
    Decimal,
    Bool,
    Handle,
    Closure,
    Text,
    Range,
    View,
    Record(u32),
    Variant(u32),
    Unit,
    Nested(Leaf, u32),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Leaf {
    Int { bits: u32, signed: bool },
    Float { bits: u32 },
    Decimal,
    Bool,
    Handle,
    Closure,
    Text,
    Range,
    View,
    Record(u32),
    Variant(u32),
    Unit,
}

impl Leaf {
    fn to_inner(self) -> Inner {
        match self {
            Leaf::Int { bits, signed } => Inner::Int { bits, signed },
            Leaf::Float { bits } => Inner::Float { bits },
            Leaf::Decimal => Inner::Decimal,
            Leaf::Bool => Inner::Bool,
            Leaf::Handle => Inner::Handle,
            Leaf::Closure => Inner::Closure,
            Leaf::Text => Inner::Text,
            Leaf::Range => Inner::Range,
            Leaf::View => Inner::View,
            Leaf::Record(id) => Inner::Record(id),
            Leaf::Variant(id) => Inner::Variant(id),
            Leaf::Unit => Inner::Unit,
        }
    }

    fn from_inner(inner: Inner) -> Option<Self> {
        Some(match inner {
            Inner::Int { bits, signed } => Leaf::Int { bits, signed },
            Inner::Float { bits } => Leaf::Float { bits },
            Inner::Decimal => Leaf::Decimal,
            Inner::Bool => Leaf::Bool,
            Inner::Handle => Leaf::Handle,
            Inner::Closure => Leaf::Closure,
            Inner::Text => Leaf::Text,
            Inner::Range => Leaf::Range,
            Inner::View => Leaf::View,
            Inner::Record(id) => Leaf::Record(id),
            Inner::Variant(id) => Leaf::Variant(id),
            Inner::Unit => Leaf::Unit,
            Inner::Nested(..) => return None,
        })
    }
}

impl Inner {
    pub fn to_kind(self) -> Kind {
        match self {
            Inner::Int { bits, signed } => Kind::Int { bits, signed },
            Inner::Float { bits } => Kind::Float { bits },
            Inner::Decimal => Kind::Decimal,
            Inner::Bool => Kind::Bool,
            Inner::Handle => Kind::Handle,
            Inner::Closure => Kind::Closure,
            Inner::Text => Kind::Text,
            Inner::Range => Kind::Range,
            Inner::View => Kind::View,
            Inner::Record(id) => Kind::Record(id),
            Inner::Variant(id) => Kind::Variant(id),
            Inner::Unit => Kind::Unit,
            Inner::Nested(leaf, 1) => Kind::Maybe(leaf.to_inner()),
            Inner::Nested(leaf, depth) => {
                Kind::Maybe(Inner::Nested(leaf, depth - 1))
            }
        }
    }

    pub fn from_kind(kind: Kind) -> Option<Self> {
        match kind {
            Kind::Maybe(Inner::Nested(leaf, depth)) => {
                Some(Inner::Nested(leaf, depth + 1))
            }
            Kind::Maybe(inner) => {
                Leaf::from_inner(inner).map(|l| Inner::Nested(l, 1))
            }
            Kind::Int { bits, signed } => {
                Some(Inner::Int { bits, signed })
            }
            Kind::Float { bits } => Some(Inner::Float { bits }),
            Kind::Decimal => Some(Inner::Decimal),
            Kind::Bool => Some(Inner::Bool),
            Kind::Handle => Some(Inner::Handle),
            Kind::Closure => Some(Inner::Closure),
            Kind::Text => Some(Inner::Text),
            Kind::Range => Some(Inner::Range),
            Kind::View => Some(Inner::View),
            Kind::Record(id) => Some(Inner::Record(id)),
            Kind::Variant(id) => Some(Inner::Variant(id)),
            Kind::Unit => Some(Inner::Unit),
            _ => None,
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Kind {
    Int {
        bits: u32,
        signed: bool,
    },
    Float {
        bits: u32,
    },
    Decimal,
    Bool,
    Handle,
    Closure,
    Text,
    Maybe(Inner),
    Range,
    Record(u32),
    Variant(u32),
    View,
    Unit,
    Other,
}

impl Kind {
    pub fn held(self) -> Option<Kind> {
        match self {
            Kind::Maybe(inner) => Some(inner.to_kind()),
            _ => None,
        }
    }
}

pub fn kind_size(kind: Kind, shapes: &[Shape]) -> u32 {
    match kind {
        Kind::Int { bits, .. } | Kind::Float { bits } => {
            bits.div_ceil(8)
        }
        Kind::Bool => 1,
        Kind::Decimal => 20,
        Kind::Handle | Kind::Text => 8,
        Kind::Closure => 2 * kind_size(Kind::Handle, shapes),
        Kind::Range => 17,
        Kind::Record(id) => shapes.get(id as usize).map_or(0, |s| {
            s.fields.iter().map(|f| kind_size(*f, shapes)).sum()
        }),
        Kind::Variant(id) => shapes
            .get(id as usize)
            .map_or(1, |s| tag_bytes(s) + s.payload_bytes),
        Kind::Maybe(inner) => {
            1 + kind_size(inner.to_kind(), shapes).max(8)
        }
        Kind::View => 24,
        Kind::Unit | Kind::Other => 0,
    }
}

pub fn tag_bytes(shape: &Shape) -> u32 {
    match shape.variants.len() {
        0 | 1 => 0,
        2..=256 => 1,
        257..=65_536 => 2,
        _ => 4,
    }
}

pub(crate) fn tag_type<'c>(
    context: &'c Context,
    shape: &Shape,
) -> IntType<'c> {
    match tag_bytes(shape) {
        2 => context.i16_type(),
        4 => context.i32_type(),
        _ => context.i8_type(),
    }
}

pub(crate) fn payload_field(shape: &Shape) -> u32 {
    u32::from(tag_bytes(shape) > 0)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Signature {
    pub name: String,
    pub params: Vec<Kind>,
    pub result: Kind,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Refusal {
    Form,
    Output,
    Internal,
    NoBody,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Ungenerated {
    pub name: String,
    pub why: String,
    pub kind: Refusal,
    pub at: Option<(u32, u32, u32)>,
}

pub fn declarations(
    unit: &str,
    signatures: &[Signature],
    shapes: &[Shape],
) -> Result<String, Ungenerated> {
    let context = Context::create();
    let module = context.create_module(unit);
    declare_all(&context, &module, signatures, shapes)?;
    Ok(module.print_to_string().to_string())
}

pub(crate) fn declare_all<'c>(
    context: &'c Context,
    module: &inkwell::module::Module<'c>,
    signatures: &[Signature],
    shapes: &[Shape],
) -> Result<(), Ungenerated> {
    for signature in signatures {
        let mut params: Vec<BasicMetadataTypeEnum> = Vec::new();
        for (at, kind) in signature.params.iter().enumerate() {
            let shown =
                shape_of(context, *kind, shapes).ok_or_else(|| {
                    Ungenerated {
                        name: signature.name.clone(),
                        why: format!(
                            "the type of argument {} is not generated",
                            at + 1
                        ),
                        kind: Refusal::Form,
                        at: None,
                    }
                })?;
            params.push(shown.into());
        }
        let kind = match shape_of(context, signature.result, shapes) {
            Some(shown) => shown.fn_type(&params, false),
            None if signature.result == Kind::Unit => {
                context.void_type().fn_type(&params, false)
            }
            None => {
                return Err(Ungenerated {
                    name: signature.name.clone(),
                    why: "the result type is not generated".into(),
                    kind: Refusal::Form,
                    at: None,
                });
            }
        };
        module.add_function(
            &signature.name,
            kind,
            Some(Linkage::External),
        );
    }
    Ok(())
}

pub(crate) fn shape_of<'c>(
    context: &'c Context,
    kind: Kind,
    shapes: &[Shape],
) -> Option<BasicTypeEnum<'c>> {
    match kind {
        Kind::Int { bits, .. } => NonZeroU32::new(bits)
            .and_then(|bits| context.custom_width_int_type(bits).ok())
            .map(Into::into),
        Kind::Float { bits: 32 } => Some(context.f32_type().into()),
        Kind::Float { .. } => Some(context.f64_type().into()),
        Kind::Decimal => Some(
            context
                .struct_type(
                    &[
                        context.i128_type().into(),
                        context.i8_type().into(),
                        context.i8_type().array_type(3).into(),
                    ],
                    true,
                )
                .into(),
        ),
        Kind::Bool => Some(context.bool_type().into()),
        Kind::Handle | Kind::Text => {
            Some(context.ptr_type(AddressSpace::default()).into())
        }
        Kind::Closure => {
            let ptr = context.ptr_type(AddressSpace::default());
            Some(context.struct_type(&[ptr.into(), ptr.into()], true).into())
        }
        Kind::View => {
            let wide = context.i64_type();
            let ptr = context.ptr_type(AddressSpace::default());
            Some(
                context
                    .struct_type(
                        &[ptr.into(), wide.into(), wide.into()],
                        true,
                    )
                    .into(),
            )
        }
        Kind::Maybe(inner) => {
            let inner_size = kind_size(inner.to_kind(), shapes);
            let slot = context.i8_type().array_type(inner_size.max(8));
            let flag = context.bool_type();
            Some(
                context
                    .struct_type(&[flag.into(), slot.into()], true)
                    .into(),
            )
        }
        Kind::Range => {
            let wide = context.i64_type();
            let flag = context.bool_type();
            Some(
                context
                    .struct_type(
                        &[wide.into(), wide.into(), flag.into()],
                        true,
                    )
                    .into(),
            )
        }
        Kind::Record(id) => {
            let shape = shapes.get(id as usize)?;
            let mut fields = Vec::new();
            for f_k in &shape.fields {
                fields.push(shape_of(context, *f_k, shapes)?);
            }
            Some(context.struct_type(&fields, true).into())
        }
        Kind::Variant(id) => {
            let shape = shapes.get(id as usize)?;
            let mut parts: Vec<BasicTypeEnum> = Vec::new();
            if tag_bytes(shape) > 0 {
                parts.push(tag_type(context, shape).into());
            }
            if shape.payload_bytes > 0 {
                let slot =
                    context.i8_type().array_type(shape.payload_bytes);
                parts.push(slot.into());
            }
            Some(context.struct_type(&parts, true).into())
        }
        Kind::Unit | Kind::Other => None,
    }
}
#[allow(dead_code)]
pub(crate) fn slot_bytes(bits: u32) -> u32 {
    bits.div_ceil(8).max(8)
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct VariantCase {
    pub name: String,
    pub fields: Vec<Kind>,
    pub field_names: Vec<String>,
    pub payload_size: u32,
    pub forms: Vec<Form>,
    pub boxed: Vec<bool>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Form {
    Int { bits: u32, signed: bool },
    Float { bits: u32 },
    Decimal,
    Bool,
    Char,
    Text,
    Range,
    Record(u32),
    Variant(u32),
    Object(u32),
    List(Box<Form>),
    Map(Box<Form>, Box<Form>),
    Cause,
    Resource,
    Addr(String),
    Maybe(Box<Form>),
    View,
    Closure,
    Hidden,
}

impl Form {
    pub fn kind(&self) -> Option<Kind> {
        Some(match self {
            Form::Int { bits, signed } => Kind::Int {
                bits: *bits,
                signed: *signed,
            },
            Form::Float { bits } => Kind::Float { bits: *bits },
            Form::Decimal => Kind::Decimal,
            Form::Bool => Kind::Bool,
            Form::Char => Kind::Int {
                bits: 32,
                signed: false,
            },
            Form::Text => Kind::Text,
            Form::Closure => Kind::Closure,
            Form::Range => Kind::Range,
            Form::View => Kind::View,
            Form::Record(id) => Kind::Record(*id),
            Form::Variant(id) => Kind::Variant(*id),
            Form::Object(_) | Form::List(_) | Form::Map(..) => {
                Kind::Handle
            }
            Form::Cause | Form::Resource | Form::Addr(_) => Kind::Int {
                bits: 64,
                signed: false,
            },
            Form::Maybe(inner) => {
                Kind::Maybe(Inner::from_kind(inner.kind()?)?)
            }
            Form::Hidden => return None,
        })
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Shape {
    pub name: String,
    pub fields: Vec<Kind>,
    pub field_names: Vec<String>,
    pub variants: Vec<VariantCase>,
    pub payload_bytes: u32,
    pub forms: Vec<Form>,
    pub boxed: Vec<bool>,
    pub held: Held,
}

impl Shape {
    pub fn field_index(&self, name: &str) -> Option<usize> {
        self.field_names.iter().position(|n| n == name)
    }

    pub fn variant_index(&self, name: &str) -> Option<usize> {
        self.variants.iter().position(|v| v.name == name)
    }

    pub fn variant_field(
        &self,
        name: &str,
    ) -> Option<(&VariantCase, usize)> {
        if let Some((variant, field)) = name.split_once('.') {
            let v = self.variants.iter().find(|v| v.name == variant)?;
            let idx = v.field_names.iter().position(|n| n == field)?;
            return Some((v, idx));
        }
        self.variants.iter().find_map(|v| {
            v.field_names
                .iter()
                .position(|n| n == name)
                .map(|idx| (v, idx))
        })
    }
}

pub fn offsets(
    shape: &Shape,
    shapes: &[Shape],
) -> Result<Vec<u64>, Ungenerated> {
    let context = Context::create();
    let mut fields = Vec::new();
    for (at, kind) in shape.fields.iter().enumerate() {
        let shown = shape_of(&context, *kind, shapes).ok_or_else(|| {
            Ungenerated {
                name: shape.name.clone(),
                why: format!("field {} does not fit", at + 1),
                kind: Refusal::Form,
                at: None,
            }
        })?;
        fields.push(shown);
    }
    let record = context.struct_type(&fields, true);
    let data = machine_data().ok_or_else(|| Ungenerated {
        name: shape.name.clone(),
        why: "the machine is not named".to_string(),
        kind: Refusal::Form,
        at: None,
    })?;
    let mut out = Vec::new();
    for at in 0..fields.len() {
        let Some(offset) = data.offset_of_element(&record, at as u32)
        else {
            return Err(Ungenerated {
                name: shape.name.clone(),
                why: format!("field {} offset is unknown", at + 1),
                kind: Refusal::Form,
                at: None,
            });
        };
        out.push(offset);
    }
    Ok(out)
}

fn machine_data() -> Option<TargetData> {
    Target::initialize_x86(&InitializationConfig::default());
    let triple = TargetMachine::get_default_triple();
    let target = Target::from_triple(&triple).ok()?;
    let machine = target.create_target_machine(
        &triple,
        "generic",
        "",
        OptimizationLevel::Default,
        RelocMode::Default,
        CodeModel::Default,
    )?;
    Some(machine.get_target_data())
}

#[derive(Debug, Clone, PartialEq)]
pub enum ConstLit {
    Int(i128),
    Float(f64),
    Decimal(i128, u32),
    Bool(bool),
    Char(char),
    Text(String),
    Record(u32, Vec<ConstLit>),
    Variant(u32, u32, Vec<ConstLit>),
    Empty,
    Some(Box<ConstLit>),
    NewList,
    NewMap,
    Call(String),
}

mod sites;

pub use sites::{FileText, Planned, Site, Sites};

pub const RUNTIME: [&str; 17] = [
    "lang_alloc",
    "lang_free",
    "lang_trap",
    "lang_trap_because",
    "lang_write_int",
    "lang_write_text",
    "lang_float_text",
    "lang_read_line",
    "lang_utf8_char_at",
    "lang_utf8_from_bytes",
    "lang_parse_f64",
    "lang_read_byte",
    "lang_read_char",
    "lang_write_err",
    "lang_cell_open",
    "lang_cell_get",
    "lang_cell_close",
];

pub use body::CALL_DEPTH;
