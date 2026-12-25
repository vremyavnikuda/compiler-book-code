use std::collections::HashSet;

use lang_check::{IntWidth, Layout, Ty};
use lang_codegen::{
    Form, Held, Kind, Shape, Signature, Ungenerated,
};
use lang_tree::Program;

pub fn module_text(
    unit: &str,
    program: &Program,
) -> Result<String, Ungenerated> {
    let (signatures, shapes) = shapes_and_signatures(program);
    lang_codegen::declarations(unit, &signatures, &shapes)
}

pub(crate) fn shapes_and_signatures(
    program: &Program,
) -> (Vec<Signature>, Vec<Shape>) {
    let layout = Layout::new(program);
    let mut ctx = ShapesContext::new(&layout, program);
    for decl in &program.types {
        let ty = Ty::Data(decl.name.clone(), Vec::new());
        ctx.kind_of(&ty);
    }
    for decl in &program.enums {
        let ty = Ty::Enum(decl.name.clone());
        ctx.kind_of(&ty);
    }
    let mut signatures: Vec<Signature> =
        lang_check::signatures(program)
            .into_iter()
            .map(|(name, params, result)| Signature {
                name,
                params: params
                    .iter()
                    .map(|ty| ctx.kind_of(ty))
                    .collect(),
                result: match &result {
                    Some(ty) => ctx.kind_of(ty),
                    None => Kind::Unit,
                },
            })
            .collect();
    for t in &program.types {
        if let Some((params, res)) =
            layout.constructor_types(&t.name)
        {
            signatures.push(Signature {
                name: t.name.clone(),
                params: params
                    .iter()
                    .map(|ty| ctx.kind_of(ty))
                    .collect(),
                result: ctx.kind_of(&res),
            });
        }
        for m in &t.methods {
            if let Some((params, res)) =
                layout.method_types(&t.name, &m.name)
            {
                signatures.push(Signature {
                    name: format!("{}.{}", t.name, m.name),
                    params: params
                        .iter()
                        .map(|ty| ctx.kind_of(ty))
                        .collect(),
                    result: match &res {
                        Some(ty) => ctx.kind_of(ty),
                        None => Kind::Unit,
                    },
                });
            }
        }
    }
    (signatures, ctx.shapes)
}

pub(crate) struct ShapesContext<'a> {
    pub(crate) layout: &'a Layout,
    pub(crate) program: &'a Program,
    pub(crate) shapes: Vec<Shape>,
    pub(crate) cache: Vec<(Ty, u32)>,
    building: Vec<u32>,
    endless: Vec<u32>,
    has_boxed: HashSet<u32>,
}

impl<'a> ShapesContext<'a> {
    pub fn new(layout: &'a Layout, program: &'a Program) -> Self {
        Self {
            layout,
            program,
            shapes: Vec::new(),
            cache: Vec::new(),
            building: Vec::new(),
            endless: Vec::new(),
            has_boxed: HashSet::new(),
        }
    }

    fn known(&mut self, id: u32, handle: bool, variant: bool) -> Kind {
        if handle {
            return Kind::Handle;
        }
        if let Some(from) = self.building.iter().position(|b| *b == id)
        {
            let ring = &self.building[from..];
            let broken =
                ring.iter().any(|r| self.has_boxed.contains(r));
            if !broken {
                for ring in self.building[from..].to_vec() {
                    if !self.endless.contains(&ring) {
                        self.endless.push(ring);
                    }
                }
            }
        }
        if self.endless.contains(&id) {
            Kind::Other
        } else if variant {
            Kind::Variant(id)
        } else {
            Kind::Record(id)
        }
    }

    pub(crate) fn shape_id(&self, ty: &Ty) -> Option<u32> {
        self.cache.iter().find(|(t, _)| t == ty).map(|(_, id)| *id)
    }

    fn in_heap(&self, f_ty: &Ty, owner: &Ty) -> bool {
        self.layout.is_boxed_field(owner, f_ty)
    }

    fn boxed_held(&self, f: &Ty, owner: Option<u32>) -> Held {
        let inner_id = match f {
            Ty::Optional(inner) => self.shape_id(inner),
            _ => None,
        };
        Held::Boxed(inner_id.or(owner).unwrap_or(0))
    }

    fn inner_form_of(
        &mut self,
        inner: &Ty,
        fallback: u32,
    ) -> Form {
        match self.shape_id(inner) {
            Some(iid) => match inner {
                Ty::Data(..) => Form::Record(iid),
                _ => Form::Variant(iid),
            },
            None => match self.form_of(inner) {
                f @ (Form::Record(_) | Form::Variant(_)) => f,
                _ => Form::Variant(fallback),
            },
        }
    }

    pub fn form_of(&mut self, ty: &Ty) -> Form {
        match ty {
            Ty::Bool => Form::Bool,
            Ty::Char => Form::Char,
            Ty::Int(IntWidth { bits, signed }) => Form::Int {
                bits: *bits,
                signed: *signed,
            },
            Ty::Str => Form::Text,
            Ty::Fn(_) => Form::Closure,
            Ty::Range(_) => Form::Range,
            Ty::Cause => Form::Cause,
            Ty::Resource => Form::Resource,
            Ty::Addr(name) => Form::Addr(name.clone()),
            Ty::Float(bits) => Form::Float { bits: *bits },
            Ty::Decimal => Form::Decimal,
            Ty::Ref(inner) => self.form_of(inner),
            Ty::MutRef(inner) => match self.form_of(inner) {
                Form::Record(id) => Form::Object(id),
                f @ (Form::Object(_)
                | Form::List(_)
                | Form::Map(..)) => f,
                _ => Form::Hidden,
            },
            Ty::List(item) => Form::List(Box::new(self.form_of(item))),
            Ty::Optional(inner) => {
                Form::Maybe(Box::new(self.form_of(inner)))
            }
            Ty::Map(k, v) => Form::Map(
                Box::new(self.form_of(k)),
                Box::new(self.form_of(v)),
            ),
            Ty::Span(_) | Ty::MutSpan(_) => Form::View,
            Ty::Data(..) | Ty::Enum(_) => {
                let kind = self.kind_of(ty);
                match (kind, self.shape_id(ty)) {
                    (Kind::Record(id), _) => Form::Record(id),
                    (Kind::Variant(id), _) => Form::Variant(id),
                    (Kind::Handle, Some(id)) => Form::Object(id),
                    _ => Form::Hidden,
                }
            }
            _ => Form::Hidden,
        }
    }

    pub fn held_of(&mut self, ty: &Ty) -> Held {
        self.held_in(ty, &mut Vec::new())
    }

    fn held_in(&mut self, ty: &Ty, inside: &mut Vec<u32>) -> Held {
        match ty {
            Ty::Str => Held::Text,
            Ty::Fn(sig) => {
                if sig.has("no_capture") { Held::Flat } else { Held::Closure }
            }
            Ty::List(item) => Held::List(
                self.kind_of(item),
                Box::new(self.held_in(item, inside)),
            ),
            Ty::Map(k, v) => {
                let key = self.kind_of(k);
                let value = self.kind_of(v);
                let k_held = self.held_in(k, inside);
                let v_held = self.held_in(v, inside);
                Held::Map(
                    key,
                    value,
                    Box::new(k_held),
                    Box::new(v_held),
                )
            }
            Ty::Optional(item) => match self.held_in(item, inside) {
                Held::Flat => Held::Flat,
                h => Held::Maybe(Box::new(h)),
            },
            Ty::Data(..) | Ty::Enum(_) => {
                let kind = self.kind_of(ty);
                let Some(id) = self.shape_id(ty) else {
                    return Held::Flat;
                };
                if inside.contains(&id) {
                    return if kind == Kind::Handle {
                        Held::Again(id)
                    } else {
                        Held::Flat
                    };
                }
                inside.push(id);
                let held = match kind {
                    Kind::Handle => {
                        Held::Object(id, self.fields_held(ty, inside))
                    }
                    Kind::Record(_) => {
                        let fields = self.fields_held(ty, inside);
                        if fields.iter().all(|h| *h == Held::Flat) {
                            Held::Flat
                        } else {
                            Held::Record(id, fields)
                        }
                    }
                    Kind::Variant(_) => {
                        let cases = self.cases_held(ty, inside);
                        let flat = cases
                            .iter()
                            .flatten()
                            .all(|h| *h == Held::Flat);
                        if flat {
                            Held::Flat
                        } else {
                            Held::Variant(id, cases)
                        }
                    }
                    _ => Held::Flat,
                };
                inside.pop();
                held
            }
            _ => Held::Flat,
        }
    }

    pub fn closed(&mut self, held: &Held) -> Held {
        self.closed_in(held, &mut Vec::new())
    }

    fn closed_in(
        &mut self,
        held: &Held,
        inside: &mut Vec<u32>,
    ) -> Held {
        let each =
            |this: &mut Self, h: &Held, inside: &mut Vec<u32>| {
                this.closed_in(h, inside)
            };
        match held {
            Held::Again(id) if !inside.contains(id) => {
                let Some(ty) = self
                    .cache
                    .iter()
                    .find(|(_, i)| i == id)
                    .map(|(t, _)| t.clone())
                else {
                    return Held::Flat;
                };
                self.held_in(&ty, inside)
            }
            Held::Object(id, fields) => {
                inside.push(*id);
                let fields = fields
                    .iter()
                    .map(|f| each(self, f, inside))
                    .collect();
                inside.pop();
                Held::Object(*id, fields)
            }
            Held::Record(id, fields) => Held::Record(
                *id,
                fields.iter().map(|f| each(self, f, inside)).collect(),
            ),
            Held::Variant(id, cases) => Held::Variant(
                *id,
                cases
                    .iter()
                    .map(|c| {
                        c.iter()
                            .map(|f| each(self, f, inside))
                            .collect()
                    })
                    .collect(),
            ),
            Held::List(kind, item) => {
                Held::List(*kind, Box::new(each(self, item, inside)))
            }
            Held::Maybe(item) => {
                Held::Maybe(Box::new(each(self, item, inside)))
            }
            Held::Map(k, v, kh, vh) => Held::Map(
                *k,
                *v,
                Box::new(each(self, kh, inside)),
                Box::new(each(self, vh, inside)),
            ),
            other => other.clone(),
        }
    }

    fn fields_held(
        &mut self,
        ty: &Ty,
        inside: &mut Vec<u32>,
    ) -> Vec<Held> {
        let fields = self.layout.field_types(ty).unwrap_or_default();
        let id = self.shape_id(ty);
        let boxed = id
            .and_then(|id| self.shapes.get(id as usize))
            .map(|s| s.boxed.clone())
            .unwrap_or_default();
        let mut helds = Vec::new();
        for (at, (_, f)) in fields.iter().enumerate() {
            helds.push(match boxed.get(at) == Some(&true) {
                true => self.boxed_held(f, id),
                false => self.held_in(f, inside),
            });
        }
        helds
    }

    fn cases_held(
        &mut self,
        ty: &Ty,
        inside: &mut Vec<u32>,
    ) -> Vec<Vec<Held>> {
        let Ty::Enum(name) = ty else {
            return Vec::new();
        };
        let Some(decl) =
            self.program.enums.iter().find(|e| &e.name == name)
        else {
            return Vec::new();
        };
        let id = self.shape_id(ty);
        let mut cases = Vec::new();
        for (no, var) in decl.variants.iter().enumerate() {
            let fields = self
                .layout
                .variant_types(name, &var.name)
                .unwrap_or_default();
            let boxed = id
                .and_then(|id| self.shapes.get(id as usize))
                .and_then(|s| s.variants.get(no))
                .map(|c| c.boxed.clone())
                .unwrap_or_default();
            let mut helds = Vec::new();
            for (at, (_, f)) in fields.iter().enumerate() {
                helds.push(match boxed.get(at) == Some(&true) {
                    true => self.boxed_held(f, id),
                    false => self.held_in(f, inside),
                });
            }
            cases.push(helds);
        }
        cases
    }

    pub fn kind_of(&mut self, ty: &Ty) -> Kind {
        match ty {
            Ty::Bool => Kind::Bool,
            Ty::Cause => Kind::Int {
                bits: 64,
                signed: false,
            },
            Ty::Char => Kind::Int {
                bits: 32,
                signed: false,
            },
            Ty::Int(IntWidth { bits, signed }) => Kind::Int {
                bits: *bits,
                signed: *signed,
            },
            Ty::Range(_) => Kind::Range,
            Ty::Ref(inner) => self.kind_of(inner),
            Ty::MutRef(inner) | Ty::Ptr(inner) | Ty::MutPtr(inner) => {
                match self.kind_of(inner) {
                    Kind::Other => Kind::Other,
                    _ => Kind::Handle,
                }
            }
            Ty::Unit => Kind::Unit,
            Ty::Optional(inner) => {
                let inner_k = self.kind_of(inner);
                match lang_codegen::Inner::from_kind(inner_k) {
                    Some(inner) => Kind::Maybe(inner),
                    None => Kind::Other,
                }
            }
            Ty::Str => Kind::Text,
            Ty::Fn(_) => Kind::Closure,
            Ty::Enum(name) => {
                if let Some(id) = self.shape_id(ty) {
                    return self.known(id, false, true);
                }
                let id = self.shapes.len() as u32;
                self.cache.push((ty.clone(), id));
                self.building.push(id);
                self.shapes.push(Shape {
                    name: name.clone(),
                    fields: Vec::new(),
                    field_names: Vec::new(),
                    variants: Vec::new(),
                    payload_bytes: 0,
                    forms: Vec::new(),
                    boxed: Vec::new(),
                    held: Held::Flat,
                });
                let mut variants = Vec::new();
                let mut max_payload = 0;
                if let Some(decl) = self
                    .program
                    .enums
                    .iter()
                    .find(|e| &e.name == name)
                {
                    for var in &decl.variants {
                        let mut v_fields = Vec::new();
                        let mut v_field_names = Vec::new();
                        let mut v_forms = Vec::new();
                        let mut v_boxed = Vec::new();
                        let mut v_size = 0;
                        if let Some(fields) = self
                            .layout
                            .variant_types(name, &var.name)
                        {
                            for (f_name, f_ty) in fields {
                                let own = self.in_heap(&f_ty, ty);
                                if own {
                                    self.has_boxed.insert(id);
                                }
                                let fk = match own {
                                    true => Kind::Handle,
                                    false => self.kind_of(&f_ty),
                                };
                                let sz = lang_codegen::kind_size(
                                    fk,
                                    &self.shapes,
                                );
                                v_size += sz;
                                if v_size > max_payload {
                                    max_payload = v_size;
                                    self.shapes[id as usize]
                                        .payload_bytes = max_payload;
                                }
                                v_fields.push(fk);
                                v_field_names.push(f_name);
                                v_boxed.push(own);
                                let inner_form = match (&f_ty, own) {
                                    (Ty::Optional(inner), true) => {
                                        self.inner_form_of(inner, id)
                                    }
                                    _ => Form::Variant(id),
                                };
                                v_forms.push(match own {
                                    true => Form::Maybe(Box::new(
                                        inner_form,
                                    )),
                                    false => self.form_of(&f_ty),
                                });
                            }
                        }
                        if v_size > max_payload {
                            max_payload = v_size;
                        }
                        variants.push(lang_codegen::VariantCase {
                            name: var.name.clone(),
                            fields: v_fields,
                            field_names: v_field_names,
                            payload_size: v_size,
                            forms: v_forms,
                            boxed: v_boxed,
                        });
                    }
                }
                self.shapes[id as usize] = Shape {
                    name: name.clone(),
                    fields: Vec::new(),
                    field_names: Vec::new(),
                    variants,
                    payload_bytes: max_payload,
                    forms: Vec::new(),
                    boxed: Vec::new(),
                    held: Held::Flat,
                };
                self.building.pop();
                self.known(id, false, true)
            }
            Ty::Data(name, args) => {
                if let Some(id) = self.shape_id(ty) {
                    let handle = self.layout.handle(ty);
                    return self.known(id, handle, false);
                }
                let name = match args.is_empty() {
                    true => name.clone(),
                    false => ty.name(),
                };
                let id = self.shapes.len() as u32;
                self.cache.push((ty.clone(), id));
                self.building.push(id);
                self.shapes.push(Shape {
                    name: name.clone(),
                    fields: Vec::new(),
                    field_names: Vec::new(),
                    variants: Vec::new(),
                    payload_bytes: 0,
                    forms: Vec::new(),
                    boxed: Vec::new(),
                    held: Held::Flat,
                });
                let handle = self.layout.handle(ty);
                let mut fields = Vec::new();
                let mut field_names = Vec::new();
                let mut forms = Vec::new();
                let mut boxed = Vec::new();
                if let Some(decls) = self.layout.field_types(ty) {
                    for (f_name, f_ty) in decls {
                        let own = self.in_heap(&f_ty, ty);
                        if own {
                            self.has_boxed.insert(id);
                        }
                        let fk = match own {
                            true => Kind::Handle,
                            false => self.kind_of(&f_ty),
                        };
                        fields.push(fk);
                        field_names.push(f_name);
                        boxed.push(own);
                        forms.push(match (&f_ty, own) {
                            (Ty::Optional(inner), true) => {
                                let f = self.inner_form_of(inner, id);
                                Form::Maybe(Box::new(f))
                            }
                            _ => self.form_of(&f_ty),
                        });
                    }
                }
                self.shapes[id as usize] = Shape {
                    name: name.clone(),
                    fields,
                    field_names,
                    variants: Vec::new(),
                    payload_bytes: 0,
                    forms,
                    boxed,
                    held: Held::Flat,
                };
                self.building.pop();
                self.known(id, handle, false)
            }
            Ty::Float(bits) => Kind::Float { bits: *bits },
            Ty::Decimal => Kind::Decimal,
            Ty::Arena => Kind::Handle,
            Ty::Span(_) | Ty::MutSpan(_) => Kind::View,
            Ty::Resource | Ty::Cell(_) | Ty::Addr(_) => Kind::Int {
                bits: 64,
                signed: false,
            },
            _ if self.layout.handle(ty) => Kind::Handle,
            _ => Kind::Other,
        }
    }

    pub fn finish(mut self) -> Vec<Shape> {
        let mut at = 0;
        while at < self.cache.len() {
            let (ty, id) = self.cache[at].clone();
            let held = self.held_of(&ty);
            self.shapes[id as usize].held = held;
            at += 1;
        }
        self.shapes
    }
}
