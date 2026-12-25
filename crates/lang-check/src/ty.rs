use lang_tree::{TypeExpr, TypeExprKind};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IntWidth {
    pub bits: u32,
    pub signed: bool,
}

impl IntWidth {
    pub fn signed(bits: u32) -> IntWidth {
        IntWidth { bits, signed: true }
    }

    pub fn unsigned(bits: u32) -> IntWidth {
        IntWidth {
            bits,
            signed: false,
        }
    }

    pub fn min(self) -> i128 {
        if !self.signed {
            return 0;
        }
        if self.bits == 128 {
            i128::MIN
        } else {
            -(1i128 << (self.bits - 1))
        }
    }

    pub fn max(self) -> i128 {
        if self.bits == 128 {
            return i128::MAX;
        }
        if self.signed {
            (1i128 << (self.bits - 1)) - 1
        } else {
            (1i128 << self.bits) - 1
        }
    }

    pub fn holds(self, value: i128) -> bool {
        self.min() <= value && value <= self.max()
    }

    pub fn name(self) -> String {
        format!("{}{}", if self.signed { "i" } else { "u" }, self.bits)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Ty {
    Bool,
    Int(IntWidth),
    Float(u32),
    Decimal,
    Char,
    Str,
    Range(IntWidth),
    Optional(Box<Ty>),
    Enum(String),
    Cause,
    List(Box<Ty>),
    Var(String),
    Map(Box<Ty>, Box<Ty>),
    Resource,
    Arena,
    Cell(String),
    Addr(String),
    Span(Box<Ty>),
    MutSpan(Box<Ty>),
    Ref(Box<Ty>),
    MutRef(Box<Ty>),
    Ptr(Box<Ty>),
    MutPtr(Box<Ty>),
    Data(String, Vec<Ty>),
    Fn(FnType),
    Unit,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FnType {
    pub params: Vec<Ty>,
    pub result: Option<Box<Ty>>,
    spec: crate::contracts::ContractSpec,
}

impl FnType {
    pub(crate) fn new(
        params: Vec<Ty>,
        result: Option<Box<Ty>>,
        spec: crate::contracts::ContractSpec,
    ) -> Self {
        Self { params, result, spec }
    }

    pub fn has(&self, word: &str) -> bool {
        self.spec.has(word)
    }

    pub(crate) fn permits(&self, effect: &str) -> bool {
        self.spec.permits(effect)
    }

    pub(crate) fn accepts(&self, actual: &Self) -> bool {
        self.params == actual.params
            && self.result == actual.result
            && self.spec.accepts(&actual.spec)
    }

    pub(crate) fn trace(
        &self,
    ) -> Option<&crate::contracts::EffectSet> {
        self.spec.trace.as_ref()
    }

    pub(crate) fn trace_vars(
        &self,
    ) -> impl Iterator<Item = crate::EffectParamId> + '_ {
        self.spec
            .trace
            .iter()
            .flat_map(|trace| trace.vars.iter().copied())
    }

    pub(crate) fn has_trace_vars(&self) -> bool {
        self.spec
            .trace
            .as_ref()
            .is_some_and(|trace| !trace.vars.is_empty())
    }

    pub(crate) fn boundary(&self) -> crate::contracts::EffectSet {
        self.spec.boundary()
    }

    pub(crate) fn forbids(&self, effect: &str) -> bool {
        self.spec.forbids(effect)
    }

    pub(crate) fn common_type(&self, other: &Self) -> Option<Self> {
        if self.params != other.params || self.result != other.result {
            return None;
        }
        Some(Self {
            params: self.params.clone(),
            result: self.result.clone(),
            spec: self.spec.common(&other.spec),
        })
    }

    pub(crate) fn substitute(
        &self,
        map: impl Fn(&Ty) -> Ty,
        effects: &crate::contracts::EffectSubst,
    ) -> Self {
        Self {
            params: self.params.iter().map(&map).collect(),
            result: self.result.as_deref().map(|ty| Box::new(map(ty))),
            spec: self.spec.substituted(effects),
        }
    }

    fn name(&self) -> String {
        let params: Vec<_> = self.params.iter().map(Ty::name).collect();
        let result = match self.result.as_deref() {
            Some(ty @ Ty::Fn(_)) => format!("({})", ty.name()),
            Some(ty) => ty.name(),
            None => "()".to_string(),
        };
        let mut name = format!("({}) as {result}", params.join(", "));
        let words = self.spec.words();
        if !words.is_empty() {
            name.push_str(&format!(" ({})", words.join(", ")));
        }
        name
    }

    fn key(&self) -> String {
        let params: Vec<_> = self.params.iter().map(Ty::key).collect();
        let result = match self.result.as_deref() {
            Some(ty) => format!("({})", ty.key()),
            None => "()".to_string(),
        };
        format!(
            "({}) as {result} {{{}}}",
            params.join(", "),
            self.spec.key()
        )
    }
}

impl Ty {
    pub fn from_builtin(ty: &TypeExpr) -> Option<Ty> {
        match &ty.kind {
            TypeExprKind::Named { name, args, .. } if args.is_empty() => {
                Self::from_name(name)
            }
            TypeExprKind::Optional(inner) => {
                Some(Self::Optional(Box::new(Self::from_builtin(inner)?)))
            }
            TypeExprKind::Ptr { mutable, inner } => {
                let inner = Box::new(Self::from_builtin(inner)?);
                Some(if *mutable {
                    Self::MutPtr(inner)
                } else {
                    Self::Ptr(inner)
                })
            }
            TypeExprKind::Group(inner) => Self::from_builtin(inner),
            _ => None,
        }
    }

    pub fn from_name(name: &str) -> Option<Ty> {
        Some(match name {
            "bool" => Ty::Bool,
            "char" => Ty::Char,
            "string" => Ty::Str,
            "decimal" => Ty::Decimal,
            "f32" => Ty::Float(32),
            "f64" | "float" => Ty::Float(64),
            "int" => Ty::Int(IntWidth::signed(64)),
            "uint" => Ty::Int(IntWidth::unsigned(64)),
            "byte" => Ty::Int(IntWidth::unsigned(8)),
            _ => {
                let (signed, digits) = match name.strip_prefix('i') {
                    Some(rest) => (true, rest),
                    None => match name.strip_prefix('u') {
                        Some(rest) => (false, rest),
                        None => return None,
                    },
                };
                let bits: u32 = digits.parse().ok()?;
                if !matches!(bits, 8 | 16 | 32 | 64 | 128) {
                    return None;
                }
                if bits == 128 && !signed {
                    return None;
                }
                Ty::Int(IntWidth { bits, signed })
            }
        })
    }

    pub fn behind(&self) -> &Ty {
        match self {
            Ty::Ref(t) | Ty::MutRef(t) => t,
            other => other,
        }
    }

    pub(crate) fn machine(&self) -> Ty {
        match self {
            Ty::Fn(sig) => {
                let words = std::iter::once("no_capture")
                    .filter(|_| sig.has("no_capture"));
                Ty::Fn(FnType::new(
                    sig.params.iter().map(Ty::machine).collect(),
                    sig.result
                        .as_deref()
                        .map(|ty| Box::new(ty.machine())),
                    crate::contracts::ContractSpec::from_words(words),
                ))
            }
            Ty::Optional(t) => Ty::Optional(Box::new(t.machine())),
            Ty::List(t) => Ty::List(Box::new(t.machine())),
            Ty::Span(t) => Ty::Span(Box::new(t.machine())),
            Ty::MutSpan(t) => Ty::MutSpan(Box::new(t.machine())),
            Ty::Ref(t) => Ty::Ref(Box::new(t.machine())),
            Ty::MutRef(t) => Ty::MutRef(Box::new(t.machine())),
            Ty::Ptr(t) => Ty::Ptr(Box::new(t.machine())),
            Ty::MutPtr(t) => Ty::MutPtr(Box::new(t.machine())),
            Ty::Map(k, v) => {
                Ty::Map(Box::new(k.machine()), Box::new(v.machine()))
            }
            Ty::Data(name, args) => Ty::Data(
                name.clone(),
                args.iter().map(Ty::machine).collect(),
            ),
            other => other.clone(),
        }
    }

    pub(crate) fn mentions_var(&self, name: Option<&str>) -> bool {
        match self {
            Ty::Var(v) => name.is_none_or(|want| v == want),
            Ty::Optional(t)
            | Ty::List(t)
            | Ty::Span(t)
            | Ty::MutSpan(t)
            | Ty::Ref(t)
            | Ty::MutRef(t)
            | Ty::Ptr(t)
            | Ty::MutPtr(t) => t.mentions_var(name),
            Ty::Map(k, v) => k.mentions_var(name) || v.mentions_var(name),
            Ty::Data(_, args) => {
                args.iter().any(|a| a.mentions_var(name))
            }
            Ty::Fn(sig) => {
                sig.params.iter().any(|p| p.mentions_var(name))
                    || sig
                        .result
                        .as_deref()
                        .is_some_and(|r| r.mentions_var(name))
            }
            _ => false,
        }
    }

    pub fn name(&self) -> String {
        match self {
            Ty::Bool => "bool".to_string(),
            Ty::Int(w) => w.name(),
            Ty::Float(b) => format!("f{b}"),
            Ty::Decimal => "decimal".to_string(),
            Ty::Char => "char".to_string(),
            Ty::Str => "string".to_string(),
            Ty::Range(w) => format!("Range<{}>", w.name()),
            Ty::Optional(t)
                if matches!(
                    **t,
                    Ty::Optional(_) | Ty::Ptr(_) | Ty::MutPtr(_) | Ty::Fn(_)
                ) =>
            {
                format!("~({})", t.name())
            }
            Ty::Optional(t) => format!("~{}", t.name()),
            Ty::Enum(name) => name.clone(),
            Ty::Cause => "Cause".to_string(),
            Ty::Data(name, args) if args.is_empty() => name.clone(),
            Ty::Data(name, args) => {
                let shown: Vec<String> =
                    args.iter().map(|t| t.name()).collect();
                format!("{name}<{}>", shown.join(", "))
            }
            Ty::List(t) => format!("List<{}>", t.name()),
            Ty::Var(name) => name.clone(),
            Ty::Resource => "Resource".to_string(),
            Ty::Arena => "Arena".to_string(),
            Ty::Cell(name) => format!("Cell<{name}>"),
            Ty::Addr(name) => format!("Addr<{name}>"),
            Ty::Span(t) => format!("Span<{}>", t.name()),
            Ty::MutSpan(t) => format!("MutSpan<{}>", t.name()),
            Ty::Ref(t) => format!("Ref<{}>", t.name()),
            Ty::MutRef(t) => format!("MutRef<{}>", t.name()),
            Ty::Ptr(t) => format!("*{}", t.name()),
            Ty::MutPtr(t) => format!("*mut {}", t.name()),
            Ty::Map(k, v) => {
                format!("Map<{}, {}>", k.name(), v.name())
            }
            Ty::Fn(signature) => signature.name(),
            Ty::Unit => "unit".to_string(),
        }
    }

    pub(crate) fn key(&self) -> String {
        match self {
            Ty::Optional(t) => format!("~({})", t.key()),
            Ty::Data(name, args) if args.is_empty() => name.clone(),
            Ty::Data(name, args) => {
                let shown: Vec<String> =
                    args.iter().map(Ty::key).collect();
                format!("{name}<{}>", shown.join(", "))
            }
            Ty::List(t) => format!("List<{}>", t.key()),
            Ty::Span(t) => format!("Span<{}>", t.key()),
            Ty::MutSpan(t) => format!("MutSpan<{}>", t.key()),
            Ty::Ref(t) => format!("Ref<{}>", t.key()),
            Ty::MutRef(t) => format!("MutRef<{}>", t.key()),
            Ty::Ptr(t) => format!("*({})", t.key()),
            Ty::MutPtr(t) => format!("*mut ({})", t.key()),
            Ty::Map(k, v) => {
                format!("Map<{}, {}>", k.key(), v.key())
            }
            Ty::Fn(signature) => signature.key(),
            other => other.name(),
        }
    }

    pub fn is_number(&self) -> bool {
        matches!(self, Ty::Int(_) | Ty::Float(_) | Ty::Decimal)
    }

    pub fn is_ordered(&self) -> bool {
        matches!(
            self,
            Ty::Int(_)
                | Ty::Float(_)
                | Ty::Decimal
                | Ty::Char
                | Ty::Str
        )
    }

    pub fn is_signed_number(&self) -> bool {
        match self {
            Ty::Int(w) => w.signed,
            Ty::Float(_) | Ty::Decimal => true,
            _ => false,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn aliases_are_the_same_types() {
        assert_eq!(Ty::from_name("int"), Ty::from_name("i64"));
        assert_eq!(Ty::from_name("uint"), Ty::from_name("u64"));
        assert_eq!(Ty::from_name("byte"), Ty::from_name("u8"));
        assert_eq!(Ty::from_name("float"), Ty::from_name("f64"));
    }

    #[test]
    fn unknown_widths_are_rejected() {
        assert_eq!(Ty::from_name("i7"), None);
        assert_eq!(Ty::from_name("u256"), None);
        assert_eq!(Ty::from_name("zzz"), None);
    }

    #[test]
    fn bounds_are_what_they_should_be() {
        let i8 = IntWidth::signed(8);
        assert_eq!((i8.min(), i8.max()), (-128, 127));
        let u8 = IntWidth::unsigned(8);
        assert_eq!((u8.min(), u8.max()), (0, 255));
        assert!(i8.holds(127) && !i8.holds(128));
        assert!(u8.holds(255) && !u8.holds(-1));
    }
}
