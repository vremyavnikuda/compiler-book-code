use std::collections::HashMap;

use lang_trap::Reason;

use crate::{Builtin, IntWidth, Ty};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ArgMode {
    Read,
    Give,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PrimAlloc {
    String,
}

pub struct StdPrimitive {
    pub name: &'static str,
    pub public_hint: &'static str,
    pub params: fn() -> Builtin,
    pub arg_modes: &'static [ArgMode],
    pub result: fn() -> Ty,
    pub reasons: &'static [Reason],
    pub io: bool,
    pub nondet: bool,
    pub alloc: Option<PrimAlloc>,
}

fn int() -> Ty {
    Ty::Int(IntWidth::signed(64))
}

fn byte() -> Ty {
    Ty::Int(IntWidth::unsigned(8))
}

fn optional(ty: Ty) -> Ty {
    Ty::Optional(Box::new(ty))
}

fn text_ref() -> Ty {
    Ty::Ref(Box::new(Ty::Str))
}

fn read_line_params() -> Builtin {
    vec![Some(Ty::Resource)]
}

fn read_line_result() -> Ty {
    optional(optional(Ty::Str))
}

fn one_text() -> Builtin {
    vec![Some(text_ref())]
}

fn text_and_at() -> Builtin {
    vec![Some(text_ref()), Some(int())]
}

fn byte_len_result() -> Ty {
    int()
}

fn byte_at_result() -> Ty {
    optional(byte())
}

fn char_at_result() -> Ty {
    optional(Ty::Char)
}

fn bytes() -> Builtin {
    vec![Some(Ty::List(Box::new(byte())))]
}

fn from_bytes_result() -> Ty {
    optional(Ty::Str)
}

fn two_floats() -> Builtin {
    vec![Some(Ty::Float(64)), Some(Ty::Float(64))]
}

fn float() -> Ty {
    Ty::Float(64)
}

fn one_float() -> Builtin {
    vec![Some(Ty::Float(64))]
}

fn parse_f64_result() -> Ty {
    optional(Ty::Float(64))
}

fn no_params() -> Builtin {
    Vec::new()
}

fn byte_result() -> Ty {
    optional(byte())
}

fn stale_handle_result() -> Ty {
    optional(Ty::Bool)
}

fn char_result() -> Ty {
    optional(optional(Ty::Char))
}

fn unit_result() -> Ty {
    Ty::Unit
}

fn unsigned64() -> Ty {
    Ty::Int(IntWidth::unsigned(64))
}

fn one_resource() -> Builtin {
    vec![Some(Ty::Resource)]
}

static STD_PRIMITIVES: [StdPrimitive; 15] = [
    StdPrimitive {
        name: "read_line",
        public_hint: "std::io::line(...)",
        params: read_line_params,
        arg_modes: &[ArgMode::Read],
        result: read_line_result,
        reasons: &[
            Reason::EndOfInput,
            Reason::LineTooLong,
            Reason::NotUtf8,
        ],
        io: true,
        alloc: Some(PrimAlloc::String),
        nondet: false,
    },
    StdPrimitive {
        name: "utf8_byte_len",
        public_hint: "std::text::byte_len(...)",
        params: one_text,
        arg_modes: &[ArgMode::Read],
        result: byte_len_result,
        reasons: &[],
        io: false,
        alloc: None,
        nondet: false,
    },
    StdPrimitive {
        name: "utf8_byte_at",
        public_hint: "std::text::byte_at(...)",
        params: text_and_at,
        arg_modes: &[ArgMode::Read, ArgMode::Read],
        result: byte_at_result,
        reasons: &[Reason::IndexOutOfBounds],
        io: false,
        alloc: None,
        nondet: false,
    },
    StdPrimitive {
        name: "utf8_char_at",
        public_hint: "std::text::char_at(...)",
        params: text_and_at,
        arg_modes: &[ArgMode::Read, ArgMode::Read],
        result: char_at_result,
        reasons: &[Reason::IndexOutOfBounds],
        io: false,
        alloc: None,
        nondet: false,
    },
    StdPrimitive {
        name: "utf8_from_bytes",
        public_hint: "std::text::from_bytes(...)",
        params: bytes,
        arg_modes: &[ArgMode::Give],
        result: from_bytes_result,
        reasons: &[Reason::NotUtf8],
        io: false,
        alloc: Some(PrimAlloc::String),
        nondet: false,
    },
    StdPrimitive {
        name: "ieee_div_f64",
        public_hint: "std::math::div_f64(...)",
        params: two_floats,
        arg_modes: &[ArgMode::Read, ArgMode::Read],
        result: float,
        reasons: &[],
        io: false,
        alloc: None,
        nondet: false,
    },
    StdPrimitive {
        name: "ieee_sqrt_f64",
        public_hint: "std::math::sqrt_f64(...)",
        params: one_float,
        arg_modes: &[ArgMode::Read],
        result: float,
        reasons: &[],
        io: false,
        alloc: None,
        nondet: false,
    },
    StdPrimitive {
        name: "parse_f64",
        public_hint: "std::parse::float(...)",
        params: one_text,
        arg_modes: &[ArgMode::Read],
        result: parse_f64_result,
        reasons: &[Reason::ArithmeticOverflow, Reason::Rejected],
        io: false,
        alloc: None,
        nondet: false,
    },
    StdPrimitive {
        name: "stdin_byte",
        public_hint: "std::io::byte()",
        params: no_params,
        arg_modes: &[],
        result: byte_result,
        reasons: &[Reason::EndOfInput],
        io: true,
        alloc: None,
        nondet: false,
    },
    StdPrimitive {
        name: "stdin_char",
        public_hint: "std::io::char()",
        params: no_params,
        arg_modes: &[],
        result: char_result,
        reasons: &[Reason::EndOfInput, Reason::NotUtf8],
        io: true,
        alloc: None,
        nondet: false,
    },
    StdPrimitive {
        name: "write_text",
        public_hint: "std::io::write(...)",
        params: one_text,
        arg_modes: &[ArgMode::Read],
        result: unit_result,
        reasons: &[],
        io: true,
        alloc: None,
        nondet: false,
    },
    StdPrimitive {
        name: "ewrite_text",
        public_hint: "std::io::eprint(...)",
        params: one_text,
        arg_modes: &[ArgMode::Read],
        result: unit_result,
        reasons: &[],
        io: true,
        alloc: None,
        nondet: false,
    },
    StdPrimitive {
        name: "resource_bytes",
        public_hint: "bytes(...)",
        params: one_resource,
        arg_modes: &[ArgMode::Read],
        result: int,
        reasons: &[],
        io: false,
        alloc: None,
        nondet: false,
    },
    StdPrimitive {
        name: "pool_next_id",
        public_hint: "std::pool::Pool()",
        params: no_params,
        arg_modes: &[],
        result: unsigned64,
        reasons: &[],
        io: false,
        alloc: None,
        nondet: true,
    },
    StdPrimitive {
        name: "stale_handle",
        public_hint: "std::pool",
        params: no_params,
        arg_modes: &[],
        result: stale_handle_result,
        reasons: &[Reason::StaleHandle],
        io: false,
        alloc: None,
        nondet: false,
    },
];

pub fn primitive(name: &str) -> Option<&'static StdPrimitive> {
    STD_PRIMITIVES.iter().find(|p| p.name == name)
}

pub fn builtin_reads(callee: &str, idx: usize) -> bool {
    if callee == "print" || callee == "bytes" {
        return true;
    }
    primitive(callee).is_some_and(|p| {
        p.arg_modes.get(idx) == Some(&ArgMode::Read)
    })
}

pub fn is_io_primitive(callee: &str) -> bool {
    primitive(callee).is_some_and(|p| p.io)
}

pub fn is_nondet_primitive(callee: &str) -> bool {
    primitive(callee).is_some_and(|p| p.nondet)
}

pub fn is_pure_primitive(callee: &str) -> bool {
    primitive(callee)
        .is_some_and(|p| !p.io && !p.nondet && p.alloc.is_none())
}

pub fn with_std(
    mut map: HashMap<&'static str, Builtin>,
) -> HashMap<&'static str, Builtin> {
    for p in &STD_PRIMITIVES {
        map.insert(p.name, (p.params)());
    }
    map
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_table_keeps_ownership_and_effects_apart() {
        assert_eq!(STD_PRIMITIVES.len(), 15);
        assert!(builtin_reads("print", 0));
        assert!(builtin_reads("read_line", 0));
        assert!(!builtin_reads("utf8_from_bytes", 0));
        assert!(builtin_reads("utf8_byte_at", 1));
        assert!(builtin_reads("ieee_div_f64", 1));
        assert!(builtin_reads("parse_f64", 0));
        assert!(builtin_reads("write_text", 0));
        assert!(builtin_reads("resource_bytes", 0));
        assert!(is_io_primitive("read_line"));
        assert!(is_io_primitive("stdin_byte"));
        assert!(is_io_primitive("stdin_char"));
        assert!(is_io_primitive("ewrite_text"));
        assert!(!is_io_primitive("utf8_byte_len"));
        assert!(!is_io_primitive("resource_bytes"));
        assert!(!is_io_primitive("ieee_sqrt_f64"));
        assert!(is_pure_primitive("utf8_char_at"));
        assert!(is_pure_primitive("parse_f64"));
        assert!(is_pure_primitive("resource_bytes"));
        assert!(!is_pure_primitive("pool_next_id"));
        assert!(is_nondet_primitive("pool_next_id"));
        assert!(!is_nondet_primitive("stale_handle"));
        assert!(is_pure_primitive("stale_handle"));
        assert!(!is_pure_primitive("utf8_from_bytes"));
        assert!(!is_pure_primitive("write_text"));
        assert!(primitive("no_such").is_none());
    }
}
