use lang_diagnostics::Span;
use lang_tree::{BinOp, BindingId, UnOp};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Reg(pub u32);

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct BlockId(pub u32);

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Piece {
    Text(String),
    Value(Reg),
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Op {
    Const(String),
    Load {
        binding: BindingId,
        name: String,
    },
    BeforeRun {
        name: String,
    },
    Unary {
        op: UnOp,
        value: Reg,
    },
    Binary {
        op: BinOp,
        left: Reg,
        right: Reg,
    },
    Call {
        callee: String,
        args: Vec<Reg>,
    },
    FnValue {
        name: String,
        captured: Vec<Reg>,
    },
    CallValue {
        callee: Reg,
        args: Vec<Reg>,
    },
    MethodCall {
        base: Reg,
        name: String,
        args: Vec<Reg>,
    },
    Index {
        base: Reg,
        at: Reg,
    },
    List(Vec<Reg>),
    Field {
        base: Reg,
        name: String,
    },
    Record {
        name: String,
        fields: Vec<(String, Reg)>,
    },
    Variant {
        name: String,
        fields: Vec<(String, Reg)>,
    },
    Is {
        value: Reg,
        variant: String,
    },
    Create {
        name: String,
        args: Vec<Reg>,
    },
    Message {
        letter: Letter,
        base: Reg,
        name: String,
        args: Vec<Reg>,
    },
    Drain {
        cell: Reg,
        explicit: bool,
    },
    Within {
        at: Reg,
        list: Reg,
    },
    Range {
        start: Reg,
        end: Option<Reg>,
    },
    More {
        source: Reg,
        at: Reg,
    },
    Next {
        source: Reg,
        at: Reg,
    },
    Replace {
        base: Reg,
        path: Vec<Part>,
        value: Reg,
    },
    WriteThrough {
        ptr: Reg,
        path: Vec<Part>,
        value: Reg,
    },
    Arena {
        cap: Reg,
        site: Reg,
    },
    Join(Vec<Piece>),
    Present(Reg),
    Inside(Reg),
    Assert(Reg),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Letter {
    Ask,
    Post,
    Emit,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Part {
    Field(String),
    Index(Reg),
}

impl Op {
    pub fn operands(&self) -> Vec<Reg> {
        match self {
            Op::Const(_) | Op::Load { .. } | Op::BeforeRun { .. } => {
                Vec::new()
            }
            Op::Unary { value, .. }
            | Op::Present(value)
            | Op::Inside(value)
            | Op::Assert(value) => vec![*value],
            Op::Binary { left, right, .. } => vec![*left, *right],
            Op::Call { args, .. } => args.clone(),
            Op::FnValue { captured, .. } => captured.clone(),
            Op::CallValue { callee: base, args }
            | Op::MethodCall { base, args, .. } => {
                let mut out = Vec::with_capacity(args.len() + 1);
                out.push(*base);
                out.extend(args.iter().copied());
                out
            }
            Op::Index { base, at } => vec![*base, *at],
            Op::List(elements) => elements.clone(),
            Op::Field { base, .. } => vec![*base],
            Op::Range { start, end } => {
                let mut out = vec![*start];
                out.extend(end.iter().copied());
                out
            }
            Op::More { source, at } | Op::Next { source, at } => {
                vec![*source, *at]
            }
            Op::Record { fields, .. } | Op::Variant { fields, .. } => {
                fields.iter().map(|(_, r)| *r).collect()
            }
            Op::Is { value, .. } => vec![*value],
            Op::Within { at, list } => vec![*at, *list],
            Op::Create { args, .. } => args.clone(),
            Op::Message { base, args, .. } => {
                let mut out = vec![*base];
                out.extend(args.iter().copied());
                out
            }
            Op::Drain { cell, .. } => vec![*cell],
            Op::Replace { base, path, value } => {
                let mut out = vec![*base];
                for p in path {
                    if let Part::Index(at) = p {
                        out.push(*at);
                    }
                }
                out.push(*value);
                out
            }
            Op::WriteThrough { ptr, path, value } => {
                let mut out = vec![*ptr];
                for p in path {
                    if let Part::Index(at) = p {
                        out.push(*at);
                    }
                }
                out.push(*value);
                out
            }
            Op::Arena { cap, site } => vec![*cap, *site],
            Op::Join(pieces) => pieces
                .iter()
                .filter_map(|p| match p {
                    Piece::Value(r) => Some(*r),
                    Piece::Text(_) => None,
                })
                .collect(),
        }
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Instr {
    Set {
        dest: Reg,
        op: Op,
        span: Span,
    },
    Store {
        binding: BindingId,
        name: String,
        value: Reg,
        span: Span,
    },
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Layer {
    Produced,
    Carried,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Stepped {
    pub binding: BindingId,
    pub value: Reg,
    pub layer: Layer,
    pub step: Span,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum End {
    Goto(BlockId),
    Branch {
        cond: Reg,
        then: BlockId,
        other: BlockId,
    },
    Return(Option<Reg>),
    Stop,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Block {
    pub instrs: Vec<Instr>,
    pub end: End,
    pub region: RegionId,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Graph {
    pub kind: &'static str,
    pub name: String,
    pub blocks: Vec<Block>,
    pub regions: Vec<Option<RegionId>>,
    pub stepped: Vec<Stepped>,
    pub minted_from: u32,
    pub condition_calls:
        std::collections::HashMap<(u32, usize), Vec<Span>>,
}

impl Graph {
    pub fn is_minted(&self, binding: BindingId) -> bool {
        binding.0 >= self.minted_from
    }
}

impl Graph {
    pub fn entry(&self) -> BlockId {
        BlockId(0)
    }

    pub fn after(&self, at: BlockId) -> Vec<BlockId> {
        let Some(block) = self.blocks.get(at.0 as usize) else {
            return Vec::new();
        };
        match &block.end {
            End::Goto(to) => vec![*to],
            End::Branch { then, other, .. } => vec![*then, *other],
            End::Return(_) | End::Stop => Vec::new(),
        }
    }

    pub fn before(&self, at: BlockId) -> Vec<BlockId> {
        let mut out = Vec::new();
        for (no, _) in self.blocks.iter().enumerate() {
            let from = BlockId(no as u32);
            if self.after(from).contains(&at) {
                out.push(from);
            }
        }
        out
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct RegionId(pub u32);

impl Graph {
    pub fn outlives(&self, outer: RegionId, inner: RegionId) -> bool {
        let mut at = Some(inner);
        while let Some(r) = at {
            if r == outer {
                return true;
            }
            at = *self.regions.get(r.0 as usize).unwrap_or(&None);
        }
        false
    }
}
