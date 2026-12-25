use lang_tree::{BinOp, BindingId, UnOp};

use crate::ir::{
    BlockId, End, Graph, Instr, Letter, Op, Part, Piece, Reg,
    RegionId,
};

pub fn print_graph(graph: &Graph) -> String {
    let mut out = String::new();
    out.push_str(&format!("{} {}\n", graph.kind, graph.name));
    for (no, block) in graph.blocks.iter().enumerate() {
        let where_at = if block.region == RegionId(0) {
            String::new()
        } else {
            format!(" in region {}", block.region.0)
        };
        out.push_str(&format!("  block {no}{where_at}\n"));
        for i in &block.instrs {
            out.push_str(&format!("    {}\n", shown_instr(i)));
        }
        out.push_str(&format!("    {}\n", shown_end(&block.end)));
    }
    out
}

pub fn shown_instr(instr: &Instr) -> String {
    match instr {
        Instr::Set { dest, op, .. } => {
            format!("r{} = {}", dest.0, shown_op(op))
        }
        Instr::Store {
            binding,
            name,
            value,
            ..
        } => {
            format!("{name}#{} <- r{}", binding.0, value.0)
        }
    }
}

pub fn shown_op(op: &Op) -> String {
    match op {
        Op::Const(text) => text.clone(),
        Op::Load { binding, name } => format!("{name}#{}", binding.0),
        Op::BeforeRun { name } => format!("{name} before run"),
        Op::Arena { cap, site } => {
            format!("arena r{} labelled r{}", cap.0, site.0)
        }
        Op::Unary { op, value } => {
            format!("{} r{}", word(*op), value.0)
        }
        Op::Binary { op, left, right } => {
            format!("r{} {} r{}", left.0, sign(*op), right.0)
        }
        Op::Call { callee, args } => {
            format!("{callee}({})", places(args))
        }
        Op::FnValue { name, captured } => {
            format!("fn {name} [{}]", places(captured))
        }
        Op::CallValue { callee, args } => {
            format!("r{}({})", callee.0, places(args))
        }
        Op::MethodCall { base, name, args } => {
            format!("r{}.{name}({})", base.0, places(args))
        }
        Op::Index { base, at } => {
            format!("r{}[r{}]", base.0, at.0)
        }
        Op::List(items) => format!("[{}]", places(items)),
        Op::Field { base, name } => format!("r{}.{name}", base.0),
        Op::Variant { name, fields } if fields.is_empty() => {
            name.clone()
        }
        Op::Variant { name, fields } => {
            let each: Vec<String> = fields
                .iter()
                .map(|(f, r)| format!("{f} = r{}", r.0))
                .collect();
            format!("{name} {{ {} }}", each.join(", "))
        }
        Op::Is { value, variant } => {
            format!("r{} is {variant}", value.0)
        }
        Op::Within { at, list } => {
            format!("r{} within r{}", at.0, list.0)
        }
        Op::Create { name, args } => {
            format!("create {name}({})", places(args))
        }
        Op::Message {
            letter,
            base,
            name,
            args,
        } => {
            let word = match letter {
                Letter::Ask => "ask",
                Letter::Post => "post",
                Letter::Emit => "emit",
            };
            format!("{word} r{}.{name}({})", base.0, places(args))
        }
        Op::Drain { cell, .. } => format!("drain r{}", cell.0),
        Op::Range { start, end: Some(end) } => {
            format!("r{}..r{}", start.0, end.0)
        }
        Op::Range { start, end: None } => format!("r{}..", start.0),
        Op::More { source, at } => {
            format!("more in r{} from r{}", source.0, at.0)
        }
        Op::Next { source, at } => {
            format!("next of r{} from r{}", source.0, at.0)
        }
        Op::Record { name, fields } => {
            let each: Vec<String> = fields
                .iter()
                .map(|(f, r)| format!("{f} = r{}", r.0))
                .collect();
            format!("{name} {{ {} }}", each.join(", "))
        }
        Op::Replace { base, path, value } => {
            let mut at = format!("r{}", base.0);
            for p in path {
                let step = match p {
                    Part::Field(name) => format!(".{name}"),
                    Part::Index(r) => format!("[r{}]", r.0),
                };
                at.push_str(&step);
            }
            format!("replace {at} with r{}", value.0)
        }
        Op::WriteThrough { ptr, path, value } => {
            if path.is_empty() {
                format!("*r{} = r{}", ptr.0, value.0)
            } else {
                let mut at = format!("(*r{})", ptr.0);
                for p in path {
                    let step = match p {
                        Part::Field(name) => format!(".{name}"),
                        Part::Index(r) => format!("[r{}]", r.0),
                    };
                    at.push_str(&step);
                }
                format!("{at} = r{}", value.0)
            }
        }
        Op::Join(pieces) => {
            let values: Vec<Reg> = pieces
                .iter()
                .filter_map(|p| match p {
                    Piece::Value(r) => Some(*r),
                    Piece::Text(_) => None,
                })
                .collect();
            if values.is_empty() {
                "concat".to_string()
            } else {
                format!("concat {}", places(&values))
            }
        }
        Op::Present(value) => format!("has r{}", value.0),
        Op::Inside(value) => format!("inside r{}", value.0),
        Op::Assert(value) => format!("assert r{}", value.0),
    }
}

fn places(regs: &[Reg]) -> String {
    let each: Vec<String> =
        regs.iter().map(|r| format!("r{}", r.0)).collect();
    each.join(", ")
}

pub fn shown_end(end: &End) -> String {
    match end {
        End::Goto(to) => format!("{} {}", "goto block", to.0),
        End::Branch { cond, then, other } => format!(
            "if r{} goto block {} else block {}",
            cond.0, then.0, other.0
        ),
        End::Return(Some(r)) => format!("{} r{}", "return", r.0),
        End::Return(None) => "return".to_string(),
        End::Stop => "end".to_string(),
    }
}

fn word(op: UnOp) -> &'static str {
    match op {
        UnOp::Neg => "-",
        UnOp::Not => "!",
        UnOp::Addr => "&",
        UnOp::AddrMut => "&mut",
        UnOp::Deref => "*",
    }
}

pub fn sign(op: BinOp) -> &'static str {
    match op {
        BinOp::Add => "+",
        BinOp::Sub => "-",
        BinOp::Mul => "*",
        BinOp::Div => "/",
        BinOp::Rem => "%",
        BinOp::Shl => "<<",
        BinOp::Shr => ">>",
        BinOp::BitAnd => "&",
        BinOp::BitXor => "^",
        BinOp::BitOr => "|",
        BinOp::And => "&&",
        BinOp::Or => "||",
        BinOp::Eq => "==",
        BinOp::Ne => "!=",
        BinOp::Lt => "<",
        BinOp::Le => "<=",
        BinOp::Gt => ">",
        BinOp::Ge => ">=",
    }
}

use std::collections::{BTreeMap, BTreeSet};

use crate::lifetimes::{ends_on_edge, last_needed};
use crate::liveness::Reach;

pub fn print_reach(graph: &Graph, reach: &Reach) -> String {
    let mut out = String::new();
    let labels = names_of(graph);
    out.push_str(&format!("{} {}\n", graph.kind, graph.name));
    for no in 0..graph.blocks.len() {
        out.push_str(&format!(
            "  block {no}: needs {}, still needs {}\n",
            shown_names(&reach.into[no], &labels),
            shown_names(&reach.out[no], &labels)
        ));
    }
    for (&binding, name) in &labels {
        let set = BTreeSet::from([binding]);
        for (block, at) in last_needed(graph, reach, &set) {
            out.push_str(&format!(
                "  {name} ends: block {}, instruction {at}\n",
                block.0
            ));
        }
    }
    for no in 0..graph.blocks.len() {
        let here = BlockId(no as u32);
        for (to, gone) in ends_on_edge(graph, reach, here) {
            out.push_str(&format!(
                "  on edge {no} -> {}: ends {}\n",
                to.0,
                shown_names(&gone, &labels)
            ));
        }
    }
    out.push_str(&format!("  passes {}\n", reach.rounds));
    out
}

fn names_of(graph: &Graph) -> BTreeMap<BindingId, String> {
    let mut out = BTreeMap::new();
    for block in &graph.blocks {
        for i in &block.instrs {
            match i {
                Instr::Set { op, .. } => {
                    if let Op::Load { binding, name } = op {
                        out.insert(
                            *binding,
                            format!("{name}#{}", binding.0),
                        );
                    }
                }
                Instr::Store { binding, name, .. } => {
                    out.insert(
                        *binding,
                        format!("{name}#{}", binding.0),
                    );
                }
            }
        }
    }
    out
}

fn shown_names(
    names: &BTreeSet<BindingId>,
    labels: &BTreeMap<BindingId, String>,
) -> String {
    if names.is_empty() {
        return "nothing".to_string();
    }
    let each: Vec<&str> =
        names.iter().map(|id| labels[id].as_str()).collect();
    each.join(" ")
}
