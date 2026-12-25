use std::collections::BTreeSet;

use lang_tree::BindingId;

use crate::ir::{BlockId, Graph, Instr, Op};
use crate::liveness::Reach;

pub fn last_needed(
    graph: &Graph,
    reach: &Reach,
    bindings: &BTreeSet<BindingId>,
) -> Vec<(BlockId, usize)> {
    let mut out = Vec::new();
    for (no, block) in graph.blocks.iter().enumerate() {
        if bindings.iter().any(|b| reach.out[no].contains(b)) {
            continue;
        }
        let touches = bindings.iter().any(|b| {
            reach.into[no].contains(b)
                || block.instrs.iter().any(|i| writes(i, *b))
        });
        if !touches {
            continue;
        }
        let last = block
            .instrs
            .iter()
            .enumerate()
            .filter(|(_, i)| {
                bindings.iter().any(|b| touches_name(i, *b))
            })
            .map(|(at, _)| at)
            .next_back();
        if let Some(at) = last {
            out.push((BlockId(no as u32), at));
        }
    }
    out
}

pub(crate) fn writes(instr: &Instr, binding: BindingId) -> bool {
    matches!(instr, Instr::Store { binding: to, .. } if *to == binding)
}

pub(crate) fn touches_name(instr: &Instr, binding: BindingId) -> bool {
    match instr {
        Instr::Set { op, .. } => {
            matches!(op,
                Op::Load { binding: read, .. } if *read == binding)
        }
        Instr::Store { binding: to, .. } => *to == binding,
    }
}

pub fn ends_on_edge(
    graph: &Graph,
    reach: &Reach,
    from: BlockId,
) -> Vec<(BlockId, BTreeSet<BindingId>)> {
    let mut out = Vec::new();
    for to in graph.after(from) {
        let gone: BTreeSet<BindingId> = reach.out[from.0 as usize]
            .difference(&reach.into[to.0 as usize])
            .cloned()
            .collect();
        if !gone.is_empty() {
            out.push((to, gone));
        }
    }
    out
}
