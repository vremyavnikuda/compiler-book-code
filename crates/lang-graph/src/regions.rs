use lang_diagnostics::Span;
use lang_tree::BindingId;

use crate::ir::{BlockId, Graph, Instr, RegionId};
use crate::liveness::Reach;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Leaves {
    pub binding: BindingId,
    pub from: RegionId,
    pub to: RegionId,
    pub at: Span,
}

pub fn leaves(graph: &Graph, reach: &Reach) -> Vec<Leaves> {
    let mut out = Vec::new();
    for (no, block) in graph.blocks.iter().enumerate() {
        let from = block.region;
        for (at, i) in block.instrs.iter().enumerate() {
            let Instr::Store { binding, span, .. } = i else {
                continue;
            };
            let outside =
                needed_outside(graph, reach, no, at, *binding, from);
            if let Some(to) = outside {
                out.push(Leaves {
                    binding: *binding,
                    from,
                    to,
                    at: *span,
                });
            }
        }
    }
    out
}

fn needed_outside(
    graph: &Graph,
    reach: &Reach,
    store_block: usize,
    store_at: usize,
    binding: BindingId,
    from: RegionId,
) -> Option<RegionId> {
    if graph.blocks[store_block].instrs[store_at + 1..]
        .iter()
        .any(|i| writes(i, binding))
    {
        return None;
    }
    if !reach.out[store_block].contains(&binding) {
        return None;
    }
    let mut reached = vec![false; graph.blocks.len()];
    let mut stack = graph.after(BlockId(store_block as u32));
    while let Some(id) = stack.pop() {
        let no = id.0 as usize;
        if reached[no] || !reach.into[no].contains(&binding) {
            continue;
        }
        reached[no] = true;
        if !graph.blocks[no].instrs.iter().any(|i| writes(i, binding)) {
            stack.extend(graph.after(id));
        }
    }
    let mut worst: Option<RegionId> = None;
    for (no, block) in graph.blocks.iter().enumerate() {
        if !reached[no] || graph.outlives(from, block.region) {
            continue;
        }
        let wider = match worst {
            None => true,
            Some(w) => graph.outlives(block.region, w),
        };
        if wider {
            worst = Some(block.region);
        }
    }
    worst
}

fn writes(instr: &Instr, binding: BindingId) -> bool {
    matches!(instr, Instr::Store { binding: written, .. } if *written == binding)
}

pub fn print_leaves(graph: &Graph, reach: &Reach) -> String {
    let mut out = String::new();
    for l in leaves(graph, reach) {
        let name = name_of(graph, l.binding);
        out.push_str(&format!(
            "  {name} leaves region {} into region {}\n",
            l.from.0, l.to.0
        ));
    }
    out
}

fn name_of(graph: &Graph, binding: BindingId) -> String {
    for block in &graph.blocks {
        for i in &block.instrs {
            if let Instr::Store {
                binding: id, name, ..
            } = i
            {
                if *id == binding {
                    return format!("{name}#{}", binding.0);
                }
            }
        }
    }
    format!("#{}", binding.0)
}

pub fn region_at(graph: &Graph, at: BlockId) -> Option<RegionId> {
    graph.blocks.get(at.0 as usize).map(|b| b.region)
}
