use std::collections::BTreeSet;

use lang_tree::BindingId;

use crate::ir::{Block, BlockId, Graph, Instr, Op};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Reach {
    pub into: Vec<BTreeSet<BindingId>>,
    pub out: Vec<BTreeSet<BindingId>>,
    pub rounds: u32,
}

type Touched = (BTreeSet<BindingId>, BTreeSet<BindingId>);

fn reads_and_writes(block: &Block) -> Touched {
    let mut reads = BTreeSet::new();
    let mut writes = BTreeSet::new();
    for i in &block.instrs {
        match i {
            Instr::Set { op, .. } => {
                if let Op::Load { binding, .. } = op {
                    if !writes.contains(binding) {
                        reads.insert(*binding);
                    }
                }
            }
            Instr::Store { binding, .. } => {
                writes.insert(*binding);
            }
        }
    }
    (reads, writes)
}

pub fn reachable(graph: &Graph) -> Reach {
    let facts: Vec<Touched> =
        graph.blocks.iter().map(reads_and_writes).collect();
    let n = graph.blocks.len();
    let mut into: Vec<BTreeSet<BindingId>> = vec![BTreeSet::new(); n];
    let mut out: Vec<BTreeSet<BindingId>> = vec![BTreeSet::new(); n];
    let mut rounds = 0;

    loop {
        rounds += 1;
        let mut changed = false;
        for no in (0..n).rev() {
            let mut after = BTreeSet::new();
            for to in graph.after(BlockId(no as u32)) {
                after.extend(into[to.0 as usize].iter().cloned());
            }
            let (reads, writes) = &facts[no];
            let mut before = reads.clone();
            before.extend(
                after.iter().filter(|x| !writes.contains(*x)).cloned(),
            );
            if after != out[no] || before != into[no] {
                changed = true;
                out[no] = after;
                into[no] = before;
            }
        }
        if !changed {
            return Reach { into, out, rounds };
        }
    }
}
