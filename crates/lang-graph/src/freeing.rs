use std::collections::BTreeSet;

use lang_tree::{BindingId, UnOp};

use crate::ir::{Block, BlockId, End, Graph, Instr, Op, Reg};
use crate::lifetimes::{
    ends_on_edge, last_needed, touches_name, writes,
};
use crate::liveness::Reach;

#[cfg(test)]
mod tests {
    use super::*;
    use lang_diagnostics::{Sink, SourceFile};
    use lang_lexer::Lexer;
    use lang_tree::Resolution;

    #[test]
    fn a_field_ref_keeps_its_owner_alive_through_the_call() {
        for (setup, base, names) in [
            ("", "s", &["ra"][..]),
            ("r as MutRef<S> = s.mut_ref();", "r", &["r", "ra"]),
        ] {
            let source = format!(
                "main(s as S) {{
                     {setup}
                     ra as MutRef<List<int>> = {base}.a.mut_ref();
                     use_ref(ra);
                 }}"
            );
            let file = SourceFile::new(0, "freeing", &source);
            let mut sink = Sink::new();
            let tokens = Lexer::new(&file, &mut sink).tokenize();
            let program = lang_parser::parse(tokens, &mut sink);
            assert!(!sink.has_errors(), "{:?}", sink.diagnostics());
            let resolution = Resolution::resolve(&program);
            let graph = crate::lower(&program.functions[0], &resolution)
                .unwrap();
            let binding = |name| {
                resolution.bindings.iter()
                    .find(|b| b.name == name).unwrap().id
            };
            let owner = binding("s");
            let looking = BTreeSet::new();
            let given = BTreeSet::new();
            assert_eq!(
                views_of(&graph, owner, &looking, &given),
                names.iter().map(|name| binding(*name)).collect(),
            );
            let out = freeing(
                &graph, &crate::reachable(&graph), owner, &looking, &given,
            );
            let instrs = &graph.blocks[0].instrs;
            assert!(matches!(
                instrs.last(),
                Some(Instr::Set { op: Op::Call { callee, .. }, .. })
                    if callee == "use_ref"
            ));
            assert_eq!(out, [Freed {
                binding: owner,
                at: Where::After(BlockId(0), instrs.len() - 1),
            }]);
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub enum Where {
    Entry,
    After(BlockId, usize),
    OnEdge(BlockId, BlockId),
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Freed {
    pub binding: BindingId,
    pub at: Where,
}

pub fn views_of(
    graph: &Graph,
    binding: BindingId,
    looking: &BTreeSet<BindingId>,
    given: &BTreeSet<(BlockId, usize)>,
) -> BTreeSet<BindingId> {
    let mut views = BTreeSet::new();
    let mut watched = BTreeSet::from([binding]);
    let mut carrying: BTreeSet<Reg> = BTreeSet::new();
    let cell_owner = is_cell_owner_binding(graph, binding);
    let mut refs: BTreeSet<BindingId> = BTreeSet::new();
    let mut through: BTreeSet<Reg> = BTreeSet::new();
    loop {
        let mut added = false;
        for (no, block) in graph.blocks.iter().enumerate() {
            for (at, instr) in block.instrs.iter().enumerate() {
                let here = (BlockId(no as u32), at);
                let carried = match instr {
                    Instr::Set { dest, op, .. } => match op {
                        Op::Load { binding: src, .. } => {
                            if *src != binding && watched.contains(src) {
                                through.insert(*dest);
                            }
                            watched.contains(src)
                                && !given.contains(&here)
                                && carrying.insert(*dest)
                        }
                        Op::Inside(base)
                        | Op::Field { base, .. }
                        | Op::Index { base, .. }
                        | Op::Next { source: base, .. } => {
                            if through.contains(base) {
                                through.insert(*dest);
                            }
                            carrying.contains(base)
                                && carrying.insert(*dest)
                        }
                        Op::Unary {
                            op: UnOp::Deref,
                            value: base,
                        } if !cell_owner => {
                            if through.contains(base) {
                                through.insert(*dest);
                            }
                            carrying.contains(base)
                                && carrying.insert(*dest)
                        }
                        Op::MethodCall { base, name, args }
                            if matches!(
                                name.as_str(),
                                "get" | "at" | "first" | "last" | "or" | "or_stop"
                            ) =>
                        {
                            let from = through.contains(base)
                                || (name == "or"
                                    && args.iter().any(|a| through.contains(a)));
                            if from {
                                through.insert(*dest);
                            }
                            from && carrying.insert(*dest)
                        }
                        _ => false,
                    },
                    Instr::Store { binding: to, value, .. } => {
                        watched.contains(to)
                            && !given.contains(&here)
                            && carrying.insert(*value)
                    }
                };
                added |= carried;
                let Instr::Store {
                    binding: target,
                    value,
                    ..
                } = instr
                else {
                    continue;
                };
                if watched.contains(target) || given.contains(&here) {
                    continue;
                }
                let looks = (looking.contains(target)
                    || query_answer(graph, *value)
                        && through.contains(value))
                    && carrying.contains(value);
                let ptr_view = !cell_owner
                    && is_ptr_of(graph, *value, &carrying);
                let reffed = !cell_owner
                    && is_ref_of(graph, *value, &carrying);
                let copied = matches!(
                    defining_op(graph, *value),
                    Some(Op::Load { binding: src, .. })
                        if refs.contains(src)
                );
                let inside_ref = !cell_owner
                    && carrying.contains(value)
                    && matches!(
                        defining_op(graph, *value),
                        Some(Op::Inside(src))
                            if matches!(
                                defining_op(graph, *src),
                                Some(Op::Load { binding, .. })
                                    if refs.contains(binding)
                            )
                    );
                let unpacked = !cell_owner
                    && carrying.contains(value)
                    && matches!(
                        defining_op(graph, *value),
                        Some(Op::Inside(src)) if carrying.contains(src)
                    )
                    && written_once(graph, *target);
                let reffed = reffed || inside_ref || unpacked;
                if looks || ptr_view || reffed || copied {
                    views.insert(*target);
                    watched.insert(*target);
                    if reffed || copied {
                        refs.insert(*target);
                    }
                    added = true;
                }
            }
        }
        if !added {
            break;
        }
    }
    views
}

fn written_once(graph: &Graph, binding: BindingId) -> bool {
    graph
        .blocks
        .iter()
        .flat_map(|b| &b.instrs)
        .filter(|i| writes(i, binding))
        .take(2)
        .count()
        == 1
}

fn query_answer(graph: &Graph, value: Reg) -> bool {
    matches!(
        defining_op(graph, value),
        Some(Op::MethodCall { name, .. })
            if matches!(name.as_str(), "get" | "at" | "first" | "last" | "or" | "or_stop")
    )
}

fn is_ref_of(
    graph: &Graph,
    value: Reg,
    carrying: &BTreeSet<Reg>,
) -> bool {
    matches!(
        defining_op(graph, value),
        Some(Op::MethodCall { base, name, args })
            if args.is_empty()
                && matches!(name.as_str(), "ref" | "mut_ref")
                && carrying.contains(base)
    )
}

fn is_cell_owner_binding(graph: &Graph, binding: BindingId) -> bool {
    graph.blocks.iter().any(|b| {
        b.instrs.iter().any(|i| match i {
            Instr::Set {
                op:
                    Op::Drain {
                        cell: reg,
                        ..
                    },
                ..
            } => matches!(
                defining_op(graph, *reg),
                Some(Op::Load { binding: src, .. }) if *src == binding
            ),
            Instr::Store {
                binding: to, value, ..
            } if *to == binding => {
                matches!(defining_op(graph, *value), Some(Op::Create { .. }))
            }
            _ => false,
        })
    })
}

fn is_ptr_of(
    graph: &Graph,
    value: Reg,
    carrying: &BTreeSet<Reg>,
) -> bool {
    matches!(
        defining_op(graph, value),
        Some(Op::Unary {
            op: UnOp::Addr | UnOp::AddrMut,
            value: src,
        }) if carrying.contains(src)
    )
}

fn defining_op(graph: &Graph, reg: Reg) -> Option<&Op> {
    for b in &graph.blocks {
        for i in &b.instrs {
            if let Instr::Set { dest, op, .. } = i {
                if *dest == reg {
                    return Some(op);
                }
            }
        }
    }
    None
}

pub fn freeing(
    graph: &Graph,
    reach: &Reach,
    binding: BindingId,
    looking: &BTreeSet<BindingId>,
    given: &BTreeSet<(BlockId, usize)>,
) -> Vec<Freed> {
    let views = views_of(graph, binding, looking, given);
    let mut all_bindings = views;
    all_bindings.insert(binding);

    let untouched = graph.blocks.iter().all(|block| {
        block.instrs.iter().all(|i| {
            !all_bindings.iter().any(|b| touches_name(i, *b))
        })
    });
    if untouched {
        return vec![Freed {
            binding,
            at: Where::Entry,
        }];
    }

    let mut out =
        overwritten(graph, reach, binding, &all_bindings, given);
    for (block_id, at) in last_needed(graph, reach, &all_bindings) {
        let block = &graph.blocks[block_id.0 as usize];
        if gives_binding(block, block_id, at, binding, given) {
            continue;
        }
        let end = block.instrs.len();
        out.push(Freed {
            binding,
            at: Where::After(
                block_id,
                needed_until(block, at, end, binding, &all_bindings),
            ),
        });
    }

    for no in 0..graph.blocks.len() {
        let from = BlockId(no as u32);
        let block = &graph.blocks[no];
        let last = block.instrs.iter().rposition(|i| {
            all_bindings.iter().any(|b| touches_name(i, *b))
        });
        if last.is_some_and(|at| {
            gives_binding(block, from, at, binding, given)
        }) {
            continue;
        }
        for (to, gone) in ends_on_edge(graph, reach, from) {
            if gone.iter().any(|b| all_bindings.contains(b))
                && !all_bindings
                    .iter()
                    .any(|b| reach.into[to.0 as usize].contains(b))
            {
                out.push(Freed {
                    binding,
                    at: Where::OnEdge(from, to),
                });
            }
        }
    }
    out.sort();
    out
}

fn gives_binding(
    block: &Block,
    id: BlockId,
    at: usize,
    binding: BindingId,
    given: &BTreeSet<(BlockId, usize)>,
) -> bool {
    given.contains(&(id, at))
        && !matches!(
            block.instrs[at],
            Instr::Store { binding: to, .. } if to != binding
        )
}

fn overwritten(
    graph: &Graph,
    reach: &Reach,
    binding: BindingId,
    all_bindings: &BTreeSet<BindingId>,
    given: &BTreeSet<(BlockId, usize)>,
) -> Vec<Freed> {
    let mut out = Vec::new();
    for (no, block) in graph.blocks.iter().enumerate() {
        let block_id = BlockId(no as u32);
        let mut owned = all_bindings
            .iter()
            .any(|b| reach.into[no].contains(b));
        let mut seen: Option<usize> = None;
        for (at, instr) in block.instrs.iter().enumerate() {
            if writes(instr, binding) {
                if owned
                    && let Some(last) = seen
                    && !gives_binding(block, block_id, last, binding, given)
                {
                    out.push(Freed {
                        binding,
                        at: Where::After(
                            block_id,
                            needed_until(
                                block,
                                last,
                                at,
                                binding,
                                all_bindings,
                            ),
                        ),
                    });
                }
                owned = true;
                seen = Some(at);
            } else if all_bindings.iter().any(|b| touches_name(instr, *b)) {
                if owned {
                    seen = Some(at);
                    if gives_binding(block, block_id, at, binding, given) {
                        owned = false;
                    }
                }
            }
        }
    }
    out
}

fn needed_until(
    block: &Block,
    last: usize,
    end: usize,
    binding: BindingId,
    bindings: &BTreeSet<BindingId>,
) -> usize {
    let from = block.instrs[..last]
        .iter()
        .rposition(|i| writes(i, binding))
        .unwrap_or(0);
    (from..=last)
        .filter(|&at| {
            let instr = &block.instrs[at];
            bindings.iter().any(|b| touches_name(instr, *b))
        })
        .map(|at| used_until(block, at, end))
        .max()
        .unwrap_or(last)
}

fn used_until(block: &Block, at: usize, end: usize) -> usize {
    let Instr::Set { dest, .. } = &block.instrs[at] else {
        return at;
    };
    let mut seen = vec![*dest];
    let mut until = at;
    for (idx, instr) in
        block.instrs.iter().enumerate().take(end).skip(at + 1)
    {
        let reads = match instr {
            Instr::Set { op, .. } => {
                op.operands().iter().any(|r| seen.contains(r))
            }
            Instr::Store { value, .. } => seen.contains(value),
        };
        if !reads {
            continue;
        }
        until = idx;
        if let Instr::Set { dest, op, .. } = instr {
            let view = match op {
                Op::Field { base, .. } | Op::Index { base, .. } => {
                    seen.contains(base)
                }
                Op::Inside(base) => seen.contains(base),
                Op::Unary {
                    op: lang_tree::UnOp::Addr
                        | lang_tree::UnOp::AddrMut
                        | lang_tree::UnOp::Deref,
                    value,
                } => seen.contains(value),
                Op::MethodCall { base, name, args } => {
                    seen.contains(base) && looks_inside(name)
                        || name == "or" && args.iter().any(|a| seen.contains(a))
                }
                _ => false,
            };
            if view {
                seen.push(*dest);
            }
        }
    }
    until
}

fn looks_inside(name: &str) -> bool {
    matches!(
        name,
        "or" | "or_stop" | "when" | "get" | "first" | "last" | "at"
    )
}

pub fn returned_reads(graph: &Graph) -> BTreeSet<(BlockId, usize)> {
    let mut out = BTreeSet::new();
    for block in &graph.blocks {
        let End::Return(Some(answer)) = &block.end else {
            continue;
        };
        for (no, other) in graph.blocks.iter().enumerate() {
            for (at, i) in other.instrs.iter().enumerate() {
                let crate::ir::Instr::Set {
                    dest,
                    op: crate::ir::Op::Load { .. },
                    ..
                } = i
                else {
                    continue;
                };
                if dest == answer {
                    out.insert((BlockId(no as u32), at));
                }
            }
        }
    }
    out
}

pub fn placeholders(graph: &Graph) -> BTreeSet<(BlockId, usize)> {
    let mut out = BTreeSet::new();
    for (no, block) in graph.blocks.iter().enumerate() {
        let End::Branch { cond, then, other } = &block.end else {
            continue;
        };
        let asked = block.instrs.iter().find_map(|i| match i {
            Instr::Set {
                dest,
                op: Op::Present(held),
                ..
            } if dest == cond => Some(*held),
            _ => None,
        });
        let Some(asked) = asked else {
            continue;
        };
        for (at, instr) in block.instrs.iter().enumerate() {
            let Instr::Store { binding, value, .. } = instr else {
                continue;
            };
            if *value == asked
                && rewritten(graph, *then, *other, *binding)
            {
                out.insert((BlockId(no as u32), at));
            }
        }
    }
    out
}

fn rewritten(
    graph: &Graph,
    from: BlockId,
    stop: BlockId,
    binding: BindingId,
) -> bool {
    let mut seen = BTreeSet::new();
    let mut ahead = vec![from];
    while let Some(at) = ahead.pop() {
        if !seen.insert(at) {
            continue;
        }
        if at == stop {
            return false;
        }
        let block = &graph.blocks[at.0 as usize];
        let first =
            block.instrs.iter().find(|i| touches_name(i, binding));
        match first {
            Some(i) if writes(i, binding) => continue,
            Some(_) => return false,
            None => {}
        }
        if matches!(block.end, End::Return(_) | End::Stop) {
            continue;
        }
        ahead.extend(graph.after(at));
    }
    true
}

pub fn freeing_all(
    graph: &Graph,
    reach: &Reach,
    owning: &[BindingId],
    looking: &BTreeSet<BindingId>,
    given: &BTreeSet<(BlockId, usize)>,
) -> Vec<Freed> {
    let mut given = given.clone();
    given.extend(returned_reads(graph));
    given.extend(placeholders(graph));
    let mut out = Vec::new();
    for b in owning {
        out.extend(freeing(graph, reach, *b, looking, &given));
    }
    out.sort();
    out
}

pub fn print_freeing(
    graph: &Graph,
    reach: &Reach,
    owning: &[BindingId],
    looking: &BTreeSet<BindingId>,
    given: &BTreeSet<(BlockId, usize)>,
) -> String {
    let freed = freeing_all(graph, reach, owning, looking, given);
    print_freed(graph, &freed)
}

pub fn print_freed(graph: &Graph, freed: &[Freed]) -> String {
    let mut out = String::new();
    for f in freed {
        let name = shown(graph, f.binding);
        match f.at {
            Where::Entry => out.push_str(&format!(
                "  free {name}: at entry\n"
            )),
            Where::After(BlockId(block), at) => {
                out.push_str(&format!(
                    "  free {name}: block {block}, \
                 after instruction {at}\n"
                ))
            }
            Where::OnEdge(BlockId(from), BlockId(to)) => {
                out.push_str(&format!(
                    "  free {name}: on edge {from} -> {to}\n"
                ))
            }
        }
    }
    out
}

fn shown(graph: &Graph, binding: BindingId) -> String {
    for block in &graph.blocks {
        for i in &block.instrs {
            let found = match i {
                crate::ir::Instr::Store {
                    binding: id, name, ..
                } if *id == binding => Some(name),
                crate::ir::Instr::Set {
                    op: crate::ir::Op::Load { binding: id, name },
                    ..
                } if *id == binding => Some(name),
                _ => None,
            };
            if let Some(name) = found {
                return format!("{name}#{}", binding.0);
            }
        }
    }
    format!("#{}", binding.0)
}
