use std::collections::{BTreeSet, HashMap, HashSet};

use lang_check::Ty;
use lang_diagnostics::Span;
use lang_graph::{BlockId, End, Graph, Instr, Op, Reg};
use lang_tree::{BindingId, BindingKind, Resolution};

pub fn owning_names(
    graph: &Graph,
    held: &HashSet<(u32, u32, u32)>,
    params: &[BindingId],
    looking: &BTreeSet<BindingId>,
) -> Vec<BindingId> {
    let mut out = holding_names(graph, held, params);
    out.retain(|b| !looking.contains(b));
    out
}

fn holding_names(
    graph: &Graph,
    held: &HashSet<(u32, u32, u32)>,
    params: &[BindingId],
) -> Vec<BindingId> {
    let mut out = Vec::new();
    for p in params {
        if !out.contains(p) {
            out.push(*p);
        }
    }
    for block in &graph.blocks {
        for i in &block.instrs {
            let Instr::Store {
                binding,
                value,
                name,
                ..
            } = i
            else {
                continue;
            };
            if name == "place" && graph.is_minted(*binding) {
                continue;
            }
            if matches!(op_of(graph, *value), Some(Op::Replace { .. })) {
                continue;
            }
            let Some(at) = made_at(block, *value) else {
                continue;
            };
            if held.contains(&key(at)) && !out.contains(binding) {
                out.push(*binding);
            }
        }
    }
    out
}

pub fn looking_names(
    graph: &Graph,
    held: &HashSet<(u32, u32, u32)>,
    params: &[BindingId],
    resolution: &Resolution,
) -> BTreeSet<BindingId> {
    let mut out = when_params(graph, resolution);
    let holding = holding_names(graph, held, params);
    let empty = lang_graph::placeholders(graph);
    let forks: BTreeSet<BindingId> = graph
        .blocks
        .iter()
        .flat_map(|b| b.instrs.iter())
        .filter_map(|i| match i {
            Instr::Store { binding, name, value, .. }
                if graph.is_minted(*binding)
                    && (name == "branch"
                        || name == "walk"
                        || name == lang_graph::PARKED)
                    || found_param(
                        graph, *binding, *value, resolution,
                    ) =>
            {
                Some(*binding)
            }
            _ => None,
        })
        .collect();
    let mut kept = forks.clone();
    let mut borrowed_base: BTreeSet<BindingId> = holding
        .iter()
        .filter(|b| !forks.contains(b))
        .copied()
        .collect();
    for i in graph.blocks.iter().flat_map(|b| b.instrs.iter()) {
        if let Instr::Set {
            op: Op::Load { binding, .. },
            ..
        } = i
            && !forks.contains(binding)
        {
            borrowed_base.insert(*binding);
        }
    }
    loop {
        let sources: BTreeSet<BindingId> = borrowed_base
            .iter()
            .chain(kept.iter())
            .copied()
            .collect();
        let mut seen = out.clone();
        seen.extend(kept.iter().copied());
        let gone = kept.iter().copied().find(|f| {
            !borrowed_only(graph, *f, &sources, &empty)
                || reads_give(graph, *f, held, &seen)
        });
        match gone {
            Some(f) => {
                kept.remove(&f);
            }
            None => break,
        }
    }
    out.extend(kept);
    out
}

pub fn ref_bindings(
    graph: &Graph,
    types: &HashMap<(u32, u32, u32), Ty>,
) -> BTreeSet<BindingId> {
    let mut out = BTreeSet::new();
    for block in &graph.blocks {
        for instr in &block.instrs {
            let Instr::Store { binding, value, .. } = instr else {
                continue;
            };
            if !matches!(op_of(graph, *value), Some(Op::Field { .. })) {
                continue;
            }
            let Some(at) = made_at(block, *value) else {
                continue;
            };
            if matches!(
                types.get(&key(at)),
                Some(Ty::Ref(_) | Ty::MutRef(_))
            ) {
                out.insert(*binding);
            }
        }
    }
    out
}

fn when_params(
    graph: &Graph,
    resolution: &Resolution,
) -> BTreeSet<BindingId> {
    let empty = lang_graph::placeholders(graph);
    let mut out = BTreeSet::new();
    for (no, block) in graph.blocks.iter().enumerate() {
        let End::Branch { cond, .. } = &block.end else {
            continue;
        };
        let Some(asked) = has_value_of(block, *cond) else {
            continue;
        };
        let kept = block.instrs.iter().enumerate().any(|(at, i)| {
            matches!(i, Instr::Store { value, .. } if *value == asked)
                && !empty.contains(&(BlockId(no as u32), at))
        });
        if !kept {
            continue;
        }
        for i in &block.instrs {
            let Instr::Store { binding, value, .. } = i else {
                continue;
            };
            let inside = block.instrs.iter().any(|j| {
                matches!(j, Instr::Set {
                    dest,
                    op: Op::Inside(of),
                    ..
                } if dest == value && *of == asked)
            });
            let param = resolution
                .binding(*binding)
                .is_some_and(|b| b.kind == BindingKind::BlockParam);
            if inside && param {
                out.insert(*binding);
            }
        }
    }
    out
}

fn found_param(
    graph: &Graph,
    binding: BindingId,
    value: Reg,
    resolution: &Resolution,
) -> bool {
    let param = resolution
        .binding(binding)
        .is_some_and(|b| b.kind == BindingKind::BlockParam);
    param && matches!(op_of(graph, value), Some(Op::Next { .. }))
}

fn has_value_of(block: &lang_graph::Block, cond: Reg) -> Option<Reg> {
    block.instrs.iter().find_map(|i| match i {
        Instr::Set {
            dest,
            op: Op::Present(of),
            ..
        } if *dest == cond => Some(*of),
        _ => None,
    })
}

fn borrowed_only(
    graph: &Graph,
    binding: BindingId,
    sources: &BTreeSet<BindingId>,
    empty: &BTreeSet<(BlockId, usize)>,
) -> bool {
    graph.blocks.iter().enumerate().all(|(no, block)| {
        block.instrs.iter().enumerate().all(|(at, i)| match i {
            Instr::Store {
                binding: to, value, ..
            } if *to == binding => {
                empty.contains(&(BlockId(no as u32), at))
                    || taken_from(graph, *value, sources)
                    || matches!(
                        op_of(graph, *value),
                        Some(Op::Const(c)) if c == "empty"
                    )
            }
            _ => true,
        })
    })
}

fn taken_from(
    graph: &Graph,
    reg: Reg,
    sources: &BTreeSet<BindingId>,
) -> bool {
    match op_of(graph, reg) {
        Some(Op::Load { binding, .. }) => sources.contains(binding),
        Some(
            Op::Inside(base)
            | Op::Field { base, .. }
            | Op::Index { base, .. }
            | Op::Next { source: base, .. },
        ) => taken_from(graph, *base, sources),
        _ => false,
    }
}

fn reads_give(
    graph: &Graph,
    binding: BindingId,
    held: &HashSet<(u32, u32, u32)>,
    looking: &BTreeSet<BindingId>,
) -> bool {
    let returned = returned_regs(graph);
    let to = Taker {
        held,
        returned: &returned,
        looking,
    };
    graph.blocks.iter().flat_map(|b| b.instrs.iter()).any(|i| {
        matches!(i, Instr::Set {
            dest,
            op: Op::Load { binding: read, .. },
            ..
        } if *read == binding
            && (returned.contains(dest)
                || is_given_reg(graph, *dest, binding, &to)))
    })
}

fn op_of(graph: &Graph, reg: Reg) -> Option<&Op> {
    graph.blocks.iter().flat_map(|b| b.instrs.iter()).find_map(
        |i| match i {
            Instr::Set { dest, op, .. } if *dest == reg => Some(op),
            _ => None,
        },
    )
}

pub fn owning_params(
    program: &lang_tree::Program,
    f: &lang_tree::Function,
    resolution: &lang_tree::Resolution,
) -> Vec<BindingId> {
    owning_params_of(program, &f.params, resolution)
}

pub fn owning_params_of(
    program: &lang_tree::Program,
    params: &[lang_tree::Param],
    resolution: &lang_tree::Resolution,
) -> Vec<BindingId> {
    let mut out = Vec::new();
    for p in params {
        if lang_check::owns_param(program, &p.ty) {
            if let Some(id) =
                resolution.declared_at(p.name_span, &p.name)
            {
                out.push(id);
            }
        }
    }
    out
}

pub fn given_reads(
    graph: &Graph,
    held: &HashSet<(u32, u32, u32)>,
    looking: &BTreeSet<BindingId>,
) -> BTreeSet<(BlockId, usize)> {
    let mut out = BTreeSet::new();
    let returned = returned_regs(graph);
    let to = Taker {
        held,
        returned: &returned,
        looking,
    };
    let replaced: BTreeSet<Reg> = graph
        .blocks
        .iter()
        .flat_map(|b| b.instrs.iter())
        .filter_map(|i| match i {
            Instr::Set {
                op: Op::Replace { base, .. },
                ..
            } => Some(*base),
            _ => None,
        })
        .collect();

    for (no, block) in graph.blocks.iter().enumerate() {
        let block_id = BlockId(no as u32);
        for (idx, instr) in block.instrs.iter().enumerate() {
            let Instr::Set {
                dest,
                op: Op::Load { binding, .. },
                span,
            } = instr
            else {
                continue;
            };

            if replaced.contains(dest) {
                out.insert((block_id, idx));
                continue;
            }
            if !held.contains(&key(*span)) {
                continue;
            }

            if is_given_reg(graph, *dest, *binding, &to) {
                out.insert((block_id, idx));
            }
        }
    }
    out.extend(given_step_answers(graph, held, looking));
    out
}

fn given_step_answers(
    graph: &Graph,
    held: &HashSet<(u32, u32, u32)>,
    looking: &BTreeSet<BindingId>,
) -> BTreeSet<(BlockId, usize)> {
    let mut out = BTreeSet::new();
    for (no, block) in graph.blocks.iter().enumerate() {
        for (at, instr) in block.instrs.iter().enumerate() {
            let Instr::Set {
                dest,
                op: Op::Load { binding, .. },
                ..
            } = instr
            else {
                continue;
            };
            let mut seen = BTreeSet::new();
            if !step_answer_owned(
                graph, *binding, held, looking, &mut seen,
            ) {
                continue;
            }
            let taken = graph
                .blocks
                .iter()
                .flat_map(|b| &b.instrs)
                .any(|i| match i {
                    Instr::Set {
                        op:
                            Op::MethodCall {
                                base,
                                name,
                                args,
                            },
                        ..
                    } if *base == *dest && name == "or" => args
                        .first()
                        .is_some_and(|r| new_value(graph, *r)),
                    _ => false,
                },
            );
            if taken {
                out.insert((BlockId(no as u32), at));
            }
        }
    }
    out
}

fn step_answer_owned(
    graph: &Graph,
    binding: BindingId,
    held: &HashSet<(u32, u32, u32)>,
    looking: &BTreeSet<BindingId>,
    seen: &mut BTreeSet<BindingId>,
) -> bool {
    if !seen.insert(binding) {
        return false;
    }
    graph.stepped.iter().any(|s| {
        s.binding == binding
            && s.layer == lang_graph::Layer::Carried
            && source_owned(graph, s.value, held, looking, seen)
    })
}

fn source_owned(
    graph: &Graph,
    reg: Reg,
    held: &HashSet<(u32, u32, u32)>,
    looking: &BTreeSet<BindingId>,
    seen: &mut BTreeSet<BindingId>,
) -> bool {
    let Some((op, span)) = placed_op(graph, reg) else {
        return false;
    };
    match op {
        Op::Load { binding, .. } => {
            if !held.contains(&key(span)) {
                return false;
            }
            if looking.contains(binding) {
                step_answer_owned(graph, *binding, held, looking, seen)
            } else {
                true
            }
        }
        _ => new_value(graph, reg),
    }
}

fn new_value(graph: &Graph, reg: Reg) -> bool {
    match op_of(graph, reg) {
        Some(Op::Call { callee, .. }) => callee != "print",
        Some(Op::CallValue { .. } | Op::FnValue { .. }) => true,
        Some(
            Op::Join(_) | Op::Record { .. } | Op::Variant { .. }
            | Op::List(_),
        ) => true,
        Some(Op::MethodCall { name, .. }) => !matches!(
            name.as_str(),
            "ref"
                | "mut_ref"
                | "get"
                | "first"
                | "last"
                | "at"
                | "len"
                | "is_empty"
                | "has"
                | "push"
                | "put"
                | "find~"
                | "cut~"
                | "back~"
        ),
        _ => false,
    }
}

fn placed_op(graph: &Graph, reg: Reg) -> Option<(&Op, Span)> {
    graph.blocks.iter().flat_map(|b| &b.instrs).find_map(|i| match i {
        Instr::Set { dest, op, span }
            if *dest == reg =>
        {
            Some((op, *span))
        }
        _ => None,
    })
}

pub fn given_parts(
    graph: &Graph,
    held: &HashSet<(u32, u32, u32)>,
    looking: &BTreeSet<BindingId>,
) -> HashSet<u32> {
    let mut out = HashSet::new();
    let returned = returned_regs(graph);
    let to = Taker {
        held,
        returned: &returned,
        looking,
    };
    for block in &graph.blocks {
        for instr in &block.instrs {
            let Instr::Set { dest, op, .. } = instr else {
                continue;
            };
            let part = match op {
                Op::Field { .. }
                | Op::Index { .. }
                | Op::Next { .. } => true,
                Op::MethodCall { name, .. } => matches!(
                    name.as_str(),
                    "get" | "first" | "last" | "at"
                ),
                _ => false,
            };
            if part && flows_out(graph, *dest, &to) {
                out.insert(dest.0);
            }
        }
    }
    out
}

fn returned_regs(graph: &Graph) -> BTreeSet<Reg> {
    graph
        .blocks
        .iter()
        .filter_map(|b| match b.end {
            lang_graph::End::Return(Some(r)) => Some(r),
            _ => None,
        })
        .collect()
}

fn flows_out(graph: &Graph, reg: Reg, to: &Taker<'_>) -> bool {
    if to.returned.contains(&reg) {
        return true;
    }
    for block in &graph.blocks {
        for instr in &block.instrs {
            if let Instr::Set {
                dest,
                op: Op::MethodCall { base, name, .. },
                ..
            } = instr
            {
                let asks = matches!(name.as_str(), "or" | "or_stop");
                if *base == reg && asks {
                    return flows_out(graph, *dest, to);
                }
            }
        }
    }
    let nobody = BindingId(u32::MAX);
    is_given_reg(graph, reg, nobody, to)
}

struct Taker<'a> {
    held: &'a HashSet<(u32, u32, u32)>,
    returned: &'a BTreeSet<Reg>,
    looking: &'a BTreeSet<BindingId>,
}

fn carries_only_absence(graph: &Graph, binding: BindingId, reg: Reg) -> bool {
    let part = matches!(
        op_of(graph, reg),
        Some(Op::Field { .. } | Op::Index { .. })
    );
    if !part {
        return false;
    }
    let carried = graph.stepped.iter().any(|s| {
        s.binding == binding
            && s.value == reg
            && s.layer == lang_graph::Layer::Carried
    });
    carried
        && graph.stepped.iter().any(|s| {
            s.binding == binding && s.layer == lang_graph::Layer::Produced
        })
}

fn is_given_reg(
    graph: &Graph,
    reg: Reg,
    src_binding: BindingId,
    to: &Taker<'_>,
) -> bool {
    for b in &graph.blocks {
        for i in &b.instrs {
            match i {
                Instr::Store { binding, value, .. }
                    if *value == reg
                        && *binding != src_binding
                        && !to.looking.contains(binding)
                        && !carries_only_absence(graph, *binding, reg) =>
                {
                    return true;
                }
                Instr::Set { dest, op, span } => match op {
                    Op::Call { callee, args }
                        if args.iter().enumerate().any(|(i, r)| {
                            *r == reg
                                && !lang_check::builtin_reads(callee, i)
                        }) =>
                    {
                        return true;
                    }
                    Op::CallValue { args, .. } if args.contains(&reg) => return true,
                    Op::MethodCall { base, name, args } => {
                        if (*base == reg || args.contains(&reg))
                            && matches!(
                                name.as_str(),
                                "or" | "or_stop"
                            )
                        {
                            return flows_out(graph, *dest, to);
                        }
                        if args.contains(&reg) {
                            if !matches!(
                                name.as_str(),
                                "len"
                                    | "is_empty"
                                    | "get"
                                    | "keys"
                                    | "copy"
                                    | "ref"
                                    | "mut_ref"
                                    | "find~"
                                    | "cut~"
                            ) {
                                return true;
                            }
                        }
                    }
                    Op::List(elements) if elements.contains(&reg) => {
                        return true;
                    }
                    Op::Create { args, .. } | Op::Message { args, .. }
                        if args.contains(&reg) =>
                    {
                        return true;
                    }
                    Op::FnValue { captured, .. }
                        if captured.contains(&reg) =>
                    {
                        return true;
                    }
                    Op::Record { fields, .. }
                    | Op::Variant { fields, .. }
                        if fields.iter().any(|(_, r)| *r == reg) =>
                    {
                        return true;
                    }
                    Op::Replace { value, path, .. }
                        if *value == reg
                            || path.contains(
                                &lang_graph::Part::Index(reg),
                            ) =>
                    {
                        return true;
                    }
                    Op::Inside(base)
                        if *base == reg
                            && to.held.contains(&key(*span))
                            && flows_out(graph, *dest, to) =>
                    {
                        return true;
                    }
                    _ => {}
                },
                _ => {}
            }
        }
    }
    false
}

fn made_at(block: &lang_graph::Block, place: Reg) -> Option<Span> {
    block.instrs.iter().find_map(|i| match i {
        Instr::Set { dest, span, .. } if *dest == place => Some(*span),
        _ => None,
    })
}

fn key(at: Span) -> (u32, u32, u32) {
    (at.file, at.start, at.end)
}
