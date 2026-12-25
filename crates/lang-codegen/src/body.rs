use std::collections::{HashMap, HashSet};
use std::num::NonZeroU32;

use inkwell::basic_block::BasicBlock;
use inkwell::builder::Builder;
use inkwell::context::Context;
use inkwell::intrinsics::Intrinsic;
use inkwell::module::{Linkage, Module};
use inkwell::types::{BasicTypeEnum, StructType};
use inkwell::values::{
    BasicValue, BasicValueEnum, FunctionValue, GlobalValue, IntValue,
    PhiValue, PointerValue, StructValue,
};
use inkwell::{
    AddressSpace, AtomicOrdering, AtomicRMWBinOp, IntPredicate,
};
use lang_trap::Reason;
use lang_tree::text_show::{CHAR_QUOTE, Depth, STRING_QUOTE};

mod cell;
mod cell_clone;
mod closure;
mod quoted;

pub use cell::CellMessage;

use crate::{
    FileText, Form, Held, Inner, Kind, Planned, Refusal, Signature,
    Sites, Ungenerated, shape_of,
};

fn read_regs(graph: &lang_graph::Graph) -> HashSet<u32> {
    let mut read = HashSet::new();
    for block in &graph.blocks {
        for instr in &block.instrs {
            match instr {
                lang_graph::Instr::Set { op, .. } => {
                    read.extend(op.operands().iter().map(|r| r.0));
                }
                lang_graph::Instr::Store { value, .. } => {
                    read.insert(value.0);
                }
            }
        }
        match &block.end {
            lang_graph::End::Branch { cond, .. } => {
                read.insert(cond.0);
            }
            lang_graph::End::Return(Some(r)) => {
                read.insert(r.0);
            }
            _ => {}
        }
    }
    read
}

fn walk_positions(graph: &lang_graph::Graph) -> Vec<u32> {
    let mut names = HashMap::new();
    let mut asked = Vec::new();
    for block in &graph.blocks {
        for instr in &block.instrs {
            if let lang_graph::Instr::Set { dest, op, .. } = instr {
                match op {
                    lang_graph::Op::Load { binding, .. } => {
                        names.insert(dest.0, binding.0);
                    }
                    lang_graph::Op::More { at, .. } => {
                        asked.push(at.0);
                    }
                    _ => {}
                }
            }
        }
    }
    let mut positions: Vec<u32> = asked
        .iter()
        .filter_map(|at| names.get(at).copied())
        .collect();
    positions.sort_unstable();
    positions.dedup();
    positions
}

fn streamed(graph: &lang_graph::Graph) -> HashSet<u32> {
    let mut joins = HashSet::new();
    for block in &graph.blocks {
        for instr in &block.instrs {
            if let lang_graph::Instr::Set {
                dest,
                op: lang_graph::Op::Join(_),
                ..
            } = instr
            {
                joins.insert(dest.0);
            }
        }
    }
    if joins.is_empty() {
        return HashSet::new();
    }
    let mut reads: HashMap<u32, Vec<(usize, usize)>> = HashMap::new();
    for (b_idx, block) in graph.blocks.iter().enumerate() {
        for (i_idx, instr) in block.instrs.iter().enumerate() {
            let operands = match instr {
                lang_graph::Instr::Set { op, .. } => op.operands(),
                lang_graph::Instr::Store { value, .. } => vec![*value],
            };
            for r in operands {
                if joins.contains(&r.0) {
                    reads.entry(r.0).or_default().push((b_idx, i_idx));
                }
            }
        }
        let end_operands = match &block.end {
            lang_graph::End::Goto(_)
            | lang_graph::End::Stop
            | lang_graph::End::Return(None) => vec![],
            lang_graph::End::Branch { cond, .. } => vec![*cond],
            lang_graph::End::Return(Some(r)) => vec![*r],
        };
        for r in end_operands {
            if joins.contains(&r.0) {
                reads
                    .entry(r.0)
                    .or_default()
                    .push((b_idx, usize::MAX));
            }
        }
    }
    let mut out = HashSet::new();
    for (b_idx, block) in graph.blocks.iter().enumerate() {
        for (i_idx, instr) in block.instrs.iter().enumerate() {
            if let lang_graph::Instr::Set {
                dest,
                op: lang_graph::Op::Join(_),
                ..
            } = instr
            {
                if let Some(r_list) = reads.get(&dest.0) {
                    if r_list.len() == 1 {
                        let (read_b, read_i) = r_list[0];
                        let same_block_after = read_b == b_idx
                            && read_i < block.instrs.len()
                            && read_i > i_idx;
                        if same_block_after {
                            if let lang_graph::Instr::Set {
                                op:
                                    lang_graph::Op::Call {
                                        callee,
                                        args,
                                    },
                                ..
                            } = &block.instrs[read_i]
                            {
                                if callee == "print"
                                    && args.as_slice()
                                        == [lang_graph::Reg(dest.0)]
                                {
                                    out.insert(dest.0);
                                }
                            }
                        }
                    }
                }
            }
        }
    }
    out
}

fn is_question(name: &str) -> bool {
    name == "neg" || lang_tree::BinOp::from_method(name).is_some()
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct EnvField {
    pub binding: u32,
    pub kind: Kind,
}

pub struct Body<'a> {
    pub signature: &'a Signature,
    pub graph: &'a lang_graph::Graph,
    pub places: &'a HashMap<u32, Kind>,
    pub names: &'a HashMap<u32, Kind>,
    pub params: &'a [u32],
    pub freeing: &'a [lang_graph::Freed],
    pub injected: &'a HashMap<u32, Kind>,
    pub stepped: &'a HashMap<(u32, u32), (lang_graph::Layer, Kind)>,
    pub held: &'a HashMap<u32, Held>,
    pub held_places: &'a HashMap<u32, Held>,
    pub behind: &'a HashMap<u32, Held>,
    pub pointee_kinds: &'a HashMap<u32, Kind>,
    pub function_places: &'a HashMap<u32, Signature>,
    pub shapes: &'a [crate::Shape],
    pub handle_shapes: &'a HashMap<u32, u32>,
    pub cell_states: &'a HashMap<u32, u32>,
    pub cell_messages: &'a HashMap<u32, CellMessage>,
    pub atomic_state: Option<(u32, bool)>,
    pub const_places: &'a HashMap<u32, crate::ConstLit>,
    pub defaults: &'a HashMap<u32, Vec<(u32, crate::ConstLit)>>,
    pub routine_kind: &'static str,
    pub receiver_id: Option<u32>,
    pub map_types: &'a HashMap<u32, (Kind, Kind)>,
    pub list_types: &'a HashMap<u32, Kind>,
    pub arena_costs: &'a HashMap<u32, u64>,
    pub given: &'a HashSet<u32>,
    pub forms: &'a HashMap<u32, crate::Form>,
    pub env: Option<&'a [EnvField]>,
}

struct Writing<'a, 'c> {
    context: &'c Context,
    builder: Builder<'c>,
    module: &'a Module<'c>,
    body: &'a Body<'a>,
    blocks: Vec<BasicBlock<'c>>,
    tails: Vec<BasicBlock<'c>>,
    edges: HashMap<(u32, u32), BasicBlock<'c>>,
    slots: HashMap<u32, PointerValue<'c>>,
    values: Vec<HashMap<u32, BasicValueEnum<'c>>>,
    phis: HashMap<(usize, u32), PhiValue<'c>>,
    out: HashMap<u32, BasicValueEnum<'c>>,
    map_slots: HashMap<u32, PointerValue<'c>>,
    at: usize,
    freed: usize,
    sites: &'a Sites<'a>,
    table: Option<PointerValue<'c>>,
    site: Option<(u32, u32, u32)>,
    scratch: PointerValue<'c>,
    streamed: HashSet<u32>,
    soft: std::cell::RefCell<Option<Vec<(IntValue<'c>, Reason)>>>,
    sink: std::cell::Cell<Option<PointerValue<'c>>>,
    read: HashSet<u32>,
    walks: HashMap<u32, PointerValue<'c>>,
    arenas: HashMap<u32, u32>,
    env_slot: Option<PointerValue<'c>>,
    env_fields: HashMap<u32, (u64, Kind)>,
}

pub fn define<'c>(
    context: &'c Context,
    module: &Module<'c>,
    body: &Body,
    sites: &Sites,
    table: Option<PointerValue<'c>>,
) -> Result<(), Ungenerated> {
    let name = body.signature.name.clone();
    let refuse = |why: &str| Ungenerated {
        name: name.clone(),
        why: why.to_string(),
        kind: Refusal::Internal,
        at: None,
    };
    let entry = module
        .get_function(&name)
        .ok_or(refuse("no signature in the module"))?;
    let function = if body.atomic_state.is_some() {
        module.add_function(
            &format!("{name}$turn"),
            entry.get_type(),
            Some(Linkage::Private),
        )
    } else {
        entry
    };
    if name.contains('$') {
        function.set_linkage(Linkage::Private);
    }
    let builder = context.create_builder();

    let blocks: Vec<BasicBlock> = (0..body.graph.blocks.len())
        .map(|no| {
            context.append_basic_block(function, &format!("b{no}"))
        })
        .collect();

    builder.position_at_end(blocks[0]);
    let addressable = addressable_names(body);
    let edge_drops: HashSet<_> = body.freeing.iter()
        .filter_map(|f| {
            matches!(f.at, lang_graph::Where::OnEdge(..)).then_some(f.binding.0)
        })
        .collect();
    let mut slots = HashMap::new();
    let mut names: Vec<_> = body.names.iter().collect();
    names.sort_by_key(|(id, _)| **id);
    for (id, kind) in names {
        if !addressable.contains(id) {
            continue;
        }
        let unit = context.i8_type().into();
        let shown = Some(unit)
            .filter(|_| *kind == Kind::Unit)
            .or_else(|| shape_of(context, *kind, body.shapes))
            .ok_or(Ungenerated {
                kind: Refusal::Form,
                ..refuse("the type of a local name is not generated")
            })?;
        let slot = builder
            .build_alloca(shown, &format!("n{id}"))
            .map_err(|_| refuse("no slot was found for the name"))?;
        if edge_drops.contains(id) && !body.params.contains(id) {
            builder.build_store(slot, shown.const_zero())
                .map_err(|_| refuse("empty value did not fit its \
                                     slot"))?;
        }
        slots.insert(*id, slot);
    }
    let widest = body
        .places
        .values()
        .chain(body.names.values())
        .map(|k| crate::kind_size(*k, body.shapes))
        .max()
        .unwrap_or(0)
        .max(32);
    let scratch = builder
        .build_alloca(context.i8_type().array_type(widest), "scratch")
        .map_err(|_| refuse("no scratch memory"))?;
    let mut walks = HashMap::new();
    for pos in walk_positions(body.graph) {
        let slot = builder
            .build_alloca(context.i64_type(), &format!("long{pos}"))
            .map_err(|_| refuse("no slot for the walk length"))?;
        walks.insert(pos, slot);
    }
    let mut values: Vec<HashMap<u32, BasicValueEnum>> =
        (0..body.graph.blocks.len())
            .map(|_| HashMap::new())
            .collect();
    let mut env_slot = None;
    let mut env_fields = HashMap::new();
    if let Some(fields) = body.env {
        let ptr = context.ptr_type(AddressSpace::default());
        let param = function
            .get_nth_param(0)
            .ok_or(refuse("a closure has no environment"))?;
        let slot = builder
            .build_alloca(ptr, "env")
            .map_err(|_| refuse("no slot for the environment"))?;
        builder
            .build_store(slot, param)
            .map_err(|_| refuse("environment did not fit its slot"))?;
        env_slot = Some(slot);
        let offsets = closure::field_offsets(
            std::iter::once(Kind::Handle)
                .chain(fields.iter().map(|f| f.kind)),
            body.shapes,
        )
        .skip(1);
        for (at, field) in offsets.zip(fields) {
            env_fields.insert(field.binding, (at, field.kind));
        }
    }
    let skip = usize::from(body.env.is_some());
    for (at, got) in function.get_param_iter().enumerate().skip(skip) {
        let id = body
            .params
            .get(at - skip)
            .ok_or(refuse("argument without a binding"))?;
        match slots.get(id) {
            Some(slot) => {
                builder.build_store(*slot, got).map_err(|_| {
                    refuse("argument did not fit its slot")
                })?;
            }
            None => {
                values[0].insert(*id, got);
            }
        }
    }

    let arenas = arena_regions(body.graph);
    let exits = arena_exits(body.graph, &arenas);
    let edges = split_edges(context, function, body.freeing, &exits);

    let mut writing = Writing {
        context,
        builder,
        module,
        body,
        tails: blocks.to_vec(),
        blocks,
        edges,
        slots,
        values,
        phis: HashMap::new(),
        out: HashMap::new(),
        map_slots: HashMap::new(),
        at: 0,
        freed: 0,
        sites,
        table,
        site: None,
        scratch,
        soft: std::cell::RefCell::new(None),
        sink: std::cell::Cell::new(None),
        read: read_regs(body.graph),
        streamed: streamed(body.graph),
        walks,
        arenas,
        env_slot,
        env_fields,
    };
    for binding in writing.named(lang_graph::Where::Entry) {
        writing.free(binding)?;
    }
    for no in 0..body.graph.blocks.len() {
        writing.block(no)?;
    }
    writing.edges_done()?;
    writing.finish_phis()?;
    if writing.freed != body.freeing.len() {
        return Err(refuse("a release was named but not placed"));
    }
    if let Some((state, writes)) = body.atomic_state {
        writing.atomic_wrapper(entry, function, state, writes)?;
    }
    Ok(())
}

fn addressable_names(body: &Body) -> HashSet<u32> {
    let mut out = HashSet::new();
    out.extend(arena_regions(body.graph).values().copied());

    for block in &body.graph.blocks {
        for instr in &block.instrs {
            let lang_graph::Instr::Set {
                dest,
                op: lang_graph::Op::Load { binding, .. },
                ..
            } = instr
            else {
                continue;
            };
            let needed = body.graph.blocks.iter().any(|other| {
                other.instrs.iter().any(|candidate| {
                    let lang_graph::Instr::Set { op, .. } = candidate
                    else {
                        return false;
                    };
                    match op {
                        lang_graph::Op::Field { base, .. } => {
                            *base == *dest
                        }
                        lang_graph::Op::Index { base, .. } => {
                            *base == *dest
                        }
                        lang_graph::Op::Inside(base) => *base == *dest,
                        lang_graph::Op::MethodCall { base, .. } => {
                            *base == *dest
                        }
                        lang_graph::Op::Unary {
                            op:
                                lang_tree::UnOp::Addr
                                | lang_tree::UnOp::AddrMut,
                            value,
                        } => *value == *dest,
                        _ => false,
                    }
                })
            });
            if needed {
                out.insert(binding.0);
            }
        }
    }
    out
}

fn predecessors(
    graph: &lang_graph::Graph,
    to: lang_graph::BlockId,
) -> Vec<lang_graph::BlockId> {
    let mut out = Vec::new();
    for (no, _block) in graph.blocks.iter().enumerate() {
        if graph.after(lang_graph::BlockId(no as u32)).contains(&to) {
            out.push(lang_graph::BlockId(no as u32));
        }
    }
    out
}

impl<'a, 'c> Writing<'a, 'c> {
    fn refuse(&self, why: String) -> Ungenerated {
        Ungenerated {
            name: self.body.signature.name.clone(),
            why,
            kind: Refusal::Internal,
            at: self.site,
        }
    }

    fn unsupported(&self, why: String) -> Ungenerated {
        Ungenerated {
            name: self.body.signature.name.clone(),
            why,
            kind: Refusal::Form,
            at: self.site,
        }
    }

    fn block(&mut self, no: usize) -> Result<(), Ungenerated> {
        self.builder.position_at_end(self.blocks[no]);
        self.at = no;
        self.phis_at(no)?;
        let block = &self.body.graph.blocks[no];
        for (at, instr) in block.instrs.iter().enumerate() {
            self.instr(instr)?;
            self.freeing_after(at)?;
        }
        let tail = self.builder.get_insert_block().ok_or_else(|| {
            self.refuse("no block under the cursor".into())
        })?;
        self.tails[no] = tail;
        self.end(&block.end)
    }

    fn instr(
        &mut self,
        instr: &lang_graph::Instr,
    ) -> Result<(), Ungenerated> {
        match instr {
            lang_graph::Instr::Store { binding, value, .. } => {
                self.site = None;
                let slot = self.slots.get(&binding.0).copied();
                let mut got = self.raw(*value)?;
                let dest_k = self.body.names.get(&binding.0).copied();
                let val_k = self.body.places.get(&value.0).copied();
                let step =
                    self.body.stepped.get(&(binding.0, value.0));
                if let (Some(&(layer, sk)), Some(dk), Some(vk)) =
                    (step, dest_k, val_k)
                {
                    got = self.step_value(got, vk, layer, sk)?;
                    got = self.layered(got, sk, dk)?;
                } else if let (Some(dk), Some(vk)) = (dest_k, val_k) {
                    got = self.assignment_value(got, vk, dk)?;
                }
                if let (Some(Kind::Int { bits: 64, .. }), Some(vk)) =
                    (dest_k, val_k)
                {
                    if matches!(vk, Kind::Maybe(_)) {
                        got = self.cause_of(got, vk)?;
                    }
                }
                match slot {
                    Some(slot) => {
                        let fit = |why: &str| self.refuse(why.into());
                        self.builder.build_store(slot, got).map_err(
                            |_| fit("store did not fit"),
                        )?;
                    }
                    None => self.write_name(binding.0, got),
                }
            }
            lang_graph::Instr::Set { dest, op, span } => {
                self.site = Some((span.file, span.start, span.end));
                if let lang_graph::Op::Join(pieces) = op {
                    if self.streamed.contains(&dest.0) {
                        for p in pieces {
                            match p {
                                lang_graph::Piece::Text(s) => {
                                    self.write_text_literal(s)?;
                                }
                                lang_graph::Piece::Value(r) => {
                                    self.write_piece(*r)?;
                                    self.drop_temporary_if_needed(*r)?;
                                }
                            }
                        }
                        self.line_end()?;
                        let zero =
                            self.context.i64_type().const_zero();
                        self.out.insert(dest.0, zero.into());
                        return Ok(());
                    }
                }
                let kind = *self.body.places.get(&dest.0).ok_or(
                    self.refuse(format!(
                        "slot r{} has unknown kind",
                        dest.0
                    )),
                )?;
                let made = match self.body.injected.get(&dest.0) {
                    Some(inner) => {
                        let value =
                            Some(self.value_of(dest, op, *inner)?);
                        let flag = self.context.bool_type();
                        let yes = flag.const_int(1, false);
                        self.optional_value(kind, yes, value, None)?
                    }
                    None => self.value_of(dest, op, kind)?,
                };
                self.out.insert(dest.0, made);
                if let lang_graph::Op::Binary { left, right, .. } = op
                {
                    self.drop_temporary_if_needed(*left)?;
                    if right != left {
                        self.drop_temporary_if_needed(*right)?;
                    }
                }
                if !self.read.contains(&dest.0) {
                    self.drop_temporary_if_needed(*dest)?;
                }
            }
        }
        Ok(())
    }

    fn got(
        &self,
        reg: lang_graph::Reg,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let raw = self.raw(reg)?;
        if self.handle_ref(reg) {
            let ptr = self.context.ptr_type(AddressSpace::default());
            self.load_at(raw.into_pointer_value(), 0, ptr.into())
        } else {
            Ok(raw)
        }
    }

    fn raw(
        &self,
        reg: lang_graph::Reg,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        self.out.get(&reg.0).copied().ok_or(
            self.refuse(format!("slot r{} is not computed", reg.0)),
        )
    }

    fn handle_ref(&self, reg: lang_graph::Reg) -> bool {
        self.body.places.get(&reg.0) == Some(&Kind::Handle)
            && self.body.pointee_kinds.get(&reg.0)
                == Some(&Kind::Handle)
            && matches!(
                self.body.forms.get(&reg.0),
                Some(Form::List(_) | Form::Map(..) | Form::Object(_))
            )
    }

    fn text_handle(
        &self,
        reg: lang_graph::Reg,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let value = self.got(reg)?;
        if self.body.places.get(&reg.0) != Some(&Kind::Handle)
            || self.body.pointee_kinds.get(&reg.0) != Some(&Kind::Text)
        {
            return Ok(value);
        }
        let ptr = self.context.ptr_type(AddressSpace::default());
        self.load_at(value.into_pointer_value(), 0, ptr.into())
    }

    fn assignment_value(
        &self,
        value: BasicValueEnum<'c>,
        from: Kind,
        to: Kind,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        match (from, to) {
            (Kind::Maybe(_), Kind::Maybe(_)) if from != to => {
                self.absence_as(value, from, to)
            }
            (_, Kind::Maybe(_)) if from != to => {
                let yes = self.context.bool_type().const_int(1, false);
                self.optional_value(to, yes, Some(value), None)
            }
            _ => Ok(value),
        }
    }

    fn read_name(
        &self,
        binding: u32,
        kind: Kind,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        if let Some((at, field_kind)) = self.env_fields.get(&binding) {
            let slot = self.env_slot.ok_or_else(|| {
                self.refuse("capture without an environment".into())
            })?;
            let ptr = self.context.ptr_type(AddressSpace::default());
            let env = self
                .builder
                .build_load(ptr, slot, "")
                .map_err(|_| self.refuse("env load failed".into()))?
                .into_pointer_value();
            let shown = shape_of(self.context, *field_kind, self.body.shapes)
                .ok_or_else(|| {
                    self.refuse("capture kind did not fit".into())
                })?;
            return closure::load_at(
                self.context,
                &self.builder,
                env,
                *at,
                shown,
            )
            .ok_or_else(|| {
                self.refuse("capture load failed".into())
            });
        }
        if let Some(slot) = self.slots.get(&binding) {
            let shown = shape_of(self.context, kind, self.body.shapes)
                .ok_or(self.refuse("read kind did not fit".into()))?;
            return self
                .builder
                .build_load(shown, *slot, "")
                .map_err(|_| self.refuse("load failed".into()));
        }
        self.values[self.at].get(&binding).copied().ok_or_else(|| {
            self.refuse(format!("name {binding} has no current value"))
        })
    }

    fn write_name(&mut self, binding: u32, value: BasicValueEnum<'c>) {
        self.values[self.at].insert(binding, value);
    }

    fn phis_at(&mut self, no: usize) -> Result<(), Ungenerated> {
        let to = lang_graph::BlockId(no as u32);
        let joined = !predecessors(self.body.graph, to).is_empty();
        if !joined && no == 0 {
            return Ok(());
        }
        let mut names: Vec<u32> = self
            .body
            .names
            .keys()
            .filter(|id| !self.slots.contains_key(id))
            .copied()
            .collect();
        names.sort_unstable();
        for id in names {
            let kind = self.body.names[&id];
            let shown = if kind == Kind::Unit {
                self.context.i8_type().into()
            } else {
                shape_of(self.context, kind, self.body.shapes).ok_or(
                    self.refuse(
                        "the type of a local name is not generated"
                            .into(),
                    ),
                )?
            };
            let phi = self
                .builder
                .build_phi(shown, &format!("n{id}"))
                .map_err(|_| self.refuse("phi did not fit".into()))?;
            self.phis.insert((no, id), phi);
            self.values[no].insert(id, phi.as_basic_value());
        }
        Ok(())
    }

    fn finish_phis(&mut self) -> Result<(), Ungenerated> {
        let mut keys: Vec<(usize, u32)> =
            self.phis.keys().copied().collect();
        keys.sort();
        for (to, binding) in keys {
            let phi = self.phis[&(to, binding)];
            let kind = self.body.names.get(&binding).copied().ok_or(
                self.refuse("no kind for the phi name".into()),
            )?;
            let zero = if kind == Kind::Unit {
                self.context.i8_type().const_zero().into()
            } else {
                shape_of(self.context, kind, self.body.shapes)
                    .ok_or(self.refuse("phi kind did not fit".into()))?
                    .const_zero()
            };
            let to = lang_graph::BlockId(to as u32);
            for from in predecessors(self.body.graph, to) {
                let incoming = match self.edges.get(&(from.0, to.0)) {
                    Some(edge) => *edge,
                    None => self.tails[from.0 as usize],
                };
                let value = self.values[from.0 as usize]
                    .get(&binding)
                    .copied()
                    .unwrap_or(zero);
                phi.add_incoming(&[(&value, incoming)]);
            }
        }
        Ok(())
    }

    fn whole(
        &self,
        reg: lang_graph::Reg,
    ) -> Result<IntValue<'c>, Ungenerated> {
        self.got(reg)?.try_into().map_err(|_| {
            self.refuse(format!("r{} is not an integer", reg.0))
        })
    }

    fn part_address(
        &self,
        reg: lang_graph::Reg,
    ) -> Result<Option<PointerValue<'c>>, Ungenerated> {
        use lang_graph::Op;
        let i8_t = self.context.i8_type();
        let i64_t = self.context.i64_type();
        match self.defining(reg) {
            Some(Op::Load { .. }) if self.handle_ref(reg) => {
                Ok(Some(self.raw(reg)?.into_pointer_value()))
            }
            Some(Op::Load { binding, .. }) => {
                if let Some((at, _)) = self.env_fields.get(&binding.0) {
                    let slot = self.env_slot.ok_or_else(|| {
                        self.refuse(
                            "capture without an environment".into(),
                        )
                    })?;
                    let ptr_t =
                        self.context.ptr_type(AddressSpace::default());
                    let env = self
                        .builder
                        .build_load(ptr_t, slot, "")
                        .map_err(|_| {
                            self.refuse("env load failed".into())
                        })?
                        .into_pointer_value();
                    let off = i64_t.const_int(*at, false);
                    let place = unsafe {
                        self.builder
                            .build_gep(i8_t, env, &[off], "")
                            .map_err(|_| self.refuse("gep \
                                                      failed".into()))?
                    };
                    return Ok(Some(place));
                }
                self.slots
                    .get(&binding.0)
                    .copied()
                    .map(Some)
                    .ok_or_else(|| {
                        self.refuse("name of the part has no \
                                     slot".into())
                    })
            }
            Some(Op::Index { base, .. }) if self.is_map(*base) => {
                Ok(self.map_slots.get(&reg.0).copied())
            }
            Some(Op::Index { base, at }) => {
                let hdr = self.got(*base)?.into_pointer_value();
                let ptr_t =
                    self.context.ptr_type(AddressSpace::default());
                let items_at = unsafe {
                    self.builder
                        .build_gep(
                            i8_t,
                            hdr,
                            &[i64_t.const_int(16, false)],
                            "",
                        )
                        .map_err(|_| {
                            self.refuse("gep failed".into())
                        })?
                };
                let items = self
                    .builder
                    .build_load(ptr_t, items_at, "")
                    .map_err(|_| self.refuse("load failed".into()))?
                    .into_pointer_value();
                let idx_v = self.whole(*at)?;
                let idx = self.widen(idx_v, i64_t, self.is_signed(*at))?;
                let step =
                    i64_t.const_int(self.elem_bytes(*base)?, false);
                let off = self
                    .builder
                    .build_int_mul(idx, step, "")
                    .map_err(|_| self.refuse("mul failed".into()))?;
                let slot = unsafe {
                    self.builder
                        .build_gep(i8_t, items, &[off], "")
                        .map_err(|_| self.refuse("gep failed".into()))?
                };
                Ok(Some(slot))
            }
            Some(Op::Unary {
                op: lang_tree::UnOp::Deref,
                value,
            }) => Ok(Some(self.got(*value)?.into_pointer_value())),
            Some(Op::Field { base, name }) => {
                let base_k =
                    self.body.places.get(&base.0).copied();
                let (id, outer) = match base_k {
                    Some(Kind::Record(id)) => {
                        let Some(outer) = self.part_address(*base)?
                        else {
                            return Ok(None);
                        };
                        (id, outer)
                    }
                    Some(Kind::Handle) => {
                        let Some(&id) =
                            self.body.handle_shapes.get(&base.0)
                        else {
                            return Ok(None);
                        };
                        let outer =
                            self.got(*base)?.into_pointer_value();
                        (id, outer)
                    }
                    _ => return Ok(None),
                };
                let shape =
                    self.body.shapes.get(id as usize).ok_or_else(
                        || self.refuse("unknown shape".into()),
                    )?;
                let idx =
                    shape.field_index(name).ok_or_else(|| {
                        self.refuse("no such field".into())
                    })?;
                if shape.boxed.get(idx) == Some(&true) {
                    return Err(self.unsupported(
                        "address of a boxed field".into(),
                    ));
                }
                let shown = shape_of(
                    self.context,
                    Kind::Record(id),
                    self.body.shapes,
                )
                .ok_or_else(|| self.refuse("no record type".into()))?
                .into_struct_type();
                self.builder
                    .build_struct_gep(shown, outer, idx as u32, "")
                    .map(Some)
                    .map_err(|_| self.refuse("gep failed".into()))
            }
            Some(Op::Inside(held)) => {
                let Some(outer) = self.part_address(*held)? else {
                    return Ok(None);
                };
                let kind = *self.body.places.get(&held.0).ok_or_else(
                    || self.refuse("optional of unknown kind".into()),
                )?;
                let shown = shape_of(
                    self.context,
                    kind,
                    self.body.shapes,
                )
                .ok_or_else(|| self.refuse("no optional type".into()))?
                .into_struct_type();
                self.builder
                    .build_struct_gep(shown, outer, 1, "")
                    .map(Some)
                    .map_err(|_| self.refuse("gep failed".into()))
            }
            _ => Ok(None),
        }
    }

    fn value_of(
        &mut self,
        dest: &lang_graph::Reg,
        op: &lang_graph::Op,
        kind: Kind,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        match op {
            lang_graph::Op::Const(text) if kind == Kind::Text => {
                self.literal(text)
            }
            lang_graph::Op::Const(text) => self.constant(text, kind),
            lang_graph::Op::Load { binding, .. } => {
                self.read_name(binding.0, kind)
            }
            lang_graph::Op::Unary {
                op: lang_tree::UnOp::Neg,
                value,
            } if self.decimal(*value) => self.dec_neg(*value),
            lang_graph::Op::Unary {
                op: lang_tree::UnOp::Neg,
                value,
            } if self.float(*value) => self.float_neg(*value),
            lang_graph::Op::Unary {
                op: lang_tree::UnOp::Addr | lang_tree::UnOp::AddrMut,
                value,
            } if kind == Kind::Int {
                bits: 64,
                signed: false,
            } =>
            {
                self.got(*value)
            }
            lang_graph::Op::Unary {
                op: lang_tree::UnOp::Addr | lang_tree::UnOp::AddrMut,
                value,
            } => {
                let ptr = self.part_address(*value)?.ok_or_else(
                    || self.refuse("place has no address".into()),
                )?;
                Ok(ptr.into())
            }
            lang_graph::Op::Unary {
                op: lang_tree::UnOp::Deref,
                value,
            } => {
                let ptr = self.got(*value)?.into_pointer_value();
                let ty = shape_of(self.context, kind, self.body.shapes)
                    .ok_or_else(|| {
                        self.refuse("deref type not generated".into())
                    })?;
                let got = self
                    .builder
                    .build_load(ty, ptr, "")
                    .map_err(|_| {
                        self.refuse("deref load failed".into())
                    })?;
                if let Some(i) = got.as_instruction_value() {
                    let _ = i.set_alignment(1);
                }
                Ok(got)
            }
            lang_graph::Op::Unary { op, value } => {
                let got = self.whole(*value)?;
                let made = match op {
                    lang_tree::UnOp::Neg => {
                        let signed = matches!(
                            kind,
                            Kind::Int { signed: true, .. }
                        );
                        let zero = got.get_type().const_zero();
                        return self.binary(
                            lang_tree::BinOp::Sub,
                            zero,
                            got,
                            signed,
                        );
                    }
                    lang_tree::UnOp::Not => {
                        self.builder.build_not(got, "")
                    }
                    lang_tree::UnOp::Addr
                    | lang_tree::UnOp::AddrMut
                    | lang_tree::UnOp::Deref => unreachable!(),
                };
                made.map(Into::into).map_err(|_| {
                    self.refuse("unary did not fit".into())
                })
            }
            lang_graph::Op::Binary { op, left, right }
                if self.decimal(*left) || self.decimal(*right) =>
            {
                self.dec_binary(*op, *left, *right)
            }
            lang_graph::Op::Binary { op, left, right }
                if self.float(*left) || self.float(*right) =>
            {
                self.float_binary(*op, *left, *right)
            }
            lang_graph::Op::Binary { op, left, right }
                if self.deep(*op, *left) =>
            {
                self.deep_equal(*op, *left, *right)
            }
            lang_graph::Op::Binary { op, left, right }
                if self.body.places.get(&left.0) == Some(&Kind::View) =>
            {
                self.equal_view(*op, *left, *right)
            }
            lang_graph::Op::Binary { op, left, right }
                if self.optional(*left) =>
            {
                self.equal_optional(*op, *left, *right)
            }
            lang_graph::Op::Binary { op, left, right }
                if self.text(*left) =>
            {
                self.text_compare(*op, *left, *right)
            }
            lang_graph::Op::Binary { op, left, right }
                if self.is_variant(*left) =>
            {
                self.variant_compare(*op, *left, *right)
            }
            lang_graph::Op::Binary { left, .. }
                if matches!(
                    self.body.places.get(&left.0),
                    Some(Kind::Record(_) | Kind::Handle)
                ) =>
            {
                let says =
                    "equality of this value is not generated yet";
                Err(self.unsupported(says.into()))
            }
            lang_graph::Op::Binary { op, left, right } => {
                let signed = match self.body.places.get(&left.0) {
                    Some(Kind::Int { signed, .. }) => *signed,
                    _ => true,
                };
                self.binary(
                    *op,
                    self.whole(*left)?,
                    self.whole(*right)?,
                    signed,
                )
            }
            lang_graph::Op::Call { callee, args }
                if callee == "read_line" =>
            {
                self.read_line(args, kind)
            }
            lang_graph::Op::Call { callee, args }
                if lang_check::primitive(callee).is_some() =>
            {
                self.std_primitive(callee, args, kind)
            }
            lang_graph::Op::FnValue { name, captured } => {
                self.function_value(*dest, name, captured)
            }
            lang_graph::Op::CallValue { callee, args } => self.call_value(*callee, args, kind),
            lang_graph::Op::Call { callee, args } => {
                let got = self.call(callee, None, args)?;
                self.received_after(got, kind)
            }
            lang_graph::Op::Present(value)
                if self.addressed(*value) =>
            {
                self.has_value_at(*value)
            }
            lang_graph::Op::Inside(value)
                if self.addressed(*value) =>
            {
                self.inside_at(*value)
            }
            lang_graph::Op::Present(value) => self.part(*value, 0),
            lang_graph::Op::Inside(_) if kind == Kind::Unit => {
                Ok(self.context.i8_type().const_zero().into())
            }
            lang_graph::Op::Inside(value) => self.held(*value, kind),
            lang_graph::Op::MethodCall { base, name, args }
                if self.own_method(*base, name).is_some() =>
            {
                self.user_method_call(*base, name, args)
            }
            lang_graph::Op::MethodCall { base, name, args }
                if matches!(name.as_str(), "first" | "last" | "at")
                    && self.body.list_types.contains_key(&base.0) =>
            {
                self.list_ask(*base, name, args, kind, *dest)
            }
            lang_graph::Op::Arena { cap, site } => {
                self.arena_open(*cap, *site)
            }
            lang_graph::Op::Create { name, args } => {
                self.cell_create(*dest, name, args, kind)
            }
            lang_graph::Op::Message { letter, base, args, .. } => {
                self.cell_message(*dest, *letter, *base, args)
            }
            lang_graph::Op::Drain { cell, explicit } => {
                self.cell_drain(*cell, *explicit)
            }
            lang_graph::Op::MethodCall { base, name, args }
                if matches!(name.as_str(), "alloc" | "alloc_zeroed")
                    && kind == Kind::View =>
            {
                self.arena_alloc(*base, name, args, *dest)
            }
            lang_graph::Op::MethodCall { name, args, .. }
                if name == "copy_out" =>
            {
                self.arena_copy_out(args)
            }
            lang_graph::Op::MethodCall { base, name, args }
                if matches!(name.as_str(), "get" | "set")
                    && self.body.places.get(&base.0)
                        == Some(&Kind::View) =>
            {
                self.view_at(*base, name, args, kind)
            }
            lang_graph::Op::MethodCall { base, name, args }
                if matches!(name.as_str(), "all" | "found")
                    && args.is_empty()
                    && self.body.list_types.contains_key(&base.0) =>
            {
                self.list_collect(*base, name, kind)
            }
            lang_graph::Op::MethodCall { base, name, args }
                if is_question(name) =>
            {
                self.question(name, *base, args, kind)
            }
            lang_graph::Op::MethodCall { base, name, .. }
                if lang_tree::Numeric::from_method(name).is_some() =>
            {
                self.conversion(name, *base, kind)
            }
            lang_graph::Op::MethodCall { base, name, args }
                if name == "put" && args.len() == 2 =>
            {
                self.map_put(*base, args[0], args[1])
            }
            lang_graph::Op::MethodCall { base, name, args }
                if name == "leave~" && args.is_empty() =>
            {
                self.got(*base)
            }
            lang_graph::Op::MethodCall { base, name, args }
                if name == "cut~" && args.len() == 1 =>
            {
                self.list_cut(*base, args[0])
            }
            lang_graph::Op::MethodCall { base, name, args }
                if name == "find~" && args.len() == 1 =>
            {
                self.map_place(*base, args[0])
            }
            lang_graph::Op::MethodCall { base, name, args }
                if name == "swap~" && args.len() == 2 =>
            {
                self.map_swap(*base, args[0], args[1], kind)
            }
            lang_graph::Op::MethodCall { base, name, args }
                if name == "back~" && args.len() == 2 =>
            {
                self.map_back(*base, args[0], args[1])
            }
            lang_graph::Op::MethodCall { base, name, args }
                if name == "get" && args.len() == 1 =>
            {
                self.map_get(*base, args[0], kind, *dest)
            }
            lang_graph::Op::MethodCall { base, name, args }
                if name == "has" && args.len() == 1 =>
            {
                self.map_has(*base, args[0])
            }
            lang_graph::Op::MethodCall { base, name, args }
                if name == "is_empty" && args.is_empty() =>
            {
                let len = self.list_len(*base)?;
                let zero = self.context.i64_type().const_zero();
                let cmp = self
                    .builder
                    .build_int_compare(IntPredicate::EQ, len, zero, "")
                    .map_err(|_| {
                        self.refuse("is_empty failed".into())
                    })?;
                self.drop_temporary_if_needed(*base)?;
                Ok(cmp.into())
            }
            lang_graph::Op::MethodCall { base, name, args }
                if name == "keys" && args.is_empty() =>
            {
                self.map_keys(*base)
            }
            lang_graph::Op::MethodCall { base, name, args }
                if name == "len" =>
            {
                if !args.is_empty() {
                    return Err(self.refuse(
                        "len takes no arguments".into(),
                    ));
                }
                let res = if self.text(*base) {
                    self.text_len(*base)?
                } else {
                    self.list_len(*base).map(Into::into)?
                };
                self.drop_temporary_if_needed(*base)?;
                Ok(res)
            }
            lang_graph::Op::MethodCall { base, name, args }
                if name == "copy" =>
            {
                if !args.is_empty() {
                    return Err(self.refuse(
                        "copy takes no arguments".into(),
                    ));
                }
                if self.addressed(*base) && kind != Kind::Handle {
                    let shown =
                        shape_of(self.context, kind, self.body.shapes)
                            .ok_or_else(|| {
                                self.refuse(
                                    "copy did not fit".into(),
                                )
                            })?;
                    let at = self.got(*base)?.into_pointer_value();
                    let val = self
                        .builder
                        .build_load(shown, at, "")
                        .map_err(|_| {
                            self.refuse("load failed".into())
                        })?;
                    if let Some(i) = val.as_instruction_value() {
                        let _ = i.set_alignment(1);
                    }
                    let held = self.body.held_places.get(&dest.0);
                    let held = held.cloned().unwrap_or(Held::Flat);
                    return self.copy_held(val, &held);
                }
                if kind == Kind::Closure {
                    self.got(*base)
                } else if self.text(*base) {
                    self.text_copy(*base)
                } else if self.is_map(*base) {
                    self.map_copy(*base)
                } else if self.optional(*base) {
                    let held = self.body.held_places.get(&base.0);
                    let held = held.cloned().unwrap_or(Held::Flat);
                    self.copy_held(self.got(*base)?, &held)
                } else if self.is_record(*base)
                    || self.is_variant(*base)
                {
                    if let Some(held) =
                        self.body.held_places.get(&base.0)
                    {
                        self.copy_held(self.got(*base)?, held)
                    } else {
                        Ok(self.got(*base)?)
                    }
                } else {
                    self.list_copy(*base)
                }
            }
            lang_graph::Op::BeforeRun { name } => {
                let lit = self
                    .body
                    .const_places
                    .get(&dest.0)
                    .ok_or_else(|| {
                        self.unsupported(format!(
                            "constant {name} has no value"
                        ))
                    })?;
                self.const_val(lit, kind)
            }
            lang_graph::Op::Record { name, fields } => {
                self.record_literal(*dest, name, fields, kind)
            }
            lang_graph::Op::Variant { name, fields } => {
                self.variant_literal(name, fields, kind)
            }
            lang_graph::Op::Is { value, variant } => {
                self.variant_is(*value, variant)
            }
            lang_graph::Op::Field { base, name } => {
                self.record_field(*base, name, *dest)
            }
            lang_graph::Op::MethodCall { base, name, args }
                if name == "push" =>
            {
                self.list_push(*base, args)
            }
            lang_graph::Op::MethodCall { base, name, args }
                if name == "pop"
                    && args.is_empty()
                    && self.body.list_types.contains_key(&base.0) =>
            {
                self.list_pop(*base, kind, *dest)
            }
            lang_graph::Op::MethodCall { base, name, args }
                if (name == "ref" || name == "mut_ref")
                    && args.is_empty() =>
            {
                if name == "mut_ref" && self.handle_ref(*dest) {
                    let ptr = self.part_address(*base)?.ok_or_else(
                        || self.unsupported(
                            "mutable reference without a slot".into(),
                        ),
                    )?;
                    return Ok(ptr.into());
                }
                if name == "ref"
                    && self.body.places.get(&base.0)
                        == Some(&Kind::Handle)
                    && self.body.pointee_kinds.contains_key(&base.0)
                {
                    let ty =
                        shape_of(self.context, kind, self.body.shapes)
                            .ok_or_else(|| {
                                self.refuse("ref load ty \
                                             failed".into())
                            })?;
                    let ptr = self.raw(*base)?.into_pointer_value();
                    return self.load_at(ptr, 0, ty);
                }
                let shown = self.body.places.get(&base.0);
                if shown == Some(&Kind::Handle) || shown == Some(&kind)
                {
                    self.got(*base)
                } else if let Some(ptr) = self.part_address(*base)? {
                    Ok(ptr.into())
                } else {
                    self.got(*base)
                }
            }
            lang_graph::Op::MethodCall { base, name, args }
                if name == "or" && self.optional(*base) =>
            {
                self.optional_or(*base, args)
            }
            lang_graph::Op::MethodCall { base, name, args }
                if name == "or_stop" && self.optional(*base) =>
            {
                self.optional_stop(*base, args, kind)
            }
            lang_graph::Op::MethodCall { base, name, args } => {
                self.user_method_call(*base, name, args)
            }
            lang_graph::Op::List(elements) => {
                self.list_literal(elements, kind)
            }
            lang_graph::Op::Index { base, at } => {
                if self.is_map(*base) {
                    self.map_index(*base, *at, kind, *dest)
                } else {
                    self.list_index(*base, *at, kind, *dest)
                }
            }
            lang_graph::Op::Replace { base, path, value } => {
                if path.is_empty() {
                    let kind = self
                        .body
                        .pointee_kinds
                        .get(&base.0)
                        .copied()
                        .ok_or_else(|| {
                            self.refuse("unknown target kind".into())
                        })?;
                    let from = self.body.places[&value.0];
                    let new = self.assignment_value(
                        self.got(*value)?, from, kind,
                    )?;
                    let raw = self.raw(*base)?;
                    let at = raw.into_pointer_value();
                    if let Some(held) = self.body.behind.get(&base.0) {
                        self.drop_at(at, held)?;
                    }
                    self.unaligned(self.builder.build_store(at, new))?;
                    return Ok(raw);
                }
                let replaced = if let [lang_graph::Part::Index(at)] =
                    path.as_slice()
                    && self.is_map(*base)
                {
                    self.map_replace(*base, *at, *value)?
                } else {
                    self.replace(*base, path, *value)?
                };
                if self.handle_ref(*base) {
                    self.raw(*base)
                } else {
                    Ok(replaced)
                }
            }
            lang_graph::Op::WriteThrough { ptr, path, value } => {
                self.write_through(*ptr, path, *value)
            }
            lang_graph::Op::Range { start, end } => {
                self.range_val(*start, *end)
            }
            lang_graph::Op::Within { at, list } => {
                self.within(*at, *list)
            }
            lang_graph::Op::More { source, at } => {
                self.walk_more(*source, *at).map(Into::into)
            }
            lang_graph::Op::Next { source, at } => {
                self.walk_next(*source, *at, kind, *dest)
            }
            lang_graph::Op::Join(pieces) => {
                let joined = self.join_in_heap(pieces)?;
                for p in pieces {
                    if let lang_graph::Piece::Value(r) = p {
                        self.drop_temporary_if_needed(*r)?;
                    }
                }
                Ok(joined)
            }
            lang_graph::Op::Assert(value) => {
                let cond = self.whole(*value)?;
                let bad = self.builder.build_not(cond, "").map_err(
                    |_| self.refuse("condition did not fit".into()),
                )?;
                self.guard(bad, Reason::AssertionFailed)?;
                Ok(cond.into())
            }
        }
    }

    fn text_constant(
        &self,
        inner: &str,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let bytes = self.context.const_string(inner.as_bytes(), false);
        let wide = self.context.i64_type();
        let long = wide.const_int(inner.len() as u64, false);
        let block = self
            .context
            .const_struct(&[long.into(), bytes.into()], false);
        let global =
            self.module.add_global(block.get_type(), None, "text");
        global.set_linkage(Linkage::Private);
        global.set_constant(true);
        global.set_alignment(8);
        global.set_initializer(&block);
        let mark = wide.const_int(1, false);
        let handle = unsafe {
            global
                .as_pointer_value()
                .const_gep(self.context.i8_type(), &[mark])
        };
        Ok(handle.into())
    }

    fn literal(
        &self,
        text: &str,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let inner = text
            .strip_prefix('"')
            .and_then(|t| t.strip_suffix('"'))
            .ok_or(self.refuse("literal is not quoted".into()))?;
        self.text_constant(inner)
    }

    fn is_map(&self, reg: lang_graph::Reg) -> bool {
        self.body.map_types.contains_key(&reg.0)
    }

    fn text(&self, reg: lang_graph::Reg) -> bool {
        self.body.places.get(&reg.0) == Some(&Kind::Text)
            || (self.body.places.get(&reg.0) == Some(&Kind::Handle)
                && self.body.pointee_kinds.get(&reg.0)
                    == Some(&Kind::Text))
    }

    fn is_record(&self, reg: lang_graph::Reg) -> bool {
        matches!(self.body.places.get(&reg.0), Some(Kind::Record(_)))
    }

    fn constant(
        &self,
        text: &str,
        kind: Kind,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let shown = shape_of(self.context, kind, self.body.shapes)
            .ok_or(self.refuse("literal kind did not fit".into()))?;
        if kind == Kind::Decimal {
            let (units, scale) = decimal_parts(text).ok_or_else(|| {
                self.refuse(format!("bad decimal literal {text}"))
            })?;
            return self.dec_const(units, scale);
        }
        if let Kind::Float { bits } = kind {
            let v: f64 = text.replace('_', "").parse().map_err(|_| {
                self.refuse(format!("bad float literal {text}"))
            })?;
            let v = if bits == 32 { v as f32 as f64 } else { v };
            return Ok(shown.into_float_type().const_float(v).into());
        }
        if let ("empty", Kind::Maybe(inner)) = (text, kind) {
            let reason = [
                Reason::Rejected,
                Reason::NotFound,
                Reason::LetGo,
                Reason::FieldUnset,
                Reason::ContractUnmet,
            ]
                .into_iter()
                .find(|r| self.has_site(*r))
                .unwrap_or(Reason::FieldUnset);
            let index = self.site_index(reason).unwrap_or(0);
            let cause = cause_bits(reason, index);
            let mut bytes = cause.to_le_bytes().to_vec();
            let sz = crate::kind_size(
                inner.to_kind(),
                self.body.shapes,
            )
            .max(8) as usize;
            bytes.resize(sz, 0);
            let i8 = self.context.i8_type();
            let slot: Vec<IntValue> = bytes
                .iter()
                .map(|b| i8.const_int(u64::from(*b), false))
                .collect();
            let flag = self.context.bool_type().const_zero();
            let parts = [flag.into(), i8.const_array(&slot).into()];
            return Ok(self.context.const_struct(&parts, true).into());
        }
        let whole = shown.into_int_type();
        if text.starts_with('\'')
            && text.ends_with('\'')
            && text.len() >= 2
        {
            let inner = &text[1..text.len() - 1];
            let ch = match inner {
                "\\n" => '\n',
                "\\t" => '\t',
                "\\r" => '\r',
                "\\\\" => '\\',
                "\\'" => '\'',
                "\\0" => '\0',
                other => other.chars().next().unwrap_or('\0'),
            };
            return Ok(whole.const_int(ch as u64, false).into());
        }
        match text {
            "true" => Ok(whole.const_int(1, false).into()),
            "false" => Ok(whole.const_int(0, false).into()),
            _ => {
                let digits = text.replace('_', "");
                let bits = digits
                    .parse::<i128>()
                    .map(|v| v as u128)
                    .or_else(|_| digits.parse::<u128>())
                    .map_err(|_| {
                        self.unsupported(format!(
                            "literal {text} is not generated"
                        ))
                    })?;
                let words = [bits as u64, (bits >> 64) as u64];
                Ok(whole.const_int_arbitrary_precision(&words).into())
            }
        }
    }

    fn call(
        &self,
        callee: &str,
        receiver: Option<BasicValueEnum<'c>>,
        args: &[lang_graph::Reg],
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        if callee == "Map" && args.is_empty() {
            return self.map_literal();
        }
        if let ("bytes", [n]) = (callee, args) {
            let i64_t = self.context.i64_type();
            let signed = self.is_signed(*n);
            let n = self.whole(*n)?;
            return Ok(self.widen(n, i64_t, signed)?.into());
        }
        if callee == "print" {
            if let [only] = args {
                if self.streamed.contains(&only.0) {
                    let zero =
                        self.context.i64_type().const_zero();
                    return Ok(zero.into());
                }
            }
            return self.printed(args);
        }
        let target =
            self.module.get_function(callee).ok_or(self.unsupported(
                format!("function {callee} is not in the module"),
            ))?;
        let mut given = Vec::new();
        if let Some(receiver) = receiver {
            given.push(receiver.into());
        }
        for a in args {
            given.push(self.raw(*a)?.into());
        }
        if receiver.is_some() && self.has_site(Reason::CellStopped) {
            self.with_cell_site(|| self.call_with(target, &given, None))
        } else {
            self.call_with(target, &given, None)
        }
    }

    fn call_with(
        &self,
        target: FunctionValue<'c>,
        given: &[inkwell::values::BasicMetadataValueEnum<'c>],
        site: Option<IntValue<'c>>,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let before = self.deeper(site)?;
        let answered = self
            .builder
            .build_call(target, given, "")
            .map_err(|_| self.refuse("call did not fit".into()))?;
        self.shallower(before)?;
        match answered.try_as_basic_value() {
            inkwell::values::ValueKind::Basic(got) => Ok(got),
            inkwell::values::ValueKind::Instruction(_) => {
                Ok(self.context.i64_type().const_zero().into())
            }
        }
    }
}

impl<'a, 'c> Writing<'a, 'c> {
    fn optional(&self, reg: lang_graph::Reg) -> bool {
        let kind = self.body.places.get(&reg.0);
        matches!(kind, Some(Kind::Maybe(_)))
    }

    fn is_variant(&self, reg: lang_graph::Reg) -> bool {
        let kind = self.body.places.get(&reg.0);
        matches!(kind, Some(Kind::Variant(_)))
    }

    fn addressed(&self, reg: lang_graph::Reg) -> bool {
        self.body.places.get(&reg.0) == Some(&Kind::Handle)
    }

    fn has_value_at(
        &self,
        reg: lang_graph::Reg,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let at = self.got(reg)?.into_pointer_value();
        let flag = self.context.bool_type();
        let got = self
            .builder
            .build_load(flag, at, "")
            .map_err(|_| self.refuse("flag load did not fit".into()))?;
        if let Some(i) = got.as_instruction_value() {
            let _ = i.set_alignment(1);
        }
        Ok(got)
    }

    fn inside_at(
        &self,
        reg: lang_graph::Reg,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let at = self.got(reg)?.into_pointer_value();
        let one = self.context.i64_type().const_int(1, false);
        let i8_t = self.context.i8_type();
        let b = &self.builder;
        let slot = unsafe { b.build_gep(i8_t, at, &[one], "") }
            .map_err(|_| self.refuse("gep did not fit".into()))?;
        Ok(slot.into())
    }

    fn part(
        &self,
        reg: lang_graph::Reg,
        at: u32,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let held = self.got(reg)?.into_struct_value();
        self.builder
            .build_extract_value(held, at, "")
            .map_err(|_| self.refuse("part did not fit".into()))
    }

    fn optional_value(
        &self,
        kind: Kind,
        flag: IntValue<'c>,
        payload: Option<BasicValueEnum<'c>>,
        cause: Option<IntValue<'c>>,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let shown = shape_of(self.context, kind, self.body.shapes)
            .ok_or(self.refuse("optional kind did not fit".into()))?
            .into_struct_type();
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let zero = shown.const_zero();
        self.unaligned(b.build_store(self.scratch, zero))?;
        let at = b
            .build_struct_gep(shown, self.scratch, 0, "")
            .map_err(|_| fit("flag place did not fit"))?;
        self.unaligned(b.build_store(at, flag))?;
        let slot = b
            .build_struct_gep(shown, self.scratch, 1, "")
            .map_err(|_| fit("slot place did not fit"))?;
        if let Some(value) = payload {
            self.unaligned(b.build_store(slot, value))?;
        }
        if let Some(cause) = cause {
            self.unaligned(b.build_store(slot, cause))?;
        }
        let made = b
            .build_load(shown, self.scratch, "")
            .map_err(|_| fit("optional load did not fit"))?;
        if let Some(i) = made.as_instruction_value() {
            let _ = i.set_alignment(1);
        }
        Ok(made)
    }

    fn absence_as(
        &self,
        got: BasicValueEnum<'c>,
        from: Kind,
        to: Kind,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        if from == Kind::Handle {
            let cause = self.cause_behind(got)?;
            let no = self.context.bool_type().const_zero();
            return self.optional_value(to, no, None, Some(cause));
        }
        let shown = shape_of(self.context, from, self.body.shapes)
            .ok_or(self.refuse("optional kind did not fit".into()))?
            .into_struct_type();
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        self.unaligned(b.build_store(self.scratch, got))?;
        let flag = b
            .build_extract_value(got.into_struct_value(), 0, "")
            .map_err(|_| fit("flag did not fit"))?
            .into_int_value();
        let slot = b
            .build_struct_gep(shown, self.scratch, 1, "")
            .map_err(|_| fit("slot place did not fit"))?;
        let cause = b
            .build_load(self.context.i64_type(), slot, "")
            .map_err(|_| fit("cause did not fit"))?;
        if let Some(i) = cause.as_instruction_value() {
            let _ = i.set_alignment(1);
        }
        self.optional_value(
            to,
            flag,
            None,
            Some(cause.into_int_value()),
        )
    }

    fn cause_behind(
        &self,
        place: BasicValueEnum<'c>,
    ) -> Result<IntValue<'c>, Ungenerated> {
        let wide = self.context.i64_type();
        let cause = self.load_at(place.into_pointer_value(), 1, wide.into())?;
        Ok(cause.into_int_value())
    }

    fn step_value(
        &self,
        got: BasicValueEnum<'c>,
        from: Kind,
        layer: lang_graph::Layer,
        step: Kind,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        if from == step {
            return Ok(got);
        }
        let yes = self.context.bool_type().const_int(1, false);
        match (layer, from) {
            (lang_graph::Layer::Produced, _)
                if Inner::from_kind(from).map(Kind::Maybe)
                    == Some(step) =>
            {
                self.optional_value(step, yes, Some(got), None)
            }
            (lang_graph::Layer::Carried, Kind::Maybe(_) | Kind::Handle)
                if matches!(step, Kind::Maybe(_)) =>
            {
                self.absence_as(got, from, step)
            }
            _ => Err(self.refuse(
                "a step value of another kind".into(),
            )),
        }
    }

    fn layered(
        &self,
        got: BasicValueEnum<'c>,
        step: Kind,
        name: Kind,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        if step == name {
            return Ok(got);
        }
        if Inner::from_kind(step).map(Kind::Maybe) != Some(name) {
            return Err(self.refuse(
                "a step in a name of another kind".into(),
            ));
        }
        let yes = self.context.bool_type().const_int(1, false);
        self.optional_value(name, yes, Some(got), None)
    }

    fn held(
        &self,
        reg: lang_graph::Reg,
        inner: Kind,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let kind = *self.body.places.get(&reg.0).ok_or(
            self.refuse(format!("slot r{} has unknown kind", reg.0)),
        )?;
        let shown = shape_of(self.context, kind, self.body.shapes)
            .ok_or(self.refuse("optional kind did not fit".into()))?
            .into_struct_type();
        let inside = shape_of(self.context, inner, self.body.shapes)
            .ok_or(self.refuse("held kind did not fit".into()))?;
        let b = &self.builder;
        let whole = self.got(reg)?;
        self.unaligned(b.build_store(self.scratch, whole))?;
        let slot = b
            .build_struct_gep(shown, self.scratch, 1, "")
            .map_err(|_| self.refuse("slot did not fit".into()))?;
        let made = b
            .build_load(inside, slot, "")
            .map_err(|_| self.refuse("held load did not fit".into()))?;
        if let Some(i) = made.as_instruction_value() {
            let _ = i.set_alignment(1);
        }
        let full = b
            .build_extract_value(whole.into_struct_value(), 0, "")
            .map_err(|_| self.refuse("flag did not fit".into()))?
            .into_int_value();
        b.build_select(full, made, inside.const_zero(), "")
            .map_err(|_| self.refuse("held select did not fit".into()))
    }

    fn unaligned(
        &self,
        stored: Result<
            inkwell::values::InstructionValue<'c>,
            inkwell::builder::BuilderError,
        >,
    ) -> Result<(), Ungenerated> {
        let why = "store did not fit";
        let i = stored.map_err(|_| self.refuse(why.into()))?;
        let _ = i.set_alignment(1);
        Ok(())
    }

    fn site_index(&self, reason: Reason) -> Result<u32, Ungenerated> {
        let (file, start, end) = self.site.ok_or_else(|| {
            self.refuse(format!(
                "{} is checked outside an expression",
                reason.id()
            ))
        })?;
        self.sites.index_of(file, start, end, reason).ok_or_else(|| {
            self.refuse(format!(
                "no site for {} at {start}..{end}",
                reason.id()
            ))
        })
    }

    fn has_site(&self, reason: Reason) -> bool {
        let Some((file, start, end)) = self.site else {
            return false;
        };
        self.sites.index_of(file, start, end, reason).is_some()
    }

    fn question(
        &self,
        name: &str,
        base: lang_graph::Reg,
        args: &[lang_graph::Reg],
        kind: Kind,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let Some(held) = kind.held() else {
            return Err(self.unsupported(format!(
                "method .{name} is not generated for this type"
            )));
        };
        *self.soft.borrow_mut() = Some(Vec::new());
        let op = lang_tree::BinOp::from_method(name);
        let made = match (held, op, args) {
            (Kind::Int { signed, .. }, Some(op), [right]) => {
                let left = self.whole(base)?;
                let right = self.whole(*right)?;
                self.binary(op, left, right, signed)
            }
            (Kind::Int { signed, .. }, None, []) => {
                let left = self.whole(base)?;
                let zero = left.get_type().const_zero();
                self.binary(
                    lang_tree::BinOp::Sub,
                    zero,
                    left,
                    signed,
                )
            }
            (Kind::Float { .. }, Some(op), [right]) => {
                self.float_binary(op, base, *right)
            }
            (Kind::Float { .. }, None, []) => self.float_neg(base),
            (Kind::Decimal, Some(op), [right]) => {
                self.dec_binary(op, base, *right)
            }
            (Kind::Decimal, None, []) => self.dec_neg(base),
            (
                Kind::Int { .. } | Kind::Float { .. } | Kind::Decimal,
                _,
                _,
            ) => Err(self.refuse(format!("method .{name} arity"))),
            _ => Err(self.unsupported(format!(
                "method .{name} is not generated for this type"
            ))),
        };
        let checks = self.soft.borrow_mut().take().unwrap_or_default();
        let value = made?;
        let fit = |why: &str| self.refuse(why.into());
        let i64t = self.context.i64_type();
        let mut cause = i64t.const_zero();
        let mut bad = self.context.bool_type().const_zero();
        for (failed, reason) in checks.iter().rev() {
            let index = self.site_index(*reason)?;
            let bits = cause_bits(*reason, index);
            let this = i64t.const_int(bits, false);
            cause = self
                .builder
                .build_select(*failed, this, cause, "")
                .map_err(|_| fit("cause did not fit"))?
                .into_int_value();
            bad = self
                .builder
                .build_or(bad, *failed, "")
                .map_err(|_| fit("condition did not fit"))?;
        }
        let yes = self.context.bool_type().const_int(1, false);
        let no = self.context.bool_type().const_zero();
        let full = self.optional_value(kind, yes, Some(value), None)?;
        let none = self.optional_value(kind, no, None, Some(cause))?;
        self.builder
            .build_select(bad, none, full, "")
            .map_err(|_| fit("answer did not fit"))
    }

    fn equal_optional(
        &self,
        op: lang_tree::BinOp,
        left: lang_graph::Reg,
        right: lang_graph::Reg,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let flag = |r| -> Result<IntValue<'c>, Ungenerated> {
            Ok(self.part(r, 0)?.into_int_value())
        };
        let inner = self
            .body
            .places
            .get(&left.0)
            .and_then(|k| k.held())
            .ok_or(self.refuse("compared kind is unknown".into()))?;
        let value = |r| -> Result<IntValue<'c>, Ungenerated> {
            Ok(self.held(r, inner)?.into_int_value())
        };
        let (a, b) = (flag(left)?, flag(right)?);
        let both = self.compare(IntPredicate::EQ, a, b)?;
        let (x, y) = (value(left)?, value(right)?);
        let equal = self.compare(IntPredicate::EQ, x, y)?;
        let fit = |made: Result<IntValue<'c>, _>| {
            let why = "equality did not fit";
            made.map_err(|_| self.refuse(why.into()))
        };
        let gone = fit(self.builder.build_not(a, ""))?;
        let inner = fit(self.builder.build_or(gone, equal, ""))?;
        let same = fit(self.builder.build_and(both, inner, ""))?;
        match op {
            lang_tree::BinOp::Eq => Ok(same.into()),
            lang_tree::BinOp::Ne => {
                Ok(fit(self.builder.build_not(same, ""))?.into())
            }
            _ => Err(self.unsupported("`~T` is only compared".into())),
        }
    }

    fn views_equal(
        &self,
        a: inkwell::values::StructValue<'c>,
        c: inkwell::values::StructValue<'c>,
    ) -> Result<IntValue<'c>, Ungenerated> {
        let fit = |_| self.refuse("equality did not fit".into());
        let b = &self.builder;
        let word =
            |part: BasicValueEnum<'c>| -> Result<IntValue<'c>, _> {
                if part.is_pointer_value() {
                    b.build_ptr_to_int(
                        part.into_pointer_value(),
                        self.context.i64_type(),
                        "",
                    )
                    .map_err(fit)
                } else {
                    Ok(part.into_int_value())
                }
            };
        let mut same = self.context.bool_type().const_int(1, false);
        for n in 0..3u32 {
            let x = b.build_extract_value(a, n, "").map_err(fit)?;
            let y = b.build_extract_value(c, n, "").map_err(fit)?;
            let part = b
                .build_int_compare(IntPredicate::EQ, word(x)?, word(y)?, "")
                .map_err(fit)?;
            same = b.build_and(same, part, "").map_err(fit)?;
        }
        Ok(same)
    }

    fn equal_view(
        &self,
        op: lang_tree::BinOp,
        left: lang_graph::Reg,
        right: lang_graph::Reg,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let fit = |_| self.refuse("equality did not fit".into());
        let same = self.views_equal(
            self.got(left)?.into_struct_value(),
            self.got(right)?.into_struct_value(),
        )?;
        match op {
            lang_tree::BinOp::Eq => Ok(same.into()),
            lang_tree::BinOp::Ne => {
                Ok(self.builder.build_not(same, "").map_err(fit)?.into())
            }
            _ => {
                Err(self.unsupported("`Span` is only compared".into()))
            }
        }
    }
}

impl<'a, 'c> Writing<'a, 'c> {
    fn binary(
        &self,
        op: lang_tree::BinOp,
        left: IntValue<'c>,
        right: IntValue<'c>,
        signed: bool,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        use lang_tree::BinOp as B;
        if matches!(
            op,
            B::Add
                | B::Sub
                | B::Mul
                | B::Div
                | B::Rem
                | B::Shl
                | B::Shr
        ) {
            return self.counted(op, left, right, signed);
        }
        let b = &self.builder;
        let made = match op {
            B::BitAnd | B::And => b.build_and(left, right, ""),
            B::BitOr | B::Or => b.build_or(left, right, ""),
            B::BitXor => b.build_xor(left, right, ""),
            B::Eq => {
                b.build_int_compare(IntPredicate::EQ, left, right, "")
            }
            B::Ne => {
                b.build_int_compare(IntPredicate::NE, left, right, "")
            }
            B::Lt => b.build_int_compare(
                if signed {
                    IntPredicate::SLT
                } else {
                    IntPredicate::ULT
                },
                left,
                right,
                "",
            ),
            B::Le => b.build_int_compare(
                if signed {
                    IntPredicate::SLE
                } else {
                    IntPredicate::ULE
                },
                left,
                right,
                "",
            ),
            B::Gt => b.build_int_compare(
                if signed {
                    IntPredicate::SGT
                } else {
                    IntPredicate::UGT
                },
                left,
                right,
                "",
            ),
            B::Ge => b.build_int_compare(
                if signed {
                    IntPredicate::SGE
                } else {
                    IntPredicate::UGE
                },
                left,
                right,
                "",
            ),
            _ => {
                return Err(
                    self.refuse("counted past the count".into())
                );
            }
        };
        made.map(Into::into)
            .map_err(|_| self.refuse("binary did not fit".into()))
    }
}

impl<'a, 'c> Writing<'a, 'c> {
    fn end(&self, end: &lang_graph::End) -> Result<(), Ungenerated> {
        let b = &self.builder;
        let made = match end {
            lang_graph::End::Goto(to) => {
                b.build_unconditional_branch(self.target(*to))
            }
            lang_graph::End::Branch { cond, then, other } => {
                let whole = self.whole(*cond)?;
                b.build_conditional_branch(
                    whole,
                    self.target(*then),
                    self.target(*other),
                )
            }
            lang_graph::End::Return(Some(reg)) => {
                let mut got = self.got(*reg)?;
                let result = self.body.signature.result;
                let own = self.body.places.get(&reg.0).copied();
                let pair = (own, result);
                if let (Some(Kind::Maybe(_)), Kind::Maybe(_)) = pair {
                    if own != Some(result) {
                        let kind = own.unwrap_or(result);
                        let cause = self.cause_of(got, kind)?;
                        let cause = cause.into_int_value();
                        let no = self.context.bool_type().const_zero();
                        got = self.optional_value(
                            result,
                            no,
                            None,
                            Some(cause),
                        )?;
                    }
                }
                self.arenas_close(self.at as u32, None)?;
                b.build_return(Some(&got))
            }
            lang_graph::End::Return(None) => {
                if self.body.signature.result == Kind::Unit {
                    b.build_return(None)
                } else if matches!(
                    self.body.signature.result,
                    Kind::Maybe(_)
                ) {
                    let empty = self.constant(
                        "empty",
                        self.body.signature.result,
                    )?;
                    b.build_return(Some(&empty))
                } else {
                    b.build_unreachable()
                }
            }
            lang_graph::End::Stop => {
                if self.body.signature.result == Kind::Unit {
                    b.build_return(None)
                } else {
                    b.build_unreachable()
                }
            }
        };
        made.map(|_| ())
            .map_err(|_| self.refuse("block end did not fit".into()))
    }
}

pub fn module(
    unit: &str,
    signatures: &[Signature],
    bodies: &[Body],
    files: &[FileText],
    planned: &[Planned],
    shapes: &[crate::Shape],
) -> Result<String, Ungenerated> {
    let context = Context::create();
    let module = context.create_module(unit);
    crate::declare_all(&context, &module, signatures, shapes)?;
    define_all(&context, &module, bodies, files, planned, unit)?;
    whole(&module, unit)?;
    Ok(module.print_to_string().to_string())
}

pub(crate) fn whole(
    module: &Module<'_>,
    unit: &str,
) -> Result<(), Ungenerated> {
    module.verify().map_err(|why| Ungenerated {
        name: unit.to_string(),
        why: format!("module is invalid: {}", why.to_string().trim()),
        kind: Refusal::Internal,
        at: None,
    })
}

fn alloc_symbol<'c>(
    context: &'c Context,
    module: &Module<'c>,
) -> FunctionValue<'c> {
    const NAME: &str = "lang_alloc";
    if let Some(known) = module.get_function(NAME) {
        return known;
    }
    let handle = context.ptr_type(AddressSpace::default());
    let whole = context.i64_type();
    let kind = handle.fn_type(&[whole.into()], false);
    module.add_function(NAME, kind, Some(Linkage::External))
}

fn cell_open_symbol<'c>(
    context: &'c Context,
    module: &Module<'c>,
) -> FunctionValue<'c> {
    const NAME: &str = "lang_cell_open";
    if let Some(known) = module.get_function(NAME) {
        return known;
    }
    let handle = context.ptr_type(AddressSpace::default());
    let whole = context.i64_type();
    let kind = whole.fn_type(&[handle.into()], false);
    module.add_function(NAME, kind, Some(Linkage::External))
}

fn cell_slot_symbol<'c>(
    context: &'c Context,
    module: &Module<'c>,
    name: &str,
) -> FunctionValue<'c> {
    if let Some(known) = module.get_function(name) {
        return known;
    }
    let handle = context.ptr_type(AddressSpace::default());
    let whole = context.i64_type();
    let kind = handle.fn_type(&[whole.into()], false);
    module.add_function(name, kind, Some(Linkage::External))
}

fn unmark_ptr<'c>(
    builder: &Builder<'c>,
    context: &'c Context,
    ptr: PointerValue<'c>,
) -> PointerValue<'c> {
    let wide = context.i64_type();
    let int_val = builder.build_ptr_to_int(ptr, wide, "").unwrap();
    let mask = wide.const_int(!1u64, false);
    let clean_int = builder.build_and(int_val, mask, "").unwrap();
    builder
        .build_int_to_ptr(
            clean_int,
            context.ptr_type(AddressSpace::default()),
            "",
        )
        .unwrap()
}

fn bytes_symbol<'c>(
    context: &'c Context,
    module: &Module<'c>,
) -> FunctionValue<'c> {
    const NAME: &str = "lang_bytes";
    if let Some(known) = module.get_function(NAME) {
        return known;
    }
    let ptr_t = context.ptr_type(AddressSpace::default());
    let i64_t = context.i64_type();
    let fn_t = context.void_type().fn_type(
        &[ptr_t.into(), ptr_t.into(), i64_t.into()],
        false,
    );
    let func = module.add_function(NAME, fn_t, Some(Linkage::Private));
    let entry = context.append_basic_block(func, "entry");
    let builder = context.create_builder();
    builder.position_at_end(entry);
    let dst = func.get_nth_param(0).unwrap().into_pointer_value();
    let src = func.get_nth_param(1).unwrap().into_pointer_value();
    let n = func.get_nth_param(2).unwrap().into_int_value();
    builder.build_memcpy(dst, 1, src, 1, n).unwrap();
    builder.build_return(None).unwrap();
    func
}

fn chars_symbol<'c>(
    context: &'c Context,
    module: &Module<'c>,
) -> FunctionValue<'c> {
    const NAME: &str = "lang_chars";
    if let Some(known) = module.get_function(NAME) {
        return known;
    }
    let ptr_t = context.ptr_type(AddressSpace::default());
    let i64_t = context.i64_type();
    let fn_t = i64_t.fn_type(&[ptr_t.into()], false);
    let func = module.add_function(NAME, fn_t, Some(Linkage::Private));
    let entry = context.append_basic_block(func, "entry");
    let cond_bb = context.append_basic_block(func, "cond");
    let body_bb = context.append_basic_block(func, "body");
    let end_bb = context.append_basic_block(func, "end");

    let builder = context.create_builder();
    builder.position_at_end(entry);

    let p = func.get_nth_param(0).unwrap().into_pointer_value();
    let clean = unmark_ptr(&builder, context, p);
    let len = builder
        .build_load(i64_t, clean, "")
        .unwrap()
        .into_int_value();
    let eight = i64_t.const_int(8, false);
    let i8_t = context.i8_type();
    let bytes_ptr = unsafe {
        builder.build_gep(i8_t, clean, &[eight], "").unwrap()
    };

    let i_ptr = builder.build_alloca(i64_t, "i").unwrap();
    let count_ptr = builder.build_alloca(i64_t, "count").unwrap();
    builder.build_store(i_ptr, i64_t.const_zero()).unwrap();
    builder.build_store(count_ptr, i64_t.const_zero()).unwrap();

    let word_cond = context.append_basic_block(func, "word_cond");
    let word_body = context.append_basic_block(func, "word_body");
    builder.build_unconditional_branch(word_cond).unwrap();
    builder.position_at_end(word_cond);
    let wi = builder.build_load(i64_t, i_ptr, "").unwrap();
    let wi = wi.into_int_value();
    let wend = builder.build_int_add(wi, eight, "").unwrap();
    let fits = builder
        .build_int_compare(IntPredicate::ULE, wend, len, "")
        .unwrap();
    builder
        .build_conditional_branch(fits, word_body, cond_bb)
        .unwrap();
    builder.position_at_end(word_body);
    let wp = unsafe {
        builder.build_gep(i8_t, bytes_ptr, &[wi], "").unwrap()
    };
    let w = builder.build_load(i64_t, wp, "").unwrap();
    if let Some(load) = w.as_instruction_value() {
        let _ = load.set_alignment(1);
    }
    let w = w.into_int_value();
    let high = i64_t.const_int(0x8080_8080_8080_8080, false);
    let top = builder.build_and(w, high, "").unwrap();
    let not_w = builder.build_not(w, "").unwrap();
    let one = i64_t.const_int(1, false);
    let shifted = builder.build_left_shift(not_w, one, "").unwrap();
    let cont = builder.build_and(top, shifted, "").unwrap();
    let ctpop = Intrinsic::find("llvm.ctpop")
        .and_then(|i| i.get_declaration(module, &[i64_t.into()]))
        .unwrap();
    let found = builder
        .build_call(ctpop, &[cont.into()], "")
        .unwrap()
        .try_as_basic_value();
    let inkwell::values::ValueKind::Basic(found) = found else {
        unreachable!("ctpop отвечает числом")
    };
    let chars = builder
        .build_int_sub(eight, found.into_int_value(), "")
        .unwrap();
    let had = builder.build_load(i64_t, count_ptr, "").unwrap();
    let more = builder
        .build_int_add(had.into_int_value(), chars, "")
        .unwrap();
    builder.build_store(count_ptr, more).unwrap();
    builder.build_store(i_ptr, wend).unwrap();
    builder.build_unconditional_branch(word_cond).unwrap();

    builder.position_at_end(cond_bb);
    let i_val =
        builder.build_load(i64_t, i_ptr, "").unwrap().into_int_value();
    let has_more = builder
        .build_int_compare(IntPredicate::ULT, i_val, len, "")
        .unwrap();
    builder
        .build_conditional_branch(has_more, body_bb, end_bb)
        .unwrap();

    builder.position_at_end(body_bb);
    let byte_ptr = unsafe {
        builder.build_gep(i8_t, bytes_ptr, &[i_val], "").unwrap()
    };
    let b = builder
        .build_load(i8_t, byte_ptr, "")
        .unwrap()
        .into_int_value();
    let c0 = i8_t.const_int(0xC0, false);
    let r80 = i8_t.const_int(0x80, false);
    let masked = builder.build_and(b, c0, "").unwrap();
    let is_char = builder
        .build_int_compare(IntPredicate::NE, masked, r80, "")
        .unwrap();
    let inc = builder
        .build_int_z_extend(is_char, i64_t, "")
        .unwrap();
    let cur = builder
        .build_load(i64_t, count_ptr, "")
        .unwrap()
        .into_int_value();
    let next_c = builder.build_int_add(cur, inc, "").unwrap();
    builder.build_store(count_ptr, next_c).unwrap();

    let next_i = builder
        .build_int_add(i_val, i64_t.const_int(1, false), "")
        .unwrap();
    builder.build_store(i_ptr, next_i).unwrap();
    builder.build_unconditional_branch(cond_bb).unwrap();

    builder.position_at_end(end_bb);
    let total = builder.build_load(i64_t, count_ptr, "").unwrap();
    builder.build_return(Some(&total)).unwrap();
    func
}

fn order_symbol<'c>(
    context: &'c Context,
    module: &Module<'c>,
) -> FunctionValue<'c> {
    const NAME: &str = "lang_order";
    if let Some(known) = module.get_function(NAME) {
        return known;
    }
    let ptr_t = context.ptr_type(AddressSpace::default());
    let i64_t = context.i64_type();
    let fn_t = i64_t.fn_type(&[ptr_t.into(), ptr_t.into()], false);
    let func = module.add_function(NAME, fn_t, Some(Linkage::Private));
    let entry = context.append_basic_block(func, "entry");
    let cond_bb = context.append_basic_block(func, "cond");
    let body_bb = context.append_basic_block(func, "body");
    let check_bb = context.append_basic_block(func, "check");

    let builder = context.create_builder();
    builder.position_at_end(entry);

    let a_param = func.get_nth_param(0).unwrap().into_pointer_value();
    let b_param = func.get_nth_param(1).unwrap().into_pointer_value();
    let clean_a = unmark_ptr(&builder, context, a_param);
    let clean_b = unmark_ptr(&builder, context, b_param);

    let len_a = builder
        .build_load(i64_t, clean_a, "")
        .unwrap()
        .into_int_value();
    let len_b = builder
        .build_load(i64_t, clean_b, "")
        .unwrap()
        .into_int_value();

    let a_short = builder
        .build_int_compare(IntPredicate::ULT, len_a, len_b, "")
        .unwrap();
    let min_len = builder
        .build_select(a_short, len_a, len_b, "")
        .unwrap()
        .into_int_value();

    let eight = i64_t.const_int(8, false);
    let i8_t = context.i8_type();
    let bytes_a = unsafe {
        builder.build_gep(i8_t, clean_a, &[eight], "").unwrap()
    };
    let bytes_b = unsafe {
        builder.build_gep(i8_t, clean_b, &[eight], "").unwrap()
    };

    let i_ptr = builder.build_alloca(i64_t, "i").unwrap();
    builder.build_store(i_ptr, i64_t.const_zero()).unwrap();
    builder.build_unconditional_branch(cond_bb).unwrap();

    builder.position_at_end(cond_bb);
    let i_val =
        builder.build_load(i64_t, i_ptr, "").unwrap().into_int_value();
    let has_more = builder
        .build_int_compare(IntPredicate::ULT, i_val, min_len, "")
        .unwrap();
    builder
        .build_conditional_branch(has_more, body_bb, check_bb)
        .unwrap();

    builder.position_at_end(body_bb);
    let ptr_ba = unsafe {
        builder.build_gep(i8_t, bytes_a, &[i_val], "").unwrap()
    };
    let ptr_bb = unsafe {
        builder.build_gep(i8_t, bytes_b, &[i_val], "").unwrap()
    };
    let val_a =
        builder.build_load(i8_t, ptr_ba, "").unwrap().into_int_value();
    let val_b =
        builder.build_load(i8_t, ptr_bb, "").unwrap().into_int_value();
    let diff = builder
        .build_int_compare(IntPredicate::NE, val_a, val_b, "")
        .unwrap();

    let diff_bb = context.append_basic_block(func, "diff");
    let next_bb = context.append_basic_block(func, "next");
    builder
        .build_conditional_branch(diff, diff_bb, next_bb)
        .unwrap();

    builder.position_at_end(diff_bb);
    let a_less = builder
        .build_int_compare(IntPredicate::ULT, val_a, val_b, "")
        .unwrap();
    let minus_one = i64_t.const_int((-1i64) as u64, true);
    let plus_one = i64_t.const_int(1, false);
    let res = builder
        .build_select(a_less, minus_one, plus_one, "")
        .unwrap();
    builder.build_return(Some(&res)).unwrap();

    builder.position_at_end(next_bb);
    let next_i = builder
        .build_int_add(i_val, i64_t.const_int(1, false), "")
        .unwrap();
    builder.build_store(i_ptr, next_i).unwrap();
    builder.build_unconditional_branch(cond_bb).unwrap();

    builder.position_at_end(check_bb);
    let len_less = builder
        .build_int_compare(IntPredicate::ULT, len_a, len_b, "")
        .unwrap();
    let len_gt = builder
        .build_int_compare(IntPredicate::UGT, len_a, len_b, "")
        .unwrap();
    let zero = i64_t.const_zero();
    let step1 = builder
        .build_select(len_gt, plus_one, zero, "")
        .unwrap()
        .into_int_value();
    let final_res = builder
        .build_select(len_less, minus_one, step1, "")
        .unwrap();
    builder.build_return(Some(&final_res)).unwrap();
    func
}

fn digits_symbol<'c>(
    context: &'c Context,
    module: &Module<'c>,
) -> FunctionValue<'c> {
    digits_of(context, module, 64)
}

fn digits_of<'c>(
    context: &'c Context,
    module: &Module<'c>,
    bits: u32,
) -> FunctionValue<'c> {
    let name = match bits {
        64 => "lang_digits".to_string(),
        _ => format!("lang_digits{bits}"),
    };
    if let Some(known) = module.get_function(&name) {
        return known;
    }
    let ptr_t = context.ptr_type(AddressSpace::default());
    let i64_t = context.i64_type();
    let num_t = if bits > 64 {
        context.i128_type()
    } else {
        i64_t
    };
    let i8_t = context.i8_type();
    let room = if bits > 64 { 44 } else { 24 };
    let fn_t = ptr_t.fn_type(&[num_t.into()], false);
    let func =
        module.add_function(&name, fn_t, Some(Linkage::Private));
    let entry = context.append_basic_block(func, "entry");

    let builder = context.create_builder();
    builder.position_at_end(entry);

    let val = func.get_nth_param(0).unwrap().into_int_value();
    let buf_t = i8_t.array_type(room);
    let buf = builder.build_alloca(buf_t, "buf").unwrap();
    let pos_ptr = builder.build_alloca(i64_t, "pos").unwrap();
    builder
        .build_store(pos_ptr, i64_t.const_int(u64::from(room), false))
        .unwrap();

    let u_ptr = builder.build_alloca(num_t, "u").unwrap();
    let is_neg_ptr =
        builder.build_alloca(context.bool_type(), "neg").unwrap();

    let zero = num_t.const_zero();
    let is_neg = builder
        .build_int_compare(IntPredicate::SLT, val, zero, "")
        .unwrap();
    builder.build_store(is_neg_ptr, is_neg).unwrap();
    let abs_val = builder.build_int_sub(zero, val, "").unwrap();
    let u_init =
        builder.build_select(is_neg, abs_val, val, "").unwrap();
    builder.build_store(u_ptr, u_init).unwrap();

    let loop_bb = context.append_basic_block(func, "digit_loop");
    let after_loop_bb = context.append_basic_block(func, "after_loop");
    builder.build_unconditional_branch(loop_bb).unwrap();

    builder.position_at_end(loop_bb);
    let u = builder
        .build_load(num_t, u_ptr, "")
        .unwrap()
        .into_int_value();
    let ten = num_t.const_int(10, false);
    let halves = |want_rem: bool| {
        if bits <= 64 {
            return if want_rem {
                builder.build_int_unsigned_rem(u, ten, "").unwrap()
            } else {
                builder.build_int_unsigned_div(u, ten, "").unwrap()
            };
        }
        let flag =
            context.bool_type().const_int(want_rem as u64, false);
        builder
            .build_call(
                udivrem128_symbol(context, module),
                &[u.into(), ten.into(), flag.into()],
                "",
            )
            .unwrap()
            .try_as_basic_value()
            .basic()
            .unwrap()
            .into_int_value()
    };
    let rem = halves(true);
    let rem_i8 = builder.build_int_truncate(rem, i8_t, "").unwrap();
    let char_0 = i8_t.const_int(b'0' as u64, false);
    let digit_char =
        builder.build_int_add(rem_i8, char_0, "").unwrap();

    let pos = builder
        .build_load(i64_t, pos_ptr, "")
        .unwrap()
        .into_int_value();
    let new_pos = builder
        .build_int_sub(pos, i64_t.const_int(1, false), "")
        .unwrap();
    builder.build_store(pos_ptr, new_pos).unwrap();

    let cell = unsafe {
        builder.build_gep(i8_t, buf, &[new_pos], "").unwrap()
    };
    builder.build_store(cell, digit_char).unwrap();

    let next_u = halves(false);
    builder.build_store(u_ptr, next_u).unwrap();
    let more = builder
        .build_int_compare(IntPredicate::UGT, next_u, zero, "")
        .unwrap();
    builder
        .build_conditional_branch(more, loop_bb, after_loop_bb)
        .unwrap();

    builder.position_at_end(after_loop_bb);
    let was_neg = builder
        .build_load(context.bool_type(), is_neg_ptr, "")
        .unwrap()
        .into_int_value();
    let neg_bb = context.append_basic_block(func, "neg_sign");
    let alloc_bb = context.append_basic_block(func, "alloc_block");
    builder
        .build_conditional_branch(was_neg, neg_bb, alloc_bb)
        .unwrap();

    builder.position_at_end(neg_bb);
    let cur_pos = builder
        .build_load(i64_t, pos_ptr, "")
        .unwrap()
        .into_int_value();
    let minus_pos = builder
        .build_int_sub(cur_pos, i64_t.const_int(1, false), "")
        .unwrap();
    builder.build_store(pos_ptr, minus_pos).unwrap();
    let minus_cell = unsafe {
        builder.build_gep(i8_t, buf, &[minus_pos], "").unwrap()
    };
    let minus_char = i8_t.const_int(b'-' as u64, false);
    builder.build_store(minus_cell, minus_char).unwrap();
    builder.build_unconditional_branch(alloc_bb).unwrap();

    builder.position_at_end(alloc_bb);
    let final_pos = builder
        .build_load(i64_t, pos_ptr, "")
        .unwrap()
        .into_int_value();
    let len = builder
        .build_int_sub(
            i64_t.const_int(u64::from(room), false),
            final_pos,
            "",
        )
        .unwrap();
    let eight = i64_t.const_int(8, false);
    let total = builder.build_int_add(len, eight, "").unwrap();

    let alloc_fn = alloc_symbol(context, module);
    let call_res =
        builder.build_call(alloc_fn, &[total.into()], "").unwrap();
    let inkwell::values::ValueKind::Basic(got_v) =
        call_res.try_as_basic_value()
    else {
        panic!("alloc returned void");
    };
    let block = got_v.into_pointer_value();

    builder.build_store(block, len).unwrap();

    let dst_data = unsafe {
        builder.build_gep(i8_t, block, &[eight], "").unwrap()
    };
    let src_data = unsafe {
        builder.build_gep(i8_t, buf, &[final_pos], "").unwrap()
    };
    let copy_fn = bytes_symbol(context, module);
    builder
        .build_call(
            copy_fn,
            &[dst_data.into(), src_data.into(), len.into()],
            "",
        )
        .unwrap();

    builder.build_return(Some(&block)).unwrap();
    func
}

fn udivrem128_symbol<'c>(
    context: &'c Context,
    module: &Module<'c>,
) -> FunctionValue<'c> {
    const NAME: &str = "lang_udivrem128";
    if let Some(known) = module.get_function(NAME) {
        return known;
    }
    let w = context.i128_type();
    let i32_t = context.i32_type();
    let flag_t = context.bool_type();
    let fn_t = w.fn_type(&[w.into(), w.into(), flag_t.into()], false);
    let func = module.add_function(NAME, fn_t, Some(Linkage::Private));
    let entry = context.append_basic_block(func, "entry");
    let step = context.append_basic_block(func, "step");
    let body = context.append_basic_block(func, "body");
    let done = context.append_basic_block(func, "done");
    let b = context.create_builder();
    let n = func.get_nth_param(0).unwrap().into_int_value();
    let d = func.get_nth_param(1).unwrap().into_int_value();
    let want = func.get_nth_param(2).unwrap().into_int_value();
    b.position_at_end(entry);
    let q_at = b.build_alloca(w, "q").unwrap();
    let r_at = b.build_alloca(w, "r").unwrap();
    let i_at = b.build_alloca(i32_t, "i").unwrap();
    b.build_store(q_at, w.const_zero()).unwrap();
    b.build_store(r_at, w.const_zero()).unwrap();
    b.build_store(i_at, i32_t.const_int(128, false)).unwrap();
    b.build_unconditional_branch(step).unwrap();
    b.position_at_end(step);
    let i = b.build_load(i32_t, i_at, "").unwrap().into_int_value();
    let over = b
        .build_int_compare(IntPredicate::EQ, i, i32_t.const_zero(), "")
        .unwrap();
    b.build_conditional_branch(over, done, body).unwrap();
    b.position_at_end(body);
    let k = b.build_int_sub(i, i32_t.const_int(1, false), "").unwrap();
    b.build_store(i_at, k).unwrap();
    let k = b.build_int_z_extend(k, w, "").unwrap();
    let one = w.const_int(1, false);
    let bit = b.build_right_shift(n, k, false, "").unwrap();
    let bit = b.build_and(bit, one, "").unwrap();
    let r = b.build_load(w, r_at, "").unwrap().into_int_value();
    let r = b.build_left_shift(r, one, "").unwrap();
    let r = b.build_or(r, bit, "").unwrap();
    let fits = b
        .build_int_compare(IntPredicate::UGE, r, d, "")
        .unwrap();
    let less = b.build_int_sub(r, d, "").unwrap();
    let r = b.build_select(fits, less, r, "").unwrap();
    b.build_store(r_at, r).unwrap();
    let mark = b.build_left_shift(one, k, "").unwrap();
    let mark = b.build_select(fits, mark, w.const_zero(), "").unwrap();
    let q = b.build_load(w, q_at, "").unwrap().into_int_value();
    let q = b.build_or(q, mark.into_int_value(), "").unwrap();
    b.build_store(q_at, q).unwrap();
    b.build_unconditional_branch(step).unwrap();
    b.position_at_end(done);
    let q = b.build_load(w, q_at, "").unwrap();
    let r = b.build_load(w, r_at, "").unwrap();
    let got = b.build_select(want, r, q, "").unwrap();
    b.build_return(Some(&got)).unwrap();
    func
}

impl<'a, 'c> Writing<'a, 'c> {
    fn unmark(
        &self,
        ptr: PointerValue<'c>,
    ) -> Result<PointerValue<'c>, Ungenerated> {
        let wide = self.context.i64_type();
        let int_val = self
            .builder
            .build_ptr_to_int(ptr, wide, "")
            .map_err(|_| self.refuse("ptrtoint failed".into()))?;
        let mask = wide.const_int(!1u64, false);
        let clean_int = self
            .builder
            .build_and(int_val, mask, "")
            .map_err(|_| self.refuse("and failed".into()))?;
        self.builder
            .build_int_to_ptr(
                clean_int,
                self.context.ptr_type(AddressSpace::default()),
                "",
            )
            .map_err(|_| self.refuse("inttoptr failed".into()))
    }

    fn text_compare(
        &self,
        op: lang_tree::BinOp,
        left: lang_graph::Reg,
        right: lang_graph::Reg,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let left_val = self.text_handle(left)?;
        let right_val = self.text_handle(right)?;
        let order_fn = order_symbol(self.context, self.module);
        let call_res = self
            .builder
            .build_call(
                order_fn,
                &[left_val.into(), right_val.into()],
                "",
            )
            .map_err(|_| self.refuse("order call failed".into()))?;
        let inkwell::values::ValueKind::Basic(got_v) =
            call_res.try_as_basic_value()
        else {
            return Err(self.refuse("order returned void".into()));
        };
        let cmp = got_v.into_int_value();
        let zero = self.context.i64_type().const_zero();
        let pred = match op {
            lang_tree::BinOp::Eq => IntPredicate::EQ,
            lang_tree::BinOp::Ne => IntPredicate::NE,
            lang_tree::BinOp::Lt => IntPredicate::SLT,
            lang_tree::BinOp::Le => IntPredicate::SLE,
            lang_tree::BinOp::Gt => IntPredicate::SGT,
            lang_tree::BinOp::Ge => IntPredicate::SGE,
            _ => {
                return Err(self.unsupported(format!(
                    "operation {op:?} on string is not supported"
                )));
            }
        };
        let cond = self
            .builder
            .build_int_compare(pred, cmp, zero, "")
            .map_err(|_| self.refuse("compare did not fit".into()))?;
        Ok(cond.into())
    }

    fn text_len(
        &self,
        base: lang_graph::Reg,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let text_val = self.text_handle(base)?;
        let chars_fn = chars_symbol(self.context, self.module);
        let call_res = self
            .builder
            .build_call(chars_fn, &[text_val.into()], "")
            .map_err(|_| self.refuse("chars call failed".into()))?;
        let inkwell::values::ValueKind::Basic(count) =
            call_res.try_as_basic_value()
        else {
            return Err(self.refuse("chars returned void".into()));
        };
        Ok(count)
    }

    fn text_copy(
        &self,
        base: lang_graph::Reg,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let text_val = self.text_handle(base)?.into_pointer_value();
        self.text_copy_of(text_val).map(Into::into)
    }

    fn text_copy_of(
        &self,
        text_val: PointerValue<'c>,
    ) -> Result<PointerValue<'c>, Ungenerated> {
        let clean = self.unmark(text_val)?;
        let wide = self.context.i64_type();
        let len = self
            .builder
            .build_load(wide, clean, "")
            .map_err(|_| self.refuse("load text len failed".into()))?
            .into_int_value();
        let eight = wide.const_int(8, false);
        let total = self
            .builder
            .build_int_add(len, eight, "")
            .map_err(|_| self.refuse("add did not fit".into()))?;
        let alloc_fn = alloc_symbol(self.context, self.module);
        let call_res = self
            .builder
            .build_call(alloc_fn, &[total.into()], "")
            .map_err(|_| self.refuse("alloc failed".into()))?;
        let inkwell::values::ValueKind::Basic(got_v) =
            call_res.try_as_basic_value()
        else {
            return Err(self.refuse("alloc returned void".into()));
        };
        let block = got_v.into_pointer_value();
        self.builder
            .build_store(block, len)
            .map_err(|_| self.refuse("store len failed".into()))?;
        let i8_t = self.context.i8_type();
        let dst_data = unsafe {
            self.builder
                .build_gep(i8_t, block, &[eight], "")
                .map_err(|_| self.refuse("gep failed".into()))?
        };
        let src_data = unsafe {
            self.builder
                .build_gep(i8_t, clean, &[eight], "")
                .map_err(|_| self.refuse("gep failed".into()))?
        };
        let copy_fn = bytes_symbol(self.context, self.module);
        self.builder
            .build_call(
                copy_fn,
                &[dst_data.into(), src_data.into(), len.into()],
                "",
            )
            .map_err(|_| self.refuse("bytes copy failed".into()))?;
        Ok(block)
    }

    fn is_u64(kind: Kind) -> bool {
        kind == Kind::Int {
            bits: 64,
            signed: false,
        }
    }

    fn join_in_heap(
        &self,
        pieces: &[lang_graph::Piece],
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let wide = self.context.i64_type();
        let i8_t = self.context.i8_type();
        let eight = wide.const_int(8, false);

        struct PiecePart<'c> {
            clean_ptr: PointerValue<'c>,
            len: IntValue<'c>,
            is_temp: bool,
        }

        let mut parts = Vec::new();
        for p in pieces {
            match p {
                lang_graph::Piece::Text(s) => {
                    let h = self
                        .text_constant(s)?
                        .into_pointer_value();
                    let clean = self.unmark(h)?;
                    let len = wide.const_int(s.len() as u64, false);
                    parts.push(PiecePart {
                        clean_ptr: clean,
                        len,
                        is_temp: false,
                    });
                }
                lang_graph::Piece::Value(reg) => {
                    let kind = self.body.places.get(&reg.0).copied();
                    let sign = self.body.forms.get(&reg.0)
                        == Some(&Form::Char);
                    if sign {
                        let block = self.char_text(
                            self.got(*reg)?.into_int_value(),
                        )?;
                        let len = self
                            .builder
                            .build_load(wide, block, "")
                            .map_err(|_| {
                                self.refuse("load failed".into())
                            })?
                            .into_int_value();
                        parts.push(PiecePart {
                            clean_ptr: block,
                            len,
                            is_temp: false,
                        });
                    } else if kind == Some(Kind::Text) {
                        let h = self.got(*reg)?.into_pointer_value();
                        let clean = self.unmark(h)?;
                        let len = self
                            .builder
                            .build_load(wide, clean, "")
                            .map_err(|_| {
                                self.refuse("load failed".into())
                            })?
                            .into_int_value();
                        parts.push(PiecePart {
                            clean_ptr: clean,
                            len,
                            is_temp: false,
                        });
                    } else if kind == Some(Kind::Bool) {
                        let t = self.literal(r#""true""#)?
                            .into_pointer_value();
                        let f = self.literal(r#""false""#)?
                            .into_pointer_value();
                        let cond = self.got(*reg)?.into_int_value();
                        let chosen = self
                            .builder
                            .build_select(cond, t, f, "")
                            .map_err(|_| {
                                self.refuse("select failed".into())
                            })?
                            .into_pointer_value();
                        let clean = self.unmark(chosen)?;
                        let len = self
                            .builder
                            .build_load(wide, clean, "")
                            .map_err(|_| {
                                self.refuse("load failed".into())
                            })?
                            .into_int_value();
                        parts.push(PiecePart {
                            clean_ptr: clean,
                            len,
                            is_temp: false,
                        });
                    } else if let Some(Kind::Int { signed, bits }) =
                        kind.filter(|k| !Self::is_u64(*k))
                            .filter(|k| {
                                !matches!(k, Kind::Int { bits, .. }
                                    if *bits > 64)
                            })
                    {
                        if bits <= 64 {
                            let whole = self.whole(*reg)?;
                            let wide_v =
                                self.widen(whole, wide, signed)?;
                            let d_fn = digits_symbol(
                                self.context,
                                self.module,
                            );
                            let c_res = self
                                .builder
                                .build_call(d_fn, &[wide_v.into()], "")
                                .map_err(|_| {
                                    self.refuse("digits failed".into())
                                })?;
                            let inkwell::values::ValueKind::Basic(g) =
                                c_res.try_as_basic_value()
                            else {
                                return Err(
                                    self.refuse("void digits".into()),
                                );
                            };
                            let temp = g.into_pointer_value();
                            let len = self
                                .builder
                                .build_load(wide, temp, "")
                                .map_err(|_| {
                                    self.refuse("load failed".into())
                                })?
                                .into_int_value();
                            parts.push(PiecePart {
                                clean_ptr: temp,
                                len,
                                is_temp: true,
                            });
                        } else {
                            return Err(self.unsupported(format!(
                                "join of i{bits} is not generated"
                            )));
                        }
                    } else {
                        let text = self.shown_text(*reg)?;
                        let len = self
                            .builder
                            .build_load(wide, text, "")
                            .map_err(|_| {
                                self.refuse("load failed".into())
                            })?
                            .into_int_value();
                        parts.push(PiecePart {
                            clean_ptr: text,
                            len,
                            is_temp: true,
                        });
                    }
                }
            }
        }

        let mut total_len = wide.const_zero();
        for part in &parts {
            total_len = self
                .builder
                .build_int_add(total_len, part.len, "")
                .map_err(|_| self.refuse("sum len failed".into()))?;
        }

        let total_bytes = self
            .builder
            .build_int_add(total_len, eight, "")
            .map_err(|_| self.refuse("add 8 failed".into()))?;
        let alloc_fn = alloc_symbol(self.context, self.module);
        let call_res = self
            .builder
            .build_call(alloc_fn, &[total_bytes.into()], "")
            .map_err(|_| self.refuse("alloc failed".into()))?;
        let inkwell::values::ValueKind::Basic(got_v) =
            call_res.try_as_basic_value()
        else {
            return Err(self.refuse("alloc returned void".into()));
        };
        let block = got_v.into_pointer_value();

        self.builder
            .build_store(block, total_len)
            .map_err(|_| self.refuse("store len failed".into()))?;

        let cur_ptr = self
            .builder
            .build_alloca(
                self.context.ptr_type(AddressSpace::default()),
                "cur_dst",
            )
            .map_err(|_| self.refuse("alloca failed".into()))?;
        let dst_start = unsafe {
            self.builder
                .build_gep(i8_t, block, &[eight], "")
                .map_err(|_| self.refuse("gep failed".into()))?
        };
        self.builder
            .build_store(cur_ptr, dst_start)
            .map_err(|_| self.refuse("store failed".into()))?;

        let copy_fn = bytes_symbol(self.context, self.module);
        for part in &parts {
            let cur_dst = self
                .builder
                .build_load(
                    self.context.ptr_type(AddressSpace::default()),
                    cur_ptr,
                    "",
                )
                .map_err(|_| self.refuse("load failed".into()))?
                .into_pointer_value();
            let src_data = unsafe {
                self.builder
                    .build_gep(i8_t, part.clean_ptr, &[eight], "")
                    .map_err(|_| self.refuse("gep src failed".into()))?
            };
            let args = [
                cur_dst.into(),
                src_data.into(),
                part.len.into(),
            ];
            self.builder
                .build_call(copy_fn, &args, "")
                .map_err(|_| self.refuse("copy failed".into()))?;
            let next_dst = unsafe {
                self.builder
                    .build_gep(i8_t, cur_dst, &[part.len], "")
                    .map_err(|_| self.refuse("gep failed".into()))?
            };
            self.builder
                .build_store(cur_ptr, next_dst)
                .map_err(|_| self.refuse("store failed".into()))?;
        }

        let free_fn = freeing_symbol(self.context, self.module);
        for part in &parts {
            if part.is_temp {
                self.builder
                    .build_call(free_fn, &[part.clean_ptr.into()], "")
                    .map_err(|_| {
                        self.refuse("free temp failed".into())
                    })?;
            }
        }
        Ok(block.into())
    }
}

fn freeing_symbol<'c>(
    context: &'c Context,
    module: &Module<'c>,
) -> FunctionValue<'c> {
    const NAME: &str = "lang_free";
    if let Some(known) = module.get_function(NAME) {
        return known;
    }
    let handle = context.ptr_type(AddressSpace::default());
    let kind = context.void_type().fn_type(&[handle.into()], false);
    module.add_function(NAME, kind, Some(Linkage::External))
}

fn split_edges<'c>(
    context: &'c Context,
    function: FunctionValue<'c>,
    freeing: &[lang_graph::Freed],
    exits: &[(u32, u32)],
) -> HashMap<(u32, u32), BasicBlock<'c>> {
    let mut out = HashMap::new();
    let on_edges = freeing.iter().filter_map(|f| match f.at {
        lang_graph::Where::OnEdge(from, to) => Some((from.0, to.0)),
        _ => None,
    });
    for (from, to) in on_edges.chain(exits.iter().copied()) {
        out.entry((from, to)).or_insert_with(|| {
            context.append_basic_block(
                function,
                &format!("e{from}to{to}"),
            )
        });
    }
    out
}

impl<'a, 'c> Writing<'a, 'c> {
    fn target(&self, to: lang_graph::BlockId) -> BasicBlock<'c> {
        match self.edges.get(&(self.at as u32, to.0)) {
            Some(edge) => *edge,
            None => self.blocks[to.0 as usize],
        }
    }

    fn freeing_after(&mut self, at: usize) -> Result<(), Ungenerated> {
        let here = lang_graph::Where::After(
            lang_graph::BlockId(self.at as u32),
            at,
        );
        for binding in self.named(here) {
            self.free(binding)?;
        }
        Ok(())
    }

    fn edges_done(&mut self) -> Result<(), Ungenerated> {
        let mut edges: Vec<_> =
            self.edges.iter().map(|(at, b)| (*at, *b)).collect();
        edges.sort_by_key(|(at, _)| *at);
        for ((from, to), block) in edges {
            self.builder.position_at_end(block);
            self.at = from as usize;
            let here = lang_graph::Where::OnEdge(
                lang_graph::BlockId(from),
                lang_graph::BlockId(to),
            );
            for binding in self.named(here) {
                self.free(binding)?;
            }
            self.arenas_close(from, Some(to))?;
            self.builder
                .build_unconditional_branch(self.blocks[to as usize])
                .map_err(|_| {
                    self.refuse("edge jump did not fit".into())
                })?;
        }
        Ok(())
    }

    fn named(&self, here: lang_graph::Where) -> Vec<u32> {
        self.body
            .freeing
            .iter()
            .filter(|f| f.at == here)
            .map(|f| f.binding.0)
            .collect()
    }

    fn drop_held_value(
        &self,
        val: BasicValueEnum<'c>,
        held: &Held,
    ) -> Result<(), Ungenerated> {
        if *held == Held::Flat {
            return Ok(());
        }
        if by_handle(held) {
            return self.drop_call(val, held);
        }
        let at = if val.is_pointer_value() {
            val.into_pointer_value()
        } else {
            let slot = self.temp_slot(val.get_type())?;
            self.unaligned(self.builder.build_store(slot, val))?;
            slot
        };
        self.drop_at(at, held)
    }

    fn drop_at(
        &self,
        at: PointerValue<'c>,
        held: &Held,
    ) -> Result<(), Ungenerated> {
        if *held == Held::Flat {
            return Ok(());
        }
        let given = if by_handle(held) {
            let ptr_t = self.context.ptr_type(AddressSpace::default());
            self.load_at(at, 0, ptr_t.into())?
        } else {
            at.into()
        };
        self.drop_call(given, held)
    }

    fn drop_call(
        &self,
        given: BasicValueEnum<'c>,
        held: &Held,
    ) -> Result<(), Ungenerated> {
        let shapes = self.body.shapes;
        let target =
            drop_symbol(self.context, self.module, shapes, held)
                .ok_or_else(|| {
                    self.unsupported("release of this value".into())
                })?;
        self.builder
            .build_call(target, &[given.into()], "")
            .map_err(|_| self.refuse("release did not fit".into()))?;
        Ok(())
    }

    fn temp_slot(
        &self,
        ty: BasicTypeEnum<'c>,
    ) -> Result<PointerValue<'c>, Ungenerated> {
        let entry = self
            .builder
            .get_insert_block()
            .and_then(|b| b.get_parent())
            .and_then(|f| f.get_first_basic_block())
            .ok_or_else(|| self.refuse("no entry block".into()))?;
        let at_start = self.context.create_builder();
        match entry.get_first_instruction() {
            Some(first) => at_start.position_before(&first),
            None => at_start.position_at_end(entry),
        }
        at_start
            .build_alloca(ty, "tmp")
            .map_err(|_| self.refuse("no temporary slot".into()))
    }

    fn free(&mut self, binding: u32) -> Result<(), Ungenerated> {
        let held = self.body.held.get(&binding).unwrap_or(&Held::Flat);
        if *held == Held::Flat {
            return Ok(());
        }
        let kind = self
            .body
            .names
            .get(&binding)
            .copied()
            .ok_or(self.refuse("no kind for the name".into()))?;
        if let Some(slot) = self.slots.get(&binding) {
            shape_of(self.context, kind, self.body.shapes)
                .ok_or(self.refuse("no shape for the name".into()))?;
            self.drop_at(*slot, held)?;
        } else {
            let value = self.read_name(binding, kind)?;
            self.drop_held_value(value, held)?;
        }
        self.freed += 1;
        Ok(())
    }
}

type Parts<'c> = (IntValue<'c>, IntValue<'c>);
type Aligned<'c> = (IntValue<'c>, IntValue<'c>, IntValue<'c>);

fn decimal_parts(text: &str) -> Option<(i128, u32)> {
    let text = text.replace('_', "");
    let (sign, digits) = match text.strip_prefix('-') {
        Some(rest) => (-1i128, rest.to_string()),
        None => (1i128, text),
    };
    let (whole, frac) = match digits.find('.') {
        Some(i) => (&digits[..i], &digits[i + 1..]),
        None => (&digits[..], ""),
    };
    let mut units: i128 = 0;
    for c in whole.chars().chain(frac.chars()) {
        let d = c.to_digit(10)? as i128;
        units = units.checked_mul(10)?.checked_add(d * sign)?;
    }
    Some((units, frac.chars().count() as u32))
}

fn tens_table<'c>(
    context: &'c Context,
    module: &Module<'c>,
) -> GlobalValue<'c> {
    const NAME: &str = "lang_tens";
    if let Some(known) = module.get_global(NAME) {
        return known;
    }
    let w = context.i128_type();
    let values: Vec<IntValue> = (0..=38u32)
        .map(|n| {
            let v = 10u128.pow(n);
            let halves = [v as u64, (v >> 64) as u64];
            w.const_int_arbitrary_precision(&halves)
        })
        .collect();
    let init = w.const_array(&values);
    let table = module.add_global(init.get_type(), None, NAME);
    table.set_linkage(Linkage::Private);
    table.set_constant(true);
    table.set_initializer(&init);
    table
}

fn trap_because_symbol<'c>(
    context: &'c Context,
    module: &Module<'c>,
) -> FunctionValue<'c> {
    const NAME: &str = "lang_trap_because";
    if let Some(known) = module.get_function(NAME) {
        return known;
    }
    let site = context.i32_type();
    let table = context.ptr_type(AddressSpace::default());
    let word = context.i64_type();
    let kind = context.void_type().fn_type(
        &[
            site.into(),
            table.into(),
            word.into(),
            word.into(),
            word.into(),
        ],
        false,
    );
    module.add_function(NAME, kind, Some(Linkage::External))
}

fn trap_symbol<'c>(
    context: &'c Context,
    module: &Module<'c>,
) -> FunctionValue<'c> {
    const NAME: &str = "lang_trap";
    if let Some(known) = module.get_function(NAME) {
        return known;
    }
    let site = context.i32_type();
    let table = context.ptr_type(AddressSpace::default());
    let detail = context.i64_type();
    let kind = context.void_type().fn_type(
        &[
            site.into(),
            table.into(),
            detail.into(),
            detail.into(),
        ],
        false,
    );
    module.add_function(NAME, kind, Some(Linkage::External))
}

impl<'a, 'c> Writing<'a, 'c> {
    fn counted(
        &self,
        op: lang_tree::BinOp,
        left: IntValue<'c>,
        mut right: IntValue<'c>,
        signed: bool,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        use lang_tree::BinOp as B;
        let narrow = left.get_type();
        let bits = narrow.get_bit_width();

        if matches!(op, B::Div | B::Rem) {
            let zero = narrow.const_zero();
            let bad = self.compare(IntPredicate::EQ, right, zero)?;
            self.guard(bad, Reason::DivisionByZero)?;
            let one = narrow.const_int(1, false);
            let right = self.softened(bad, one, right)?;
            return self.divided(op, left, right, signed);
        }
        if matches!(op, B::Shl | B::Shr) {
            let width = narrow.const_int(u64::from(bits), false);
            let wide_shift = if signed {
                IntPredicate::SGE
            } else {
                IntPredicate::UGE
            };
            let mut bad = self.compare(wide_shift, right, width)?;
            if signed {
                let zero = narrow.const_zero();
                let below =
                    self.compare(IntPredicate::SLT, right, zero)?;
                bad = self.builder.build_or(bad, below, "").map_err(
                    |_| self.refuse("condition did not fit".into()),
                )?;
            }
            self.guard(bad, Reason::ArithmeticOverflow)?;
            let zero = narrow.const_zero();
            right = self.softened(bad, zero, right)?;
        }

        let wide = self
            .context
            .custom_width_int_type(
                NonZeroU32::new(bits * 2)
                    .ok_or(self.refuse("width is zero".into()))?,
            )
            .map_err(|_| self.refuse("no double width".into()))?;
        let a = self.widen(left, wide, signed)?;
        let b = self.widen(right, wide, signed)?;
        let made = match (op, signed) {
            (B::Add, _) => self.builder.build_int_add(a, b, ""),
            (B::Sub, _) => self.builder.build_int_sub(a, b, ""),
            (B::Mul, _) => self.builder.build_int_mul(a, b, ""),
            (B::Shl, _) => self.builder.build_left_shift(a, b, ""),
            (B::Shr, _) => {
                self.builder.build_right_shift(a, b, signed, "")
            }
            _ => {
                return Err(self.refuse("not a counting one".into()));
            }
        };
        let made = made.map_err(|_| {
            self.refuse("operation did not fit".into())
        })?;

        if !matches!(op, B::Shr)
            && self.has_site(Reason::ArithmeticOverflow)
        {
            let (low, high) = bounds(bits, signed);
            let least = self.whole_of(wide, &low)?;
            let most = self.whole_of(wide, &high)?;
            let under =
                self.compare(IntPredicate::SLT, made, least)?;
            let over = self.compare(IntPredicate::SGT, made, most)?;
            let bad = self.builder.build_or(under, over, "").map_err(
                |_| self.refuse("condition did not fit".into()),
            )?;
            self.guard(bad, Reason::ArithmeticOverflow)?;
        }
        self.builder
            .build_int_truncate(made, narrow, "")
            .map(Into::into)
            .map_err(|_| self.refuse("truncation did not fit".into()))
    }

    fn divided(
        &self,
        op: lang_tree::BinOp,
        left: IntValue<'c>,
        right: IntValue<'c>,
        signed: bool,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        use lang_tree::BinOp as B;
        let narrow = left.get_type();
        let mut right = right;
        if signed {
            let bits = narrow.get_bit_width();
            let (low, _) = bounds(bits, true);
            let least = self.whole_of(narrow, &low)?;
            let minus = narrow.const_all_ones();
            let edge = self.compare(IntPredicate::EQ, left, least)?;
            let by = self.compare(IntPredicate::EQ, right, minus)?;
            let bad = self.builder.build_and(edge, by, "").map_err(
                |_| self.refuse("condition did not fit".into()),
            )?;
            if op == B::Div {
                self.guard(bad, Reason::ArithmeticOverflow)?;
                let one = narrow.const_int(1, false);
                right = self.softened(bad, one, right)?;
            } else {
                let one = narrow.const_int(1, false);
                right = self
                    .builder
                    .build_select(bad, one, right, "")
                    .map_err(|_| {
                        self.refuse("divisor did not fit".into())
                    })?
                    .into_int_value();
            }
        }
        if narrow.get_bit_width() > 64 {
            let rem = op == B::Rem;
            return self.wide_divided(rem, left, right, signed);
        }
        let b = &self.builder;
        let made = match (op, signed) {
            (B::Div, true) => b.build_int_signed_div(left, right, ""),
            (B::Div, false) => {
                b.build_int_unsigned_div(left, right, "")
            }
            (B::Rem, true) => b.build_int_signed_rem(left, right, ""),
            (B::Rem, false) => {
                b.build_int_unsigned_rem(left, right, "")
            }
            _ => return Err(self.refuse("not a division".into())),
        };
        made.map(Into::into)
            .map_err(|_| self.refuse("division did not fit".into()))
    }

    fn decimal(&self, reg: lang_graph::Reg) -> bool {
        self.body.places.get(&reg.0) == Some(&Kind::Decimal)
    }

    fn dec_value(
        &self,
        units: IntValue<'c>,
        scale: IntValue<'c>,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let shapes = self.body.shapes;
        let ty = shape_of(self.context, Kind::Decimal, shapes)
            .ok_or_else(|| fit("decimal type"))?
            .into_struct_type();
        let byte = b
            .build_int_truncate(scale, self.context.i8_type(), "")
            .map_err(|_| fit("trunc"))?;
        let v = b
            .build_insert_value(ty.const_zero(), units, 0, "")
            .map_err(|_| fit("insert"))?;
        let v = b
            .build_insert_value(v, byte, 1, "")
            .map_err(|_| fit("insert"))?;
        Ok(v.into_struct_value().into())
    }

    fn dec_const(
        &self,
        units: i128,
        scale: u32,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let w = self.context.i128_type();
        let u = units as u128;
        let halves = [u as u64, (u >> 64) as u64];
        let units = w.const_int_arbitrary_precision(&halves);
        let i32_t = self.context.i32_type();
        let scale = i32_t.const_int(u64::from(scale), false);
        self.dec_value(units, scale)
    }

    fn dec_parts(
        &self,
        reg: lang_graph::Reg,
    ) -> Result<(IntValue<'c>, IntValue<'c>), Ungenerated> {
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let i32_t = self.context.i32_type();
        let got = self.got(reg)?;
        match self.body.places.get(&reg.0) {
            Some(Kind::Decimal) => {
                let v = got.into_struct_value();
                let u = b
                    .build_extract_value(v, 0, "")
                    .map_err(|_| fit("units"))?
                    .into_int_value();
                let s = b
                    .build_extract_value(v, 1, "")
                    .map_err(|_| fit("scale"))?
                    .into_int_value();
                let s = b
                    .build_int_z_extend(s, i32_t, "")
                    .map_err(|_| fit("zext"))?;
                Ok((u, s))
            }
            Some(Kind::Int { signed, .. }) => {
                let w = self.context.i128_type();
                let u = self.widen(got.into_int_value(), w, *signed)?;
                Ok((u, i32_t.const_zero()))
            }
            _ => Err(fit("not a decimal")),
        }
    }

    fn tens(
        &self,
        n: IntValue<'c>,
    ) -> Result<IntValue<'c>, Ungenerated> {
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let table = tens_table(self.context, self.module);
        let w = self.context.i128_type();
        let zero = self.context.i32_type().const_zero();
        let at = unsafe {
            b.build_gep(
                w.array_type(39),
                table.as_pointer_value(),
                &[zero, n],
                "",
            )
        }
        .map_err(|_| fit("gep"))?;
        let got = b.build_load(w, at, "").map_err(|_| fit("load"))?;
        if let Some(i) = got.as_instruction_value() {
            let _ = i.set_alignment(1);
        }
        Ok(got.into_int_value())
    }

    fn dec_fit(
        &self,
        v: IntValue<'c>,
    ) -> Result<IntValue<'c>, Ungenerated> {
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let w = self.context.i128_type();
        let short = b
            .build_int_truncate(v, w, "")
            .map_err(|_| fit("trunc"))?;
        let back = b
            .build_int_s_extend(short, v.get_type(), "")
            .map_err(|_| fit("sext"))?;
        let lost = b
            .build_int_compare(IntPredicate::NE, back, v, "")
            .map_err(|_| fit("compare"))?;
        self.guard(lost, Reason::ArithmeticOverflow)?;
        Ok(short)
    }

    fn dec_mul(
        &self,
        a: IntValue<'c>,
        b2: IntValue<'c>,
    ) -> Result<IntValue<'c>, Ungenerated> {
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let w2 = self.context.custom_width_int_type(
            NonZeroU32::new(256).ok_or_else(|| fit("width"))?,
        );
        let w2 = w2.map_err(|_| fit("no double width"))?;
        let sext = |v| {
            b.build_int_s_extend(v, w2, "").map_err(|_| fit("sext"))
        };
        let (x, y) = (sext(a)?, sext(b2)?);
        let r = b.build_int_mul(x, y, "").map_err(|_| fit("mul"))?;
        self.dec_fit(r)
    }

    fn dec_align(
        &self,
        (au, asc): Parts<'c>,
        (bu, bsc): Parts<'c>,
    ) -> Result<Aligned<'c>, Ungenerated> {
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let bigger = b
            .build_int_compare(IntPredicate::UGT, asc, bsc, "")
            .map_err(|_| fit("compare"))?;
        let scale = b
            .build_select(bigger, asc, bsc, "")
            .map_err(|_| fit("select"))?
            .into_int_value();
        let up = |u: IntValue<'c>, s: IntValue<'c>| {
            let gap =
                b.build_int_sub(scale, s, "").map_err(|_| fit("sub"))?;
            self.dec_mul(u, self.tens(gap)?)
        };
        Ok((up(au, asc)?, up(bu, bsc)?, scale))
    }

    fn dec_align_at(
        &self,
        (au, asc): Parts<'c>,
        (bu, bsc): Parts<'c>,
        site: IntValue<'c>,
    ) -> Result<Aligned<'c>, Ungenerated> {
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let bigger = b
            .build_int_compare(IntPredicate::UGT, asc, bsc, "")
            .map_err(|_| fit("compare"))?;
        let scale = b
            .build_select(bigger, asc, bsc, "")
            .map_err(|_| fit("select"))?
            .into_int_value();
        let up = |u: IntValue<'c>, s: IntValue<'c>| {
            let gap =
                b.build_int_sub(scale, s, "").map_err(|_| fit("sub"))?;
            self.dec_mul_at(u, self.tens(gap)?, site)
        };
        Ok((up(au, asc)?, up(bu, bsc)?, scale))
    }

    fn dec_mul_at(
        &self,
        a: IntValue<'c>,
        b2: IntValue<'c>,
        site: IntValue<'c>,
    ) -> Result<IntValue<'c>, Ungenerated> {
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let w2 = self.context.custom_width_int_type(
            NonZeroU32::new(256).ok_or_else(|| fit("width"))?,
        );
        let w2 = w2.map_err(|_| fit("no double width"))?;
        let sext = |v| {
            b.build_int_s_extend(v, w2, "").map_err(|_| fit("sext"))
        };
        let (x, y) = (sext(a)?, sext(b2)?);
        let r = b.build_int_mul(x, y, "").map_err(|_| fit("mul"))?;
        self.dec_fit_at(r, site)
    }

    fn dec_fit_at(
        &self,
        v: IntValue<'c>,
        site: IntValue<'c>,
    ) -> Result<IntValue<'c>, Ungenerated> {
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let w = self.context.i128_type();
        let short = b
            .build_int_truncate(v, w, "")
            .map_err(|_| fit("trunc"))?;
        let back = b
            .build_int_s_extend(short, v.get_type(), "")
            .map_err(|_| fit("sext"))?;
        let lost = b
            .build_int_compare(IntPredicate::NE, back, v, "")
            .map_err(|_| fit("compare"))?;
        self.guard_site(lost, site)?;
        Ok(short)
    }

    fn guard_site(
        &self,
        bad: IntValue<'c>,
        site: IntValue<'c>,
    ) -> Result<(), Ungenerated> {
        let table = self.table.ok_or_else(|| {
            self.refuse("the site table was not built".into())
        })?;
        let function = self.function()?;
        let bang = self.context.append_basic_block(function, "bad");
        let good = self.context.append_basic_block(function, "ok");
        self.builder
            .build_conditional_branch(bad, bang, good)
            .map_err(|_| self.refuse("branch did not fit".into()))?;
        self.builder.position_at_end(bang);
        let target = trap_symbol(self.context, self.module);
        let zero = self.context.i64_type().const_zero();
        self.builder
            .build_call(
                target,
                &[
                    site.into(),
                    table.into(),
                    zero.into(),
                    zero.into(),
                ],
                "",
            )
            .map_err(|_| self.refuse("trap did not fit".into()))?;
        self.builder
            .build_unreachable()
            .map_err(|_| {
                self.refuse("unreachable did not fit".into())
            })?;
        self.builder.position_at_end(good);
        Ok(())
    }

    fn dec_neg(
        &self,
        value: lang_graph::Reg,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let (u, s) = self.dec_parts(value)?;
        let w = self.context.i128_type();
        let least = self.dec_least()?;
        let edge = b
            .build_int_compare(IntPredicate::EQ, u, least, "")
            .map_err(|_| fit("compare"))?;
        self.guard(edge, Reason::ArithmeticOverflow)?;
        let neg = b
            .build_int_sub(w.const_zero(), u, "")
            .map_err(|_| fit("sub"))?;
        self.dec_value(neg, s)
    }

    fn dec_binary(
        &self,
        op: lang_tree::BinOp,
        left: lang_graph::Reg,
        right: lang_graph::Reg,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        use lang_tree::BinOp as B;
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let i32_t = self.context.i32_type();
        let w = self.context.i128_type();
        let a = self.dec_parts(left)?;
        let c = self.dec_parts(right)?;
        let pred = match op {
            B::Eq => Some(IntPredicate::EQ),
            B::Ne => Some(IntPredicate::NE),
            B::Lt => Some(IntPredicate::SLT),
            B::Le => Some(IntPredicate::SLE),
            B::Gt => Some(IntPredicate::SGT),
            B::Ge => Some(IntPredicate::SGE),
            _ => None,
        };
        if let Some(pred) = pred {
            let (x, y, _) = self.dec_align(a, c)?;
            return b
                .build_int_compare(pred, x, y, "")
                .map(Into::into)
                .map_err(|_| fit("compare"));
        }
        let zero_by = |u: IntValue<'c>| -> Result<IntValue<'c>, Ungenerated> {
            let zero = w.const_zero();
            let none = b
                .build_int_compare(IntPredicate::EQ, u, zero, "")
                .map_err(|_| fit("compare"))?;
            self.guard(none, Reason::DivisionByZero)?;
            Ok(none)
        };
        match op {
            B::Add | B::Sub => {
                let (x, y, s) = self.dec_align(a, c)?;
                let wide = NonZeroU32::new(256)
                    .ok_or_else(|| fit("width"))?;
                let w2 = self
                    .context
                    .custom_width_int_type(wide)
                    .map_err(|_| fit("no double width"))?;
                let sext = |v| {
                    b.build_int_s_extend(v, w2, "")
                        .map_err(|_| fit("sext"))
                };
                let (xx, yy) = (sext(x)?, sext(y)?);
                let r = if op == B::Add {
                    b.build_int_add(xx, yy, "")
                } else {
                    b.build_int_sub(xx, yy, "")
                }
                .map_err(|_| fit("add"))?;
                self.dec_value(self.dec_fit(r)?, s)
            }
            B::Mul => {
                let s = b
                    .build_int_add(a.1, c.1, "")
                    .map_err(|_| fit("add"))?;
                let most = i32_t.const_int(28, false);
                let past = b
                    .build_int_compare(IntPredicate::UGT, s, most, "")
                    .map_err(|_| fit("compare"))?;
                self.guard(past, Reason::ArithmeticOverflow)?;
                self.dec_value(self.dec_mul(a.0, c.0)?, s)
            }
            B::Rem => {
                let bad = zero_by(c.0)?;
                let (x, y, s) = self.dec_align(a, c)?;
                let one = w.const_int(1, false);
                let y = self.softened(bad, one, y)?;
                let least = self.dec_least()?;
                let minus = w.const_all_ones();
                let at_least = b
                    .build_int_compare(IntPredicate::EQ, x, least, "")
                    .map_err(|_| fit("compare"))?;
                let by_minus = b
                    .build_int_compare(IntPredicate::EQ, y, minus, "")
                    .map_err(|_| fit("compare"))?;
                let bad = b
                    .build_and(at_least, by_minus, "")
                    .map_err(|_| fit("and"))?;
                self.guard(bad, Reason::ArithmeticOverflow)?;
                let r = self.wide_divided(true, x, y, true)?;
                self.dec_value(r.into_int_value(), s)
            }
            B::Div => {
                let bad = zero_by(c.0)?;
                let most = i32_t.const_int(28, false);
                let bigger = b
                    .build_int_compare(IntPredicate::UGT, a.1, c.1, "")
                    .map_err(|_| fit("compare"))?;
                let s = b
                    .build_select(bigger, a.1, c.1, "")
                    .map_err(|_| fit("select"))?
                    .into_int_value();
                let s = b
                    .build_int_add(s, i32_t.const_int(8, false), "")
                    .map_err(|_| fit("add"))?;
                let past = b
                    .build_int_compare(IntPredicate::UGT, s, most, "")
                    .map_err(|_| fit("compare"))?;
                let s = b
                    .build_select(past, most, s, "")
                    .map_err(|_| fit("select"))?
                    .into_int_value();
                let (x, y, _) = self.dec_align(a, c)?;
                let one = w.const_int(1, false);
                let y = self.softened(bad, one, y)?;
                let num = self.dec_mul(x, self.tens(s)?)?;
                let q = self.wide_divided(false, num, y, true)?;
                let r = self.wide_divided(true, num, y, true)?;
                let (q, r) = (q.into_int_value(), r.into_int_value());
                let least = self.dec_least()?;
                let at_least = b
                    .build_int_compare(IntPredicate::EQ, y, least, "")
                    .map_err(|_| fit("compare"))?;
                self.guard(at_least, Reason::ArithmeticOverflow)?;
                let size = |v: IntValue<'c>| {
                    let below = b
                        .build_int_compare(
                            IntPredicate::SLT,
                            v,
                            w.const_zero(),
                            "",
                        )
                        .map_err(|_| fit("compare"))?;
                    let minus = b
                        .build_int_sub(w.const_zero(), v, "")
                        .map_err(|_| fit("sub"))?;
                    b.build_select(below, minus, v, "")
                        .map(|s| s.into_int_value())
                        .map_err(|_| fit("select"))
                };
                let left_part = size(r)?;
                let whole = size(y)?;
                let rest = b
                    .build_int_sub(whole, left_part, "")
                    .map_err(|_| fit("sub"))?;
                let ge = IntPredicate::SGE;
                let up = b
                    .build_int_compare(ge, left_part, rest, "")
                    .map_err(|_| fit("compare"))?;
                let below = |v| {
                    let zero = w.const_zero();
                    b.build_int_compare(IntPredicate::SLT, v, zero, "")
                        .map_err(|_| fit("compare"))
                };
                let (n_neg, y_neg) = (below(num)?, below(y)?);
                let negative = b
                    .build_xor(n_neg, y_neg, "")
                    .map_err(|_| fit("xor"))?;
                let one = w.const_int(1, false);
                let minus = w.const_all_ones();
                let step = b
                    .build_select(negative, minus, one, "")
                    .map_err(|_| fit("select"))?
                    .into_int_value();
                let bump = b
                    .build_select(up, step, w.const_zero(), "")
                    .map_err(|_| fit("select"))?
                    .into_int_value();
                let units = b
                    .build_int_add(q, bump, "")
                    .map_err(|_| fit("add"))?;
                self.dec_value(units, s)
            }
            _ => Err(self.unsupported(format!("{op:?} on decimal"))),
        }
    }

    fn dec_least(&self) -> Result<IntValue<'c>, Ungenerated> {
        let w = self.context.i128_type();
        Ok(w.const_int_arbitrary_precision(&[0, 1u64 << 63]))
    }

    fn float(&self, reg: lang_graph::Reg) -> bool {
        let kind = self.body.places.get(&reg.0);
        matches!(kind, Some(Kind::Float { .. }))
    }

    fn as_double(
        &self,
        reg: lang_graph::Reg,
        bits: u32,
    ) -> Result<inkwell::values::FloatValue<'c>, Ungenerated> {
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let f64_t = self.context.f64_type();
        let got = self.got(reg)?;
        match self.body.places.get(&reg.0) {
            Some(Kind::Float { .. }) => b
                .build_float_ext(got.into_float_value(), f64_t, "")
                .map_err(|_| fit("fpext failed")),
            Some(Kind::Int { signed, .. }) => {
                let v = got.into_int_value();
                let d = match signed {
                    true => b.build_signed_int_to_float(v, f64_t, ""),
                    false => {
                        b.build_unsigned_int_to_float(v, f64_t, "")
                    }
                }
                .map_err(|_| fit("int to float failed"))?;
                self.narrowed(d, bits)
            }
            _ => Err(fit("not a number")),
        }
    }

    fn narrowed(
        &self,
        v: inkwell::values::FloatValue<'c>,
        bits: u32,
    ) -> Result<inkwell::values::FloatValue<'c>, Ungenerated> {
        if bits != 32 {
            return Ok(v);
        }
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let f32_t = self.context.f32_type();
        let f64_t = self.context.f64_type();
        let short = b
            .build_float_trunc(v, f32_t, "")
            .map_err(|_| fit("trunc"))?;
        b.build_float_ext(short, f64_t, "").map_err(|_| fit("ext"))
    }

    fn finite(
        &self,
        v: inkwell::values::FloatValue<'c>,
    ) -> Result<IntValue<'c>, Ungenerated> {
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let gap = b.build_float_sub(v, v, "").map_err(|_| fit("sub"))?;
        let zero = v.get_type().const_zero();
        let same = inkwell::FloatPredicate::OEQ;
        b.build_float_compare(same, gap, zero, "")
            .map_err(|_| fit("compare failed"))
    }

    fn float_neg(
        &self,
        reg: lang_graph::Reg,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let got = self.got(reg)?.into_float_value();
        self.builder
            .build_float_neg(got, "")
            .map(Into::into)
            .map_err(|_| self.refuse("neg did not fit".into()))
    }

    fn float_binary(
        &self,
        op: lang_tree::BinOp,
        left: lang_graph::Reg,
        right: lang_graph::Reg,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        use inkwell::FloatPredicate as P;
        use lang_tree::BinOp as B;
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let bits = [left, right]
            .iter()
            .find_map(|r| match self.body.places.get(&r.0) {
                Some(Kind::Float { bits }) => Some(*bits),
                _ => None,
            })
            .unwrap_or(64);
        let x = self.as_double(left, bits)?;
        let y = self.as_double(right, bits)?;
        let pred = match op {
            B::Eq => Some(P::OEQ),
            B::Ne => Some(P::UNE),
            B::Lt => Some(P::OLT),
            B::Le => Some(P::OLE),
            B::Gt => Some(P::OGT),
            B::Ge => Some(P::OGE),
            _ => None,
        };
        if let Some(pred) = pred {
            return b
                .build_float_compare(pred, x, y, "")
                .map(Into::into)
                .map_err(|_| fit("compare failed"));
        }
        if matches!(op, B::Div | B::Rem) {
            let zero = y.get_type().const_zero();
            let none = b
                .build_float_compare(P::OEQ, y, zero, "")
                .map_err(|_| fit("compare failed"))?;
            self.guard(none, Reason::DivisionByZero)?;
        }
        let made = match op {
            B::Add => b.build_float_add(x, y, ""),
            B::Sub => b.build_float_sub(x, y, ""),
            B::Mul => b.build_float_mul(x, y, ""),
            B::Div => b.build_float_div(x, y, ""),
            B::Rem => b.build_float_rem(x, y, ""),
            _ => {
                let says = format!("{op:?} on float");
                return Err(self.unsupported(says));
            }
        }
        .map_err(|_| fit("float operation failed"))?;
        let made = self.narrowed(made, bits)?;
        if op != B::Rem {
            let (fx, fy, fr) =
                (self.finite(x)?, self.finite(y)?, self.finite(made)?);
            let both =
                b.build_and(fx, fy, "").map_err(|_| fit("and"))?;
            let lost = b.build_not(fr, "").map_err(|_| fit("not"))?;
            let bad =
                b.build_and(both, lost, "").map_err(|_| fit("and"))?;
            self.guard(bad, Reason::ArithmeticOverflow)?;
        }
        if bits == 32 {
            let f32_t = self.context.f32_type();
            return b
                .build_float_trunc(made, f32_t, "")
                .map(Into::into)
                .map_err(|_| fit("trunc failed"));
        }
        Ok(made.into())
    }

    fn wide_divided(
        &self,
        rem: bool,
        left: IntValue<'c>,
        right: IntValue<'c>,
        signed: bool,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let w = left.get_type();
        let zero = w.const_zero();
        let below = |v: IntValue<'c>| {
            if !signed {
                return Ok(self.context.bool_type().const_zero());
            }
            b.build_int_compare(IntPredicate::SLT, v, zero, "")
                .map_err(|_| fit("compare failed"))
        };
        let size = |v: IntValue<'c>, neg: IntValue<'c>| {
            let minus =
                b.build_int_sub(zero, v, "").map_err(|_| fit("sub"))?;
            b.build_select(neg, minus, v, "")
                .map(|s| s.into_int_value())
                .map_err(|_| fit("select failed"))
        };
        let (neg_l, neg_r) = (below(left)?, below(right)?);
        let (ul, ur) = (size(left, neg_l)?, size(right, neg_r)?);
        let flag =
            self.context.bool_type().const_int(rem as u64, false);
        let got = b
            .build_call(
                udivrem128_symbol(self.context, self.module),
                &[ul.into(), ur.into(), flag.into()],
                "",
            )
            .map_err(|_| fit("division did not fit"))?
            .try_as_basic_value()
            .basic()
            .ok_or_else(|| fit("division returned void"))?
            .into_int_value();
        let neg = if rem {
            neg_l
        } else {
            b.build_xor(neg_l, neg_r, "").map_err(|_| fit("xor"))?
        };
        Ok(size(got, neg)?.into())
    }

    fn compare(
        &self,
        how: IntPredicate,
        left: IntValue<'c>,
        right: IntValue<'c>,
    ) -> Result<IntValue<'c>, Ungenerated> {
        self.builder
            .build_int_compare(how, left, right, "")
            .map_err(|_| self.refuse("comparison did not fit".into()))
    }

    fn widen(
        &self,
        value: IntValue<'c>,
        wide: inkwell::types::IntType<'c>,
        signed: bool,
    ) -> Result<IntValue<'c>, Ungenerated> {
        if value.get_type().get_bit_width() == wide.get_bit_width() {
            return Ok(value);
        }
        let made = if signed {
            self.builder.build_int_s_extend(value, wide, "")
        } else {
            self.builder.build_int_z_extend(value, wide, "")
        };
        made.map_err(|_| self.refuse("extension did not fit".into()))
    }

    fn is_signed(&self, reg: lang_graph::Reg) -> bool {
        !matches!(
            self.body.places.get(&reg.0),
            Some(Kind::Int { signed: false, .. })
        )
    }

    fn whole_of(
        &self,
        wide: inkwell::types::IntType<'c>,
        written: &str,
    ) -> Result<IntValue<'c>, Ungenerated> {
        wide.const_int_from_string(
            written,
            inkwell::types::StringRadix::Decimal,
        )
        .ok_or(self.refuse("bound was not read".into()))
    }

    fn softened(
        &self,
        bad: IntValue<'c>,
        safe: IntValue<'c>,
        right: IntValue<'c>,
    ) -> Result<IntValue<'c>, Ungenerated> {
        if self.soft.borrow().is_none() {
            return Ok(right);
        }
        self.builder
            .build_select(bad, safe, right, "")
            .map(|v| v.into_int_value())
            .map_err(|_| self.refuse("operand did not fit".into()))
    }

    fn guard(
        &self,
        bad: IntValue<'c>,
        reason: Reason,
    ) -> Result<(), Ungenerated> {
        self.guard_with_details(bad, reason, None, None)
    }

    fn guard_with_details(
        &self,
        bad: IntValue<'c>,
        reason: Reason,
        detail0: Option<IntValue<'c>>,
        detail1: Option<IntValue<'c>>,
    ) -> Result<(), Ungenerated> {
        self.guard_because(bad, reason, detail0, detail1, None)
    }

    fn guard_because(
        &self,
        bad: IntValue<'c>,
        reason: Reason,
        detail0: Option<IntValue<'c>>,
        detail1: Option<IntValue<'c>>,
        because: Option<(BasicValueEnum<'c>, Kind)>,
    ) -> Result<(), Ungenerated> {
        if let Some(checks) = self.soft.borrow_mut().as_mut() {
            checks.push((bad, reason));
            return Ok(());
        }
        let (file, start, end) = self.site.ok_or_else(|| {
            self.refuse(format!(
                "{} is checked outside an expression",
                reason.id()
            ))
        })?;
        let index = self
            .sites
            .index_of(file, start, end, reason)
            .ok_or_else(|| {
                self.refuse(format!(
                    "no site for {} at {start}..{end}",
                    reason.id()
                ))
            })?;
        let table = self.table.ok_or_else(|| {
            self.refuse("the site table was not built".into())
        })?;

        let function = self.function()?;
        let bang = self.context.append_basic_block(function, "bad");
        let good = self.context.append_basic_block(function, "ok");
        self.builder
            .build_conditional_branch(bad, bang, good)
            .map_err(|_| self.refuse("branch did not fit".into()))?;

        self.builder.position_at_end(bang);
        let target = trap_symbol(self.context, self.module);
        let index =
            self.context.i32_type().const_int(u64::from(index), false);
        let zero = self.context.i64_type().const_zero();
        let d0 = detail0.unwrap_or(zero);
        let d1 = detail1.unwrap_or(zero);
        match because {
            None => {
                self.builder
                    .build_call(
                        target,
                        &[
                            index.into(),
                            table.into(),
                            d0.into(),
                            d1.into(),
                        ],
                        "",
                    )
                    .map_err(|_| self.refuse("trap did not \
                                              fit".into()))?;
            }
            Some((whole, kind)) => {
                let cause = self.cause_of(whole, kind)?;
                let target = trap_because_symbol(self.context, self.module);
                self.builder
                    .build_call(
                        target,
                        &[
                            index.into(),
                            table.into(),
                            d0.into(),
                            d1.into(),
                            cause.into(),
                        ],
                        "",
                    )
                    .map_err(|_| self.refuse("trap did not \
                                              fit".into()))?;
            }
        }
        self.builder
            .build_unreachable()
            .map_err(|_| self.refuse("trap end did not fit".into()))?;

        self.builder.position_at_end(good);
        Ok(())
    }
}

fn cause_bits(reason: Reason, site: u32) -> u64 {
    u64::from(reason.code()) | (u64::from(site) << 32)
}

fn bounds(bits: u32, signed: bool) -> (String, String) {
    if signed {
        let edge = 1u128 << (bits - 1);
        (format!("-{edge}"), format!("{}", edge - 1))
    } else {
        ("0".to_string(), format!("{}", u128::MAX >> (128 - bits)))
    }
}

impl<'a, 'c> Writing<'a, 'c> {
    fn conversion(
        &self,
        name: &str,
        base: lang_graph::Reg,
        kind: Kind,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        use lang_tree::Numeric;
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let to = Numeric::from_method(name)
            .ok_or_else(|| fit("not a conversion"))?;
        let from = self.body.places.get(&base.0).copied();
        let yes = self.context.bool_type().const_int(1, false);
        let (value, fits): (BasicValueEnum<'c>, IntValue<'c>) =
            match (to, from) {
                (Numeric::Int { bits, signed }, Some(from)) => {
                    self.to_whole(base, from, bits, signed)?
                }
                (Numeric::Float(bits), Some(Kind::Decimal)) => {
                    let (units, scale) = self.dec_parts(base)?;
                    let ten = self.tens(scale)?;
                    let u = self.wide_to_double(units)?;
                    let d = self.wide_to_double(ten)?;
                    let q = b
                        .build_float_div(u, d, "")
                        .map_err(|_| fit("div"))?;
                    (self.float_of(q, bits)?, yes)
                }
                (Numeric::Float(bits), Some(Kind::Float { .. })) => {
                    let v = self.as_double(base, 64)?;
                    let r = self.narrowed(v, bits)?;
                    let lost = b
                        .build_and(
                            self.finite(v)?,
                            b.build_not(self.finite(r)?, "")
                                .map_err(|_| fit("not"))?,
                            "",
                        )
                        .map_err(|_| fit("and"))?;
                    let ok =
                        b.build_not(lost, "").map_err(|_| fit("not"))?;
                    (self.float_of(r, bits)?, ok)
                }
                (
                    Numeric::Float(bits),
                    Some(Kind::Int { bits: 128, .. }),
                ) => {
                    let n = self.got(base)?.into_int_value();
                    let d = self.wide_to_double(n)?;
                    let v = self.narrowed(d, bits)?;
                    (self.float_of(v, bits)?, yes)
                }
                (Numeric::Float(bits), Some(Kind::Int { .. })) => {
                    let v = self.as_double(base, bits)?;
                    (self.float_of(v, bits)?, yes)
                }
                (Numeric::Decimal, Some(Kind::Int { .. })) => {
                    let (units, scale) = self.dec_parts(base)?;
                    (self.dec_value(units, scale)?, yes)
                }
                _ => {
                    return Err(self.unsupported(format!(
                        "method .{name} is not generated for this type"
                    )));
                }
            };
        if kind.held().is_none() {
            return Ok(value);
        }
        let index = self.site_index(Reason::ArithmeticOverflow)?;
        let bits = cause_bits(Reason::ArithmeticOverflow, index);
        let cause = self.context.i64_type().const_int(bits, false);
        let no = self.context.bool_type().const_zero();
        let full = self.optional_value(kind, yes, Some(value), None)?;
        let none = self.optional_value(kind, no, None, Some(cause))?;
        self.builder
            .build_select(fits, full, none, "")
            .map_err(|_| fit("answer did not fit"))
    }

    fn wide_to_double(
        &self,
        n: IntValue<'c>,
    ) -> Result<inkwell::values::FloatValue<'c>, Ungenerated> {
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let i64_t = self.context.i64_type();
        let f = self.context.f64_type();
        let w = n.get_type();
        let lo = b
            .build_int_truncate(n, i64_t, "")
            .map_err(|_| fit("lo"))?;
        let back = b
            .build_int_s_extend(lo, w, "")
            .map_err(|_| fit("sext"))?;
        let small = b
            .build_int_compare(IntPredicate::EQ, back, n, "")
            .map_err(|_| fit("compare"))?;
        let shift = w.const_int(64, false);
        let top = b
            .build_right_shift(n, shift, true, "")
            .map_err(|_| fit("shift"))?;
        let hi = b
            .build_int_truncate(top, i64_t, "")
            .map_err(|_| fit("hi"))?;
        let direct = b
            .build_signed_int_to_float(lo, f, "")
            .map_err(|_| fit("direct"))?;
        let hi_f = b
            .build_signed_int_to_float(hi, f, "")
            .map_err(|_| fit("hi"))?;
        let scaled = b
            .build_float_mul(hi_f, f.const_float(2f64.powi(64)), "")
            .map_err(|_| fit("mul"))?;
        let lo_f = b
            .build_unsigned_int_to_float(lo, f, "")
            .map_err(|_| fit("lo"))?;
        let split = b
            .build_float_add(scaled, lo_f, "")
            .map_err(|_| fit("add"))?;
        b.build_select(small, direct, split, "")
            .map(|v| v.into_float_value())
            .map_err(|_| fit("select"))
    }

    fn double_to_wide(
        &self,
        v: inkwell::values::FloatValue<'c>,
    ) -> Result<IntValue<'c>, Ungenerated> {
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let f = self.context.f64_type();
        let i64_t = self.context.i64_type();
        let w = self.context.i128_type();
        let neg = b
            .build_float_compare(
                inkwell::FloatPredicate::OLT,
                v,
                f.const_zero(),
                "",
            )
            .map_err(|_| fit("compare"))?;
        let minus = b.build_float_neg(v, "").map_err(|_| fit("neg"))?;
        let m = b
            .build_select(neg, minus, v, "")
            .map_err(|_| fit("select"))?
            .into_float_value();
        let step = f.const_float(2f64.powi(64));
        let part = b
            .build_float_div(m, step, "")
            .map_err(|_| fit("div"))?;
        let hi = b
            .build_float_to_unsigned_int(part, i64_t, "")
            .map_err(|_| fit("hi"))?;
        let hi_f = b
            .build_unsigned_int_to_float(hi, f, "")
            .map_err(|_| fit("hi"))?;
        let whole = b
            .build_float_mul(hi_f, step, "")
            .map_err(|_| fit("mul"))?;
        let rest = b
            .build_float_sub(m, whole, "")
            .map_err(|_| fit("sub"))?;
        let lo = b
            .build_float_to_unsigned_int(rest, i64_t, "")
            .map_err(|_| fit("lo"))?;
        let zext = |v| b.build_int_z_extend(v, w, "");
        let hi_w = zext(hi).map_err(|_| fit("z"))?;
        let lo_w = zext(lo).map_err(|_| fit("z"))?;
        let up = b
            .build_left_shift(hi_w, w.const_int(64, false), "")
            .map_err(|_| fit("shift"))?;
        let size = b.build_or(up, lo_w, "").map_err(|_| fit("or"))?;
        let flip = b
            .build_int_sub(w.const_zero(), size, "")
            .map_err(|_| fit("sub"))?;
        b.build_select(neg, flip, size, "")
            .map(|v| v.into_int_value())
            .map_err(|_| fit("select"))
    }

    fn float_of(
        &self,
        v: inkwell::values::FloatValue<'c>,
        bits: u32,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        if bits != 32 {
            return Ok(v.into());
        }
        let f32_t = self.context.f32_type();
        self.builder
            .build_float_trunc(v, f32_t, "")
            .map(Into::into)
            .map_err(|_| self.refuse("trunc".into()))
    }

    fn to_whole(
        &self,
        base: lang_graph::Reg,
        from: Kind,
        bits: u32,
        signed: bool,
    ) -> Result<(BasicValueEnum<'c>, IntValue<'c>), Ungenerated> {
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let w = self.context.i128_type();
        let target = self
            .context
            .custom_width_int_type(
                NonZeroU32::new(bits)
                    .ok_or_else(|| fit("width is zero"))?,
            )
            .map_err(|_| fit("width"))?;
        let wide = |v: i128| {
            let u = v as u128;
            let halves = [u as u64, (u >> 64) as u64];
            w.const_int_arbitrary_precision(&halves)
        };
        let (lo, hi) = match (signed, bits) {
            (true, 128) => (i128::MIN, i128::MAX),
            (true, _) => {
                let half = 1i128 << (bits - 1);
                (-half, half - 1)
            }
            (false, _) => (0, (1i128 << bits) - 1),
        };
        if let Kind::Float { .. } = from {
            let v = self.as_double(base, 64)?;
            let f = self.context.f64_type();
            let edge = 2f64.powi(bits as i32 - i32::from(signed));
            let (low, strict) = match (signed, bits <= 32) {
                (false, _) => (-1.0, true),
                (true, true) => (-edge - 1.0, true),
                (true, false) => (-edge, false),
            };
            let over = match strict {
                true => inkwell::FloatPredicate::OGT,
                false => inkwell::FloatPredicate::OGE,
            };
            let above = b
                .build_float_compare(over, v, f.const_float(low), "")
                .map_err(|_| fit("compare"))?;
            let below = b
                .build_float_compare(
                    inkwell::FloatPredicate::OLT,
                    v,
                    f.const_float(edge),
                    "",
                )
                .map_err(|_| fit("compare"))?;
            let ok = b
                .build_and(above, below, "")
                .map_err(|_| fit("and"))?;
            let safe = b
                .build_select(ok, v, f.const_zero(), "")
                .map_err(|_| fit("select"))?
                .into_float_value();
            if bits == 128 {
                return Ok((self.double_to_wide(safe)?.into(), ok));
            }
            let n = match signed {
                true => b.build_float_to_signed_int(safe, target, ""),
                false => {
                    b.build_float_to_unsigned_int(safe, target, "")
                }
            }
            .map_err(|_| fit("float to int"))?;
            return Ok((n.into(), ok));
        }
        let n = match from {
            Kind::Int { signed: s, .. } => {
                self.widen(self.got(base)?.into_int_value(), w, s)?
            }
            Kind::Decimal => {
                let (units, scale) = self.dec_parts(base)?;
                let ten = self.tens(scale)?;
                self.wide_divided(false, units, ten, true)?
                    .into_int_value()
            }
            _ => return Err(fit("not a number")),
        };
        let ge = b
            .build_int_compare(IntPredicate::SGE, n, wide(lo), "")
            .map_err(|_| fit("compare"))?;
        let le = b
            .build_int_compare(IntPredicate::SLE, n, wide(hi), "")
            .map_err(|_| fit("compare"))?;
        let ok = b.build_and(ge, le, "").map_err(|_| fit("and"))?;
        let v = match bits {
            128 => n,
            _ => b
                .build_int_truncate(n, target, "")
                .map_err(|_| fit("trunc"))?,
        };
        Ok((v.into(), ok))
    }
}

pub(crate) fn define_all<'c>(
    context: &'c Context,
    module: &Module<'c>,
    bodies: &[Body<'_>],
    files: &[FileText<'_>],
    planned: &[Planned],
    unit: &str,
) -> Result<(), Ungenerated> {
    let sites = Sites::planned(planned, files);
    let table = embed_sites(context, module, &sites, unit)?;
    for body in bodies {
        define(context, module, body, &sites, table)?;
    }
    Ok(())
}

fn embed_sites<'c>(
    context: &'c Context,
    module: &Module<'c>,
    sites: &Sites<'_>,
    unit: &str,
) -> Result<Option<PointerValue<'c>>, Ungenerated> {
    if sites.is_empty() {
        return Ok(None);
    }
    let refuse = |why: &str| Ungenerated {
        name: unit.to_string(),
        why: why.to_string(),
        kind: Refusal::Internal,
        at: None,
    };

    let mut text: Vec<u8> = Vec::new();
    let mut places: Vec<((u32, u32), (u32, u32))> =
        Vec::with_capacity(sites.entries().len());
    for site in sites.entries() {
        let file = pool(&mut text, site.file)
            .ok_or_else(|| refuse("the site text is too long"))?;
        let operation = pool(&mut text, &site.operation)
            .ok_or_else(|| refuse("the site text is too long"))?;
        places.push((file, operation));
    }
    let text_len = u32::try_from(text.len())
        .map_err(|_| refuse("the site text is too long"))?;
    let count = u32::try_from(sites.entries().len())
        .map_err(|_| refuse("there are too many sites"))?;
    let count_as_u64 = u64::from(count);

    let text_value = context.const_string(&text, false);
    let text_global = module.add_global(
        text_value.get_type(),
        None,
        "lang_site_text",
    );
    text_global.set_linkage(Linkage::Private);
    text_global.set_constant(true);
    text_global.set_initializer(&text_value);

    let entry = entry_type(context);
    let entries: Vec<StructValue> = sites
        .entries()
        .iter()
        .zip(&places)
        .map(|(site, (file, operation))| {
            let number = |value: u32| {
                context.i32_type().const_int(u64::from(value), false)
            };
            let detail_kind = match site.reason {
                Reason::IndexOutOfBounds => lang_trap::detail::PAIR,
                Reason::ExpectationFailed | Reason::ArenaExhausted => {
                    lang_trap::detail::DYNAMIC
                }
                _ => lang_trap::detail::NONE,
            };
            entry.const_named_struct(&[
                context
                    .i16_type()
                    .const_int(u64::from(site.reason.code()), false)
                    .into(),
                context
                    .i8_type()
                    .const_int(u64::from(detail_kind), false)
                    .into(),
                context.i8_type().const_zero().into(),
                number(file.0).into(),
                number(file.1).into(),
                number(site.line).into(),
                number(site.column).into(),
                number(operation.0).into(),
                number(operation.1).into(),
                number(0).into(),
                number(0).into(),
            ])
        })
        .collect();
    let entries_value = entry.const_array(&entries);
    let entries_global = module.add_global(
        entries_value.get_type(),
        None,
        "lang_site_entries",
    );
    entries_global.set_linkage(Linkage::Private);
    entries_global.set_constant(true);
    entries_global.set_initializer(&entries_value);

    let whole = context.const_struct(
        &[
            context
                .i32_type()
                .const_int(u64::from(lang_trap::MAGIC), false)
                .into(),
            context
                .i16_type()
                .const_int(u64::from(lang_trap::VERSION), false)
                .into(),
            context
                .i16_type()
                .const_int(
                    size_of::<lang_trap::LangSiteEntry>() as u64,
                    false,
                )
                .into(),
            context
                .i32_type()
                .const_int(count_as_u64, false)
                .into(),
            context
                .i32_type()
                .const_int(u64::from(text_len), false)
                .into(),
            entries_global.as_pointer_value().into(),
            text_global.as_pointer_value().into(),
        ],
        false,
    );
    let table_global =
        module.add_global(whole.get_type(), None, "lang_site_table");
    table_global.set_linkage(Linkage::Private);
    table_global.set_constant(true);
    table_global.set_initializer(&whole);
    Ok(Some(table_global.as_pointer_value()))
}

fn entry_type<'c>(context: &'c Context) -> StructType<'c> {
    let byte = context.i8_type();
    let half = context.i16_type();
    let whole = context.i32_type();
    context.struct_type(
        &[
            half.into(),
            byte.into(),
            byte.into(),
            whole.into(),
            whole.into(),
            whole.into(),
            whole.into(),
            whole.into(),
            whole.into(),
            whole.into(),
            whole.into(),
        ],
        false,
    )
}

fn pool(text: &mut Vec<u8>, part: &str) -> Option<(u32, u32)> {
    let off = u32::try_from(text.len()).ok()?;
    let len = u32::try_from(part.len()).ok()?;
    text.extend_from_slice(part.as_bytes());
    Some((off, len))
}

pub const CALL_DEPTH: u32 = 120;

fn depth_global<'c>(
    context: &'c Context,
    module: &Module<'c>,
) -> GlobalValue<'c> {
    const NAME: &str = "lang_depth";
    if let Some(known) = module.get_global(NAME) {
        return known;
    }
    let whole = context.i32_type();
    let made = module.add_global(whole, None, NAME);
    made.set_linkage(Linkage::Internal);
    made.set_initializer(&whole.const_zero());
    made
}

impl<'a, 'c> Writing<'a, 'c> {
    fn deeper(
        &self,
        site: Option<IntValue<'c>>,
    ) -> Result<IntValue<'c>, Ungenerated> {
        let depth = depth_global(self.context, self.module);
        let whole = self.context.i32_type();
        let before = self
            .builder
            .build_load(whole, depth.as_pointer_value(), "")
            .map_err(|_| self.refuse("depth was not read".into()))?
            .into_int_value();
        let one = whole.const_int(1, false);
        let after = self
            .builder
            .build_int_add(before, one, "")
            .map_err(|_| self.refuse("depth did not grow".into()))?;
        let limit = whole.const_int(u64::from(CALL_DEPTH), false);
        let bad = self.compare(IntPredicate::UGE, after, limit)?;
        if let Some(site) = site {
            self.guard_site(bad, site)?;
        } else {
            self.guard(bad, Reason::StackLimitExceeded)?;
        }
        self.builder
            .build_store(depth.as_pointer_value(), after)
            .map_err(|_| self.refuse("depth was not kept".into()))?;
        Ok(before)
    }

    fn shallower(
        &self,
        before: IntValue<'c>,
    ) -> Result<(), Ungenerated> {
        let depth = depth_global(self.context, self.module);
        self.builder
            .build_store(depth.as_pointer_value(), before)
            .map(|_| ())
            .map_err(|_| self.refuse("depth was not restored".into()))
    }
}

fn printer_symbol<'c>(
    context: &'c Context,
    module: &Module<'c>,
) -> FunctionValue<'c> {
    const NAME: &str = "lang_write_int";
    if let Some(known) = module.get_function(NAME) {
        return known;
    }
    let whole = context.i64_type();
    let kind = context.void_type().fn_type(&[whole.into()], false);
    module.add_function(NAME, kind, Some(Linkage::External))
}

fn put_text_symbol<'c>(
    context: &'c Context,
    module: &Module<'c>,
) -> FunctionValue<'c> {
    const NAME: &str = "lang_put_text";
    if let Some(known) = module.get_function(NAME) {
        return known;
    }
    let ptr_t = context.ptr_type(AddressSpace::default());
    let i64_t = context.i64_type();
    let i8_t = context.i8_type();
    let fn_t = context
        .void_type()
        .fn_type(&[ptr_t.into(), ptr_t.into()], false);
    let func = module.add_function(NAME, fn_t, Some(Linkage::Private));
    let entry = context.append_basic_block(func, "entry");
    let out = context.append_basic_block(func, "out");
    let add = context.append_basic_block(func, "add");
    let b = context.create_builder();
    let sink = func.get_nth_param(0).unwrap().into_pointer_value();
    let text = func.get_nth_param(1).unwrap().into_pointer_value();
    b.position_at_end(entry);
    let none = b.build_is_null(sink, "").unwrap();
    b.build_conditional_branch(none, out, add).unwrap();
    b.position_at_end(out);
    let write = text_printer_symbol(context, module);
    b.build_call(write, &[text.into()], "").unwrap();
    b.build_return(None).unwrap();
    b.position_at_end(add);
    let old = b.build_load(ptr_t, sink, "").unwrap();
    let old = old.into_pointer_value();
    let raw = b.build_ptr_to_int(text, i64_t, "").unwrap();
    let mask = i64_t.const_int(!1u64, false);
    let raw = b.build_and(raw, mask, "").unwrap();
    let clean = b.build_int_to_ptr(raw, ptr_t, "").unwrap();
    let a = b.build_load(i64_t, old, "").unwrap().into_int_value();
    let n = b.build_load(i64_t, clean, "").unwrap().into_int_value();
    let sum = b.build_int_add(a, n, "").unwrap();
    let eight = i64_t.const_int(8, false);
    let total = b.build_int_add(sum, eight, "").unwrap();
    let alloc = alloc_symbol(context, module);
    let new = b
        .build_call(alloc, &[total.into()], "")
        .unwrap()
        .try_as_basic_value()
        .basic()
        .unwrap()
        .into_pointer_value();
    b.build_store(new, sum).unwrap();
    let copy = bytes_symbol(context, module);
    let at = |base, off| unsafe {
        b.build_gep(i8_t, base, &[off], "").unwrap()
    };
    let tail = b.build_int_add(eight, a, "").unwrap();
    let (dst, src) = (at(new, eight), at(old, eight));
    b.build_call(copy, &[dst.into(), src.into(), a.into()], "")
        .unwrap();
    let (dst, src) = (at(new, tail), at(clean, eight));
    b.build_call(copy, &[dst.into(), src.into(), n.into()], "")
        .unwrap();
    let free = freeing_symbol(context, module);
    b.build_call(free, &[old.into()], "").unwrap();
    b.build_store(sink, new).unwrap();
    b.build_return(None).unwrap();
    func
}

fn put_int_symbol<'c>(
    context: &'c Context,
    module: &Module<'c>,
) -> FunctionValue<'c> {
    const NAME: &str = "lang_put_int";
    if let Some(known) = module.get_function(NAME) {
        return known;
    }
    let ptr_t = context.ptr_type(AddressSpace::default());
    let i64_t = context.i64_type();
    let fn_t = context
        .void_type()
        .fn_type(&[ptr_t.into(), i64_t.into()], false);
    let func = module.add_function(NAME, fn_t, Some(Linkage::Private));
    let entry = context.append_basic_block(func, "entry");
    let out = context.append_basic_block(func, "out");
    let add = context.append_basic_block(func, "add");
    let b = context.create_builder();
    let sink = func.get_nth_param(0).unwrap().into_pointer_value();
    let v = func.get_nth_param(1).unwrap().into_int_value();
    b.position_at_end(entry);
    let none = b.build_is_null(sink, "").unwrap();
    b.build_conditional_branch(none, out, add).unwrap();
    b.position_at_end(out);
    let write = printer_symbol(context, module);
    b.build_call(write, &[v.into()], "").unwrap();
    b.build_return(None).unwrap();
    b.position_at_end(add);
    let digits = b
        .build_call(digits_symbol(context, module), &[v.into()], "")
        .unwrap()
        .try_as_basic_value()
        .basic()
        .unwrap();
    let put = put_text_symbol(context, module);
    b.build_call(put, &[sink.into(), digits.into()], "").unwrap();
    let free = freeing_symbol(context, module);
    b.build_call(free, &[digits.into()], "").unwrap();
    b.build_return(None).unwrap();
    func
}

fn decimal_text_symbol<'c>(
    context: &'c Context,
    module: &Module<'c>,
) -> FunctionValue<'c> {
    const NAME: &str = "lang_decimal_text";
    if let Some(known) = module.get_function(NAME) {
        return known;
    }
    let ptr_t = context.ptr_type(AddressSpace::default());
    let i64_t = context.i64_type();
    let i32_t = context.i32_type();
    let i8_t = context.i8_type();
    let w = context.i128_type();
    let fn_t = ptr_t.fn_type(&[w.into(), i32_t.into()], false);
    let func = module.add_function(NAME, fn_t, Some(Linkage::Private));
    let entry = context.append_basic_block(func, "entry");
    let step = context.append_basic_block(func, "step");
    let body_bb = context.append_basic_block(func, "body");
    let done = context.append_basic_block(func, "done");
    let b = context.create_builder();
    let units = func.get_nth_param(0).unwrap().into_int_value();
    let scale = func.get_nth_param(1).unwrap().into_int_value();
    let num = |n: u64| i64_t.const_int(n, false);
    let byte = |c: u8| i8_t.const_int(u64::from(c), false);
    b.position_at_end(entry);
    let k_at = b.build_alloca(i64_t, "k").unwrap();
    let wide_digits = digits_of(context, module, 128);
    let digits = b
        .build_call(wide_digits, &[units.into()], "")
        .unwrap()
        .try_as_basic_value()
        .basic()
        .unwrap()
        .into_pointer_value();
    let dlen = b.build_load(i64_t, digits, "").unwrap();
    let dlen = dlen.into_int_value();
    let below = IntPredicate::SLT;
    let neg = b
        .build_int_compare(below, units, w.const_zero(), "")
        .unwrap();
    let sign = b.build_int_z_extend(neg, i64_t, "").unwrap();
    let n = b.build_int_sub(dlen, sign, "").unwrap();
    let from = b.build_int_add(num(8), sign, "").unwrap();
    let body =
        unsafe { b.build_gep(i8_t, digits, &[from], "").unwrap() };
    let sc = b.build_int_z_extend(scale, i64_t, "").unwrap();
    let need = b.build_int_add(sc, num(1), "").unwrap();
    let more = b
        .build_int_compare(IntPredicate::UGT, n, need, "")
        .unwrap();
    let padded = b.build_select(more, n, need, "").unwrap();
    let padded = padded.into_int_value();
    let lead = b.build_int_sub(padded, n, "").unwrap();
    let int_len = b.build_int_sub(padded, sc, "").unwrap();
    let wide = b
        .build_int_compare(IntPredicate::UGT, sc, num(2), "")
        .unwrap();
    let frac = b.build_select(wide, sc, num(2), "").unwrap();
    let frac = frac.into_int_value();
    let span = b.build_int_add(int_len, num(1), "").unwrap();
    let span = b.build_int_add(span, frac, "").unwrap();
    let out_len = b.build_int_add(span, sign, "").unwrap();
    let total = b.build_int_add(out_len, num(8), "").unwrap();
    let block = b
        .build_call(alloc_symbol(context, module), &[total.into()], "")
        .unwrap()
        .try_as_basic_value()
        .basic()
        .unwrap()
        .into_pointer_value();
    b.build_store(block, out_len).unwrap();
    let dst =
        unsafe { b.build_gep(i8_t, block, &[num(8)], "").unwrap() };
    b.build_store(dst, byte(b'-')).unwrap();
    b.build_store(k_at, num(0)).unwrap();
    b.build_unconditional_branch(step).unwrap();
    b.position_at_end(step);
    let k = b.build_load(i64_t, k_at, "").unwrap().into_int_value();
    let going = b
        .build_int_compare(IntPredicate::ULT, k, span, "")
        .unwrap();
    b.build_conditional_branch(going, body_bb, done).unwrap();
    b.position_at_end(body_bb);
    let in_int = b
        .build_int_compare(IntPredicate::ULT, k, int_len, "")
        .unwrap();
    let back = b.build_int_sub(k, num(1), "").unwrap();
    let pi = b.build_select(in_int, k, back, "").unwrap();
    let pi = pi.into_int_value();
    let zero_lead = b
        .build_int_compare(IntPredicate::ULT, pi, lead, "")
        .unwrap();
    let inside = b
        .build_int_compare(IntPredicate::ULT, pi, padded, "")
        .unwrap();
    let real = b.build_int_sub(pi, lead, "").unwrap();
    let digit_ok = b.build_not(zero_lead, "").unwrap();
    let digit_ok = b.build_and(digit_ok, inside, "").unwrap();
    let at = b.build_select(digit_ok, real, num(0), "").unwrap();
    let cell = unsafe {
        b.build_gep(i8_t, body, &[at.into_int_value()], "").unwrap()
    };
    let d = b.build_load(i8_t, cell, "").unwrap().into_int_value();
    let ch = b.build_select(digit_ok, d, byte(b'0'), "").unwrap();
    let dot = b
        .build_int_compare(IntPredicate::EQ, k, int_len, "")
        .unwrap();
    let ch = b
        .build_select(dot, byte(b'.'), ch.into_int_value(), "")
        .unwrap();
    let place = b.build_int_add(k, sign, "").unwrap();
    let slot =
        unsafe { b.build_gep(i8_t, dst, &[place], "").unwrap() };
    b.build_store(slot, ch).unwrap();
    let next = b.build_int_add(k, num(1), "").unwrap();
    b.build_store(k_at, next).unwrap();
    b.build_unconditional_branch(step).unwrap();
    b.position_at_end(done);
    let free = freeing_symbol(context, module);
    b.build_call(free, &[digits.into()], "").unwrap();
    b.build_return(Some(&block)).unwrap();
    func
}

fn float_text_symbol<'c>(
    context: &'c Context,
    module: &Module<'c>,
) -> FunctionValue<'c> {
    const NAME: &str = "lang_float_text";
    if let Some(known) = module.get_function(NAME) {
        return known;
    }
    let handle = context.ptr_type(AddressSpace::default());
    let kind = handle.fn_type(&[context.f64_type().into()], false);
    module.add_function(NAME, kind, Some(Linkage::External))
}

fn text_printer_symbol<'c>(
    context: &'c Context,
    module: &Module<'c>,
) -> FunctionValue<'c> {
    const NAME: &str = "lang_write_text";
    if let Some(known) = module.get_function(NAME) {
        return known;
    }
    let handle = context.ptr_type(AddressSpace::default());
    let kind = context.void_type().fn_type(&[handle.into()], false);
    module.add_function(NAME, kind, Some(Linkage::External))
}

impl<'a, 'c> Writing<'a, 'c> {
    fn write_piece(
        &self,
        reg: lang_graph::Reg,
    ) -> Result<(), Ungenerated> {
        let form = match self.body.forms.get(&reg.0) {
            Some(form) => form.clone(),
            None => match self.body.places.get(&reg.0) {
                Some(Kind::Int { bits, signed }) => Form::Int {
                    bits: *bits,
                    signed: *signed,
                },
                Some(Kind::Bool) => Form::Bool,
                Some(Kind::Text) => Form::Text,
                _ => Form::Hidden,
            },
        };
        let value = self.got(reg)?;
        match form {
            Form::Int { .. }
            | Form::Bool
            | Form::Char
            | Form::Text
            | Form::Cause
            | Form::Resource
            | Form::Addr(_)
            | Form::Float { .. }
            | Form::Decimal => {
                self.show_scalar(value, &form, Depth::Top)
            }
            _ => {
                let slot = self.temp_slot(value.get_type())?;
                self.unaligned(self.builder.build_store(slot, value))?;
                self.show_at(slot, &form, Depth::Top)
            }
        }
    }

    fn show_scalar(
        &self,
        value: BasicValueEnum<'c>,
        form: &Form,
        depth: Depth,
    ) -> Result<(), Ungenerated> {
        let text = match form {
            Form::Int { bits, signed } => {
                if *bits > 64 {
                    return self.put_wide(value.into_int_value());
                }
                let wide = self.widen(
                    value.into_int_value(),
                    self.context.i64_type(),
                    *signed,
                )?;
                if *bits == 64 && !signed {
                    return self.write_u64(wide);
                }
                return self.put_int(wide);
            }
            Form::Bool => {
                let yes = self.literal("\"true\"")?;
                let no = self.literal("\"false\"")?;
                self.builder
                    .build_select(value.into_int_value(), yes, no, "")
                    .map_err(|_| self.refuse("select failed".into()))?
            }
            Form::Char => {
                self.char_text(value.into_int_value())?.into()
            }
            Form::Text => value,
            Form::Cause => {
                return self.write_cause(value.into_int_value());
            }
            Form::Float { .. } => {
                return self.put_float(value.into_float_value());
            }
            Form::Decimal => {
                return self.put_decimal(value.into_struct_value());
            }
            Form::Addr(name) => {
                let b = &self.builder;
                let fit = |_| self.refuse(
                    "cell address did not fit".into());
                let wide = self.context.i64_type();
                let addr = value.into_int_value();
                let idx = b.build_right_shift(addr, wide.const_int(32, false), false, "")
                    .map_err(fit)?;
                let generation = b.build_and(addr, wide.const_int(u64::from(u32::MAX), false), "")
                    .map_err(fit)?;
                self.write_text_literal(&format!("Addr<{name}>("))?;
                self.put_int(idx)?;
                self.write_text_literal(":")?;
                self.put_int(generation)?;
                return self.write_text_literal(")");
            }
            Form::Resource => {
                self.write_text_literal("bytes(")?;
                self.put_int(value.into_int_value())?;
                return self.write_text_literal(")");
            }
            _ => return Err(self.refuse("not a scalar form".into())),
        };
        if depth == Depth::Inside {
            match form {
                Form::Text => {
                    return self.put_quoted(text, STRING_QUOTE);
                }
                Form::Char => return self.put_quoted(text, CHAR_QUOTE),
                _ => {}
            }
        }
        self.put_text(text)
    }

    fn put_quoted(
        &self,
        text: BasicValueEnum<'c>,
        delimiter: u8,
    ) -> Result<(), Ungenerated> {
        let ptr = self.context.ptr_type(AddressSpace::default());
        let sink = self.sink.get().unwrap_or(ptr.const_null());
        let byte = self.context.i8_type();
        let quote = byte.const_int(delimiter.into(), false);
        self.builder
            .build_call(
                quoted::writer(self.context, self.module),
                &[sink.into(), text.into(), quote.into()],
                "",
            )
            .map_err(|_| self.refuse("quoted write failed".into()))?;
        Ok(())
    }

    fn put_text(
        &self,
        text: BasicValueEnum<'c>,
    ) -> Result<(), Ungenerated> {
        let call = match self.sink.get() {
            None => self.builder.build_call(
                text_printer_symbol(self.context, self.module),
                &[text.into()],
                "",
            ),
            Some(sink) => self.builder.build_call(
                put_text_symbol(self.context, self.module),
                &[sink.into(), text.into()],
                "",
            ),
        };
        call.map_err(|_| self.refuse("write failed".into()))?;
        Ok(())
    }

    fn put_wide(&self, v: IntValue<'c>) -> Result<(), Ungenerated> {
        let fit = |why: &str| self.refuse(why.into());
        let bits = v.get_type().get_bit_width();
        let digits = self
            .builder
            .build_call(
                digits_of(self.context, self.module, bits),
                &[v.into()],
                "",
            )
            .map_err(|_| fit("digits failed"))?
            .try_as_basic_value()
            .basic()
            .ok_or_else(|| fit("digits returned void"))?;
        self.put_text(digits)?;
        self.builder
            .build_call(
                freeing_symbol(self.context, self.module),
                &[digits.into()],
                "",
            )
            .map_err(|_| fit("free failed"))?;
        Ok(())
    }

    fn put_float(
        &self,
        v: inkwell::values::FloatValue<'c>,
    ) -> Result<(), Ungenerated> {
        let fit = |why: &str| self.refuse(why.into());
        let f64_t = self.context.f64_type();
        let wide = self
            .builder
            .build_float_ext(v, f64_t, "")
            .map_err(|_| fit("fpext failed"))?;
        let text = self
            .builder
            .build_call(
                float_text_symbol(self.context, self.module),
                &[wide.into()],
                "",
            )
            .map_err(|_| fit("float text failed"))?
            .try_as_basic_value()
            .basic()
            .ok_or_else(|| fit("float text returned void"))?;
        self.put_text(text)?;
        self.builder
            .build_call(
                freeing_symbol(self.context, self.module),
                &[text.into()],
                "",
            )
            .map_err(|_| fit("free failed"))?;
        Ok(())
    }

    fn put_decimal(
        &self,
        v: StructValue<'c>,
    ) -> Result<(), Ungenerated> {
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let units = b
            .build_extract_value(v, 0, "")
            .map_err(|_| fit("units"))?;
        let scale = b
            .build_extract_value(v, 1, "")
            .map_err(|_| fit("scale"))?
            .into_int_value();
        let scale = b
            .build_int_z_extend(scale, self.context.i32_type(), "")
            .map_err(|_| fit("zext"))?;
        let text = b
            .build_call(
                decimal_text_symbol(self.context, self.module),
                &[units.into(), scale.into()],
                "",
            )
            .map_err(|_| fit("decimal text failed"))?
            .try_as_basic_value()
            .basic()
            .ok_or_else(|| fit("decimal text returned void"))?;
        self.put_text(text)?;
        b.build_call(
            freeing_symbol(self.context, self.module),
            &[text.into()],
            "",
        )
        .map_err(|_| fit("free failed"))?;
        Ok(())
    }

    fn put_int(&self, v: IntValue<'c>) -> Result<(), Ungenerated> {
        let call = match self.sink.get() {
            None => self.builder.build_call(
                printer_symbol(self.context, self.module),
                &[v.into()],
                "",
            ),
            Some(sink) => self.builder.build_call(
                put_int_symbol(self.context, self.module),
                &[sink.into(), v.into()],
                "",
            ),
        };
        call.map_err(|_| self.refuse("write failed".into()))?;
        Ok(())
    }

    fn shown_text(
        &self,
        reg: lang_graph::Reg,
    ) -> Result<PointerValue<'c>, Ungenerated> {
        let ptr_t = self.context.ptr_type(AddressSpace::default());
        let i64_t = self.context.i64_type();
        let fit = |why: &str| self.refuse(why.into());
        let slot = self.temp_slot(ptr_t.into())?;
        let empty = self
            .builder
            .build_call(
                alloc_symbol(self.context, self.module),
                &[i64_t.const_int(8, false).into()],
                "",
            )
            .map_err(|_| fit("alloc failed"))?
            .try_as_basic_value()
            .basic()
            .ok_or_else(|| fit("alloc returned void"))?
            .into_pointer_value();
        self.builder
            .build_store(empty, i64_t.const_zero())
            .map_err(|_| fit("store failed"))?;
        self.builder
            .build_store(slot, empty)
            .map_err(|_| fit("store failed"))?;
        let before = self.sink.replace(Some(slot));
        let shown = self.write_piece(reg);
        self.sink.set(before);
        shown?;
        Ok(self
            .builder
            .build_load(ptr_t, slot, "")
            .map_err(|_| fit("load failed"))?
            .into_pointer_value())
    }

    fn write_cause(
        &self,
        bits: IntValue<'c>,
    ) -> Result<(), Ungenerated> {
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let i32_t = self.context.i32_type();
        let func = self.function()?;
        let high = b
            .build_right_shift(
                bits,
                self.context.i64_type().const_int(32, false),
                false,
                "",
            )
            .map_err(|_| fit("shift failed"))?;
        let site = b
            .build_int_truncate(high, i32_t, "")
            .map_err(|_| fit("truncate failed"))?;
        let here =
            b.get_insert_block().ok_or_else(|| fit("no block"))?;
        let done = self.context.append_basic_block(func, "said");
        let mut cases = Vec::new();
        for (no, s) in self.sites.entries().iter().enumerate() {
            let line = lang_trap::cause_line(
                s.reason,
                &s.operation,
                s.file,
                s.line,
            );
            let block = self.context.append_basic_block(func, "why");
            b.position_at_end(block);
            self.write_text_literal(&line)?;
            b.build_unconditional_branch(done)
                .map_err(|_| fit("branch failed"))?;
            cases.push((i32_t.const_int(no as u64, false), block));
        }
        b.position_at_end(here);
        b.build_switch(site, done, &cases)
            .map_err(|_| fit("switch failed"))?;
        b.position_at_end(done);
        let mid = b
            .build_right_shift(
                bits,
                self.context.i64_type().const_int(16, false),
                false,
                "",
            )
            .map_err(|_| fit("shift failed"))?;
        let got = b
            .build_and(mid, self.context.i64_type().const_int(0xFFFF, false), "")
            .map_err(|_| fit("and failed"))?;
        let got = b
            .build_int_truncate(got, i32_t, "")
            .map_err(|_| fit("truncate failed"))?;
        let after = self.context.append_basic_block(func, "received");
        let mut cases = Vec::new();
        for (no, s) in self.sites.entries().iter().enumerate() {
            if s.reason != Reason::StackLimitExceeded {
                continue;
            }
            let line = lang_trap::received_line(s.file, s.line);
            let block = self.context.append_basic_block(func, "where");
            b.position_at_end(block);
            self.write_text_literal(&line)?;
            b.build_unconditional_branch(after)
                .map_err(|_| fit("branch failed"))?;
            cases.push((i32_t.const_int(no as u64 + 1, false), block));
        }
        b.position_at_end(done);
        b.build_switch(got, after, &cases)
            .map_err(|_| fit("switch failed"))?;
        b.position_at_end(after);
        Ok(())
    }

    fn received_after(
        &self,
        value: BasicValueEnum<'c>,
        kind: Kind,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let mut layers = 0u64;
        let mut here = kind;
        while let Kind::Maybe(inner) = here {
            layers += 1;
            here = inner.to_kind();
        }
        if layers == 0 {
            return Ok(value);
        }
        let Ok(site) = self.site_index(Reason::StackLimitExceeded) else {
            return Ok(value);
        };
        if site >= u32::from(u16::MAX) {
            return Ok(value);
        }
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let func = self.function()?;
        let i8_t = self.context.i8_type();
        let i16_t = self.context.i16_type();
        let ty = value.get_type();
        let slot = self.temp_slot(ty)?;
        self.unaligned(b.build_store(slot, value))?;
        let at = |off: u64| unsafe {
            b.build_gep(i8_t, slot, &[self.context.i64_type().const_int(off, false)], "")
                .map_err(|_| fit("gep failed"))
        };
        let done = self.context.append_basic_block(func, "received_done");
        for k in 0..layers {
            let flag = b
                .build_load(self.context.bool_type(), at(k)?, "")
                .map_err(|_| fit("flag did not fit"))?;
            if let Some(i) = flag.as_instruction_value() {
                let _ = i.set_alignment(1);
            }
            let empty = self.context.append_basic_block(func, "received_empty");
            let next = self.context.append_basic_block(func, "received_next");
            b.build_conditional_branch(flag.into_int_value(), next, empty)
                .map_err(|_| fit("branch failed"))?;
            b.position_at_end(empty);
            let place = at(k + 3)?;
            let old = b
                .build_load(i16_t, place, "")
                .map_err(|_| fit("received did not fit"))?;
            if let Some(i) = old.as_instruction_value() {
                let _ = i.set_alignment(1);
            }
            let old = old.into_int_value();
            let none = b
                .build_int_compare(IntPredicate::EQ, old, i16_t.const_zero(), "")
                .map_err(|_| fit("compare failed"))?;
            let mark = i16_t.const_int(u64::from(site) + 1, false);
            let new = b
                .build_select(none, mark, old, "")
                .map_err(|_| fit("select failed"))?;
            self.unaligned(b.build_store(place, new))?;
            b.build_unconditional_branch(done)
                .map_err(|_| fit("branch failed"))?;
            b.position_at_end(next);
        }
        b.build_unconditional_branch(done)
            .map_err(|_| fit("branch failed"))?;
        b.position_at_end(done);
        let got = b
            .build_load(ty, slot, "")
            .map_err(|_| fit("load failed"))?;
        if let Some(i) = got.as_instruction_value() {
            let _ = i.set_alignment(1);
        }
        Ok(got)
    }

    fn cause_of(
        &self,
        whole: BasicValueEnum<'c>,
        kind: Kind,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let shown = shape_of(self.context, kind, self.body.shapes)
            .ok_or(self.refuse("optional kind did not fit".into()))?
            .into_struct_type();
        let b = &self.builder;
        self.unaligned(b.build_store(self.scratch, whole))?;
        let slot = b
            .build_struct_gep(shown, self.scratch, 1, "")
            .map_err(|_| self.refuse("slot did not fit".into()))?;
        let made = b
            .build_load(self.context.i64_type(), slot, "")
            .map_err(|_| self.refuse("cause did not fit".into()))?;
        if let Some(i) = made.as_instruction_value() {
            let _ = i.set_alignment(1);
        }
        Ok(made)
    }

    fn write_u64(&self, v: IntValue<'c>) -> Result<(), Ungenerated> {
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let i64_t = self.context.i64_type();
        let func = self.function()?;
        let big = self.context.append_basic_block(func, "big");
        let small = self.context.append_basic_block(func, "small");
        let done = self.context.append_basic_block(func, "written");
        let top = b
            .build_int_compare(
                IntPredicate::SLT,
                v,
                i64_t.const_zero(),
                "",
            )
            .map_err(|_| fit("compare failed"))?;
        b.build_conditional_branch(top, big, small)
            .map_err(|_| fit("branch failed"))?;
        b.position_at_end(big);
        let ten = i64_t.const_int(10, false);
        let head = b
            .build_int_unsigned_div(v, ten, "")
            .map_err(|_| fit("div failed"))?;
        let last = b
            .build_int_unsigned_rem(v, ten, "")
            .map_err(|_| fit("rem failed"))?;
        for part in [head, last] {
            self.put_int(part)?;
        }
        b.build_unconditional_branch(done)
            .map_err(|_| fit("branch failed"))?;
        b.position_at_end(small);
        self.put_int(v)?;
        b.build_unconditional_branch(done)
            .map_err(|_| fit("branch failed"))?;
        b.position_at_end(done);
        Ok(())
    }

    fn char_text(
        &self,
        c: IntValue<'c>,
    ) -> Result<PointerValue<'c>, Ungenerated> {
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let i32_t = self.context.i32_type();
        let i8_t = self.context.i8_type();
        let i64_t = self.context.i64_type();
        let k = |n: u64| i32_t.const_int(n, false);
        let below = |n: u64| {
            b.build_int_compare(IntPredicate::ULT, c, k(n), "")
                .map_err(|_| fit("compare failed"))
        };
        let (one, two, three) =
            (below(0x80)?, below(0x800)?, below(0x10000)?);
        let pick = |cond, yes: IntValue<'c>, no: IntValue<'c>| {
            b.build_select(cond, yes, no, "")
                .map(|v| v.into_int_value())
                .map_err(|_| fit("select failed"))
        };
        let shr = |n: u64| {
            b.build_right_shift(c, k(n), false, "")
                .map_err(|_| fit("shift failed"))
        };
        let tail =
            |v: IntValue<'c>| -> Result<IntValue<'c>, Ungenerated> {
                let low = b
                    .build_and(v, k(0x3F), "")
                    .map_err(|_| fit("and failed"))?;
                b.build_or(low, k(0x80), "")
                    .map_err(|_| fit("or failed"))
            };
        let lead = |v: IntValue<'c>, mark: u64| {
            b.build_or(v, k(mark), "").map_err(|_| fit("or failed"))
        };
        let len = pick(
            one,
            k(1),
            pick(two, k(2), pick(three, k(3), k(4))?)?,
        )?;
        let b0 = pick(
            one,
            c,
            pick(
                two,
                lead(shr(6)?, 0xC0)?,
                pick(
                    three,
                    lead(shr(12)?, 0xE0)?,
                    lead(shr(18)?, 0xF0)?,
                )?,
            )?,
        )?;
        let b1 = pick(
            two,
            tail(c)?,
            pick(three, tail(shr(6)?)?, tail(shr(12)?)?)?,
        )?;
        let b2 = pick(three, tail(c)?, tail(shr(6)?)?)?;
        let b3 = tail(c)?;
        let block_t = self.context.struct_type(
            &[i64_t.into(), i8_t.array_type(4).into()],
            false,
        );
        let block = self.temp_slot(block_t.into())?;
        let wide = b
            .build_int_z_extend(len, i64_t, "")
            .map_err(|_| fit("extend failed"))?;
        self.store_at(block, 0, wide.into())?;
        for (no, byte) in [b0, b1, b2, b3].into_iter().enumerate() {
            let narrow = b
                .build_int_truncate(byte, i8_t, "")
                .map_err(|_| fit("truncate failed"))?;
            self.store_at(block, 8 + no as u64, narrow.into())?;
        }
        Ok(block)
    }

    fn write_text_literal(
        &self,
        text: &str,
    ) -> Result<(), Ungenerated> {
        let handle = self.text_constant(text)?;
        self.put_text(handle)
    }

    fn line_end(&self) -> Result<(), Ungenerated> {
        self.write_text_literal("\n")
    }

    fn printed(
        &self,
        args: &[lang_graph::Reg],
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let [only] = args else {
            return Err(self.refuse("print takes one value".into()));
        };
        self.write_piece(*only)?;
        self.line_end()?;
        self.drop_temporary_if_needed(*only)?;
        Ok(self.context.i64_type().const_zero().into())
    }
}

fn elem_shape<'c>(
    context: &'c Context,
    kind: Kind,
    shapes: &[crate::Shape],
) -> (inkwell::types::BasicTypeEnum<'c>, u64) {
    match shape_of(context, kind, shapes) {
        Some(t) => (t, u64::from(crate::kind_size(kind, shapes))),
        None => (context.i64_type().into(), 8),
    }
}

impl<'a, 'c> Writing<'a, 'c> {
    fn function(&self) -> Result<FunctionValue<'c>, Ungenerated> {
        self.builder
            .get_insert_block()
            .and_then(|b| b.get_parent())
            .ok_or_else(|| self.refuse("no function".into()))
    }

    fn here(&self) -> Result<BasicBlock<'c>, Ungenerated> {
        self.builder
            .get_insert_block()
            .ok_or_else(|| self.refuse("no block".into()))
    }

    fn byte_at(
        &self,
        base: PointerValue<'c>,
        at: IntValue<'c>,
    ) -> Result<PointerValue<'c>, Ungenerated> {
        let i8_t = self.context.i8_type();
        unsafe { self.builder.build_gep(i8_t, base, &[at], "") }
            .map_err(|_| self.refuse("gep failed".into()))
    }

    fn load_at(
        &self,
        base: PointerValue<'c>,
        at: u64,
        ty: BasicTypeEnum<'c>,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        closure::load_at(self.context, &self.builder, base, at, ty)
            .ok_or_else(|| self.refuse("load failed".into()))
    }

    fn store_at(
        &self,
        base: PointerValue<'c>,
        at: u64,
        value: BasicValueEnum<'c>,
    ) -> Result<(), Ungenerated> {
        let i64_t = self.context.i64_type();
        let place = self.byte_at(base, i64_t.const_int(at, false))?;
        self.unaligned(self.builder.build_store(place, value))
    }

    fn alloc(
        &self,
        bytes: IntValue<'c>,
    ) -> Result<PointerValue<'c>, Ungenerated> {
        let target = alloc_symbol(self.context, self.module);
        let call = self
            .builder
            .build_call(target, &[bytes.into()], "")
            .map_err(|_| self.refuse("alloc failed".into()))?;
        match call.try_as_basic_value() {
            inkwell::values::ValueKind::Basic(v) => {
                Ok(v.into_pointer_value())
            }
            _ => Err(self.refuse("alloc returned void".into())),
        }
    }

    fn new_header(
        &self,
        len: IntValue<'c>,
        cap: IntValue<'c>,
        items: PointerValue<'c>,
    ) -> Result<PointerValue<'c>, Ungenerated> {
        let i64_t = self.context.i64_type();
        let hdr = self.alloc(i64_t.const_int(24, false))?;
        self.store_at(hdr, 0, len.into())?;
        self.store_at(hdr, 8, cap.into())?;
        self.store_at(hdr, 16, items.into())?;
        Ok(hdr)
    }

    fn header(
        &self,
        hdr: PointerValue<'c>,
    ) -> Result<(IntValue<'c>, PointerValue<'c>), Ungenerated> {
        let i64_t = self.context.i64_type();
        let ptr_t = self.context.ptr_type(AddressSpace::default());
        let len = self.load_at(hdr, 0, i64_t.into())?.into_int_value();
        let items = self.load_at(hdr, 16, ptr_t.into())?;
        Ok((len, items.into_pointer_value()))
    }

    fn room(
        &self,
        hdr: PointerValue<'c>,
        step: u64,
    ) -> Result<PointerValue<'c>, Ungenerated> {
        let i64_t = self.context.i64_type();
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let (len, old) = self.header(hdr)?;
        let cap = self.load_at(hdr, 8, i64_t.into())?.into_int_value();
        let func = self.function()?;
        let grow = self.context.append_basic_block(func, "grow");
        let ready = self.context.append_basic_block(func, "ready");
        let full = b
            .build_int_compare(IntPredicate::EQ, len, cap, "")
            .map_err(|_| fit("compare failed"))?;
        b.build_conditional_branch(full, grow, ready)
            .map_err(|_| fit("branch failed"))?;
        b.position_at_end(grow);
        let empty = b
            .build_int_compare(
                IntPredicate::EQ,
                cap,
                i64_t.const_zero(),
                "",
            )
            .map_err(|_| fit("compare failed"))?;
        let twice = b
            .build_int_mul(cap, i64_t.const_int(2, false), "")
            .map_err(|_| fit("mul failed"))?;
        let wider = b
            .build_select(empty, i64_t.const_int(4, false), twice, "")
            .map_err(|_| fit("select failed"))?
            .into_int_value();
        let step_v = i64_t.const_int(step, false);
        let bytes = b
            .build_int_mul(wider, step_v, "")
            .map_err(|_| fit("mul failed"))?;
        let new = self.alloc(bytes)?;
        let moved = b
            .build_int_mul(len, step_v, "")
            .map_err(|_| fit("mul failed"))?;
        let copy = bytes_symbol(self.context, self.module);
        b.build_call(copy, &[new.into(), old.into(), moved.into()], "")
            .map_err(|_| fit("copy failed"))?;
        let free = freeing_symbol(self.context, self.module);
        b.build_call(free, &[old.into()], "")
            .map_err(|_| fit("free failed"))?;
        self.store_at(hdr, 8, wider.into())?;
        self.store_at(hdr, 16, new.into())?;
        b.build_unconditional_branch(ready)
            .map_err(|_| fit("branch failed"))?;
        b.position_at_end(ready);
        Ok(self.header(hdr)?.1)
    }

    fn each_index(
        &self,
        len: IntValue<'c>,
        each: &dyn Fn(IntValue<'c>) -> Result<(), Ungenerated>,
    ) -> Result<(), Ungenerated> {
        let i64_t = self.context.i64_type();
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let func = self.function()?;
        let cond = self.context.append_basic_block(func, "each");
        let body = self.context.append_basic_block(func, "item");
        let after = self.context.append_basic_block(func, "after");
        let i_slot = self.temp_slot(i64_t.into())?;
        b.build_store(i_slot, i64_t.const_zero())
            .map_err(|_| fit("store failed"))?;
        b.build_unconditional_branch(cond)
            .map_err(|_| fit("branch failed"))?;
        b.position_at_end(cond);
        let i = b
            .build_load(i64_t, i_slot, "")
            .map_err(|_| fit("load failed"))?
            .into_int_value();
        let more = b
            .build_int_compare(IntPredicate::ULT, i, len, "")
            .map_err(|_| fit("compare failed"))?;
        b.build_conditional_branch(more, body, after)
            .map_err(|_| fit("branch failed"))?;
        b.position_at_end(body);
        each(i)?;
        let next = b
            .build_int_add(i, i64_t.const_int(1, false), "")
            .map_err(|_| fit("add failed"))?;
        b.build_store(i_slot, next)
            .map_err(|_| fit("store failed"))?;
        b.build_unconditional_branch(cond)
            .map_err(|_| fit("branch failed"))?;
        b.position_at_end(after);
        Ok(())
    }
}

fn held_name(held: &Held, shapes: &[crate::Shape]) -> String {
    match held {
        Held::Flat => "f".into(),
        Held::Closure => "c".into(),
        Held::Text => "t".into(),
        Held::List(_, h) => format!("l{}", held_name(h, shapes)),
        Held::Record(id, _) => format!("r{id}"),
        Held::Variant(id, _) => format!("v{id}"),
        Held::Maybe(h) => format!("q{}", held_name(h, shapes)),
        Held::Object(id, _) | Held::Again(id) => format!("o{id}"),
        Held::Boxed(id) => format!("b{id}"),
        Held::Map(k, v, kh, vh) => format!(
            "m{}_{}_{}_{}",
            crate::kind_size(*k, shapes),
            crate::kind_size(*v, shapes),
            held_name(kh, shapes),
            held_name(vh, shapes)
        ),
    }
}

fn by_handle(held: &Held) -> bool {
    matches!(
        held,
        Held::Text
            | Held::List(..)
            | Held::Map(..)
            | Held::Object(..)
            | Held::Again(_)
            | Held::Boxed(_)
    )
}

fn drop_symbol<'c>(
    context: &'c Context,
    module: &Module<'c>,
    shapes: &[crate::Shape],
    held: &Held,
) -> Option<FunctionValue<'c>> {
    let name = format!("lang_drop_{}", held_name(held, shapes));
    if matches!(held, Held::Flat) {
        return None;
    }
    let ptr_t = context.ptr_type(AddressSpace::default());
    let fn_t = context.void_type().fn_type(&[ptr_t.into()], false);
    let func = if let Some(known) = module.get_function(&name) {
        if known.get_first_basic_block().is_some() {
            return Some(known);
        }
        known
    } else {
        module.add_function(&name, fn_t, Some(Linkage::Private))
    };
    let held = match held {
        Held::Again(id) => &shapes.get(*id as usize)?.held,
        other => other,
    };
    let i64_t = context.i64_type();
    let b = context.create_builder();
    let entry = context.append_basic_block(func, "entry");
    let done = context.append_basic_block(func, "done");
    b.position_at_end(entry);
    let at = func.get_nth_param(0)?.into_pointer_value();
    let free_fn = freeing_symbol(context, module);
    let byte = |base: PointerValue<'c>, off: IntValue<'c>| unsafe {
        b.build_gep(context.i8_type(), base, &[off], "").ok()
    };
    let load_ptr =
        |from: PointerValue<'c>| -> Option<PointerValue<'c>> {
            let got = b.build_load(ptr_t, from, "").ok()?;
            got.as_instruction_value()?.set_alignment(1).ok()?;
            Some(got.into_pointer_value())
        };
    let pass = |f: FunctionValue<'c>,
                h: &Held,
                place: PointerValue<'c>|
     -> Option<()> {
        let given = if by_handle(h) {
            load_ptr(place)?
        } else {
            place
        };
        b.build_call(f, &[given.into()], "").ok().map(|_| ())
    };
    let fields = |base: PointerValue<'c>,
                  kinds: &[Kind],
                  helds: &[Held]|
     -> Option<()> {
        let offsets = closure::field_offsets(kinds.iter().copied(), shapes);
        for (off, h) in offsets.zip(helds) {
            if *h != Held::Flat {
                let f = drop_symbol(context, module, shapes, h)?;
                let place = byte(base, i64_t.const_int(off, false))?;
                pass(f, h, place)?;
            }
        }
        Some(())
    };
    let walk = |items: PointerValue<'c>,
                len: IntValue<'c>,
                step: u64,
                each: &dyn Fn(PointerValue<'c>) -> Option<()>|
     -> Option<()> {
        let i_slot = b.build_alloca(i64_t, "i").ok()?;
        b.build_store(i_slot, i64_t.const_zero()).ok()?;
        let cond = context.append_basic_block(func, "cond");
        let body = context.append_basic_block(func, "item");
        let after = context.append_basic_block(func, "after");
        b.build_unconditional_branch(cond).ok()?;
        b.position_at_end(cond);
        let i = b.build_load(i64_t, i_slot, "").ok()?.into_int_value();
        let more =
            b.build_int_compare(IntPredicate::ULT, i, len, "").ok()?;
        b.build_conditional_branch(more, body, after).ok()?;
        b.position_at_end(body);
        let off = b
            .build_int_mul(i, i64_t.const_int(step, false), "")
            .ok()?;
        each(byte(items, off)?)?;
        let next =
            b.build_int_add(i, i64_t.const_int(1, false), "").ok()?;
        b.build_store(i_slot, next).ok()?;
        b.build_unconditional_branch(cond).ok()?;
        b.position_at_end(after);
        Some(())
    };
    let unless_null = |p: PointerValue<'c>| -> Option<()> {
        let go = context.append_basic_block(func, "go");
        let null = b.build_is_null(p, "").ok()?;
        b.build_conditional_branch(null, done, go).ok()?;
        b.position_at_end(go);
        Some(())
    };
    match held {
        Held::Text => {
            b.build_call(free_fn, &[at.into()], "").ok()?;
        }
        Held::Closure => {
            let ptr_size =
                u64::from(crate::kind_size(Kind::Handle, shapes));
            let env = closure::load_at(
                context, &b, at, ptr_size, ptr_t.into(),
            )?
            .into_pointer_value();
            unless_null(env)?;
            let drop = closure::load_at(
                context, &b, env, 0, ptr_t.into(),
            )?
            .into_pointer_value();
            b.build_indirect_call(fn_t, drop, &[env.into()], "").ok()?;
        }
        Held::List(..) | Held::Map(..) => {
            let hdr = at;
            unless_null(hdr)?;
            let len =
                b.build_load(i64_t, hdr, "").ok()?.into_int_value();
            let items =
                load_ptr(byte(hdr, i64_t.const_int(16, false))?)?;
            match held {
                Held::List(kind, item) if **item != Held::Flat => {
                    let step =
                        u64::from(crate::kind_size(*kind, shapes));
                    let f =
                        drop_symbol(context, module, shapes, item)?;
                    walk(items, len, step, &|p| pass(f, item, p))?;
                }
                Held::Map(k, v, kh, vh)
                    if **kh != Held::Flat || **vh != Held::Flat =>
                {
                    let ks = u64::from(crate::kind_size(*k, shapes));
                    let vs = u64::from(crate::kind_size(*v, shapes));
                    walk(items, len, ks + vs, &|p| {
                        fields(
                            p,
                            &[*k, *v],
                            &[(**kh).clone(), (**vh).clone()],
                        )
                    })?;
                }
                _ => {}
            }
            b.build_call(free_fn, &[items.into()], "").ok()?;
            b.build_call(free_fn, &[hdr.into()], "").ok()?;
        }
        Held::Record(id, helds) => {
            let shape = shapes.get(*id as usize)?;
            fields(at, &shape.fields, helds)?;
        }
        Held::Variant(id, cases) => {
            let shape = shapes.get(*id as usize)?;
            let tag_t = crate::tag_type(context, shape);
            let skip = crate::tag_bytes(shape);
            let tag = match skip {
                0 => tag_t.const_zero(),
                _ => {
                    let tag = b
                        .build_load(tag_t, at, "")
                        .ok()?
                        .into_int_value();
                    tag.as_instruction_value()?
                        .set_alignment(1)
                        .ok()?;
                    tag
                }
            };
            let skip = i64_t.const_int(u64::from(skip), false);
            let data = byte(at, skip)?;
            for (no, helds) in cases.iter().enumerate() {
                if helds.iter().all(|h| *h == Held::Flat) {
                    continue;
                }
                let case = shape.variants.get(no)?;
                let this = context.append_basic_block(func, "case");
                let other = context.append_basic_block(func, "other");
                let want = tag_t.const_int(no as u64, false);
                let same = b
                    .build_int_compare(IntPredicate::EQ, tag, want, "")
                    .ok()?;
                b.build_conditional_branch(same, this, other).ok()?;
                b.position_at_end(this);
                fields(data, &case.fields, helds)?;
                b.build_unconditional_branch(done).ok()?;
                b.position_at_end(other);
            }
        }
        Held::Maybe(inner) => {
            let flag = b
                .build_load(context.bool_type(), at, "")
                .ok()?
                .into_int_value();
            let there = context.append_basic_block(func, "there");
            b.build_conditional_branch(flag, there, done).ok()?;
            b.position_at_end(there);
            let f = drop_symbol(context, module, shapes, inner)?;
            let place = byte(at, i64_t.const_int(1, false))?;
            pass(f, inner, place)?;
        }
        Held::Object(id, helds) => {
            let block = at;
            unless_null(block)?;
            let shape = shapes.get(*id as usize)?;
            fields(block, &shape.fields, helds)?;
            b.build_call(free_fn, &[block.into()], "").ok()?;
        }
        Held::Boxed(id) => {
            let block = at;
            unless_null(block)?;
            let word = b.build_ptr_to_int(block, i64_t, "").ok()?;
            let low = b
                .build_and(word, i64_t.const_int(1, false), "")
                .ok()?;
            let tagged = b
                .build_int_compare(
                    IntPredicate::NE,
                    low,
                    i64_t.const_zero(),
                    "",
                )
                .ok()?;
            let held_block = context.append_basic_block(func, "held");
            b.build_conditional_branch(tagged, done, held_block).ok()?;
            b.position_at_end(held_block);
            let inner = shapes.get(*id as usize)?.held.clone();
            let flag = b
                .build_load(context.bool_type(), block, "")
                .ok()?
                .into_int_value();
            let there = context.append_basic_block(func, "there");
            let gone = context.append_basic_block(func, "gone");
            b.build_conditional_branch(flag, there, gone).ok()?;
            b.position_at_end(there);
            let value = byte(block, i64_t.const_int(1, false))?;
            let f = drop_symbol(context, module, shapes, &inner);
            if let Some(f) = f {
                pass(f, &inner, value)?;
            }
            b.build_unconditional_branch(gone).ok()?;
            b.position_at_end(gone);
            b.build_call(free_fn, &[block.into()], "").ok()?;
        }
        Held::Flat | Held::Again(_) => {}
    }
    b.build_unconditional_branch(done).ok()?;
    b.position_at_end(done);
    b.build_return(None).ok()?;
    Some(func)
}

fn copy_list_symbol<'c>(
    context: &'c Context,
    module: &Module<'c>,
) -> Option<FunctionValue<'c>> {
    const NAME: &str = "lang_copy_list";
    if let Some(known) = module.get_function(NAME) {
        return Some(known);
    }
    let ptr_t = context.ptr_type(AddressSpace::default());
    let i64_t = context.i64_type();
    let i8_t = context.i8_type();
    let fn_t = ptr_t.fn_type(&[ptr_t.into(), i64_t.into()], false);
    let func = module.add_function(NAME, fn_t, Some(Linkage::Private));
    let b = context.create_builder();
    b.position_at_end(context.append_basic_block(func, "entry"));
    let src = func.get_nth_param(0)?.into_pointer_value();
    let step = func.get_nth_param(1)?.into_int_value();
    let alloc = alloc_symbol(context, module);
    let at = |base: PointerValue<'c>, off: u64| unsafe {
        b.build_gep(i8_t, base, &[i64_t.const_int(off, false)], "")
            .ok()
    };
    let len = b.build_load(i64_t, src, "").ok()?.into_int_value();
    let src_items = b
        .build_load(ptr_t, at(src, 16)?, "")
        .ok()?
        .into_pointer_value();
    let hdr = b
        .build_call(alloc, &[i64_t.const_int(24, false).into()], "")
        .ok()?
        .try_as_basic_value()
        .basic()?
        .into_pointer_value();
    let bytes = b.build_int_mul(len, step, "").ok()?;
    let items = b
        .build_call(alloc, &[bytes.into()], "")
        .ok()?
        .try_as_basic_value()
        .basic()?
        .into_pointer_value();
    let copy = bytes_symbol(context, module);
    b.build_call(
        copy,
        &[items.into(), src_items.into(), bytes.into()],
        "",
    )
    .ok()?;
    b.build_store(hdr, len).ok()?;
    b.build_store(at(hdr, 8)?, len).ok()?;
    b.build_store(at(hdr, 16)?, items).ok()?;
    b.build_return(Some(&hdr)).ok()?;
    Some(func)
}

fn copy_text_symbol<'c>(
    context: &'c Context,
    module: &Module<'c>,
) -> FunctionValue<'c> {
    const NAME: &str = "lang_copy_text";
    if let Some(known) = module.get_function(NAME) {
        return known;
    }
    let ptr_t = context.ptr_type(AddressSpace::default());
    let i64_t = context.i64_type();
    let i8_t = context.i8_type();
    let fn_t = ptr_t.fn_type(&[ptr_t.into()], false);
    let func = module.add_function(NAME, fn_t, Some(Linkage::Private));
    let entry = context.append_basic_block(func, "entry");
    let non_null = context.append_basic_block(func, "non_null");
    let ret_null = context.append_basic_block(func, "ret_null");
    let builder = context.create_builder();
    builder.position_at_end(entry);
    let src = func.get_nth_param(0).unwrap().into_pointer_value();
    let is_null = builder
        .build_int_compare(
            IntPredicate::EQ,
            builder.build_ptr_to_int(src, i64_t, "").unwrap(),
            i64_t.const_zero(),
            "",
        )
        .unwrap();
    builder
        .build_conditional_branch(is_null, ret_null, non_null)
        .unwrap();

    builder.position_at_end(ret_null);
    builder.build_return(Some(&ptr_t.const_null())).unwrap();

    builder.position_at_end(non_null);
    let clean = unmark_ptr(&builder, context, src);
    let len = builder
        .build_load(i64_t, clean, "")
        .unwrap()
        .into_int_value();
    let eight = i64_t.const_int(8, false);
    let total = builder.build_int_add(len, eight, "").unwrap();
    let alloc_fn = alloc_symbol(context, module);
    let call_res =
        builder.build_call(alloc_fn, &[total.into()], "").unwrap();
    let inkwell::values::ValueKind::Basic(got_v) =
        call_res.try_as_basic_value()
    else {
        panic!("alloc returned void");
    };
    let dst = got_v.into_pointer_value();
    builder.build_store(dst, len).unwrap();
    let dst_data =
        unsafe { builder.build_gep(i8_t, dst, &[eight], "").unwrap() };
    let src_data = unsafe {
        builder.build_gep(i8_t, clean, &[eight], "").unwrap()
    };
    let copy_fn = bytes_symbol(context, module);
    builder
        .build_call(
            copy_fn,
            &[dst_data.into(), src_data.into(), len.into()],
            "",
        )
        .unwrap();
    builder.build_return(Some(&dst)).unwrap();
    func
}

impl<'a, 'c> Writing<'a, 'c> {
    fn list_literal(
        &self,
        elements: &[lang_graph::Reg],
        kind: Kind,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let i64_t = self.context.i64_type();
        let n = elements.len() as u64;
        let ptr_t = self.context.ptr_type(AddressSpace::default());
        let items = if n == 0 {
            ptr_t.const_null()
        } else {
            let item = self.item_of(kind, elements[0])?;
            let step =
                u64::from(crate::kind_size(item, self.body.shapes));
            let items =
                self.alloc(i64_t.const_int(n * step, false))?;
            for (i, e) in elements.iter().enumerate() {
                let at = i64_t.const_int(i as u64 * step, false);
                let slot = self.byte_at(items, at)?;
                self.unaligned(
                    self.builder.build_store(slot, self.got(*e)?),
                )?;
            }
            items
        };
        let len = i64_t.const_int(n, false);
        self.new_header(len, len, items).map(Into::into)
    }

    fn item_of(
        &self,
        _kind: Kind,
        first: lang_graph::Reg,
    ) -> Result<Kind, Ungenerated> {
        self.body
            .places
            .get(&first.0)
            .copied()
            .ok_or_else(|| self.refuse("list item has no kind".into()))
    }

    fn list_ask(
        &self,
        base: lang_graph::Reg,
        name: &str,
        args: &[lang_graph::Reg],
        kind: Kind,
        dest: lang_graph::Reg,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let i64_t = self.context.i64_type();
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let hdr = self.got(base)?.into_pointer_value();
        let (len, items) = self.header(hdr)?;
        let idx = match (name, args) {
            ("first", []) => i64_t.const_zero(),
            ("last", []) => b
                .build_int_sub(len, i64_t.const_int(1, false), "")
                .map_err(|_| fit("sub failed"))?,
            ("at", [i]) => {
                let signed = self.is_signed(*i);
                self.widen(self.whole(*i)?, i64_t, signed)?
            }
            _ => return Err(fit("list question of unknown form")),
        };
        let item = self.elem_kind(base)?;
        let step = self.elem_bytes(base)?;
        let func = self.function()?;
        let there = self.context.append_basic_block(func, "there");
        let gone = self.context.append_basic_block(func, "gone");
        let done = self.context.append_basic_block(func, "asked");
        let inside = b
            .build_int_compare(IntPredicate::ULT, idx, len, "")
            .map_err(|_| fit("compare failed"))?;
        b.build_conditional_branch(inside, there, gone)
            .map_err(|_| fit("branch failed"))?;
        b.position_at_end(there);
        let off = b
            .build_int_mul(idx, i64_t.const_int(step, false), "")
            .map_err(|_| fit("mul failed"))?;
        let slot = self.byte_at(items, off)?;
        let value = self.element(base, slot, item, item, dest)?;
        let yes = self.context.bool_type().const_int(1, false);
        let found = self.optional_value(kind, yes, Some(value), None)?;
        let found_bb = self.here()?;
        b.build_unconditional_branch(done)
            .map_err(|_| fit("branch failed"))?;
        b.position_at_end(gone);
        let site =
            self.site_index(Reason::IndexOutOfBounds).unwrap_or(0);
        let bits = cause_bits(Reason::IndexOutOfBounds, site);
        let cause = i64_t.const_int(bits, false);
        let no = self.context.bool_type().const_zero();
        let empty = self.optional_value(kind, no, None, Some(cause))?;
        let empty_bb = self.here()?;
        b.build_unconditional_branch(done)
            .map_err(|_| fit("branch failed"))?;
        b.position_at_end(done);
        let shown = shape_of(self.context, kind, self.body.shapes)
            .ok_or_else(|| fit("optional ty failed"))?;
        let phi =
            b.build_phi(shown, "").map_err(|_| fit("phi failed"))?;
        phi.add_incoming(&[(&found, found_bb), (&empty, empty_bb)]);
        self.drop_temporary_if_needed(base)?;
        Ok(phi.as_basic_value())
    }

    fn list_len(
        &self,
        base: lang_graph::Reg,
    ) -> Result<IntValue<'c>, Ungenerated> {
        let hdr = self.got(base)?.into_pointer_value();
        Ok(self.header(hdr)?.0)
    }

    fn list_pop(
        &self,
        base: lang_graph::Reg,
        kind: Kind,
        dest: lang_graph::Reg,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let i64_t = self.context.i64_type();
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let hdr = self.got(base)?.into_pointer_value();
        let (len, items) = self.header(hdr)?;
        let item = self.elem_kind(base)?;
        let step = self.elem_bytes(base)?;
        let func = self.function()?;
        let there = self.context.append_basic_block(func, "there");
        let gone = self.context.append_basic_block(func, "gone");
        let done = self.context.append_basic_block(func, "popped");
        let any = b
            .build_int_compare(
                IntPredicate::UGT,
                len,
                i64_t.const_zero(),
                "",
            )
            .map_err(|_| fit("compare failed"))?;
        b.build_conditional_branch(any, there, gone)
            .map_err(|_| fit("branch failed"))?;
        b.position_at_end(there);
        let new_len = b
            .build_int_sub(len, i64_t.const_int(1, false), "")
            .map_err(|_| fit("sub failed"))?;
        self.store_at(hdr, 0, new_len.into())?;
        let off = b
            .build_int_mul(
                new_len,
                i64_t.const_int(step, false),
                "",
            )
            .map_err(|_| fit("mul failed"))?;
        let slot = self.byte_at(items, off)?;
        let value = self.element(base, slot, item, item, dest)?;
        let owning = matches!(
            self.contents_held(base),
            Some(Held::List(_, inner)) if **inner != Held::Flat
        );
        if owning {
            let zero = value.get_type().const_zero();
            self.unaligned(b.build_store(slot, zero))?;
        }
        let yes = self.context.bool_type().const_int(1, false);
        let found = self.optional_value(kind, yes, Some(value), None)?;
        let found_bb = self.here()?;
        b.build_unconditional_branch(done)
            .map_err(|_| fit("branch failed"))?;
        b.position_at_end(gone);
        let site =
            self.site_index(Reason::IndexOutOfBounds).unwrap_or(0);
        let bits = cause_bits(Reason::IndexOutOfBounds, site);
        let cause = i64_t.const_int(bits, false);
        let no = self.context.bool_type().const_zero();
        let empty = self.optional_value(kind, no, None, Some(cause))?;
        let empty_bb = self.here()?;
        b.build_unconditional_branch(done)
            .map_err(|_| fit("branch failed"))?;
        b.position_at_end(done);
        let shown = shape_of(self.context, kind, self.body.shapes)
            .ok_or_else(|| fit("optional ty failed"))?;
        let phi =
            b.build_phi(shown, "").map_err(|_| fit("phi failed"))?;
        phi.add_incoming(&[(&found, found_bb), (&empty, empty_bb)]);
        Ok(phi.as_basic_value())
    }

    fn list_push(
        &self,
        base: lang_graph::Reg,
        args: &[lang_graph::Reg],
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let [arg] = args else {
            return Err(self.refuse("push takes one argument".into()));
        };
        let i64_t = self.context.i64_type();
        let hdr = self.got(base)?.into_pointer_value();
        let step = self.elem_bytes(base)?;
        let items = self.room(hdr, step)?;
        let len = self.header(hdr)?.0;
        let at = self
            .builder
            .build_int_mul(len, i64_t.const_int(step, false), "")
            .map_err(|_| self.refuse("mul failed".into()))?;
        let slot = self.byte_at(items, at)?;
        self.unaligned(
            self.builder.build_store(slot, self.got(*arg)?),
        )?;
        let more = self
            .builder
            .build_int_add(len, i64_t.const_int(1, false), "")
            .map_err(|_| self.refuse("add failed".into()))?;
        self.store_at(hdr, 0, more.into())?;
        Ok(i64_t.const_zero().into())
    }

    fn list_index(
        &self,
        base: lang_graph::Reg,
        index: lang_graph::Reg,
        kind: Kind,
        dest: lang_graph::Reg,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let hdr = self.got(base)?.into_pointer_value();
        let len = self.list_len(base)?;
        let idx_v = self.whole(index)?;
        let signed = self.is_signed(index);
        let idx = self.widen(idx_v, self.context.i64_type(), signed)?;
        let bad = self
            .builder
            .build_int_compare(IntPredicate::UGE, idx, len, "")
            .map_err(|_| self.refuse("bounds check failed".into()))?;
        self.guard_with_details(
            bad,
            Reason::IndexOutOfBounds,
            Some(idx),
            Some(len),
        )?;
        let i8_t = self.context.i8_type();
        let i64_t = self.context.i64_type();
        let ptr_t = self.context.ptr_type(AddressSpace::default());
        let items_slot = unsafe {
            self.builder
                .build_gep(
                    i8_t,
                    hdr,
                    &[i64_t.const_int(16, false)],
                    "",
                )
                .map_err(|_| self.refuse("gep items failed".into()))?
        };
        let items = self
            .builder
            .build_load(ptr_t, items_slot, "")
            .map_err(|_| self.refuse("load items failed".into()))?
            .into_pointer_value();
        let elem_k = self.elem_kind(base)?;
        let elem_b = self.elem_bytes(base)?;
        let offset = self
            .builder
            .build_int_mul(idx, i64_t.const_int(elem_b, false), "")
            .map_err(|_| self.refuse("offset calc failed".into()))?;
        let slot = unsafe {
            self.builder
                .build_gep(i8_t, items, &[offset], "")
                .map_err(|_| self.refuse("gep slot failed".into()))?
        };
        let elem = self.element(base, slot, elem_k, kind, dest)?;
        let by_address = self.handle_ref(dest)
            || (kind != elem_k && kind == Kind::Handle);
        if !by_address
            && self.is_temporary(base)
            && !self.lies_in_name(base)
        {
            if !self.body.given.contains(&dest.0) {
                let (elem_t, _) =
                    elem_shape(self.context, elem_k, self.body.shapes);
                let zero = elem_t.const_zero();
                self.unaligned(self.builder.build_store(slot, zero))?;
            }
            let held = self
                .body
                .held_places
                .get(&base.0)
                .cloned()
                .unwrap_or(Held::Flat);
            self.drop_held_value(self.got(base)?, &held)?;
        }
        Ok(elem)
    }

    fn element(
        &self,
        from: lang_graph::Reg,
        slot: PointerValue<'c>,
        stored: Kind,
        kind: Kind,
        dest: lang_graph::Reg,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        if self.handle_ref(dest)
            || (kind != stored && kind == Kind::Handle)
        {
            return Ok(slot.into());
        }
        let (elem_t, _) =
            elem_shape(self.context, stored, self.body.shapes);
        let loaded = self
            .builder
            .build_load(elem_t, slot, "")
            .map_err(|_| self.refuse("load elem failed".into()))?;
        if let Some(i) = loaded.as_instruction_value() {
            let _ = i.set_alignment(1);
        }
        let owned = match self.body.held_places.get(&from.0) {
            Some(Held::List(_, item)) => **item != Held::Flat,
            Some(Held::Map(_, _, _, v)) => **v != Held::Flat,
            _ => false,
        };
        if owned && self.body.given.contains(&dest.0) {
            self.unaligned(
                self.builder.build_store(slot, elem_t.const_zero()),
            )?;
        }
        Ok(loaded)
    }

    fn elem_kind(
        &self,
        list: lang_graph::Reg,
    ) -> Result<Kind, Ungenerated> {
        self.body.list_types.get(&list.0).copied().ok_or_else(|| {
            self.unsupported("list of unknown items".into())
        })
    }

    fn elem_bytes(
        &self,
        list: lang_graph::Reg,
    ) -> Result<u64, Ungenerated> {
        let kind = self.elem_kind(list)?;
        Ok(u64::from(crate::kind_size(kind, self.body.shapes)))
    }

    fn copy_held(
        &self,
        val: BasicValueEnum<'c>,
        held: &Held,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        match held {
            Held::Flat => Ok(val),
            Held::Text => {
                let copy_fn =
                    copy_text_symbol(self.context, self.module);
                let call = self
                    .builder
                    .build_call(copy_fn, &[val.into()], "")
                    .map_err(|_| {
                        self.refuse("copy text failed".into())
                    })?;
                let inkwell::values::ValueKind::Basic(c) =
                    call.try_as_basic_value()
                else {
                    return Err(
                        self.refuse("copy returned void".into())
                    );
                };
                Ok(c)
            }
            Held::Maybe(inner) if **inner == Held::Text => {
                let b = &self.builder;
                let fit = |why: &str| self.refuse(why.into());
                let slot = self.temp_slot(val.get_type())?;
                self.unaligned(b.build_store(slot, val))?;
                let flag = b
                    .build_load(self.context.bool_type(), slot, "")
                    .map_err(|_| fit("load flag failed"))?
                    .into_int_value();
                let func = self.function()?;
                let ctx = self.context;
                let there = ctx.append_basic_block(func, "there");
                let done = ctx.append_basic_block(func, "done");
                b.build_conditional_branch(flag, there, done)
                    .map_err(|_| fit("branch failed"))?;
                b.position_at_end(there);
                let ptr_t = ctx.ptr_type(AddressSpace::default());
                let text = self.load_at(slot, 1, ptr_t.into())?;
                let copy = self.copy_held(text, inner)?;
                self.store_at(slot, 1, copy)?;
                b.build_unconditional_branch(done)
                    .map_err(|_| fit("branch failed"))?;
                b.position_at_end(done);
                b.build_load(val.get_type(), slot, "")
                    .map_err(|_| fit("load failed"))
            }
            _ => Err(self.refuse("deep copy past the checker".into())),
        }
    }

    fn list_copy(
        &self,
        base: lang_graph::Reg,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let step = self.elem_bytes(base)?;
        let copy_fn = copy_list_symbol(self.context, self.module)
            .ok_or_else(|| {
                self.refuse("list copy did not fit".into())
            })?;
        let src = self.got(base)?;
        let step = self.context.i64_type().const_int(step, false);
        let call_res = self
            .builder
            .build_call(copy_fn, &[src.into(), step.into()], "")
            .map_err(|_| self.refuse("copy call failed".into()))?;
        let inkwell::values::ValueKind::Basic(got_v) =
            call_res.try_as_basic_value()
        else {
            return Err(self.refuse("copy returned void".into()));
        };
        Ok(got_v)
    }

    fn list_collect(
        &self,
        base: lang_graph::Reg,
        name: &str,
        kind: Kind,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let fit = |_| self.refuse("collect did not fit".into());
        let shapes = self.body.shapes;
        let Kind::Maybe(inner) = self.elem_kind(base)? else {
            return Err(self.refuse("collect without `~`".into()));
        };
        let held = self.body.held_places.get(&base.0);
        if let Some(Held::List(_, item)) = held {
            if **item != Held::Flat {
                let says = "collecting values with memory of their \
                            own is not generated yet";
                return Err(self.unsupported(says.into()));
            }
        }
        let i64_t = self.context.i64_type();
        let bool_t = self.context.bool_type();
        let value_k = inner.to_kind();
        let size = |k| u64::from(crate::kind_size(k, shapes));
        let from = i64_t.const_int(size(Kind::Maybe(inner)), false);
        let to = i64_t.const_int(size(value_k), false);
        let ty = shape_of(self.context, value_k, shapes)
            .ok_or_else(|| self.refuse("value type failed".into()))?;
        let b = &self.builder;
        let hdr = self.got(base)?.into_pointer_value();
        let (len, items) = self.header(hdr)?;
        let bytes = b.build_int_mul(len, to, "").map_err(fit)?;
        let kept = self.alloc(bytes)?;
        let count = self.temp_slot(i64_t.into())?;
        b.build_store(count, i64_t.const_zero()).map_err(fit)?;
        let cause = self.temp_slot(i64_t.into())?;
        let func = self.function()?;
        let missing = self.context.append_basic_block(func, "missing");
        let all = name == "all";
        self.each_index(len, &|i| {
            let off = b.build_int_mul(i, from, "").map_err(fit)?;
            let at = self.byte_at(items, off)?;
            let flag = self.load_at(at, 0, bool_t.into())?;
            let there = self.context.append_basic_block(func, "there");
            let gap = self.context.append_basic_block(func, "gap");
            let next = self.context.append_basic_block(func, "next");
            let flag = flag.into_int_value();
            b.build_conditional_branch(flag, there, gap)
                .map_err(fit)?;
            b.position_at_end(there);
            let value = self.load_at(at, 1, ty)?;
            let n = b.build_load(i64_t, count, "").map_err(fit)?;
            let n = n.into_int_value();
            let off = b.build_int_mul(n, to, "").map_err(fit)?;
            let place = self.byte_at(kept, off)?;
            self.unaligned(b.build_store(place, value))?;
            let more = b
                .build_int_add(n, i64_t.const_int(1, false), "")
                .map_err(fit)?;
            b.build_store(count, more).map_err(fit)?;
            b.build_unconditional_branch(next).map_err(fit)?;
            b.position_at_end(gap);
            if all {
                let why = self.load_at(at, 1, i64_t.into())?;
                b.build_store(cause, why).map_err(fit)?;
                b.build_unconditional_branch(missing).map_err(fit)?;
            } else {
                b.build_unconditional_branch(next).map_err(fit)?;
            }
            b.position_at_end(next);
            Ok(())
        })?;
        let n = b.build_load(i64_t, count, "").map_err(fit)?;
        let list = self.new_header(n.into_int_value(), len, kept)?;
        if !all {
            self.unreached(missing)?;
            return Ok(list.into());
        }
        let yes = bool_t.const_int(1, false);
        let list = Some(list.into());
        let made = self.optional_value(kind, yes, list, None)?;
        let answer = self.temp_slot(made.get_type())?;
        self.unaligned(b.build_store(answer, made))?;
        let done = self.context.append_basic_block(func, "collected");
        b.build_unconditional_branch(done).map_err(fit)?;
        b.position_at_end(missing);
        let free_fn = freeing_symbol(self.context, self.module);
        b.build_call(free_fn, &[kept.into()], "").map_err(fit)?;
        let why = b.build_load(i64_t, cause, "").map_err(fit)?;
        let none = bool_t.const_zero();
        let gone = self.optional_value(
            kind,
            none,
            None,
            Some(why.into_int_value()),
        )?;
        self.unaligned(b.build_store(answer, gone))?;
        b.build_unconditional_branch(done).map_err(fit)?;
        b.position_at_end(done);
        let got = b.build_load(made.get_type(), answer, "");
        let got = got.map_err(fit)?;
        Ok(got)
    }

    fn unreached(
        &self,
        bb: BasicBlock<'c>,
    ) -> Result<(), Ungenerated> {
        let back = self.here()?;
        self.builder.position_at_end(bb);
        self.builder
            .build_unreachable()
            .map_err(|_| self.refuse("no unreachable".into()))?;
        self.builder.position_at_end(back);
        Ok(())
    }
}

impl<'a, 'c> Writing<'a, 'c> {
    fn same_length(
        &self,
        at: lang_graph::Reg,
        at_i64: IntValue<'c>,
        len: IntValue<'c>,
    ) -> Result<(), Ungenerated> {
        let Some(lang_graph::Op::Load { binding, .. }) =
            self.defining(at)
        else {
            let why = "walk position is not a name";
            return Err(self.refuse(why.into()));
        };
        let slot = *self.walks.get(&binding.0).ok_or_else(|| {
            self.refuse("no slot for the walk length".into())
        })?;
        let b = &self.builder;
        let i64_t = self.context.i64_type();
        let fit = |_| self.refuse("walk length did not fit".into());
        let first = b
            .build_int_compare(
                IntPredicate::EQ,
                at_i64,
                i64_t.const_zero(),
                "",
            )
            .map_err(fit)?;
        let kept = b.build_load(i64_t, slot, "").map_err(fit)?;
        let long = b
            .build_select(first, len, kept.into_int_value(), "")
            .map_err(fit)?
            .into_int_value();
        b.build_store(slot, long).map_err(fit)?;
        let changed = b
            .build_int_compare(IntPredicate::NE, len, long, "")
            .map_err(fit)?;
        self.guard(changed, Reason::CollectionModifiedDuringIteration)
    }

    fn walk_more(
        &self,
        source: lang_graph::Reg,
        at: lang_graph::Reg,
    ) -> Result<IntValue<'c>, Ungenerated> {
        let source_k = self.body.places.get(&source.0).copied();
        let at_v = self.whole(at)?;
        let at_i64 = self.widen(at_v, self.context.i64_type(), true)?;
        if source_k == Some(Kind::Handle) {
            let len = self.list_len(source)?;
            self.same_length(at, at_i64, len)?;
            self.builder
                .build_int_compare(IntPredicate::ULT, at_i64, len, "")
                .map_err(|_| self.refuse("compare failed".into()))
        } else if source_k == Some(Kind::Range) {
            let signed = !matches!(
                self.body.list_types.get(&source.0),
                Some(Kind::Int { signed: false, .. })
            );
            let (through_cmp, before_cmp) = if signed {
                (IntPredicate::SLE, IntPredicate::SLT)
            } else {
                (IntPredicate::ULE, IntPredicate::ULT)
            };
            let rng = self.got(source)?.into_struct_value();
            let start = self
                .builder
                .build_extract_value(rng, 0, "")
                .map_err(|_| {
                    self.refuse("extract start failed".into())
                })?
                .into_int_value();
            let end = self
                .builder
                .build_extract_value(rng, 1, "")
                .map_err(|_| self.refuse("extract end failed".into()))?
                .into_int_value();
            let through = self
                .builder
                .build_extract_value(rng, 2, "")
                .map_err(|_| {
                    self.refuse("extract through failed".into())
                })?
                .into_int_value();
            let cur = self
                .builder
                .build_int_add(start, at_i64, "")
                .map_err(|_| self.refuse("add failed".into()))?;
            let cond_through = self
                .builder
                .build_int_compare(through_cmp, cur, end, "")
                .map_err(|_| self.refuse("compare failed".into()))?;
            let cond_excl = self
                .builder
                .build_int_compare(before_cmp, cur, end, "")
                .map_err(|_| self.refuse("compare failed".into()))?;
            self.builder
                .build_select(through, cond_through, cond_excl, "")
                .map(|v| v.into_int_value())
                .map_err(|_| self.refuse("select failed".into()))
        } else {
            Err(self.unsupported(
                "walk on this type is not generated".into(),
            ))
        }
    }

    fn walk_next(
        &self,
        source: lang_graph::Reg,
        at: lang_graph::Reg,
        kind: Kind,
        dest: lang_graph::Reg,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let source_k = self.body.places.get(&source.0).copied();
        let at_v = self.whole(at)?;
        let at_i64 = self.widen(at_v, self.context.i64_type(), true)?;
        if source_k == Some(Kind::Handle) {
            let hdr = self.got(source)?.into_pointer_value();
            let i8_t = self.context.i8_type();
            let i64_t = self.context.i64_type();
            let ptr_t = self.context.ptr_type(AddressSpace::default());
            let items_slot = unsafe {
                self.builder
                    .build_gep(
                        i8_t,
                        hdr,
                        &[i64_t.const_int(16, false)],
                        "",
                    )
                    .map_err(|_| {
                        self.refuse("gep items failed".into())
                    })?
            };
            let items = self
                .builder
                .build_load(ptr_t, items_slot, "")
                .map_err(|_| self.refuse("load items failed".into()))?
                .into_pointer_value();
            if let Some(&(k_k, v_k)) =
                self.body.map_types.get(&source.0)
            {
                let (_, k_b) =
                    elem_shape(self.context, k_k, self.body.shapes);
                let (_, v_b) =
                    elem_shape(self.context, v_k, self.body.shapes);
                let slot_b = k_b + v_b;
                let offset = self
                    .builder
                    .build_int_mul(
                        at_i64,
                        i64_t.const_int(slot_b, false),
                        "",
                    )
                    .map_err(|_| {
                        self.refuse("mul map failed".into())
                    })?;
                let slot = unsafe {
                    self.builder
                        .build_gep(i8_t, items, &[offset], "")
                        .map_err(|_| {
                            self.refuse("gep map slot failed".into())
                        })?
                };
                return self.element(source, slot, k_k, kind, dest);
            }
            let elem_k = self.elem_kind(source)?;
            let elem_b = self.elem_bytes(source)?;
            let offset = self
                .builder
                .build_int_mul(
                    at_i64,
                    i64_t.const_int(elem_b, false),
                    "",
                )
                .map_err(|_| self.refuse("mul failed".into()))?;
            let slot = unsafe {
                self.builder
                    .build_gep(i8_t, items, &[offset], "")
                    .map_err(|_| {
                        self.refuse("gep slot failed".into())
                    })?
            };
            self.element(source, slot, elem_k, kind, dest)
        } else if source_k == Some(Kind::Range) {
            let rng = self.got(source)?.into_struct_value();
            let start = self
                .builder
                .build_extract_value(rng, 0, "")
                .map_err(|_| {
                    self.refuse("extract start failed".into())
                })?
                .into_int_value();
            let wide = self
                .builder
                .build_int_add(start, at_i64, "")
                .map_err(|_| self.refuse("add failed".into()))?;
            let Some(narrow) =
                shape_of(self.context, kind, self.body.shapes)
            else {
                return Err(
                    self.refuse("walk item has no type".into())
                );
            };
            self.builder
                .build_int_truncate_or_bit_cast(
                    wide,
                    narrow.into_int_type(),
                    "",
                )
                .map(Into::into)
                .map_err(|_| self.refuse("narrow failed".into()))
        } else {
            Err(self.unsupported(
                "next on this type is not generated".into(),
            ))
        }
    }

    fn int_max(&self, bits: u32, signed: bool) -> i64 {
        if signed {
            match bits {
                8 => i8::MAX as i64,
                16 => i16::MAX as i64,
                32 => i32::MAX as i64,
                _ => i64::MAX,
            }
        } else {
            match bits {
                8 => u8::MAX as i64,
                16 => u16::MAX as i64,
                32 => u32::MAX as i64,
                _ => i64::MAX,
            }
        }
    }

    fn range_val(
        &self,
        start: lang_graph::Reg,
        end: Option<lang_graph::Reg>,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let (signed, bits) = match self.body.places.get(&start.0) {
            Some(Kind::Int { bits, signed }) => (*signed, *bits),
            _ => (true, 64),
        };
        let start_v = self.whole(start)?;
        let start_i64 =
            self.widen(start_v, self.context.i64_type(), signed)?;
        let (end_i64, through) = match end {
            Some(e) => {
                let end_v = self.whole(e)?;
                let e_i64 = self.widen(
                    end_v,
                    self.context.i64_type(),
                    signed,
                )?;
                (e_i64, self.context.bool_type().const_zero())
            }
            None => {
                let max = self.int_max(bits, signed);
                let max_val = self
                    .context
                    .i64_type()
                    .const_int(max as u64, false);
                let t = self.context.bool_type().const_int(1, false);
                (max_val, t)
            }
        };
        let range_t =
            shape_of(self.context, Kind::Range, self.body.shapes)
                .unwrap()
                .into_struct_type();
        let s0 = range_t.const_zero();
        let s1 = self
            .builder
            .build_insert_value(s0, start_i64, 0, "")
            .map_err(|_| self.refuse("insert start failed".into()))?;
        let s2 = self
            .builder
            .build_insert_value(s1, end_i64, 1, "")
            .map_err(|_| self.refuse("insert end failed".into()))?;
        let s3 = self
            .builder
            .build_insert_value(s2, through, 2, "")
            .map_err(|_| self.refuse("insert through failed".into()))?;
        Ok(s3.into_struct_value().into())
    }
}

impl<'a, 'c> Writing<'a, 'c> {
    fn cell_create(
        &self,
        dest: lang_graph::Reg,
        name: &str,
        args: &[lang_graph::Reg],
        kind: Kind,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let state = match self.module.get_function(name) {
            Some(_) => self.call(name, None, args)?,
            None => self.record_literal(dest, name, &[], Kind::Handle)?,
        };
        let made = matches!(state, BasicValueEnum::StructValue(_));
        let wrapped = matches!(kind, Kind::Maybe(_));
        if made && !wrapped {
            return Err(
                self.refuse("an absent state in a cell".into())
            );
        }
        if !made {
            let addr = self.open_cell(state)?;
            if !wrapped {
                return Ok(addr);
            }
            let yes = self.context.bool_type().const_int(1, false);
            return self
                .optional_value(kind, yes, Some(addr.into()), None);
        }
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let func = self.function()?;
        let slot = self.temp_slot(state.get_type())?;
        self.unaligned(b.build_store(slot, state))?;
        let flag = b
            .build_extract_value(state.into_struct_value(), 0, "")
            .map_err(|_| fit("flag did not fit"))?
            .into_int_value();
        let open = self.context.append_basic_block(func, "cell_open");
        let empty = self.context.append_basic_block(func, "cell_empty");
        let done = self.context.append_basic_block(func, "cell_done");
        b.build_conditional_branch(flag, open, empty)
            .map_err(|_| fit("branch failed"))?;
        b.position_at_end(open);
        let ptr_t = self.context.ptr_type(AddressSpace::default());
        let at = self.load_at(slot, 1, ptr_t.into())?;
        let addr = self.open_cell(at)?;
        let yes = self.context.bool_type().const_int(1, false);
        let present =
            self.optional_value(kind, yes, Some(addr.into()), None)?;
        let opened = self.here()?;
        b.build_unconditional_branch(done)
            .map_err(|_| fit("branch failed"))?;
        b.position_at_end(empty);
        let absent = b
            .build_load(state.get_type(), slot, "")
            .map_err(|_| fit("absence did not fit"))?;
        if let Some(i) = absent.as_instruction_value() {
            let _ = i.set_alignment(1);
        }
        let missing = self.here()?;
        b.build_unconditional_branch(done)
            .map_err(|_| fit("branch failed"))?;
        b.position_at_end(done);
        let shown = shape_of(self.context, kind, self.body.shapes)
            .ok_or_else(|| fit("optional kind did not fit"))?;
        let phi = b.build_phi(shown, "").map_err(|_| fit("phi failed"))?;
        phi.add_incoming(&[(&present, opened), (&absent, missing)]);
        Ok(phi.as_basic_value())
    }

    fn open_cell(
        &self,
        state: BasicValueEnum<'c>,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let i64_t = self.context.i64_type();
        let ptr_t = self.context.ptr_type(AddressSpace::default());
        let mailbox = self.alloc(i64_t.const_int(25, false))?;
        self.store_at(mailbox, 0, state)?;
        self.store_at(mailbox, 8, ptr_t.const_null().into())?;
        self.store_at(mailbox, 16, ptr_t.const_null().into())?;
        self.store_at(
            mailbox,
            24,
            self.context.i8_type().const_zero().into(),
        )?;
        let target = cell_open_symbol(self.context, self.module);
        let call = self
            .builder
            .build_call(target, &[mailbox.into()], "")
            .map_err(|_| self.refuse("cell open failed".into()))?;
        match call.try_as_basic_value() {
            inkwell::values::ValueKind::Basic(v) => Ok(v),
            _ => Err(self.refuse("cell open returned void".into())),
        }
    }

    fn cell_drain(
        &self,
        cell: lang_graph::Reg,
        explicit: bool,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let (addr, present) = match self.body.places.get(&cell.0) {
            Some(Kind::Maybe(_)) => (
                self.held(
                    cell,
                    Kind::Int {
                        bits: 64,
                        signed: false,
                    },
                )?,
                Some(self.part(cell, 0)?.into_int_value()),
            ),
            _ => (self.got(cell)?, None),
        };
        let mailbox = self.cell_slot(addr, "lang_cell_get")?;
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let func = self.function()?;
        let live = self.context.append_basic_block(func, "cell_state");
        let after = self.context.append_basic_block(func, "cell_closed");
        let closed = b
            .build_is_null(mailbox, "")
            .map_err(|_| fit("null test failed"))?;
        if explicit {
            self.guard(closed, Reason::CellStopped)?;
        }
        match present {
            Some(present) => {
                let open_slot =
                    b.build_not(closed, "").map_err(|_| fit("not failed"))?;
                let live_here = b
                    .build_and(present, open_slot, "")
                    .map_err(|_| fit("and failed"))?;
                b.build_conditional_branch(live_here, live, after)
                    .map_err(|_| fit("branch failed"))?;
            }
            None => {
                b.build_conditional_branch(closed, after, live)
                    .map_err(|_| fit("branch failed"))?;
            }
        }
        b.position_at_end(live);
        if explicit {
            self.guard(self.cell_busy(mailbox)?, Reason::CellBusy)?;
        }
        self.work_mailbox(mailbox)?;
        self.cell_slot(addr, "lang_cell_close")?;
        let ptr_t = self.context.ptr_type(AddressSpace::default());
        let state = self.load_at(mailbox, 0, ptr_t.into())?;
        let shape = self
            .body
            .cell_states
            .get(&cell.0)
            .and_then(|id| self.body.shapes.get(*id as usize))
            .ok_or_else(|| {
                self.refuse("cell state has no layout".into())
            })?;
        self.drop_call(state, &shape.held)?;
        let free = freeing_symbol(self.context, self.module);
        b.build_call(free, &[mailbox.into()], "")
            .map_err(|_| fit("cell mailbox free failed"))?;
        b.build_unconditional_branch(after)
            .map_err(|_| fit("branch failed"))?;
        b.position_at_end(after);
        Ok(self.context.i64_type().const_zero().into())
    }

    fn record_literal(
        &self,
        dest: lang_graph::Reg,
        name: &str,
        fields: &[(String, lang_graph::Reg)],
        kind: Kind,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        if kind == Kind::Handle {
            let shape_id = self
                .body
                .handle_shapes
                .get(&dest.0)
                .copied()
                .or_else(|| {
                    self.body
                        .shapes
                        .iter()
                        .position(|s| s.name == name)
                        .map(|i| i as u32)
                })
                .ok_or_else(|| {
                    self.refuse(format!("no shape for entity {name}"))
                })?;
            let shape = self
                .body
                .shapes
                .get(shape_id as usize)
                .ok_or_else(|| self.refuse("unknown shape".into()))?;
            let raw_ptr = self.zeroed(shape_id)?;
            let struct_ty = shape_of(
                self.context,
                Kind::Record(shape_id),
                self.body.shapes,
            )
            .ok_or_else(|| self.refuse("struct ty failed".into()))?
            .into_struct_type();
            for (f_name, reg) in fields {
                let idx = shape.field_index(f_name).ok_or_else(|| {
                    self.refuse(format!("no such field {f_name}"))
                })? as u32;
                let f_ptr = self
                    .builder
                    .build_struct_gep(struct_ty, raw_ptr, idx, "")
                    .map_err(|_| {
                        self.refuse("struct gep failed".into())
                    })?;
                let elem = self.got(*reg)?;
                self.builder
                    .build_store(f_ptr, elem)
                    .map_err(|_| {
                        self.refuse("store field failed".into())
                    })?;
            }
            let none = Vec::new();
            let said =
                self.body.defaults.get(&dest.0).unwrap_or(&none);
            self.lay_defaults(raw_ptr, shape_id, said)?;
            return Ok(raw_ptr.into());
        }
        let Kind::Record(id) = kind else {
            return Err(self.unsupported(
                "record literal of non-record".into(),
            ));
        };
        let shape = self.body.shapes.get(id as usize).ok_or_else(|| {
            self.refuse("unknown shape".into())
        })?;
        let struct_ty =
            shape_of(self.context, kind, self.body.shapes)
                .ok_or_else(|| {
                    self.refuse("unknown struct type".into())
                })?
                .into_struct_type();
        let mut val = struct_ty.get_undef();
        for (name, reg) in fields {
            let idx = shape.field_index(name).ok_or_else(|| {
                self.refuse(format!("no such field {name}"))
            })? as u32;
            let mut elem = self.got(*reg)?;
            if shape.boxed.get(idx as usize) == Some(&true) {
                elem = self.boxed(*reg, elem)?.into();
            }
            val = self
                .builder
                .build_insert_value(val, elem, idx, "")
                .map_err(|_| {
                    self.refuse("insert value failed".into())
                })?
                .into_struct_value();
        }
        for (idx, lit) in
            self.body.defaults.get(&dest.0).into_iter().flatten()
        {
            let elem = self.default_value(shape, *idx, lit)?;
            val = self
                .builder
                .build_insert_value(val, elem, *idx, "")
                .map_err(|_| {
                    self.refuse("insert value failed".into())
                })?
                .into_struct_value();
        }
        Ok(val.into())
    }

    fn zeroed(
        &self,
        shape_id: u32,
    ) -> Result<PointerValue<'c>, Ungenerated> {
        let size =
            crate::kind_size(Kind::Record(shape_id), self.body.shapes)
                .max(8);
        let i64_t = self.context.i64_type();
        let block =
            self.alloc(i64_t.const_int(u64::from(size), false))?;
        let zero =
            self.context.i8_type().array_type(size).const_zero();
        self.unaligned(self.builder.build_store(block, zero))?;
        Ok(block)
    }

    fn lay_defaults(
        &self,
        block: PointerValue<'c>,
        shape_id: u32,
        said: &[(u32, crate::ConstLit)],
    ) -> Result<(), Ungenerated> {
        let shape = self
            .body
            .shapes
            .get(shape_id as usize)
            .ok_or_else(|| self.refuse("unknown shape".into()))?;
        let struct_ty = shape_of(
            self.context,
            Kind::Record(shape_id),
            self.body.shapes,
        )
        .ok_or_else(|| self.refuse("struct ty failed".into()))?
        .into_struct_type();
        for (idx, lit) in said {
            let f_ptr = self
                .builder
                .build_struct_gep(struct_ty, block, *idx, "")
                .map_err(|_| {
                    self.refuse("struct gep failed".into())
                })?;
            let elem = self.default_value(shape, *idx, lit)?;
            self.unaligned(self.builder.build_store(f_ptr, elem))?;
        }
        Ok(())
    }

    fn default_value(
        &self,
        shape: &crate::Shape,
        idx: u32,
        lit: &crate::ConstLit,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let at = idx as usize;
        if shape.boxed.get(at) != Some(&true) {
            return self.const_val(lit, shape.fields[at]);
        }
        let kind =
            shape.forms.get(at).and_then(Form::kind).ok_or_else(|| {
                self.refuse("heap field has no kind".into())
            })?;
        let value = self.const_val(lit, kind)?;
        Ok(self.boxed_as(kind, value)?.into())
    }

    fn variant_field_at(
        &self,
        (base, name, dest): (lang_graph::Reg, &str, lang_graph::Reg),
        shape: &crate::Shape,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let (case, idx) = shape.variant_field(name).ok_or_else(|| {
            self.refuse(format!("no such variant field {name}"))
        })?;
        let mut off = u64::from(crate::tag_bytes(shape));
        for kind in &case.fields[..idx] {
            let size = crate::kind_size(*kind, self.body.shapes);
            off += u64::from(size);
        }
        let base_ptr = self.got(base)?.into_pointer_value();
        let off = self.context.i64_type().const_int(off, false);
        let at = self.byte_at(base_ptr, off)?;
        let field = case.fields[idx];
        let wants_place = self.body.pointee_kinds.contains_key(&dest.0)
            || (self.body.places.get(&dest.0) == Some(&Kind::Handle)
                && field != Kind::Handle);
        if wants_place {
            if case.boxed[idx] {
                return Err(self.unsupported(
                    "address of a boxed field".into(),
                ));
            }
            return Ok(at.into());
        }
        let ty = shape_of(self.context, field, self.body.shapes)
            .ok_or_else(|| self.refuse("field ty failed".into()))?;
        self.load_at(at, 0, ty)
    }

    fn record_field(
        &self,
        base: lang_graph::Reg,
        name: &str,
        dest: lang_graph::Reg,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let base_k = self
            .body
            .places
            .get(&base.0)
            .copied()
            .ok_or_else(|| {
                self.refuse("base place has no kind".into())
            })?;
        match base_k {
            Kind::View if name == "len" => {
                let view = self.got(base)?;
                Ok(self.view_parts(view)?.1.into())
            }
            Kind::Record(id) => {
                let shape =
                    self.body.shapes.get(id as usize).ok_or_else(|| {
                        self.refuse("unknown shape".into())
                    })?;
                let idx = shape.field_index(name).ok_or_else(|| {
                    self.refuse(format!("no such field {name}"))
                })? as u32;
                let base_val = self.got(base)?.into_struct_value();
                let got = self
                    .builder
                    .build_extract_value(base_val, idx, "")
                    .map_err(|_| {
                        self.refuse("extract field failed".into())
                    })?;
                let taken = self.taken(base, dest, 0, idx as usize);
                let temp = self.is_temporary(base)
                    && !self.lies_in_name(base);
                if temp {
                    if let Held::Record(_, fields) = &shape.held {
                        for (i, held) in fields.iter().enumerate() {
                            if i == idx as usize {
                                continue;
                            }
                            if *held == Held::Flat {
                                continue;
                            }
                            let other = self
                                .builder
                                .build_extract_value(
                                    base_val,
                                    i as u32,
                                    "",
                                )
                                .map_err(|_| {
                                    self.refuse(
                                        "extract field failed".into(),
                                    )
                                })?;
                            self.drop_held_value(other, held)?;
                        }
                    }
                } else if taken {
                    let slot =
                        self.part_address(base)?.ok_or_else(|| {
                            self.unsupported(
                                "taking a part of a part".into(),
                            )
                        })?;
                    let shown = shape_of(
                        self.context,
                        base_k,
                        self.body.shapes,
                    )
                    .ok_or_else(|| {
                        self.refuse("no record type".into())
                    })?
                    .into_struct_type();
                    let f_ptr = self
                        .builder
                        .build_struct_gep(shown, slot, idx, "")
                        .map_err(|_| {
                            self.refuse("gep failed".into())
                        })?;
                    self.unaligned(self.builder.build_store(
                        f_ptr,
                        got.get_type().const_zero(),
                    ))?;
                }
                if shape.boxed.get(idx as usize) == Some(&true) {
                    return self.unbox(got, dest, taken);
                }
                Ok(got)
            }
            Kind::Handle => {
                let shape_id = self
                    .body
                    .handle_shapes
                    .get(&base.0)
                    .copied()
                    .ok_or_else(|| {
                        self.refuse("handle has no shape".into())
                    })?;
                let shape = self
                    .body
                    .shapes
                    .get(shape_id as usize)
                    .ok_or_else(|| {
                        self.refuse("unknown shape".into())
                    })?;
                if !shape.variants.is_empty() {
                    let at = (base, name, dest);
                    return self.variant_field_at(at, shape);
                }
                let idx = shape.field_index(name).ok_or_else(|| {
                    self.refuse(format!("no such field {name}"))
                })? as u32;
                let struct_ty = shape_of(
                    self.context,
                    Kind::Record(shape_id),
                    self.body.shapes,
                )
                .ok_or_else(|| self.refuse("struct ty failed".into()))?
                .into_struct_type();
                let f_k = shape.fields[idx as usize];
                let f_llvm_ty = shape_of(
                    self.context,
                    f_k,
                    self.body.shapes,
                )
                .ok_or_else(|| self.refuse("field ty failed".into()))?;
                let base_ptr = self.got(base)?.into_pointer_value();
                let f_ptr = self
                    .builder
                    .build_struct_gep(struct_ty, base_ptr, idx, "")
                    .map_err(|_| {
                        self.refuse("struct gep failed".into())
                    })?;
                if self.body.pointee_kinds.contains_key(&dest.0) {
                    if shape.boxed.get(idx as usize) == Some(&true) {
                        return Err(self.unsupported(
                            "address of a boxed field".into(),
                        ));
                    }
                    return Ok(f_ptr.into());
                }
                let loaded = self
                    .builder
                    .build_load(f_llvm_ty, f_ptr, "")
                    .map_err(|_| {
                        self.refuse("load field failed".into())
                    })?;
                let temp = self.is_temporary(base)
                    && !self.lies_in_name(base);
                let taken =
                    temp || self.taken(base, dest, 0, idx as usize);
                if taken {
                    self.unaligned(
                        self.builder.build_store(
                            f_ptr,
                            f_llvm_ty.const_zero(),
                        ),
                    )?;
                }
                let got = match shape.boxed.get(idx as usize) {
                    Some(true) => self.unbox(loaded, dest, taken)?,
                    _ => loaded,
                };
                if temp {
                    let held = self
                        .body
                        .held_places
                        .get(&base.0)
                        .cloned()
                        .unwrap_or(Held::Flat);
                    self.drop_held_value(base_ptr.into(), &held)?;
                }
                Ok(got)
            }
            Kind::Variant(id) => {
                let shape =
                    self.body.shapes.get(id as usize).ok_or_else(|| {
                        self.refuse("unknown shape".into())
                    })?;
                let (v_case, f_idx) =
                    shape.variant_field(name).ok_or_else(|| {
                        self.refuse(format!(
                            "no such variant field {name}"
                        ))
                    })?;
                let f_kind = v_case.fields[f_idx];
                let f_llvm_ty =
                    shape_of(self.context, f_kind, self.body.shapes)
                        .ok_or_else(|| {
                        self.refuse("field type did not fit".into())
                    })?;
                let mut offset = 0u64;
                for i in 0..f_idx {
                    offset += crate::kind_size(
                        v_case.fields[i],
                        self.body.shapes,
                    ) as u64;
                }
                let shown =
                    shape_of(self.context, base_k, self.body.shapes)
                        .ok_or_else(|| {
                            self.refuse(
                                "variant type did not fit".into(),
                            )
                        })?
                        .into_struct_type();
                self.unaligned(
                    self.builder
                        .build_store(self.scratch, self.got(base)?),
                )?;
                let payload_ptr = self
                    .builder
                    .build_struct_gep(
                        shown,
                        self.scratch,
                        crate::payload_field(shape),
                        "",
                    )
                    .map_err(|_| {
                        self.refuse("payload gep failed".into())
                    })?;
                let f_ptr = unsafe {
                    self.builder.build_gep(
                        self.context.i8_type(),
                        payload_ptr,
                        &[self
                            .context
                            .i64_type()
                            .const_int(offset, false)],
                        "",
                    )
                }
                .map_err(|_| self.refuse("field gep failed".into()))?;
                let loaded = self
                    .builder
                    .build_load(f_llvm_ty, f_ptr, "")
                    .map_err(|_| {
                        self.refuse("load field failed".into())
                    })?;
                if let Some(i) = loaded.as_instruction_value() {
                    let _ = i.set_alignment(1);
                }
                let case = shape
                    .variants
                    .iter()
                    .position(|v| std::ptr::eq(v, v_case))
                    .unwrap_or(0);
                let taken = self.taken(base, dest, case, f_idx);
                if taken {
                    let slot =
                        self.part_address(base)?.ok_or_else(|| {
                            self.unsupported(
                                "taking a part of a part".into(),
                            )
                        })?;
                    let skip = u64::from(crate::tag_bytes(shape));
                    let at = unsafe {
                        self.builder.build_gep(
                            self.context.i8_type(),
                            slot,
                            &[self
                                .context
                                .i64_type()
                                .const_int(skip + offset, false)],
                            "",
                        )
                    }
                    .map_err(|_| {
                        self.refuse("field gep failed".into())
                    })?;
                    self.unaligned(
                        self.builder
                            .build_store(at, f_llvm_ty.const_zero()),
                    )?;
                }
                if v_case.boxed[f_idx] {
                    return self.unbox(loaded, dest, taken);
                }
                Ok(loaded)
            }
            _ => Err(self.unsupported("field of non-record".into())),
        }
    }

    fn taken(
        &self,
        base: lang_graph::Reg,
        dest: lang_graph::Reg,
        case: usize,
        idx: usize,
    ) -> bool {
        if !self.body.given.contains(&dest.0) {
            return false;
        }
        let field = match self.body.held_places.get(&base.0) {
            Some(
                Held::Record(_, fields) | Held::Object(_, fields),
            ) => fields.get(idx),
            Some(Held::Variant(_, cases)) => {
                cases.get(case).and_then(|c| c.get(idx))
            }
            _ => None,
        };
        field.is_some_and(|h| *h != Held::Flat)
    }

    fn write_through(
        &self,
        ptr_reg: lang_graph::Reg,
        path: &[lang_graph::Part],
        value: lang_graph::Reg,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let mut addr = self.got(ptr_reg)?.into_pointer_value();
        let mut cur_kind = self
            .body
            .pointee_kinds
            .get(&ptr_reg.0)
            .copied()
            .ok_or_else(|| {
                self.refuse("pointer has no target kind".into())
            })?;
        let mut cur_shape =
            self.body.handle_shapes.get(&ptr_reg.0).copied();
        let mut cur_held = self
            .body
            .behind
            .get(&ptr_reg.0)
            .cloned()
            .unwrap_or(Held::Flat);
        let mut cur_elem =
            self.body.list_types.get(&ptr_reg.0).copied();
        let ptr_t = self.context.ptr_type(AddressSpace::default());
        let i8_t = self.context.i8_type();
        let i64_t = self.context.i64_type();
        let mut in_heap = false;
        for (step_idx, step) in path.iter().enumerate() {
            in_heap = false;
            match step {
                lang_graph::Part::Field(name) => {
                    let (shape_id, base_ptr) = match cur_kind {
                        Kind::Record(id) => (id, addr),
                        Kind::Handle => {
                            let id = cur_shape.ok_or_else(|| {
                                self.refuse(
                                    "handle has no shape".into(),
                                )
                            })?;
                            let ent = self
                                .load_at(addr, 0, ptr_t.into())?
                                .into_pointer_value();
                            (id, ent)
                        }
                        _ => {
                            return Err(self.refuse(
                                "field write on non-record".into(),
                            ));
                        }
                    };
                    let shape = self
                        .body
                        .shapes
                        .get(shape_id as usize)
                        .ok_or_else(|| {
                            self.refuse("unknown shape".into())
                        })?;
                    let idx = shape.field_index(name).ok_or_else(|| {
                        self.refuse(format!("no such field {name}"))
                    })?;
                    let struct_ty = shape_of(
                        self.context,
                        Kind::Record(shape_id),
                        self.body.shapes,
                    )
                    .ok_or_else(|| {
                        self.refuse("struct ty failed".into())
                    })?
                    .into_struct_type();
                    addr = self
                        .builder
                        .build_struct_gep(
                            struct_ty,
                            base_ptr,
                            idx as u32,
                            "",
                        )
                        .map_err(|_| {
                            self.refuse("struct gep failed".into())
                        })?;
                    cur_kind = shape.fields[idx];
                    in_heap = shape.boxed.get(idx) == Some(&true);
                    cur_held = shape
                        .held
                        .field(idx)
                        .unwrap_or(Held::Flat);
                    cur_shape = match cur_kind {
                        Kind::Record(i) => Some(i),
                        _ => match &cur_held {
                            Held::Object(i, _) | Held::Again(i) => {
                                Some(*i)
                            }
                            _ => None,
                        },
                    };
                    cur_elem = match shape.forms.get(idx) {
                        Some(Form::List(item)) => item.kind(),
                        _ => None,
                    };
                }
                lang_graph::Part::Index(idx_reg) => {
                    let elem_k = cur_elem
                        .or_else(|| {
                            (step_idx + 1 == path.len())
                                .then(|| {
                                    self.body
                                        .places
                                        .get(&value.0)
                                        .copied()
                                })
                                .flatten()
                        })
                        .ok_or_else(|| {
                            self.refuse(
                                "list has no element kind".into(),
                            )
                        })?;
                    let hdr = self
                        .load_at(addr, 0, ptr_t.into())?
                        .into_pointer_value();
                    let (len, items) = self.header(hdr)?;
                    let idx_v = self.whole(*idx_reg)?;
                    let idx =
                        self.widen(idx_v, i64_t, self.is_signed(*idx_reg))?;
                    let bad = self
                        .builder
                        .build_int_compare(
                            IntPredicate::UGE,
                            idx,
                            len,
                            "",
                        )
                        .map_err(|_| {
                            self.refuse("bounds check failed".into())
                        })?;
                    self.guard_with_details(
                        bad,
                        Reason::IndexOutOfBounds,
                        Some(idx),
                        Some(len),
                    )?;
                    let elem_b = u64::from(crate::kind_size(
                        elem_k,
                        self.body.shapes,
                    ));
                    let offset = self
                        .builder
                        .build_int_mul(
                            idx,
                            i64_t.const_int(elem_b, false),
                            "",
                        )
                        .map_err(|_| {
                            self.refuse("offset calc failed".into())
                        })?;
                    addr = unsafe {
                        self.builder
                            .build_gep(i8_t, items, &[offset], "")
                            .map_err(|_| {
                                self.refuse("gep slot failed".into())
                            })?
                    };
                    cur_kind = elem_k;
                    cur_held = match cur_held {
                        Held::List(_, item) => *item,
                        _ => Held::Flat,
                    };
                    cur_shape = match cur_kind {
                        Kind::Record(i) => Some(i),
                        _ => match &cur_held {
                            Held::Object(i, _) | Held::Again(i) => {
                                Some(*i)
                            }
                            _ => None,
                        },
                    };
                    cur_elem = match &cur_held {
                        Held::List(item, _) => Some(*item),
                        _ => None,
                    };
                }
            }
        }
        self.replace_at(addr, &cur_held, in_heap, value)?;
        Ok(i8_t.const_zero().into())
    }

    fn replace_at(
        &self,
        addr: PointerValue<'c>,
        held: &Held,
        in_heap: bool,
        value: lang_graph::Reg,
    ) -> Result<(), Ungenerated> {
        self.drop_at(addr, held)?;
        let mut new = self.got(value)?;
        if in_heap {
            new = self.boxed(value, new)?.into();
        }
        self.unaligned(self.builder.build_store(addr, new))
    }

    fn replace(
        &self,
        base: lang_graph::Reg,
        path: &[lang_graph::Part],
        value: lang_graph::Reg,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        match path {
            [lang_graph::Part::Index(idx_reg)] => {
                let hdr = self.got(base)?.into_pointer_value();
                let len = self.list_len(base)?;
                let idx_v = self.whole(*idx_reg)?;
                let signed = self.is_signed(*idx_reg);
                let idx =
                    self.widen(idx_v, self.context.i64_type(), signed)?;
                let bad = self
                    .builder
                    .build_int_compare(IntPredicate::UGE, idx, len, "")
                    .map_err(|_| {
                        self.refuse("bounds check failed".into())
                    })?;
                self.guard_with_details(
                    bad,
                    Reason::IndexOutOfBounds,
                    Some(idx),
                    Some(len),
                )?;
                let elem_b = self.elem_bytes(base)?;
                let i8_t = self.context.i8_type();
                let i64_t = self.context.i64_type();
                let ptr_t =
                    self.context.ptr_type(AddressSpace::default());
                let items_slot = unsafe {
                    self.builder
                        .build_gep(
                            i8_t,
                            hdr,
                            &[i64_t.const_int(16, false)],
                            "",
                        )
                        .map_err(|_| {
                            self.refuse("gep items failed".into())
                        })?
                };
                let items = self
                    .builder
                    .build_load(ptr_t, items_slot, "")
                    .map_err(|_| {
                        self.refuse("load items failed".into())
                    })?
                    .into_pointer_value();
                let offset = self
                    .builder
                    .build_int_mul(
                        idx,
                        i64_t.const_int(elem_b, false),
                        "",
                    )
                    .map_err(|_| {
                        self.refuse("offset calc failed".into())
                    })?;
                let slot = unsafe {
                    self.builder
                        .build_gep(i8_t, items, &[offset], "")
                        .map_err(|_| {
                            self.refuse("gep slot failed".into())
                        })?
                };
                let held = match self
                    .body
                    .held_places
                    .get(&base.0)
                    .filter(|h| **h != Held::Flat)
                    .or_else(|| self.body.behind.get(&base.0))
                {
                    Some(Held::List(_, item)) => item.as_ref(),
                    _ => &Held::Flat,
                };
                self.replace_at(slot, held, false, value)?;
                Ok(hdr.into())
            }
            [lang_graph::Part::Field(name)] => {
                let base_k = self
                    .body
                    .places
                    .get(&base.0)
                    .copied()
                    .ok_or_else(|| {
                        self.refuse("base place has no kind".into())
                    })?;
                if base_k == Kind::Handle {
                    let shape_id = self
                        .body
                        .handle_shapes
                        .get(&base.0)
                        .copied()
                        .ok_or_else(|| {
                            self.refuse("handle has no shape".into())
                        })?;
                    let shape = self
                        .body
                        .shapes
                        .get(shape_id as usize)
                        .ok_or_else(|| {
                            self.refuse("unknown shape".into())
                        })?;
                    let idx =
                        shape.field_index(name).ok_or_else(|| {
                            self.refuse(format!(
                                "no such field {name}"
                            ))
                        })? as u32;
                    let struct_ty = shape_of(
                        self.context,
                        Kind::Record(shape_id),
                        self.body.shapes,
                    )
                    .ok_or_else(|| {
                        self.refuse("struct ty failed".into())
                    })?
                    .into_struct_type();
                    let base_ptr =
                        self.got(base)?.into_pointer_value();
                    let f_ptr = self
                        .builder
                        .build_struct_gep(struct_ty, base_ptr, idx, "")
                        .map_err(|_| {
                            self.refuse("struct gep failed".into())
                        })?;
                    let f_held = shape
                        .held
                        .field(idx as usize)
                        .unwrap_or(Held::Flat);
                    self.replace_at(
                        f_ptr,
                        &f_held,
                        shape.boxed.get(idx as usize) == Some(&true),
                        value,
                    )?;
                    return Ok(base_ptr.into());
                }
                let Kind::Record(id) = base_k else {
                    return Err(self.unsupported(
                        "replace field on non-record".into(),
                    ));
                };
                let shape =
                    self.body.shapes.get(id as usize).ok_or_else(
                        || self.refuse("unknown shape".into()),
                    )?;
                let idx = shape.field_index(name).ok_or_else(|| {
                    self.refuse(format!("no such field {name}"))
                })? as u32;
                let base_val = self.got(base)?.into_struct_value();
                if let Some(whole) = self.body.held_places.get(&base.0)
                {
                    if let Some(f_held) = &whole.field(idx as usize) {
                        if *f_held != Held::Flat {
                            let old_val = self
                                .builder
                                .build_extract_value(base_val, idx, "")
                                .map_err(|_| {
                                    self.refuse(
                                        "extract old failed".into(),
                                    )
                                })?;
                            self.drop_held_value(old_val, f_held)?;
                        }
                    }
                }
                let mut new_val = self.got(value)?;
                if shape.boxed.get(idx as usize) == Some(&true) {
                    new_val = self.boxed(value, new_val)?.into();
                }
                let res = self
                    .builder
                    .build_insert_value(base_val, new_val, idx, "")
                    .map_err(|_| {
                        self.refuse("insert field failed".into())
                    })?;
                Ok(res.into_struct_value().into())
            }
            _ => self.replace_deep(base, path, value),
        }
    }

    fn replace_deep(
        &self,
        base: lang_graph::Reg,
        path: &[lang_graph::Part],
        value: lang_graph::Reg,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let i64_t = self.context.i64_type();
        let ptr_t = self.context.ptr_type(AddressSpace::default());
        let shapes = self.body.shapes;
        let through = || {
            self.unsupported("part write through this value".into())
        };
        let start = self.got(base)?;
        let slot = self.temp_slot(start.get_type())?;
        self.unaligned(self.builder.build_store(slot, start))?;
        let mut form =
            self.body.forms.get(&base.0).cloned().ok_or_else(through)?;
        let mut held = self
            .body
            .held_places
            .get(&base.0)
            .filter(|h| **h != Held::Flat)
            .or_else(|| self.body.behind.get(&base.0))
            .cloned()
            .unwrap_or(Held::Flat);
        let mut at = slot;
        let mut in_heap = false;
        for part in path {
            in_heap = false;
            match (form.clone(), part) {
                (Form::List(item), lang_graph::Part::Index(i)) => {
                    let hdr = self
                        .load_at(at, 0, ptr_t.into())?
                        .into_pointer_value();
                    let (len, items) = self.header(hdr)?;
                    let idx = self.widen(
                        self.whole(*i)?,
                        i64_t,
                        self.is_signed(*i),
                    )?;
                    let bad = self
                        .builder
                        .build_int_compare(
                            IntPredicate::UGE,
                            idx,
                            len,
                            "",
                        )
                        .map_err(|_| {
                            self.refuse("compare failed".into())
                        })?;
                    self.guard_with_details(
                        bad,
                        Reason::IndexOutOfBounds,
                        Some(idx),
                        Some(len),
                    )?;
                    let kind = item.kind().ok_or_else(through)?;
                    let step =
                        u64::from(crate::kind_size(kind, shapes));
                    let off = self
                        .builder
                        .build_int_mul(
                            idx,
                            i64_t.const_int(step, false),
                            "",
                        )
                        .map_err(|_| {
                            self.refuse("mul failed".into())
                        })?;
                    at = self.byte_at(items, off)?;
                    held = match held {
                        Held::List(_, h) => *h,
                        _ => Held::Flat,
                    };
                    form = *item;
                }
                (
                    Form::Record(id) | Form::Object(id),
                    lang_graph::Part::Field(name),
                ) => {
                    let block = if matches!(form, Form::Object(_)) {
                        self.load_at(at, 0, ptr_t.into())?
                            .into_pointer_value()
                    } else {
                        at
                    };
                    let shape =
                        shapes.get(id as usize).ok_or_else(through)?;
                    let idx =
                        shape.field_index(name).ok_or_else(through)?;
                    let off: u32 = shape.fields[..idx]
                        .iter()
                        .map(|k| crate::kind_size(*k, shapes))
                        .sum();
                    at = self.byte_at(
                        block,
                        i64_t.const_int(u64::from(off), false),
                    )?;
                    held = shape.held.field(idx).unwrap_or(Held::Flat);
                    form = shape
                        .forms
                        .get(idx)
                        .cloned()
                        .ok_or_else(through)?;
                    in_heap = shape.boxed.get(idx) == Some(&true);
                }
                _ => return Err(through()),
            }
        }
        self.replace_at(at, &held, in_heap, value)?;
        let back = self
            .builder
            .build_load(start.get_type(), slot, "")
            .map_err(|_| self.refuse("load failed".into()))?;
        if let Some(i) = back.as_instruction_value() {
            let _ = i.set_alignment(1);
        }
        Ok(back)
    }

    fn within(
        &self,
        at: lang_graph::Reg,
        list: lang_graph::Reg,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        if self.is_map(list) {
            return self.map_has(list, at);
        }
        let len = self.list_len(list)?;
        let i64_t = self.context.i64_type();
        let idx =
            self.widen(self.whole(at)?, i64_t, self.is_signed(at))?;
        let res = self
            .builder
            .build_int_compare(IntPredicate::ULT, idx, len, "")
            .map(Into::into)
            .map_err(|_| self.refuse("compare failed".into()))?;
        self.drop_temporary_if_needed(list)?;
        Ok(res)
    }
}

impl<'a, 'c> Writing<'a, 'c> {
    fn variant_literal(
        &self,
        name: &str,
        fields: &[(String, lang_graph::Reg)],
        kind: Kind,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let Kind::Variant(id) = kind else {
            return Err(self
                .unsupported("variant literal of non-variant".into()));
        };
        let shape = self.body.shapes.get(id as usize).ok_or_else(|| {
            self.refuse("unknown variant shape".into())
        })?;
        let variant_name = name.rsplit("::").next().unwrap_or(name);
        let v_idx = shape.variant_index(variant_name).ok_or_else(|| {
            self.refuse(format!(
                "unknown variant {variant_name} in {}",
                shape.name
            ))
        })?;
        let v_case = &shape.variants[v_idx];
        let shown = shape_of(self.context, kind, self.body.shapes)
            .ok_or_else(|| {
                self.refuse("variant type did not fit".into())
            })?
            .into_struct_type();
        let b = &self.builder;
        self.unaligned(
            b.build_store(self.scratch, shown.const_zero()),
        )?;
        if crate::tag_bytes(shape) > 0 {
            let tag_ptr = b
                .build_struct_gep(shown, self.scratch, 0, "")
                .map_err(|_| self.refuse("tag gep failed".into()))?;
            let tag_t = crate::tag_type(self.context, shape);
            let tag_val = tag_t.const_int(v_idx as u64, false);
            self.unaligned(b.build_store(tag_ptr, tag_val))?;
        }
        if shape.payload_bytes > 0 && v_case.payload_size > 0 {
            let data = crate::payload_field(shape);
            let payload_ptr = b
                .build_struct_gep(shown, self.scratch, data, "")
                .map_err(|_| {
                    self.refuse("payload gep failed".into())
                })?;
            let mut offset = 0u64;
            for (f_name, f_kind) in
                v_case.field_names.iter().zip(&v_case.fields)
            {
                let (_, reg) = fields
                    .iter()
                    .find(|(n, _)| n == f_name)
                    .ok_or_else(|| {
                        self.refuse(format!("missing field {f_name}"))
                    })?;
                let mut f_val = self.got(*reg)?;
                let names = &v_case.field_names;
                let no = names.iter().position(|n| n == f_name);
                if no.is_some_and(|no| v_case.boxed[no]) {
                    f_val = self.boxed(*reg, f_val)?.into();
                }
                let f_ptr = unsafe {
                    b.build_gep(
                        self.context.i8_type(),
                        payload_ptr,
                        &[self
                            .context
                            .i64_type()
                            .const_int(offset, false)],
                        "",
                    )
                }
                .map_err(|_| self.refuse("gep field failed".into()))?;
                self.unaligned(b.build_store(f_ptr, f_val))?;
                offset +=
                    crate::kind_size(*f_kind, self.body.shapes) as u64;
            }
        }
        let loaded = b
            .build_load(shown, self.scratch, "")
            .map_err(|_| self.refuse("variant load failed".into()))?;
        if let Some(i) = loaded.as_instruction_value() {
            let _ = i.set_alignment(1);
        }
        Ok(loaded)
    }

    fn boxed(
        &self,
        reg: lang_graph::Reg,
        value: BasicValueEnum<'c>,
    ) -> Result<PointerValue<'c>, Ungenerated> {
        let kind =
            *self.body.places.get(&reg.0).ok_or_else(|| {
                self.refuse("heap field has no kind".into())
            })?;
        self.boxed_as(kind, value)
    }

    fn boxed_as(
        &self,
        kind: Kind,
        value: BasicValueEnum<'c>,
    ) -> Result<PointerValue<'c>, Ungenerated> {
        if !matches!(kind, Kind::Maybe(_)) {
            return self.heap_block(kind, value);
        }
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let func = self.function()?;
        let flag = b
            .build_extract_value(value.into_struct_value(), 0, "")
            .map_err(|_| fit("flag did not fit"))?
            .into_int_value();
        let there = self.context.append_basic_block(func, "box_there");
        let empty = self.context.append_basic_block(func, "box_empty");
        let join = self.context.append_basic_block(func, "box_join");
        b.build_conditional_branch(flag, there, empty)
            .map_err(|_| fit("branch failed"))?;
        b.position_at_end(there);
        let block = self.heap_block(kind, value)?;
        let from_there = b.get_insert_block().ok_or(fit("no block"))?;
        b.build_unconditional_branch(join)
            .map_err(|_| fit("branch failed"))?;
        b.position_at_end(empty);
        let shown = value.get_type();
        let slot = self.temp_slot(shown)?;
        self.unaligned(b.build_store(slot, value))?;
        let bytes = b
            .build_struct_gep(shown.into_struct_type(), slot, 1, "")
            .map_err(|_| fit("slot place did not fit"))?;
        let i64_t = self.context.i64_type();
        let cause = b
            .build_load(i64_t, bytes, "")
            .map_err(|_| fit("cause did not fit"))?;
        if let Some(i) = cause.as_instruction_value() {
            let _ = i.set_alignment(1);
        }
        let cause = cause.into_int_value();
        let shifted = b
            .build_left_shift(cause, i64_t.const_int(1, false), "")
            .map_err(|_| fit("shift failed"))?;
        let word = b
            .build_or(shifted, i64_t.const_int(1, false), "")
            .map_err(|_| fit("or failed"))?;
        let ptr_t = self.context.ptr_type(AddressSpace::default());
        let tagged = b
            .build_int_to_ptr(word, ptr_t, "")
            .map_err(|_| fit("inttoptr failed"))?;
        let from_empty = b.get_insert_block().ok_or(fit("no block"))?;
        b.build_unconditional_branch(join)
            .map_err(|_| fit("branch failed"))?;
        b.position_at_end(join);
        let phi = b
            .build_phi(ptr_t, "")
            .map_err(|_| fit("phi failed"))?;
        phi.add_incoming(&[(&block, from_there), (&tagged, from_empty)]);
        Ok(phi.as_basic_value().into_pointer_value())
    }

    fn heap_block(
        &self,
        kind: Kind,
        value: BasicValueEnum<'c>,
    ) -> Result<PointerValue<'c>, Ungenerated> {
        let size = crate::kind_size(kind, self.body.shapes);
        let total =
            self.context.i64_type().const_int(u64::from(size), false);
        let alloc_fn = alloc_symbol(self.context, self.module);
        let got = self
            .builder
            .build_call(alloc_fn, &[total.into()], "")
            .map_err(|_| self.refuse("alloc failed".into()))?;
        let inkwell::values::ValueKind::Basic(block) =
            got.try_as_basic_value()
        else {
            return Err(self.refuse("alloc returned void".into()));
        };
        let block = block.into_pointer_value();
        self.unaligned(self.builder.build_store(block, value))?;
        Ok(block)
    }

    fn unbox(
        &self,
        block: BasicValueEnum<'c>,
        dest: lang_graph::Reg,
        taken: bool,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let kind =
            *self.body.places.get(&dest.0).ok_or_else(|| {
                self.refuse("heap field has no kind".into())
            })?;
        let ty = shape_of(self.context, kind, self.body.shapes)
            .ok_or_else(|| self.refuse("field ty failed".into()))?;
        let block = block.into_pointer_value();
        if !matches!(kind, Kind::Maybe(_)) {
            return Err(self.unsupported(
                "boxed field read is not maybe".into(),
            ));
        }
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let func = self.function()?;
        let i64_t = self.context.i64_type();
        let word = b
            .build_ptr_to_int(block, i64_t, "")
            .map_err(|_| fit("ptrtoint failed"))?;
        let low = b
            .build_and(word, i64_t.const_int(1, false), "")
            .map_err(|_| fit("and failed"))?;
        let tagged = b
            .build_int_compare(
                IntPredicate::NE,
                low,
                i64_t.const_zero(),
                "",
            )
            .map_err(|_| fit("compare failed"))?;
        let empty = self.context.append_basic_block(func, "unbox_empty");
        let there = self.context.append_basic_block(func, "unbox_there");
        let join = self.context.append_basic_block(func, "unbox_join");
        b.build_conditional_branch(tagged, empty, there)
            .map_err(|_| fit("branch failed"))?;
        b.position_at_end(there);
        let full = self.from_block(block, ty, taken)?;
        let from_there = b.get_insert_block().ok_or(fit("no block"))?;
        b.build_unconditional_branch(join)
            .map_err(|_| fit("branch failed"))?;
        b.position_at_end(empty);
        let cause = b
            .build_right_shift(word, i64_t.const_int(1, false), false, "")
            .map_err(|_| fit("shift failed"))?;
        let slot = self.temp_slot(ty)?;
        self.unaligned(b.build_store(slot, ty.const_zero()))?;
        let bytes = b
            .build_struct_gep(ty.into_struct_type(), slot, 1, "")
            .map_err(|_| fit("slot place did not fit"))?;
        self.unaligned(b.build_store(bytes, cause))?;
        let absent = b
            .build_load(ty, slot, "")
            .map_err(|_| fit("absence did not fit"))?;
        if let Some(i) = absent.as_instruction_value() {
            let _ = i.set_alignment(1);
        }
        let from_empty = b.get_insert_block().ok_or(fit("no block"))?;
        b.build_unconditional_branch(join)
            .map_err(|_| fit("branch failed"))?;
        b.position_at_end(join);
        let phi = b
            .build_phi(ty, "")
            .map_err(|_| fit("phi failed"))?;
        phi.add_incoming(&[(&full, from_there), (&absent, from_empty)]);
        Ok(phi.as_basic_value())
    }

    fn from_block(
        &self,
        block: PointerValue<'c>,
        ty: BasicTypeEnum<'c>,
        taken: bool,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let value = self.load_at(block, 0, ty)?;
        if taken {
            let free_fn = freeing_symbol(self.context, self.module);
            self.builder
                .build_call(free_fn, &[block.into()], "")
                .map_err(|_| self.refuse("free failed".into()))?;
        }
        Ok(value)
    }

    fn variant_is(
        &self,
        value: lang_graph::Reg,
        variant: &str,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let val_k = *self.body.places.get(&value.0).ok_or_else(|| {
            self.refuse("place has no kind".into())
        })?;
        let id = match val_k {
            Kind::Variant(id) => id,
            Kind::Handle
                if self.body.handle_shapes.contains_key(&value.0) =>
            {
                self.body.handle_shapes[&value.0]
            }
            _ => {
                return Err(self.unsupported(
                    "variant test on non-variant".into(),
                ));
            }
        };
        let shape =
            self.body.shapes.get(id as usize).ok_or_else(|| {
                self.refuse("unknown variant shape".into())
            })?;
        let variant_name =
            variant.rsplit("::").next().unwrap_or(variant);
        let v_idx =
            shape.variant_index(variant_name).ok_or_else(|| {
                self.refuse(format!(
                    "unknown variant {variant_name} in {}",
                    shape.name
                ))
            })?;
        let val = self.got(value)?;
        let tag_t = crate::tag_type(self.context, shape);
        let tag = if crate::tag_bytes(shape) == 0 {
            tag_t.const_zero()
        } else if val.is_pointer_value() {
            self.load_at(val.into_pointer_value(), 0, tag_t.into())?
                .into_int_value()
        } else {
            self.load_tag(shape, val)?
        };
        let expected = tag_t.const_int(v_idx as u64, false);
        let cmp = self
            .builder
            .build_int_compare(IntPredicate::EQ, tag, expected, "")
            .map_err(|_| self.refuse("tag compare failed".into()))?;
        Ok(cmp.into())
    }

    fn variant_compare(
        &self,
        op: lang_tree::BinOp,
        left: lang_graph::Reg,
        right: lang_graph::Reg,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let negate = match op {
            lang_tree::BinOp::Eq => false,
            lang_tree::BinOp::Ne => true,
            _ => {
                return Err(self.unsupported(
                    "variants only support == and !=".into(),
                ));
            }
        };
        let Some(Kind::Variant(id)) =
            self.body.places.get(&left.0).copied()
        else {
            return Err(fit("not a variant"));
        };
        let shape = self
            .body
            .shapes
            .get(id as usize)
            .ok_or_else(|| fit("unknown shape"))?;
        let left_val = self.got(left)?;
        let right_val = self.got(right)?;
        let tag_t = crate::tag_type(self.context, shape);
        let tag_l = self.load_tag(shape, left_val)?;
        let tag_r = self.load_tag(shape, right_val)?;
        let same = b
            .build_int_compare(IntPredicate::EQ, tag_l, tag_r, "")
            .map_err(|_| fit("tag compare failed"))?;
        let mut equal = same;
        if shape.variants.iter().any(|v| !v.fields.is_empty()) {
            let a = self.temp_slot(left_val.get_type())?;
            let r = self.temp_slot(right_val.get_type())?;
            self.unaligned(b.build_store(a, left_val))?;
            self.unaligned(b.build_store(r, right_val))?;
            let func = self.function()?;
            let check = self.context.append_basic_block(func, "data");
            let done =
                self.context.append_basic_block(func, "compared");
            let start = self.here()?;
            b.build_conditional_branch(same, check, done)
                .map_err(|_| fit("branch failed"))?;
            b.position_at_end(check);
            let mut incoming = vec![(
                self.context.bool_type().const_zero(),
                start,
            )];
            let mut cases = Vec::new();
            for (no, case) in shape.variants.iter().enumerate() {
                if case.fields.is_empty() {
                    continue;
                }
                let arm =
                    self.context.append_basic_block(func, "case");
                cases.push((
                    tag_t.const_int(no as u64, false),
                    arm,
                    case,
                ));
            }
            let pairs: Vec<_> =
                cases.iter().map(|(n, arm, _)| (*n, *arm)).collect();
            b.build_switch(tag_l, done, &pairs)
                .map_err(|_| fit("switch failed"))?;
            incoming.push((
                self.context.bool_type().const_int(1, false),
                check,
            ));
            for (_, arm, case) in cases {
                b.position_at_end(arm);
                let mut acc =
                    self.context.bool_type().const_int(1, false);
                let mut off = u64::from(crate::tag_bytes(shape));
                for (j, kind) in case.fields.iter().enumerate() {
                    let i64_t = self.context.i64_type();
                    let pa =
                        self.byte_at(a, i64_t.const_int(off, false))?;
                    let pr =
                        self.byte_at(r, i64_t.const_int(off, false))?;
                    let ty = shape_of(
                        self.context,
                        *kind,
                        self.body.shapes,
                    )
                    .ok_or_else(|| fit("field type failed"))?;
                    let other = b
                        .build_load(ty, pr, "")
                        .map_err(|_| fit("load failed"))?;
                    if let Some(i) = other.as_instruction_value() {
                        let _ = i.set_alignment(1);
                    }
                    let case_form = case
                        .forms
                        .get(j)
                        .or(self.body.forms.get(&left.0))
                        .ok_or_else(|| fit("case form failed"))?;
                    let one = self.compare_key_in_slot(
                        pa,
                        other,
                        *kind,
                        case_form,
                    )?;
                    acc = b
                        .build_and(acc, one, "")
                        .map_err(|_| fit("and failed"))?;
                    off += u64::from(crate::kind_size(
                        *kind,
                        self.body.shapes,
                    ));
                }
                let end = self.here()?;
                b.build_unconditional_branch(done)
                    .map_err(|_| fit("branch failed"))?;
                incoming.push((acc, end));
            }
            b.position_at_end(done);
            let phi = b
                .build_phi(self.context.bool_type(), "")
                .map_err(|_| fit("phi failed"))?;
            for (v, bb) in &incoming {
                phi.add_incoming(&[(v, *bb)]);
            }
            equal = phi.as_basic_value().into_int_value();
        }
        if negate {
            equal = b
                .build_not(equal, "")
                .map_err(|_| fit("not failed"))?;
        }
        Ok(equal.into())
    }

    fn load_tag(
        &self,
        shape: &crate::Shape,
        value: BasicValueEnum<'c>,
    ) -> Result<IntValue<'c>, Ungenerated> {
        if crate::tag_bytes(shape) == 0 {
            let tag_t = crate::tag_type(self.context, shape);
            return Ok(tag_t.const_zero());
        }
        self.builder
            .build_extract_value(value.into_struct_value(), 0, "")
            .map(|v| v.into_int_value())
            .map_err(|_| self.refuse("tag extract failed".into()))
    }
}

impl<'a, 'c> Writing<'a, 'c> {
    fn is_temporary(&self, reg: lang_graph::Reg) -> bool {
        use lang_graph::Op;
        let Some(op) = self.defining(reg) else {
            return false;
        };
        match op {
            Op::Call { callee, .. } => callee != "print",
            Op::CallValue { .. }
            | Op::FnValue { .. }
            | Op::Message { letter: lang_graph::Letter::Ask, .. } => true,
            Op::Join(_)
            | Op::Record { .. }
            | Op::Variant { .. }
            | Op::List(_) => true,
            Op::MethodCall { base, name, .. } => match name.as_str() {
                "copy" | "keys" => true,
                "or" | "or_stop" => {
                    self.owned(*base) || self.copied_or(reg)
                }
                "get" if self.is_map(*base) => {
                    self.is_temporary(*base)
                        && !self.lies_in_name(*base)
                }
                "get" if self.is_text_view(*base) => true,
                "ref" | "mut_ref" | "get" | "first" | "last" | "at"
                | "len" | "is_empty" | "has" | "push" | "put" => false,
                _ => true,
            },
            Op::Field { base, .. } | Op::Index { base, .. } => {
                self.is_temporary(*base) && !self.lies_in_name(*base)
            }
            _ => false,
        }
    }

    fn is_text_view(&self, reg: lang_graph::Reg) -> bool {
        self.body.places.get(&reg.0) == Some(&Kind::View)
            && self
                .body
                .list_types
                .get(&reg.0)
                .is_some_and(|k| is_textish(*k))
    }

    fn copied_or(&self, reg: lang_graph::Reg) -> bool {
        let Some(lang_graph::Op::MethodCall { name, args, .. }) =
            self.defining(reg)
        else {
            return false;
        };
        let Some(spare) = args.first().filter(|_| name == "or") else {
            return false;
        };
        let held = self.body.held_places.get(&spare.0);
        held.is_some_and(|h| self.or_copy_step(*spare, h).is_some())
    }

    fn owned(&self, reg: lang_graph::Reg) -> bool {
        use lang_graph::Op;
        let given = self.body.given.contains(&reg.0);
        match self.defining(reg) {
            Some(Op::Load { .. }) => given,
            Some(
                Op::Field { base, .. }
                | Op::Index { base, .. }
                | Op::MethodCall { base, .. },
            ) if self.is_part(reg) => {
                self.is_temporary(reg)
                    || (given
                        && self
                            .body
                            .held_places
                            .get(&base.0)
                            .is_some_and(|h| *h != Held::Flat))
            }
            _ => self.is_temporary(reg),
        }
    }

    fn is_part(&self, reg: lang_graph::Reg) -> bool {
        use lang_graph::Op;
        match self.defining(reg) {
            Some(Op::Field { .. } | Op::Index { .. }) => true,
            Some(Op::MethodCall { name, .. }) => {
                matches!(
                    name.as_str(),
                    "get" | "first" | "last" | "at"
                )
            }
            _ => false,
        }
    }

    fn lies_in_name(&self, reg: lang_graph::Reg) -> bool {
        self.body.graph.blocks.iter().any(|b| {
            b.instrs.iter().any(|i| {
                matches!(i, lang_graph::Instr::Store { value, .. }
                    if *value == reg)
            })
        })
    }

    fn defining(
        &self,
        reg: lang_graph::Reg,
    ) -> Option<&lang_graph::Op> {
        self.body.graph.blocks.iter().find_map(|b| {
            b.instrs.iter().find_map(|i| match i {
                lang_graph::Instr::Set { dest, op, .. }
                    if *dest == reg =>
                {
                    Some(op)
                }
                _ => None,
            })
        })
    }

    fn drop_temporary_if_needed(
        &self,
        reg: lang_graph::Reg,
    ) -> Result<(), Ungenerated> {
        if !self.is_temporary(reg) || self.lies_in_name(reg) {
            return Ok(());
        }
        let held = match self.body.held_places.get(&reg.0) {
            Some(h) => h.clone(),
            None if self.body.places.get(&reg.0) == Some(&Kind::Text) => {
                Held::Text
            }
            None => Held::Flat,
        };
        if held == Held::Flat {
            return Ok(());
        }
        let val = self.got(reg)?;
        self.drop_held_value(val, &held)
    }
}

struct Found<'c> {
    value: PointerValue<'c>,
    missing: BasicBlock<'c>,
    hdr: PointerValue<'c>,
    step: u64,
}

impl<'a, 'c> Writing<'a, 'c> {
    fn map_literal(&self) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let zero = self.context.i64_type().const_zero();
        let none = self.context.ptr_type(AddressSpace::default());
        self.new_header(zero, zero, none.const_null())
            .map(Into::into)
    }

    fn pair_of(
        &self,
        map: lang_graph::Reg,
    ) -> Result<(Kind, Kind), Ungenerated> {
        self.body.map_types.get(&map.0).copied().ok_or_else(|| {
            self.unsupported("map of unknown pairs".into())
        })
    }

    fn map_find(
        &self,
        map: lang_graph::Reg,
        key: BasicValueEnum<'c>,
    ) -> Result<Found<'c>, Ungenerated> {
        let i64_t = self.context.i64_type();
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let (k_k, v_k) = self.pair_of(map)?;
        let key_form: &Form = match self.body.forms.get(&map.0) {
            Some(Form::Map(k, _)) => k,
            _ => return Err(self.refuse("map form is unknown".into())),
        };
        let step = u64::from(
            crate::kind_size(k_k, self.body.shapes)
                + crate::kind_size(v_k, self.body.shapes),
        );
        let hdr = self.got(map)?.into_pointer_value();
        let (len, items) = self.header(hdr)?;
        let func = self.function()?;
        let cond = self.context.append_basic_block(func, "seek");
        let pair_bb = self.context.append_basic_block(func, "pair");
        let next = self.context.append_basic_block(func, "next");
        let found = self.context.append_basic_block(func, "found");
        let missing = self.context.append_basic_block(func, "missing");
        let i_slot = self.temp_slot(i64_t.into())?;
        b.build_store(i_slot, i64_t.const_zero())
            .map_err(|_| fit("store failed"))?;
        b.build_unconditional_branch(cond)
            .map_err(|_| fit("branch failed"))?;
        b.position_at_end(cond);
        let i = b
            .build_load(i64_t, i_slot, "")
            .map_err(|_| fit("load failed"))?
            .into_int_value();
        let more = b
            .build_int_compare(IntPredicate::ULT, i, len, "")
            .map_err(|_| fit("compare failed"))?;
        b.build_conditional_branch(more, pair_bb, missing)
            .map_err(|_| fit("branch failed"))?;
        b.position_at_end(pair_bb);
        let at = b
            .build_int_mul(i, i64_t.const_int(step, false), "")
            .map_err(|_| fit("mul failed"))?;
        let pair = self.byte_at(items, at)?;
        let same = self.compare_key_in_slot(pair, key, k_k, key_form)?;
        b.build_conditional_branch(same, found, next)
            .map_err(|_| fit("branch failed"))?;
        b.position_at_end(next);
        let i_next = b
            .build_int_add(i, i64_t.const_int(1, false), "")
            .map_err(|_| fit("add failed"))?;
        b.build_store(i_slot, i_next)
            .map_err(|_| fit("store failed"))?;
        b.build_unconditional_branch(cond)
            .map_err(|_| fit("branch failed"))?;
        b.position_at_end(found);
        let value = self.byte_at(
            pair,
            i64_t.const_int(
                u64::from(crate::kind_size(k_k, self.body.shapes)),
                false,
            ),
        )?;
        Ok(Found {
            value,
            missing,
            hdr,
            step,
        })
    }

    fn compare_key_in_slot(
        &self,
        slot_k_ptr: PointerValue<'c>,
        target: BasicValueEnum<'c>,
        k_k: Kind,
        key_form: &Form,
    ) -> Result<IntValue<'c>, Ungenerated> {
        let i64_t = self.context.i64_type();
        let i8_t = self.context.i8_type();
        let ptr_t = self.context.ptr_type(AddressSpace::default());
        match k_k {
            Kind::Text => {
                let k_val = self
                    .builder
                    .build_load(ptr_t, slot_k_ptr, "")
                    .map_err(|_| {
                        self.refuse("load key text failed".into())
                    })?
                    .into_pointer_value();
                let target_ptr = target.into_pointer_value();
                let order_fn = order_symbol(self.context, self.module);
                let call = self
                    .builder
                    .build_call(
                        order_fn,
                        &[k_val.into(), target_ptr.into()],
                        "",
                    )
                    .map_err(|_| {
                        self.refuse("order call failed".into())
                    })?;
                let inkwell::values::ValueKind::Basic(res) =
                    call.try_as_basic_value()
                else {
                    return Err(
                        self.refuse("order returned void".into())
                    );
                };
                let cmp = self
                    .builder
                    .build_int_compare(
                        IntPredicate::EQ,
                        res.into_int_value(),
                        i64_t.const_zero(),
                        "",
                    )
                    .map_err(|_| {
                        self.refuse("cmp order failed".into())
                    })?;
                Ok(cmp)
            }
            Kind::Int { .. } | Kind::Bool => {
                let (k_t, _) =
                    elem_shape(self.context, k_k, self.body.shapes);
                let k_val = self
                    .builder
                    .build_load(k_t, slot_k_ptr, "")
                    .map_err(|_| {
                        self.refuse("load key int failed".into())
                    })?
                    .into_int_value();
                let target_val = target.into_int_value();
                let cmp = self
                    .builder
                    .build_int_compare(
                        IntPredicate::EQ,
                        k_val,
                        target_val,
                        "",
                    )
                    .map_err(|_| {
                        self.refuse("cmp key failed".into())
                    })?;
                Ok(cmp)
            }
            Kind::Record(sid)
                if field_wise_key(k_k, self.body.shapes) =>
            {
                let shape = self
                    .body
                    .shapes
                    .get(sid as usize)
                    .ok_or_else(|| {
                        self.refuse(
                            "unknown shape for record key".into()
                        )
                    })?;
                let field_forms: &[Form] = match key_form {
                    Form::Record(fid) => self
                        .body
                        .shapes
                        .get(*fid as usize)
                        .map(|s| s.forms.as_slice())
                        .unwrap_or(&[]),
                    _ => &[],
                };
                let mut matches = Vec::new();
                let target_struct = if target.is_pointer_value() {
                    let st_ty = shape_of(
                        self.context,
                        k_k,
                        self.body.shapes,
                    )
                    .ok_or_else(|| {
                        self.refuse("shape_of failed".into())
                    })?
                    .into_struct_type();
                    self.builder
                        .build_load(
                            st_ty,
                            target.into_pointer_value(),
                            "",
                        )
                        .map_err(|_| {
                            self.refuse("load struct failed".into())
                        })?
                        .into_struct_value()
                } else {
                    target.into_struct_value()
                };
                let mut offset = 0u64;
                for (j, &f_k) in shape.fields.iter().enumerate() {
                    let f_ptr = unsafe {
                        self.builder
                            .build_gep(
                                i8_t,
                                slot_k_ptr,
                                &[i64_t.const_int(offset, false)],
                                "",
                            )
                            .map_err(|_| {
                                self.refuse("gep field failed".into())
                            })?
                    };
                    let f_target = self
                        .builder
                        .build_extract_value(
                            target_struct, j as u32, "",
                        )
                        .map_err(|_| {
                            self.refuse("extract field failed".into())
                        })?;
                    let f_cmp = self.compare_key_in_slot(
                        f_ptr,
                        f_target,
                        f_k,
                        field_forms.get(j).unwrap_or(key_form),
                    )?;
                    matches.push(f_cmp);
                    offset += elem_shape(
                        self.context, f_k, self.body.shapes,
                    ).1;
                }
                if matches.is_empty() {
                    Ok(self.context.bool_type().const_int(1, false))
                } else {
                    let mut acc = matches[0];
                    for &m in &matches[1..] {
                        acc = self
                            .builder
                            .build_and(acc, m, "")
                            .map_err(|_| {
                                self.refuse("and failed".into())
                            })?;
                    }
                    Ok(acc)
                }
            }
            _ => {
                let slot =
                    self.temp_slot(target.get_type())?;
                self.unaligned(
                    self.builder.build_store(slot, target),
                )?;
                let found =
                    self.site.and_then(|(file, start, end)| {
                        let why = Reason::ArithmeticOverflow;
                        self.sites.index_of(file, start, end, why)
                    });
                let site_idx = match found {
                    Some(index) => index,
                    None
                        if holds_decimal(
                            key_form,
                            self.body.shapes,
                        ) =>
                    {
                        let why =
                            "map key of decimal has no trap site";
                        return Err(self.refuse(why.into()));
                    }
                    None => 0,
                };
                let site = self
                    .context
                    .i32_type()
                    .const_int(u64::from(site_idx), false);
                self.equal_at(slot_k_ptr, slot, key_form, site)
            }
        }
    }

    fn map_put(
        &self,
        map_reg: lang_graph::Reg,
        key_reg: lang_graph::Reg,
        val_reg: lang_graph::Reg,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let i64_t = self.context.i64_type();
        let (k_k, _) = self.pair_of(map_reg)?;
        let (k_held, v_held) =
            match self.contents_held(map_reg) {
                Some(Held::Map(_, _, kh, vh)) => {
                    ((**kh).clone(), (**vh).clone())
                }
                _ => (Held::Flat, Held::Flat),
            };
        let key = self.got(key_reg)?;
        let value = self.got(val_reg)?;
        let seek = self.map_find(map_reg, key)?;
        let func = self.function()?;
        let done = self.context.append_basic_block(func, "put");
        self.drop_at(seek.value, &v_held)?;
        self.drop_held_value(key, &k_held)?;
        self.unaligned(self.builder.build_store(seek.value, value))?;
        self.builder
            .build_unconditional_branch(done)
            .map_err(|_| self.refuse("branch failed".into()))?;
        self.builder.position_at_end(seek.missing);
        let items = self.room(seek.hdr, seek.step)?;
        let len = self.header(seek.hdr)?.0;
        let at = self
            .builder
            .build_int_mul(len, i64_t.const_int(seek.step, false), "")
            .map_err(|_| self.refuse("mul failed".into()))?;
        let pair = self.byte_at(items, at)?;
        self.unaligned(self.builder.build_store(pair, key))?;
        let k_size = crate::kind_size(k_k, self.body.shapes);
        self.store_at(pair, u64::from(k_size), value)?;
        let more = self
            .builder
            .build_int_add(len, i64_t.const_int(1, false), "")
            .map_err(|_| self.refuse("add failed".into()))?;
        self.store_at(seek.hdr, 0, more.into())?;
        self.builder
            .build_unconditional_branch(done)
            .map_err(|_| self.refuse("branch failed".into()))?;
        self.builder.position_at_end(done);
        Ok(i64_t.const_zero().into())
    }

    fn contents_held(&self, reg: lang_graph::Reg) -> Option<&Held> {
        match self.body.held_places.get(&reg.0) {
            Some(h @ (Held::Map(..) | Held::List(..))) => Some(h),
            _ => self.body.behind.get(&reg.0),
        }
    }

    fn list_cut(
        &self,
        base: lang_graph::Reg,
        n: lang_graph::Reg,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let i64_t = self.context.i64_type();
        let hdr = self.got(base)?.into_pointer_value();
        let keep = self.whole(n)?;
        let step = self.elem_bytes(base)?;
        let held = match self.contents_held(base) {
            Some(Held::List(_, inner)) => (**inner).clone(),
            _ => Held::Flat,
        };
        let (len, items) = self.header(hdr)?;
        let func = self.function()?;
        let check = self.context.append_basic_block(func, "cut_check");
        let body = self.context.append_basic_block(func, "cut_drop");
        let done = self.context.append_basic_block(func, "cut_done");
        let i_slot = self.temp_slot(i64_t.into())?;
        self.unaligned(b.build_store(i_slot, keep))?;
        b.build_unconditional_branch(check).map_err(|_| fit("branch \
                                                             failed"))?;
        b.position_at_end(check);
        let i = b
            .build_load(i64_t, i_slot, "")
            .map_err(|_| fit("load failed"))?
            .into_int_value();
        let more = b
            .build_int_compare(IntPredicate::ULT, i, len, "")
            .map_err(|_| fit("compare failed"))?;
        b.build_conditional_branch(more, body, done)
            .map_err(|_| fit("branch failed"))?;
        b.position_at_end(body);
        let off = b
            .build_int_mul(i, i64_t.const_int(step, false), "")
            .map_err(|_| fit("mul failed"))?;
        let at = self.byte_at(items, off)?;
        self.drop_at(at, &held)?;
        let next = b
            .build_int_add(i, i64_t.const_int(1, false), "")
            .map_err(|_| fit("add failed"))?;
        self.unaligned(b.build_store(i_slot, next))?;
        b.build_unconditional_branch(check).map_err(|_| fit("branch \
                                                             failed"))?;
        b.position_at_end(done);
        self.store_at(hdr, 0, keep.into())?;
        Ok(i64_t.const_zero().into())
    }

    fn map_place(
        &self,
        map: lang_graph::Reg,
        key: lang_graph::Reg,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let i64_t = self.context.i64_type();
        let (k_k, _) = self.pair_of(map)?;
        let k_size = u64::from(crate::kind_size(k_k, self.body.shapes));
        let key = self.got(key)?;
        let seek = self.map_find(map, key)?;
        let func = self.function()?;
        let done = self.context.append_basic_block(func, "placed");
        let (_, items) = self.header(seek.hdr)?;
        let pair = b
            .build_ptr_to_int(seek.value, i64_t, "")
            .map_err(|_| fit("ptrtoint failed"))?;
        let start = b
            .build_ptr_to_int(items, i64_t, "")
            .map_err(|_| fit("ptrtoint failed"))?;
        let off = b
            .build_int_sub(pair, start, "")
            .map_err(|_| fit("sub failed"))?;
        let off = b
            .build_int_sub(off, i64_t.const_int(k_size, false), "")
            .map_err(|_| fit("sub failed"))?;
        let found = b
            .build_int_unsigned_div(off, i64_t.const_int(seek.step, false), "")
            .map_err(|_| fit("div failed"))?;
        let found_bb = self.here()?;
        b.build_unconditional_branch(done).map_err(|_| fit("branch \
                                                            failed"))?;
        b.position_at_end(seek.missing);
        let len = self.header(seek.hdr)?.0;
        let missing_bb = self.here()?;
        b.build_unconditional_branch(done).map_err(|_| fit("branch \
                                                            failed"))?;
        b.position_at_end(done);
        let phi = b.build_phi(i64_t, "").map_err(|_| fit("phi failed"))?;
        phi.add_incoming(&[(&found, found_bb), (&len, missing_bb)]);
        Ok(phi.as_basic_value())
    }

    fn map_swap(
        &self,
        map: lang_graph::Reg,
        key_reg: lang_graph::Reg,
        val_reg: lang_graph::Reg,
        kind: Kind,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let i64_t = self.context.i64_type();
        let (k_k, v_k) = self.pair_of(map)?;
        let k_held = match self.contents_held(map) {
            Some(Held::Map(_, _, kh, _)) => (**kh).clone(),
            _ => Held::Flat,
        };
        let key = self.got(key_reg)?;
        let value = self.got(val_reg)?;
        let seek = self.map_find(map, key)?;
        let func = self.function()?;
        let done = self.context.append_basic_block(func, "swapped");
        let v_ty = shape_of(self.context, v_k, self.body.shapes)
            .ok_or_else(|| fit("value type failed"))?;
        let before = self.load_at(seek.value, 0, v_ty)?;
        self.drop_held_value(key, &k_held)?;
        self.unaligned(b.build_store(seek.value, value))?;
        let yes = self.context.bool_type().const_int(1, false);
        let was = self.optional_value(kind, yes, Some(before), None)?;
        let was_bb = self.here()?;
        b.build_unconditional_branch(done).map_err(|_| fit("branch \
                                                            failed"))?;
        b.position_at_end(seek.missing);
        let items = self.room(seek.hdr, seek.step)?;
        let len = self.header(seek.hdr)?.0;
        let at = b
            .build_int_mul(len, i64_t.const_int(seek.step, false), "")
            .map_err(|_| fit("mul failed"))?;
        let pair = self.byte_at(items, at)?;
        self.unaligned(b.build_store(pair, key))?;
        let k_size = crate::kind_size(k_k, self.body.shapes);
        self.store_at(pair, u64::from(k_size), value)?;
        let more = b
            .build_int_add(len, i64_t.const_int(1, false), "")
            .map_err(|_| fit("add failed"))?;
        self.store_at(seek.hdr, 0, more.into())?;
        let no = self.context.bool_type().const_zero();
        let none = self.optional_value(kind, no, None, Some(i64_t.const_zero()))?;
        let none_bb = self.here()?;
        b.build_unconditional_branch(done).map_err(|_| fit("branch \
                                                            failed"))?;
        b.position_at_end(done);
        let shown = shape_of(self.context, kind, self.body.shapes)
            .ok_or_else(|| fit("optional ty failed"))?;
        let phi = b.build_phi(shown, "").map_err(|_| fit("phi failed"))?;
        phi.add_incoming(&[(&was, was_bb), (&none, none_bb)]);
        Ok(phi.as_basic_value())
    }

    fn map_back(
        &self,
        map: lang_graph::Reg,
        index: lang_graph::Reg,
        old: lang_graph::Reg,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let i64_t = self.context.i64_type();
        let (k_k, _) = self.pair_of(map)?;
        let (k_held, v_held) = match self.contents_held(map) {
            Some(Held::Map(_, _, kh, vh)) => ((**kh).clone(), (**vh).clone()),
            _ => (Held::Flat, Held::Flat),
        };
        let k_size = u64::from(crate::kind_size(k_k, self.body.shapes));
        let step = {
            let (k, v) = self.pair_of(map)?;
            u64::from(
                crate::kind_size(k, self.body.shapes)
                    + crate::kind_size(v, self.body.shapes),
            )
        };
        let hdr = self.got(map)?.into_pointer_value();
        let (len, items) = self.header(hdr)?;
        let i = self.whole(index)?;
        let off = b
            .build_int_mul(i, i64_t.const_int(step, false), "")
            .map_err(|_| fit("mul failed"))?;
        let pair = self.byte_at(items, off)?;
        let slot = self.byte_at(pair, i64_t.const_int(k_size, false))?;
        let old_kind = *self.body.places.get(&old.0).ok_or_else(|| fit("old has no \
                                                                        kind"))?;
        let Kind::Maybe(inner) = old_kind else {
            return Err(fit("old is not optional"));
        };
        let whole = self.got(old)?;
        let flag = b
            .build_extract_value(whole.into_struct_value(), 0, "")
            .map_err(|_| fit("flag failed"))?
            .into_int_value();
        let func = self.function()?;
        let back = self.context.append_basic_block(func, "back_value");
        let gone = self.context.append_basic_block(func, "back_pair");
        let done = self.context.append_basic_block(func, "back_done");
        b.build_conditional_branch(flag, back, gone)
            .map_err(|_| fit("branch failed"))?;
        b.position_at_end(back);
        self.drop_at(slot, &v_held)?;
        let ty = shape_of(self.context, old_kind, self.body.shapes)
            .ok_or_else(|| fit("old type failed"))?;
        let tmp = self.temp_slot(ty)?;
        self.unaligned(b.build_store(tmp, whole))?;
        let inner_ty = shape_of(self.context, inner.to_kind(), self.body.shapes)
            .ok_or_else(|| fit("value type failed"))?;
        let value = self.load_at(tmp, 1, inner_ty)?;
        self.unaligned(b.build_store(slot, value))?;
        b.build_unconditional_branch(done).map_err(|_| fit("branch \
                                                            failed"))?;
        b.position_at_end(gone);
        self.drop_at(pair, &k_held)?;
        self.drop_at(slot, &v_held)?;
        let less = b
            .build_int_sub(len, i64_t.const_int(1, false), "")
            .map_err(|_| fit("sub failed"))?;
        self.store_at(hdr, 0, less.into())?;
        b.build_unconditional_branch(done).map_err(|_| fit("branch \
                                                            failed"))?;
        b.position_at_end(done);
        Ok(i64_t.const_zero().into())
    }

    fn map_replace(
        &self,
        map_reg: lang_graph::Reg,
        key_reg: lang_graph::Reg,
        val_reg: lang_graph::Reg,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let _ = self.map_put(map_reg, key_reg, val_reg)?;
        self.got(map_reg)
    }

    fn take_found(
        &self,
        map_reg: lang_graph::Reg,
        slot: PointerValue<'c>,
        stored: Kind,
        dest: lang_graph::Reg,
    ) -> Result<(), Ungenerated> {
        let held = matches!(
            self.body.held_places.get(&map_reg.0),
            Some(Held::Map(_, _, _, v)) if **v != Held::Flat
        );
        if !held
            || !self.is_temporary(map_reg)
            || self.lies_in_name(map_reg)
            || self.body.given.contains(&dest.0)
        {
            return Ok(());
        }
        let (elem_t, _) =
            elem_shape(self.context, stored, self.body.shapes);
        self.unaligned(
            self.builder.build_store(slot, elem_t.const_zero()),
        )
    }

    fn map_get(
        &self,
        map_reg: lang_graph::Reg,
        key_reg: lang_graph::Reg,
        kind: Kind,
        dest: lang_graph::Reg,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let (_, v_k) = self.pair_of(map_reg)?;
        let key = self.got(key_reg)?;
        let seek = self.map_find(map_reg, key)?;
        let func = self.function()?;
        let done = self.context.append_basic_block(func, "got");
        let value = self.element(map_reg, seek.value, v_k, v_k, dest)?;
        self.take_found(map_reg, seek.value, v_k, dest)?;
        let yes = self.context.bool_type().const_int(1, false);
        let there = self.optional_value(kind, yes, Some(value), None)?;
        let there_bb = self.here()?;
        self.builder
            .build_unconditional_branch(done)
            .map_err(|_| self.refuse("branch failed".into()))?;
        self.builder.position_at_end(seek.missing);
        let site = self.site_index(Reason::KeyNotFound).unwrap_or(0);
        let bits = cause_bits(Reason::KeyNotFound, site);
        let cause = self.context.i64_type().const_int(bits, false);
        let no = self.context.bool_type().const_zero();
        let gone = self.optional_value(kind, no, None, Some(cause))?;
        let gone_bb = self.here()?;
        self.builder
            .build_unconditional_branch(done)
            .map_err(|_| self.refuse("branch failed".into()))?;
        self.builder.position_at_end(done);
        let shown = shape_of(self.context, kind, self.body.shapes)
            .ok_or_else(|| self.refuse("optional ty failed".into()))?;
        let phi = self
            .builder
            .build_phi(shown, "")
            .map_err(|_| self.refuse("phi failed".into()))?;
        phi.add_incoming(&[(&there, there_bb), (&gone, gone_bb)]);
        self.drop_temporary_if_needed(key_reg)?;
        self.drop_temporary_if_needed(map_reg)?;
        Ok(phi.as_basic_value())
    }

    fn map_index(
        &mut self,
        base: lang_graph::Reg,
        key_reg: lang_graph::Reg,
        kind: Kind,
        dest: lang_graph::Reg,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let (_, v_k) = self.pair_of(base)?;
        let key = self.got(key_reg)?;
        let seek = self.map_find(base, key)?;
        let found = self.here()?;
        self.builder.position_at_end(seek.missing);
        let yes = self.context.bool_type().const_int(1, false);
        self.guard_with_details(yes, Reason::KeyNotFound, None, None)?;
        self.builder
            .build_unreachable()
            .map_err(|_| self.refuse("unreachable failed".into()))?;
        self.builder.position_at_end(found);
        let at = seek.value;
        self.map_slots.insert(dest.0, at);
        let elem = self.element(base, at, v_k, kind, dest)?;
        let by_address = self.handle_ref(dest)
            || (kind != v_k && kind == Kind::Handle);
        if !by_address {
            self.take_found(base, at, v_k, dest)?;
        }
        self.drop_temporary_if_needed(key_reg)?;
        self.drop_temporary_if_needed(base)?;
        Ok(elem)
    }

    fn map_has(
        &self,
        map_reg: lang_graph::Reg,
        key_reg: lang_graph::Reg,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let bool_t = self.context.bool_type();
        let key = self.got(key_reg)?;
        let seek = self.map_find(map_reg, key)?;
        let found = self.here()?;
        let func = self.function()?;
        let done = self.context.append_basic_block(func, "has");
        self.builder
            .build_unconditional_branch(done)
            .map_err(|_| self.refuse("branch failed".into()))?;
        self.builder.position_at_end(seek.missing);
        self.builder
            .build_unconditional_branch(done)
            .map_err(|_| self.refuse("branch failed".into()))?;
        self.builder.position_at_end(done);
        let phi = self
            .builder
            .build_phi(bool_t, "")
            .map_err(|_| self.refuse("phi failed".into()))?;
        phi.add_incoming(&[
            (&bool_t.const_int(1, false), found),
            (&bool_t.const_zero(), seek.missing),
        ]);
        self.drop_temporary_if_needed(key_reg)?;
        self.drop_temporary_if_needed(map_reg)?;
        Ok(phi.as_basic_value())
    }

    fn map_keys(
        &self,
        map_reg: lang_graph::Reg,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let i64_t = self.context.i64_type();
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let (k_k, v_k) = self.pair_of(map_reg)?;
        let k_size =
            u64::from(crate::kind_size(k_k, self.body.shapes));
        let step = k_size
            + u64::from(crate::kind_size(v_k, self.body.shapes));
        let hdr = self.got(map_reg)?.into_pointer_value();
        let (len, pairs) = self.header(hdr)?;
        let bytes = b
            .build_int_mul(len, i64_t.const_int(k_size, false), "")
            .map_err(|_| fit("mul failed"))?;
        let keys = self.alloc(bytes)?;
        let copy = bytes_symbol(self.context, self.module);
        self.each_index(len, &|i| {
            let from = b
                .build_int_mul(i, i64_t.const_int(step, false), "")
                .map_err(|_| fit("mul failed"))?;
            let to = b
                .build_int_mul(i, i64_t.const_int(k_size, false), "")
                .map_err(|_| fit("mul failed"))?;
            let src = self.byte_at(pairs, from)?;
            let dst = self.byte_at(keys, to)?;
            let size = i64_t.const_int(k_size, false);
            b.build_call(
                copy,
                &[dst.into(), src.into(), size.into()],
                "",
            )
            .map_err(|_| fit("copy failed"))?;
            Ok(())
        })?;
        self.new_header(len, len, keys).map(Into::into)
    }

    fn map_copy(
        &self,
        map_reg: lang_graph::Reg,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let (k_k, v_k) = self.pair_of(map_reg)?;
        let step = crate::kind_size(k_k, self.body.shapes)
            + crate::kind_size(v_k, self.body.shapes);
        let copy_fn = copy_list_symbol(self.context, self.module)
            .ok_or_else(|| {
                self.refuse("map copy did not fit".into())
            })?;
        let src = self.got(map_reg)?;
        let step =
            self.context.i64_type().const_int(u64::from(step), false);
        let call = self
            .builder
            .build_call(copy_fn, &[src.into(), step.into()], "")
            .map_err(|_| self.refuse("copy call failed".into()))?;
        match call.try_as_basic_value() {
            inkwell::values::ValueKind::Basic(v) => Ok(v),
            _ => Err(self.refuse("copy returned void".into())),
        }
    }
}

fn holds_decimal(form: &Form, shapes: &[crate::Shape]) -> bool {
    fn walk(
        f: &Form,
        shapes: &[crate::Shape],
        seen: &mut Vec<u32>,
    ) -> bool {
        let fields = |id: u32, seen: &mut Vec<u32>| {
            if seen.contains(&id) {
                return false;
            }
            seen.push(id);
            let Some(s) = shapes.get(id as usize) else {
                return false;
            };
            let cases = s.variants.iter().flat_map(|c| c.forms.iter());
            let all: Vec<&Form> =
                s.forms.iter().chain(cases).collect();
            all.into_iter().any(|f| walk(f, shapes, seen))
        };
        match f {
            Form::Decimal => true,
            Form::Record(id)
            | Form::Object(id)
            | Form::Variant(id) => fields(*id, seen),
            Form::List(inner) | Form::Maybe(inner) => {
                walk(inner, shapes, seen)
            }
            Form::Map(k, v) => {
                walk(k, shapes, seen) || walk(v, shapes, seen)
            }
            _ => false,
        }
    }
    walk(form, shapes, &mut Vec::new())
}

fn field_wise_key(kind: Kind, shapes: &[crate::Shape]) -> bool {
    match kind {
        Kind::Text | Kind::Int { .. } | Kind::Bool => true,
        Kind::Record(id) => {
            shapes.get(id as usize).map_or(false, |s| {
                s.fields
                    .iter()
                    .all(|&f| field_wise_key(f, shapes))
            })
        }
        _ => false,
    }
}

const NOT_COMPARED: &str =
    "equality of this value is not generated yet";

impl<'a, 'c> Writing<'a, 'c> {
    fn deep(
        &self,
        op: lang_tree::BinOp,
        reg: lang_graph::Reg,
    ) -> bool {
        use lang_tree::BinOp as B;
        if !matches!(op, B::Eq | B::Ne) {
            return false;
        }
        let flat = |k: &Kind| {
            matches!(k, Kind::Int { .. } | Kind::Bool | Kind::Text)
        };
        match self.body.forms.get(&reg.0) {
            Some(
                Form::Record(_)
                | Form::Object(_)
                | Form::List(_)
                | Form::Map(..)
                | Form::Range,
            ) => true,
            Some(Form::Maybe(inner)) => !matches!(
                **inner,
                Form::Int { .. }
                    | Form::Bool
                    | Form::Char
                    | Form::Cause
                    | Form::Resource
            ),
            Some(Form::Variant(id)) => {
                self.body.shapes.get(*id as usize).is_some_and(|s| {
                    s.variants.iter().any(|c| {
                        c.boxed.contains(&true)
                            || !c.fields.iter().all(flat)
                    })
                })
            }
            _ => false,
        }
    }

    fn deep_equal(
        &self,
        op: lang_tree::BinOp,
        left: lang_graph::Reg,
        right: lang_graph::Reg,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let fit = |_| self.refuse("equality did not fit".into());
        let form = self.body.forms.get(&left.0).ok_or_else(|| {
            self.refuse("compared form is unknown".into())
        })?;
        let kinds = (
            self.body.places.get(&left.0),
            self.body.places.get(&right.0),
        );
        if kinds.0 != kinds.1 {
            let says = "equality of these values is not generated yet";
            return Err(self.unsupported(says.into()));
        }
        let mut at = Vec::new();
        for reg in [left, right] {
            let value = self.got(reg)?;
            let slot = self.temp_slot(value.get_type())?;
            self.unaligned(self.builder.build_store(slot, value))?;
            at.push(slot);
        }
        let found = self.site.and_then(|(file, start, end)| {
            let why = Reason::ArithmeticOverflow;
            self.sites.index_of(file, start, end, why)
        });
        let site_idx = match found {
            Some(index) => index,
            None if holds_decimal(form, self.body.shapes) => {
                let why = "equality of decimal has no trap site";
                return Err(self.refuse(why.into()));
            }
            None => 0,
        };
        let site = self
            .context
            .i32_type()
            .const_int(u64::from(site_idx), false);
        let same = self.equal_at(at[0], at[1], form, site)?;
        match op {
            lang_tree::BinOp::Ne => {
                let differ = self.builder.build_not(same, "");
                Ok(differ.map_err(fit)?.into())
            }
            _ => Ok(same.into()),
        }
    }

    fn equal_at(
        &self,
        a: PointerValue<'c>,
        b: PointerValue<'c>,
        form: &Form,
        site: IntValue<'c>,
    ) -> Result<IntValue<'c>, Ungenerated> {
        let fit = |_| self.refuse("equality did not fit".into());
        let b_ = &self.builder;
        let ptr_t = self.context.ptr_type(AddressSpace::default());
        let loaded = |ty: BasicTypeEnum<'c>| {
            Ok::<_, Ungenerated>((
                self.load_at(a, 0, ty)?,
                self.load_at(b, 0, ty)?,
            ))
        };
        match form {
            Form::Int { .. }
            | Form::Bool
            | Form::Char
            | Form::Cause
            | Form::Addr(_)
            | Form::Resource => {
                let kind = form.kind().ok_or_else(|| {
                    self.refuse("form without kind".into())
                })?;
                let ty = shape_of(self.context, kind, self.body.shapes)
                    .ok_or_else(|| self.refuse("no type".into()))?;
                let (x, y) = loaded(ty)?;
                b_.build_int_compare(
                    IntPredicate::EQ,
                    x.into_int_value(),
                    y.into_int_value(),
                    "",
                )
                .map_err(fit)
            }
            Form::Float { bits } => {
                let ty = match bits {
                    32 => self.context.f32_type().into(),
                    _ => self.context.f64_type().into(),
                };
                let (x, y) = loaded(ty)?;
                b_.build_float_compare(
                    inkwell::FloatPredicate::OEQ,
                    x.into_float_value(),
                    y.into_float_value(),
                    "",
                )
                .map_err(fit)
            }
            Form::Text => {
                let (x, y) = loaded(ptr_t.into())?;
                let order = order_symbol(self.context, self.module);
                let got = b_
                    .build_call(order, &[x.into(), y.into()], "")
                    .map_err(fit)?;
                let inkwell::values::ValueKind::Basic(cmp) =
                    got.try_as_basic_value()
                else {
                    let why = "order returned void";
                    return Err(self.refuse(why.into()));
                };
                let zero = self.context.i64_type().const_zero();
                b_.build_int_compare(
                    IntPredicate::EQ,
                    cmp.into_int_value(),
                    zero,
                    "",
                )
                .map_err(fit)
            }
            Form::Range => {
                let ty = shape_of(
                    self.context,
                    Kind::Range,
                    self.body.shapes,
                )
                .ok_or_else(|| self.refuse("no range type".into()))?;
                let (x, y) = loaded(ty)?;
                let (x, y) =
                    (x.into_struct_value(), y.into_struct_value());
                let part = |v, no| {
                    b_.build_extract_value(v, no, "").map_err(fit)
                };
                let s_eq = b_
                    .build_int_compare(
                        IntPredicate::EQ,
                        part(x, 0)?.into_int_value(),
                        part(y, 0)?.into_int_value(),
                        "",
                    )
                    .map_err(fit)?;
                let e_eq = b_
                    .build_int_compare(
                        IntPredicate::EQ,
                        part(x, 1)?.into_int_value(),
                        part(y, 1)?.into_int_value(),
                        "",
                    )
                    .map_err(fit)?;
                let t_eq = b_
                    .build_int_compare(
                        IntPredicate::EQ,
                        part(x, 2)?.into_int_value(),
                        part(y, 2)?.into_int_value(),
                        "",
                    )
                    .map_err(fit)?;
                let both =
                    b_.build_and(s_eq, e_eq, "").map_err(fit)?;
                b_.build_and(both, t_eq, "").map_err(fit)
            }
            Form::Decimal => {
                let ty = shape_of(
                    self.context,
                    Kind::Decimal,
                    self.body.shapes,
                )
                .ok_or_else(|| self.refuse("no decimal type".into()))?;
                let (x, y) = loaded(ty)?;
                let (x, y) =
                    (x.into_struct_value(), y.into_struct_value());
                let u_of = |v| {
                    b_.build_extract_value(v, 0, "")
                        .map_err(fit)
                        .map(|v| v.into_int_value())
                };
                let s_of = |v| {
                    let byte = b_
                        .build_extract_value(v, 1, "")
                        .map_err(fit)?
                        .into_int_value();
                    b_.build_int_z_extend(
                        byte,
                        self.context.i32_type(),
                        "",
                    )
                    .map_err(fit)
                };
                let (au, asc) = (u_of(x)?, s_of(x)?);
                let (bu, bsc) = (u_of(y)?, s_of(y)?);
                let (aligned_a, aligned_b, _) =
                    self.dec_align_at((au, asc), (bu, bsc), site)?;
                b_.build_int_compare(
                    IntPredicate::EQ,
                    aligned_a,
                    aligned_b,
                    "",
                )
                .map_err(fit)
            }
            Form::View => {
                let ty = shape_of(
                    self.context,
                    Kind::View,
                    self.body.shapes,
                )
                .ok_or_else(|| self.refuse("no view type".into()))?;
                let (x, y) = loaded(ty)?;
                self.views_equal(
                    x.into_struct_value(),
                    y.into_struct_value(),
                )
            }
            Form::Hidden | Form::Closure => {
                Err(self.unsupported(NOT_COMPARED.into()))
            }
            _ => {
                let target = self.equal_fn(form)?;
                let got = b_
                    .build_call(
                        target,
                        &[a.into(), b.into(), site.into()],
                        "",
                    )
                    .map_err(fit)?;
                let inkwell::values::ValueKind::Basic(same) =
                    got.try_as_basic_value()
                else {
                    let why = "equal returned void";
                    return Err(self.refuse(why.into()));
                };
                Ok(same.into_int_value())
            }
        }
    }

    fn equal_fn(
        &self,
        form: &Form,
    ) -> Result<FunctionValue<'c>, Ungenerated> {
        let name = format!("lang_eq_{}", Self::form_name(form));
        if let Some(known) = self.module.get_function(&name) {
            return Ok(known);
        }
        let fit = |_| self.refuse("equality did not fit".into());
        let ptr_t = self.context.ptr_type(AddressSpace::default());
        let i32_t = self.context.i32_type();
        let bool_t = self.context.bool_type();
        let three = [ptr_t.into(), ptr_t.into(), i32_t.into()];
        let fn_t = bool_t.fn_type(&three, false);
        let func = self.module.add_function(
            &name,
            fn_t,
            Some(Linkage::Private),
        );
        let back = self.here()?;
        let entry = self.context.append_basic_block(func, "entry");
        let no = self.context.append_basic_block(func, "no");
        self.builder.position_at_end(no);
        self.builder
            .build_return(Some(&bool_t.const_zero()))
            .map_err(fit)?;
        self.builder.position_at_end(entry);
        let param_ptr = |n: u32| {
            func.get_nth_param(n)
                .map(|p| p.into_pointer_value())
                .ok_or_else(|| self.refuse("no address".into()))
        };
        let a = param_ptr(0)?;
        let b = param_ptr(1)?;
        let site = func
            .get_nth_param(2)
            .map(|p| p.into_int_value())
            .ok_or_else(|| self.refuse("no site".into()))?;
        let made = self
            .equal_body(a, b, form, no, site)
            .and_then(|_| {
                self.builder
                    .build_return(Some(&bool_t.const_int(1, false)))
                    .map(|_| ())
                    .map_err(fit)
            });
        self.builder.position_at_end(back);
        made.map(|_| func)
    }

    fn equal_boxed(
        &self,
        pa: PointerValue<'c>,
        pb: PointerValue<'c>,
        form: &Form,
        site: IntValue<'c>,
        unless: &dyn Fn(IntValue<'c>) -> Result<(), Ungenerated>,
    ) -> Result<(), Ungenerated> {
        let b = &self.builder;
        let fit = |_| self.refuse("equality did not fit".into());
        let i64_t = self.context.i64_type();
        let ptr_t = self.context.ptr_type(AddressSpace::default());
        let func = self.function()?;
        let wa = self.load_at(pa, 0, i64_t.into())?.into_int_value();
        let wb = self.load_at(pb, 0, i64_t.into())?.into_int_value();
        let one = i64_t.const_int(1, false);
        let ta = b.build_and(wa, one, "").map_err(fit)?;
        let tb = b.build_and(wb, one, "").map_err(fit)?;
        let any = b.build_or(ta, tb, "").map_err(fit)?;
        let tagged = b
            .build_int_compare(IntPredicate::NE, any, i64_t.const_zero(), "")
            .map_err(fit)?;
        let empty = self.context.append_basic_block(func, "eq_empty");
        let held = self.context.append_basic_block(func, "eq_held");
        let join = self.context.append_basic_block(func, "eq_join");
        b.build_conditional_branch(tagged, empty, held)
            .map_err(fit)?;
        b.position_at_end(empty);
        let both = b.build_and(ta, tb, "").map_err(fit)?;
        let same = b
            .build_int_compare(IntPredicate::NE, both, i64_t.const_zero(), "")
            .map_err(fit)?;
        unless(same)?;
        b.build_unconditional_branch(join).map_err(fit)?;
        b.position_at_end(held);
        let xa = b.build_int_to_ptr(wa, ptr_t, "").map_err(fit)?;
        let xb = b.build_int_to_ptr(wb, ptr_t, "").map_err(fit)?;
        unless(self.equal_at(xa, xb, form, site)?)?;
        b.build_unconditional_branch(join).map_err(fit)?;
        b.position_at_end(join);
        Ok(())
    }

    fn equal_body(
        &self,
        a: PointerValue<'c>,
        b: PointerValue<'c>,
        form: &Form,
        no: BasicBlock<'c>,
        site: IntValue<'c>,
    ) -> Result<(), Ungenerated> {
        let fit = |_| self.refuse("equality did not fit".into());
        let i64_t = self.context.i64_type();
        let ptr_t = self.context.ptr_type(AddressSpace::default());
        let shapes = self.body.shapes;
        let shape = |id: &u32| {
            shapes
                .get(*id as usize)
                .ok_or_else(|| self.refuse("unknown shape".into()))
        };
        let block = |what: &str| {
            let func = self.function()?;
            Ok::<_, Ungenerated>(
                self.context.append_basic_block(func, what),
            )
        };
        let equal_ints = |x: IntValue<'c>, y: IntValue<'c>| {
            self.builder
                .build_int_compare(IntPredicate::EQ, x, y, "")
                .map_err(fit)
        };
        let unless = |same: IntValue<'c>| {
            let go = block("same")?;
            self.builder
                .build_conditional_branch(same, go, no)
                .map_err(fit)?;
            self.builder.position_at_end(go);
            Ok::<_, Ungenerated>(())
        };
        let at = |base: PointerValue<'c>, off: IntValue<'c>| {
            self.byte_at(base, off)
        };
        let fields = |a: PointerValue<'c>,
                      b: PointerValue<'c>,
                      kinds: &[Kind],
                      forms: &[Form],
                      boxed: &[bool]| {
            let mut off = 0u64;
            let parts = kinds.iter().zip(forms).enumerate();
            for (no, (kind, form)) in parts {
                let o = i64_t.const_int(off, false);
                let (pa, pb) = (at(a, o)?, at(b, o)?);
                if boxed.get(no) == Some(&true) {
                    self.equal_boxed(pa, pb, form, site, &unless)?;
                } else {
                    unless(self.equal_at(pa, pb, form, site)?)?;
                }
                off += u64::from(crate::kind_size(*kind, shapes));
            }
            Ok::<_, Ungenerated>(())
        };
        let handles = || {
            Ok::<_, Ungenerated>((
                self.load_at(a, 0, ptr_t.into())?.into_pointer_value(),
                self.load_at(b, 0, ptr_t.into())?.into_pointer_value(),
            ))
        };
        match form {
            Form::Record(id) => {
                let s = shape(id)?;
                fields(a, b, &s.fields, &s.forms, &s.boxed)
            }
            Form::Object(id) => {
                let s = shape(id)?;
                let (x, y) = handles()?;
                fields(x, y, &s.fields, &s.forms, &[])
            }
            Form::Variant(id) => {
                let s = shape(id)?;
                let tag_t = crate::tag_type(self.context, s);
                let skip = crate::tag_bytes(s);
                let tag = match skip {
                    0 => tag_t.const_zero(),
                    _ => {
                        let x = self.load_at(a, 0, tag_t.into())?;
                        let y = self.load_at(b, 0, tag_t.into())?;
                        let tag = x.into_int_value();
                        unless(equal_ints(tag, y.into_int_value())?)?;
                        tag
                    }
                };
                let done = block("compared")?;
                let mut arms = Vec::new();
                for (n, case) in s.variants.iter().enumerate() {
                    if !case.fields.is_empty() {
                        let want = tag_t.const_int(n as u64, false);
                        arms.push((want, block("case")?, case));
                    }
                }
                let pairs: Vec<_> =
                    arms.iter().map(|(w, bb, _)| (*w, *bb)).collect();
                self.builder
                    .build_switch(tag, done, &pairs)
                    .map_err(fit)?;
                let skip = i64_t.const_int(u64::from(skip), false);
                for (_, arm, case) in arms {
                    self.builder.position_at_end(arm);
                    fields(
                        at(a, skip)?,
                        at(b, skip)?,
                        &case.fields,
                        &case.forms,
                        &case.boxed,
                    )?;
                    self.builder
                        .build_unconditional_branch(done)
                        .map_err(fit)?;
                }
                self.builder.position_at_end(done);
                Ok(())
            }
            Form::Maybe(inner) => {
                let bool_t = self.context.bool_type();
                let x = self.load_at(a, 0, bool_t.into())?;
                let y = self.load_at(b, 0, bool_t.into())?;
                let flag = x.into_int_value();
                unless(equal_ints(flag, y.into_int_value())?)?;
                let there = block("there")?;
                let done = block("compared")?;
                self.builder
                    .build_conditional_branch(flag, there, done)
                    .map_err(fit)?;
                self.builder.position_at_end(there);
                let one = i64_t.const_int(1, false);
                let (x, y) = (at(a, one)?, at(b, one)?);
                unless(self.equal_at(x, y, inner, site)?)?;
                self.builder
                    .build_unconditional_branch(done)
                    .map_err(fit)?;
                self.builder.position_at_end(done);
                Ok(())
            }
            Form::List(item) => {
                let kind = item.kind().ok_or_else(|| {
                    self.unsupported(NOT_COMPARED.into())
                })?;
                let step = u64::from(crate::kind_size(kind, shapes));
                let (x, y) = handles()?;
                let (len, xs) = self.header(x)?;
                let (other, ys) = self.header(y)?;
                unless(equal_ints(len, other)?)?;
                let step = i64_t.const_int(step, false);
                self.each_index(len, &|i| {
                    let off = self
                        .builder
                        .build_int_mul(i, step, "")
                        .map_err(fit)?;
                    let (p, q) = (at(xs, off)?, at(ys, off)?);
                    unless(self.equal_at(p, q, item, site)?)
                })
            }
            Form::Map(k, v) => {
                let width = |f: &Form| {
                    let size =
                        |k| u64::from(crate::kind_size(k, shapes));
                    f.kind().map(size).ok_or_else(|| {
                        self.unsupported(NOT_COMPARED.into())
                    })
                };
                let ks = width(k)?;
                let step = i64_t.const_int(ks + width(v)?, false);
                let key = i64_t.const_int(ks, false);
                let (x, y) = handles()?;
                let (len, xs) = self.header(x)?;
                let (other, ys) = self.header(y)?;
                unless(equal_ints(len, other)?)?;
                let bool_t = self.context.bool_type();
                let nth = |n| self.builder.build_int_mul(n, step, "");
                self.each_index(len, &|i| {
                    let pa = at(xs, nth(i).map_err(fit)?)?;
                    let found = self.temp_slot(bool_t.into())?;
                    self.builder
                        .build_store(found, bool_t.const_zero())
                        .map_err(fit)?;
                    self.each_index(other, &|j| {
                        let pb = at(ys, nth(j).map_err(fit)?)?;
                        let hit = block("key")?;
                        let skip = block("next")?;
                        self.builder
                            .build_conditional_branch(
                                self.equal_at(pa, pb, k, site)?,
                                hit,
                                skip,
                            )
                            .map_err(fit)?;
                        self.builder.position_at_end(hit);
                        let yes = bool_t.const_int(1, false);
                        self.builder
                            .build_store(found, yes)
                            .map_err(fit)?;
                        let (va, vb) = (at(pa, key)?, at(pb, key)?);
                        unless(self.equal_at(va, vb, v, site)?)?;
                        self.builder
                            .build_unconditional_branch(skip)
                            .map_err(fit)?;
                        self.builder.position_at_end(skip);
                        Ok(())
                    })?;
                    let got = self
                        .builder
                        .build_load(bool_t, found, "")
                        .map_err(fit)?;
                    unless(got.into_int_value())
                })
            }
            _ => Err(self.unsupported(NOT_COMPARED.into())),
        }
    }
}

impl<'a, 'c> Writing<'a, 'c> {
    fn show_at(
        &self,
        at: PointerValue<'c>,
        form: &Form,
        depth: Depth,
    ) -> Result<(), Ungenerated> {
        match form {
            Form::Int { .. }
            | Form::Bool
            | Form::Char
            | Form::Text
            | Form::Cause
            | Form::Resource
            | Form::Addr(_)
            | Form::Float { .. }
            | Form::Decimal => {
                let kind = form.kind().ok_or_else(|| {
                    self.refuse("form without kind".into())
                })?;
                let ty = shape_of(self.context, kind, self.body.shapes)
                    .ok_or_else(|| self.refuse("no type".into()))?;
                let value = self.load_at(at, 0, ty)?;
                self.show_scalar(value, form, depth)
            }
            Form::Closure => self.write_text_literal("<function>"),
            Form::Hidden | Form::Maybe(_) | Form::View => {
                Err(self.unsupported(
                    "print of this type is not generated".into(),
                ))
            }
            _ => {
                let target = self.show_fn(form)?;
                let ptr_t =
                    self.context.ptr_type(AddressSpace::default());
                let sink =
                    self.sink.get().unwrap_or(ptr_t.const_null());
                self.builder
                    .build_call(target, &[at.into(), sink.into()], "")
                    .map_err(|_| self.refuse("show failed".into()))?;
                Ok(())
            }
        }
    }

    fn form_name(form: &Form) -> String {
        match form {
            Form::Int { bits, signed: true } => format!("i{bits}"),
            Form::Int { bits, signed: false } => format!("u{bits}"),
            Form::Bool => "b".into(),
            Form::Char => "c".into(),
            Form::Text => "t".into(),
            Form::Range => "g".into(),
            Form::Record(id) => format!("r{id}"),
            Form::Variant(id) => format!("v{id}"),
            Form::Object(id) => format!("o{id}"),
            Form::List(item) => format!("l{}", Self::form_name(item)),
            Form::Map(k, v) => format!(
                "m{}_{}",
                Self::form_name(k),
                Self::form_name(v)
            ),
            Form::Cause => "w".into(),
            Form::Resource => "z".into(),
            Form::Addr(name) => format!("a{}_{name}", name.len()),
            Form::Float { bits } => format!("f{bits}"),
            Form::Decimal => "e".into(),
            Form::Maybe(inner) => {
                format!("q{}", Self::form_name(inner))
            }
            Form::View => "s".into(),
            Form::Hidden => "h".into(),
            Form::Closure => "c".into(),
        }
    }

    fn show_fn(
        &self,
        form: &Form,
    ) -> Result<FunctionValue<'c>, Ungenerated> {
        let name = format!("lang_show_{}", Self::form_name(form));
        if let Some(known) = self.module.get_function(&name) {
            return Ok(known);
        }
        let ptr_t = self.context.ptr_type(AddressSpace::default());
        let fn_t = self
            .context
            .void_type()
            .fn_type(&[ptr_t.into(), ptr_t.into()], false);
        let func = self.module.add_function(
            &name,
            fn_t,
            Some(Linkage::Private),
        );
        let back = self.here()?;
        let entry = self.context.append_basic_block(func, "entry");
        self.builder.position_at_end(entry);
        let at = func
            .get_nth_param(0)
            .ok_or_else(|| self.refuse("no address".into()))?
            .into_pointer_value();
        let sink = func
            .get_nth_param(1)
            .ok_or_else(|| self.refuse("no sink".into()))?
            .into_pointer_value();
        let before = self.sink.replace(Some(sink));
        let made = self.show_body(at, form).and_then(|_| {
            self.builder
                .build_return(None)
                .map(|_| ())
                .map_err(|_| self.refuse("return failed".into()))
        });
        self.sink.set(before);
        self.builder.position_at_end(back);
        made.map(|_| func)
    }

    fn show_body(
        &self,
        at: PointerValue<'c>,
        form: &Form,
    ) -> Result<(), Ungenerated> {
        let i64_t = self.context.i64_type();
        let ptr_t = self.context.ptr_type(AddressSpace::default());
        let shapes = self.body.shapes;
        let shape = |id: &u32| {
            shapes
                .get(*id as usize)
                .ok_or_else(|| self.refuse("unknown shape".into()))
        };
        match form {
            Form::Range => {
                let ty = shape_of(self.context, Kind::Range, shapes)
                    .ok_or_else(|| {
                    self.refuse("no range type".into())
                })?;
                let range = self.load_at(at, 0, ty)?;
                self.show_range(range.into_struct_value())
            }
            Form::Record(id) => {
                let s = shape(id)?;
                self.show_fields(
                    at,
                    &s.name,
                    &s.field_names,
                    &s.fields,
                    &s.forms,
                )
            }
            Form::Object(id) => {
                let s = shape(id)?;
                let block = self.load_at(at, 0, ptr_t.into())?;
                self.show_fields(
                    block.into_pointer_value(),
                    &s.name,
                    &s.field_names,
                    &s.fields,
                    &s.forms,
                )
            }
            Form::Variant(id) => self.show_variant(at, shape(id)?),
            Form::List(item) => {
                let kind = item.kind().ok_or_else(|| {
                    self.unsupported(
                        "print of this type is not generated".into(),
                    )
                })?;
                let step = u64::from(crate::kind_size(kind, shapes));
                let hdr = self.load_at(at, 0, ptr_t.into())?;
                let (len, items) =
                    self.header(hdr.into_pointer_value())?;
                self.write_text_literal("[")?;
                self.each_index(len, &|i| {
                    self.comma_after_first(i, ", ")?;
                    let off = self
                        .builder
                        .build_int_mul(
                            i,
                            i64_t.const_int(step, false),
                            "",
                        )
                        .map_err(|_| {
                            self.refuse("mul failed".into())
                        })?;
                    self.show_at(
                        self.byte_at(items, off)?,
                        item,
                        Depth::Inside,
                    )
                })?;
                self.write_text_literal("]")
            }
            Form::Map(k, v) => {
                let missing = || {
                    self.unsupported(
                        "print of this type is not generated".into(),
                    )
                };
                let ks = crate::kind_size(
                    k.kind().ok_or_else(missing)?,
                    shapes,
                );
                let vs = crate::kind_size(
                    v.kind().ok_or_else(missing)?,
                    shapes,
                );
                let step = u64::from(ks + vs);
                let hdr = self.load_at(at, 0, ptr_t.into())?;
                let (len, pairs) =
                    self.header(hdr.into_pointer_value())?;
                self.write_text_literal("Map {")?;
                self.each_index(len, &|i| {
                    self.comma_after_first(i, ",")?;
                    self.write_text_literal(" ")?;
                    let off = self
                        .builder
                        .build_int_mul(
                            i,
                            i64_t.const_int(step, false),
                            "",
                        )
                        .map_err(|_| {
                            self.refuse("mul failed".into())
                        })?;
                    let pair = self.byte_at(pairs, off)?;
                    self.show_at(pair, k, Depth::Inside)?;
                    self.write_text_literal(" = ")?;
                    let value = self.byte_at(
                        pair,
                        i64_t.const_int(u64::from(ks), false),
                    )?;
                    self.show_at(value, v, Depth::Inside)
                })?;
                self.comma_after_first(len, " ")?;
                self.write_text_literal("}")
            }
            _ => Err(self.refuse("not a composite form".into())),
        }
    }

    fn show_fields(
        &self,
        at: PointerValue<'c>,
        name: &str,
        names: &[String],
        kinds: &[Kind],
        forms: &[Form],
    ) -> Result<(), Ungenerated> {
        let i64_t = self.context.i64_type();
        let name = name.split('<').next().unwrap_or(name);
        self.write_text_literal(&format!("{name} {{ "))?;
        let mut off = 0u64;
        for (i, ((f_name, kind), form)) in
            names.iter().zip(kinds).zip(forms).enumerate()
        {
            if i > 0 {
                self.write_text_literal(", ")?;
            }
            self.write_text_literal(&format!("{f_name} = "))?;
            let place = self.byte_at(at, i64_t.const_int(off, false))?;
            self.show_at(place, form, Depth::Inside)?;
            off +=
                u64::from(crate::kind_size(*kind, self.body.shapes));
        }
        self.write_text_literal(" }")
    }

    fn show_variant(
        &self,
        at: PointerValue<'c>,
        shape: &crate::Shape,
    ) -> Result<(), Ungenerated> {
        let i64_t = self.context.i64_type();
        let tag_t = crate::tag_type(self.context, shape);
        let skip = crate::tag_bytes(shape);
        let tag = match skip {
            0 => tag_t.const_zero(),
            _ => self.load_at(at, 0, tag_t.into())?.into_int_value(),
        };
        let func = self.function()?;
        let done = self.context.append_basic_block(func, "shown");
        let named = self.context.append_basic_block(func, "named");
        let mut cases = Vec::new();
        for (no, case) in shape.variants.iter().enumerate() {
            if case.fields.is_empty() {
                continue;
            }
            let arm = self.context.append_basic_block(func, "case");
            let want = tag_t.const_int(no as u64, false);
            cases.push((want, arm, case));
        }
        let pairs: Vec<_> =
            cases.iter().map(|(w, b, _)| (*w, *b)).collect();
        self.builder
            .build_switch(tag, named, &pairs)
            .map_err(|_| self.refuse("switch failed".into()))?;
        for (_, arm, case) in cases {
            self.builder.position_at_end(arm);
            let full = format!("{}::{}", shape.name, case.name);
            let skip = i64_t.const_int(u64::from(skip), false);
            let data = self.byte_at(at, skip)?;
            self.show_fields(
                data,
                &full,
                &case.field_names,
                &case.fields,
                &case.forms,
            )?;
            self.builder
                .build_unconditional_branch(done)
                .map_err(|_| self.refuse("branch failed".into()))?;
        }
        self.builder.position_at_end(named);
        let name = self.variant_name(shape, tag)?;
        self.put_text(name)?;
        self.builder
            .build_unconditional_branch(done)
            .map_err(|_| self.refuse("branch failed".into()))?;
        self.builder.position_at_end(done);
        Ok(())
    }

    fn variant_name(
        &self,
        shape: &crate::Shape,
        tag: IntValue<'c>,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let ptr_t = self.context.ptr_type(AddressSpace::default());
        let i64_t = self.context.i64_type();
        let symbol = format!("lang_names.{}", shape.name);
        let count = shape.variants.len() as u32;
        let table_t = ptr_t.array_type(count);
        let table = match self.module.get_global(&symbol) {
            Some(known) => known,
            None => {
                let mut names = Vec::new();
                for case in &shape.variants {
                    let full = format!("{}::{}", shape.name, case.name);
                    names.push(
                        self.text_constant(&full)?.into_pointer_value(),
                    );
                }
                let global =
                    self.module.add_global(table_t, None, &symbol);
                global.set_linkage(Linkage::Private);
                global.set_constant(true);
                global.set_initializer(&ptr_t.const_array(&names));
                global
            }
        };
        let at = self
            .builder
            .build_int_z_extend(tag, i64_t, "")
            .map_err(|_| self.refuse("extend failed".into()))?;
        let slot = unsafe {
            self.builder
                .build_gep(
                    table_t,
                    table.as_pointer_value(),
                    &[i64_t.const_zero(), at],
                    "",
                )
                .map_err(|_| self.refuse("gep failed".into()))?
        };
        self.builder
            .build_load(ptr_t, slot, "")
            .map_err(|_| self.refuse("load failed".into()))
    }

    fn comma_after_first(
        &self,
        i: IntValue<'c>,
        comma: &str,
    ) -> Result<(), Ungenerated> {
        let func = self.function()?;
        let put = self.context.append_basic_block(func, "comma");
        let go = self.context.append_basic_block(func, "go");
        let first = self
            .builder
            .build_int_compare(
                IntPredicate::EQ,
                i,
                self.context.i64_type().const_zero(),
                "",
            )
            .map_err(|_| self.refuse("compare failed".into()))?;
        self.builder
            .build_conditional_branch(first, go, put)
            .map_err(|_| self.refuse("branch failed".into()))?;
        self.builder.position_at_end(put);
        self.write_text_literal(comma)?;
        self.builder
            .build_unconditional_branch(go)
            .map_err(|_| self.refuse("branch failed".into()))?;
        self.builder.position_at_end(go);
        Ok(())
    }

    fn show_range(
        &self,
        range: inkwell::values::StructValue<'c>,
    ) -> Result<(), Ungenerated> {
        let part = |no: u32| {
            self.builder
                .build_extract_value(range, no, "")
                .map(|v| v.into_int_value())
                .map_err(|_| self.refuse("extract failed".into()))
        };
        let (start, end, open) = (part(0)?, part(1)?, part(2)?);
        self.put_int(start)?;
        self.write_text_literal("..")?;
        let func = self.function()?;
        let closed = self.context.append_basic_block(func, "closed");
        let done = self.context.append_basic_block(func, "ranged");
        self.builder
            .build_conditional_branch(open, done, closed)
            .map_err(|_| self.refuse("branch failed".into()))?;
        self.builder.position_at_end(closed);
        self.put_int(end)?;
        self.builder
            .build_unconditional_branch(done)
            .map_err(|_| self.refuse("branch failed".into()))?;
        self.builder.position_at_end(done);
        Ok(())
    }
}

impl<'a, 'c> Writing<'a, 'c> {
    fn own_method(
        &self,
        base: lang_graph::Reg,
        name: &str,
    ) -> Option<String> {
        let shape_id = match self.body.places.get(&base.0)? {
            Kind::Record(id) | Kind::Variant(id) => *id,
            Kind::Handle => *self.body.handle_shapes.get(&base.0)?,
            _ => return None,
        };
        let shape = self.body.shapes.get(shape_id as usize)?;
        let callee = format!("{}.{name}", shape.name);
        self.module.get_function(&callee).map(|_| callee)
    }

    fn user_method_call(
        &self,
        base: lang_graph::Reg,
        name: &str,
        args: &[lang_graph::Reg],
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let base_k =
            self.body.places.get(&base.0).copied().ok_or_else(
                || self.refuse("base place has no kind".into()),
            )?;
        let type_name = match base_k {
            Kind::Record(id) => {
                let shape =
                    self.body.shapes.get(id as usize).ok_or_else(
                        || self.refuse("unknown shape".into()),
                    )?;
                shape.name.clone()
            }
            Kind::Handle => {
                let shape_id = self
                    .body
                    .handle_shapes
                    .get(&base.0)
                    .copied()
                    .ok_or_else(|| {
                        self.unsupported(format!(
                            "method {name} on handle without shape"
                        ))
                    })?;
                let shape = self
                    .body
                    .shapes
                    .get(shape_id as usize)
                    .ok_or_else(|| {
                        self.refuse("unknown shape".into())
                    })?;
                shape.name.clone()
            }
            _ => {
                return Err(self.unsupported(format!(
                    "method {name} on this value"
                )));
            }
        };
        let callee = format!("{type_name}.{name}");
        self.call(&callee, Some(self.got(base)?), args)
    }

    fn optional_stop(
        &self,
        base: lang_graph::Reg,
        args: &[lang_graph::Reg],
        kind: Kind,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let [message] = args else {
            return Err(self.refuse("or_stop takes one value".into()));
        };
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let whole = self.got(base)?.into_struct_value();
        let full = b
            .build_extract_value(whole, 0, "")
            .map_err(|_| fit("flag did not fit"))?
            .into_int_value();
        let empty =
            b.build_not(full, "").map_err(|_| fit("not failed"))?;
        let handle = self.got(*message)?.into_pointer_value();
        let text = self.unmark(handle)?;
        let wide = self.context.i64_type();
        let len = b
            .build_load(wide, text, "")
            .map_err(|_| fit("text length did not fit"))?
            .into_int_value();
        let at = b
            .build_ptr_to_int(text, wide, "")
            .map_err(|_| fit("ptrtoint failed"))?;
        let bytes = b
            .build_int_add(at, wide.const_int(8, false), "")
            .map_err(|_| fit("add did not fit"))?;
        let maybe = *self.body.places.get(&base.0).ok_or_else(|| {
            self.refuse("or_stop base has no kind".into())
        })?;
        self.guard_because(
            empty,
            Reason::ExpectationFailed,
            Some(bytes),
            Some(len),
            Some((whole.into(), maybe)),
        )?;
        self.held(base, kind)
    }

    fn optional_or(
        &self,
        base: lang_graph::Reg,
        args: &[lang_graph::Reg],
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let fallback_reg = args.first().ok_or_else(|| {
            self.refuse(".or requires 1 argument".into())
        })?;
        let inner = match self.body.places.get(&base.0) {
            Some(Kind::Maybe(inner)) => inner.to_kind(),
            _ => {
                return Err(self.refuse("base is not optional".into()));
            }
        };
        let flag = self.part(base, 0)?.into_int_value();
        let unwrapped = self.held(base, inner)?;
        let fallback = self.got(*fallback_reg)?;
        let spare = self
            .body
            .held_places
            .get(&fallback_reg.0)
            .cloned()
            .unwrap_or(Held::Flat);
        let spare = if spare != Held::Flat && self.owned(*fallback_reg)
        {
            spare
        } else {
            Held::Flat
        };
        if spare != Held::Flat && !self.owned(base) {
            let made = (unwrapped, fallback);
            return self.or_copied(flag, made, &spare, args);
        }
        if spare != Held::Flat {
            let func = self.function()?;
            let drop = self.context.append_basic_block(func, "spare");
            let go = self.context.append_basic_block(func, "kept");
            self.builder
                .build_conditional_branch(flag, drop, go)
                .map_err(|_| self.refuse("branch failed".into()))?;
            self.builder.position_at_end(drop);
            self.drop_held_value(fallback, &spare)?;
            self.builder
                .build_unconditional_branch(go)
                .map_err(|_| self.refuse("branch failed".into()))?;
            self.builder.position_at_end(go);
        }
        self.builder
            .build_select(flag, unwrapped, fallback, "")
            .map_err(|_| self.refuse("select failed".into()))
    }

    fn or_copied(
        &self,
        flag: IntValue<'c>,
        (found, spare): (BasicValueEnum<'c>, BasicValueEnum<'c>),
        held: &Held,
        args: &[lang_graph::Reg],
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let step =
            args.first().and_then(|r| self.or_copy_step(*r, held));
        let Some(step) = step else {
            let says = "`.or` with a default of its own \
                        over a borrowed value";
            return Err(self.unsupported(says.into()));
        };
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let copy_fn = copy_list_symbol(self.context, self.module)
            .ok_or_else(|| fit("list copy did not fit"))?;
        let func = self.function()?;
        let here = self.here()?;
        let take = self.context.append_basic_block(func, "copied");
        let go = self.context.append_basic_block(func, "kept");
        b.build_conditional_branch(flag, take, go)
            .map_err(|_| fit("branch failed"))?;
        b.position_at_end(take);
        let copy = if matches!(held, Held::Text | Held::Maybe(_)) {
            self.copy_held(found, held)?
        } else {
            let step = self.context.i64_type().const_int(step, false);
            b.build_call(copy_fn, &[found.into(), step.into()], "")
                .map_err(|_| fit("copy call failed"))?
                .try_as_basic_value()
                .basic()
                .ok_or_else(|| fit("copy returned void"))?
        };
        self.drop_held_value(spare, held)?;
        let taken = self.here()?;
        b.build_unconditional_branch(go)
            .map_err(|_| fit("branch failed"))?;
        b.position_at_end(go);
        let got = b
            .build_phi(spare.get_type(), "")
            .map_err(|_| fit("phi failed"))?;
        got.add_incoming(&[(&copy, taken), (&spare, here)]);
        Ok(got.as_basic_value())
    }

    fn or_copy_step(
        &self,
        spare: lang_graph::Reg,
        held: &Held,
    ) -> Option<u64> {
        if !self.owned(spare) {
            return None;
        }
        let size = |k: Kind| crate::kind_size(k, self.body.shapes);
        match held {
            Held::Text => Some(0),
            Held::Maybe(inner) if **inner == Held::Text => Some(0),
            Held::List(_, item) if **item == Held::Flat => {
                let kind = *self.body.list_types.get(&spare.0)?;
                Some(u64::from(size(kind)))
            }
            Held::Map(k, v, kh, vh)
                if **kh == Held::Flat && **vh == Held::Flat =>
            {
                Some(u64::from(size(*k) + size(*v)))
            }
            _ => None,
        }
    }

    fn computed(
        &self,
        name: &str,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let target = self.module.get_function(name).ok_or_else(|| {
            let why = format!("function {name} is not in the module");
            self.unsupported(why)
        })?;
        let answered = self
            .builder
            .build_call(target, &[], "")
            .map_err(|_| self.refuse("call did not fit".into()))?;
        match answered.try_as_basic_value() {
            inkwell::values::ValueKind::Basic(got) => Ok(got),
            inkwell::values::ValueKind::Instruction(_) => {
                Err(self.refuse("a default gave no value".into()))
            }
        }
    }

    fn const_val(
        &self,
        lit: &crate::ConstLit,
        kind: Kind,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        match lit {
            crate::ConstLit::Bool(b) => {
                let v = self.context.bool_type().const_int(
                    if *b { 1 } else { 0 },
                    false,
                );
                Ok(v.into())
            }
            crate::ConstLit::Int(n) => {
                let shown = shape_of(
                    self.context,
                    kind,
                    self.body.shapes,
                )
                .ok_or_else(|| {
                    self.refuse("int kind did not fit".into())
                })?;
                let whole = shown.into_int_type();
                Ok(whole.const_int(*n as u64, true).into())
            }
            crate::ConstLit::Char(c) => {
                let v = self
                    .context
                    .i32_type()
                    .const_int(*c as u64, false);
                Ok(v.into())
            }
            crate::ConstLit::Decimal(units, scale) => {
                self.dec_const(*units, *scale)
            }
            crate::ConstLit::Float(v) => {
                let shapes = self.body.shapes;
                let shown = shape_of(self.context, kind, shapes)
                    .ok_or_else(|| {
                        self.refuse("float kind did not fit".into())
                    })?;
                Ok(shown.into_float_type().const_float(*v).into())
            }
            crate::ConstLit::Text(s) => self.text_constant(s),
            crate::ConstLit::Empty => self.constant("empty", kind),
            crate::ConstLit::NewList => self.list_literal(&[], kind),
            crate::ConstLit::NewMap => self.map_literal(),
            crate::ConstLit::Call(name) => self.computed(name),
            crate::ConstLit::Some(inner) => {
                let inner_k = match kind {
                    Kind::Maybe(inner_k) => inner_k.to_kind(),
                    _ => {
                        return Err(
                            self.refuse("not maybe kind".into())
                        );
                    }
                };
                let val = self.const_val(inner, inner_k)?;
                let yes = self.context.bool_type().const_int(1, false);
                self.optional_value(kind, yes, Some(val), None)
            }
            crate::ConstLit::Record(id, fields) => {
                let shape =
                    self.body.shapes.get(*id as usize).ok_or_else(
                        || self.refuse("unknown shape".into()),
                    )?;
                let struct_ty = shape_of(
                    self.context,
                    Kind::Record(*id),
                    self.body.shapes,
                )
                .ok_or_else(|| self.refuse("struct ty failed".into()))?
                .into_struct_type();
                let mut parts = Vec::new();
                for (i, f_lit) in fields.iter().enumerate() {
                    let f_k = shape.fields[i];
                    parts.push(self.const_val(f_lit, f_k)?);
                }
                let mut val = struct_ty.get_undef();
                for (i, part) in parts.into_iter().enumerate() {
                    val = self
                        .builder
                        .build_insert_value(val, part, i as u32, "")
                        .map_err(|_| {
                            self.refuse(
                                "insert const field failed".into(),
                            )
                        })?
                        .into_struct_value();
                }
                Ok(val.into())
            }
            crate::ConstLit::Variant(id, var_idx, fields) => {
                let shape =
                    self.body.shapes.get(*id as usize).ok_or_else(
                        || self.refuse("unknown shape".into()),
                    )?;
                let var_case = &shape.variants[*var_idx as usize];
                let shown = shape_of(
                    self.context,
                    Kind::Variant(*id),
                    self.body.shapes,
                )
                .ok_or_else(|| {
                    self.refuse("variant ty failed".into())
                })?
                .into_struct_type();
                let mut v = shown.const_zero();
                if crate::tag_bytes(shape) > 0 {
                    let tag_val = crate::tag_type(self.context, shape)
                        .const_int(*var_idx as u64, false);
                    v = self
                        .builder
                        .build_insert_value(v, tag_val, 0, "")
                        .map_err(|_| {
                            self.refuse(
                                "insert variant tag failed".into(),
                            )
                        })?
                        .into_struct_value();
                }
                self.unaligned(
                    self.builder.build_store(self.scratch, v),
                )?;
                if shape.payload_bytes > 0 {
                    let fit = |why: &str| self.refuse(why.into());
                    let b = &self.builder;
                    let shapes = self.body.shapes;
                    let scratch = self.scratch;
                    let data = crate::payload_field(shape);
                    let payload_ptr = b
                        .build_struct_gep(shown, scratch, data, "")
                        .map_err(|_| fit("gep payload failed"))?;
                    let mut offset = 0u64;
                    for (i, f_lit) in fields.iter().enumerate() {
                        let f_k = var_case.fields[i];
                        let f_val = self.const_val(f_lit, f_k)?;
                        shape_of(self.context, f_k, shapes)
                            .ok_or_else(|| fit("field ty failed"))?;
                        let i64_t = self.context.i64_type();
                        let f_ptr = unsafe {
                            b.build_gep(
                                self.context.i8_type(),
                                payload_ptr,
                                &[i64_t.const_int(offset, false)],
                                "",
                            )
                        }
                        .map_err(|_| fit("gep field failed"))?;
                        self.unaligned(b.build_store(f_ptr, f_val))?;
                        let size = crate::kind_size(f_k, shapes);
                        offset += u64::from(size);
                    }
                }
                let loaded = self
                    .builder
                    .build_load(shown, self.scratch, "")
                    .map_err(|_| {
                        self.refuse("load variant failed".into())
                    })?;
                Ok(loaded)
            }
        }
    }
}

fn arena_globals<'c>(
    context: &'c Context,
    module: &Module<'c>,
) -> (PointerValue<'c>, PointerValue<'c>) {
    let ptr_t = context.ptr_type(AddressSpace::default());
    let i64_t = context.i64_type();
    let top = module.get_global("lang_arena_top").unwrap_or_else(|| {
        let g = module.add_global(ptr_t, None, "lang_arena_top");
        g.set_initializer(&ptr_t.const_null());
        g.set_linkage(Linkage::Private);
        g
    });
    let next = module.get_global("lang_arena_next").unwrap_or_else(|| {
        let g = module.add_global(i64_t, None, "lang_arena_next");
        g.set_initializer(&i64_t.const_zero());
        g.set_linkage(Linkage::Private);
        g
    });
    (top.as_pointer_value(), next.as_pointer_value())
}

fn arena_record<'c>(context: &'c Context) -> StructType<'c> {
    let ptr_t = context.ptr_type(AddressSpace::default());
    let i64_t = context.i64_type();
    context.struct_type(
        &[
            i64_t.into(),
            ptr_t.into(),
            i64_t.into(),
            i64_t.into(),
            ptr_t.into(),
            ptr_t.into(),
            i64_t.into(),
            ptr_t.into(),
        ],
        false,
    )
}

fn is_textish(item: Kind) -> bool {
    matches!(item, Kind::Text | Kind::Maybe(Inner::Text))
}

fn textish_held(item: Kind) -> Held {
    match item {
        Kind::Text => Held::Text,
        _ => Held::Maybe(Box::new(Held::Text)),
    }
}

fn arena_texts_symbol<'c>(
    context: &'c Context,
    module: &Module<'c>,
) -> Option<FunctionValue<'c>> {
    const NAME: &str = "lang_arena_texts_free";
    if let Some(known) = module.get_function(NAME) {
        return Some(known);
    }
    let ptr_t = context.ptr_type(AddressSpace::default());
    let fn_t = context.void_type().fn_type(&[ptr_t.into()], false);
    let func = module.add_function(NAME, fn_t, Some(Linkage::Private));
    let free_fn = freeing_symbol(context, module);
    let b = context.create_builder();
    let entry = context.append_basic_block(func, "entry");
    let look = context.append_basic_block(func, "look");
    let step = context.append_basic_block(func, "step");
    let done = context.append_basic_block(func, "done");
    let head = func.get_nth_param(0)?.into_pointer_value();
    b.position_at_end(entry);
    b.build_unconditional_branch(look).ok()?;
    b.position_at_end(look);
    let at = b.build_phi(ptr_t, "").ok()?;
    at.add_incoming(&[(&head, entry)]);
    let here = at.as_basic_value().into_pointer_value();
    let none = b.build_is_null(here, "").ok()?;
    b.build_conditional_branch(none, done, step).ok()?;
    b.position_at_end(step);
    let next = b.build_load(ptr_t, here, "").ok()?;
    b.build_call(free_fn, &[here.into()], "").ok()?;
    at.add_incoming(&[(&next, step)]);
    b.build_unconditional_branch(look).ok()?;
    b.position_at_end(done);
    b.build_return(None).ok()?;
    Some(func)
}

fn alive_symbol<'c>(
    context: &'c Context,
    module: &Module<'c>,
) -> Option<FunctionValue<'c>> {
    const NAME: &str = "lang_arena_alive";
    if let Some(known) = module.get_function(NAME) {
        return Some(known);
    }
    let i64_t = context.i64_type();
    let ptr_t = context.ptr_type(AddressSpace::default());
    let bool_t = context.bool_type();
    let fn_t = bool_t.fn_type(&[i64_t.into()], false);
    let func = module.add_function(NAME, fn_t, Some(Linkage::Private));
    let record = arena_record(context);
    let b = context.create_builder();
    let entry = context.append_basic_block(func, "entry");
    let look = context.append_basic_block(func, "look");
    let step = context.append_basic_block(func, "step");
    let deeper = context.append_basic_block(func, "deeper");
    let yes = context.append_basic_block(func, "yes");
    let no = context.append_basic_block(func, "no");
    let want = func.get_nth_param(0)?.into_int_value();
    b.position_at_end(entry);
    let (top, _) = arena_globals(context, module);
    let first = b.build_load(ptr_t, top, "").ok()?;
    b.build_unconditional_branch(look).ok()?;
    b.position_at_end(look);
    let at = b.build_phi(ptr_t, "").ok()?;
    at.add_incoming(&[(&first, entry)]);
    let here = at.as_basic_value().into_pointer_value();
    let none = b.build_is_null(here, "").ok()?;
    b.build_conditional_branch(none, no, step).ok()?;
    b.position_at_end(step);
    let id_at = b.build_struct_gep(record, here, 0, "").ok()?;
    let id = b.build_load(i64_t, id_at, "").ok()?.into_int_value();
    let same = b
        .build_int_compare(IntPredicate::EQ, id, want, "")
        .ok()?;
    let below = b
        .build_int_compare(IntPredicate::ULT, id, want, "")
        .ok()?;
    let found = context.append_basic_block(func, "found");
    b.build_conditional_branch(same, yes, found).ok()?;
    b.position_at_end(found);
    b.build_conditional_branch(below, no, deeper).ok()?;
    b.position_at_end(deeper);
    let prev_at = b.build_struct_gep(record, here, 1, "").ok()?;
    let prev = b.build_load(ptr_t, prev_at, "").ok()?;
    at.add_incoming(&[(&prev, deeper)]);
    b.build_unconditional_branch(look).ok()?;
    b.position_at_end(yes);
    b.build_return(Some(&bool_t.const_int(1, false))).ok()?;
    b.position_at_end(no);
    b.build_return(Some(&bool_t.const_zero())).ok()?;
    Some(func)
}

fn arena_regions(graph: &lang_graph::Graph) -> HashMap<u32, u32> {
    let mut out = HashMap::new();
    for block in &graph.blocks {
        let mut made = None;
        let mut named = None;
        for instr in &block.instrs {
            match instr {
                lang_graph::Instr::Set {
                    dest,
                    op: lang_graph::Op::Arena { .. },
                    ..
                } => made = Some(dest.0),
                lang_graph::Instr::Store { binding, value, .. }
                    if Some(value.0) == made =>
                {
                    named = Some(binding.0);
                }
                _ => {}
            }
        }
        if let (Some(binding), lang_graph::End::Goto(body)) =
            (named, &block.end)
        {
            if let Some(inside) = graph.blocks.get(body.0 as usize) {
                out.insert(inside.region.0, binding);
            }
        }
    }
    out
}

fn arenas_around(
    graph: &lang_graph::Graph,
    arenas: &HashMap<u32, u32>,
    block: u32,
) -> Vec<u32> {
    let mut out = Vec::new();
    let mut at = graph.blocks.get(block as usize).map(|b| b.region);
    while let Some(region) = at {
        if arenas.contains_key(&region.0) {
            out.push(region.0);
        }
        at = graph.regions.get(region.0 as usize).copied().flatten();
    }
    out
}

fn arena_exits(
    graph: &lang_graph::Graph,
    arenas: &HashMap<u32, u32>,
) -> Vec<(u32, u32)> {
    let mut out = Vec::new();
    if arenas.is_empty() {
        return out;
    }
    for from in 0..graph.blocks.len() as u32 {
        let around = arenas_around(graph, arenas, from);
        for to in graph.after(lang_graph::BlockId(from)) {
            let there = arenas_around(graph, arenas, to.0);
            if around.iter().any(|r| !there.contains(r)) {
                out.push((from, to.0));
            }
        }
    }
    out
}

impl<'a, 'c> Writing<'a, 'c> {
    fn made_at(
        &self,
        reg: lang_graph::Reg,
    ) -> Option<(u32, u32, u32)> {
        self.body.graph.blocks.iter().find_map(|b| {
            b.instrs.iter().find_map(|i| match i {
                lang_graph::Instr::Set { dest, span, .. }
                    if *dest == reg =>
                {
                    Some((span.file, span.start, span.end))
                }
                _ => None,
            })
        })
    }

    fn arena_open(
        &self,
        cap: lang_graph::Reg,
        site: lang_graph::Reg,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let fit = |_| self.refuse("arena did not fit".into());
        let i64_t = self.context.i64_type();
        let b = &self.builder;
        let record = arena_record(self.context);
        let at = self.temp_slot(record.into())?;
        let (file, start, end) = self.made_at(site).ok_or_else(|| {
            self.refuse("arena label has no place".into())
        })?;
        let reason = Reason::ArenaExhausted;
        let label = self
            .sites
            .index_of(file, start, end, reason)
            .and_then(|i| self.sites.entries().get(i as usize))
            .map(|s| s.operation.as_ref())
            .ok_or_else(|| {
                self.refuse("arena label has no site".into())
            })?;
        let text = self.context.const_string(label.as_bytes(), false);
        let name = format!("lang_label_{file}_{start}");
        let global = self.module.get_global(&name).unwrap_or_else(|| {
            let ty = text.get_type();
            let g = self.module.add_global(ty, None, &name);
            g.set_initializer(&text);
            g.set_linkage(Linkage::Private);
            g.set_constant(true);
            g
        });
        let bytes = self.whole(cap)?;
        let bytes = self.widen(bytes, i64_t, false)?;
        let one = i64_t.const_int(1, false);
        let wide = b
            .build_int_compare(IntPredicate::UGT, bytes, one, "")
            .map_err(fit)?;
        let size = b
            .build_select(wide, bytes, one, "")
            .map_err(fit)?
            .into_int_value();
        let block = self.alloc(size)?;
        let (top, next) = arena_globals(self.context, self.module);
        let ptr_t = self.context.ptr_type(AddressSpace::default());
        let id = b.build_load(i64_t, next, "").map_err(fit)?;
        let id = id.into_int_value();
        let after = b.build_int_add(id, one, "").map_err(fit)?;
        b.build_store(next, after).map_err(fit)?;
        let prev = b.build_load(ptr_t, top, "").map_err(fit)?;
        let len = i64_t.const_int(label.len() as u64, false);
        let parts: [BasicValueEnum<'c>; 8] = [
            id.into(),
            prev,
            bytes.into(),
            i64_t.const_zero().into(),
            block.into(),
            global.as_pointer_value().into(),
            len.into(),
            ptr_t.const_null().into(),
        ];
        for (n, value) in parts.iter().enumerate() {
            let place = b
                .build_struct_gep(record, at, n as u32, "")
                .map_err(fit)?;
            b.build_store(place, *value).map_err(fit)?;
        }
        b.build_store(top, at).map_err(fit)?;
        Ok(at.into())
    }

    fn arenas_close(
        &self,
        from: u32,
        to: Option<u32>,
    ) -> Result<(), Ungenerated> {
        let graph = self.body.graph;
        let around = arenas_around(graph, &self.arenas, from);
        let there = match to {
            Some(to) => arenas_around(graph, &self.arenas, to),
            None => Vec::new(),
        };
        let fit = |_| self.refuse("arena end did not fit".into());
        let record = arena_record(self.context);
        let ptr_t = self.context.ptr_type(AddressSpace::default());
        let (top, _) = arena_globals(self.context, self.module);
        let free_fn = freeing_symbol(self.context, self.module);
        if around.iter().all(|r| there.contains(r)) {
            return Ok(());
        }
        let texts_free = arena_texts_symbol(self.context, self.module)
            .ok_or_else(|| self.refuse("no arena texts end".into()))?;
        let b = &self.builder;
        for region in around.iter().filter(|r| !there.contains(r)) {
            let binding = self.arenas[region];
            let slot = *self.slots.get(&binding).ok_or_else(|| {
                self.refuse("arena has no slot".into())
            })?;
            let at = b.build_load(ptr_t, slot, "").map_err(fit)?;
            let at = at.into_pointer_value();
            let list_at =
                b.build_struct_gep(record, at, 7, "").map_err(fit)?;
            let head = b.build_load(ptr_t, list_at, "").map_err(fit)?;
            b.build_call(texts_free, &[head.into()], "").map_err(fit)?;
            let block_at =
                b.build_struct_gep(record, at, 4, "").map_err(fit)?;
            let block = b.build_load(ptr_t, block_at, "");
            let block = block.map_err(fit)?;
            b.build_call(free_fn, &[block.into()], "").map_err(fit)?;
            let prev_at =
                b.build_struct_gep(record, at, 1, "").map_err(fit)?;
            let prev = b.build_load(ptr_t, prev_at, "").map_err(fit)?;
            b.build_store(top, prev).map_err(fit)?;
        }
        Ok(())
    }

    fn view_alive(
        &self,
        view: BasicValueEnum<'c>,
    ) -> Result<(), Ungenerated> {
        let fit = |_| self.refuse("view check did not fit".into());
        let b = &self.builder;
        let id = b
            .build_extract_value(view.into_struct_value(), 2, "")
            .map_err(fit)?
            .into_int_value();
        let alive = alive_symbol(self.context, self.module)
            .ok_or_else(|| self.refuse("no alive check".into()))?;
        let got = b.build_call(alive, &[id.into()], "").map_err(fit)?;
        let inkwell::values::ValueKind::Basic(yes) =
            got.try_as_basic_value()
        else {
            return Err(self.refuse("alive returned void".into()));
        };
        let dead = b
            .build_not(yes.into_int_value(), "")
            .map_err(fit)?;
        self.guard(dead, Reason::EscapedArena)
    }

    fn view_item(
        &self,
        view: lang_graph::Reg,
    ) -> Result<(Kind, u64), Ungenerated> {
        let kind = *self.body.list_types.get(&view.0).ok_or_else(|| {
            self.refuse("view item has no kind".into())
        })?;
        let size = crate::kind_size(kind, self.body.shapes);
        Ok((kind, u64::from(size)))
    }

    fn arena_alloc(
        &self,
        base: lang_graph::Reg,
        name: &str,
        args: &[lang_graph::Reg],
        dest: lang_graph::Reg,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let fit = |_| self.refuse("alloc did not fit".into());
        let i64_t = self.context.i64_type();
        let ptr_t = self.context.ptr_type(AddressSpace::default());
        let b = &self.builder;
        let record = arena_record(self.context);
        if let ("alloc", [value]) = (name, args) {
            let (item, size) = self.view_item(dest)?;
            if is_textish(item) {
                let at = self.got(base)?.into_pointer_value();
                return self.arena_text(at, *value, item, size);
            }
        }
        let cost = *self.body.arena_costs.get(&dest.0).ok_or_else(|| {
            let says = "a value of varying cost in an arena is not \
                        generated yet";
            self.unsupported(says.into())
        })?;
        let (item, size) = self.view_item(dest)?;
        let at = self.got(base)?.into_pointer_value();
        let field = |n: u32| {
            b.build_struct_gep(record, at, n, "").map_err(fit)
        };
        let read = |n: u32, ty: BasicTypeEnum<'c>| {
            b.build_load(ty, field(n)?, "").map_err(fit)
        };
        let left = read(2, i64_t.into())?.into_int_value();
        let label = read(5, ptr_t.into())?.into_pointer_value();
        let label_len = read(6, i64_t.into())?.into_int_value();
        let label_at = b
            .build_ptr_to_int(label, i64_t, "")
            .map_err(fit)?;
        let cost_v = i64_t.const_int(cost, false);
        let count = match (name, args) {
            ("alloc", [_]) => i64_t.const_int(1, false),
            ("alloc_zeroed", [n]) => {
                let signed = self.is_signed(*n);
                let n = self.whole(*n)?;
                let n = self.widen(n, i64_t, signed)?;
                let fits = b
                    .build_int_unsigned_div(left, cost_v, "")
                    .map_err(fit)?;
                let bad = b
                    .build_int_compare(IntPredicate::UGT, n, fits, "")
                    .map_err(fit)?;
                self.guard_with_details(
                    bad,
                    Reason::ArenaExhausted,
                    Some(label_at),
                    Some(label_len),
                )?;
                n
            }
            _ => {
                let why = "alloc of unknown form";
                return Err(self.refuse(why.into()));
            }
        };
        let spent = b.build_int_mul(count, cost_v, "").map_err(fit)?;
        let short = b
            .build_int_compare(IntPredicate::ULT, left, spent, "")
            .map_err(fit)?;
        self.guard_with_details(
            short,
            Reason::ArenaExhausted,
            Some(label_at),
            Some(label_len),
        )?;
        let rest = b.build_int_sub(left, spent, "").map_err(fit)?;
        b.build_store(field(2)?, rest).map_err(fit)?;
        let used = read(3, i64_t.into())?.into_int_value();
        let block = read(4, ptr_t.into())?.into_pointer_value();
        let place = self.byte_at(block, used)?;
        let bytes = b
            .build_int_mul(count, i64_t.const_int(size, false), "")
            .map_err(fit)?;
        let step = b
            .build_int_mul(
                count,
                i64_t.const_int(size.max(1), false),
                "",
            )
            .map_err(fit)?;
        let more = b.build_int_add(used, step, "").map_err(fit)?;
        b.build_store(field(3)?, more).map_err(fit)?;
        if let [value] = args {
            if name == "alloc" {
                let value = self.fitted(*value, item)?;
                self.unaligned(b.build_store(place, value))?;
            }
        }
        if name == "alloc_zeroed" {
            let zero = self.context.i8_type().const_zero();
            b.build_memset(place, 1, zero, bytes).map_err(fit)?;
        }
        let id = read(0, i64_t.into())?;
        self.view_value(place, count, id.into_int_value())
    }

    fn fitted(
        &self,
        value: lang_graph::Reg,
        item: Kind,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let got = self.got(value)?;
        let had = self.body.places.get(&value.0).copied();
        match (had, item) {
            (
                Some(Kind::Int { bits: from, .. }),
                Kind::Int { bits, signed },
            ) if from != bits =>
            {
                let ty = NonZeroU32::new(bits)
                    .and_then(|b| {
                        self.context.custom_width_int_type(b).ok()
                    })
                    .ok_or_else(|| {
                        self.refuse("width did not fit".into())
                    })?;
                let v = got.into_int_value();
                let made = if from > bits {
                    self.builder.build_int_truncate(v, ty, "")
                } else if signed {
                    self.builder.build_int_s_extend(v, ty, "")
                } else {
                    self.builder.build_int_z_extend(v, ty, "")
                };
                let why = "width did not fit";
                let made = made.map_err(|_| self.refuse(why.into()));
                made.map(Into::into)
            }
            (Some(k), _) if k == item => Ok(got),
            _ => {
                let says = "a value of another kind in a view is not \
                            generated yet";
                Err(self.unsupported(says.into()))
            }
        }
    }

    fn view_value(
        &self,
        place: PointerValue<'c>,
        len: IntValue<'c>,
        id: IntValue<'c>,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let fit = |_| self.refuse("view did not fit".into());
        let ty = shape_of(self.context, Kind::View, self.body.shapes)
            .ok_or_else(|| self.refuse("no view type".into()))?
            .into_struct_type();
        let b = &self.builder;
        let mut made = ty.get_undef();
        let parts: [BasicValueEnum<'c>; 3] =
            [place.into(), len.into(), id.into()];
        for (n, part) in parts.iter().enumerate() {
            made = b
                .build_insert_value(made, *part, n as u32, "")
                .map_err(fit)?
                .into_struct_value();
        }
        Ok(made.into())
    }

    fn view_parts(
        &self,
        view: BasicValueEnum<'c>,
    ) -> Result<(PointerValue<'c>, IntValue<'c>), Ungenerated> {
        let fit = |_| self.refuse("view did not fit".into());
        let v = view.into_struct_value();
        let b = &self.builder;
        let place = b.build_extract_value(v, 0, "").map_err(fit)?;
        let len = b.build_extract_value(v, 1, "").map_err(fit)?;
        Ok((place.into_pointer_value(), len.into_int_value()))
    }

    fn view_index(
        &self,
        reg: lang_graph::Reg,
    ) -> Result<(IntValue<'c>, IntValue<'c>), Ungenerated> {
        let fit = |_| self.refuse("index did not fit".into());
        let i64_t = self.context.i64_type();
        let v = self.whole(reg)?;
        let signed = !matches!(
            self.body.places.get(&reg.0),
            Some(Kind::Int { signed: false, .. })
        );
        let width = v.get_type().get_bit_width();
        if width <= 64 {
            let idx = self.widen(v, i64_t, signed)?;
            let yes = self.context.bool_type().const_int(1, false);
            return Ok((idx, yes));
        }
        let edge = v.get_type().const_int(1u64 << 63, false);
        let fits = self
            .builder
            .build_int_compare(IntPredicate::ULT, v, edge, "")
            .map_err(fit)?;
        let idx = self
            .builder
            .build_int_truncate(v, i64_t, "")
            .map_err(fit)?;
        Ok((idx, fits))
    }

    fn view_at(
        &self,
        base: lang_graph::Reg,
        name: &str,
        args: &[lang_graph::Reg],
        kind: Kind,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let fit = |_| self.refuse("view access did not fit".into());
        let i64_t = self.context.i64_type();
        let b = &self.builder;
        let view = self.got(base)?;
        self.view_alive(view)?;
        let (item, size) = self.view_item(base)?;
        let (start, len) = self.view_parts(view)?;
        let (idx, fits) = self.view_index(args[0])?;
        let below = b
            .build_int_compare(IntPredicate::ULT, idx, len, "")
            .map_err(fit)?;
        let inside = b.build_and(fits, below, "").map_err(fit)?;
        let func = self.function()?;
        let there = self.context.append_basic_block(func, "there");
        let gone = self.context.append_basic_block(func, "gone");
        let done = self.context.append_basic_block(func, "asked");
        b.build_conditional_branch(inside, there, gone)
            .map_err(fit)?;
        b.position_at_end(there);
        let off = b
            .build_int_mul(idx, i64_t.const_int(size, false), "")
            .map_err(fit)?;
        let place = self.byte_at(start, off)?;
        let yes = self.context.bool_type().const_int(1, false);
        let found = match (name, args) {
            ("get", [_]) => {
                let ty = shape_of(self.context, item, self.body.shapes)
                    .ok_or_else(|| self.refuse("item type".into()))?;
                let mut value = self.load_at(place, 0, ty)?;
                if is_textish(item) {
                    let held = textish_held(item);
                    value = self.copy_held(value, &held)?;
                }
                self.optional_value(kind, yes, Some(value), None)?
            }
            ("set", [_, _]) if is_textish(item) => {
                let says = "writing a string into a view is not \
                            generated yet";
                return Err(self.unsupported(says.into()));
            }
            ("set", [_, value]) => {
                let value = self.fitted(*value, item)?;
                self.unaligned(b.build_store(place, value))?;
                self.optional_value(kind, yes, None, None)?
            }
            _ => {
                let why = "view access of unknown form";
                return Err(self.refuse(why.into()));
            }
        };
        let found_bb = self.here()?;
        b.build_unconditional_branch(done).map_err(fit)?;
        b.position_at_end(gone);
        let site = self.site_index(Reason::IndexOutOfBounds)?;
        let bits = cause_bits(Reason::IndexOutOfBounds, site);
        let cause = i64_t.const_int(bits, false);
        let no = self.context.bool_type().const_zero();
        let empty = self.optional_value(kind, no, None, Some(cause))?;
        let empty_bb = self.here()?;
        b.build_unconditional_branch(done).map_err(fit)?;
        b.position_at_end(done);
        let shown = shape_of(self.context, kind, self.body.shapes)
            .ok_or_else(|| self.refuse("optional ty failed".into()))?;
        let phi = b.build_phi(shown, "").map_err(fit)?;
        phi.add_incoming(&[(&found, found_bb), (&empty, empty_bb)]);
        Ok(phi.as_basic_value())
    }

    fn arena_copy_out(
        &self,
        args: &[lang_graph::Reg],
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let fit = |_| self.refuse("copy_out did not fit".into());
        let [view_reg] = args else {
            return Err(self.refuse("copy_out takes a view".into()));
        };
        let i64_t = self.context.i64_type();
        let view = self.got(*view_reg)?;
        self.view_alive(view)?;
        let (item, size) = self.view_item(*view_reg)?;
        let (start, len) = self.view_parts(view)?;
        let b = &self.builder;
        let bytes = b
            .build_int_mul(len, i64_t.const_int(size, false), "")
            .map_err(fit)?;
        let items = self.alloc(bytes)?;
        if is_textish(item) {
            let ty = shape_of(self.context, item, self.body.shapes)
                .ok_or_else(|| self.refuse("item type".into()))?;
            let held = textish_held(item);
            self.each_index(len, &|i| {
                let off = b
                    .build_int_mul(i, i64_t.const_int(size, false), "")
                    .map_err(fit)?;
                let from = self.byte_at(start, off)?;
                let one = b.build_load(ty, from, "").map_err(fit)?;
                let copy = self.copy_held(one, &held)?;
                let to = self.byte_at(items, off)?;
                self.unaligned(b.build_store(to, copy))
            })?;
            return self.new_header(len, len, items).map(Into::into);
        }
        let copy = bytes_symbol(self.context, self.module);
        let parts = [items.into(), start.into(), bytes.into()];
        b.build_call(copy, &parts, "").map_err(fit)?;
        self.new_header(len, len, items).map(Into::into)
    }
}

impl<'a, 'c> Writing<'a, 'c> {
    fn arena_text(
        &self,
        at: PointerValue<'c>,
        value: lang_graph::Reg,
        item: Kind,
        width: u64,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let fit = |_| self.refuse("arena string did not fit".into());
        let i64_t = self.context.i64_type();
        let b = &self.builder;
        let given = self.got(value)?;
        let (slot, text) = self.textish_parts(item, given)?;
        let source = self.unmark(text)?;
        let len = b.build_load(i64_t, source, "").map_err(fit)?;
        let len = len.into_int_value();
        let one = i64_t.const_int(1, false);
        self.arena_spend(at, self.textish_cost(item, len)?)?;
        let text_at = 8 + width.div_ceil(8) * 8;
        let (block, handle) =
            self.arena_text_block(at, source, len, text_at)?;
        let held = match slot {
            None => handle.into(),
            Some(slot) => {
                self.store_at(slot, 1, handle.into())?;
                b.build_load(given.get_type(), slot, "").map_err(fit)?
            }
        };
        self.store_at(block, 8, held)?;
        self.drop_temporary_if_needed(value)?;
        let place = self.byte_at(block, i64_t.const_int(8, false))?;
        let id = self.arena_field(at, 0, i64_t.into())?;
        self.view_value(place, one, id.into_int_value())
    }

    fn textish_cost(
        &self,
        item: Kind,
        len: IntValue<'c>,
    ) -> Result<IntValue<'c>, Ungenerated> {
        let fit = |_| self.refuse("string cost did not fit".into());
        let i64_t = self.context.i64_type();
        let one = i64_t.const_int(1, false);
        let b = &self.builder;
        if item != Kind::Text {
            return b.build_int_add(len, one, "").map_err(fit);
        }
        let zero = i64_t.const_zero();
        let empty = b
            .build_int_compare(IntPredicate::EQ, len, zero, "")
            .map_err(fit)?;
        let cost = b.build_select(empty, one, len, "").map_err(fit)?;
        Ok(cost.into_int_value())
    }

    fn arena_field(
        &self,
        at: PointerValue<'c>,
        n: u32,
        ty: BasicTypeEnum<'c>,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let fit = |_| self.refuse("arena field did not fit".into());
        let record = arena_record(self.context);
        let b = &self.builder;
        let place =
            b.build_struct_gep(record, at, n, "").map_err(fit)?;
        b.build_load(ty, place, "").map_err(fit)
    }

    fn arena_spend(
        &self,
        at: PointerValue<'c>,
        cost: IntValue<'c>,
    ) -> Result<(), Ungenerated> {
        let fit = |_| self.refuse("arena spend did not fit".into());
        let i64_t = self.context.i64_type();
        let ptr_t = self.context.ptr_type(AddressSpace::default());
        let b = &self.builder;
        let left = self.arena_field(at, 2, i64_t.into())?;
        let left = left.into_int_value();
        let label = self.arena_field(at, 5, ptr_t.into())?;
        let label_len = self.arena_field(at, 6, i64_t.into())?;
        let label_at = b
            .build_ptr_to_int(label.into_pointer_value(), i64_t, "")
            .map_err(fit)?;
        let short = b
            .build_int_compare(IntPredicate::ULT, left, cost, "")
            .map_err(fit)?;
        self.guard_with_details(
            short,
            Reason::ArenaExhausted,
            Some(label_at),
            Some(label_len.into_int_value()),
        )?;
        let rest = b.build_int_sub(left, cost, "").map_err(fit)?;
        let record = arena_record(self.context);
        let place =
            b.build_struct_gep(record, at, 2, "").map_err(fit)?;
        b.build_store(place, rest).map_err(fit)?;
        Ok(())
    }

    fn arena_text_block(
        &self,
        at: PointerValue<'c>,
        source: PointerValue<'c>,
        len: IntValue<'c>,
        text_at: u64,
    ) -> Result<(PointerValue<'c>, PointerValue<'c>), Ungenerated> {
        let fit = |_| self.refuse("arena block did not fit".into());
        let i64_t = self.context.i64_type();
        let ptr_t = self.context.ptr_type(AddressSpace::default());
        let b = &self.builder;
        let bytes_at = i64_t.const_int(text_at + 8, false);
        let whole = b.build_int_add(len, bytes_at, "").map_err(fit)?;
        let block = self.alloc(whole)?;
        let head = self.arena_field(at, 7, ptr_t.into())?;
        self.store_at(block, 0, head)?;
        let record = arena_record(self.context);
        let place =
            b.build_struct_gep(record, at, 7, "").map_err(fit)?;
        b.build_store(place, block).map_err(fit)?;
        self.store_at(block, text_at, len.into())?;
        let to = self.byte_at(block, bytes_at)?;
        let from = self.byte_at(source, i64_t.const_int(8, false))?;
        let copy = bytes_symbol(self.context, self.module);
        let parts = [to.into(), from.into(), len.into()];
        b.build_call(copy, &parts, "").map_err(fit)?;
        let own_at = i64_t.const_int(text_at, false);
        let own = self.byte_at(block, own_at)?;
        let own = b.build_ptr_to_int(own, i64_t, "").map_err(fit)?;
        let one = i64_t.const_int(1, false);
        let marked = b.build_or(own, one, "").map_err(fit)?;
        let handle =
            b.build_int_to_ptr(marked, ptr_t, "").map_err(fit)?;
        Ok((block, handle))
    }

    fn textish_parts(
        &self,
        item: Kind,
        given: BasicValueEnum<'c>,
    ) -> Result<
        (Option<PointerValue<'c>>, PointerValue<'c>),
        Ungenerated,
    > {
        if item == Kind::Text {
            return Ok((None, given.into_pointer_value()));
        }
        let fit = |_| self.refuse("optional string".into());
        let ptr_t = self.context.ptr_type(AddressSpace::default());
        let b = &self.builder;
        let slot = self.temp_slot(given.get_type())?;
        self.unaligned(b.build_store(slot, given))?;
        let flag = b
            .build_load(self.context.bool_type(), slot, "")
            .map_err(fit)?
            .into_int_value();
        let held = self.load_at(slot, 1, ptr_t.into())?;
        let none = self.text_constant("")?;
        let text = b.build_select(flag, held, none, "").map_err(fit)?;
        Ok((Some(slot), text.into_pointer_value()))
    }
}

fn read_line_symbol<'c>(
    context: &'c Context,
    module: &Module<'c>,
) -> FunctionValue<'c> {
    const NAME: &str = "lang_read_line";
    if let Some(known) = module.get_function(NAME) {
        return known;
    }
    let handle = context.ptr_type(AddressSpace::default());
    let limit = context.i64_type();
    let kind = handle.fn_type(&[limit.into(), handle.into()], false);
    module.add_function(NAME, kind, Some(Linkage::External))
}

impl<'a, 'c> Writing<'a, 'c> {
    fn read_line(
        &self,
        args: &[lang_graph::Reg],
        kind: Kind,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let i32_t = self.context.i32_type();
        let i64_t = self.context.i64_type();
        let [limit] = args else {
            return Err(fit("read_line takes one argument"));
        };
        let limit = self.got(*limit)?;
        let read = read_line_symbol(self.context, self.module);
        let given = [limit.into(), self.scratch.into()];
        let answered = b
            .build_call(read, &given, "")
            .map_err(|_| fit("call did not fit"))?;
        let inkwell::values::ValueKind::Basic(handle) =
            answered.try_as_basic_value()
        else {
            return Err(fit("read_line gave no handle"));
        };
        let handle = handle.into_pointer_value();
        let code = b
            .build_load(i32_t, self.scratch, "")
            .map_err(|_| fit("code did not fit"))?;
        if let Some(i) = code.as_instruction_value() {
            let _ = i.set_alignment(1);
        }
        let code = code.into_int_value();
        let bits = |reason: Reason| {
            let site = self.site_index(reason)?;
            Ok(i64_t.const_int(cause_bits(reason, site), false))
        };
        let Kind::Maybe(line) = kind else {
            return Err(fit("read_line answers two layers"));
        };
        let line = line.to_kind();
        let mut cause = bits(Reason::NotUtf8)?;
        for reason in [Reason::LineTooLong] {
            let this = i32_t.const_int(reason.code().into(), false);
            let same = b
                .build_int_compare(IntPredicate::EQ, code, this, "")
                .map_err(|_| fit("compare did not fit"))?;
            cause = b
                .build_select(same, bits(reason)?, cause, "")
                .map_err(|_| fit("select did not fit"))?
                .into_int_value();
        }
        let flag = self.context.bool_type();
        let none = b
            .build_is_null(handle, "")
            .map_err(|_| fit("null test did not fit"))?;
        let no = flag.const_zero();
        let yes = flag.const_int(1, false);
        let bad = self.optional_value(line, no, None, Some(cause))?;
        let good =
            self.optional_value(line, yes, Some(handle.into()), None)?;
        let inner = b
            .build_select(none, bad, good, "")
            .map_err(|_| fit("select did not fit"))?;
        let end = i32_t.const_int(Reason::EndOfInput.code().into(), false);
        let ended = b
            .build_int_compare(IntPredicate::EQ, code, end, "")
            .map_err(|_| fit("compare did not fit"))?;
        let ended = b
            .build_and(none, ended, "")
            .map_err(|_| fit("and did not fit"))?;
        let gone = bits(Reason::EndOfInput)?;
        let over = self.optional_value(kind, no, None, Some(gone))?;
        let here = self.optional_value(kind, yes, Some(inner), None)?;
        b.build_select(ended, over, here, "")
            .map_err(|_| fit("select did not fit"))
    }
}

fn read_byte_symbol<'c>(
    context: &'c Context,
    module: &Module<'c>,
) -> FunctionValue<'c> {
    const NAME: &str = "lang_read_byte";
    if let Some(known) = module.get_function(NAME) {
        return known;
    }
    let kind = context.i32_type().fn_type(&[], false);
    module.add_function(NAME, kind, Some(Linkage::External))
}

fn read_char_symbol<'c>(
    context: &'c Context,
    module: &Module<'c>,
) -> FunctionValue<'c> {
    const NAME: &str = "lang_read_char";
    if let Some(known) = module.get_function(NAME) {
        return known;
    }
    let handle = context.ptr_type(AddressSpace::default());
    let kind = context.i32_type().fn_type(&[handle.into()], false);
    module.add_function(NAME, kind, Some(Linkage::External))
}

fn err_printer_symbol<'c>(
    context: &'c Context,
    module: &Module<'c>,
) -> FunctionValue<'c> {
    const NAME: &str = "lang_write_err";
    if let Some(known) = module.get_function(NAME) {
        return known;
    }
    let handle = context.ptr_type(AddressSpace::default());
    let kind = context.void_type().fn_type(&[handle.into()], false);
    module.add_function(NAME, kind, Some(Linkage::External))
}

impl<'a, 'c> Writing<'a, 'c> {
    fn stdin_byte(
        &self,
        kind: Kind,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let i32_t = self.context.i32_type();
        let i64_t = self.context.i64_type();
        let read = read_byte_symbol(self.context, self.module);
        let answered = b
            .build_call(read, &[], "")
            .map_err(|_| fit("call did not fit"))?;
        let inkwell::values::ValueKind::Basic(byte) =
            answered.try_as_basic_value()
        else {
            return Err(fit("read_byte gave no byte"));
        };
        let byte = byte.into_int_value();
        let none = b
            .build_int_compare(
                IntPredicate::SLT,
                byte,
                i32_t.const_zero(),
                "",
            )
            .map_err(|_| fit("compare did not fit"))?;
        let byte = b
            .build_int_truncate(byte, self.context.i8_type(), "")
            .map_err(|_| fit("trunc did not fit"))?;
        let site = self.site_index(Reason::EndOfInput)?;
        let cause = i64_t.const_int(
            cause_bits(Reason::EndOfInput, site),
            false,
        );
        let flag = self.context.bool_type();
        let no = flag.const_zero();
        let yes = flag.const_int(1, false);
        let bad = self.optional_value(kind, no, None, Some(cause))?;
        let good = self.optional_value(kind, yes, Some(byte.into()), None)?;
        b.build_select(none, bad, good, "")
            .map_err(|_| fit("select did not fit"))
    }

    fn stdin_char(
        &self,
        kind: Kind,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let i32_t = self.context.i32_type();
        let i64_t = self.context.i64_type();
        let read = read_char_symbol(self.context, self.module);
        let answered = b
            .build_call(read, &[self.scratch.into()], "")
            .map_err(|_| fit("call did not fit"))?;
        let inkwell::values::ValueKind::Basic(got) =
            answered.try_as_basic_value()
        else {
            return Err(fit("read_char gave no char"));
        };
        let got = got.into_int_value();
        let code = b
            .build_load(i32_t, self.scratch, "")
            .map_err(|_| fit("code did not fit"))?;
        if let Some(i) = code.as_instruction_value() {
            let _ = i.set_alignment(1);
        }
        let code = code.into_int_value();
        let site = self.site_index(Reason::NotUtf8)?;
        let not_utf8 = i64_t.const_int(
            cause_bits(Reason::NotUtf8, site),
            false,
        );
        let end = i32_t.const_int(Reason::EndOfInput.code().into(), false);
        let ended_code = b
            .build_int_compare(IntPredicate::EQ, code, end, "")
            .map_err(|_| fit("compare did not fit"))?;
        let missing = b
            .build_int_compare(
                IntPredicate::EQ,
                got,
                i32_t.const_int(u32::MAX as u64, false),
                "",
            )
            .map_err(|_| fit("compare did not fit"))?;
        let Kind::Maybe(line) = kind else {
            return Err(fit("stdin_char answers two layers"));
        };
        let line = line.to_kind();
        let flag = self.context.bool_type();
        let no = flag.const_zero();
        let yes = flag.const_int(1, false);
        let eoi = self.site_index(Reason::EndOfInput)?;
        let inner_cause = b
            .build_select(
                ended_code,
                i64_t.const_int(cause_bits(Reason::EndOfInput, eoi), false),
                not_utf8,
                "",
            )
            .map_err(|_| fit("select did not fit"))?
            .into_int_value();
        let bad = self.optional_value(line, no, None, Some(inner_cause))?;
        let good = self.optional_value(line, yes, Some(got.into()), None)?;
        let inner = b
            .build_select(missing, bad, good, "")
            .map_err(|_| fit("select did not fit"))?;
        let gone = i64_t.const_int(
            cause_bits(Reason::EndOfInput, eoi),
            false,
        );
        let over = self.optional_value(kind, no, None, Some(gone))?;
        let here = self.optional_value(kind, yes, Some(inner), None)?;
        let ended = b
            .build_and(missing, ended_code, "")
            .map_err(|_| fit("and did not fit"))?;
        b.build_select(ended, over, here, "")
            .map_err(|_| fit("select did not fit"))
    }

    fn write_stdout(
        &self,
        args: &[lang_graph::Reg],
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let [text] = args else {
            return Err(self.refuse("write_text takes one".into()));
        };
        let text = self.got(*text)?;
        let printer = text_printer_symbol(self.context, self.module);
        self.builder
            .build_call(printer, &[text.into()], "")
            .map_err(|_| self.refuse("write did not fit".into()))?;
        Ok(self.context.i8_type().const_zero().into())
    }

    fn write_stderr(
        &self,
        args: &[lang_graph::Reg],
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let [text] = args else {
            return Err(self.refuse("ewrite_text takes one".into()));
        };
        let text = self.got(*text)?;
        let printer = err_printer_symbol(self.context, self.module);
        self.builder
            .build_call(printer, &[text.into()], "")
            .map_err(|_| self.refuse("eprint did not fit".into()))?;
        Ok(self.context.i8_type().const_zero().into())
    }

    fn resource_bytes(
        &self,
        args: &[lang_graph::Reg],
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let [limit] = args else {
            return Err(self.refuse("resource_bytes takes one".into()));
        };
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let limit = self.got(*limit)?.into_int_value();
        let zero = self.context.i64_type().const_zero();
        let below = b
            .build_int_compare(IntPredicate::SLT, limit, zero, "")
            .map_err(|_| fit("compare did not fit"))?;
        b.build_select(below, zero, limit, "")
            .map_err(|_| fit("select did not fit"))
    }
}

fn char_at_symbol<'c>(
    context: &'c Context,
    module: &Module<'c>,
) -> FunctionValue<'c> {
    const NAME: &str = "lang_utf8_char_at";
    if let Some(known) = module.get_function(NAME) {
        return known;
    }
    let handle = context.ptr_type(AddressSpace::default());
    let kind = context.i32_type().fn_type(
        &[handle.into(), context.i64_type().into()],
        false,
    );
    module.add_function(NAME, kind, Some(Linkage::External))
}

fn from_bytes_symbol<'c>(
    context: &'c Context,
    module: &Module<'c>,
) -> FunctionValue<'c> {
    const NAME: &str = "lang_utf8_from_bytes";
    if let Some(known) = module.get_function(NAME) {
        return known;
    }
    let handle = context.ptr_type(AddressSpace::default());
    let kind = handle.fn_type(
        &[handle.into(), context.i64_type().into()],
        false,
    );
    module.add_function(NAME, kind, Some(Linkage::External))
}

fn parse_f64_symbol<'c>(
    context: &'c Context,
    module: &Module<'c>,
) -> FunctionValue<'c> {
    const NAME: &str = "lang_parse_f64";
    if let Some(known) = module.get_function(NAME) {
        return known;
    }
    let handle = context.ptr_type(AddressSpace::default());
    let kind = context.i32_type().fn_type(
        &[handle.into(), handle.into()],
        false,
    );
    module.add_function(NAME, kind, Some(Linkage::External))
}

impl<'a, 'c> Writing<'a, 'c> {
    fn std_primitive(
        &self,
        name: &str,
        args: &[lang_graph::Reg],
        kind: Kind,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        match name {
            "utf8_byte_len" => self.text_byte_len(args),
            "utf8_byte_at" => self.text_byte_at(args, kind),
            "utf8_char_at" => self.text_char_at(args, kind),
            "utf8_from_bytes" => self.text_from_bytes(args, kind),
            "ieee_div_f64" => self.float_divide(args),
            "ieee_sqrt_f64" => self.float_sqrt(args),
            "parse_f64" => self.float_parse(args, kind),
            "stdin_byte" => self.stdin_byte(kind),
            "stdin_char" => self.stdin_char(kind),
            "write_text" => self.write_stdout(args),
            "ewrite_text" => self.write_stderr(args),
            "resource_bytes" => self.resource_bytes(args),
            "pool_next_id" => self.pool_next_id(),
            "stale_handle" => self.stale_handle(kind),
            _ => Err(self.refuse(format!(
                "primitive `{name}` is not generated"
            ))),
        }
    }

    fn pool_next_id(&self) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let i64_t = self.context.i64_type();
        let one = i64_t.const_int(1, false);
        let seq =
            self.module.get_global("__lang_pool_seq").unwrap_or_else(|| {
                let g =
                    self.module.add_global(i64_t, None, "__lang_pool_seq");
                g.set_initializer(&one);
                g.set_linkage(Linkage::Internal);
                g
            });
        let old = self
            .builder
            .build_atomicrmw(
                AtomicRMWBinOp::Add,
                seq.as_pointer_value(),
                one,
                AtomicOrdering::Monotonic,
            )
            .map_err(|_| self.refuse("atomic add did not \
                                      fit".into()))?;
        Ok(old.into())
    }

    fn stale_handle(
        &self,
        kind: Kind,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let site = self.site_index(Reason::StaleHandle)?;
        let cause = self.context.i64_type().const_int(
            cause_bits(Reason::StaleHandle, site),
            false,
        );
        let no = self.context.bool_type().const_zero();
        self.optional_value(kind, no, None, Some(cause))
    }

    fn text_byte_len(
        &self,
        args: &[lang_graph::Reg],
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let [text] = args else {
            return Err(
                self.refuse("utf8_byte_len takes one".into())
            );
        };
        let text = self.got(*text)?.into_pointer_value();
        let base = self.unmark(text)?;
        let i64_t = self.context.i64_type();
        self.load_at(base, 0, i64_t.into())
    }

    fn text_byte_at(
        &self,
        args: &[lang_graph::Reg],
        kind: Kind,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let [text, at] = args else {
            return Err(
                self.refuse("utf8_byte_at takes two".into())
            );
        };
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let i64_t = self.context.i64_type();
        let text = self.got(*text)?.into_pointer_value();
        let base = self.unmark(text)?;
        let len = self
            .load_at(base, 0, i64_t.into())?
            .into_int_value();
        let at = self.whole(*at)?;
        let inside = b
            .build_int_compare(IntPredicate::ULT, at, len, "")
            .map_err(|_| fit("compare failed"))?;
        let func = self.function()?;
        let there = self.context.append_basic_block(func, "there");
        let gone = self.context.append_basic_block(func, "gone");
        let done = self.context.append_basic_block(func, "asked");
        b.build_conditional_branch(inside, there, gone)
            .map_err(|_| fit("branch failed"))?;
        b.position_at_end(there);
        let eight = i64_t.const_int(8, false);
        let off = b
            .build_int_add(at, eight, "")
            .map_err(|_| fit("add failed"))?;
        let slot = self.byte_at(base, off)?;
        let byte = b
            .build_load(self.context.i8_type(), slot, "")
            .map_err(|_| fit("load failed"))?;
        if let Some(i) = byte.as_instruction_value() {
            let _ = i.set_alignment(1);
        }
        let yes = self.context.bool_type().const_int(1, false);
        let found = self.optional_value(
            kind,
            yes,
            Some(byte),
            None,
        )?;
        let found_bb = self.here()?;
        b.build_unconditional_branch(done)
            .map_err(|_| fit("branch failed"))?;
        b.position_at_end(gone);
        let site =
            self.site_index(Reason::IndexOutOfBounds).unwrap_or(0);
        let bits = cause_bits(Reason::IndexOutOfBounds, site);
        let cause = i64_t.const_int(bits, false);
        let no = self.context.bool_type().const_zero();
        let empty = self.optional_value(kind, no, None, Some(cause))?;
        let empty_bb = self.here()?;
        b.build_unconditional_branch(done)
            .map_err(|_| fit("branch failed"))?;
        b.position_at_end(done);
        let shown = shape_of(self.context, kind, self.body.shapes)
            .ok_or_else(|| fit("optional type did not fit"))?;
        let phi = b
            .build_phi(shown, "")
            .map_err(|_| fit("phi failed"))?;
        phi.add_incoming(&[
            (&found, found_bb),
            (&empty, empty_bb),
        ]);
        Ok(phi.as_basic_value())
    }

    fn text_char_at(
        &self,
        args: &[lang_graph::Reg],
        kind: Kind,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let [text, at] = args else {
            return Err(
                self.refuse("utf8_char_at takes two".into())
            );
        };
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let i64_t = self.context.i64_type();
        let text = self.got(*text)?.into_pointer_value();
        let at = self.whole(*at)?;
        let call = b
            .build_call(
                char_at_symbol(self.context, self.module),
                &[text.into(), at.into()],
                "",
            )
            .map_err(|_| fit("call did not fit"))?;
        let inkwell::values::ValueKind::Basic(answer) =
            call.try_as_basic_value()
        else {
            return Err(fit("utf8_char_at gave no answer"));
        };
        let answer = answer.into_int_value();
        let max = self
            .context
            .i32_type()
            .const_int(u64::from(u32::MAX), false);
        let none = b
            .build_int_compare(IntPredicate::EQ, answer, max, "")
            .map_err(|_| fit("compare did not fit"))?;
        let site =
            self.site_index(Reason::IndexOutOfBounds).unwrap_or(0);
        let bits = cause_bits(Reason::IndexOutOfBounds, site);
        let cause = i64_t.const_int(bits, false);
        let no = self.context.bool_type().const_zero();
        let yes = self.context.bool_type().const_int(1, false);
        let bad = self.optional_value(kind, no, None, Some(cause))?;
        let good = self.optional_value(
            kind,
            yes,
            Some(answer.into()),
            None,
        )?;
        b.build_select(none, bad, good, "")
            .map_err(|_| fit("select did not fit"))
    }

    fn text_from_bytes(
        &self,
        args: &[lang_graph::Reg],
        kind: Kind,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let [list] = args else {
            return Err(
                self.refuse("utf8_from_bytes takes one".into())
            );
        };
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let i64_t = self.context.i64_type();
        let hdr = self.got(*list)?.into_pointer_value();
        let (len, items) = self.header(hdr)?;
        let call = b
            .build_call(
                from_bytes_symbol(self.context, self.module),
                &[items.into(), len.into()],
                "",
            )
            .map_err(|_| fit("call did not fit"))?;
        self.drop_held_value(
            hdr.into(),
            &Held::List(
                Kind::Int { bits: 8, signed: false },
                Box::new(Held::Flat),
            ),
        )?;
        let inkwell::values::ValueKind::Basic(handle) =
            call.try_as_basic_value()
        else {
            return Err(fit("utf8_from_bytes gave no handle"));
        };
        let handle = handle.into_pointer_value();
        let none = b
            .build_is_null(handle, "")
            .map_err(|_| fit("null test did not fit"))?;
        let site = self.site_index(Reason::NotUtf8).unwrap_or(0);
        let bits = cause_bits(Reason::NotUtf8, site);
        let cause = i64_t.const_int(bits, false);
        let no = self.context.bool_type().const_zero();
        let yes = self.context.bool_type().const_int(1, false);
        let bad = self.optional_value(kind, no, None, Some(cause))?;
        let good = self.optional_value(
            kind,
            yes,
            Some(handle.into()),
            None,
        )?;
        b.build_select(none, bad, good, "")
            .map_err(|_| fit("select did not fit"))
    }

    fn float_divide(
        &self,
        args: &[lang_graph::Reg],
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let [a, b] = args else {
            return Err(
                self.refuse("ieee_div_f64 takes two".into())
            );
        };
        let x = self.got(*a)?.into_float_value();
        let y = self.got(*b)?.into_float_value();
        self.builder
            .build_float_div(x, y, "")
            .map(Into::into)
            .map_err(|_| self.refuse("div did not fit".into()))
    }

    fn float_sqrt(
        &self,
        args: &[lang_graph::Reg],
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let [x] = args else {
            return Err(
                self.refuse("ieee_sqrt_f64 takes one".into())
            );
        };
        let f64_t = self.context.f64_type();
        let name = "llvm.sqrt.f64";
        let target = match self.module.get_function(name) {
            Some(known) => known,
            None => {
                let kind = f64_t.fn_type(&[f64_t.into()], false);
                self.module.add_function(
                    name,
                    kind,
                    Some(Linkage::External),
                )
            }
        };
        let x = self.got(*x)?.into_float_value();
        let called = self
            .builder
            .build_call(target, &[x.into()], "")
            .map_err(|_| self.refuse("sqrt did not fit".into()))?;
        match called.try_as_basic_value() {
            inkwell::values::ValueKind::Basic(v) => Ok(v),
            _ => Err(self.refuse("sqrt gave no value".into())),
        }
    }

    fn float_parse(
        &self,
        args: &[lang_graph::Reg],
        kind: Kind,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let [text] = args else {
            return Err(self.refuse("parse_f64 takes one".into()));
        };
        let b = &self.builder;
        let fit = |why: &str| self.refuse(why.into());
        let i32_t = self.context.i32_type();
        let i64_t = self.context.i64_type();
        let f64_t = self.context.f64_type();
        let text = self.got(*text)?.into_pointer_value();
        let slot = self.temp_slot(f64_t.into())?;
        self.unaligned(b.build_store(slot, f64_t.const_zero()))?;
        let called = b
            .build_call(
                parse_f64_symbol(self.context, self.module),
                &[text.into(), slot.into()],
                "",
            )
            .map_err(|_| fit("call did not fit"))?;
        let inkwell::values::ValueKind::Basic(code) =
            called.try_as_basic_value()
        else {
            return Err(fit("parse_f64 gave no code"));
        };
        let code = code.into_int_value();
        let zero = i32_t.const_zero();
        let ok = b
            .build_int_compare(IntPredicate::EQ, code, zero, "")
            .map_err(|_| fit("compare did not fit"))?;
        let value = b
            .build_load(f64_t, slot, "")
            .map_err(|_| fit("load did not fit"))?;
        if let Some(i) = value.as_instruction_value() {
            let _ = i.set_alignment(1);
        }
        let yes = self.context.bool_type().const_int(1, false);
        let good = self.optional_value(kind, yes, Some(value), None)?;
        let over = i32_t.const_int(
            u64::from(Reason::ArithmeticOverflow.code()),
            false,
        );
        let too_big = b
            .build_int_compare(IntPredicate::EQ, code, over, "")
            .map_err(|_| fit("compare did not fit"))?;
        let over_site =
            self.site_index(Reason::ArithmeticOverflow).unwrap_or(0);
        let bad_site = self.site_index(Reason::Rejected).unwrap_or(0);
        let over_bits = i64_t.const_int(
            cause_bits(Reason::ArithmeticOverflow, over_site),
            false,
        );
        let bad_bits = i64_t.const_int(
            cause_bits(Reason::Rejected, bad_site),
            false,
        );
        let cause = b
            .build_select(too_big, over_bits, bad_bits, "")
            .map_err(|_| fit("select did not fit"))?
            .into_int_value();
        let no = self.context.bool_type().const_zero();
        let bad = self.optional_value(kind, no, None, Some(cause))?;
        b.build_select(ok, good, bad, "")
            .map_err(|_| fit("select did not fit"))
    }
}
