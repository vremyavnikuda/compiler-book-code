use std::collections::HashMap;

use lang_diagnostics::Span;
use lang_tree::{BinOp, BindingId, BindingKind, Resolution, UnOp};

use crate::ir::{
    Block, BlockId, End, Graph, Instr, Layer, Letter, Op, Part, Piece,
    Reg, RegionId, Stepped,
};

use lang_tree::{
    pattern_span, ArenaExpr, AssignStmt, Block as TreeBlock, Capture,
    ChainOp,
    Expr, ExprKind, ForStmt, Function, IfStmt, InlineBlock, MatchExpr,
    Pattern, SearchHead, SearchOp, Step, Stmt, StrPart, WhileStmt,
};

mod loop_walk;

pub const PARKED: &str = "parked";

const ALIVE: &str = "alive";
const ARMED: &str = "armed";

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Untranslated(pub Span);

struct Raw {
    instrs: Vec<Instr>,
    end: Option<End>,
    region: RegionId,
}

struct Loop {
    again: BlockId,
    after: BlockId,
    walk: Option<Walk>,
    depth: usize,
    cell_depth: usize,
}

#[derive(Clone)]
struct CellOwner {
    binding: BindingId,
    name: String,
    span: Span,
    optional: bool,
    decl: BlockId,
    alive: Option<BindingId>,
}

impl CellOwner {
    fn at(&self) -> Span {
        Span::new(self.span.file, self.span.start, self.span.start)
    }
}

#[derive(Clone)]
struct Walk {
    source: Expr,
    held: Option<BindingId>,
    pos: BindingId,
    span: Span,
}

struct Lower<'a> {
    resolution: &'a Resolution,
    mut_ref: &'a dyn Fn(Span) -> bool,
    lifted: HashMap<BindingId, String>,
    base: String,
    next_lifted: u32,
    decls: Vec<(String, Function, Vec<Capture>)>,
    blocks: Vec<Raw>,
    at: usize,
    next: u32,
    loops: Vec<Loop>,
    walks: Vec<Walk>,
    regions: Vec<Option<RegionId>>,
    region: RegionId,
    minted: u32,
    stepped: Vec<Stepped>,
    params_at_call: HashMap<BindingId, BindingId>,
    armed: Vec<Armed>,
    reasons: Vec<BindingId>,
    cell_frames: Vec<Vec<CellOwner>>,
    bound_create: Option<Span>,
    in_condition: Vec<Span>,
    condition_calls: HashMap<(u32, usize), Vec<Span>>,
}

impl<'a> Lower<'a> {
    fn new(
        resolution: &'a Resolution,
        mut_ref: &'a dyn Fn(Span) -> bool,
        base: &str,
        binding: Option<BindingId>,
    ) -> Lower<'a> {
        let mut lifted = HashMap::new();
        if let Some(binding) = binding {
            lifted.insert(binding, base.to_string());
        }
        Lower {
            resolution,
            mut_ref,
            lifted,
            base: base.to_string(),
            next_lifted: 0,
            decls: Vec::new(),
            blocks: vec![Raw {
                instrs: Vec::new(),
                end: None,
                region: RegionId(0),
            }],
            at: 0,
            next: 0,
            loops: Vec::new(),
            walks: Vec::new(),
            regions: vec![None],
            region: RegionId(0),
            minted: resolution.bindings.len() as u32 + 1,
            stepped: Vec::new(),
            params_at_call: HashMap::new(),
            reasons: Vec::new(),
            armed: Vec::new(),
            cell_frames: Vec::new(),
            bound_create: None,
            in_condition: Vec::new(),
            condition_calls: HashMap::new(),
        }
    }

    fn create_expr_span(e: &Expr) -> Option<Span> {
        match &e.kind {
            ExprKind::Create { .. } => Some(e.span),
            ExprKind::MethodCall { base, name, .. } if name == "or_stop" => {
                Self::create_expr_span(base)
            }
            ExprKind::OrReturn { base } => Self::create_expr_span(base),
            _ => None,
        }
    }

    fn merge_cell_frames(
        &mut self,
        live: &[(BlockId, Vec<Vec<CellOwner>>)],
        saved: &[Vec<CellOwner>],
    ) -> Vec<Vec<CellOwner>> {
        if live.is_empty() {
            return vec![Vec::new(); saved.len()];
        }
        let depth = live
            .iter()
            .map(|(_, frames)| frames.len())
            .min()
            .unwrap_or(0);
        let mut merged = Vec::with_capacity(depth);
        for level in 0..depth {
            let mut frame: Vec<CellOwner> = Vec::new();
            for (_, frames) in live {
                for entry in &frames[level] {
                    let known = frame
                        .iter()
                        .any(|c| c.binding == entry.binding);
                    if !known {
                        frame.push(entry.clone());
                    }
                }
            }
            for entry in &mut frame {
                let states: Vec<Option<Option<BindingId>>> = live
                    .iter()
                    .map(|(_, frames)| {
                        frames[level]
                            .iter()
                            .find(|c| c.binding == entry.binding)
                            .map(|c| c.alive)
                    })
                    .collect();
                if states.iter().all(|s| matches!(s, Some(None))) {
                    continue;
                }
                if let Some(flag) = Self::one_flag(&states) {
                    for ((block, _), state) in
                        live.iter().zip(&states)
                    {
                        if state.is_none() {
                            let at = entry.at();
                            self.write_alive(*block, flag, "0", at);
                        }
                    }
                    entry.alive = Some(flag);
                    continue;
                }
                let flag = self.mark_alive(entry, live, &states);
                entry.alive = Some(flag);
            }
            merged.push(frame);
        }
        merged
    }

    fn one_flag(
        states: &[Option<Option<BindingId>>],
    ) -> Option<BindingId> {
        let mut seen: Option<BindingId> = None;
        for state in states {
            let Some(Some(flag)) = state else {
                continue;
            };
            match seen {
                Some(was) if was != *flag => return None,
                None => seen = Some(*flag),
                _ => {}
            }
        }
        seen
    }

    fn mark_alive(
        &mut self,
        entry: &CellOwner,
        live: &[(BlockId, Vec<Vec<CellOwner>>)],
        states: &[Option<Option<BindingId>>],
    ) -> BindingId {
        let flag = self.minted();
        let at = entry.at();
        self.write_alive(entry.decl, flag, "1", at);
        for ((block, _), state) in live.iter().zip(states) {
            match state {
                Some(None) => {}
                None => self.write_alive(*block, flag, "0", at),
                Some(Some(other)) => {
                    let read = self.fresh();
                    self.push(
                        *block,
                        Instr::Set {
                            dest: read,
                            op: Op::Load {
                                binding: *other,
                                name: ALIVE.to_string(),
                            },
                            span: at,
                        },
                    );
                    self.push(
                        *block,
                        Instr::Store {
                            binding: flag,
                            name: ALIVE.to_string(),
                            value: read,
                            span: at,
                        },
                    );
                }
            }
        }
        flag
    }

    fn write_alive(
        &mut self,
        at: BlockId,
        binding: BindingId,
        text: &str,
        span: Span,
    ) {
        self.write_constant(at, binding, ALIVE, text, span);
    }

    fn push(&mut self, at: BlockId, instr: Instr) {
        self.blocks[at.0 as usize].instrs.push(instr);
    }

    fn moved_cell_source(&self, e: &Expr) -> Option<BindingId> {
        match &e.kind {
            ExprKind::Name(_) => self.resolution.use_at(e.span),
            ExprKind::OrReturn { base } => self.moved_cell_source(base),
            ExprKind::MethodCall { base, name, .. }
                if name == "or_stop" =>
            {
                self.moved_cell_source(base)
            }
            _ => None,
        }
    }

    fn drop_cell_anywhere(&mut self, id: BindingId) {
        for frame in &mut self.cell_frames {
            frame.retain(|c| c.binding != id);
        }
    }

    fn register_cell(
        &mut self,
        binding: BindingId,
        name: &str,
        span: Span,
        moved_from: Option<BindingId>,
    ) {
        let optional = self.resolution.is_optional_cell_owner(binding);
        let is_owner = self.resolution.is_cell_owner(binding) || optional;
        if !is_owner {
            if let Some(src) = moved_from {
                self.drop_cell_anywhere(src);
            }
            return;
        }
        let mut entry = CellOwner {
            binding,
            name: name.to_string(),
            span,
            optional,
            decl: self.here(),
            alive: None,
        };
        if let Some(src) = moved_from {
            entry.alive = self.alive_flag(src);
            if let Some(frame) = self.cell_frames.last_mut() {
                if let Some(slot) =
                    frame.iter_mut().find(|c| c.binding == src)
                {
                    *slot = entry;
                    return;
                }
            }
            self.drop_cell_anywhere(src);
        }
        if let Some(frame) = self.cell_frames.last_mut() {
            frame.push(entry);
        }
    }

    fn alive_flag(&self, id: BindingId) -> Option<BindingId> {
        self.cell_frames
            .iter()
            .flatten()
            .find(|c| c.binding == id)
            .and_then(|c| c.alive)
    }

    fn close_makes_blocks(&self) -> bool {
        self.cell_frames
            .iter()
            .flatten()
            .any(|c| c.optional || c.alive.is_some())
    }

    fn close_cells(&mut self, from: usize) {
        let Some(slice) = self.cell_frames.get(from..) else {
            return;
        };
        let to_close: Vec<CellOwner> = slice
            .iter()
            .rev()
            .flat_map(|frame| frame.iter().rev().cloned())
            .collect();
        for entry in to_close {
            if self.is_closed() {
                break;
            }
            match entry.alive {
                Some(flag) => self.close_if_alive(&entry, flag),
                None => self.close_owner(&entry),
            }
        }
    }

    fn close_if_alive(&mut self, entry: &CellOwner, flag: BindingId) {
        let at = entry.at();
        let read = self.fresh();
        self.lay(Instr::Set {
            dest: read,
            op: Op::Load {
                binding: flag,
                name: ALIVE.to_string(),
            },
            span: at,
        });
        let zero = self.fresh();
        self.lay(Instr::Set {
            dest: zero,
            op: Op::Const("0".to_string()),
            span: at,
        });
        let alive = self.fresh();
        self.lay(Instr::Set {
            dest: alive,
            op: Op::Binary {
                op: BinOp::Ne,
                left: read,
                right: zero,
            },
            span: at,
        });
        let close_blk = self.opened();
        let after_blk = self.opened();
        self.seal_with(End::Branch {
            cond: alive,
            then: close_blk,
            other: after_blk,
        });
        self.switch_to(close_blk);
        self.close_owner(entry);
        self.seal_with(End::Goto(after_blk));
        self.switch_to(after_blk);
    }

    fn close_owner(&mut self, entry: &CellOwner) {
        let loaded = self.fresh();
        self.lay(Instr::Set {
            dest: loaded,
            op: Op::Load {
                binding: entry.binding,
                name: entry.name.clone(),
            },
            span: entry.span,
        });
        if !entry.optional {
            let stopped = self.fresh();
            self.lay(Instr::Set {
                dest: stopped,
                op: Op::Drain {
                    cell: loaded,
                    explicit: false,
                },
                span: entry.span,
            });
            return;
        }
        let has = self.has_value(loaded, entry.span);
        let close_blk = self.opened();
        let after_blk = self.opened();
        self.seal_with(End::Branch {
            cond: has,
            then: close_blk,
            other: after_blk,
        });
        self.switch_to(close_blk);
        let again = self.fresh();
        self.lay(Instr::Set {
            dest: again,
            op: Op::Load {
                binding: entry.binding,
                name: entry.name.clone(),
            },
            span: entry.span,
        });
        let inner = self.fresh();
        self.lay(Instr::Set {
            dest: inner,
            op: Op::Inside(again),
            span: entry.span,
        });
        let stopped = self.fresh();
        self.lay(Instr::Set {
            dest: stopped,
            op: Op::Drain {
                cell: inner,
                explicit: false,
            },
            span: entry.span,
        });
        self.seal_with(End::Goto(after_blk));
        self.switch_to(after_blk);
    }

    fn minted(&mut self) -> BindingId {
        let id = BindingId(self.minted);
        self.minted += 1;
        id
    }

    fn fresh(&mut self) -> Reg {
        let r = Reg(self.next);
        self.next += 1;
        r
    }

    fn opened(&mut self) -> BlockId {
        self.blocks.push(Raw {
            instrs: Vec::new(),
            end: None,
            region: self.region,
        });
        BlockId((self.blocks.len() - 1) as u32)
    }

    fn switch_to(&mut self, to: BlockId) {
        self.at = to.0 as usize;
    }

    fn lift(&mut self, f: &Function, captures: Vec<Capture>) -> String {
        let name = format!("{}${}", self.base, self.next_lifted);
        self.next_lifted += 1;
        self.decls.push((name.clone(), f.clone(), captures));
        name
    }

    fn call_value(
        &mut self,
        callee: &Expr,
        args: &[Expr],
    ) -> Result<Op, Untranslated> {
        let mut all = vec![callee];
        all.extend(args);
        let mut values = self.operands(&all)?.into_iter();
        Ok(Op::CallValue {
            callee: values.next().expect("callee operand"),
            args: values.collect(),
        })
    }

    fn here(&self) -> BlockId {
        BlockId(self.at as u32)
    }

    fn opened_region(&mut self) -> RegionId {
        self.regions.push(Some(self.region));
        RegionId((self.regions.len() - 1) as u32)
    }

    fn is_closed(&self) -> bool {
        self.blocks[self.at].end.is_some()
    }

    fn lay(&mut self, instr: Instr) {
        if !self.is_closed() {
            if !self.in_condition.is_empty() {
                let idx = self.blocks[self.at].instrs.len();
                self.condition_calls.insert(
                    (self.at as u32, idx),
                    self.in_condition.clone(),
                );
            }
            self.blocks[self.at].instrs.push(instr);
        }
    }

    fn seal_with(&mut self, end: End) {
        if !self.is_closed() {
            self.blocks[self.at].end = Some(end);
        }
    }

    fn lowered(&mut self, e: &Expr) -> Result<Reg, Untranslated> {
        if is_fork(e, self.resolution) {
            let name = fork_name(e);
            let id = self.minted();
            self.lower_into(id, name, e.span, e)?;
            return Ok(self.read_minted(id, name, e.span));
        }
        let op = match &e.kind {
            ExprKind::Char(c) => Op::Const(format!("{c:?}")),
            ExprKind::Int(text)
            | ExprKind::Dec(text)
            | ExprKind::Float(text) => Op::Const(text.clone()),
            ExprKind::Bool(yes) => Op::Const(
                if *yes { "true" } else { "false" }.to_string(),
            ),
            ExprKind::Name(name) if self.resolution.function_name(name, e.span) => {
                Op::FnValue { name: name.clone(), captured: Vec::new() }
            }
            ExprKind::Name(name)
                if self
                    .resolution
                    .use_at(e.span)
                    .is_some_and(|id| self.lifted.contains_key(&id)) =>
            {
                let id = self
                    .resolution
                    .use_at(e.span)
                    .expect("checked just above");
                Op::FnValue {
                    name: self.lifted[&id].clone(),
                    captured: Vec::new(),
                }
            }
            ExprKind::Name(name) => {
                let binding = self
                    .resolution
                    .use_at(e.span)
                    .ok_or(Untranslated(e.span))?;
                let binding = self
                    .params_at_call
                    .get(&binding)
                    .copied()
                    .unwrap_or(binding);
                let constant = self
                    .resolution
                    .binding(binding)
                    .is_some_and(|b| b.kind == BindingKind::Constant);
                if constant {
                    Op::BeforeRun { name: name.clone() }
                } else {
                    Op::Load {
                        binding,
                        name: name.clone(),
                    }
                }
            }
            ExprKind::Unary {
                op: UnOp::Neg,
                value,
            } if matches!(value.kind, ExprKind::Int(_)) => {
                let ExprKind::Int(text) = &value.kind else {
                    return Err(Untranslated(e.span));
                };
                Op::Const(format!("-{text}"))
            }
            ExprKind::Unary { op, value } => Op::Unary {
                op: *op,
                value: self.lowered(value)?,
            },
            ExprKind::Binary { op, left, right }
                if !matches!(op, BinOp::And | BinOp::Or) =>
            {
                let got = self.operands(&[left, right])?;
                Op::Binary {
                    op: *op,
                    left: got[0],
                    right: got[1],
                }
            }
            ExprKind::Within { at, list } => {
                let got = self.operands(&[at, list])?;
                Op::Within {
                    at: got[0],
                    list: got[1],
                }
            }
            ExprKind::CallValue { callee, args } => self.call_value(callee, args)?,
            ExprKind::Fn(f) => {
                let mut captured = Vec::new();
                for c in &f.captures {
                    let name = Expr {
                        kind: ExprKind::Name(c.name.clone()),
                        span: c.name_span,
                    };
                    let value = self.lowered(&name)?;
                    if c.copy {
                        let dest = self.fresh();
                        self.lay(Instr::Set {
                            dest,
                            op: Op::MethodCall {
                                base: value,
                                name: "copy".to_string(),
                                args: Vec::new(),
                            },
                            span: c.span,
                        });
                        captured.push(dest);
                    } else {
                        captured.push(value);
                    }
                }
                Op::FnValue {
                    name: self.lift(&f.lifted(), f.captures.clone()),
                    captured,
                }
            }
            ExprKind::Call { callee, args, .. } => {
                let head = Expr::call_head(callee, e.span);
                let lifted = self
                    .resolution
                    .use_at(head.span)
                    .and_then(|id| self.lifted.get(&id))
                    .cloned();
                if let Some(name) = lifted {
                    Op::Call { callee: name, args: self.each(args)? }
                } else if let Some(head) =
                    self.resolution.local_call(callee, e.span)
                {
                    self.call_value(&head, args)?
                } else {
                    Op::Call { callee: callee.clone(), args: self.each(args)? }
                }
            }

            ExprKind::MethodCall {
                base,
                name,
                name_span,
                args,
            } if name == "push~" || name == "put~" => {
                return self.undoable_change(e, *name_span, base, name, args);
            }
            ExprKind::MethodCall {
                base, name, args, ..
            } => {
                let mut all: Vec<&Expr> = vec![base];
                all.extend(args.iter());
                let mut got = self.operands(&all)?;
                let base = got.remove(0);
                Op::MethodCall {
                    base,
                    name: name.clone(),
                    args: got,
                }
            }
            ExprKind::Index { base, at } => {
                let got = self.operands(&[base, at])?;
                Op::Index {
                    base: got[0],
                    at: got[1],
                }
            }
            ExprKind::ListLit(items) => Op::List(self.each(items)?),
            ExprKind::Create { name, args } => Op::Create {
                name: name.clone(),
                args: self.each(args)?,
            },
            ExprKind::Ask(inner) => self.letter(Letter::Ask, inner)?,
            ExprKind::Range { start, end } => {
                let mut all: Vec<&Expr> = vec![start];
                all.extend(end.as_deref());
                let got = self.operands(&all)?;
                Op::Range {
                    start: got[0],
                    end: got.get(1).copied(),
                }
            }
            ExprKind::Member { base, name, .. }
                if matches!(base.kind, ExprKind::Name(_))
                    && self.resolution.use_at(base.span).is_none() =>
            {
                Op::Variant {
                    name: self.variant_name(base, name)?,
                    fields: Vec::new(),
                }
            }
            ExprKind::Member { base, name, .. } => Op::Field {
                base: self.lowered(base)?,
                name: name.clone(),
            },
            ExprKind::VariantLit {
                base,
                variant,
                fields,
                ..
            } => {
                let name = self.variant_name(base, variant)?;
                Op::Variant {
                    name,
                    fields: self.named(fields)?,
                }
            }
            ExprKind::StructLit { name, fields, .. } => Op::Record {
                name: name.clone(),
                fields: self.named(fields)?,
            },
            ExprKind::Str(parts)
                if parts
                    .iter()
                    .all(|p| matches!(p, StrPart::Text(_))) =>
            {
                let mut text = String::from("\"");
                for p in parts {
                    if let StrPart::Text(t) = p {
                        text.push_str(t);
                    }
                }
                text.push('"');
                Op::Const(text)
            }
            ExprKind::Str(parts) => {
                let inner: Vec<&Expr> = parts
                    .iter()
                    .filter_map(|p| match p {
                        StrPart::Expr(x) => Some(x),
                        StrPart::Text(_) | StrPart::Why(_) => None,
                    })
                    .collect();
                let mut values = self.operands(&inner)?.into_iter();
                let mut pieces = Vec::with_capacity(parts.len());
                for p in parts {
                    match p {
                        StrPart::Text(t) => {
                            pieces.push(Piece::Text(t.clone()));
                        }
                        StrPart::Expr(_) => {
                            let r = values
                                .next()
                                .expect("значение подстановки есть");
                            pieces.push(Piece::Value(r));
                        }
                        StrPart::Why(at) => {
                            let id = *self
                                .reasons
                                .last()
                                .ok_or(Untranslated(*at))?;
                            let r = self.read_minted(id, PARKED, *at);
                            pieces.push(Piece::Value(r));
                        }
                    }
                }
                Op::Join(pieces)
            }
            ExprKind::Empty => Op::Const("empty".to_string()),
            _ => return Err(Untranslated(e.span)),
        };
        let dest = self.fresh();
        self.lay(Instr::Set {
            dest,
            op,
            span: e.span,
        });
        if matches!(e.kind, ExprKind::Create { .. })
            && self.bound_create != Some(e.span)
        {
            let id = self.minted();
            self.lay(Instr::Store {
                binding: id,
                name: "$cell".to_string(),
                value: dest,
                span: e.span,
            });
            let decl = self.here();
            if let Some(frame) = self.cell_frames.last_mut() {
                frame.push(CellOwner {
                    binding: id,
                    name: "$cell".to_string(),
                    span: e.span,
                    optional: false,
                    decl,
                    alive: None,
                });
            }
        }
        Ok(dest)
    }

    fn each(
        &mut self,
        args: &[Expr],
    ) -> Result<Vec<Reg>, Untranslated> {
        let all: Vec<&Expr> = args.iter().collect();
        self.operands(&all)
    }

    fn named(
        &mut self,
        fields: &[(String, Span, Expr)],
    ) -> Result<Vec<(String, Reg)>, Untranslated> {
        let values: Vec<&Expr> = fields.iter().map(|f| &f.2).collect();
        let got = self.operands(&values)?;
        Ok(fields.iter().map(|f| f.0.clone()).zip(got).collect())
    }

    fn operands(
        &mut self,
        exprs: &[&Expr],
    ) -> Result<Vec<Reg>, Untranslated> {
        enum Wait {
            Here(Reg),
            Named(BindingId, Span),
        }
        let mut waits = Vec::new();
        for (i, e) in exprs.iter().enumerate() {
            let later = exprs[i + 1..].iter()
                .any(|x| forks(x, self.resolution));
            let value = self.lowered(e)?;
            if later {
                let id = self.minted();
                self.lay(Instr::Store {
                    binding: id,
                    name: PARKED.to_string(),
                    value,
                    span: e.span,
                });
                waits.push(Wait::Named(id, e.span));
            } else {
                waits.push(Wait::Here(value));
            }
        }
        let mut out = Vec::new();
        for w in waits {
            out.push(match w {
                Wait::Here(r) => r,
                Wait::Named(id, at) => {
                    self.read_minted(id, PARKED, at)
                }
            });
        }
        Ok(out)
    }

    fn store_inside(
        &mut self,
        held: Reg,
        binding: BindingId,
        name: &str,
        span: Span,
    ) -> Reg {
        let inside = self.fresh();
        self.lay(Instr::Set {
            dest: inside,
            op: Op::Inside(held),
            span,
        });
        self.lay(Instr::Store {
            binding,
            name: name.to_string(),
            value: inside,
            span,
        });
        inside
    }

    fn stepped(
        &mut self,
        binding: BindingId,
        value: Reg,
        layer: Layer,
        step: Span,
    ) {
        self.stepped.push(Stepped {
            binding,
            value,
            layer,
            step,
        });
    }

    fn has_value(&mut self, held: Reg, span: Span) -> Reg {
        let has = self.fresh();
        self.lay(Instr::Set {
            dest: has,
            op: Op::Present(held),
            span,
        });
        has
    }

    fn lower_into(
        &mut self,
        binding: BindingId,
        name: &str,
        span: Span,
        e: &Expr,
    ) -> Result<(), Untranslated> {
        let reads = self.resolution.reads_within(e.span, binding);
        if is_fork(e, self.resolution) && reads {
            let own = fork_name(e);
            let id = self.minted();
            self.lower_into(id, own, e.span, e)?;
            let got = self.read_minted(id, own, e.span);
            self.lay(Instr::Store {
                binding,
                name: name.to_string(),
                value: got,
                span,
            });
            return Ok(());
        }
        match &e.kind {
            ExprKind::MethodCall { base, name: method, args, .. }
                if method == "or_stop"
                    && args.len() == 1
                    && self.resolution.is_lazy_stop(args[0].span) =>
            {
                self.stop_into((binding, name, span), e, base, args)?
            }
            ExprKind::Call { callee, args, .. }
                if self.resolution.checks_entry(callee, e.span) =>
            {
                self.guarded_into((binding, name, span), e.span,
                callee, args)?
            }
            ExprKind::Match(m) => {
                self.match_into(Some((binding, name, span)), m)?
            }
            ExprKind::Arena(a) => {
                self.arena_into(Some((binding, name, span)), a)?
            }
            ExprKind::Block(b) => {
                self.block_into(Some((binding, name, span)), b)?
            }
            ExprKind::Maybe {
                base,
                name: field,
                ..
            } => self.maybe_into(
                (binding, name, span),
                e.span,
                base,
                field,
            )?,
            ExprKind::Chain { first, rest } => {
                self.comparisons_into(
                    binding, name, span, first, rest,
                )?
            }
            ExprKind::OrReturn { base } => {
                let held = self.lowered(base)?;
                let temp_id = self.minted();
                self.lay(Instr::Store {
                    binding: temp_id,
                    name: "held".to_string(),
                    value: held,
                    span: base.span,
                });
                let has = self.has_value(held, base.span);
                self.left_unless(has, Some((temp_id, base.span)))?;
                let held_in_cont = self.read_minted(
                    temp_id,
                    "held",
                    base.span,
                );
                let got = self.store_inside(
                    held_in_cont,
                    binding,
                    name,
                    span,
                );
                self.stepped(binding, got, Layer::Produced, e.span);
            }
            ExprKind::ChainCall {
                base,
                op,
                op_span,
                block,
            } => self.chain_into(
                (binding, name, span),
                base,
                (*op, *op_span, e.span),
                block,
            )?,
            ExprKind::SearchCall {
                base,
                op,
                op_span,
                head,
            } => self.search_into(
                Some((binding, name, span)),
                base,
                *op,
                head,
                (*op_span, e.span),
            )?,
            ExprKind::Binary {
                op: op @ (BinOp::And | BinOp::Or),
                left,
                right,
            } => {
                self.lower_into(binding, name, span, left)?;
                let got = self.fresh();
                self.lay(Instr::Set {
                    dest: got,
                    op: Op::Load {
                        binding,
                        name: name.to_string(),
                    },
                    span: left.span,
                });
                let rest = self.opened();
                let after = self.opened();
                let (then, other) = if *op == BinOp::And {
                    (rest, after)
                } else {
                    (after, rest)
                };
                self.seal_with(End::Branch {
                    cond: got,
                    then,
                    other,
                });
                self.switch_to(rest);
                self.lower_into(binding, name, span, right)?;
                self.seal_with(End::Goto(after));
                self.switch_to(after);
            }
            _ => {
                let value = self.lowered(e)?;
                self.lay(Instr::Store {
                    binding,
                    name: name.to_string(),
                    value,
                    span,
                });
            }
        }
        Ok(())
    }

    fn comparisons_into(
        &mut self,
        binding: BindingId,
        name: &str,
        span: Span,
        first: &Expr,
        rest: &[(BinOp, Expr)],
    ) -> Result<(), Untranslated> {
        let after = self.opened();
        let mut left = self.lowered(first)?;
        for (i, (op, next)) in rest.iter().enumerate() {
            let right = self.lowered(next)?;
            let more = i + 1 < rest.len();
            let kept = if more && !self.is_place(next) {
                let id = self.minted();
                self.lay(Instr::Store {
                    binding: id,
                    name: PARKED.to_string(),
                    value: right,
                    span: next.span,
                });
                Some(id)
            } else {
                None
            };
            let cond = self.fresh();
            self.lay(Instr::Set {
                dest: cond,
                op: Op::Binary {
                    op: *op,
                    left,
                    right,
                },
                span: next.span,
            });
            self.lay(Instr::Store {
                binding,
                name: name.to_string(),
                value: cond,
                span,
            });
            if !more {
                break;
            }
            let rest_block = self.opened();
            self.seal_with(End::Branch {
                cond,
                then: rest_block,
                other: after,
            });
            self.switch_to(rest_block);
            left = match kept {
                Some(id) => self.read_minted(id, PARKED, next.span),
                None => self.lowered(next)?,
            };
        }
        self.seal_with(End::Goto(after));
        self.switch_to(after);
        Ok(())
    }

    fn chain_into(
        &mut self,
        (binding, name, span): (BindingId, &str, Span),
        base: &Expr,
        (op, op_span, whole): (ChainOp, Span, Span),
        block: &InlineBlock,
    ) -> Result<(), Untranslated> {
        let refused = Err(Untranslated(span));
        let paired = with_call(base).filter(|_| {
            op == ChainOp::Then && block.params.len() == 2
        });
        if paired.is_none()
            && matches!(op, ChainOp::Then | ChainOp::When)
            && block.params.len() != 1
        {
            return refused;
        }
        if !block.body.tail {
            return refused;
        }
        let target = Some((binding, name, span));
        if let Some((first, other)) = paired {
            let after = self.opened();
            let pair = (first, other, whole);
            self.with_into(target, pair, block, after)?;
            self.switch_to(after);
            return Ok(());
        }
        let parts = block.body.statements.split_last();
        let Some((Stmt::Expr(tail), head)) = parts else {
            return refused;
        };
        let prev_bound = self.bound_create;
        if op == ChainOp::Then {
            self.bound_create = Self::create_expr_span(base);
        }
        let held = self.lowered(base)?;
        self.bound_create = prev_bound;
        if let Some(src) = self.moved_cell_source(base) {
            if self.resolution.is_optional_cell_owner(src) {
                self.drop_cell_anywhere(src);
            }
        }
        let mut cell_param = None;
        for (param, at) in &block.params {
            let id = self
                .resolution
                .declared_at(*at, param)
                .ok_or(Untranslated(*at))?;
            self.store_inside(held, id, param, *at);
            if op == ChainOp::Then &&
            self.resolution.is_cell_owner(id) {
                cell_param = Some((id, param.clone(), *at));
            }
        }
        if op == ChainOp::OrElse {
            let got = self.store_inside(held, binding, name, span);
            self.stepped(binding, got, Layer::Produced, whole);
        } else {
            self.lay(Instr::Store {
                binding,
                name: name.to_string(),
                value: held,
                span,
            });
            self.stepped(binding, held, Layer::Carried, whole);
        }
        let frame = op == ChainOp::OrElse
            && self.open_reason(held, block.body.span);
        let has = self.has_value(held, base.span);
        let run = self.opened();
        let after = self.opened();
        let (then, other) = if op == ChainOp::OrElse {
            (after, run)
        } else {
            (run, after)
        };
        self.seal_with(End::Branch {
            cond: has,
            then,
            other,
        });
        self.switch_to(run);
        self.cell_frames.push(Vec::new());
        if let Some((id, param, at)) = cell_param {
            self.register_cell(id, &param, at, None);
        }
        for s in head {
            self.lower_stmt(s)?;
        }
        if op == ChainOp::When {
            let keep = self.lowered(tail)?;
            let reject = self.opened();
            self.seal_with(End::Branch {
                cond: keep,
                then: after,
                other: reject,
            });
            self.switch_to(reject);
            let empty = self.fresh();
            self.lay(Instr::Set {
                dest: empty,
                op: Op::Const("empty".to_string()),
                span: op_span,
            });
            self.lay(Instr::Store {
                binding,
                name: name.to_string(),
                value: empty,
                span,
            });
            self.stepped(binding, empty, Layer::Carried, whole);
        } else {
            let value = self.lowered(tail)?;
            self.lay(Instr::Store {
                binding,
                name: name.to_string(),
                value,
                span,
            });
            self.stepped(binding, value, Layer::Produced, whole);
        }
        if !self.is_closed() {
            let depth = self.cell_frames.len() - 1;
            self.close_cells(depth);
        }
        self.cell_frames.pop();
        if frame {
            self.reasons.pop();
        }
        self.seal_with(End::Goto(after));
        self.switch_to(after);
        Ok(())
    }

    fn chain_stmt(&mut self, e: &Expr) -> Result<(), Untranslated> {
        let refused = Err(Untranslated(e.span));
        let ExprKind::ChainCall {
            base,
            op,
            op_span: _,
            block,
        } = &e.kind
        else {
            return refused;
        };
        let after_then = matches!(
            base.kind,
            ExprKind::ChainCall {
                op: ChainOp::Then,
                ..
            }
        );
        if *op == ChainOp::OrElse && !after_then {
            return self.or_else_stmt(base, block);
        }
        if *op == ChainOp::Then && block.params.len() == 2 {
            let Some((first, other)) = with_call(base) else {
                return refused;
            };
            let after = self.opened();
            let pair = (first, other, e.span);
            self.with_into(None, pair, block, after)?;
            self.switch_to(after);
            return Ok(());
        }
        let (then, other) = match (op, &base.kind) {
            (ChainOp::Then, _) => (block, None),
            (
                ChainOp::OrElse,
                ExprKind::ChainCall {
                    op: ChainOp::Then,
                    block: then,
                    ..
                },
            ) if block.params.is_empty() => (then, Some(block)),
            _ => return refused,
        };
        let receiver = match other {
            Some(_) => {
                let ExprKind::ChainCall { base, .. } = &base.kind
                else {
                    return refused;
                };
                base
            }
            None => base,
        };
        let [(param, at)] = &then.params[..] else {
            return refused;
        };
        let id = self
            .resolution
            .declared_at(*at, param)
            .ok_or(Untranslated(*at))?;
        let owns_cell = self.resolution.is_cell_owner(id);
        let prev_bound = self.bound_create;
        if owns_cell {
            self.bound_create = Self::create_expr_span(receiver);
        }
        let held = self.lowered(receiver)?;
        self.bound_create = prev_bound;
        if owns_cell {
            if let Some(src) = self.moved_cell_source(receiver) {
                if self.resolution.is_optional_cell_owner(src) {
                    self.drop_cell_anywhere(src);
                }
            }
        }
        self.store_inside(held, id, param, *at);
        let frame = match other {
            Some(block) => self.open_reason(held, block.body.span),
            None => false,
        };
        let has = self.has_value(held, receiver.span);
        let run = self.opened();
        let rest = self.opened();
        let after = self.opened();
        self.seal_with(End::Branch {
            cond: has,
            then: run,
            other: rest,
        });
        let saved = self.cell_frames.clone();
        let mut live = Vec::new();
        self.switch_to(run);
        if owns_cell {
            self.cell_frames.push(Vec::new());
            self.register_cell(id, param, *at, None);
        }
        self.lower_block(&then.body)?;
        if owns_cell {
            if !self.is_closed() {
                let depth = self.cell_frames.len() - 1;
                self.close_cells(depth);
            }
            self.cell_frames.pop();
        }
        if !self.is_closed() {
            live.push((self.here(), self.cell_frames.clone()));
        }
        self.seal_with(End::Goto(after));
        self.cell_frames = saved.clone();
        self.switch_to(rest);
        if let Some(block) = other {
            self.lower_block(&block.body)?;
        }
        if frame {
            self.reasons.pop();
        }
        if !self.is_closed() {
            live.push((self.here(), self.cell_frames.clone()));
        }
        self.seal_with(End::Goto(after));
        self.cell_frames = self.merge_cell_frames(&live, &saved);
        self.switch_to(after);
        Ok(())
    }

    fn maybe_into(
        &mut self,
        (binding, name, span): (BindingId, &str, Span),
        whole: Span,
        base: &Expr,
        field: &str,
    ) -> Result<(), Untranslated> {
        let held = self.lowered(base)?;
        let kept = if self.is_place(base) {
            None
        } else {
            let id = self.minted();
            self.lay(Instr::Store {
                binding: id,
                name: PARKED.to_string(),
                value: held,
                span: base.span,
            });
            Some(id)
        };
        self.lay(Instr::Store {
            binding,
            name: name.to_string(),
            value: held,
            span,
        });
        self.stepped(binding, held, Layer::Carried, whole);
        let has = self.has_value(held, base.span);
        let run = self.opened();
        let after = self.opened();
        self.seal_with(End::Branch {
            cond: has,
            then: run,
            other: after,
        });
        self.switch_to(run);
        let here = self.again(base, kept, PARKED)?;
        let inside = self.fresh();
        self.lay(Instr::Set {
            dest: inside,
            op: Op::Inside(here),
            span: base.span,
        });
        let got = self.fresh();
        self.lay(Instr::Set {
            dest: got,
            op: Op::Field {
                base: inside,
                name: field.to_string(),
            },
            span,
        });
        self.lay(Instr::Store {
            binding,
            name: name.to_string(),
            value: got,
            span,
        });
        self.stepped(binding, got, Layer::Produced, whole);
        self.seal_with(End::Goto(after));
        self.switch_to(after);
        Ok(())
    }

    fn or_else_stmt(
        &mut self,
        base: &Expr,
        block: &InlineBlock,
    ) -> Result<(), Untranslated> {
        let held = self.lowered(base)?;
        let frame = self.open_reason(held, block.body.span);
        let has = self.has_value(held, base.span);
        let run = self.opened();
        let after = self.opened();
        self.seal_with(End::Branch {
            cond: has,
            then: after,
            other: run,
        });
        self.switch_to(run);
        self.lower_block(&block.body)?;
        if frame {
            self.reasons.pop();
        }
        self.seal_with(End::Goto(after));
        self.switch_to(after);
        Ok(())
    }

    fn with_into(
        &mut self,
        target: Option<(BindingId, &str, Span)>,
        (first, other, whole): (&Expr, &Expr, Span),
        block: &InlineBlock,
        missing: BlockId,
    ) -> Result<(), Untranslated> {
        let mut park = |expr: &Expr| {
            let value = self.lowered(expr)?;
            let kept = self.minted();
            self.lay(Instr::Store {
                binding: kept,
                name: PARKED.to_string(),
                value,
                span: expr.span,
            });
            Ok::<_, Untranslated>(kept)
        };
        let receivers = [first, other];
        let parked = [park(first)?, park(other)?];
        for (kept, expr) in parked.into_iter().zip(receivers) {
            let value = self.read_minted(kept, PARKED, expr.span);
            let cond = self.has_value(value, expr.span);
            let full = self.opened();
            let empty = if target.is_some() {
                self.opened()
            } else {
                missing
            };
            self.seal_with(End::Branch {
                cond,
                then: full,
                other: empty,
            });
            if let Some((id, name, span)) = target {
                self.switch_to(empty);
                let value = self.read_minted(kept, PARKED, expr.span);
                self.lay(Instr::Store {
                    binding: id,
                    name: name.to_string(),
                    value,
                    span,
                });
                self.stepped(id, value, Layer::Carried, whole);
                self.seal_with(End::Goto(missing));
            }
            self.switch_to(full);
        }
        let mut cell_params = Vec::new();
        for ((param, at), (kept, expr)) in
            block.params.iter().zip(parked.into_iter().zip(receivers))
        {
            let id = self
                .resolution
                .declared_at(*at, param)
                .ok_or(Untranslated(*at))?;
            let held = self.read_minted(kept, PARKED, expr.span);
            self.store_inside(held, id, param, *at);
            if self.resolution.is_cell_owner(id) {
                cell_params.push((id, param.clone(), *at));
            }
        }
        if !cell_params.is_empty() {
            self.cell_frames.push(Vec::new());
            for (id, param, at) in &cell_params {
                self.register_cell(*id, param, *at, None);
            }
        }
        match target {
            Some((id, name, span)) => {
                let parts = block.body.statements.split_last();
                let Some((Stmt::Expr(tail), head)) = parts else {
                    return Err(Untranslated(block.body.span));
                };
                if !block.body.tail {
                    return Err(Untranslated(block.body.span));
                }
                for s in head {
                    self.lower_stmt(s)?;
                }
                let value = self.lowered(tail)?;
                self.lay(Instr::Store {
                    binding: id,
                    name: name.to_string(),
                    value,
                    span,
                });
                self.stepped(id, value, Layer::Produced, whole);
            }
            None => self.lower_block(&block.body)?,
        }
        if !cell_params.is_empty() {
            if !self.is_closed() {
                let depth = self.cell_frames.len() - 1;
                self.close_cells(depth);
            }
            self.cell_frames.pop();
        }
        self.seal_with(End::Goto(missing));
        Ok(())
    }

    fn search_into(
        &mut self,
        target: Option<(BindingId, &str, Span)>,
        base: &Expr,
        op: SearchOp,
        head: &SearchHead,
        (op_span, whole): (Span, Span),
    ) -> Result<(), Untranslated> {
        let held = if self.is_place(base) {
            None
        } else {
            let value = self.lowered(base)?;
            let id = self.minted();
            self.lay(Instr::Store {
                binding: id,
                name: "walk".to_string(),
                value,
                span: base.span,
            });
            Some(id)
        };
        if let Some((id, name, span)) = target {
            let (text, layer, at) = match op {
                SearchOp::Find => ("empty", Layer::Carried, op_span),
                SearchOp::Any => ("false", Layer::Produced, span),
                SearchOp::Count => ("0", Layer::Produced, span),
            };
            let init = self.fresh();
            self.lay(Instr::Set {
                dest: init,
                op: Op::Const(text.to_string()),
                span: at,
            });
            self.lay(Instr::Store {
                binding: id,
                name: name.to_string(),
                value: init,
                span,
            });
            self.stepped(id, init, layer, whole);
        }
        enum Rule {
            Value(Reg),
            Range { start: Reg, end: Option<Reg> },
            Predicate {
                callee: String,
                takes_ref: bool,
                arg_span: Span,
            },
            Pattern,
            Cond,
        }
        let rule = match head {
            SearchHead::Arg(arg) => match &arg.kind {
                ExprKind::Range { start, end } => {
                    let start = self.lowered(start)?;
                    let end = match end {
                        Some(end) => Some(self.lowered(end)?),
                        None => None,
                    };
                    Rule::Range { start, end }
                }
                ExprKind::Name(callee)
                    if
                    self.resolution.predicate_at(arg.span).is_some() =>
                {
                    let takes_ref = self
                        .resolution
                        .predicate_at(arg.span)
                        .unwrap_or(false);
                    Rule::Predicate {
                        callee: callee.clone(),
                        takes_ref,
                        arg_span: arg.span,
                    }
                }
                _ => Rule::Value(self.lowered(arg)?),
            },
            SearchHead::Pattern { .. } => Rule::Pattern,
            SearchHead::Bind { .. } => Rule::Cond,
        };
        let pos_id = self.minted();
        let zero = self.fresh();
        self.lay(Instr::Set {
            dest: zero,
            op: Op::Const("0".to_string()),
            span: base.span,
        });
        self.lay(Instr::Store {
            binding: pos_id,
            name: "place".to_string(),
            value: zero,
            span: base.span,
        });
        let again = self.opened();
        let body = self.opened();
        let hit = self.opened();
        let miss = self.opened();
        let after = self.opened();
        self.seal_with(End::Goto(again));

        self.switch_to(again);
        let walk = Walk {
            source: base.clone(),
            held,
            pos: pos_id,
            span: whole,
        };
        let more = self.walk_more(&walk)?;
        self.seal_with(End::Branch {
            cond: more,
            then: body,
            other: after,
        });

        self.switch_to(body);
        let source = self.again(base, held, "walk")?;
        let at_reg = self.read_minted(pos_id, "place", whole);
        let elem_span = match head {
            SearchHead::Bind { pattern_span, .. } => *pattern_span,
            SearchHead::Pattern { span, .. } => *span,
            SearchHead::Arg(arg) => match &arg.kind {
                ExprKind::Range { start, .. } => start.span,
                _ => arg.span,
            },
        };
        let (item, item_name, item_span) = match head {
            SearchHead::Bind {
                pattern: Pattern::Bind { name, span },
                ..
            } => {
                let id = self
                    .resolution
                    .declared_at(*span, name)
                    .ok_or(Untranslated(*span))?;
                (id, name.clone(), *span)
            }
            SearchHead::Arg(_)
            | SearchHead::Pattern { .. }
            | SearchHead::Bind { .. } => {
                (self.minted(), "walk".to_string(), elem_span)
            }
        };
        let next = self.fresh();
        self.lay(Instr::Set {
            dest: next,
            op: Op::Next {
                source,
                at: at_reg,
            },
            span: elem_span,
        });
        self.lay(Instr::Store {
            binding: item,
            name: item_name.clone(),
            value: next,
            span: item_span,
        });
        let one = self.fresh();
        self.lay(Instr::Set {
            dest: one,
            op: Op::Const("1".to_string()),
            span: base.span,
        });
        let next_pos = self.fresh();
        self.lay(Instr::Set {
            dest: next_pos,
            op: Op::Binary {
                op: BinOp::Add,
                left: at_reg,
                right: one,
            },
            span: base.span,
        });
        self.lay(Instr::Store {
            binding: pos_id,
            name: "place".to_string(),
            value: next_pos,
            span: whole,
        });
        match (&rule, head) {
            (Rule::Value(target_reg), _) => {
                let same = self.fresh();
                self.lay(Instr::Set {
                    dest: same,
                    op: Op::Binary {
                        op: BinOp::Eq,
                        left: next,
                        right: *target_reg,
                    },
                    span: whole,
                });
                self.seal_with(End::Branch {
                    cond: same,
                    then: hit,
                    other: miss,
                });
            }
            (Rule::Range { start, end }, _) => {
                let lower = self.fresh();
                self.lay(Instr::Set {
                    dest: lower,
                    op: Op::Binary {
                        op: BinOp::Ge,
                        left: next,
                        right: *start,
                    },
                    span: whole,
                });
                match end {
                    Some(end) => {
                        let upper_block = self.opened();
                        self.seal_with(End::Branch {
                            cond: lower,
                            then: upper_block,
                            other: miss,
                        });
                        self.switch_to(upper_block);
                        let upper = self.fresh();
                        self.lay(Instr::Set {
                            dest: upper,
                            op: Op::Binary {
                                op: BinOp::Lt,
                                left: next,
                                right: *end,
                            },
                            span: whole,
                        });
                        self.seal_with(End::Branch {
                            cond: upper,
                            then: hit,
                            other: miss,
                        });
                    }
                    None => {
                        self.seal_with(End::Branch {
                            cond: lower,
                            then: hit,
                            other: miss,
                        });
                    }
                }
            }
            (Rule::Predicate { callee, takes_ref, arg_span }, _) => {
                let elem = self.read_minted(item, &item_name,
                item_span);
                let passed = if *takes_ref {
                    let ref_span = Span::new(
                        arg_span.file,
                        arg_span.end,
                        arg_span.end,
                    );
                    let r = self.fresh();
                    self.lay(Instr::Set {
                        dest: r,
                        op: Op::MethodCall {
                            base: elem,
                            name: "ref".to_string(),
                            args: Vec::new(),
                        },
                        span: ref_span,
                    });
                    r
                } else {
                    elem
                };
                let matched = self.fresh();
                self.lay(Instr::Set {
                    dest: matched,
                    op: Op::Call {
                        callee: callee.clone(),
                        args: vec![passed],
                    },
                    span: op_span,
                });
                self.seal_with(End::Branch {
                    cond: matched,
                    then: hit,
                    other: miss,
                });
            }
            (Rule::Pattern, SearchHead::Pattern { pattern, span }) => {
                self.test_pattern(next, pattern, hit, miss, *span)?;
            }
            (
                Rule::Cond,
                SearchHead::Bind {
                    pattern,
                    pattern_span,
                    cond,
                },
            ) => {
                if matches!(pattern, Pattern::Bind { .. }) {
                    self.walks.push(walk.clone());
                    let got = self.lowered(cond)?;
                    self.walks.pop();
                    self.seal_with(End::Branch {
                        cond: got,
                        then: hit,
                        other: miss,
                    });
                } else {
                    let check_ok = self.opened();
                    self.test_pattern(
                        next,
                        pattern,
                        check_ok,
                        miss,
                        *pattern_span,
                    )?;
                    self.switch_to(check_ok);
                    let elem_val =
                        self.read_minted(item, &item_name, item_span);
                    self.bind_pattern(elem_val, pattern)?;
                    self.walks.push(walk.clone());
                    let got = self.lowered(cond)?;
                    self.walks.pop();
                    self.seal_with(End::Branch {
                        cond: got,
                        then: hit,
                        other: miss,
                    });
                }
            }
            (Rule::Pattern | Rule::Cond, _) => {
                return Err(Untranslated(whole));
            }
        }
        self.switch_to(miss);
        self.seal_with(End::Goto(again));
        self.switch_to(hit);
        if op != SearchOp::Count {
            self.walk_more(&walk)?;
        }
        match op {
            SearchOp::Find => {
                if let Some((id, name, span)) = target {
                    let got =
                        self.read_minted(item, &item_name, item_span);
                    self.lay(Instr::Store {
                        binding: id,
                        name: name.to_string(),
                        value: got,
                        span,
                    });
                    self.stepped(id, got, Layer::Produced, whole);
                }
                self.seal_with(End::Goto(after));
            }
            SearchOp::Any => {
                if let Some((id, name, span)) = target {
                    let yes = self.fresh();
                    self.lay(Instr::Set {
                        dest: yes,
                        op: Op::Const("true".to_string()),
                        span,
                    });
                    self.lay(Instr::Store {
                        binding: id,
                        name: name.to_string(),
                        value: yes,
                        span,
                    });
                    self.stepped(id, yes, Layer::Produced, whole);
                }
                self.seal_with(End::Goto(after));
            }
            SearchOp::Count => {
                if let Some((id, name, span)) = target {
                    let had = self.fresh();
                    self.lay(Instr::Set {
                        dest: had,
                        op: Op::Load {
                            binding: id,
                            name: name.to_string(),
                        },
                        span,
                    });
                    let one = self.fresh();
                    self.lay(Instr::Set {
                        dest: one,
                        op: Op::Const("1".to_string()),
                        span,
                    });
                    let plus = self.fresh();
                    self.lay(Instr::Set {
                        dest: plus,
                        op: Op::Binary {
                            op: BinOp::Add,
                            left: had,
                            right: one,
                        },
                        span,
                    });
                    self.lay(Instr::Store {
                        binding: id,
                        name: name.to_string(),
                        value: plus,
                        span,
                    });
                }
                self.seal_with(End::Goto(again));
            }
        }
        self.switch_to(after);
        Ok(())
    }

    fn left_unless(
        &mut self,
        has: Reg,
        kept: Option<(BindingId, Span)>,
    ) -> Result<(), Untranslated> {
        let exit = self.opened();
        let after = self.opened();
        self.seal_with(End::Branch {
            cond: has,
            then: after,
            other: exit,
        });
        self.switch_to(exit);
        self.leave_walks(0)?;
        self.run_armed(kept)?;
        self.close_cells(0);
        let leaving = kept.map(|(id, at)| {
            let held = self.read_minted(id, "held", at);
            self.method_op(held, "leave~", vec![], at)
        });
        self.seal_with(End::Return(leaving));
        self.switch_to(after);
        Ok(())
    }

    fn run_armed(
        &mut self,
        leaving: Option<(BindingId, Span)>,
    ) -> Result<(), Untranslated> {
        let armed = self.armed.clone();
        for undo in armed.iter().rev() {
            match undo {
                Armed::Undo(b) => {
                    let opened = match leaving {
                        Some((id, at)) => {
                            let held = self.read_minted(id,
                            "held", at);
                            self.open_reason(held, b.span)
                        }
                        None => false,
                    };
                    self.lower_block(b)?;
                    if opened {
                        self.reasons.pop();
                    }
                }
                Armed::Cut { base, flag, len, mark, at, whole } => {
                    let (run, after) = self.undo_branches(
                        *flag, Some(*mark), edge(*at, false),
                    );
                    self.switch_to(run);
                    let list = self.lowered(base)?;
                    let n = self.read_minted(*len,
                    "len", edge(*at, false));
                    self.method_op(list, "cut~", vec![n], *whole);
                    self.seal_with(End::Goto(after));
                    self.switch_to(after);
                }
                Armed::Back {
                    base,
                    flag,
                    index,
                    old,
                    at,
                    whole,
                } => {
                    let (run, after) =
                        self.undo_branches(*flag, None, edge(*at,
                        false));
                    self.switch_to(run);
                    let map = self.lowered(base)?;
                    let i = self.read_minted(*index,
                    "index", edge(*at, false));
                    let o = self.read_minted(*old,
                    "old", edge(*at, true));
                    self.method_op(map, "back~", vec![i, o], *whole);
                    self.seal_with(End::Goto(after));
                    self.switch_to(after);
                }
            }
        }
        Ok(())
    }

    fn undo_branches(
        &mut self,
        flag: BindingId,
        mark: Option<usize>,
        at: Span,
    ) -> (BlockId, BlockId) {
        let loaded = self.read_minted(flag, ARMED, at);
        let expected = self.fresh();
        self.lay(Instr::Set {
            dest: expected,
            op: Op::Const(mark.unwrap_or(0).to_string()),
            span: at,
        });
        let cond = self.fresh();
        self.lay(Instr::Set {
            dest: cond,
            op: Op::Binary {
                op: if mark.is_some() { BinOp::Eq } else { BinOp::Ne },
                left: loaded,
                right: expected,
            },
            span: at,
        });
        let then = self.opened();
        let other = self.opened();
        self.seal_with(End::Branch { cond, then, other });
        (then, other)
    }

    fn undo_slot(&mut self, name: &str, text: &str, at: Span) ->
    BindingId {
        let id = self.minted();
        self.write_constant(BlockId(0), id, name, text, at);
        id
    }

    fn write_constant(
        &mut self,
        block: BlockId,
        binding: BindingId,
        name: &str,
        text: &str,
        span: Span,
    ) {
        let value = self.fresh();
        self.push(
            block,
            Instr::Set {
                dest: value,
                op: Op::Const(text.to_string()),
                span,
            },
        );
        self.push(
            block,
            Instr::Store {
                binding,
                name: name.to_string(),
                value,
                span,
            },
        );
    }

    fn cut_slots(
        &mut self,
        base: &Expr,
        at: Span,
        whole: Span,
    ) -> (BindingId, BindingId, usize) {
        let mut earlier = None;
        let mut across_undo = false;
        for undo in self.armed.iter().rev() {
            match undo {
                Armed::Undo(_) => across_undo = true,
                Armed::Cut { base: other, flag, len, mark, whole:
                site, .. }
                    if *site == whole
                        || same_place(self.resolution, other, base) =>
                {
                    if *site == whole || !across_undo {
                        return (*flag, *len, *mark);
                    }
                    earlier = Some((*flag, *len));
                    break;
                }
                _ => {}
            }
        }
        let (flag, len) = earlier.unwrap_or_else(|| {
            let start = edge(at, false);
            let flag = self.undo_slot(ARMED, "0", start);
            let len = self.undo_slot("len", "0", start);
            (flag, len)
        });
        let mark = self.armed.len() + 1;
        self.armed.push(Armed::Cut {
            base: base.clone(),
            flag,
            len,
            mark,
            at,
            whole,
        });
        (flag, len, mark)
    }

    fn prepare_loop_cuts(&mut self, cond: Option<&Expr>, body:
    &TreeBlock) {
        let mut prepare = |e: &Expr| {
            if let ExprKind::MethodCall { base, name, name_span, .. }
            = &e.kind
                && name == "push~"
            {
                self.cut_slots(base, *name_span, e.span);
            }
        };
        if let Some(cond) = cond {
            loop_walk::expression(cond, &mut prepare);
        }
        loop_walk::statements(&body.statements, &mut prepare);
    }

    fn method_op(&mut self, base: Reg, name: &str, args: Vec<Reg>, at:
    Span) -> Reg {
        let dest = self.fresh();
        self.lay(Instr::Set {
            dest,
            op: Op::MethodCall {
                base,
                name: name.to_string(),
                args,
            },
            span: at,
        });
        dest
    }

    fn undoable_change(
        &mut self,
        e: &Expr,
        at: Span,
        base: &Expr,
        name: &str,
        args: &[Expr],
    ) -> Result<Reg, Untranslated> {
        let start = edge(at, false);
        if name == "push~" {
            let (flag, len, mark) = self.cut_slots(base, at, e.span);
            let (push, save) = self.undo_branches(flag, None, start);
            self.switch_to(save);
            let list = self.lowered(base)?;
            let n = self.method_op(list, "len", vec![], start);
            self.lay(Instr::Store {
                binding: len,
                name: "len".to_string(),
                value: n,
                span: start,
            });
            self.write_constant(
                self.here(), flag, ARMED, &mark.to_string(), start,
            );
            self.seal_with(End::Goto(push));
            self.switch_to(push);
            let plain = Expr {
                kind: ExprKind::MethodCall {
                    base: Box::new(base.clone()),
                    name: "push".to_string(),
                    name_span: at,
                    args: args.to_vec(),
                },
                span: e.span,
            };
            return self.lowered(&plain);
        }
        let [key, value] = args else {
            return Err(Untranslated(at));
        };
        let end = edge(at, true);
        let flag = self.undo_slot(ARMED, "0", start);
        let index = self.undo_slot("index", "0", start);
        let old = self.undo_slot("old", "empty", end);
        let k = self.lowered(key)?;
        let map = self.lowered(base)?;
        let i = self.method_op(map, "find~", vec![k], start);
        self.lay(Instr::Store {
            binding: index,
            name: "index".to_string(),
            value: i,
            span: start,
        });
        let v = self.lowered(value)?;
        let map = self.lowered(base)?;
        let o = self.method_op(map, "swap~", vec![k, v], end);
        self.lay(Instr::Store {
            binding: old,
            name: "old".to_string(),
            value: o,
            span: end,
        });
        self.write_constant(self.here(), flag, ARMED, "1", start);
        self.armed.push(Armed::Back {
            base: base.clone(),
            flag,
            index,
            old,
            at,
            whole: e.span,
        });
        Ok(i)
    }

    fn lower_cond(
        &mut self,
        e: &Expr,
        then: BlockId,
        other: BlockId,
    ) -> Result<(), Untranslated> {
        let ExprKind::Binary {
            op: op @ (BinOp::And | BinOp::Or),
            left,
            right,
        } = &e.kind
        else {
            let cond = self.lowered(e)?;
            self.seal_with(End::Branch { cond, then, other });
            return Ok(());
        };
        let rest = self.opened();
        if *op == BinOp::And {
            self.lower_cond(left, rest, other)?;
        } else {
            self.lower_cond(left, then, rest)?;
        }
        self.switch_to(rest);
        self.lower_cond(right, then, other)
    }

    fn lower_block(
        &mut self,
        block: &TreeBlock,
    ) -> Result<(), Untranslated> {
        self.cell_frames.push(Vec::new());
        let res = (|| {
            for s in &block.statements {
                self.lower_stmt(s)?;
            }
            if !self.is_closed() {
                let depth = self.cell_frames.len() - 1;
                self.close_cells(depth);
            }
            Ok(())
        })();
        self.cell_frames.pop();
        res
    }

    fn arena_into(
        &mut self,
        target: Option<(BindingId, &str, Span)>,
        arena: &ArenaExpr,
    ) -> Result<(), Untranslated> {
        let own = self
            .resolution
            .declared_at(arena.binding_span, &arena.binding)
            .ok_or(Untranslated(arena.binding_span))?;

        let got = self.operands(&[&arena.cap, &arena.site])?;
        let made = self.fresh();
        self.lay(Instr::Set {
            dest: made,
            op: Op::Arena {
                cap: got[0],
                site: got[1],
            },
            span: arena.binding_span,
        });
        self.lay(Instr::Store {
            binding: own,
            name: arena.binding.clone(),
            value: made,
            span: arena.binding_span,
        });
        let after = self.opened();

        let outer = self.region;
        self.region = self.opened_region();
        let body = self.opened();
        self.seal_with(End::Goto(body));
        self.switch_to(body);

        match target {
            Some((binding, name, span)) => {
                self.cell_frames.push(Vec::new());
                let res = (|| {
                    let value = self.lower_arena_body(&arena.body)?;
                    self.lay(Instr::Store {
                        binding,
                        name: name.to_string(),
                        value,
                        span,
                    });
                    if !self.is_closed() {
                        let depth = self.cell_frames.len() - 1;
                        self.close_cells(depth);
                    }
                    Ok(())
                })();
                self.cell_frames.pop();
                res?;
            }
            None => self.lower_block(&arena.body)?,
        }
        self.seal_with(End::Goto(after));

        self.region = outer;
        self.switch_to(after);
        Ok(())
    }

    fn lower_arena_body(
        &mut self,
        body: &TreeBlock,
    ) -> Result<Reg, Untranslated> {
        if !body.tail {
            return Err(Untranslated(body.span));
        }
        let Some((last, head)) = body.statements.split_last() else {
            return Err(Untranslated(body.span));
        };
        for s in head {
            self.lower_stmt(s)?;
        }
        let Stmt::Expr(e) = last else {
            return Err(Untranslated(body.span));
        };
        self.lowered(e)
    }

    fn lower_stmt(&mut self, s: &Stmt) -> Result<(), Untranslated> {
        match s {
            Stmt::Undo(b) => self.armed.push(Armed::Undo(b.clone())),
            Stmt::Fn(f) => {
                let name = self.lift(f, Vec::new());
                if let Some(id) = self
                    .resolution
                    .declared_at(f.name_span, &f.name)
                {
                    self.lifted.insert(id, name.clone());
                }
            }
            Stmt::Discard(e) if self.resolution.is_reset(e.span) => {
                let (name, name_span, path) = lang_tree::as_place(e)
                    .ok_or(Untranslated(e.span))?;
                let write = Stmt::Assign(lang_tree::AssignStmt {
                    name,
                    name_span,
                    deref: None,
                    path,
                    op: None,
                    ends: Vec::new(),
                    value: Expr {
                        kind: ExprKind::Empty,
                        span: e.span,
                    },
                });
                self.lower_stmt(&write)?;
            }
            Stmt::Let(let_stmt) => {
                let binding = self
                    .resolution
                    .declared_at(let_stmt.name_span, &let_stmt.name)
                    .ok_or(Untranslated(let_stmt.name_span))?;
                let prev_bound = self.bound_create;
                self.bound_create =
                    Self::create_expr_span(&let_stmt.value);
                self.lower_into(
                    binding,
                    &let_stmt.name,
                    let_stmt.name_span,
                    &let_stmt.value,
                )?;
                self.bound_create = prev_bound;
                let moved = self.moved_cell_source(&let_stmt.value);
                self.register_cell(
                    binding,
                    &let_stmt.name,
                    let_stmt.name_span,
                    moved,
                );
            }
            Stmt::Assign(a) if a.deref.is_some() => {
                let ptr = a
                    .deref
                    .as_deref()
                    .ok_or(Untranslated(a.name_span))?;
                self.lower_deref_write(a, ptr)?
            }
            Stmt::Assign(a)
                if !a.path.is_empty()
                    || (a.op.is_none()
                        && (self.mut_ref)(a.name_span)) =>
            {
                self.lower_part_write(a)?
            }
            Stmt::Assign(a) => {
                let binding = self
                    .resolution
                    .use_at(a.name_span)
                    .ok_or(Untranslated(a.name_span))?;
                if let Some(op) = a.op {
                    self.lower_compound_whole(a, binding, op)?;
                } else {
                    self.lower_into(
                        binding,
                        &a.name,
                        a.name_span,
                        &a.value,
                    )?;
                }
            }
            Stmt::Expr(e)
                if matches!(e.kind, ExprKind::ChainCall { .. }) =>
            {
                self.chain_stmt(e)?
            }
            Stmt::Expr(e)
                if matches!(e.kind, ExprKind::SearchCall { .. }) =>
            {
                let ExprKind::SearchCall {
                    base,
                    op,
                    op_span,
                    head,
                } = &e.kind
                else {
                    return Err(Untranslated(e.span));
                };
                self.search_into(
                    None,
                    base,
                    *op,
                    head,
                    (*op_span, e.span),
                )?
            }
            Stmt::Discard(e)
                if matches!(
                    &e.kind,
                    ExprKind::ChainCall { block, .. }
                        if !block.body.tail
                ) =>
            {
                self.chain_stmt(e)?
            }
            Stmt::Expr(e) | Stmt::Discard(e) => {
                if let ExprKind::Match(m) = &e.kind {
                    self.match_into(None, m)?;
                } else if let ExprKind::Arena(a) = &e.kind {
                    self.arena_into(None, a)?;
                } else if let ExprKind::Block(b) = &e.kind {
                    self.block_into(None, b)?;
                } else if let ExprKind::OrReturn { base } = &e.kind {
                    let held = self.lowered(base)?;
                    let kept = self.minted();
                    self.lay(Instr::Store {
                        binding: kept,
                        name: "held".to_string(),
                        value: held,
                        span: base.span,
                    });
                    let has = self.has_value(held, base.span);
                    self.left_unless(has, Some((kept, base.span)))?;
                } else {
                    self.lowered(e)?;
                }
            }
            Stmt::Return(r) => {
                let place = match &r.value {
                    Some(e) => Some(self.lowered(e)?),
                    None => None,
                };
                self.leave_walks(0)?;
                if let (Some(value), false) = (place,
                self.armed.is_empty()) {
                    let at = Span::new(r.span.file, r.span.start,
                    r.span.start);
                    let kept = self.minted();
                    self.lay(Instr::Store {
                        binding: kept,
                        name: "held".to_string(),
                        value,
                        span: at,
                    });
                    let has = self.has_value(value, at);
                    let full = self.opened();
                    let empty = self.opened();
                    self.seal_with(End::Branch {
                        cond: has,
                        then: full,
                        other: empty,
                    });
                    self.switch_to(empty);
                    self.run_armed(Some((kept, at)))?;
                    self.close_cells(0);
                    let gone = self.read_minted(kept, "held", at);
                    self.seal_with(End::Return(Some(gone)));
                    self.switch_to(full);
                    self.close_cells(0);
                    let kept_value = self.read_minted(kept,
                    "held", at);
                    self.seal_with(End::Return(Some(kept_value)));
                    return Ok(());
                }
                if let (Some(value), true) =
                    (place, self.close_makes_blocks())
                {
                    let at = Span::new(
                        r.span.file,
                        r.span.start,
                        r.span.start,
                    );
                    let kept = self.minted();
                    self.lay(Instr::Store {
                        binding: kept,
                        name: "held".to_string(),
                        value,
                        span: at,
                    });
                    self.close_cells(0);
                    let kept_value = self.read_minted(kept,
                    "held", at);
                    self.seal_with(End::Return(Some(kept_value)));
                    return Ok(());
                }
                self.close_cells(0);
                self.seal_with(End::Return(place));
            }
            Stmt::Post(e) | Stmt::Emit(e) => {
                let letter = if matches!(s, Stmt::Post(_)) {
                    Letter::Post
                } else {
                    Letter::Emit
                };
                let op = self.letter(letter, e)?;
                let sent = self.fresh();
                self.lay(Instr::Set {
                    dest: sent,
                    op,
                    span: e.span,
                });
            }
            Stmt::Drain(e) => {
                let cell = self.lowered(e)?;
                let stopped = self.fresh();
                self.lay(Instr::Set {
                    dest: stopped,
                    op: Op::Drain {
                        cell,
                        explicit: true,
                    },
                    span: e.span,
                });
                if matches!(e.kind, ExprKind::Name(_)) {
                    if let Some(id) = self.resolution.use_at(e.span) {
                        self.drop_cell_anywhere(id);
                    }
                }
            }
            Stmt::Assert(e) | Stmt::Invariant(e) => {
                let cond = self.lowered(e)?;
                let held = self.fresh();
                self.lay(Instr::Set {
                    dest: held,
                    op: Op::Assert(cond),
                    span: e.span,
                });
            }
            Stmt::If(if_stmt) => self.lower_if(if_stmt)?,
            Stmt::While(loop_stmt) => self.lower_while(loop_stmt)?,
            Stmt::For(for_stmt) => self.lower_for(for_stmt)?,
            Stmt::Break(span) => match self.loops.last() {
                Some(l) => {
                    let after = l.after;
                    let cell_depth = l.cell_depth;
                    self.leave_walks(l.depth)?;
                    self.close_cells(cell_depth);
                    self.seal_with(End::Goto(after));
                }
                None => return Err(Untranslated(*span)),
            },
            Stmt::Continue(span) => match self.loops.last() {
                Some(l) => {
                    let again = l.again;
                    let cell_depth = l.cell_depth;
                    let own = usize::from(l.walk.is_some());
                    self.leave_walks(l.depth + own)?;
                    self.close_cells(cell_depth);
                    self.seal_with(End::Goto(again));
                }
                None => return Err(Untranslated(*span)),
            },
        }
        Ok(())
    }

    fn lower_part_write(
        &mut self,
        a: &AssignStmt,
    ) -> Result<(), Untranslated> {
        let binding = self
            .resolution
            .use_at(a.name_span)
            .ok_or(Untranslated(a.name_span))?;
        if let Some(op) = a.op {
            return self.lower_part_compound(a, binding, op);
        }
        let mut all: Vec<&Expr> = a
            .path
            .iter()
            .filter_map(|step| match step {
                Step::Index(at) => Some(at),
                Step::Field(..) => None,
            })
            .collect();
        all.push(&a.value);
        let mut got = self.operands(&all)?;
        let value = got.pop().ok_or(Untranslated(a.name_span))?;
        let mut keys = got.into_iter();
        let mut path = Vec::new();
        for step in &a.path {
            path.push(match step {
                Step::Field(name, _) => Part::Field(name.clone()),
                Step::Index(_) => Part::Index(
                    keys.next().ok_or(Untranslated(a.name_span))?,
                ),
            });
        }
        let base = self.load_root(binding, a);
        let replaced = self.fresh();
        self.lay(Instr::Set {
            dest: replaced,
            op: Op::Replace { base, path, value },
            span: a.name_span,
        });
        if !a.path.is_empty() {
            self.lay(Instr::Store {
                binding,
                name: a.name.clone(),
                value: replaced,
                span: a.name_span,
            });
        }
        Ok(())
    }

    fn lower_deref_write(
        &mut self,
        a: &AssignStmt,
        ptr_expr: &Expr,
    ) -> Result<(), Untranslated> {
        if let Some(op) = a.op {
            return self.lower_deref_compound(a, ptr_expr, op);
        }
        let mut all: Vec<&Expr> = vec![ptr_expr];
        for step in &a.path {
            if let Step::Index(at) = step {
                all.push(at);
            }
        }
        all.push(&a.value);
        let mut got = self.operands(&all)?;
        let value = got.pop().ok_or(Untranslated(a.name_span))?;
        let mut iter = got.into_iter();
        let ptr = iter.next().ok_or(Untranslated(a.name_span))?;
        let mut path = Vec::new();
        for step in &a.path {
            path.push(match step {
                Step::Field(name, _) => Part::Field(name.clone()),
                Step::Index(_) => Part::Index(
                    iter.next().ok_or(Untranslated(a.name_span))?,
                ),
            });
        }
        let dest = self.fresh();
        self.lay(Instr::Set {
            dest,
            op: Op::WriteThrough { ptr, path, value },
            span: a.name_span,
        });
        Ok(())
    }

    fn lower_compound_whole(
        &mut self,
        a: &AssignStmt,
        binding: BindingId,
        op: BinOp,
    ) -> Result<(), Untranslated> {
        let current = self.load_root(binding, a);
        let value = self.lowered(&a.value)?;
        let sum = self.fresh();
        self.lay(Instr::Set {
            dest: sum,
            op: Op::Binary {
                op,
                left: current,
                right: value,
            },
            span: compound_span(a),
        });
        self.lay(Instr::Store {
            binding,
            name: a.name.clone(),
            value: sum,
            span: a.name_span,
        });
        Ok(())
    }

    fn lower_part_compound(
        &mut self,
        a: &AssignStmt,
        binding: BindingId,
        op: BinOp,
    ) -> Result<(), Untranslated> {
        let keys = self.operands(&index_exprs(a))?;
        let path = self.parts(keys, a)?;
        let base = self.load_root(binding, a);
        let current = self.read_place(base, a, &path);
        let value = self.lowered(&a.value)?;
        let sum = self.fresh();
        self.lay(Instr::Set {
            dest: sum,
            op: Op::Binary {
                op,
                left: current,
                right: value,
            },
            span: compound_span(a),
        });
        let base = self.load_root(binding, a);
        let replaced = self.fresh();
        self.lay(Instr::Set {
            dest: replaced,
            op: Op::Replace {
                base,
                path,
                value: sum,
            },
            span: a.name_span,
        });
        self.lay(Instr::Store {
            binding,
            name: a.name.clone(),
            value: replaced,
            span: a.name_span,
        });
        Ok(())
    }

    fn lower_deref_compound(
        &mut self,
        a: &AssignStmt,
        ptr_expr: &Expr,
        op: BinOp,
    ) -> Result<(), Untranslated> {
        let mut all = vec![ptr_expr];
        all.extend(index_exprs(a));
        let mut got = self.operands(&all)?;
        let mut iter = got.drain(..);
        let ptr = iter.next().ok_or(Untranslated(a.name_span))?;
        let path = self.parts(iter.collect(), a)?;
        let dest = self.fresh();
        self.lay(Instr::Set {
            dest,
            op: Op::Unary {
                op: UnOp::Deref,
                value: ptr,
            },
            span: a.name_span,
        });
        let current = self.read_place(dest, a, &path);
        let value = self.lowered(&a.value)?;
        let sum = self.fresh();
        self.lay(Instr::Set {
            dest: sum,
            op: Op::Binary {
                op,
                left: current,
                right: value,
            },
            span: compound_span(a),
        });
        let dest = self.fresh();
        self.lay(Instr::Set {
            dest,
            op: Op::WriteThrough {
                ptr,
                path,
                value: sum,
            },
            span: a.name_span,
        });
        Ok(())
    }

    fn load_root(&mut self, binding: BindingId, a: &AssignStmt) -> Reg
    {
        let dest = self.fresh();
        self.lay(Instr::Set {
            dest,
            op: Op::Load {
                binding,
                name: a.name.clone(),
            },
            span: a.name_span,
        });
        dest
    }

    fn read_place(
        &mut self,
        mut base: Reg,
        a: &AssignStmt,
        path: &[Part],
    ) -> Reg {
        for (i, part) in path.iter().enumerate() {
            let dest = self.fresh();
            let op = match part {
                Part::Field(name) => Op::Field {
                    base,
                    name: name.clone(),
                },
                Part::Index(at) => Op::Index { base, at: *at },
            };
            let end = a.ends.get(i).copied().unwrap_or(a.name_span);
            self.lay(Instr::Set {
                dest,
                op,
                span: a.name_span.to(end),
            });
            base = dest;
        }
        base
    }

    fn parts(
        &mut self,
        keys: Vec<Reg>,
        a: &AssignStmt,
    ) -> Result<Vec<Part>, Untranslated> {
        let mut keys = keys.into_iter();
        let mut path = Vec::new();
        for step in &a.path {
            path.push(match step {
                Step::Field(name, _) => Part::Field(name.clone()),
                Step::Index(_) => Part::Index(
                    keys.next().ok_or(Untranslated(a.name_span))?,
                ),
            });
        }
        Ok(path)
    }

    fn block_into(
        &mut self,
        target: Option<(BindingId, &str, Span)>,
        b: &TreeBlock,
    ) -> Result<(), Untranslated> {
        self.cell_frames.push(Vec::new());
        let res = (|| {
            let (rest, tail) = match b.statements.split_last() {
                Some((Stmt::Expr(e), rest)) if b.tail => (rest,
                Some(e)),
                _ => (&b.statements[..], None),
            };
            for s in rest {
                self.lower_stmt(s)?;
            }
            match (tail, target) {
                (Some(e), Some((id, name, span))) => {
                    self.lower_into(id, name, span, e)?
                }
                (Some(e), None) => {
                    self.lowered(e)?;
                }
                (None, _) => {}
            }
            if !self.is_closed() {
                let depth = self.cell_frames.len() - 1;
                self.close_cells(depth);
            }
            Ok(())
        })();
        self.cell_frames.pop();
        res
    }

    fn lower_if(&mut self, s: &IfStmt) -> Result<(), Untranslated> {
        let then = self.opened();
        let other = self.opened();
        let after = self.opened();
        self.lower_cond(&s.cond, then, other)?;

        let saved = self.cell_frames.clone();
        let mut live = Vec::new();
        self.switch_to(then);
        self.lower_block(&s.then_block)?;
        if !self.is_closed() {
            live.push((self.here(), self.cell_frames.clone()));
        }
        self.seal_with(End::Goto(after));

        self.cell_frames = saved.clone();
        self.switch_to(other);
        if let Some(block) = &s.else_block {
            self.lower_block(block)?;
        }
        if !self.is_closed() {
            live.push((self.here(), self.cell_frames.clone()));
        }
        self.seal_with(End::Goto(after));

        self.cell_frames = self.merge_cell_frames(&live, &saved);
        self.switch_to(after);
        Ok(())
    }

    fn lower_while(
        &mut self,
        s: &WhileStmt,
    ) -> Result<(), Untranslated> {
        self.prepare_loop_cuts(Some(&s.cond), &s.body);
        let again = self.opened();
        let body = self.opened();
        let after = self.opened();
        self.seal_with(End::Goto(again));

        self.switch_to(again);
        self.lower_cond(&s.cond, body, after)?;

        self.loops.push(Loop {
            again,
            after,
            walk: None,
            depth: self.walks.len(),
            cell_depth: self.cell_frames.len(),
        });
        self.switch_to(body);
        self.lower_block(&s.body)?;
        self.seal_with(End::Goto(again));
        self.loops.pop();

        self.switch_to(after);
        Ok(())
    }

    fn lower_for(&mut self, f: &ForStmt) -> Result<(), Untranslated> {
        let item = self
            .resolution
            .declared_at(f.name_span, &f.name)
            .ok_or(Untranslated(f.name_span))?;
        let held = if self.is_place(&f.source) {
            None
        } else {
            let value = self.lowered(&f.source)?;
            let id = self.minted();
            self.lay(Instr::Store {
                binding: id,
                name: "walk".to_string(),
                value,
                span: f.source.span,
            });
            Some(id)
        };
        self.prepare_loop_cuts(None, &f.body);
        let pos_id = self.minted();
        let zero = self.fresh();
        self.lay(Instr::Set {
            dest: zero,
            op: Op::Const("0".to_string()),
            span: f.source.span,
        });
        self.lay(Instr::Store {
            binding: pos_id,
            name: "place".to_string(),
            value: zero,
            span: f.source.span,
        });
        let again = self.opened();
        let body = self.opened();
        let after = self.opened();
        self.seal_with(End::Goto(again));

        self.switch_to(again);
        let walk = Walk {
            source: f.source.clone(),
            held,
            pos: pos_id,
            span: f.name_span.to(f.source.span),
        };
        let more = self.walk_more(&walk)?;
        self.seal_with(End::Branch {
            cond: more,
            then: body,
            other: after,
        });

        self.loops.push(Loop {
            again,
            after,
            walk: Some(walk.clone()),
            depth: self.walks.len(),
            cell_depth: self.cell_frames.len(),
        });
        self.walks.push(walk);
        self.switch_to(body);
        let source = self.again(&f.source, held, "walk")?;
        let at_reg = self.read_minted(pos_id, "place", f.name_span);
        let next = self.fresh();
        self.lay(Instr::Set {
            dest: next,
            op: Op::Next {
                source,
                at: at_reg,
            },
            span: f.name_span,
        });
        self.lay(Instr::Store {
            binding: item,
            name: f.name.clone(),
            value: next,
            span: f.name_span,
        });
        let one = self.fresh();
        self.lay(Instr::Set {
            dest: one,
            op: Op::Const("1".to_string()),
            span: f.name_span,
        });
        let next_pos = self.fresh();
        self.lay(Instr::Set {
            dest: next_pos,
            op: Op::Binary {
                op: BinOp::Add,
                left: at_reg,
                right: one,
            },
            span: f.name_span,
        });
        self.lay(Instr::Store {
            binding: pos_id,
            name: "place".to_string(),
            value: next_pos,
            span: f.name_span,
        });
        self.lower_block(&f.body)?;
        self.seal_with(End::Goto(again));
        self.loops.pop();
        self.walks.pop();

        self.switch_to(after);
        Ok(())
    }

    fn leave_walks(
        &mut self,
        from: usize,
    ) -> Result<(), Untranslated> {
        let walks: Vec<Walk> =
            self.walks[from..].iter().rev().cloned().collect();
        for walk in &walks {
            self.walk_more(walk)?;
        }
        Ok(())
    }

    fn walk_more(&mut self, walk: &Walk) -> Result<Reg, Untranslated> {
        let source = self.again(&walk.source, walk.held, "walk")?;
        let at = self.read_minted(walk.pos, "place", walk.span);
        let more = self.fresh();
        self.lay(Instr::Set {
            dest: more,
            op: Op::More { source, at },
            span: walk.span,
        });
        Ok(more)
    }

    fn again(
        &mut self,
        source: &Expr,
        held: Option<BindingId>,
        name: &str,
    ) -> Result<Reg, Untranslated> {
        match held {
            Some(id) => Ok(self.read_minted(id, name, source.span)),
            None => self.lowered(source),
        }
    }

    fn read_minted(
        &mut self,
        id: BindingId,
        name: &str,
        at: Span,
    ) -> Reg {
        let read = self.fresh();
        self.lay(Instr::Set {
            dest: read,
            op: Op::Load {
                binding: id,
                name: name.to_string(),
            },
            span: at,
        });
        read
    }

    fn letter(
        &mut self,
        letter: Letter,
        call: &Expr,
    ) -> Result<Op, Untranslated> {
        let ExprKind::MethodCall {
            base, name, args, ..
        } = &call.kind
        else {
            return Err(Untranslated(call.span));
        };
        let mut all: Vec<&Expr> = vec![base];
        all.extend(args.iter());
        let mut got = self.operands(&all)?;
        let base = got.remove(0);
        Ok(Op::Message {
            letter,
            base,
            name: name.clone(),
            args: got,
        })
    }

    fn variant_name(
        &self,
        base: &Expr,
        variant: &str,
    ) -> Result<String, Untranslated> {
        match &base.kind {
            ExprKind::Name(head)
                if self.resolution.is_symbol_at(base.span) =>
            {
                Ok(format!("{head}::{variant}"))
            }
            _ => Err(Untranslated(base.span)),
        }
    }

    fn match_into(
        &mut self,
        target: Option<(BindingId, &str, Span)>,
        m: &MatchExpr,
    ) -> Result<(), Untranslated> {
        let subject = &m.scrutinee;
        let moved = self.moved_cell_source(subject).filter(|src| {
            self.resolution.is_optional_cell_owner(*src)
        });
        if let Some(src) = moved {
            self.drop_cell_anywhere(src);
        }
        let held = if self.is_place(subject) {
            None
        } else {
            let value = self.lowered(subject)?;
            let id = self.minted();
            self.lay(Instr::Store {
                binding: id,
                name: "match".to_string(),
                value,
                span: subject.span,
            });
            Some(id)
        };
        let saved = self.cell_frames.clone();
        let mut live = Vec::new();
        let after = self.opened();
        for (i, arm) in m.arms.iter().enumerate() {
            let run = self.opened();
            let last = i + 1 == m.arms.len();
            let peel = self.layer_test(&arm.pattern);
            let wild = matches!(arm.pattern, Pattern::Wildcard)
                || peel == Some(0);
            let next = if last || wild {
                self.seal_with(End::Goto(run));
                None
            } else if let Some(peel) = peel {
                let next = self.opened();
                if matches!(arm.pattern, Pattern::Absent(_)) {
                    let here = self.again(subject, held, "match")?;
                    let has = self.has_value(here, arm.span);
                    self.seal_with(End::Branch {
                        cond: has,
                        then: next,
                        other: run,
                    });
                } else {
                    for layer in 0..peel {
                        let here = self.again(subject, held, "match")?;
                        let deep = self.inside_n(here, layer,
                        arm.span);
                        let has = self.has_value(deep, arm.span);
                        let then = if layer + 1 == peel {
                            run
                        } else {
                            self.opened()
                        };
                        self.seal_with(End::Branch {
                            cond: has,
                            then,
                            other: next,
                        });
                        if layer + 1 < peel {
                            self.switch_to(then);
                        }
                    }
                }
                Some(next)
            } else {
                let here = self.again(subject, held, "match")?;
                let next = self.opened();
                self.test_pattern(here, &arm.pattern, run, next,
                arm.span)?;
                Some(next)
            };
            self.switch_to(run);
            self.cell_frames = saved.clone();
            self.cell_frames.push(Vec::new());
            if moved.is_some()
                && matches!(arm.pattern, Pattern::Wildcard)
            {
                let id = self.minted();
                let here = self.again(subject, held, "match")?;
                self.lay(Instr::Store {
                    binding: id,
                    name: "match".to_string(),
                    value: here,
                    span: subject.span,
                });
                let decl = self.here();
                if let Some(frame) = self.cell_frames.last_mut() {
                    frame.push(CellOwner {
                        binding: id,
                        name: "match".to_string(),
                        span: subject.span,
                        optional: true,
                        decl,
                        alive: None,
                    });
                }
            }
            let shown = self.resolution.shows_reason(arm.span);
            if shown {
                let here = self.again(subject, held, "match")?;
                let peel = match &arm.pattern {
                    Pattern::Typed { .. } => {
                        self.layer_test(&arm.pattern).unwrap_or(0)
                    }
                    _ => 0,
                };
                let deep = self.inside_n(here, peel, subject.span);
                self.open_reason(deep, arm.span);
            }
            if let Pattern::Typed {
                name, name_span, ..
            } = &arm.pattern
            {
                let id = self
                    .resolution
                    .declared_at(*name_span, name)
                    .ok_or(Untranslated(*name_span))?;
                let peel = self.layer_test(&arm.pattern).unwrap_or(0);
                let here = self.again(subject, held, "match")?;
                let deep = self.inside_n(here, peel, subject.span);
                self.lay(Instr::Store {
                    binding: id,
                    name: name.clone(),
                    value: deep,
                    span: *name_span,
                });
                self.register_cell(id, name, *name_span, None);
            }
            if !matches!(arm.pattern, Pattern::Typed { .. })
                && !arm.pattern.bindings().is_empty()
            {
                let here = self.again(subject, held, "match")?;
                self.bind_pattern(here, &arm.pattern)?;
            }
            match (target, &arm.value.kind) {
                (Some((id, name, span)), _) => {
                    self.lower_into(id, name, span, &arm.value)?
                }
                (None, ExprKind::Block(b)) => self.block_into(None,
                b)?,
                (None, _) => {
                    self.lowered(&arm.value)?;
                }
            }
            if !self.is_closed() {
                let depth = self.cell_frames.len() - 1;
                self.close_cells(depth);
            }
            self.cell_frames.pop();
            if !self.is_closed() {
                live.push((self.here(), self.cell_frames.clone()));
            }
            if shown {
                self.reasons.pop();
            }
            self.seal_with(End::Goto(after));
            match next {
                Some(next) => self.switch_to(next),
                None => break,
            }
        }
        self.cell_frames = self.merge_cell_frames(&live, &saved);
        self.switch_to(after);
        Ok(())
    }

    fn open_reason(&mut self, held: Reg, frame: Span) -> bool {
        if !self.resolution.shows_reason(frame) {
            return false;
        }
        let id = self.minted();
        self.lay(Instr::Store {
            binding: id,
            name: PARKED.to_string(),
            value: held,
            span: Span::new(frame.file, frame.start, frame.start),
        });
        self.reasons.push(id);
        true
    }

    fn stop_into(
        &mut self,
        (binding, name, span): (BindingId, &str, Span),
        whole: &Expr,
        base: &Expr,
        args: &[Expr],
    ) -> Result<(), Untranslated> {
        let [message] = args else {
            return Err(Untranslated(whole.span));
        };
        let held = self.lowered(base)?;
        let parked = self.minted();
        self.lay(Instr::Store {
            binding: parked,
            name: PARKED.to_string(),
            value: held,
            span: base.span,
        });
        let frame = self.open_reason(held, message.span);
        let got = self.store_inside(held, binding, name, span);
        self.stepped(binding, got, Layer::Produced, whole.span);
        let has = self.has_value(held, base.span);
        let stop = self.opened();
        let after = self.opened();
        self.seal_with(End::Branch {
            cond: has,
            then: after,
            other: stop,
        });
        self.switch_to(stop);
        let said = self.lowered(message)?;
        let again = self.read_minted(parked, PARKED, base.span);
        let stopped = self.fresh();
        self.lay(Instr::Set {
            dest: stopped,
            op: Op::MethodCall {
                base: again,
                name: "or_stop".to_string(),
                args: vec![said],
            },
            span: whole.span,
        });
        self.lay(Instr::Store {
            binding,
            name: name.to_string(),
            value: stopped,
            span,
        });
        if frame {
            self.reasons.pop();
        }
        self.seal_with(End::Goto(after));
        self.switch_to(after);
        Ok(())
    }

    fn guarded_into(
        &mut self,
        (binding, name, span): (BindingId, &str, Span),
        at: Span,
        callee: &str,
        args: &[Expr],
    ) -> Result<(), Untranslated> {
        let entry = self
            .resolution
            .entry(callee)
            .ok_or(Untranslated(at))?
            .clone();
        let mut held = Vec::new();
        for a in args {
            held.push(self.lowered(a)?);
        }
        let mut places = Vec::new();
        let mut map = HashMap::new();
        let given = entry.params.iter().zip(held.iter().zip(args));
        for ((param, param_span), (value, arg)) in given {
            let id = self.minted();
            let quiet = Span::new(arg.span.file, arg.span.start,
            arg.span.start);
            self.lay(Instr::Store {
                binding: id,
                name: param.clone(),
                value: *value,
                span: quiet,
            });
            let declared = self
                .resolution
                .declared_at(*param_span, param)
                .ok_or(Untranslated(*param_span))?;
            map.insert(declared, id);
            places.push((id, param.clone(), quiet));
        }
        let fail = self.opened();
        let after = self.opened();
        let outer = std::mem::replace(&mut self.params_at_call, map);
        self.in_condition.push(at);
        for c in &entry.conditions {
            let ok = self.lowered(c);
            let ok = match ok {
                Ok(r) => r,
                Err(e) => {
                    self.in_condition.pop();
                    self.params_at_call = outer;
                    return Err(e);
                }
            };
            let next = self.opened();
            self.seal_with(End::Branch {
                cond: ok,
                then: next,
                other: fail,
            });
            self.switch_to(next);
        }
        self.in_condition.pop();
        self.params_at_call = outer;
        let mut passed = Vec::new();
        for (id, param, quiet) in &places {
            passed.push(self.read_minted(*id, param, *quiet));
        }
        let answer = self.fresh();
        self.lay(Instr::Set {
            dest: answer,
            op: Op::Call {
                callee: callee.to_string(),
                args: passed,
            },
            span: at,
        });
        self.lay(Instr::Store {
            binding,
            name: name.to_string(),
            value: answer,
            span,
        });
        self.seal_with(End::Goto(after));
        self.switch_to(fail);
        let empty = self.fresh();
        self.lay(Instr::Set {
            dest: empty,
            op: Op::Const("empty".to_string()),
            span: at,
        });
        self.lay(Instr::Store {
            binding,
            name: name.to_string(),
            value: empty,
            span,
        });
        self.seal_with(End::Goto(after));
        self.switch_to(after);
        Ok(())
    }

    fn layer_test(&self, pattern: &Pattern) -> Option<usize> {
        match pattern {
            Pattern::Absent(_) => Some(1),
            Pattern::Typed { ty, .. } =>
            self.resolution.peel_at(ty.span),
            _ => None,
        }
    }

    fn inside_n(&mut self, from: Reg, n: usize, at: Span) -> Reg {
        let mut here = from;
        for _ in 0..n {
            let inside = self.fresh();
            self.lay(Instr::Set {
                dest: inside,
                op: Op::Inside(here),
                span: at,
            });
            here = inside;
        }
        here
    }

    fn test_pattern(
        &mut self,
        subject: Reg,
        pattern: &Pattern,
        hit: BlockId,
        miss: BlockId,
        at: Span,
    ) -> Result<(), Untranslated> {
        match pattern {
            Pattern::Wildcard | Pattern::Bind { .. } => {
                self.seal_with(End::Goto(hit));
                Ok(())
            }
            Pattern::Range { start, end, span } => {
                let end = end.as_deref();
                let kept = (forks(start, self.resolution)
                    || end.is_some_and(|e| forks(e, self.resolution)))
                    .then(|| {
                        let id = self.minted();
                        self.lay(Instr::Store {
                            binding: id,
                            name: PARKED.to_string(),
                            value: subject,
                            span: start.span,
                        });
                        id
                    });
                let (s, e) = if let Some(end) = end {
                    let bounds = self.operands(&[start, end])?;
                    (bounds[0], Some(bounds[1]))
                } else {
                    (self.lowered(start)?, None)
                };
                let subject = match kept {
                    Some(id) => self.read_minted(id, PARKED,
                    start.span),
                    None => subject,
                };
                let ge = self.fresh();
                self.lay(Instr::Set {
                    dest: ge,
                    op: Op::Binary {
                        op: BinOp::Ge,
                        left: subject,
                        right: s,
                    },
                    span: *span,
                });
                let cond = if let Some(e) = e {
                    let upper = self.opened();
                    self.seal_with(End::Branch {
                        cond: ge,
                        then: upper,
                        other: miss,
                    });
                    self.switch_to(upper);
                    let lt = self.fresh();
                    self.lay(Instr::Set {
                        dest: lt,
                        op: Op::Binary {
                            op: BinOp::Lt,
                            left: subject,
                            right: e,
                        },
                        span: *span,
                    });
                    lt
                } else {
                    ge
                };
                self.seal_with(End::Branch {
                    cond,
                    then: hit,
                    other: miss,
                });
                Ok(())
            }
            Pattern::Record { fields, .. } => {
                let checks: Vec<_> = fields
                    .iter()
                    .filter(|f| !deep_irrefutable(&f.pattern))
                    .collect();
                if checks.is_empty() {
                    self.seal_with(End::Goto(hit));
                    return Ok(());
                }
                for (i, f) in checks.iter().enumerate() {
                    let part = self.fresh();
                    self.lay(Instr::Set {
                        dest: part,
                        op: Op::Field {
                            base: subject,
                            name: f.name.clone(),
                        },
                        span: f.name_span,
                    });
                    let last = i + 1 == checks.len();
                    let next_hit = if last { hit } else {
                    self.opened() };
                    self.test_pattern(
                        part,
                        &f.pattern,
                        next_hit,
                        miss,
                        f.name_span,
                    )?;
                    if !last {
                        self.switch_to(next_hit);
                    }
                }
                Ok(())
            }
            Pattern::VariantWith {
                base,
                variant,
                variant_span,
                args,
            } => {
                let variant_name = self.variant_name(base, variant)?;
                let is_var = self.fresh();
                self.lay(Instr::Set {
                    dest: is_var,
                    op: Op::Is {
                        value: subject,
                        variant: variant_name,
                    },
                    span: at,
                });
                let checks: Vec<(usize, &Pattern)> = args
                    .iter()
                    .enumerate()
                    .filter(|(_, a)| !deep_irrefutable(a))
                    .collect();
                if checks.is_empty() {
                    self.seal_with(End::Branch {
                        cond: is_var,
                        then: hit,
                        other: miss,
                    });
                    return Ok(());
                }
                let field_names = self
                    .resolution
                    .variant_fields(*variant_span)
                    .ok_or(Untranslated(*variant_span))?
                    .to_vec();
                let payload_blk = self.opened();
                self.seal_with(End::Branch {
                    cond: is_var,
                    then: payload_blk,
                    other: miss,
                });
                self.switch_to(payload_blk);
                for (k, (idx, arg)) in checks.iter().enumerate() {
                    let fname = field_names
                        .get(*idx)
                        .ok_or(Untranslated(*variant_span))?;
                    let part = self.fresh();
                    let fspan =
                    pattern_span(arg).unwrap_or(*variant_span);
                    self.lay(Instr::Set {
                        dest: part,
                        op: Op::Field {
                            base: subject,
                            name: format!("{variant}.{fname}"),
                        },
                        span: fspan,
                    });
                    let last = k + 1 == checks.len();
                    let next_hit = if last { hit } else {
                    self.opened() };
                    self.test_pattern(part, arg, next_hit, miss,
                    fspan)?;
                    if !last {
                        self.switch_to(next_hit);
                    }
                }
                Ok(())
            }
            Pattern::Literal(v) => {
                let op = match &v.kind {
                    ExprKind::Member { base, name, .. }
                        if self.resolution.use_at(base.span).is_none()
                        =>
                    {
                        Op::Is {
                            value: subject,
                            variant: self.variant_name(base, name)?,
                        }
                    }
                    _ => Op::Binary {
                        op: BinOp::Eq,
                        left: subject,
                        right: self.lowered(v)?,
                    },
                };
                let cond = self.fresh();
                self.lay(Instr::Set {
                    dest: cond,
                    op,
                    span: at,
                });
                self.seal_with(End::Branch {
                    cond,
                    then: hit,
                    other: miss,
                });
                Ok(())
            }
            Pattern::Absent(_) | Pattern::Typed { .. } => {
                Err(Untranslated(at))
            }
        }
    }

    fn bind_pattern(
        &mut self,
        subject: Reg,
        pattern: &Pattern,
    ) -> Result<(), Untranslated> {
        match pattern {
            Pattern::Bind { name, span } => {
                let id = self
                    .resolution
                    .declared_at(*span, name)
                    .ok_or(Untranslated(*span))?;
                self.lay(Instr::Store {
                    binding: id,
                    name: name.clone(),
                    value: subject,
                    span: *span,
                });
                Ok(())
            }
            Pattern::Record { fields, .. } => {
                for f in fields {
                    if f.pattern.bindings().is_empty() {
                        continue;
                    }
                    let part = self.fresh();
                    let fspan = pattern_span(&f.pattern)
                        .unwrap_or(f.name_span);
                    self.lay(Instr::Set {
                        dest: part,
                        op: Op::Field {
                            base: subject,
                            name: f.name.clone(),
                        },
                        span: fspan,
                    });
                    self.bind_pattern(part, &f.pattern)?;
                }
                Ok(())
            }
            Pattern::VariantWith {
                variant,
                variant_span,
                args,
                ..
            } => {
                let field_names = self
                    .resolution
                    .variant_fields(*variant_span)
                    .ok_or(Untranslated(*variant_span))?
                    .to_vec();
                for (arg, fname) in
                args.iter().zip(field_names.iter()) {
                    if arg.bindings().is_empty() {
                        continue;
                    }
                    let part = self.fresh();
                    let fspan =
                        pattern_span(arg).unwrap_or(*variant_span);
                    self.lay(Instr::Set {
                        dest: part,
                        op: Op::Field {
                            base: subject,
                            name: format!("{variant}.{fname}"),
                        },
                        span: fspan,
                    });
                    self.bind_pattern(part, arg)?;
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }
}

fn deep_irrefutable(pattern: &Pattern) -> bool {
    match pattern {
        Pattern::Wildcard | Pattern::Bind { .. } => true,
        Pattern::Record { fields, .. } => {
            fields.iter().all(|f| deep_irrefutable(&f.pattern))
        }
        Pattern::VariantWith { .. }
        | Pattern::Literal(_)
        | Pattern::Range { .. }
        | Pattern::Absent(_)
        | Pattern::Typed { .. } => false,
    }
}

impl<'a> Lower<'a> {
    fn is_place(&self, e: &Expr) -> bool {
        match &e.kind {
            ExprKind::Name(_) => {
                self.resolution.use_at(e.span).is_some()
            }
            ExprKind::Member { base, .. } => self.is_place(base),
            _ => false,
        }
    }

    fn into_graph(self, kind: &'static str, name: String) -> Graph {
        Graph {
            kind,
            name,
            minted_from: self.resolution.bindings.len() as u32 + 1,
            blocks: self
                .blocks
                .into_iter()
                .map(|raw| Block {
                    instrs: raw.instrs,
                    end: raw.end.unwrap_or(End::Stop),
                    region: raw.region,
                })
                .collect(),
            regions: self.regions,
            stepped: self.stepped,
            condition_calls: self.condition_calls,
        }
    }
}

fn is_fork(e: &Expr, r: &Resolution) -> bool {
    if let ExprKind::Call { callee, .. } = &e.kind {
        if r.checks_entry(callee, e.span) {
            return true;
        }
    }
    if let ExprKind::MethodCall { name, args, .. } = &e.kind
        && name == "or_stop"
        && let [message] = &args[..]
        && r.is_lazy_stop(message.span)
    {
        return true;
    }
    matches!(
        e.kind,
        ExprKind::Match(_)
            | ExprKind::Arena(_)
            | ExprKind::Block(_)
            | ExprKind::Maybe { .. }
            | ExprKind::ChainCall { .. }
            | ExprKind::SearchCall { .. }
            | ExprKind::OrReturn { .. }
            | ExprKind::Chain { .. }
            | ExprKind::Binary {
                op: BinOp::And | BinOp::Or,
                ..
            }
    )
}

fn with_call(e: &Expr) -> Option<(&Expr, &Expr)> {
    match &e.kind {
        ExprKind::MethodCall {
            base, name, args, ..
        } if name == "with" && args.len() == 1 => {
            Some((base, &args[0]))
        }
        _ => None,
    }
}

#[derive(Clone)]
enum Armed {
    Undo(TreeBlock),
    Cut {
        base: Expr,
        flag: BindingId,
        len: BindingId,
        mark: usize,
        at: Span,
        whole: Span,
    },
    Back {
        base: Expr,
        flag: BindingId,
        index: BindingId,
        old: BindingId,
        at: Span,
        whole: Span,
    },
}

fn edge(at: Span, end: bool) -> Span {
    let p = if end { at.end } else { at.start };
    Span::new(at.file, p, p)
}

fn same_place(resolution: &Resolution, a: &Expr, b: &Expr) -> bool {
    match (lang_tree::as_place(a), lang_tree::as_place(b)) {
        (Some((_, x, xs)), Some((_, y, ys))) => {
            resolution.use_at(x).is_some_and(|id| resolution.use_at(y)
            == Some(id))
                && xs.len() == ys.len()
                && xs.iter().zip(&ys).all(|(p, q)| match (p, q) {
                    (Step::Field(f, _), Step::Field(g, _)) => f == g,
                    _ => false,
                })
        }
        _ => false,
    }
}

fn fork_name(e: &Expr) -> &'static str {
    match e.kind {
        ExprKind::Match(_) => "match",
        ExprKind::Arena(_) => "arena",
        _ => "branch",
    }
}

fn index_exprs(a: &AssignStmt) -> Vec<&Expr> {
    a.path
        .iter()
        .filter_map(|step| match step {
            Step::Index(at) => Some(at),
            Step::Field(..) => None,
        })
        .collect()
}

fn compound_span(a: &AssignStmt) -> Span {
    a.name_span.to(a.value.span)
}

fn forks(e: &Expr, r: &Resolution) -> bool {
    if is_fork(e, r) {
        return true;
    }
    match &e.kind {
        ExprKind::Unary { value, .. } => forks(value, r),
        ExprKind::Binary { left, right, .. } => {
            forks(left, r) || forks(right, r)
        }
        ExprKind::Within { at, list } => forks(at, r) || forks(list,
        r),
        ExprKind::Index { base, at } => forks(base, r) || forks(at, r),
        ExprKind::Member { base, .. } => forks(base, r),
        ExprKind::Ask(inner) => forks(inner, r),
        ExprKind::Call { args, .. }
        | ExprKind::ListLit(args)
        | ExprKind::Create { args, .. } => args.iter().any(|x|
        forks(x, r)),
        ExprKind::CallValue { callee: base, args }
        | ExprKind::MethodCall { base, args, .. } => {
            forks(base, r) || args.iter().any(|x| forks(x, r))
        }
        ExprKind::Range { start, end } => {
            forks(start, r) || end.as_deref().is_some_and(|x| forks(x,
            r))
        }
        ExprKind::Str(parts) => parts.iter().any(|p| match p {
            StrPart::Expr(x) => forks(x, r),
            StrPart::Text(_) | StrPart::Why(_) => false,
        }),
        ExprKind::StructLit { fields, .. }
        | ExprKind::VariantLit { fields, .. } => {
            fields.iter().any(|f| forks(&f.2, r))
        }
        _ => false,
    }
}

pub fn lower(
    f: &Function,
    resolution: &Resolution,
) -> Result<Graph, Untranslated> {
    lower_body("function", &f.name, &f.body, resolution)
}

pub fn lower_body(
    kind: &'static str,
    name: &str,
    body: &TreeBlock,
    resolution: &Resolution,
) -> Result<Graph, Untranslated> {
    lower_body_with_refs(kind, name, body, resolution, &|_| false)
}

pub fn lower_body_with_refs(
    kind: &'static str,
    name: &str,
    body: &TreeBlock,
    resolution: &Resolution,
    mut_ref: &dyn Fn(Span) -> bool,
) -> Result<Graph, Untranslated> {
    let mut low = Lower::new(resolution, mut_ref, name, None);
    low.lower_block(body)?;
    Ok(low.into_graph(kind, name.to_string()))
}

pub fn lower_body_lifted(
    kind: &'static str,
    name: &str,
    body: &TreeBlock,
    resolution: &Resolution,
    mut_ref: &dyn Fn(Span) -> bool,
    binding: Option<BindingId>,
) -> Result<(Graph, Vec<(String, Function, Vec<Capture>)>),
Untranslated> {
    let mut low = Lower::new(resolution, mut_ref, name, binding);
    low.lower_block(body)?;
    let decls = std::mem::take(&mut low.decls);
    Ok((low.into_graph(kind, name.to_string()), decls))
}
