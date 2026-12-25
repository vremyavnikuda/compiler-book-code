use std::collections::{BTreeSet, HashMap, VecDeque};

use lang_diagnostics::Span;
use lang_tree::{
    BindingId, BindingKind, Block, ChainOp, Expr, ExprKind, Function,
    InlineBlock, Pattern, Program, Resolution, SearchHead, Step, Stmt,
    TypeKind,
};

use crate::{
    cost, first_where, requires_control_flow, resolve_in, EffectParamId,
    EffectSubst, Signature, Ty, TypeInfo,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum ReceiverKind {
    ExternalEntity,
    CellState,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Origin {
    Owned(BindingId),
    BorrowedParam(usize),
    BorrowedReceiver(ReceiverKind),
    UnknownExternal,
}

impl Origin {
    fn is_external(self) -> bool {
        !matches!(self, Origin::Owned(_))
    }

    fn as_demand(self) -> Option<Demand> {
        match self {
            Origin::Owned(_) => None,
            Origin::BorrowedParam(i) => Some(Demand::Param(i)),
            Origin::BorrowedReceiver(_) => Some(Demand::Receiver),
            Origin::UnknownExternal => Some(Demand::Unknown),
        }
    }
}

type Origins = BTreeSet<Origin>;

#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(crate) enum Demand {
    Param(usize),
    Receiver,
    Unknown,
}

#[derive(Debug, Clone, PartialEq, Eq, Default)]
pub struct WriteSummary {
    pub written_params: BTreeSet<usize>,
    pub writes_receiver: bool,
    pub unknown_external_write: bool,
    pub(crate) conditional:
        std::collections::BTreeMap<Demand, BTreeSet<EffectParamId>>,
}

impl WriteSummary {
    fn is_empty(&self) -> bool {
        self.written_params.is_empty()
            && !self.writes_receiver
            && !self.unknown_external_write
            && self.conditional.is_empty()
    }

    fn add_unconditional(&mut self, demand: Demand) {
        match demand {
            Demand::Param(i) => {
                self.written_params.insert(i);
            }
            Demand::Receiver => self.writes_receiver = true,
            Demand::Unknown => self.unknown_external_write = true,
        }
    }

    fn add_conditional(
        &mut self,
        demand: Demand,
        vars: &BTreeSet<EffectParamId>,
    ) {
        let known = match demand {
            Demand::Param(i) => self.written_params.contains(&i),
            Demand::Receiver => self.writes_receiver,
            Demand::Unknown => self.unknown_external_write,
        };
        if known || vars.is_empty() {
            self.add_unconditional(demand);
            return;
        }
        self.conditional
            .entry(demand)
            .or_default()
            .extend(vars.iter().copied());
    }
}

#[derive(Debug, Clone)]
struct CallEdge {
    at: Span,
    callee: String,
    callee_demand: Demand,
    caller_origins: Origins,
    boundary: bool,
    conditional: bool,
}

#[derive(Default)]
struct BodyResult {
    summary: WriteSummary,
    own_external_write: Option<Span>,
    direct_demands: BTreeSet<Demand>,
    call_edges: Vec<CallEdge>,
    targets: BTreeSet<String>,
    bindings: HashMap<BindingId, Origins>,
}

pub struct WriteAnalysis {
    summaries: HashMap<String, WriteSummary>,
    own_writes: HashMap<String, Span>,
    direct_demands: HashMap<String, BTreeSet<Demand>>,
    call_edges: HashMap<String, Vec<CallEdge>>,
    body_bindings: HashMap<String, HashMap<BindingId, Origins>>,
    receiver_owned: HashMap<String, bool>,
    receiver_kinds: HashMap<String, ReceiverKind>,
    interfaces: HashMap<String, (u32, Option<WriteSummary>)>,
    substs: HashMap<(u32, u32, u32), EffectSubst>,
}

struct BodySpec<'a> {
    key: String,
    body: &'a Block,
    param_bindings: Vec<(Option<BindingId>, Ty)>,
    generics: Vec<String>,
    receiver_owned: bool,
    receiver_kind: Option<ReceiverKind>,
    public: bool,
    writes_receiver: bool,
    atomic: bool,
}

struct Context<'a> {
    program: &'a Program,
    cost: &'a cost::Cost<'a>,
    resolution: &'a Resolution,
    functions: &'a HashMap<&'a str, Signature>,
    enums: &'a HashMap<String, Vec<String>>,
    types: &'a HashMap<String, TypeInfo>,
    receivers: &'a HashMap<(u32, u32, u32), Ty>,
    interfaces: &'a HashMap<String, (u32, Option<WriteSummary>)>,
    substs: &'a HashMap<(u32, u32, u32), EffectSubst>,
}

impl WriteAnalysis {
    pub fn analyze(
        program: &Program,
        cost: &cost::Cost,
        resolution: &Resolution,
        functions: &HashMap<&str, Signature>,
        enums: &HashMap<String, Vec<String>>,
        types: &HashMap<String, TypeInfo>,
        substs: &HashMap<(u32, u32, u32), EffectSubst>,
    ) -> Self {
        let mut bodies = collect_bodies(program, resolution, functions, types, enums);
        bodies.sort_by(|a, b| a.key.cmp(&b.key));
        let body_index: HashMap<&str, usize> = bodies
            .iter()
            .enumerate()
            .map(|(i, b)| (b.key.as_str(), i))
            .collect();
        let receivers = collect_receivers(program, &bodies, cost);
        let mut interfaces: HashMap<String, (u32, Option<WriteSummary>)> =
            bodies
                .iter()
                .map(|spec| {
                    let summary = spec.public.then(|| seed(spec));
                    (spec.key.clone(), (spec.body.span.file, summary))
                })
                .collect();
        for _ in 0..=bodies.len() + 1 {
            let ctx = Context {
                program,
                cost,
                resolution,
                functions,
                enums,
                types,
                receivers: &receivers,
                interfaces: &interfaces,
                substs,
            };
            let summaries = fixpoint(&ctx, &bodies, &body_index);
            let next: HashMap<String, (u32, Option<WriteSummary>)> = bodies
                .iter()
                .map(|spec| {
                    let summary = spec.public.then(|| {
                        let mut summary = seed(spec);
                        let body = eval_body(
                            &ctx,
                            spec,
                            &summaries,
                            None,
                        )
                        .summary;
                        summary
                            .written_params
                            .extend(body.written_params.iter().copied());
                        summary.writes_receiver |= body.writes_receiver;
                        summary.unknown_external_write |=
                            body.unknown_external_write;
                        for (demand, vars) in body.conditional {
                            if let Demand::Param(i) = demand
                                && !body.written_params.contains(&i)
                            {
                                summary.written_params.remove(&i);
                            }
                            summary.add_conditional(demand, &vars);
                        }
                        summary
                    });
                    (spec.key.clone(), (spec.body.span.file, summary))
                })
                .collect();
            if next == interfaces {
                break;
            }
            interfaces = next;
        }
        let ctx = Context {
            program,
            cost,
            resolution,
            functions,
            enums,
            types,
            receivers: &receivers,
            interfaces: &interfaces,
            substs,
        };
        let summaries = fixpoint(&ctx, &bodies, &body_index);

        let mut own_writes = HashMap::new();
        let mut direct_demands = HashMap::new();
        let mut call_edges = HashMap::new();
        let mut body_bindings = HashMap::new();
        let mut receiver_owned = HashMap::new();
        let mut receiver_kinds = HashMap::new();
        for spec in &bodies {
            let res = eval_body(&ctx, spec, &summaries, None);
            if let Some(at) = res.own_external_write {
                own_writes.insert(spec.key.clone(), at);
            }
            direct_demands.insert(spec.key.clone(), res.direct_demands);
            call_edges.insert(spec.key.clone(), res.call_edges);
            body_bindings.insert(spec.key.clone(), res.bindings);
            receiver_owned.insert(spec.key.clone(), spec.receiver_owned);
            if let Some(kind) = spec.receiver_kind {
                receiver_kinds.insert(spec.key.clone(), kind);
            }
        }

        Self {
            summaries,
            own_writes,
            direct_demands,
            call_edges,
            body_bindings,
            receiver_owned,
            receiver_kinds,
            interfaces,
            substs: substs.clone(),
        }
    }

    pub fn own_write(&self, body_key: &str) -> Option<Span> {
        self.own_writes.get(body_key).copied()
    }

    pub fn callee_write(&self, body_key: &str) -> Option<(Vec<String>, Span)> {
        if self.own_writes.contains_key(body_key) {
            return None;
        }
        let edges = self.call_edges.get(body_key)?;
        let mut best: Option<(Vec<String>, Span)> = None;
        for edge in edges {
            if edge.conditional
                || !edge.caller_origins.iter().any(|o| o.is_external())
            {
                continue;
            }
            let tail = if edge.boundary {
                vec![edge.callee.clone()]
            } else {
                let Some(tail) = self
                    .shortest_writer(&edge.callee, edge.callee_demand)
                else {
                    continue;
                };
                tail
            };
            let mut path = Vec::with_capacity(1 + tail.len());
            path.push(body_key.to_string());
            path.extend(tail);
            let at_key = (edge.at.file, edge.at.start, edge.at.end);
            let better = match &best {
                None => true,
                Some((p, prev_at)) => {
                    let prev_key =
                        (prev_at.file, prev_at.start, prev_at.end);
                    (path.len(), &path, at_key) < (p.len(), p, prev_key)
                }
            };
            if better {
                best = Some((path, edge.at));
            }
        }
        best
    }

    pub fn requires_write(
        &self,
        f: &Function,
        cond: &Expr,
        cost: &cost::Cost,
        resolution: &Resolution,
        program: &Program,
        functions: &HashMap<&str, Signature>,
        enums: &HashMap<String, Vec<String>>,
        types: &HashMap<String, TypeInfo>,
    ) -> Option<(Span, Option<String>)> {
        if requires_control_flow(cond).is_some() {
            return None;
        }
        let mut initial = HashMap::new();
        for (i, p) in f.params.iter().enumerate() {
            if let Some(id) = resolution.declared_at(p.name_span, &p.name) {
                let mut set = BTreeSet::new();
                set.insert(Origin::BorrowedParam(i));
                initial.insert(id, set);
            }
        }
        let generics = crate::type_names(&f.generics);
        let receivers = receivers_in_expr(program, cond, cost);
        let ctx = Context {
            program,
            cost,
            resolution,
            functions,
            enums,
            types,
            receivers: &receivers,
            interfaces: &self.interfaces,
            substs: &self.substs,
        };
        let receiver_owned = self
            .receiver_owned
            .get(f.name.as_str())
            .copied()
            .unwrap_or(false);
        let receiver_kind = self.receiver_kinds.get(f.name.as_str()).copied();
        let mut walker = BodyWalker::new(
            &ctx,
            &generics,
            &self.summaries,
            initial,
            None,
            receiver_owned,
            receiver_kind,
        );
        walker.walk_expr(cond);
        walker.first_external_effect()
    }

    pub fn when_write(
        &self,
        enclosing_key: &str,
        block: &InlineBlock,
        cost: &cost::Cost,
        resolution: &Resolution,
        program: &Program,
        functions: &HashMap<&str, Signature>,
        enums: &HashMap<String, Vec<String>>,
        types: &HashMap<String, TypeInfo>,
    ) -> Option<(Span, Option<String>)> {
        let initial = self
            .body_bindings
            .get(enclosing_key)
            .cloned()
            .unwrap_or_default();
        let generics = generics_of_body(program, enclosing_key);
        let receivers = receivers_in_block(program, &block.body, cost);
        let ctx = Context {
            program,
            cost,
            resolution,
            functions,
            enums,
            types,
            receivers: &receivers,
            interfaces: &self.interfaces,
            substs: &self.substs,
        };
        let receiver_owned = self
            .receiver_owned
            .get(enclosing_key)
            .copied()
            .unwrap_or(false);
        let receiver_kind = self.receiver_kinds.get(enclosing_key).copied();
        let mut local_ids = BTreeSet::new();
        for (name, span) in &block.params {
            if let Some(id) = resolution.declared_at(*span, name) {
                local_ids.insert(id);
            }
        }
        let mut walker = BodyWalker::new(
            &ctx,
            &generics,
            &self.summaries,
            initial,
            Some(local_ids),
            receiver_owned,
            receiver_kind,
        );
        for (name, span) in &block.params {
            if let Some(id) = resolution.declared_at(*span, name) {
                let mut set = BTreeSet::new();
                set.insert(Origin::Owned(id));
                walker.bindings.entry(id).or_insert(set);
            }
        }
        walker.run_block_fixpoint(&block.body);
        walker.first_external_effect()
    }

    fn shortest_writer(
        &self,
        start_callee: &str,
        start_demand: Demand,
    ) -> Option<Vec<String>> {
        type State = (String, Demand, bool);
        let mut prev: HashMap<State, State> = HashMap::new();
        let mut seen = BTreeSet::new();
        let mut queue = VecDeque::new();
        let root = (start_callee.to_string(), start_demand, false);
        seen.insert(root.clone());
        queue.push_back(root);
        while let Some((node, demand, boundary)) = queue.pop_front() {
            if boundary || self
                .direct_demands
                .get(&node)
                .is_some_and(|d| d.contains(&demand))
            {
                let mut path = vec![node.clone()];
                let mut cur = (node, demand, boundary);
                while let Some(p) = prev.get(&cur) {
                    path.push(p.0.clone());
                    cur = p.clone();
                }
                path.reverse();
                return Some(path);
            }
            let Some(edges) = self.call_edges.get(&node) else {
                continue;
            };
            let mut nexts: Vec<&CallEdge> = edges
                .iter()
                .filter(|e| {
                    !e.conditional
                        && e.caller_origins
                            .iter()
                            .filter_map(|o| o.as_demand())
                            .any(|d| d == demand)
                })
                .collect();
            nexts.sort_by(|a, b| {
                (&a.callee, a.callee_demand).cmp(&(&b.callee, b.callee_demand))
            });
            for edge in nexts {
                let state = (
                    edge.callee.clone(),
                    edge.callee_demand,
                    edge.boundary,
                );
                if seen.insert(state.clone()) {
                    prev.insert(
                        state.clone(),
                        (node.clone(), demand, boundary),
                    );
                    queue.push_back(state);
                }
            }
        }
        None
    }
}

fn eval_body(
    ctx: &Context,
    spec: &BodySpec,
    summaries: &HashMap<String, WriteSummary>,
    local_scope_only: Option<BTreeSet<BindingId>>,
) -> BodyResult {
    let mut initial = HashMap::new();
    for (i, (id, ty)) in spec.param_bindings.iter().enumerate() {
        let Some(id) = id else { continue };
        let mut set = BTreeSet::new();
        if is_borrowed_mut_ty_or_opt(ty) {
            set.insert(Origin::BorrowedParam(i));
        } else {
            set.insert(Origin::Owned(*id));
        }
        initial.insert(*id, set);
    }

    let mut walker = BodyWalker::new(
        ctx,
        &spec.generics,
        summaries,
        initial,
        local_scope_only,
        spec.receiver_owned,
        spec.receiver_kind,
    );
    walker.run_block_fixpoint(spec.body);
    walker.finish()
}

fn seed(spec: &BodySpec) -> WriteSummary {
    WriteSummary {
        written_params: spec
            .param_bindings
            .iter()
            .enumerate()
            .filter(|(_, (_, ty))| is_borrowed_mut_ty_or_opt(ty))
            .map(|(i, _)| i)
            .collect(),
        writes_receiver: spec.writes_receiver,
        unknown_external_write: spec.atomic,
        conditional: Default::default(),
    }
}

fn fixpoint(
    ctx: &Context,
    bodies: &[BodySpec],
    body_index: &HashMap<&str, usize>,
) -> HashMap<String, WriteSummary> {
    let mut summaries: HashMap<String, WriteSummary> = bodies
        .iter()
        .map(|b| (b.key.clone(), WriteSummary::default()))
        .collect();
    let mut targets_of: HashMap<String, BTreeSet<String>> =
        HashMap::new();
    for spec in bodies {
        let res = eval_body(ctx, spec, &summaries, None);
        let targets: BTreeSet<String> = res
            .targets
            .into_iter()
            .filter(|t| summaries.contains_key(t))
            .collect();
        targets_of.insert(spec.key.clone(), targets);
    }
    for scc in tarjan_scc(&targets_of, bodies) {
        let self_loop = scc.iter().any(|k| targets_of[k].contains(k));
        if scc.len() == 1 && !self_loop {
            let spec = &bodies[body_index[scc[0].as_str()]];
            let next = eval_body(ctx, spec, &summaries, None).summary;
            summaries.insert(scc[0].clone(), next);
        } else {
            let mut members = scc;
            members.sort();
            loop {
                let mut changed = false;
                for key in &members {
                    let spec = &bodies[body_index[key.as_str()]];
                    let next =
                        eval_body(ctx, spec, &summaries, None).summary;
                    let cur = summaries.get_mut(key).expect("summary");
                    if *cur != next {
                        *cur = next;
                        changed = true;
                    }
                }
                if !changed {
                    break;
                }
            }
        }
    }
    summaries
}

struct BodyWalker<'a> {
    ctx: &'a Context<'a>,
    generics: &'a [String],
    summaries: &'a HashMap<String, WriteSummary>,
    receiver_owned: bool,
    receiver_kind: Option<ReceiverKind>,
    bindings: HashMap<BindingId, Origins>,
    local_ids: Option<BTreeSet<BindingId>>,
    own_external_write: Option<Span>,
    direct_demands: BTreeSet<Demand>,
    call_edges: Vec<CallEdge>,
    call_targets: BTreeSet<String>,
    written_summary: WriteSummary,
    first_ext_call: Option<(Span, String)>,
    unfolding: Vec<*const Expr>,
}

impl<'a> BodyWalker<'a> {
    fn new(
        ctx: &'a Context<'a>,
        generics: &'a [String],
        summaries: &'a HashMap<String, WriteSummary>,
        bindings: HashMap<BindingId, Origins>,
        local_ids: Option<BTreeSet<BindingId>>,
        receiver_owned: bool,
        receiver_kind: Option<ReceiverKind>,
    ) -> Self {
        Self {
            ctx,
            generics,
            summaries,
            receiver_owned,
            receiver_kind,
            bindings,
            local_ids,
            own_external_write: None,
            direct_demands: BTreeSet::new(),
            call_edges: Vec::new(),
            call_targets: BTreeSet::new(),
            written_summary: WriteSummary::default(),
            first_ext_call: None,
            unfolding: Vec::new(),
        }
    }

    fn run_block_fixpoint(&mut self, body: &Block) {
        loop {
            let before = self.bindings.clone();
            self.own_external_write = None;
            self.direct_demands.clear();
            self.call_edges.clear();
            self.call_targets.clear();
            self.written_summary = WriteSummary::default();
            self.first_ext_call = None;

            self.walk_block(body);
            if self.bindings == before {
                break;
            }
        }
    }

    fn walk_defaults(
        &mut self,
        ty: &str,
        written: &[String],
        by_call: bool,
        site: Span,
    ) {
        let Some(d) = self
            .ctx
            .program
            .types
            .iter()
            .find(|d| d.name == ty)
        else {
            return;
        };
        if by_call && d.make.is_some() {
            return;
        }
        for f in &d.fields {
            if written.iter().any(|w| w == &f.name) {
                continue;
            }
            let Some(def) = &f.default else { continue };
            let key: *const Expr = def;
            if self.unfolding.contains(&key) {
                continue;
            }
            self.unfolding.push(key);
            let _ = self.walk_expr_at(def, Some(site));
            self.unfolding.pop();
        }
    }

    fn finish(self) -> BodyResult {
        BodyResult {
            summary: self.written_summary,
            own_external_write: self.own_external_write,
            direct_demands: self.direct_demands,
            call_edges: self.call_edges,
            targets: self.call_targets,
            bindings: self.bindings,
        }
    }

    fn first_external_effect(&self) -> Option<(Span, Option<String>)> {
        if let Some(at) = self.own_external_write {
            return Some((at, None));
        }
        self.first_ext_call
            .as_ref()
            .map(|(at, callee)| (*at, Some(callee.clone())))
    }

    fn is_external_origin(&self, origin: Origin) -> bool {
        match origin {
            Origin::BorrowedParam(_)
            | Origin::BorrowedReceiver(_)
            | Origin::UnknownExternal => true,
            Origin::Owned(id) => self
                .local_ids
                .as_ref()
                .is_some_and(|locals| !locals.contains(&id)),
        }
    }

    fn mark_local(&mut self, id: BindingId) {
        if let Some(locals) = &mut self.local_ids {
            locals.insert(id);
        }
    }

    fn join_binding(&mut self, id: BindingId, origins: &Origins) {
        let entry = self.bindings.entry(id).or_default();
        for &o in origins {
            entry.insert(o);
        }
    }

    fn join_inherited(
        &mut self,
        id: BindingId,
        inherits: bool,
        src_origins: &Origins,
    ) {
        if inherits {
            if !src_origins.is_empty() {
                self.join_binding(id, src_origins);
            } else {
                let mut unk = BTreeSet::new();
                unk.insert(Origin::UnknownExternal);
                self.join_binding(id, &unk);
            }
        } else {
            let mut own = BTreeSet::new();
            own.insert(Origin::Owned(id));
            self.join_binding(id, &own);
        }
    }

    fn origins_of_binding(&self, id: BindingId) -> Origins {
        if let Some(known) = self.bindings.get(&id) {
            return known.clone();
        }
        let mut out = BTreeSet::new();
        match self.ctx.resolution.binding(id).map(|b| b.kind) {
            Some(BindingKind::Receiver) => {
                if self.receiver_owned {
                    out.insert(Origin::Owned(id));
                } else {
                    let kind = self
                        .receiver_kind
                        .unwrap_or(ReceiverKind::ExternalEntity);
                    out.insert(Origin::BorrowedReceiver(kind));
                }
            }
            _ => {
                out.insert(Origin::UnknownExternal);
            }
        }
        out
    }

    fn record_direct_write(&mut self, targets: &Origins, at: Span) {
        let mut hits_external = false;
        for &o in targets {
            if let Some(d) = o.as_demand() {
                self.direct_demands.insert(d);
            }
            match o {
                Origin::BorrowedParam(i) => {
                    self.written_summary.written_params.insert(i);
                    hits_external = true;
                }
                Origin::BorrowedReceiver(_) => {
                    self.written_summary.writes_receiver = true;
                    hits_external = true;
                }
                Origin::UnknownExternal => {
                    self.written_summary.unknown_external_write = true;
                    hits_external = true;
                }
                Origin::Owned(id) => {
                    if self.is_external_origin(Origin::Owned(id)) {
                        hits_external = true;
                    }
                }
            }
        }
        if hits_external && self.own_external_write.is_none() {
            self.own_external_write = Some(at);
        }
    }

    fn record_callee_write(
        &mut self,
        callee: &str,
        callee_demand: Demand,
        caller_origins: &Origins,
        at: Span,
        boundary: bool,
    ) {
        self.call_edges.push(CallEdge {
            at,
            callee: callee.to_string(),
            callee_demand,
            caller_origins: caller_origins.clone(),
            boundary,
            conditional: false,
        });
        let mut hits_external = false;
        for &o in caller_origins {
            match o {
                Origin::BorrowedParam(i) => {
                    self.written_summary.written_params.insert(i);
                    hits_external = true;
                }
                Origin::BorrowedReceiver(_) => {
                    self.written_summary.writes_receiver = true;
                    hits_external = true;
                }
                Origin::UnknownExternal => {
                    self.written_summary.unknown_external_write = true;
                    hits_external = true;
                }
                Origin::Owned(id) => {
                    if self.is_external_origin(Origin::Owned(id)) {
                        hits_external = true;
                    }
                }
            }
        }
        if hits_external && self.first_ext_call.is_none() {
            self.first_ext_call = Some((at, callee.to_string()));
        }
    }

    fn record_conditional_write(
        &mut self,
        callee: &str,
        demand: Demand,
        caller_origins: &Origins,
        at: Span,
        vars: &BTreeSet<EffectParamId>,
        boundary: bool,
    ) {
        if vars.is_empty() {
            self.record_callee_write(
                callee,
                demand,
                caller_origins,
                at,
                boundary,
            );
            return;
        }
        self.call_edges.push(CallEdge {
            at,
            callee: callee.to_string(),
            callee_demand: demand,
            caller_origins: caller_origins.clone(),
            boundary,
            conditional: true,
        });
        let mut hits_external = false;
        for &o in caller_origins {
            if let Some(d) = o.as_demand() {
                self.direct_demands.insert(d);
                self.written_summary.add_conditional(d, vars);
                hits_external = true;
            } else if self.is_external_origin(o) {
                hits_external = true;
            }
        }
        if hits_external && self.first_ext_call.is_none() {
            self.first_ext_call = Some((at, callee.to_string()));
        }
    }

    fn for_element_aliases(&self, source: &Expr) -> bool {
        let ty = self.ctx.cost.ty(source);
        matches!(ty, Ty::Ref(_) | Ty::MutRef(_))
            && matches!(ty.behind(), Ty::List(_) | Ty::Map(_, _))
    }

    fn walk_block(&mut self, block: &Block) -> Origins {
        let mut last = BTreeSet::new();
        let len = block.statements.len();
        for (idx, stmt) in block.statements.iter().enumerate() {
            let is_tail = block.tail && idx + 1 == len;
            match (stmt, is_tail) {
                (Stmt::Expr(e), true) => last = self.walk_expr(e),
                _ => self.walk_stmt(stmt),
            }
        }
        last
    }

    fn walk_stmt(&mut self, stmt: &Stmt) {
        match stmt {
            Stmt::Let(l) => {
                let val_origins = self.walk_expr(&l.value);
                if let Some(id) =
                    self.ctx.resolution.declared_at(l.name_span, &l.name)
                {
                    self.mark_local(id);
                    let declared_borrowed = resolve_in(
                        &l.ty,
                        self.ctx.enums,
                        self.ctx.types,
                        self.generics,
                        &[],
                    )
                    .is_some_and(|t| is_borrowed_mut_ty_or_opt(&t));
                    self.join_inherited(id, declared_borrowed, &val_origins);
                }
            }
            Stmt::Assign(a) => {
                if let Some(ptr) = &a.deref {
                    let ptr_origins = self.walk_expr(ptr);
                    for step in &a.path {
                        if let Step::Index(at) = step {
                            self.walk_expr(at);
                        }
                    }
                    self.walk_expr(&a.value);
                    self.record_direct_write(&ptr_origins, a.name_span);
                    return;
                }
                for step in &a.path {
                    if let Step::Index(at) = step {
                        self.walk_expr(at);
                    }
                }
                let val_origins = self.walk_expr(&a.value);
                if let Some(id) = self.ctx.resolution.use_at(a.name_span) {
                    let target_origins = self.origins_of_binding(id);
                    self.record_direct_write(&target_origins, a.name_span);
                    if a.path.is_empty()
                        && is_borrowed_mut_ty_or_opt(&self.ctx.cost.ty(&a.value))
                    {
                        self.join_binding(id, &val_origins);
                    }
                }
            }
            Stmt::Discard(e) => {
                let target_origins = self.walk_expr(e);
                if self.ctx.resolution.is_reset(e.span) {
                    self.record_direct_write(&target_origins, e.span);
                }
            }
            Stmt::Expr(e)
            | Stmt::Post(e)
            | Stmt::Drain(e)
            | Stmt::Emit(e)
            | Stmt::Assert(e)
            | Stmt::Invariant(e) => {
                self.walk_expr(e);
            }
            Stmt::Return(r) => {
                if let Some(v) = &r.value {
                    self.walk_expr(v);
                }
            }
            Stmt::If(i) => {
                self.walk_expr(&i.cond);
                self.walk_block(&i.then_block);
                if let Some(b) = &i.else_block {
                    self.walk_block(b);
                }
            }
            Stmt::While(w) => {
                self.walk_expr(&w.cond);
                self.walk_block(&w.body);
            }
            Stmt::Undo(b) => {
                self.walk_block(b);
            }
            Stmt::For(x) => {
                let src_origins = self.walk_expr(&x.source);
                if let Some(id) =
                    self.ctx.resolution.declared_at(x.name_span, &x.name)
                {
                    self.mark_local(id);
                    let aliases = self.for_element_aliases(&x.source);
                    self.join_inherited(id, aliases, &src_origins);
                }
                self.walk_block(&x.body);
            }
            Stmt::Break(_) | Stmt::Continue(_) => {}
            Stmt::Fn(_) => {}
        }
    }

    fn walk_expr(&mut self, e: &Expr) -> Origins {
        self.walk_expr_at(e, None)
    }

    fn walk_callback(
        &mut self,
        callee: &Expr,
        args: &[Expr],
        at: Span,
        override_at: Option<Span>,
    ) -> Origins {
        self.walk_expr_at(callee, override_at);
        let ty = self.ctx.cost.ty(callee);
        let sig = match &ty {
            Ty::Fn(sig) => Some(sig),
            _ => None,
        };
        let vars: BTreeSet<EffectParamId> = sig
            .map(|sig| sig.trace_vars().collect())
            .unwrap_or_default();
        let writes = sig.is_none_or(|sig| match sig.trace() {
            Some(trace) if trace.settled => {
                !trace.vars.is_empty()
                    || trace.mask.contains(crate::contracts::write_bit())
            }
            _ => !sig.forbids(crate::WRITE),
        });
        for (i, arg) in args.iter().enumerate() {
            let origins = self.walk_expr_at(arg, override_at);
            let place = sig.is_some_and(|sig| {
                sig.params
                    .get(i)
                    .is_some_and(is_borrowed_mut_ty_or_opt)
            });
            if !writes || !place {
                continue;
            }
            if vars.is_empty() {
                self.record_direct_write(&origins, at);
                continue;
            }
            for origin in &origins {
                let Some(demand) = origin.as_demand() else {
                    continue;
                };
                self.record_conditional_write(
                    "<value>",
                    demand,
                    &BTreeSet::from([*origin]),
                    at,
                    &vars,
                    false,
                );
            }
        }
        if writes {
            let unknown = BTreeSet::from([Origin::UnknownExternal]);
            if vars.is_empty() {
                self.record_direct_write(&unknown, at);
            } else {
                self.record_conditional_write(
                    "<value>",
                    Demand::Unknown,
                    &unknown,
                    at,
                    &vars,
                    false,
                );
            }
        }
        BTreeSet::new()
    }

    fn walk_expr_at(
        &mut self,
        e: &Expr,
        override_at: Option<Span>,
    ) -> Origins {
        let call_at = override_at.unwrap_or(e.span);
        match &e.kind {
            ExprKind::Fn(f) => {
                for c in &f.captures {
                    if !c.copy {
                        continue;
                    }
                    let Some(source) = self.ctx.cost.ty_at(c.name_span)
                    else {
                        continue;
                    };
                    let owner = match &source {
                        Ty::Optional(inner) => inner.as_ref(),
                        other => other,
                    };
                    let Ty::Data(type_name, _) = owner else {
                        continue;
                    };
                    if !self
                        .ctx
                        .types
                        .get(type_name)
                        .is_some_and(|t| {
                            t.methods.contains_key("copy")
                        })
                    {
                        continue;
                    }
                    let recv_origins = self
                        .ctx
                        .resolution
                        .use_at(c.name_span)
                        .map(|id| self.origins_of_binding(id))
                        .unwrap_or_default();
                    let target = format!("{type_name}.copy");
                    self.apply_callee(
                        &target,
                        Some(&recv_origins),
                        &[],
                        call_at,
                        c.span,
                    );
                }
                BTreeSet::new()
            }
            ExprKind::Name(_) => self
                .ctx
                .resolution
                .use_at(e.span)
                .map(|id| self.origins_of_binding(id))
                .unwrap_or_default(),
            ExprKind::Member { base, path, .. } => {
                let base_origins = self.walk_expr_at(base, override_at);
                if *path {
                    BTreeSet::new()
                } else {
                    base_origins
                }
            }
            ExprKind::Index { base, at } => {
                let base_origins = self.walk_expr_at(base, override_at);
                self.walk_expr_at(at, override_at);
                base_origins
            }
            ExprKind::MethodCall {
                base,
                name,
                args,
                ..
            } => {
                let base_origins = self.walk_expr_at(base, override_at);
                let mut arg_origins = Vec::with_capacity(args.len());
                for a in args {
                    arg_origins.push(self.walk_expr_at(a, override_at));
                }
                let plain = name.strip_suffix('~').unwrap_or(name);
                if plain == "mut_ref" && args.is_empty() {
                    return base_origins;
                }
                let owner = self
                    .ctx
                    .receivers
                    .get(&(e.span.file, e.span.start, e.span.end))
                    .cloned()
                    .unwrap_or_else(|| self.ctx.cost.ty(base));
                if matches!(owner, Ty::Arena) && plain == "alloc_zeroed" {
                    return base_origins;
                }
                match owner.behind() {
                    Ty::List(_)
                        if matches!(plain, "push" | "pop") =>
                    {
                        self.record_direct_write(&base_origins, call_at);
                    }
                    Ty::Map(_, _) if plain == "put" => {
                        self.record_direct_write(&base_origins, call_at);
                    }
                    Ty::MutSpan(_) if plain == "set" => {
                        self.record_direct_write(&base_origins, call_at);
                    }
                    Ty::Data(type_name, _)
                    | Ty::Cell(type_name)
                    | Ty::Addr(type_name) => {
                        let key = format!("{type_name}.{plain}");
                        self.apply_callee(
                            &key,
                            Some(&base_origins),
                            &arg_origins,
                            call_at,
                            e.span,
                        );
                    }
                    _ => {}
                }
                if plain == "or"
                    && is_borrowed_mut_ty_or_opt(&self.ctx.cost.ty(e))
                {
                    let mut out = base_origins;
                    if let Some(first) = arg_origins.first() {
                        out.extend(first.iter().copied());
                    }
                    return out;
                }
                if is_borrowed_mut_ty_or_opt(&self.ctx.cost.ty(e)) {
                    return base_origins;
                }
                BTreeSet::new()
            }
            ExprKind::CallValue { callee, args } => {
                self.walk_callback(callee, args, call_at, override_at)
            }
            ExprKind::Call { callee, args, .. } => {
                let nested = crate::nested_call_target(
                    callee,
                    e.span,
                    self.ctx.resolution,
                );
                if let Some(target) = nested {
                    let mut arg_origins = Vec::with_capacity(args.len());
                    for a in args {
                        arg_origins.push(self.walk_expr_at(a, override_at));
                    }
                    self.apply_callee(
                        &target,
                        None,
                        &arg_origins,
                        call_at,
                        e.span,
                    );
                    return BTreeSet::new();
                }
                if let Some(head) = self.ctx.resolution.local_call(callee, e.span) {
                    return self.walk_callback(&head, args, call_at, override_at);
                }
                let mut arg_origins = Vec::with_capacity(args.len());
                for a in args {
                    arg_origins.push(self.walk_expr_at(a, override_at));
                }
                if let Some(target) = self.free_target(callee) {
                    self.apply_callee(
                        &target,
                        None,
                        &arg_origins,
                        call_at,
                        e.span,
                    );
                }
                self.walk_defaults(callee, &[], true, call_at);
                BTreeSet::new()
            }
            ExprKind::Create { name, args } => {
                let mut arg_origins = Vec::with_capacity(args.len());
                for a in args {
                    arg_origins.push(self.walk_expr_at(a, override_at));
                }
                if self
                    .ctx
                    .types
                    .get(name)
                    .is_some_and(|t| t.make.is_some())
                {
                    let target = format!("{name}.make");
                    self.apply_callee(
                        &target,
                        None,
                        &arg_origins,
                        call_at,
                        e.span,
                    );
                }
                self.walk_defaults(name, &[], true, call_at);
                BTreeSet::new()
            }
            ExprKind::Unary { op, value } => {
                let inner = self.walk_expr_at(value, override_at);
                match op {
                    lang_tree::UnOp::AddrMut
                    | lang_tree::UnOp::Deref => inner,
                    _ => BTreeSet::new(),
                }
            }
            ExprKind::Ask(value) => {
                self.walk_expr_at(value, override_at);
                BTreeSet::new()
            }
            ExprKind::Maybe { base, .. }
            | ExprKind::OrReturn { base } => {
                let origins = self.walk_expr_at(base, override_at);
                if is_borrowed_mut_ty_or_opt(&self.ctx.cost.ty(e)) {
                    origins
                } else {
                    BTreeSet::new()
                }
            }
            ExprKind::Binary { left, right, .. } => {
                self.walk_expr_at(left, override_at);
                self.walk_expr_at(right, override_at);
                BTreeSet::new()
            }
            ExprKind::Chain { first, rest } => {
                self.walk_expr_at(first, override_at);
                for (_, x) in rest {
                    self.walk_expr_at(x, override_at);
                }
                BTreeSet::new()
            }
            ExprKind::Within { at, list } => {
                self.walk_expr_at(at, override_at);
                self.walk_expr_at(list, override_at);
                BTreeSet::new()
            }
            ExprKind::ListLit(items) => {
                for item in items {
                    self.walk_expr_at(item, override_at);
                }
                BTreeSet::new()
            }
            ExprKind::Range { start, end } => {
                self.walk_expr_at(start, override_at);
                if let Some(end) = end {
                    self.walk_expr_at(end, override_at);
                }
                BTreeSet::new()
            }
            ExprKind::StructLit { name, fields, .. } => {
                for (_, _, x) in fields {
                    self.walk_expr_at(x, override_at);
                }
                let written: Vec<String> = fields
                    .iter()
                    .map(|(n, _, _)| n.clone())
                    .collect();
                self.walk_defaults(name, &written, false, call_at);
                BTreeSet::new()
            }
            ExprKind::VariantLit { base, fields, .. } => {
                self.walk_expr_at(base, override_at);
                for (_, _, x) in fields {
                    self.walk_expr_at(x, override_at);
                }
                BTreeSet::new()
            }
            ExprKind::Str(parts) => {
                for p in parts {
                    if let StrPart::Expr(x) = p {
                        self.walk_expr_at(x, override_at);
                    }
                }
                BTreeSet::new()
            }
            ExprKind::Match(m) => {
                let scrut = self.walk_expr_at(&m.scrutinee, override_at);
                let scrut_borrowed =
                    is_borrowed_mut_ty_or_opt(&self.ctx.cost.ty(&m.scrutinee));
                let mut out = BTreeSet::new();
                for arm in &m.arms {
                    self.bind_pattern(
                        &arm.pattern,
                        if scrut_borrowed { Some(&scrut) } else { None },
                        override_at,
                    );
                    out.extend(self.walk_expr_at(&arm.value, override_at));
                }
                out
            }
            ExprKind::Arena(a) => {
                self.walk_expr_at(&a.cap, override_at);
                self.walk_expr_at(&a.site, override_at);
                if let Some(id) = self
                    .ctx
                    .resolution
                    .declared_at(a.binding_span, &a.binding)
                {
                    self.mark_local(id);
                    let mut own = BTreeSet::new();
                    own.insert(Origin::Owned(id));
                    self.join_binding(id, &own);
                }
                self.walk_block(&a.body);
                BTreeSet::new()
            }
            ExprKind::Block(b) => self.walk_block(b),
            ExprKind::ChainCall {
                base,
                op,
                block,
                ..
            } => {
                let base_origins = self.walk_expr_at(base, override_at);
                let borrowed =
                    is_borrowed_mut_ty_or_opt(&self.ctx.cost.ty(base));
                for (name, span) in &block.params {
                    if let Some(id) =
                        self.ctx.resolution.declared_at(*span, name)
                    {
                        self.mark_local(id);
                        self.join_inherited(id, borrowed, &base_origins);
                    }
                }
                let block_origins = self.walk_block(&block.body);
                if !is_borrowed_mut_ty_or_opt(&self.ctx.cost.ty(e)) {
                    return BTreeSet::new();
                }
                match op {
                    ChainOp::Then => block_origins,
                    ChainOp::When => base_origins,
                    ChainOp::OrElse => {
                        let mut out = base_origins;
                        out.extend(block_origins);
                        out
                    }
                }
            }
            ExprKind::SearchCall { base, head, .. } => {
                self.walk_expr_at(base, override_at);
                match &**head {
                    SearchHead::Arg(arg) => {
                        if let ExprKind::Name(name) = &arg.kind
                            && self.ctx.resolution.use_at(arg.span).is_none()
                            && self
                                .summaries
                                .get(name.as_str())
                                .is_some_and(|s| s.unknown_external_write)
                        {
                            let mut unk = BTreeSet::new();
                            unk.insert(Origin::UnknownExternal);
                            self.record_callee_write(
                                name,
                                Demand::Unknown,
                                &unk,
                                override_at.unwrap_or(arg.span),
                                false,
                            );
                        } else {
                            self.walk_expr_at(arg, override_at);
                        }
                    }
                    SearchHead::Pattern { pattern, .. } => {
                        self.bind_pattern(pattern, None, override_at);
                    }
                    SearchHead::Bind { pattern, cond, .. } => {
                        self.bind_pattern(pattern, None, override_at);
                        self.walk_expr_at(cond, override_at);
                    }
                }
                BTreeSet::new()
            }
            ExprKind::Int(_)
            | ExprKind::Dec(_)
            | ExprKind::Float(_)
            | ExprKind::Bool(_)
            | ExprKind::Char(_)
            | ExprKind::Empty => BTreeSet::new(),
        }
    }

    fn bind_pattern(
        &mut self,
        pattern: &Pattern,
        source: Option<&Origins>,
        override_at: Option<Span>,
    ) {
        match pattern {
            Pattern::Literal(e) => {
                self.walk_expr_at(e, override_at);
            }
            Pattern::Range { start, end, .. } => {
                self.walk_expr_at(start, override_at);
                if let Some(end) = end {
                    self.walk_expr_at(end, override_at);
                }
            }
            Pattern::Bind { name, span }
            | Pattern::Typed {
                name,
                name_span: span,
                ..
            } => {
                if let Some(id) = self.ctx.resolution.declared_at(*span, name)
                {
                    self.mark_local(id);
                    match source {
                        Some(src) => self.join_inherited(id, true, src),
                        None => {
                            let empty = BTreeSet::new();
                            self.join_inherited(id, false, &empty);
                        }
                    }
                }
            }
            Pattern::Record { fields, .. } => {
                for f in fields {
                    self.bind_pattern(&f.pattern, source, override_at);
                }
            }
            Pattern::VariantWith { base, args, .. } => {
                self.walk_expr_at(base, override_at);
                for a in args {
                    self.bind_pattern(a, source, override_at);
                }
            }
            Pattern::Wildcard | Pattern::Absent(_) => {}
        }
    }

    fn free_target(&self, callee: &str) -> Option<String> {
        if self.ctx.functions.contains_key(callee) {
            return Some(callee.to_string());
        }
        if self
            .ctx
            .types
            .get(callee)
            .is_some_and(|t| t.make.is_some())
        {
            return Some(format!("{callee}.make"));
        }
        None
    }

    fn apply_callee(
        &mut self,
        callee: &str,
        receiver_origins: Option<&Origins>,
        arg_origins: &[Origins],
        at: Span,
        lookup: Span,
    ) {
        let foreign = self
            .ctx
            .interfaces
            .get(callee)
            .filter(|(file, _)| *file != at.file);
        if foreign.is_none() {
            self.call_targets.insert(callee.to_string());
        }
        let summary = match foreign {
            Some((_, signature)) => signature.clone(),
            None => self.summaries.get(callee).cloned(),
        };
        let Some(summary) = summary else {
            return;
        };
        let boundary = foreign.is_some();
        if summary.is_empty() {
            return;
        }
        let unknown = BTreeSet::from([Origin::UnknownExternal]);
        let origins = |found: Option<&Origins>| {
            found
                .filter(|origins| {
                    !boundary
                        || origins.iter().any(|o| o.is_external())
                })
                .cloned()
                .or_else(|| boundary.then(|| unknown.clone()))
        };
        for p_idx in summary.written_params {
            if let Some(orig) = origins(arg_origins.get(p_idx)) {
                self.record_callee_write(
                    callee,
                    Demand::Param(p_idx),
                    &orig,
                    at,
                    boundary,
                );
            }
        }
        if summary.writes_receiver
            && let Some(recv) = origins(receiver_origins)
        {
            self.record_callee_write(
                callee,
                Demand::Receiver,
                &recv,
                at,
                boundary,
            );
        }
        if summary.unknown_external_write {
            self.record_callee_write(
                callee,
                Demand::Unknown,
                &unknown,
                at,
                boundary,
            );
        }
        for (demand, vars) in &summary.conditional {
            let found = match demand {
                Demand::Param(i) => origins(arg_origins.get(*i)),
                Demand::Receiver => origins(receiver_origins),
                Demand::Unknown => Some(unknown.clone()),
            };
            let Some(orig) = found else { continue };
            match self.condition_at(vars, lookup) {
                None => {
                    self.record_callee_write(
                        callee, *demand, &orig, at, boundary,
                    );
                }
                Some(remaining) if remaining.is_empty() => {}
                Some(remaining) => {
                    self.record_conditional_write(
                        callee,
                        *demand,
                        &orig,
                        at,
                        &remaining,
                        boundary,
                    );
                }
            }
        }
    }

    fn condition_at(
        &self,
        vars: &BTreeSet<EffectParamId>,
        at: Span,
    ) -> Option<BTreeSet<EffectParamId>> {
        let subst =
            self.ctx.substs.get(&(at.file, at.start, at.end));
        let write = crate::contracts::write_bit();
        let mut remaining = BTreeSet::new();
        for id in vars {
            match subst.and_then(|subst| subst.get(id)) {
                Some(set) => {
                    if set.mask.contains(write) {
                        return None;
                    }
                    remaining.extend(set.vars.iter().copied());
                }
                None => {
                    remaining.insert(*id);
                }
            }
        }
        Some(remaining)
    }
}

fn is_borrowed_mut_ty(ty: &Ty) -> bool {
    matches!(ty, Ty::MutRef(_) | Ty::MutSpan(_) | Ty::MutPtr(_))
}

fn is_borrowed_mut_ty_or_opt(ty: &Ty) -> bool {
    is_borrowed_mut_ty(ty)
        || matches!(ty, Ty::Optional(inner) if is_borrowed_mut_ty(inner))
}

fn collect_bodies<'a>(
    program: &'a Program,
    resolution: &Resolution,
    functions: &HashMap<&str, Signature>,
    types: &HashMap<String, TypeInfo>,
    enums: &HashMap<String, Vec<String>>,
) -> Vec<BodySpec<'a>> {
    let mut out = Vec::new();
    for f in &program.functions {
        let param_tys = functions
            .get(f.name.as_str())
            .map(|s| s.params.clone())
            .unwrap_or_default();
        let param_bindings = f
            .params
            .iter()
            .enumerate()
            .map(|(i, p)| {
                let id = resolution.declared_at(p.name_span, &p.name);
                let ty = param_tys
                    .get(i)
                    .cloned()
                    .unwrap_or_else(|| Ty::Var("?".into()));
                (id, ty)
            })
            .collect();
        out.push(BodySpec {
            key: f.name.clone(),
            body: &f.body,
            param_bindings,
            generics: crate::type_names(&f.generics),
            receiver_owned: false,
            receiver_kind: None,
            public: f.vis.is_public(),
            writes_receiver: false,
            atomic: false,
        });
    }
    for d in &program.types {
        let info = types.get(&d.name);
        let type_generics = info
            .map(|i| i.generics.clone())
            .unwrap_or_else(|| d.generics.iter().map(|(g, _)| g.clone()).collect());
        let kind_is_cell = info
            .map(|i| i.kind == TypeKind::Cell)
            .unwrap_or(false);
        if let Some(m) = &d.make {
            let param_tys = info
                .and_then(|i| i.make.clone())
                .unwrap_or_default();
            let param_bindings = m
                .params
                .iter()
                .enumerate()
                .map(|(i, p)| {
                    let id = resolution.declared_at(p.name_span, &p.name);
                    let ty = param_tys
                        .get(i)
                        .cloned()
                        .unwrap_or_else(|| Ty::Var("?".into()));
                    (id, ty)
                })
                .collect();
            out.push(BodySpec {
                key: format!("{}.make", d.name),
                body: &m.body,
                param_bindings,
                generics: type_generics.clone(),
                receiver_owned: true,
                receiver_kind: None,
                public: m.vis.is_public(),
                writes_receiver: false,
                atomic: false,
            });
        }
        for m in &d.methods {
            let param_tys = info
                .and_then(|i| i.methods.get(&m.name))
                .map(|ms| ms.params.clone())
                .unwrap_or_default();
            let param_bindings = m
                .params
                .iter()
                .enumerate()
                .map(|(i, p)| {
                    let id = resolution.declared_at(p.name_span, &p.name);
                    let ty = param_tys
                        .get(i)
                        .cloned()
                        .unwrap_or_else(|| Ty::Var("?".into()));
                    (id, ty)
                })
                .collect();
            out.push(BodySpec {
                key: format!("{}.{}", d.name, m.name),
                body: &m.body,
                param_bindings,
                generics: type_generics.clone(),
                receiver_owned: false,
                receiver_kind: Some(if kind_is_cell {
                    ReceiverKind::CellState
                } else {
                    ReceiverKind::ExternalEntity
                }),
                public: m.vis.is_public(),
                writes_receiver: m.writes,
                atomic: m.atomic,
            });
        }
    }
    let mut nested: Vec<&Function> = crate::nested_functions(program);
    for f in nested.drain(..) {
        let generics = crate::generics_around(program, f.name_span);
        let param_bindings = f
            .params
            .iter()
            .map(|p| {
                let ty =
                    resolve_in(&p.ty, enums, types, &generics, &[])
                        .unwrap_or_else(|| Ty::Var("?".into()));
                (resolution.declared_at(p.name_span, &p.name), ty)
            })
            .collect();
        out.push(BodySpec {
            key: format!(
                "{}@{}${}",
                f.name, f.name_span.file, f.name_span.start
            ),
            body: &f.body,
            param_bindings,
            generics,
            receiver_owned: false,
            receiver_kind: None,
            public: false,
            writes_receiver: false,
            atomic: false,
        });
    }
    out
}

fn tarjan_scc(
    targets_of: &HashMap<String, BTreeSet<String>>,
    bodies: &[BodySpec],
) -> Vec<Vec<String>> {
    #[derive(Clone, Copy)]
    struct Node {
        index: Option<usize>,
        low: usize,
        on_stack: bool,
    }
    let mut index_counter = 0usize;
    let mut nodes: HashMap<&str, Node> = HashMap::new();
    let mut stack: Vec<&str> = Vec::new();
    let mut out: Vec<Vec<String>> = Vec::new();

    for spec in bodies {
        let key = spec.key.as_str();
        if nodes.contains_key(key) {
            continue;
        }
        let mut frames: Vec<(&str, Vec<&str>, usize)> = vec![(
            key,
            targets_of
                .get(key)
                .map(|t| t.iter().map(String::as_str).collect())
                .unwrap_or_default(),
            0,
        )];
        nodes.insert(
            key,
            Node {
                index: Some(index_counter),
                low: index_counter,
                on_stack: true,
            },
        );
        index_counter += 1;
        stack.push(key);

        while let Some(frame_node) = frames.last().map(|(n, _, _)| *n) {
            let mut advanced = false;
            loop {
                let next_opt = {
                    let (_, list, pos) = frames.last_mut().unwrap();
                    if *pos < list.len() {
                        let item = list[*pos];
                        *pos += 1;
                        Some(item)
                    } else {
                        None
                    }
                };
                let Some(next) = next_opt else {
                    break;
                };
                let seen = nodes.contains_key(next);
                if !seen {
                    nodes.insert(
                        next,
                        Node {
                            index: Some(index_counter),
                            low: index_counter,
                            on_stack: true,
                        },
                    );
                    index_counter += 1;
                    stack.push(next);
                    let next_targets = targets_of
                        .get(next)
                        .map(|t| t.iter().map(String::as_str).collect())
                        .unwrap_or_default();
                    frames.push((next, next_targets, 0));
                    advanced = true;
                    break;
                }
                let (next_index, next_on_stack) = {
                    let n = nodes.get(next).unwrap();
                    (n.index.unwrap(), n.on_stack)
                };
                if next_on_stack {
                    let low = nodes.get_mut(frame_node).unwrap();
                    low.low = low.low.min(next_index);
                }
            }
            if advanced {
                continue;
            }
            let (node, _, _) = frames.pop().unwrap();
            if let Some(parent) = frames.last() {
                let node_low = nodes.get(node).unwrap().low;
                let parent_low = nodes.get_mut(parent.0).unwrap();
                parent_low.low = parent_low.low.min(node_low);
            }
            if nodes
                .get(node)
                .unwrap()
                .low
                == nodes.get(node).unwrap().index.unwrap()
            {
                let mut component = Vec::new();
                while let Some(top) = stack.pop() {
                    nodes.get_mut(top).unwrap().on_stack = false;
                    component.push(top.to_string());
                    if top == node {
                        break;
                    }
                }
                out.push(component);
            }
        }
    }
    out
}

fn collect_receivers(
    program: &Program,
    bodies: &[BodySpec],
    cost: &cost::Cost,
) -> HashMap<(u32, u32, u32), Ty> {
    let mut receivers = HashMap::new();
    for b in bodies {
        record_receivers_in_block(b.body, cost, &mut receivers);
    }
    record_default_receivers(program, cost, &mut receivers);
    receivers
}

fn receivers_in_block(
    program: &Program,
    block: &Block,
    cost: &cost::Cost,
) -> HashMap<(u32, u32, u32), Ty> {
    let mut receivers = HashMap::new();
    record_receivers_in_block(block, cost, &mut receivers);
    record_default_receivers(program, cost, &mut receivers);
    receivers
}

fn receivers_in_expr(
    program: &Program,
    expr: &Expr,
    cost: &cost::Cost,
) -> HashMap<(u32, u32, u32), Ty> {
    let mut receivers = HashMap::new();
    record_receivers_in_expr(expr, cost, &mut receivers);
    record_default_receivers(program, cost, &mut receivers);
    receivers
}

fn record_default_receivers(
    program: &Program,
    cost: &cost::Cost,
    receivers: &mut HashMap<(u32, u32, u32), Ty>,
) {
    for d in &program.types {
        for f in &d.fields {
            if let Some(def) = &f.default {
                record_receivers_in_expr(def, cost, receivers);
            }
        }
    }
}

fn record_receivers_in_block(
    block: &Block,
    cost: &cost::Cost,
    receivers: &mut HashMap<(u32, u32, u32), Ty>,
) {
    first_where(&block.statements, &mut |e| {
        if let ExprKind::MethodCall { base, .. } = &e.kind {
            receivers.insert(
                (e.span.file, e.span.start, e.span.end),
                cost.ty(base),
            );
        }
        None
    });
}

fn record_receivers_in_expr(
    expr: &Expr,
    cost: &cost::Cost,
    receivers: &mut HashMap<(u32, u32, u32), Ty>,
) {
    crate::expr_where(expr, &mut |e| {
        if let ExprKind::MethodCall { base, .. } = &e.kind {
            receivers.insert(
                (e.span.file, e.span.start, e.span.end),
                cost.ty(base),
            );
        }
        None
    });
}

fn generics_of_body(program: &Program, key: &str) -> Vec<String> {
    if let Some(f) = program.functions.iter().find(|f| f.name == key) {
        return crate::type_names(&f.generics);
    }
    if let Some((type_name, _)) = key.split_once('.')
        && let Some(d) = program.types.iter().find(|d| d.name == type_name)
    {
        return d.generics.iter().map(|(g, _)| g.clone()).collect();
    }
    Vec::new()
}

use lang_tree::StrPart;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn conservative_unknown_external_is_fail_closed() {
        let own = Origin::Owned(BindingId(0));
        let ent = Origin::BorrowedReceiver(ReceiverKind::ExternalEntity);
        let cell = Origin::BorrowedReceiver(ReceiverKind::CellState);
        let unk = Origin::UnknownExternal;
        assert!(!own.is_external());
        assert!(ent.is_external());
        assert!(cell.is_external());
        assert!(unk.is_external());
        assert_eq!(ent.as_demand(), Some(Demand::Receiver));
        assert_eq!(cell.as_demand(), Some(Demand::Receiver));
        assert_eq!(unk.as_demand(), Some(Demand::Unknown));

        let program = Program {
            functions: Vec::new(),
            enums: Vec::new(),
            types: Vec::new(),
            uses: Vec::new(),
            imported_files: Vec::new(),
            tests: Vec::new(),
            consts: Vec::new(),
        };
        let cost = cost::Cost::with_types(&program, HashMap::new());
        let resolution = Resolution::default();
        let functions = HashMap::new();
        let enums = HashMap::new();
        let types = HashMap::new();
        let receivers = HashMap::new();
        let summaries = HashMap::new();
        let substs = HashMap::new();
        let ctx = Context {
            program: &program,
            cost: &cost,
            resolution: &resolution,
            functions: &functions,
            enums: &enums,
            types: &types,
            receivers: &receivers,
            interfaces: &HashMap::new(),
            substs: &substs,
        };
        let mut walker = BodyWalker::new(
            &ctx,
            &[],
            &summaries,
            HashMap::new(),
            None,
            false,
            None,
        );
        assert_eq!(
            walker.origins_of_binding(BindingId(999)),
            BTreeSet::from([Origin::UnknownExternal])
        );
        let empty = BTreeSet::new();
        walker.join_inherited(BindingId(42), true, &empty);
        assert_eq!(
            walker.origins_of_binding(BindingId(42)),
            BTreeSet::from([Origin::UnknownExternal])
        );
        walker.join_inherited(BindingId(43), false, &empty);
        assert_eq!(
            walker.origins_of_binding(BindingId(43)),
            BTreeSet::from([Origin::Owned(BindingId(43))])
        );
    }
}
