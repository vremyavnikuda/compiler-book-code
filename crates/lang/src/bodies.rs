use std::collections::{HashMap, HashSet};

use lang_check::{CheckArtifact, Layout, Ty, copy_name};
use lang_codegen::{
    Body, CellMessage, ConstLit, EnvField, FileText, Held, Kind, Refusal,
    Signature, Ungenerated,
};
use lang_diagnostics::{SourceFile, Span};
use lang_tree::{Capture, Program};

fn cell_method<'a>(
    program: &'a Program,
    cell: &str,
    method: &str,
) -> Option<&'a lang_tree::Method> {
    program.types.iter()
        .find(|decl| decl.name == cell && decl.kind == lang_tree::TypeKind::Cell)?
        .methods.iter().find(|m| m.name == method)
}

pub struct Ready {
    pub signature: Signature,
    pub graph: lang_graph::Graph,
    pub places: HashMap<u32, Kind>,
    pub names: HashMap<u32, Kind>,
    pub params: Vec<u32>,
    pub freeing: Vec<lang_graph::Freed>,
    pub injected: HashMap<u32, Kind>,
    pub stepped: HashMap<(u32, u32), (lang_graph::Layer, Kind)>,
    pub held: HashMap<u32, Held>,
    pub held_places: HashMap<u32, Held>,
    pub behind: HashMap<u32, Held>,
    pub pointee_kinds: HashMap<u32, Kind>,
    pub function_places: HashMap<u32, Signature>,
    pub handle_shapes: HashMap<u32, u32>,
    pub cell_states: HashMap<u32, u32>,
    pub cell_messages: HashMap<u32, CellMessage>,
    pub atomic_state: Option<(u32, bool)>,
    pub const_places: HashMap<u32, ConstLit>,
    pub defaults: HashMap<u32, Vec<(u32, ConstLit)>>,
    pub routine_kind: &'static str,
    pub receiver_id: Option<u32>,
    pub map_types: HashMap<u32, (Kind, Kind)>,
    pub list_types: HashMap<u32, Kind>,
    pub arena_costs: HashMap<u32, u64>,
    pub given: HashSet<u32>,
    pub forms: HashMap<u32, lang_codegen::Form>,
    pub env: Vec<EnvField>,
}

pub fn module_with_bodies(
    unit: &str,
    program: &Program,
    checked: &CheckArtifact,
    files: &[SourceFile],
) -> Result<String, Ungenerated> {
    let (signatures, ready, skipped, shapes) =
        assembled(program, checked);
    let bodies = borrowed(&ready, &shapes);
    let texts = file_texts(files);
    let sites = planned(checked);
    lang_codegen::module(
        unit,
        &signatures,
        &bodies,
        &texts,
        &sites,
        &shapes,
    )
    .map_err(|why| explained(why, &skipped))
}

#[derive(Debug, Clone)]
pub struct Skipped {
    pub why: String,
    pub at: Option<(u32, u32, u32)>,
    pub kind: Refusal,
}

pub(crate) fn explained(
    why: Ungenerated,
    skipped: &HashMap<String, Skipped>,
) -> Ungenerated {
    if why.kind != Refusal::NoBody {
        return why;
    }
    match skipped.get(&why.name) {
        Some(said) => Ungenerated {
            name: why.name,
            why: said.why.clone(),
            kind: said.kind,
            at: said.at,
        },
        None => why,
    }
}

pub(crate) fn planned(
    checked: &CheckArtifact,
) -> Vec<lang_codegen::Planned> {
    checked
        .sites
        .entries()
        .iter()
        .map(|site| lang_codegen::Planned {
            at: site.at,
            reason: site.reason,
            said: site.said.clone(),
        })
        .collect()
}

pub(crate) fn file_texts(files: &[SourceFile]) -> Vec<FileText<'_>> {
    files
        .iter()
        .map(|f| FileText {
            id: f.id,
            name: &f.name,
            source: &f.src,
        })
        .collect()
}

pub(crate) fn assembled(
    program: &Program,
    checked: &CheckArtifact,
) -> (
    Vec<Signature>,
    Vec<Ready>,
    HashMap<String, Skipped>,
    Vec<lang_codegen::Shape>,
) {
    let resolution = &checked.resolution;
    let typed = &checked.types;
    let layout = Layout::new(program);
    let held = lang_check::held_places(program, typed);
    let mut ctx =
        crate::codegen::ShapesContext::new(&layout, program);
    let plain = program.types.iter().filter(|d| d.generics.is_empty());
    for decl in plain {
        let ty = Ty::Data(decl.name.clone(), Vec::new());
        ctx.kind_of(&ty);
    }
    for decl in &program.enums {
        let ty = Ty::Enum(decl.name.clone());
        ctx.kind_of(&ty);
    }
    let mut signatures: Vec<Signature> =
        lang_check::signatures(program)
            .into_iter()
            .map(|(name, params, result)| Signature {
                name,
                params: params
                    .iter()
                    .map(|ty| ctx.kind_of(ty))
                    .collect(),
                result: match &result {
                    Some(ty) => ctx.kind_of(ty),
                    None => Kind::Unit,
                },
            })
            .collect();
    for t in program.types.iter().filter(|t| t.generics.is_empty()) {
        if let Some((params, res)) =
            layout.constructor_types(&t.name)
        {
            signatures.push(Signature {
                name: t.name.clone(),
                params: params
                    .iter()
                    .map(|ty| ctx.kind_of(ty))
                    .collect(),
                result: ctx.kind_of(&res),
            });
        }
        for m in &t.methods {
            if let Some((params, res)) =
                layout.method_types(&t.name, &m.name)
            {
                signatures.push(Signature {
                    name: format!("{}.{}", t.name, m.name),
                    params: params
                        .iter()
                        .map(|ty| ctx.kind_of(ty))
                        .collect(),
                    result: match &res {
                        Some(ty) => ctx.kind_of(ty),
                        None => Kind::Unit,
                    },
                });
            }
        }
    }
    let const_eval = lang_interp::prepare_consts(
        program,
        checked,
        lang_interp::CONST_BUDGET,
    )
    .ok();
    let mut constants = HashMap::new();
    if let Some(cv) = &const_eval {
        for (name, val, _) in cv.entries() {
            let ty = program
                .consts
                .iter()
                .find(|c| &c.name == name)
                .and_then(|c| {
                    let key = (
                        c.value.span.file,
                        c.value.span.start,
                        c.value.span.end,
                    );
                    checked
                        .injections
                        .get(&key)
                        .or_else(|| checked.types.get(&key))
                });
            if let Some(lit) = freeze_to_lit(val, ty, &mut ctx) {
                constants.insert(name.clone(), lit);
            }
        }
    }
    let computed = computed_defaults(program, &layout, false);
    for (name, ty, _) in &computed {
        signatures.push(Signature {
            name: name.clone(),
            params: Vec::new(),
            result: ctx.kind_of(ty),
        });
    }
    let shared = computed_defaults(program, &layout, true);
    let mut ready = Vec::new();
    let mut skipped = HashMap::new();
    let mut routines = crate::routines(program);
    for (name, _, body) in computed.iter().chain(&shared) {
        routines.push(crate::Routine {
            kind: "default",
            name: name.clone(),
            params: &[],
            param_tys: None,
            binding: None,
            body,
        });
    }
    let mut queue = Vec::new();
    let none = HashMap::new();
    for r in &routines {
        if r.kind == "test" || r.kind == "scenario" {
            continue;
        }
        let Some(signature) =
            signatures.iter().find(|s| s.name == r.name).cloned()
        else {
            continue;
        };
        let params =
            crate::owning_params_of(program, r.params, resolution);
        let mut each = Each {
            checked,
            bound: &none,
            held: &held,
            ctx: &mut ctx,
            program,
            constants: &constants,
            queue: &mut queue,
            signatures: &mut signatures,
        };
        match built(r, signature, params, &[], &mut each) {
            Ok(mut bodies) => ready.append(&mut bodies),
            Err(why) => {
                skipped.insert(r.name.clone(), why);
            }
        }
    }
    let generic = lang_check::generic_signatures(program);
    let mut copies: HashSet<String> = HashSet::new();
    while let Some((name, got)) = queue.pop() {
        let copy = copy_name(&name, &got);
        if copies.contains(&copy) || copies.len() >= COPIES {
            continue;
        }
        copies.insert(copy.clone());
        let bound: HashMap<String, Ty> = got.into_iter().collect();
        let declared = generic
            .iter()
            .find(|g| g.0 == name)
            .map(|(_, _, p, r)| (p.clone(), r.clone()))
            .or_else(|| type_copy_types(&layout, &name))
            .or_else(|| {
                let (_, ty, _) = shared.iter().find(|d| d.0 == name)?;
                Some((Vec::new(), Some(ty.clone())))
            });
        let r = routines.iter().find(|r| {
            r.name == name && r.kind != "test" && r.kind != "scenario"
        });
        let (Some((tys, result)), Some(r)) = (declared, r) else {
            continue;
        };
        let put = |t: &Ty| lang_check::substituted(t, &bound);
        let tys: Vec<Ty> = tys.iter().map(put).collect();
        let signature = Signature {
            name: copy.clone(),
            params: tys.iter().map(|t| ctx.kind_of(t)).collect(),
            result: match &result {
                Some(t) => ctx.kind_of(&put(t)),
                None => Kind::Unit,
            },
        };
        signatures.push(signature.clone());
        let checked = copy_checked(checked, &bound);
        let held = lang_check::held_places(program, &checked.types);
        let skip = usize::from(r.kind == "method");
        let params = r
            .params
            .iter()
            .zip(tys.iter().skip(skip))
            .filter(|(_, t)| lang_check::owns_memory(program, t))
            .filter_map(|(p, _)| {
                checked.resolution.declared_at(p.name_span, &p.name)
            })
            .collect();
        let mut each = Each {
            checked: &checked,
            bound: &bound,
            held: &held,
            ctx: &mut ctx,
            program,
            constants: &constants,
            queue: &mut queue,
            signatures: &mut signatures,
        };
        match built(r, signature, params, &[], &mut each) {
            Ok(mut bodies) => ready.append(&mut bodies),
            Err(why) => {
                skipped.insert(copy, why);
            }
        }
    }
    (signatures, ready, skipped, ctx.finish())
}

const COPIES: usize = 256;

struct Each<'a, 'p> {
    checked: &'a CheckArtifact,
    bound: &'a HashMap<String, Ty>,
    held: &'a HashSet<(u32, u32, u32)>,
    ctx: &'a mut crate::codegen::ShapesContext<'p>,
    program: &'a Program,
    constants: &'a HashMap<String, ConstLit>,
    queue: &'a mut Vec<(String, Vec<(String, Ty)>)>,
    signatures: &'a mut Vec<Signature>,
}

fn built(
    r: &crate::Routine<'_>,
    signature: Signature,
    params: Vec<lang_tree::BindingId>,
    captures: &[Capture],
    each: &mut Each<'_, '_>,
) -> Result<Vec<Ready>, Skipped> {
    let mut env: Vec<EnvField> = Vec::new();
    let mut env_tys: Vec<(u32, Ty)> = Vec::new();
    for c in captures {
        let key = (c.span.file, c.span.start, c.span.end);
        let Some(ty) = each.checked.types.get(&key).cloned() else {
            return Err(Skipped {
                why: format!("the captured name `{}` has no \
                              type", c.name),
                at: Some(key),
                kind: Refusal::Internal,
            });
        };
        let binding = each
            .checked
            .resolution
            .declared_at(c.name_span, &c.name)
            .ok_or_else(|| Skipped {
                why: format!("the captured name `{}` is not \
                              bound", c.name),
                at: Some((c.name_span.file, c.name_span.start, c.name_span.end)),
                kind: Refusal::Internal,
            })?;
        let ty = lang_check::substituted(&ty, each.bound);
        let kind = each.ctx.kind_of(&ty);
        env.push(EnvField {
            binding: binding.0,
            kind,
        });
        env_tys.push((binding.0, ty));
    }
    let resolution = &each.checked.resolution;
    let held = each.held;
    let mut_ref = |span: Span| {
        let key = (span.file, span.start, span.end);
        matches!(each.checked.types.get(&key), Some(Ty::MutRef(_)))
    };
    let lowered = lang_graph::lower_body_lifted(
        r.kind,
        &signature.name,
        r.body,
        resolution,
        &mut_ref,
        r.binding,
    );
    let (mut graph, nested) = match lowered {
        Ok(pair) => pair,
        Err(lang_graph::Untranslated(at)) => {
            return Err(Skipped {
                why: "this form is not translated for machine code \
                      yet"
                .to_string(),
                at: Some((at.file, at.start, at.end)),
                kind: Refusal::Form,
            });
        }
    };
    copies_called(
        &mut graph,
        &each.checked.instances,
        each.bound,
        each.queue,
    );
    let reach = lang_graph::reachable(&graph);
    let mut looking =
        crate::looking_names(&graph, held, &params, resolution);
    looking.extend(crate::ref_bindings(&graph, &each.checked.types));
    let owning = crate::owning_names(&graph, held, &params, &looking);
    let given = crate::given_reads(&graph, held, &looking);
    let freeing = lang_graph::freeing_all(
        &graph, &reach, &owning, &looking, &given,
    );
    let mut given = given_places(&graph, &given);
    given.extend(crate::given_parts(&graph, held, &looking));
    let one = prepared(
        r,
        signature,
        graph,
        each.checked,
        each.ctx,
        freeing,
        given,
        each.program,
        each.constants,
        each.bound,
        each.queue,
        &env,
        &env_tys,
    )?;
    let mut out = vec![one];
    for (name, f, captures) in nested {
        let key = (f.name_span.file, f.name_span.start, f.name_span.end);
        let Some((tys, result)) = each.checked.nested.get(&key).cloned()
        else {
            return Err(Skipped {
                why: format!(
                    "the nested function `{}` has no types",
                    f.name
                ),
                at: Some(key),
                kind: Refusal::Internal,
            });
        };
        let tys: Vec<Ty> = tys
            .iter()
            .map(|t| lang_check::substituted(t, each.bound))
            .collect();
        let result = result
            .as_ref()
            .map(|t| lang_check::substituted(t, each.bound));
        let mut lifted = Signature {
            name: name.clone(),
            params: tys.iter().map(|t| each.ctx.kind_of(t)).collect(),
            result: result
                .as_ref()
                .map_or(Kind::Unit, |t| each.ctx.kind_of(t)),
        };
        if !captures.is_empty() {
            lifted.params.insert(0, Kind::Handle);
        }
        each.signatures.push(lifted.clone());
        let binding = resolution.declared_at(f.name_span, &f.name);
        let owning = f
            .params
            .iter()
            .zip(tys.iter())
            .filter(|(_, t)| lang_check::owns_memory(each.program, t))
            .filter_map(|(p, _)| {
                resolution.declared_at(p.name_span, &p.name)
            })
            .collect();
        let routine = crate::Routine {
            kind: "function",
            name,
            params: &f.params,
            param_tys: Some(&tys),
            binding,
            body: &f.body,
        };
        out.extend(built(&routine, lifted, owning, &captures, each)?);
    }
    Ok(out)
}

fn condition_bound(
    chain: &[Span],
    instances: &lang_check::Instances,
    outer: &HashMap<String, Ty>,
) -> HashMap<String, Ty> {
    let mut cur = outer.clone();
    for site in chain {
        let key = (site.file, site.start, site.end);
        let Some((_, got)) = instances.get(&key) else {
            continue;
        };
        cur = got
            .iter()
            .map(|(g, ty)| {
                (g.clone(), lang_check::substituted(ty, &cur))
            })
            .collect();
    }
    cur
}

fn copies_called(
    graph: &mut lang_graph::Graph,
    instances: &lang_check::Instances,
    bound: &HashMap<String, Ty>,
    queue: &mut Vec<(String, Vec<(String, Ty)>)>,
) {
    for (b_idx, block) in graph.blocks.iter_mut().enumerate() {
        for (i_idx, instr) in block.instrs.iter_mut().enumerate() {
            let lang_graph::Instr::Set { op, span, .. } = instr else {
                continue;
            };
            let at = (span.file, span.start, span.end);
            let Some((name, got)) = instances.get(&at) else {
                continue;
            };
            let local = graph
                .condition_calls
                .get(&(b_idx as u32, i_idx))
                .map(|chain| condition_bound(chain, instances, bound));
            let active = local.as_ref().unwrap_or(bound);
            let got: Vec<(String, Ty)> = got
                .iter()
                .map(|(g, ty)| {
                    (g.clone(), lang_check::substituted(ty, active))
                })
                .collect();
            if let lang_graph::Op::Call { callee, .. } = op {
                *callee = copy_name(name, &got);
            }
            queue.push((name.clone(), got));
        }
    }
}

fn type_copy_types(
    layout: &Layout,
    name: &str,
) -> Option<(Vec<Ty>, Option<Ty>)> {
    match name.split_once('.') {
        None => layout
            .constructor_types(name)
            .map(|(p, res)| (p, Some(res))),
        Some((owner, method)) => layout.method_types(owner, method),
    }
}

fn copy_checked(
    checked: &CheckArtifact,
    bound: &HashMap<String, Ty>,
) -> CheckArtifact {
    let mut copy = checked.clone();
    for ty in copy
        .types
        .values_mut()
        .chain(copy.injections.values_mut())
    {
        *ty = lang_check::substituted(ty, bound);
    }
    for (params, result) in copy.nested.values_mut() {
        for ty in params.iter_mut() {
            *ty = lang_check::substituted(ty, bound);
        }
        if let Some(ty) = result {
            *ty = lang_check::substituted(ty, bound);
        }
    }
    copy
}

fn copy_types(
    program: &Program,
    name: &str,
    bound: &HashMap<String, Ty>,
) -> Option<(Vec<Ty>, Option<Ty>)> {
    let put = |t: &Ty| lang_check::substituted(t, bound);
    lang_check::generic_signatures(program)
        .into_iter()
        .find(|(n, _, _, _)| n == name)
        .map(|(_, _, p, res)| {
            (p.iter().map(put).collect(), res.as_ref().map(put))
        })
}

pub(crate) fn borrowed<'a>(
    ready: &'a [Ready],
    shapes: &'a [lang_codegen::Shape],
) -> Vec<Body<'a>> {
    ready
        .iter()
        .map(|r| Body {
            signature: &r.signature,
            graph: &r.graph,
            places: &r.places,
            names: &r.names,
            params: &r.params,
            freeing: &r.freeing,
            injected: &r.injected,
            stepped: &r.stepped,
            held: &r.held,
            held_places: &r.held_places,
            behind: &r.behind,
            pointee_kinds: &r.pointee_kinds,
            function_places: &r.function_places,
            shapes,
            handle_shapes: &r.handle_shapes,
            cell_states: &r.cell_states,
            cell_messages: &r.cell_messages,
            atomic_state: r.atomic_state,
            const_places: &r.const_places,
            defaults: &r.defaults,
            routine_kind: r.routine_kind,
            receiver_id: r.receiver_id,
            map_types: &r.map_types,
            list_types: &r.list_types,
            arena_costs: &r.arena_costs,
            given: &r.given,
            forms: &r.forms,
            env: if r.env.is_empty() {
                None
            } else {
                Some(&r.env)
            },
        })
        .collect()
}

fn prepared(
    r: &crate::Routine<'_>,
    signature: Signature,
    graph: lang_graph::Graph,
    checked: &CheckArtifact,
    ctx: &mut crate::codegen::ShapesContext,
    freeing: Vec<lang_graph::Freed>,
    given: HashSet<u32>,
    program: &Program,
    constants: &HashMap<String, ConstLit>,
    bound: &HashMap<String, Ty>,
    queue: &mut Vec<(String, Vec<(String, Ty)>)>,
    env: &[EnvField],
    env_tys: &[(u32, Ty)],
) -> Result<Ready, Skipped> {
    let layout = ctx.layout;
    let resolution = &checked.resolution;
    let typed = &checked.types;
    let lost = |at: Span| Skipped {
        why: "the generator lost the type of this expression".into(),
        at: Some((at.file, at.start, at.end)),
        kind: Refusal::Internal,
    };
    let mut places = HashMap::new();
    let mut injected = HashMap::new();
    let mut made_at = HashMap::new();
    let mut names = HashMap::new();
    let mut held = HashMap::new();
    let mut held_places = HashMap::new();
    let mut behind: HashMap<u32, Held> = HashMap::new();
    let mut behind_names: HashMap<u32, Held> = HashMap::new();
    let mut pointee_kinds: HashMap<u32, Kind> = HashMap::new();
    let mut function_places = HashMap::new();
    let mut pointee_names: HashMap<u32, Kind> = HashMap::new();
    let mut handle_shapes: HashMap<u32, u32> = HashMap::new();
    let mut handle_names: HashMap<u32, u32> = HashMap::new();
    let mut cell_states: HashMap<u32, u32> = HashMap::new();
    let mut cell_names: HashMap<u32, u32> = HashMap::new();
    let mut cell_messages = HashMap::new();
    let mut const_places: HashMap<u32, ConstLit> = HashMap::new();
    let mut defaults: HashMap<u32, Vec<(u32, ConstLit)>> =
        HashMap::new();
    let mut map_types: HashMap<u32, (Kind, Kind)> = HashMap::new();
    let mut list_types: HashMap<u32, Kind> = HashMap::new();
    let mut arena_costs: HashMap<u32, u64> = HashMap::new();
    let mut forms: HashMap<u32, lang_codegen::Form> = HashMap::new();
    let mut form_names: HashMap<u32, lang_codegen::Form> =
        HashMap::new();
    let mut stray_empty: HashSet<u32> = HashSet::new();
    let mut counters: HashSet<u32> = HashSet::new();
    let mut map_names: HashMap<u32, (Kind, Kind)> = HashMap::new();
    let mut list_names: HashMap<u32, Kind> = HashMap::new();
    let receiver_id = receiver_of(program, r, resolution);
    let all_sigs = lang_check::signatures(program);
    let (param_tys, _): (Vec<Ty>, Option<Ty>) =
        if let Some(tys) = r.param_tys {
            (tys.to_vec(), None)
        } else {
            match r.kind {
                "constructor" => layout
                    .constructor_types(&r.name)
                    .map(|(p, res)| (p, Some(res)))
                    .unwrap_or_default(),
                "method" => {
                    let (t_name, m_name) = r
                        .name
                        .split_once('.')
                        .unwrap_or((&r.name, ""));
                    layout
                        .method_types(t_name, m_name)
                        .unwrap_or_default()
                }
                _ => all_sigs
                    .iter()
                    .find(|(n, _, _)| n == &r.name)
                    .map(|(_, p, res)| (p.clone(), res.clone()))
                    .or_else(|| copy_types(program, &r.name, bound))
                    .unwrap_or_default(),
            }
        };
    let param_tys: Vec<Ty> = param_tys
        .iter()
        .map(|t| lang_check::substituted(t, bound))
        .collect();
    let mut params = Vec::new();
    let env_offset = usize::from(!env.is_empty());
    if r.kind == "method" {
        if let Some(rec_id) = receiver_id {
            params.push(rec_id);
            let kind = *signature
                .params
                .get(env_offset)
                .ok_or_else(|| lost(r.body.span))?;
            names.insert(rec_id, kind);
            let rec_ty = param_tys.first();
            let rec_h = rec_ty
                .map(|ty| ctx.held_of(ty))
                .unwrap_or(Held::Flat);
            held.insert(rec_id, rec_h);
            if let Some(pos) = rec_ty.and_then(|t| shape_for(ctx, t)) {
                handle_names.insert(rec_id, pos);
            }
            if let Some(ty) = rec_ty {
                let unref = match ty {
                    Ty::Ref(inner) | Ty::MutRef(inner) => {
                        inner.as_ref()
                    }
                    other => other,
                };
                if let Ty::Map(k, v) = unref {
                    let k_k = ctx.kind_of(k);
                    let v_k = ctx.kind_of(v);
                    map_names.insert(rec_id, (k_k, v_k));
                }
                if let Some(item) = element_of(unref) {
                    list_names.insert(rec_id, ctx.kind_of(item));
                }
                form_names.insert(rec_id, ctx.form_of(ty));
            }
        }
    }
    let p_offset = if r.kind == "method" { 1 } else { 0 };
    for (i, p) in r.params.iter().enumerate() {
        let id = resolution
            .declared_at(p.name_span, &p.name)
            .ok_or_else(|| lost(p.name_span))?;
        params.push(id.0);
        let kind = *signature
            .params
            .get(env_offset + p_offset + i)
            .ok_or_else(|| lost(p.name_span))?;
        names.insert(id.0, kind);
        let p_ty = param_tys.get(p_offset + i);
        let p_held = p_ty
            .map(|ty| ctx.held_of(ty))
            .unwrap_or(Held::Flat);
        held.insert(id.0, p_held);
        if let Some(pos) = p_ty.and_then(|t| shape_for(ctx, t)) {
            handle_names.insert(id.0, pos);
        }
        if let Some(ty) = p_ty {
            if let Ty::Ptr(inner)
            | Ty::MutPtr(inner)
            | Ty::MutRef(inner) = ty
            {
                pointee_names.insert(id.0, ctx.kind_of(inner));
            }
            if let Ty::Ref(inner) | Ty::MutRef(inner)
            | Ty::Ptr(inner) | Ty::MutPtr(inner) = ty {
                behind_names.insert(id.0, ctx.held_of(inner));
            }
            let unref = match ty {
                Ty::Ref(inner)
                | Ty::MutRef(inner)
                | Ty::Ptr(inner)
                | Ty::MutPtr(inner) => inner.as_ref(),
                other => other,
            };
            if let Ty::Map(k, v) = unref {
                let k_k = ctx.kind_of(k);
                let v_k = ctx.kind_of(v);
                map_names.insert(id.0, (k_k, v_k));
            }
            if let Some(item) = element_of(unref) {
                list_names.insert(id.0, ctx.kind_of(item));
            }
            form_names.insert(id.0, ctx.form_of(ty));
        }
    }
    for (id, ty) in env_tys {
        let ty = lang_check::substituted(ty, bound);
        names.insert(*id, ctx.kind_of(&ty));
        held.insert(*id, ctx.held_of(&ty));
        if let Some(pos) = shape_for(ctx, &ty) {
            handle_names.insert(*id, pos);
        }
        let unref = match &ty {
            Ty::Ref(inner)
            | Ty::MutRef(inner)
            | Ty::Ptr(inner)
            | Ty::MutPtr(inner) => inner.as_ref(),
            other => other,
        };
        if let Ty::Map(k, v) = unref {
            let k_k = ctx.kind_of(k);
            let v_k = ctx.kind_of(v);
            map_names.insert(*id, (k_k, v_k));
        }
        if let Some(item) = element_of(unref) {
            list_names.insert(*id, ctx.kind_of(item));
        }
        form_names.insert(*id, ctx.form_of(&ty));
    }
    let mut cond_checked: HashMap<Vec<(u32, u32, u32)>, CheckArtifact> =
        HashMap::new();
    for (b_idx, block) in graph.blocks.iter().enumerate() {
        for (i_idx, instr) in block.instrs.iter().enumerate() {
            let checked: &CheckArtifact = match graph
                .condition_calls
                .get(&(b_idx as u32, i_idx))
            {
                Some(chain) => {
                    let key: Vec<(u32, u32, u32)> = chain
                        .iter()
                        .map(|s| (s.file, s.start, s.end))
                        .collect();
                    &*cond_checked.entry(key).or_insert_with(|| {
                        let cb = condition_bound(
                            chain,
                            &checked.instances,
                            bound,
                        );
                        copy_checked(checked, &cb)
                    })
                }
                None => checked,
            };
            let typed = &checked.types;
            match instr {
                lang_graph::Instr::Set { dest, op, span } => {
                    if let lang_graph::Op::BeforeRun { name } = op {
                        if let Some(lit) = constants.get(name) {
                            const_places.insert(dest.0, lit.clone());
                        }
                    }
                    let key = (span.file, span.start, span.end);
                    if let lang_graph::Op::Message { base, name, .. } = op {
                        let cell = cell_states.get(&base.0)
                            .map(|id| ctx.shapes[*id as usize].name.clone())
                            .ok_or_else(|| lost(*span))?;
                        let (params, _) = layout.method_types(&cell, name)
                            .ok_or_else(|| lost(*span))?;
                        cell_messages.insert(dest.0, CellMessage {
                            handler: format!("{cell}.{name}"),
                            params: params.iter().skip(1)
                                .map(|ty| (ctx.kind_of(ty), ctx.held_of(ty)))
                                .collect(),
                        });
                    }
                    if let Some(Ty::Fn(sig)) = typed.get(&key) {
                        let params: Vec<Kind> = sig
                            .params
                            .iter()
                            .map(|ty| {
                                ctx.kind_of(&lang_check::substituted(
                                    ty, bound,
                                ))
                            })
                            .collect();
                        function_places.insert(dest.0, Signature {
                            name: String::new(),
                            params,
                            result: sig.result.as_deref().map_or(
                                Kind::Unit,
                                |ty| {
                                    ctx.kind_of(
                                        &lang_check::substituted(ty, bound),
                                    )
                                },
                            ),
                        });
                    }
                    let inner_part = match op {
                        lang_graph::Op::More { .. }
                        | lang_graph::Op::Inside(_)
                        | lang_graph::Op::Present(_) => true,
                        lang_graph::Op::Load { name, binding } => {
                            name == "place" && graph.is_minted(*binding)
                        }
                        _ => false,
                    };
                    let target = checked
                        .injections
                        .get(&key)
                        .filter(|_| !inner_part);
                    if let Some(target) = target {
                        let inner = kind_at(typed, ctx, *span)
                            .ok_or_else(|| lost(*span))?;
                        let outer = ctx.kind_of(target);
                        if outer == Kind::Other {
                            return Err(not_generated(typed, *span));
                        }
                        injected.insert(dest.0, inner);
                        places.insert(dest.0, outer);
                        made_at.insert(dest.0, *span);
                        let said = built_defaults(
                            program, op, typed, ctx, queue, *span,
                        )?;
                        if !said.is_empty() {
                            defaults.insert(dest.0, said);
                        }
                        let h = ctx.held_of(target);
                        if h != Held::Flat {
                            held_places.insert(dest.0, h);
                        }
                        forms.insert(dest.0, ctx.form_of(target));
                        if let Some(own) = typed.get(&key) {
                            if inner == Kind::Handle {
                                if let Some(pos) = shape_for(ctx, own) {
                                    handle_shapes.insert(dest.0, pos);
                                }
                            }
                            if let Ty::Map(k, v) = own {
                                map_types.insert(
                                    dest.0,
                                    (ctx.kind_of(k), ctx.kind_of(v)),
                                );
                            }
                            if let Some(item) = element_of(own) {
                                list_types
                                    .insert(dest.0, ctx.kind_of(item));
                            }
                            if let Ty::Span(item) | Ty::MutSpan(item) =
                                own
                            {
                                if let lang_check::Size::Fixed(n) =
                                    layout.size_of(item)
                                {
                                    arena_costs
                                        .insert(dest.0, n.max(1));
                                }
                            }
                        }
                        continue;
                    }
                    let at_key = (span.file, span.start, span.end);
                    let held_ty = checked
                        .injections
                        .get(&at_key)
                        .or_else(|| typed.get(&at_key));
                    let kind = match op {
                        lang_graph::Op::BeforeRun { name } => {
                            kind_at(typed, ctx, *span)
                                .or_else(|| {
                                    program
                                        .consts
                                        .iter()
                                        .find(|c| &c.name == name)
                                        .and_then(|c| {
                                            checked
                                                .types
                                                .get(&(
                                                    c.value.span.file,
                                                    c.value.span.start,
                                                    c.value.span.end,
                                                ))
                                        })
                                        .map(|ty| ctx.kind_of(ty))
                                })
                                .ok_or_else(|| lost(*span))?
                        }
                        lang_graph::Op::Present(held)
                        | lang_graph::Op::Inside(held) => {
                            unwrapped(&places, op, *held).ok_or_else(
                                || not_generated(typed, *span),
                            )?
                        }
                        lang_graph::Op::Binary {
                            op:
                                lang_tree::BinOp::Eq
                                | lang_tree::BinOp::Ne
                                | lang_tree::BinOp::Lt
                                | lang_tree::BinOp::Le
                                | lang_tree::BinOp::Gt
                                | lang_tree::BinOp::Ge,
                            ..
                        } => Kind::Bool,
                        lang_graph::Op::Binary { left, right, .. }
                            if counters.contains(&left.0) =>
                        {
                            let step =
                                Kind::Int { bits: 64, signed: true };
                            places.insert(right.0, step);
                            step
                        }
                        lang_graph::Op::Is { .. } => Kind::Bool,
                        lang_graph::Op::Arena { .. } => Kind::Handle,
                        lang_graph::Op::More { .. } => Kind::Bool,
                        lang_graph::Op::MethodCall {
                            name, ..
                        } if name == "push" => Kind::Unit,
                        lang_graph::Op::Field { base, name } => {
                            if matches!(held_ty, Some(Ty::MutRef(_))) {
                                Kind::Handle
                            } else if let Some(Kind::Record(id)) =
                                places.get(&base.0)
                            {
                                let shape = &ctx.shapes[*id as usize];
                                let idx = shape
                                    .field_index(name)
                                    .ok_or_else(|| lost(*span))?;
                                match shape.boxed[idx] {
                                    true => kind_at(typed, ctx, *span)
                                        .ok_or_else(|| lost(*span))?,
                                    false => shape.fields[idx],
                                }
                            } else if places.get(&base.0)
                                == Some(&Kind::Handle)
                                && handle_shapes.contains_key(&base.0)
                            {
                                let sid = handle_shapes[&base.0];
                                let shape = &ctx.shapes[sid as usize];
                                match shape.field_index(name) {
                                    Some(idx) if shape.boxed[idx] => {
                                        kind_at(typed, ctx, *span)
                                            .ok_or_else(|| lost(*span))?
                                    }
                                    Some(idx) => shape.fields[idx],
                                    None => kind_at(typed, ctx, *span)
                                        .ok_or_else(|| lost(*span))?,
                                }
                            } else if let Some(Kind::Variant(id)) =
                                places.get(&base.0)
                            {
                                let shape = &ctx.shapes[*id as usize];
                                let (v, idx) = shape
                                    .variant_field(name)
                                    .ok_or_else(|| lost(*span))?;
                                match v.boxed[idx] {
                                    true => kind_at(typed, ctx, *span)
                                        .ok_or_else(|| lost(*span))?,
                                    false => v.fields[idx],
                                }
                            } else {
                                kind_at(typed, ctx, *span)
                                    .ok_or_else(|| lost(*span))?
                            }
                        }
                        lang_graph::Op::Load { name, binding } => {
                            if name == "place" && graph.is_minted(*binding) {
                                counters.insert(dest.0);
                                Kind::Int { bits: 64, signed: true }
                            } else {
                                kind_at(typed, ctx, *span)
                                    .filter(|k| *k != Kind::Other)
                                    .or_else(|| {
                                        names.get(&binding.0).copied()
                                    })
                                    .ok_or_else(|| lost(*span))?
                            }
                        }
                        lang_graph::Op::Const(text)
                            if text
                                .replace('_', "")
                                .parse::<i64>()
                                .is_ok()
                                && !matches!(
                                    kind_at(typed, ctx, *span),
                                    Some(
                                        Kind::Int { .. }
                                            | Kind::Float { .. }
                                            | Kind::Decimal
                                    )
                                ) =>
                        {
                            Kind::Int { bits: 64, signed: true }
                        }
                        lang_graph::Op::Const(text)
                            if text.starts_with('"')
                                && kind_at(typed, ctx, *span)
                                    .is_none() =>
                        {
                            Kind::Text
                        }
                        lang_graph::Op::Const(text)
                            if text == "empty"
                                && !matches!(
                                    kind_at(typed, ctx, *span),
                                    Some(Kind::Maybe(_))
                                ) =>
                        {
                            stray_empty.insert(dest.0);
                            Kind::Unit
                        }
                        lang_graph::Op::Replace { base, .. } => places
                            .get(&base.0)
                            .copied()
                            .ok_or_else(|| lost(*span))?,
                        lang_graph::Op::WriteThrough { .. } => {
                            Kind::Unit
                        }
                        lang_graph::Op::Message {
                            letter: lang_graph::Letter::Post
                                | lang_graph::Letter::Emit,
                            ..
                        } => Kind::Unit,
                        _ => kind_at(typed, ctx, *span)
                            .ok_or_else(|| lost(*span))?,
                    };
                    if kind == Kind::Other {
                        return Err(not_generated(typed, *span));
                    }
                    places.insert(dest.0, kind);
                    made_at.insert(dest.0, *span);
                    if let Some(ty) = held_ty {
                        if let Ty::Ref(inner)
                        | Ty::MutRef(inner)
                        | Ty::Ptr(inner)
                        | Ty::MutPtr(inner) = ty
                        {
                            behind.insert(dest.0, ctx.held_of(inner));
                        }
                        if let Ty::Ptr(inner) | Ty::MutPtr(inner)
                        | Ty::MutRef(inner) = ty {
                            pointee_kinds
                                .insert(dest.0, ctx.kind_of(inner));
                        }
                        let unref = match ty {
                            Ty::Ref(inner)
                            | Ty::MutRef(inner)
                            | Ty::Ptr(inner)
                            | Ty::MutPtr(inner) => inner.as_ref(),
                            other => other,
                        };
                        if let Ty::Map(k, v) = unref {
                            let k_k = ctx.kind_of(k);
                            let v_k = ctx.kind_of(v);
                            map_types.insert(dest.0, (k_k, v_k));
                        }
                        if let Some(item) = element_of(unref) {
                            list_types
                                .insert(dest.0, ctx.kind_of(item));
                        }
                        if let Ty::Span(item) | Ty::MutSpan(item) =
                            unref
                        {
                            if let lang_check::Size::Fixed(n) =
                                layout.size_of(item)
                            {
                                arena_costs.insert(dest.0, n.max(1));
                            }
                        }
                        if let Ty::Range(w) = unref {
                            let item = Kind::Int {
                                bits: w.bits,
                                signed: w.signed,
                            };
                            list_types.insert(dest.0, item);
                        }
                        forms.insert(dest.0, ctx.form_of(ty));
                        if let Some(pos) = cell_shape_of(ctx, ty) {
                            cell_states.insert(dest.0, pos);
                        }
                        let mut h = ctx.held_of(ty);
                        if let (
                            lang_graph::Op::Inside(_),
                            Held::Maybe(inner),
                        ) = (op, &h)
                        {
                            h = (**inner).clone();
                        }
                        if let Some(Kind::Maybe(_)) =
                            places.get(&dest.0)
                        {
                            if h != Held::Flat
                                && !matches!(h, Held::Maybe(_))
                            {
                                h = Held::Maybe(Box::new(h));
                            }
                        }
                        held_places.insert(dest.0, h);
                    }
                    let addressed =
                        places.get(&dest.0) == Some(&Kind::Handle);
                    if let Some(ty) = held_ty {
                        if entity_name(ty).is_some() || addressed {
                            if let Some(pos) = shape_for(ctx, ty) {
                                handle_shapes.insert(dest.0, pos);
                            }
                        }
                    }
                    if let lang_graph::Op::Load { binding, .. } = op {
                        if let Some(h) =
                            held.get(&binding.0).cloned()
                        {
                            held_places.insert(dest.0, h);
                        }
                        if let Some(&sid) = cell_names
                            .get(&binding.0)
                        {
                            cell_states.insert(dest.0, sid);
                        }
                        if let Some(h) =
                            behind_names.get(&binding.0).cloned()
                        {
                            behind.entry(dest.0).or_insert(h);
                        }
                        if let Some(&pk) =
                            pointee_names.get(&binding.0)
                        {
                            pointee_kinds.entry(dest.0).or_insert(pk);
                        }
                        if let Some(&sid) =
                            handle_names.get(&binding.0)
                        {
                            handle_shapes.insert(dest.0, sid);
                        }
                        if let Some(&pair) = map_names.get(&binding.0)
                        {
                            map_types.insert(dest.0, pair);
                        }
                        if let Some(&item) = list_names.get(&binding.0)
                        {
                            list_types.insert(dest.0, item);
                        }
                        if let Some(f) = form_names.get(&binding.0) {
                            forms.entry(dest.0).or_insert(f.clone());
                        }
                    }
                    if let lang_graph::Op::Inside(value) = op {
                        if let Some(&sid) = cell_states.get(&value.0) {
                            cell_states.insert(dest.0, sid);
                        }
                    }
                    if let lang_graph::Op::Replace { base, .. } = op {
                        if let Some(h) =
                            held_places.get(&base.0).cloned()
                        {
                            held_places.insert(dest.0, h);
                        }
                        if let Some(&sid) =
                            handle_shapes.get(&base.0)
                        {
                            handle_shapes.insert(dest.0, sid);
                        }
                        if let Some(&pair) = map_types.get(&base.0) {
                            map_types.insert(dest.0, pair);
                        }
                        if let Some(&item) = list_types.get(&base.0) {
                            list_types.insert(dest.0, item);
                        }
                    }
                    if let lang_graph::Op::Record { name, fields } = op
                    {
                        let said = built_defaults(
                            program, op, typed, ctx, queue, *span,
                        )?;
                        if !said.is_empty() {
                            defaults.insert(dest.0, said);
                        }
                        let built = typed
                            .get(&(span.file, span.start, span.end))
                            .filter(|t| entity_name(t) == Some(name))
                            .cloned()
                            .unwrap_or_else(|| {
                                Ty::Data(name.clone(), Vec::new())
                            });
                        let is_handle = layout.handle(&built);
                        let shape = shape_for(ctx, &built);
                        if let Some(pos) = shape {
                            handle_shapes.insert(dest.0, pos);
                        }
                        let mut field_held = Vec::new();
                        let mut any_non_flat = false;
                        for (_, r) in fields {
                            let h = held_places
                                .get(&r.0)
                                .cloned()
                                .unwrap_or(Held::Flat);
                            if h != Held::Flat {
                                any_non_flat = true;
                            }
                            field_held.push(h);
                        }
                        if held_places.contains_key(&dest.0) {
                        } else if is_handle {
                            let pos = shape.unwrap_or(0);
                            held_places.insert(
                                dest.0,
                                Held::Object(pos, field_held),
                            );
                        } else if any_non_flat {
                            if let Some(pos) = shape {
                                held_places.insert(
                                    dest.0,
                                    Held::Record(pos, field_held),
                                );
                            }
                        }
                    }
                    if let lang_graph::Op::Create { .. } = op {
                        let said = built_defaults(
                            program, op, typed, ctx, queue, *span,
                        )?;
                        if !said.is_empty() {
                            defaults.insert(dest.0, said);
                        }
                    }
                    if let lang_graph::Op::Field { base, name } = op {
                        if let Some(Kind::Record(id)) =
                            places.get(&base.0)
                        {
                            if let Some(shape) =
                                ctx.shapes.get(*id as usize)
                            {
                                if let Some(idx) = shape
                                    .field_index(name)
                                    .filter(|i| !shape.boxed[*i])
                                {
                                    if let Some(Held::Record(
                                        _,
                                        fields,
                                    )) = held_places.get(&base.0)
                                    {
                                        if let Some(h) =
                                            fields.get(idx)
                                        {
                                            held_places.insert(
                                                dest.0,
                                                h.clone(),
                                            );
                                        }
                                    }
                                }
                            }
                        } else if places.get(&base.0)
                            == Some(&Kind::Handle)
                        {
                            if let Some(&sid) =
                                handle_shapes.get(&base.0)
                            {
                                if let Some(shape) =
                                    ctx.shapes.get(sid as usize)
                                {
                                    if let Some(idx) = shape
                                        .field_index(name)
                                        .filter(|i| !shape.boxed[*i])
                                    {
                                        if let Some(Held::Object(
                                            _,
                                            fields,
                                        )) = held_places.get(&base.0)
                                        {
                                            if let Some(h) =
                                                fields.get(idx)
                                            {
                                                held_places.insert(
                                                    dest.0,
                                                    h.clone(),
                                                );
                                            }
                                        }
                                    }
                                }
                            }
                        }
                    }
                    if let lang_graph::Op::MethodCall {
                        base,
                        name,
                        ..
                    } = op
                    {
                        let handle = Some(&Kind::Handle);
                        let by_address = places.get(&base.0) == handle
                            && places.get(&dest.0) != handle;
                        if name == "copy" && !by_address {
                            if let Some(h) =
                                held_places.get(&base.0).cloned()
                            {
                                held_places.insert(dest.0, h);
                            }
                        }
                        if matches!(
                            name.as_str(),
                            "ref" | "mut_ref" | "copy"
                        ) {
                            if let Some(&pair) =
                                map_types.get(&base.0)
                            {
                                map_types.insert(dest.0, pair);
                            }
                            if let Some(&item) =
                                list_types.get(&base.0)
                            {
                                list_types.insert(dest.0, item);
                            }
                        }
                        if name == "len"
                            && places.get(&base.0) != Some(&Kind::Text)
                            && places.get(&base.0)
                                != Some(&Kind::Handle)
                        {
                            return Err(Skipped {
                                why: "method `len` on this type is \
                                     not generated yet"
                                    .into(),
                                at: Some((
                                    span.file,
                                    span.start,
                                    span.end,
                                )),
                                kind: Refusal::Form,
                            });
                        }
                        if name == "copy"
                            && places.get(&base.0) != Some(&Kind::Text)
                            && places.get(&base.0)
                                != Some(&Kind::Handle)
                            && !matches!(
                                places.get(&base.0),
                                Some(
                                    Kind::Record(_)
                                        | Kind::Variant(_)
                                        | Kind::Maybe(_)
                                        | Kind::Closure
                                )
                            )
                        {
                            return Err(Skipped {
                                why: "method `copy` on this type is \
                                     not generated yet"
                                    .into(),
                                at: Some((
                                    span.file,
                                    span.start,
                                    span.end,
                                )),
                                kind: Refusal::Form,
                            });
                        }
                        if name == "push"
                            && places.get(&base.0)
                                != Some(&Kind::Handle)
                        {
                            return Err(Skipped {
                                why: "method `push` on this type is \
                                     not generated yet"
                                    .into(),
                                at: Some((
                                    span.file,
                                    span.start,
                                    span.end,
                                )),
                                kind: Refusal::Form,
                            });
                        }
                    }
                }
                lang_graph::Instr::Store {
                    binding,
                    value,
                    name,
                    span,
                    ..
                } => {
                    let at_key = (span.file, span.start, span.end);
                    let minted_place =
                        name == "place" && graph.is_minted(*binding);
                    let kind = if minted_place {
                        Kind::Int { bits: 64, signed: true }
                    } else if let Some(ty) = typed.get(&at_key) {
                        ctx.kind_of(ty)
                    } else {
                        places
                            .get(&value.0)
                            .copied()
                            .or_else(|| kind_at(typed, ctx, *span))
                            .ok_or_else(|| lost(*span))?
                    };
                    if kind == Kind::Other {
                        let at = made_at.get(&value.0).unwrap_or(span);
                        return Err(not_generated(typed, *at));
                    }
                    if !names.contains_key(&binding.0) {
                        names.insert(binding.0, kind);
                    }
                    if stray_empty.contains(&value.0) {
                        if let Some(&k) = names.get(&binding.0) {
                            places.insert(value.0, k);
                        }
                    }
                    if !handle_names.contains_key(&binding.0) {
                        if let Some(&sid) = handle_shapes.get(&value.0)
                        {
                            handle_names.insert(binding.0, sid);
                        } else if let Some(ty) = typed.get(&at_key) {
                            if let Some(pos) = shape_for(ctx, ty) {
                                handle_names.insert(binding.0, pos);
                            }
                        }
                    }
                    if !cell_names.contains_key(&binding.0) {
                        if let Some(&sid) = cell_states.get(&value.0) {
                            cell_names.insert(binding.0, sid);
                        } else if let Some(pos) = typed
                            .get(&at_key)
                            .and_then(|ty| cell_shape_of(ctx, ty))
                        {
                            cell_names.insert(binding.0, pos);
                        }
                    }
                    if !map_names.contains_key(&binding.0) {
                        if let Some(&pair) = map_types.get(&value.0) {
                            map_names.insert(binding.0, pair);
                        } else if let Some(ty) = typed.get(&at_key) {
                            let unref = match ty {
                                Ty::Ref(inner) | Ty::MutRef(inner) => {
                                    inner.as_ref()
                                }
                                other => other,
                            };
                            if let Ty::Map(k, v) = unref {
                                let k_k = ctx.kind_of(k);
                                let v_k = ctx.kind_of(v);
                                map_names.insert(
                                    binding.0,
                                    (k_k, v_k),
                                );
                            }
                        }
                    }
                    if !list_names.contains_key(&binding.0) {
                        if let Some(&item) = list_types.get(&value.0) {
                            list_names.insert(binding.0, item);
                        }
                    }
                    if !pointee_names.contains_key(&binding.0) {
                        if let Some(&pk) = pointee_kinds.get(&value.0)
                        {
                            pointee_names.insert(binding.0, pk);
                        }
                    }
                    if !behind_names.contains_key(&binding.0) {
                        if let Some(h) = behind.get(&value.0).cloned()
                        {
                            behind_names.insert(binding.0, h);
                        }
                    }
                    if !form_names.contains_key(&binding.0) {
                        if let Some(f) = forms.get(&value.0) {
                            form_names.insert(binding.0, f.clone());
                        }
                    }
                    let mut h = if minted_place {
                        Held::Flat
                    } else if let Some(ty) = typed.get(&at_key) {
                        ctx.held_of(ty)
                    } else {
                        held_places
                            .get(&value.0)
                            .cloned()
                            .unwrap_or(Held::Flat)
                    };
                    match (kind, &h) {
                        (Kind::Maybe(_), Held::Text)
                        | (Kind::Maybe(_), Held::List(..)) => {
                            h = Held::Maybe(Box::new(h));
                        }
                        (Kind::Int { .. } | Kind::Bool, _) => {
                            h = Held::Flat;
                        }
                        _ => {}
                    }
                    if !held.contains_key(&binding.0) {
                        held.insert(binding.0, h);
                    }
                }
            }
        }
    }
    let mut stepped = HashMap::new();
    for s in &graph.stepped {
        let kind = kind_at(typed, ctx, s.step)
            .ok_or_else(|| lost(s.step))?;
        stepped.insert((s.binding.0, s.value.0), (s.layer, kind));
    }
    let mut freeing =
        placed_frees(r, &graph, resolution, freeing);
    freeing.retain(|f| {
        matches!(held.get(&f.binding.0), Some(h) if *h != Held::Flat)
    });
    closed_all(ctx, &mut held);
    closed_all(ctx, &mut held_places);
    let atomic_state = if r.kind == "method"
        && let Some((cell, name)) = r.name.split_once('.')
        && let Some(method) = cell_method(program, cell, name)
        && method.atomic
    {
        let state = cell_shape_of(ctx, &Ty::Cell(cell.to_string()))
            .ok_or_else(|| lost(method.name_span))?;
        Some((state, method.writes))
    } else {
        None
    };
    Ok(Ready {
        signature,
        graph,
        places,
        names,
        params,
        freeing,
        injected,
        stepped,
        held,
        held_places,
        behind,
        pointee_kinds,
        function_places,
        handle_shapes,
        cell_states,
        cell_messages,
        atomic_state,
        const_places,
        defaults,
        routine_kind: r.kind,
        receiver_id,
        map_types,
        list_types,
        arena_costs,
        given,
        forms,
        env: env.to_vec(),
    })
}

fn element_of(ty: &Ty) -> Option<&Ty> {
    match ty {
        Ty::List(item) | Ty::Span(item) | Ty::MutSpan(item) => {
            Some(item)
        }
        _ => None,
    }
}

fn closed_all(
    ctx: &mut crate::codegen::ShapesContext,
    table: &mut HashMap<u32, Held>,
) {
    for h in table.values_mut() {
        *h = ctx.closed(h);
    }
}

fn receiver_of(
    program: &Program,
    r: &crate::Routine<'_>,
    resolution: &lang_tree::Resolution,
) -> Option<u32> {
    match r.kind {
        "method" => {
            let (t_name, m_name) = r
                .name
                .split_once('.')
                .unwrap_or((&r.name, ""));
            program
                .types
                .iter()
                .find(|t| t.name == t_name)
                .and_then(|t| {
                    t.methods.iter().find(|m| m.name == m_name)
                })
                .and_then(|m| {
                    resolution.declared_at(m.name_span, "state")
                })
                .map(|b| b.0)
        }
        _ => None,
    }
}

pub fn placed_frees(
    r: &crate::Routine<'_>,
    graph: &lang_graph::Graph,
    resolution: &lang_tree::Resolution,
    freeing: Vec<lang_graph::Freed>,
) -> Vec<lang_graph::Freed> {
    let mut freeing = freeing;
    let mut then_params = std::collections::BTreeSet::new();
    find_then_params(r.body, resolution, &mut then_params);
    let empty_edges = empty_inside_edges(graph, &then_params);
    freeing.retain(|f| {
        if let lang_graph::Where::OnEdge(from, to) = f.at {
            if empty_edges.contains(&(f.binding.0, from, to)) {
                return false;
            }
        }
        true
    });
    freeing
}

fn empty_inside_edges(
    graph: &lang_graph::Graph,
    then_params: &std::collections::BTreeSet<u32>,
) -> std::collections::BTreeSet<(
    u32,
    lang_graph::BlockId,
    lang_graph::BlockId,
)> {
    let mut out = std::collections::BTreeSet::new();
    for (no, block) in graph.blocks.iter().enumerate() {
        let lang_graph::End::Branch { cond, other, .. } = block.end
        else {
            continue;
        };
        let Some(asked) = block.instrs.iter().find_map(|i| match i {
            lang_graph::Instr::Set {
                dest,
                op: lang_graph::Op::Present(held),
                ..
            } if *dest == cond => Some(*held),
            _ => None,
        }) else {
            continue;
        };
        for instr in &block.instrs {
            let lang_graph::Instr::Store { binding, value, .. } = instr
            else {
                continue;
            };
            if !then_params.contains(&binding.0) {
                continue;
            }
            let is_inside = block.instrs.iter().any(|j| {
                matches!(
                    j,
                    lang_graph::Instr::Set {
                        dest,
                        op: lang_graph::Op::Inside(of),
                        ..
                    } if dest == value && *of == asked
                )
            });
            if is_inside {
                out.insert((
                    binding.0,
                    lang_graph::BlockId(no as u32),
                    other,
                ));
            }
        }
    }
    out
}

fn built_defaults(
    program: &Program,
    op: &lang_graph::Op,
    typed: &HashMap<(u32, u32, u32), Ty>,
    ctx: &mut crate::codegen::ShapesContext,
    queue: &mut Vec<(String, Vec<(String, Ty)>)>,
    at: Span,
) -> Result<Vec<(u32, ConstLit)>, Skipped> {
    let (name, named): (&String, Vec<&str>) = match op {
        lang_graph::Op::Record { name, fields } => {
            (name, fields.iter().map(|(n, _)| n.as_str()).collect())
        }
        lang_graph::Op::Create { name, .. }
            if program
                .types
                .iter()
                .any(|t| &t.name == name && t.make.is_none()) =>
        {
            (name, Vec::new())
        }
        _ => return Ok(Vec::new()),
    };
    let args = match typed.get(&(at.file, at.start, at.end)) {
        Some(ty) => args_of(ty).to_vec(),
        None => Vec::new(),
    };
    defaults_of(program, name, &args, &named, ctx, queue)
        .ok_or_else(|| field_default(at))
}

fn args_of(ty: &Ty) -> &[Ty] {
    match ty {
        Ty::Data(_, args) => args,
        Ty::Optional(inner)
        | Ty::Ref(inner)
        | Ty::MutRef(inner) => args_of(inner),
        _ => &[],
    }
}

fn computed_defaults(
    program: &Program,
    layout: &Layout,
    generic: bool,
) -> Vec<(String, Ty, lang_tree::Block)> {
    let mut out = Vec::new();
    let types = program.types.iter();
    for t in types.filter(|t| t.generics.is_empty() != generic) {
        let own = t.generics.iter().map(|(g, _)| Ty::Var(g.clone()));
        let ty = Ty::Data(t.name.clone(), own.collect());
        let typed = layout.field_types(&ty).unwrap_or_default();
        for f in &t.fields {
            let Some(e) = &f.default else {
                continue;
            };
            let found = typed.iter().find(|(n, _)| *n == f.name);
            let (Some((_, f_ty)), None) = (found, literal_of(e)) else {
                continue;
            };
            let back = lang_tree::ReturnStmt {
                value: Some(e.clone()),
                span: e.span,
            };
            let body = lang_tree::Block {
                statements: vec![lang_tree::Stmt::Return(back)],
                span: e.span,
                tail: false,
            };
            let name = default_name(&t.name, &f.name);
            out.push((name, f_ty.clone(), body));
        }
    }
    out
}

fn default_name(owner: &str, field: &str) -> String {
    format!("{owner}.{field}=")
}

fn defaults_of(
    program: &Program,
    name: &str,
    args: &[Ty],
    named: &[&str],
    ctx: &mut crate::codegen::ShapesContext,
    queue: &mut Vec<(String, Vec<(String, Ty)>)>,
) -> Option<Vec<(u32, ConstLit)>> {
    let Some(decl) = program.types.iter().find(|t| t.name == name)
    else {
        return Some(Vec::new());
    };
    if decl.generics.len() != args.len() {
        return None;
    }
    let got: Vec<(String, Ty)> = decl
        .generics
        .iter()
        .map(|(g, _)| g.clone())
        .zip(args.iter().cloned())
        .collect();
    let ty = Ty::Data(name.to_string(), args.to_vec());
    let id = shape_for(ctx, &ty)?;
    let shape = ctx.shapes[id as usize].clone();
    let mut out = Vec::new();
    for f in &decl.fields {
        if named.contains(&f.name.as_str()) {
            continue;
        }
        let Some(e) = &f.default else {
            continue;
        };
        let idx = shape.field_index(&f.name)? as u32;
        let lit = match literal_of(e) {
            Some(lit) => lit,
            None => {
                let mut call = default_name(name, &f.name);
                if !got.is_empty() {
                    queue.push((call.clone(), got.clone()));
                    call = copy_name(&call, &got);
                }
                out.push((idx, ConstLit::Call(call)));
                continue;
            }
        };
        let lit = match (shape.fields[idx as usize], lit) {
            (Kind::Maybe(_), ConstLit::Empty) => ConstLit::Empty,
            (Kind::Maybe(_), other) => ConstLit::Some(Box::new(other)),
            (_, other) => other,
        };
        out.push((idx, lit));
    }
    Some(out)
}

fn literal_of(e: &lang_tree::Expr) -> Option<ConstLit> {
    use lang_tree::ExprKind;
    let int = |text: &str| text.replace('_', "").parse::<i128>().ok();
    match &e.kind {
        ExprKind::Float(text) => text
            .replace('_', "")
            .parse::<f64>()
            .ok()
            .map(ConstLit::Float),
        ExprKind::Int(text) => int(text).map(ConstLit::Int),
        ExprKind::Unary {
            op: lang_tree::UnOp::Neg,
            value,
        } => match &value.kind {
            ExprKind::Int(text) => {
                int(text).map(|n| ConstLit::Int(-n))
            }
            _ => None,
        },
        ExprKind::Bool(b) => Some(ConstLit::Bool(*b)),
        ExprKind::Char(c) => Some(ConstLit::Char(*c)),
        ExprKind::Str(parts) => {
            let mut text = String::new();
            for p in parts {
                match p {
                    lang_tree::StrPart::Text(s) => text.push_str(s),
                    lang_tree::StrPart::Expr(_) |
                    lang_tree::StrPart::Why(_) => {
                        return None
                    }
                }
            }
            Some(ConstLit::Text(text))
        }
        ExprKind::Empty => Some(ConstLit::Empty),
        ExprKind::ListLit(items) if items.is_empty() => {
            Some(ConstLit::NewList)
        }
        ExprKind::Call { callee, args, .. }
            if callee == "Map" && args.is_empty() =>
        {
            Some(ConstLit::NewMap)
        }
        _ => None,
    }
}

fn field_default(at: Span) -> Skipped {
    Skipped {
        why: "this field default is not generated yet".into(),
        at: Some((at.file, at.start, at.end)),
        kind: Refusal::Form,
    }
}

fn given_places(
    graph: &lang_graph::Graph,
    given: &std::collections::BTreeSet<(lang_graph::BlockId, usize)>,
) -> HashSet<u32> {
    let mut out = HashSet::new();
    for (block, at) in given {
        let instr = &graph.blocks[block.0 as usize].instrs[*at];
        if let lang_graph::Instr::Set { dest, .. } = instr {
            out.insert(dest.0);
        }
    }
    out
}

fn not_generated(
    typed: &HashMap<(u32, u32, u32), Ty>,
    at: Span,
) -> Skipped {
    let why = match typed.get(&(at.file, at.start, at.end)) {
        Some(ty) => format!(
            "values of type `{}` are not generated yet",
            ty.name()
        ),
        None => "values of this type are not generated yet".into(),
    };
    Skipped {
        why,
        at: Some((at.file, at.start, at.end)),
        kind: Refusal::Form,
    }
}

fn find_then_params(
    block: &lang_tree::Block,
    resolution: &lang_tree::Resolution,
    out: &mut std::collections::BTreeSet<u32>,
) {
    for s in &block.statements {
        match s {
            lang_tree::Stmt::Expr(e)
            | lang_tree::Stmt::Discard(e) => {
                find_then_params_expr(e, resolution, out);
            }
            lang_tree::Stmt::Let(l) => {
                find_then_params_expr(&l.value, resolution, out);
            }
            lang_tree::Stmt::Assign(a) => {
                if let Some(ptr) = &a.deref {
                    find_then_params_expr(ptr, resolution, out);
                }
                find_then_params_expr(&a.value, resolution, out);
            }
            lang_tree::Stmt::Return(r) => {
                if let Some(e) = &r.value {
                    find_then_params_expr(e, resolution, out);
                }
            }
            lang_tree::Stmt::If(i) => {
                find_then_params_expr(&i.cond, resolution, out);
                find_then_params(&i.then_block, resolution, out);
                if let Some(e) = &i.else_block {
                    find_then_params(e, resolution, out);
                }
            }
            lang_tree::Stmt::While(w) => {
                find_then_params_expr(&w.cond, resolution, out);
                find_then_params(&w.body, resolution, out);
            }
            lang_tree::Stmt::For(f) => {
                find_then_params_expr(&f.source, resolution, out);
                find_then_params(&f.body, resolution, out);
            }
            _ => {}
        }
    }
}

fn find_then_params_expr(
    expr: &lang_tree::Expr,
    resolution: &lang_tree::Resolution,
    out: &mut std::collections::BTreeSet<u32>,
) {
    match &expr.kind {
        lang_tree::ExprKind::ChainCall { op, base, block, .. } => {
            if *op == lang_tree::ChainOp::Then {
                for (name, at) in &block.params {
                    if let Some(id) =
                        resolution.declared_at(*at, name)
                    {
                        out.insert(id.0);
                    }
                }
            }
            find_then_params_expr(base, resolution, out);
            find_then_params(&block.body, resolution, out);
        }
        lang_tree::ExprKind::Binary { left, right, .. } => {
            find_then_params_expr(left, resolution, out);
            find_then_params_expr(right, resolution, out);
        }
        lang_tree::ExprKind::Unary { value, .. }
        | lang_tree::ExprKind::OrReturn { base: value } => {
            find_then_params_expr(value, resolution, out);
        }
        lang_tree::ExprKind::Call { args, .. } => {
            for a in args {
                find_then_params_expr(a, resolution, out);
            }
        }
        lang_tree::ExprKind::CallValue { callee: base, args }
        | lang_tree::ExprKind::MethodCall { base, args, .. } => {
            find_then_params_expr(base, resolution, out);
            for a in args {
                find_then_params_expr(a, resolution, out);
            }
        }
        _ => {}
    }
}

fn unwrapped(
    places: &HashMap<u32, Kind>,
    op: &lang_graph::Op,
    asked: lang_graph::Reg,
) -> Option<Kind> {
    let asked = *places.get(&asked.0)?;
    let inside = match asked {
        Kind::Handle => Kind::Handle,
        other => other.held()?,
    };
    match op {
        lang_graph::Op::Present(_) => Some(Kind::Bool),
        _ => Some(inside),
    }
}

fn shape_for(
    ctx: &mut crate::codegen::ShapesContext,
    ty: &Ty,
) -> Option<u32> {
    let ty = match ty {
        Ty::Optional(inner)
        | Ty::Ref(inner)
        | Ty::MutRef(inner)
        | Ty::Ptr(inner)
        | Ty::MutPtr(inner) => {
            return shape_for(ctx, inner);
        }
        Ty::Data(..) | Ty::Enum(_) => ty,
        _ => return None,
    };
    ctx.kind_of(ty);
    ctx.shape_id(ty)
}

fn entity_name(ty: &Ty) -> Option<&str> {
    match ty {
        Ty::Data(name, _) => Some(name.as_str()),
        Ty::Optional(inner)
        | Ty::Ref(inner)
        | Ty::MutRef(inner)
        | Ty::Ptr(inner)
        | Ty::MutPtr(inner) => entity_name(inner),
        _ => None,
    }
}

fn cell_shape_of(
    ctx: &crate::codegen::ShapesContext,
    ty: &Ty,
) -> Option<u32> {
    match ty {
        Ty::Cell(name) | Ty::Addr(name) => {
            ctx.shape_id(&Ty::Data(name.clone(), Vec::new()))
        }
        Ty::Optional(inner) => cell_shape_of(ctx, inner),
        _ => None,
    }
}

fn kind_at(
    typed: &HashMap<(u32, u32, u32), Ty>,
    ctx: &mut crate::codegen::ShapesContext,
    at: Span,
) -> Option<Kind> {
    typed
        .get(&(at.file, at.start, at.end))
        .map(|ty| ctx.kind_of(ty))
}

fn freeze_to_lit(
    frozen: &lang_interp::Frozen,
    ty: Option<&Ty>,
    ctx: &mut crate::codegen::ShapesContext,
) -> Option<ConstLit> {
    match frozen {
        lang_interp::Frozen::Bool(b) => Some(ConstLit::Bool(*b)),
        lang_interp::Frozen::Int(n, _) => Some(ConstLit::Int(*n)),
        lang_interp::Frozen::Resource(n) => Some(ConstLit::Int(*n)),
        lang_interp::Frozen::Float(v, _) => Some(ConstLit::Float(*v)),
        lang_interp::Frozen::Dec(d) => {
            let (units, scale) = d.parts();
            Some(ConstLit::Decimal(units, scale))
        }
        lang_interp::Frozen::Char(c) => Some(ConstLit::Char(*c)),
        lang_interp::Frozen::Str(s) => {
            Some(ConstLit::Text(s.clone()))
        }
        lang_interp::Frozen::Opt { payload, .. } => match payload {
            Some(inner) => {
                let inner_ty = ty.and_then(|t| match t {
                    Ty::Optional(inner) => Some(inner.as_ref()),
                    _ => None,
                });
                let lit = freeze_to_lit(inner, inner_ty, ctx)?;
                Some(ConstLit::Some(Box::new(lit)))
            }
            None => Some(ConstLit::Empty),
        },
        lang_interp::Frozen::Struct { type_name, fields } => {
            let ty = ty.cloned().unwrap_or_else(|| {
                Ty::Data(type_name.clone(), Vec::new())
            });
            let kind = ctx.kind_of(&ty);
            let shape_id = match kind {
                Kind::Record(id) => id,
                _ => return None,
            };
            let shape = ctx.shapes.get(shape_id as usize)?;
            if shape.boxed.contains(&true) {
                return None;
            }
            let field_names = shape.field_names.clone();
            let field_types = ctx.layout.field_types(&ty);
            let mut field_lits = Vec::new();
            for f_name in &field_names {
                let (_, f_val) =
                    fields.iter().find(|(n, _)| n == f_name)?;
                let f_ty = field_types.as_ref().and_then(|types| {
                    types
                        .iter()
                        .find(|(n, _)| n == f_name)
                        .map(|(_, ty)| ty)
                });
                field_lits.push(freeze_to_lit(f_val, f_ty, ctx)?);
            }
            Some(ConstLit::Record(shape_id, field_lits))
        }
        lang_interp::Frozen::Variant {
            enum_name,
            variant,
            fields,
        } => {
            let ty = Ty::Enum(enum_name.clone());
            let kind = ctx.kind_of(&ty);
            let shape_id = match kind {
                Kind::Variant(id) => id,
                _ => return None,
            };
            let (var_idx, field_names) = {
                let shape = ctx.shapes.get(shape_id as usize)?;
                let idx = shape
                    .variants
                    .iter()
                    .position(|v| &v.name == variant)? as u32;
                let case = &shape.variants[idx as usize];
                if case.boxed.contains(&true) {
                    return None;
                }
                (idx, case.field_names.clone())
            };
            let mut field_lits = Vec::new();
            let field_types = ctx
                .layout
                .variant_types(enum_name, variant);
            for f_name in &field_names {
                let (_, f_val) =
                    fields.iter().find(|(n, _)| n == f_name)?;
                let f_ty = field_types.as_ref().and_then(|types| {
                    types
                        .iter()
                        .find(|(n, _)| n == f_name)
                        .map(|(_, ty)| ty)
                });
                field_lits.push(freeze_to_lit(f_val, f_ty, ctx)?);
            }
            Some(ConstLit::Variant(shape_id, var_idx, field_lits))
        }
    }
}
