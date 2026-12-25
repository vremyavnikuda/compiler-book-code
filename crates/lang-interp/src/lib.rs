use std::cell::{Cell, RefCell};
use std::collections::HashMap;
use std::rc::Rc;
use std::sync::atomic::{AtomicU64, Ordering};

mod arena_sizes;
pub mod cell_table;
use cell_table::{CellAddr, CellError, CellTable, OwnerStack};
mod checked_types;
mod fast_hash;
pub(crate) type Scope = fast_hash::FastMap<String, Value>;
mod const_data;
mod const_eval;
pub use const_data::{ConstValues, Frozen};
pub use const_eval::{
    CONST_BUDGET, ConstStop, const_shown, const_values, prepare_consts,
};
use const_eval::{constant, spend_step};
mod resolved;

use lang_check::{CheckArtifact, IntWidth, Ty};
use lang_diagnostics::{Span, codes};
use lang_tree::text_show::{CHAR_QUOTE, Depth, STRING_QUOTE, quoted};
use lang_tree::{
    AssignStmt, BinOp, Block, ChainOp, Expr, ExprKind, ForStmt, Function, IfStmt,
    SearchHead, SearchOp,
    InlineBlock, MatchExpr, Numeric, Param, Pattern, Program, Step,
    Stmt, StrPart, TestDecl, TestKind, TypeDecl, TypeExpr, TypeExprKind, TypeKind, UnOp,
    WhileStmt,
};

pub use lang_check::Decimal;

#[derive(Debug, Clone)]
pub enum Opt {
    Some(Box<Value>),
    Empty(Cause),
}

impl Value {
    fn take_opt(&mut self) -> Option<Opt> {
        let Value::Opt(inside) = self else {
            return None;
        };
        let stand_in = Cause::new(Reason::LetGo, UNPLACED)
            .expect("причина пустоты ходит значением");
        Some(std::mem::replace(inside, Opt::Empty(stand_in)))
    }
}

impl PartialEq for Opt {
    fn eq(&self, other: &Opt) -> bool {
        match (self, other) {
            (Opt::Some(a), Opt::Some(b)) => a == b,
            (Opt::Empty(_), Opt::Empty(_)) => true,
            _ => false,
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum Value {
    Bool(bool),
    Int(i128, IntWidth),
    Float(f64, u32),
    Dec(Decimal),
    Char(char),
    Str(Rc<String>),
    Function {
        target: usize,
        environment: Option<Rc<[Value]>>,
    },
    Nested(Rc<Function>, Option<Rc<Vec<(String, Value)>>>),
    Variant {
        enum_name: String,
        variant: String,
        fields: Vec<(String, Value)>,
    },
    List(Rc<RefCell<Vec<Value>>>, Option<String>),
    Map(Rc<RefCell<Vec<(Value, Value)>>>, Option<(String, String)>),
    Struct {
        type_name: String,
        fields: Vec<(String, Value)>,
    },
    Entity {
        type_name: String,
        fields: Rc<RefCell<Vec<(String, Value)>>>,
    },
    Opt(Opt),
    Cause(Cause),
    Range {
        next: i128,
        end: i128,
        through: bool,
        width: IntWidth,
    },
    Resource(i128),
    Arena(Rc<RefCell<Store>>),
    Span {
        store: Rc<RefCell<Store>>,
        from: usize,
        len: usize,
        writable: bool,
    },
    Cell {
        type_name: String,
        addr: CellAddr,
    },
    Addr {
        type_name: String,
        addr: CellAddr,
    },
    Machine {
        type_name: String,
        addr: CellAddr,
    },
    Pinned(Rc<RefCell<Value>>),
    Ref(Rc<RefCell<Value>>, Rc<Vec<Place>>),
    Ptr {
        at: Rc<RefCell<Value>>,
        path: Rc<Vec<Place>>,
    },
    Unit,
}

pub trait Output {
    fn line(&mut self, text: &str);
    fn text(&mut self, text: &str) {
        self.line(text);
    }
    fn err(&mut self, _text: &str) {}
}

pub struct Stdout;

impl Output for Stdout {
    fn line(&mut self, text: &str) {
        println!("{text}");
    }
    fn text(&mut self, text: &str) {
        use std::io::Write;
        let mut out = std::io::stdout().lock();
        let _ = out.write_all(text.as_bytes());
    }
    fn err(&mut self, text: &str) {
        use std::io::Write;
        let mut out = std::io::stderr().lock();
        let _ = out.write_all(text.as_bytes());
    }
}

impl Output for Vec<String> {
    fn line(&mut self, text: &str) {
        self.push(text.to_string());
    }
}

pub fn run(program: &Program, out: &mut dyn Output) -> Outcome<Ended> {
    let checked = checked(program);
    let values = prepare_consts(program, &checked, CONST_BUDGET)
        .map_err(|why| const_eval::preparation_fault(why, out))?;
    run_prepared(program, &checked, &values, out)
}

pub fn checked(program: &Program) -> CheckArtifact {
    lang_check::check_artifact(
        program,
        &mut lang_diagnostics::Sink::new(),
    )
}

pub fn run_prepared(
    program: &Program,
    checked: &CheckArtifact,
    constants: &ConstValues,
    out: &mut dyn Output,
) -> Outcome<Ended> {
    let _types = checked_types::enter(checked);
    let _arena_types = arena_sizes::enter(program);
    let _constants = const_eval::enter(constants);
    let program = resolved::program(program, &checked.resolution)
        .map_err(|_| Fault::UnresolvedBinding)?;
    run_inner(&program, out)
}

fn run_inner(
    program: &Program,
    out: &mut dyn Output,
) -> Outcome<Ended> {
    reset_cells();
    let main = program
        .functions
        .iter()
        .find(|f| f.name == "main")
        .expect("`run` needs an entry point");
    call_user(program, main, Vec::new(), out, 0)?;
    Ok(Ended::Fine)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Ended {
    Fine,
}

#[derive(Debug)]
struct CellState {
    type_name: String,
    fields: Vec<(String, Value)>,
    post: Mailbox,
}

thread_local! {
    static CELLS: RefCell<CellTable<CellState, Letter>> =
        RefCell::new(CellTable::new());
    static OWNERS: RefCell<OwnerStack> =
        RefCell::new(OwnerStack::new());
}

fn reset_cells() {
    CELLS.with(|c| *c.borrow_mut() = CellTable::new());
    OWNERS.with(|o| *o.borrow_mut() = OwnerStack::new());
}

pub fn live_cells() -> usize {
    CELLS.with(|c| c.borrow().alive_slots())
}

pub fn cell_slots() -> usize {
    CELLS.with(|c| c.borrow().slots())
}

fn cell_alive(addr: CellAddr) -> bool {
    CELLS.with(|c| c.borrow().is_alive(addr))
}

fn cell_create(state: CellState) -> CellAddr {
    CELLS.with(|c| c.borrow_mut().create(state))
}

fn cell_fields(addr: CellAddr) -> Option<Vec<(String, Value)>> {
    CELLS.with(|c| {
        c.borrow().resolve(addr).ok().map(|s| s.fields.clone())
    })
}

fn cell_field(addr: CellAddr, name: &str) -> Option<Value> {
    CELLS.with(|c| {
        c.borrow()
            .resolve(addr)
            .ok()
            .and_then(|s| {
                s.fields
                    .iter()
                    .find(|(n, _)| n == name)
                    .map(|(_, v)| v.clone())
            })
    })
}

fn put_cell_fields(addr: CellAddr, fields: Vec<(String, Value)>) {
    CELLS.with(|c| {
        if let Ok(state) = c.borrow_mut().resolve_mut(addr) {
            state.fields = fields;
        }
    });
}

fn cell_type_name(addr: CellAddr) -> String {
    CELLS
        .with(|c| {
            c.borrow().resolve(addr).ok().map(|s| s.type_name.clone())
        })
        .expect("checker ensured the cell is alive")
}

fn cell_handle(v: &Value) -> Option<(String, CellAddr)> {
    match v {
        Value::Cell { type_name, addr }
        | Value::Addr { type_name, addr }
        | Value::Machine { type_name, addr } => {
            Some((type_name.clone(), *addr))
        }
        _ => None,
    }
}

fn machine_of(v: &Value) -> Value {
    let (type_name, addr) = cell_handle(v)
        .expect("checker ensured the receiver is a cell");
    Value::Machine { type_name, addr }
}

#[derive(Debug, PartialEq)]
pub struct Store {
    slots: Vec<Value>,
    costs: Vec<i128>,
    types: Vec<Ty>,
    alive: bool,
    left: i128,
    label: Span,
}

fn eval(
    program: &Program,
    expr: &Expr,
    env: &mut Vec<Scope>,
    out: &mut dyn Output,
    depth: u32,
) -> Outcome<Value> {
    let value = eval_in(program, expr, env, out, depth)
        .map_err(|why| why.located(expr.span))?;
    let value = placed(value, expr.span);
    if checked_types::injected(expr.span) {
        return Ok(Value::Opt(Opt::Some(Box::new(value))));
    }
    Ok(value)
}

pub(crate) const UNPLACED: u32 = u32::MAX;

fn empty_reason(span: Span) -> Reason {
    [Reason::LetGo, Reason::FieldUnset]
        .into_iter()
        .find(|r| checked_types::site(span, *r).is_some())
        .unwrap_or(Reason::FieldUnset)
}

fn absent(reason: Reason) -> Value {
    let cause = Cause::new(reason, UNPLACED)
        .expect("причина пустоты ходит значением");
    Value::Opt(Opt::Empty(cause))
}

fn arith_method(
    owner: Value,
    name: &str,
    mut values: Vec<Value>,
) -> Outcome<Value> {
    if let Some(to) = Numeric::from_method(name) {
        return Ok(convert(owner, to));
    }
    let got = match BinOp::from_method(name) {
        Some(op) => binary(op, owner, values.remove(0)),
        None => unary(UnOp::Neg, owner),
    };
    match got {
        Ok(v) => Ok(Value::Opt(Opt::Some(Box::new(v)))),
        Err(Escape::Fault(fault)) => match fault.reason() {
            Some(
                reason @ (Reason::ArithmeticOverflow
                | Reason::DivisionByZero),
            ) => Ok(absent(reason)),
            _ => Err(Escape::Fault(fault)),
        },
        Err(other) => Err(other),
    }
}

fn optional_method(
    mut owner: Value,
    name: &str,
    mut values: Vec<Value>,
    args: &[Expr],
    at: Span,
) -> Outcome<Value> {
    let inside = owner.take_opt().expect("checker saw a `~T`");
    match (name, inside) {
        (_, Opt::Some(v)) => Ok(*v),
        ("or", Opt::Empty(_)) => Ok(values.remove(0)),
        ("or_stop", Opt::Empty(cause)) => Err(Fault::ExpectationFailed
            .located(at)
            .with_detail(Detail::Literal(args[0].span))
            .because(cause)
            .into()),
        _ => unreachable!("checker knows the methods of `~T`"),
    }
}

fn placed(value: Value, span: Span) -> Value {
    let Value::Opt(Opt::Empty(cause)) = &value else {
        return value;
    };
    if cause.site() != UNPLACED {
        return value;
    }
    let Some(reason) = cause.reason() else {
        return value;
    };
    let Some(site) = checked_types::site(span, reason) else {
        return value;
    };
    match Cause::new(reason, site) {
        Some(cause) => Value::Opt(Opt::Empty(cause)),
        None => value,
    }
}

fn eval_in(
    program: &Program,
    expr: &Expr,
    env: &mut Vec<Scope>,
    out: &mut dyn Output,
    depth: u32,
) -> Outcome<Value> {
    spend_step()?;
    match &expr.kind {
        ExprKind::Int(text) => Ok(Value::Int(
            text.parse().expect("checker parsed this number"),
            match checked_types::of(expr.span) {
                Some(Ty::Int(w)) => w,
                _ => IntWidth::signed(64),
            },
        )),
        ExprKind::Dec(text) => Ok(Value::Dec(
            Decimal::parse(text)
                .expect("checker parsed this number"),
        )),
        ExprKind::Float(text) => {
            let bits = match checked_types::of(expr.span) {
                Some(Ty::Float(bits)) => bits,
                _ => 64,
            };
            let value = narrow(text.parse().expect("number"), bits);
            Ok(Value::Float(value, bits))
        }
        ExprKind::Bool(v) => Ok(Value::Bool(*v)),
        ExprKind::Char(v) => Ok(Value::Char(*v)),
        ExprKind::Name(name) => lookup(env, name)?
            .or_else(|| {
                let target = program.functions.iter().position(|f| f.name == *name)?;
                Some(Value::Function { target, environment: None })
            })
            .ok_or_else(|| Fault::UnresolvedBinding.into()),
        ExprKind::Str(parts) => {
            let mut s = String::new();
            for p in parts {
                match p {
                    StrPart::Text(t) => s.push_str(t),
                    StrPart::Expr(e) => s.push_str(&show(&eval(
                        program, e, env, out, depth,
                    )?)),
                    StrPart::Why(_) => {
                        let cause = REASONS
                            .with(|r| r.borrow().last().copied())
                            .expect("checker saw a frame of `{~}`");
                        s.push_str(&checked_types::shown(cause));
                    }
                }
            }
            Ok(Value::Str(Rc::new(s)))
        }
        ExprKind::Unary {
            op: UnOp::Neg,
            value,
        } if matches!(value.kind, ExprKind::Int(_)) => {
            let ExprKind::Int(text) = &value.kind else {
                unreachable!("just checked")
            };
            let signed = String::from("-") + text;
            let width = match checked_types::of(expr.span) {
                Some(Ty::Int(w)) => w,
                _ => IntWidth::signed(64),
            };
            Ok(Value::Int(
                signed.parse().expect("checker parsed this number"),
                width,
            ))
        }
        ExprKind::Unary {
            op: op @ (UnOp::Addr | UnOp::AddrMut),
            value,
        } => address_of(program, *op, value, env, out, depth),
        ExprKind::Unary { op, value } => {
            unary(*op, eval(program, value, env, out, depth)?)
        }
        ExprKind::Binary { op, left, right } => {
            eval_binary(program, *op, left, right, env, out, depth)
        }
        ExprKind::Create { name, args } => {
            let d = program
                .types
                .iter()
                .find(|t| t.name == *name)
                .expect("checker found this type");
            let mut values = Vec::new();
            for a in args {
                values.push(eval(program, a, env, out, depth)?);
            }
            build(program, d, values, out, depth)
        }
        ExprKind::ChainCall {
            base,
            op,
            op_span,
            block,
        } => chain_step(
            program, base, *op, *op_span, block, env, out, depth,
        ),
        ExprKind::SearchCall {
            base,
            op,
            op_span,
            head,
        } => search_call(
            program, base, *op, (*op_span, expr.span), head, env, out,
            depth,
        ),
        ExprKind::Block(b) => eval_block(program, b, env, out, depth),
        ExprKind::Arena(a) => {
            let cap = match eval(program, &a.cap, env, out, depth)? {
                Value::Resource(n) => n,
                other => {
                    let _ = other;
                    unreachable!("checker asked for bytes")
                }
            };
            usize::try_from(cap).map_err(|_| Fault::ArenaExhausted)?;
            eval(program, &a.site, env, out, depth)?;
            let store = Rc::new(RefCell::new(Store {
                slots: Vec::new(),
                costs: Vec::new(),
                types: Vec::new(),
                alive: true,
                left: cap,
                label: a.site.span,
            }));
            enter_block(
                env,
                Scope::from_iter([(
                    a.binding.clone(),
                    Value::Arena(Rc::clone(&store)),
                )]),
            );
            let (rest, tail) = match a.body.statements.split_last() {
                Some((Stmt::Expr(e), rest)) if a.body.tail => {
                    (rest, Some(e))
                }
                _ => (&a.body.statements[..], None),
            };
            let got = exec_statements(program, rest, env, out, depth);
            let answer = match got {
                Ok(Flow::Normal) => match tail {
                    Some(e) => eval(program, e, env, out, depth),
                    None => Ok(Value::Unit),
                },
                Ok(flow) => Err(Escape::Left(flow)),
                Err(gone) => Err(gone),
            };
            let closed = leave_scope(program, env, out, depth);
            let mut s = store.borrow_mut();
            s.slots.clear();
            s.alive = false;
            drop(s);
            after_value(answer, closed)
        }
        ExprKind::Chain { first, rest } => {
            eval_chain(program, first, rest, env, out, depth)
        }
        ExprKind::Fn(f) => {
            let mut captured = Vec::with_capacity(f.captures.len());
            for c in &f.captures {
                let name = Expr {
                    kind: ExprKind::Name(c.source.clone()),
                    span: c.name_span,
                };
                let value = eval(program, &name, env, out, depth)?;
                let value = if c.copy {
                    if own_method(program, &value, "copy") {
                        call_method(
                            program,
                            value,
                            "copy",
                            Vec::new(),
                            out,
                            depth,
                            c.span,
                        )?
                    } else {
                        copy_whole(&value)
                    }
                } else {
                    value
                };
                captured.push((c.name.clone(), value));
            }
            let captured = (!captured.is_empty()).then(|| Rc::new(captured));
            Ok(Value::Nested(Rc::new(f.lifted()), captured))
        }
        ExprKind::CallValue { callee, args } => {
            let value = eval(program, callee, env, out, depth)?;
            match &value {
                Value::Function { target, .. } => {
                    call_value(program, *target, args, env, out, depth)
                }
                Value::Nested(f, captured) => {
                    call_nested(
                        program,
                        Rc::clone(f),
                        captured.clone(),
                        args,
                        env,
                        out,
                        depth,
                    )
                }
                _ => unreachable!("checker required a function value"),
            }
            .map(|v| received_here(v, expr.span))
        }
        ExprKind::Call { callee, args, .. } => {
            if let Some(value) = lookup(env, callee)? {
                match &value {
                    Value::Function { target, .. } => {
                        return call_value(
                            program, *target, args, env, out, depth,
                        )
                        .map(|v| received_here(v, expr.span));
                    }
                    Value::Nested(f, captured) => {
                        return call_nested(
                            program,
                            Rc::clone(f),
                            captured.clone(),
                            args,
                            env,
                            out,
                            depth,
                        )
                        .map(|v| received_here(v, expr.span));
                    }
                    _ => {}
                }
            }
            let mut values = Vec::new();
            for a in args {
                values.push(eval_arg(program, a, env, out, depth)?);
            }
            if callee == "Map" {
                return Ok(Value::Map(
                    Rc::new(RefCell::new(Vec::new())),
                    None,
                ));
            }
            if let Some(d) =
                program.types.iter().find(|t| t.name == *callee)
            {
                return build(program, d, values, out, depth);
            }
            match program.functions.iter().find(|f| f.name == *callee)
            {
                Some(f)
                    if !entry_holds(
                        program, f, &values, out, depth,
                    )? =>
                {
                    Ok(absent_at(Reason::ContractUnmet, expr.span))
                }
                Some(f) => call_user(program, f, values, out, depth)
                    .map(|v| received_here(v, expr.span)),
                None => call_builtin(callee, &values, expr.span, out),
            }
        }
        ExprKind::Within { at, list } => {
            let place = eval(program, at, env, out, depth)?;
            let owner = eval(program, list, env, out, depth)?;
            if let Value::Map(pairs, types) = &owner {
                let place = match types {
                    Some((k, _)) => retag_spelling(place, k, program),
                    None => place,
                };
                let has =
                    pair_index(&pairs.borrow(), &place)?.is_some();
                return Ok(Value::Bool(has));
            }
            let (Value::Int(n, _), Value::List(items, _)) =
                (&place, &owner)
            else {
                unreachable!("checker matched the index to a list");
            };
            let len = items.borrow().len();
            Ok(Value::Bool(slot_of(*n, len).is_some()))
        }
        ExprKind::Index { base, at } => {
            let owner = eval(program, base, env, out, depth)?;
            let place = eval(program, at, env, out, depth)?;
            if let Value::Map(pairs, types) = &owner {
                let place = match types {
                    Some((k, _)) => retag_spelling(place, k, program),
                    None => place,
                };
                let taken = pairs.borrow();
                return match pair_index(&taken, &place)? {
                    Some(i) => Ok(taken[i].1.clone()),
                    None => Err(Fault::KeyNotFound.into()),
                };
            }
            let Value::List(items, _) = &owner else {
                unreachable!("checker saw a list");
            };
            let Value::Int(n, _) = place else {
                unreachable!("checker saw an integer index");
            };
            let taken = items.borrow();
            match slot_of(n, taken.len()) {
                Some(i) => Ok(taken[i].clone()),
                None => Err(Fault::IndexOutOfBounds
                    .with_detail(Detail::Pair(n, taken.len() as i128))
                    .into()),
            }
        }
        ExprKind::ListLit(items) => {
            let mut values = Vec::new();
            for item in items {
                values.push(eval(program, item, env, out, depth)?);
            }
            Ok(Value::List(Rc::new(RefCell::new(values)), None))
        }
        ExprKind::Range { start, end } => {
            let start = eval(program, start, env, out, depth)?;
            let end = match end {
                Some(e) => Some(eval(program, e, env, out, depth)?),
                None => None,
            };
            Ok(make_range(&start, end.as_ref()))
        }
        ExprKind::VariantLit {
            base,
            variant,
            fields,
            ..
        } => {
            let ExprKind::Name(enum_name) = &base.kind else {
                unreachable!(
                    "checker saw an enum on the left"
                );
            };
            let declared = program
                .enums
                .iter()
                .find(|e| e.name == *enum_name)
                .and_then(|e| {
                    e.variants.iter().find(|v| v.name == *variant)
                });
            let mut laid = Vec::new();
            for (field, _, value) in fields {
                let got = eval(program, value, env, out, depth)?;
                let ty = declared.and_then(|v| {
                    v.fields.iter().find(|f| f.name == *field)
                });
                laid.push((
                    field.clone(),
                    match ty {
                        Some(f) => retag(got, &f.ty, program),
                        None => got,
                    },
                ));
            }
            Ok(Value::Variant {
                enum_name: enum_name.clone(),
                variant: variant.clone(),
                fields: laid,
            })
        }
        ExprKind::MethodCall {
            base, name, args, ..
        } => {
            let word = matches!(name.as_str(), "ref" | "mut_ref");
            if word && args.is_empty() {
                return make_ref(program, base, env, out, depth);
            }
            let owner = match &base.kind {
                ExprKind::Unary {
                    op: UnOp::Deref,
                    value,
                } => pointed(&eval(program, value, env, out, depth)?)?,
                _ => eval(program, base, env, out, depth)?,
            };
            if name == "or_stop"
                && let Value::Opt(_) = &owner
                && let [message] = &args[..]
                && !matches!(&message.kind, ExprKind::Str(parts)
                    if parts.iter().all(|p| matches!(p, StrPart::Text(_))))
            {
                let mut owner = owner;
                return match owner.take_opt().expect("checker saw a \
                                                      `~T`") {
                    Opt::Some(v) => Ok(*v),
                    Opt::Empty(cause) => {
                        let said = with_reason(Some(cause), || {
                            eval(program, message, env, out, depth)
                        })?;
                        let Value::Str(ref text) = said else {
                            unreachable!("checker saw a string");
                        };
                        Err(Fault::ExpectationFailed
                            .located(expr.span)
                            .with_detail(Detail::Said(said_index(&text)))
                            .because(cause)
                            .into())
                    }
                };
            }
            let mut values = Vec::new();
            for a in args {
                values.push(eval_arg(program, a, env, out, depth)?);
            }
            if matches!(
                owner,
                Value::Int(..) | Value::Float(..) | Value::Dec(_)
            ) {
                return arith_method(owner, name, values);
            }
            if name == "copy"
                && values.is_empty()
                && matches!(
                    owner,
                    Value::Struct { .. }
                        | Value::Variant { .. }
                        | Value::Opt(_)
                        | Value::Str(_)
                        | Value::Function { .. }
                        | Value::Nested(..)
                )
                && !own_method(program, &owner, name)
            {
                return Ok(copy_whole(&owner));
            }
            if matches!(owner, Value::Opt(_)) {
                let at = expr.span;
                return optional_method(owner, name, values, args, at);
            }
            if matches!(owner, Value::Arena(_))
                && matches!(name.as_str(), "alloc" | "alloc_zeroed")
            {
                let ty = arena_sizes::element_type(expr.span)?;
                return arena_method(
                    program,
                    owner,
                    name,
                    values,
                    Some(ty),
                );
            }
            call_method(
                program, owner, name, values, out, depth, expr.span,
            )
        }
        ExprKind::Match(m) => eval_match(program, m, env, out, depth),
        ExprKind::Empty => Ok(absent(empty_reason(expr.span))),
        ExprKind::Ask(inner) => ask(program, inner, env, out, depth),
        ExprKind::StructLit { name, fields, .. } => {
            let decl = program
                .types
                .iter()
                .find(|t| t.name == *name)
                .expect("checker found this type");
            let mut written = HashMap::new();
            for (field, _, value) in fields {
                written.insert(
                    field.clone(),
                    eval(program, value, env, out, depth)?,
                );
            }
            let mut laid: Vec<(String, Value)> = Vec::new();
            for f in &decl.fields {
                let v = match written.remove(&f.name) {
                    Some(v) => v,
                    None => {
                        let d = f
                            .default
                            .as_ref()
                            .expect("checker named every field");
                        eval(program, d, env, out, depth)?
                    }
                };
                laid.push((f.name.clone(), retag(v, &f.ty, program)));
            }
            Ok(match decl.kind {
                TypeKind::Struct => Value::Struct {
                    type_name: name.clone(),
                    fields: laid,
                },
                TypeKind::Cell => wrap(decl, laid),
                TypeKind::Entity => Value::Entity {
                    type_name: name.clone(),
                    fields: Rc::new(RefCell::new(laid)),
                },
            })
        }
        ExprKind::Member { base, name, .. } => {
            if let ExprKind::Name(head) = &base.kind {
                if program.enums.iter().any(|e| e.name == *head) {
                    return Ok(Value::Variant {
                        enum_name: head.clone(),
                        variant: name.clone(),
                        fields: Vec::new(),
                    });
                }
            }
            let owner = eval(program, base, env, out, depth)?;
            Ok(field_of(&owner, name))
        }
        ExprKind::OrReturn { base } => {
            let mut held = eval(program, base, env, out, depth)?;
            let Some(inside) = held.take_opt() else {
                unreachable!("checker saw a `~T`")
            };
            let cause = match inside {
                Opt::Some(value) => return Ok(*value),
                Opt::Empty(cause) => cause,
            };
            let answer = Value::Opt(Opt::Empty(cause));
            Err(Escape::Left(Flow::Return(Some(answer))))
        }
        ExprKind::Maybe { base, name, .. } => {
            let mut held = eval(program, base, env, out, depth)?;
            let Some(inside) = held.take_opt() else {
                unreachable!("checker saw a `~T`")
            };
            let value = match inside {
                Opt::Some(value) => value,
                Opt::Empty(cause) => {
                    return Ok(Value::Opt(Opt::Empty(cause)));
                }
            };
            let got = field_of(&value, name);
            Ok(match got {
                Value::Opt(_) | Value::Unit => got,
                other => Value::Opt(Opt::Some(Box::new(other))),
            })
        }
    }
}

fn lookup(
    env: &[Scope],
    name: &str,
) -> Outcome<Option<Value>> {
    let Some(held) = env.iter().rev().find_map(|s| s.get(name)) else {
        return Ok(constant(name));
    };
    Ok(Some(behind(&held)?))
}

thread_local! {
    static INPUT: RefCell<Option<std::io::Cursor<Vec<u8>>>> =
        const { RefCell::new(None) };
}

pub fn set_input(text: &str) {
    let given = std::io::Cursor::new(text.as_bytes().to_vec());
    INPUT.with(|input| *input.borrow_mut() = Some(given));
}

fn call_builtin(
    name: &str,
    args: &[Value],
    at: Span,
    out: &mut dyn Output,
) -> Outcome<Value> {
    match name {
        "print" => {
            out.line(&show(&args[0]));
            Ok(Value::Unit)
        }
        "bytes" => {
            let Value::Int(n, _) = &args[0] else {
                unreachable!("checker asked for an integer")
            };
            Ok(Value::Resource(*n))
        }
        other if lang_check::primitive(other).is_some() => {
            call_primitive(other, args, at, out)
        }
        other => unreachable!(
            "checker skipped the unknown name `{other}`"
        ),
    }
}

fn call_primitive(
    name: &str,
    args: &[Value],
    at: Span,
    out: &mut dyn Output,
) -> Outcome<Value> {
    match name {
        "read_line" => {
            let Value::Resource(limit) = &args[0] else {
                unreachable!("checker asked for a Resource")
            };
            let limit = (*limit).max(0) as u64;
            let read = INPUT.with(|given| {
                match &mut *given.borrow_mut() {
                    Some(text) => {
                        lang_trap::read_line_from(text, limit)
                    }
                    None => {
                        let mut input = std::io::stdin().lock();
                        lang_trap::read_line_from(&mut input, limit)
                    }
                }
            });
            let line = match read {
                Ok(text) => {
                    let text = Value::Str(Rc::new(text));
                    Value::Opt(Opt::Some(Box::new(text)))
                }
                Err(Reason::EndOfInput) => {
                    return Ok(absent_at(Reason::EndOfInput, at));
                }
                Err(why) => absent_at(why, at),
            };
            Ok(Value::Opt(Opt::Some(Box::new(line))))
        }
        "utf8_byte_len" => {
            let read = behind(&args[0])?;
            let Value::Str(text) = &read else {
                unreachable!("checker asked for a string")
            };
            Ok(Value::Int(
                text.len() as i128,
                IntWidth::signed(64),
            ))
        }
        "utf8_byte_at" => {
            let read = behind(&args[0])?;
            let Value::Str(text) = &read else {
                unreachable!("checker asked for a string")
            };
            let Value::Int(index, _) = &args[1] else {
                unreachable!("checker asked for an integer")
            };
            let Some(byte) = usize::try_from(*index)
                .ok()
                .and_then(|i| text.as_bytes().get(i))
            else {
                return Ok(absent_at(
                    Reason::IndexOutOfBounds,
                    at,
                ));
            };
            let byte = Value::Int(
                i128::from(*byte),
                IntWidth::unsigned(8),
            );
            Ok(Value::Opt(Opt::Some(Box::new(byte))))
        }
        "utf8_char_at" => {
            let read = behind(&args[0])?;
            let Value::Str(text) = &read else {
                unreachable!("checker asked for a string")
            };
            let Value::Int(index, _) = &args[1] else {
                unreachable!("checker asked for an integer")
            };
            let Some(index) = i64::try_from(*index).ok() else {
                return Ok(absent_at(
                    Reason::IndexOutOfBounds,
                    at,
                ));
            };
            let Some(c) = lang_trap::utf8_char_at(text, index)
            else {
                return Ok(absent_at(
                    Reason::IndexOutOfBounds,
                    at,
                ));
            };
            Ok(Value::Opt(Opt::Some(Box::new(Value::Char(c)))))
        }
        "utf8_from_bytes" => {
            let read = behind(&args[0])?;
            let Value::List(items, _) = &read else {
                unreachable!("checker asked for a list of bytes")
            };
            let bytes: Vec<u8> = items
                .borrow()
                .iter()
                .map(|v| match v {
                    Value::Int(n, _) => *n as u8,
                    _ => unreachable!("checker asked for bytes"),
                })
                .collect();
            let text = match std::str::from_utf8(&bytes) {
                Ok(text) => text.to_string(),
                Err(_) => {
                    return Ok(absent_at(Reason::NotUtf8, at));
                }
            };
            let text = Value::Str(Rc::new(text));
            Ok(Value::Opt(Opt::Some(Box::new(text))))
        }
        "ieee_div_f64" => {
            let Value::Float(a, _) = &args[0] else {
                unreachable!("checker asked for a float")
            };
            let Value::Float(b, _) = &args[1] else {
                unreachable!("checker asked for a float")
            };
            Ok(Value::Float(a / b, 64))
        }
        "ieee_sqrt_f64" => {
            let Value::Float(x, _) = &args[0] else {
                unreachable!("checker asked for a float")
            };
            Ok(Value::Float(x.sqrt(), 64))
        }
        "parse_f64" => {
            let read = behind(&args[0])?;
            let Value::Str(text) = &read else {
                unreachable!("checker asked for a string")
            };
            match lang_trap::parse_f64_str(text) {
                Ok(v) => {
                    let number = Value::Float(v, 64);
                    Ok(Value::Opt(Opt::Some(Box::new(number))))
                }
                Err(why) => Ok(absent_at(why, at)),
            }
        }
        "stdin_byte" => {
            let read = INPUT.with(|given| {
                match &mut *given.borrow_mut() {
                    Some(text) => lang_trap::read_byte_from(text),
                    None => {
                        let mut input = std::io::stdin().lock();
                        lang_trap::read_byte_from(&mut input)
                    }
                }
            });
            match read {
                Ok(byte) => {
                    let byte = Value::Int(
                        i128::from(byte),
                        IntWidth::unsigned(8),
                    );
                    Ok(Value::Opt(Opt::Some(Box::new(byte))))
                }
                Err(why) => Ok(absent_at(why, at)),
            }
        }
        "stdin_char" => {
            let read = INPUT.with(|given| {
                match &mut *given.borrow_mut() {
                    Some(text) => lang_trap::read_char_from(text),
                    None => {
                        let mut input = std::io::stdin().lock();
                        lang_trap::read_char_from(&mut input)
                    }
                }
            });
            match read {
                Ok(c) => {
                    let inner =
                        Value::Opt(Opt::Some(Box::new(Value::Char(c))));
                    Ok(Value::Opt(Opt::Some(Box::new(inner))))
                }
                Err(Reason::EndOfInput) => {
                    Ok(absent_at(Reason::EndOfInput, at))
                }
                Err(why) => {
                    let inner = absent_at(why, at);
                    Ok(Value::Opt(Opt::Some(Box::new(inner))))
                }
            }
        }
        "write_text" => {
            let read = behind(&args[0])?;
            let Value::Str(text) = &read else {
                unreachable!("checker asked for a string")
            };
            out.text(text);
            Ok(Value::Unit)
        }
        "ewrite_text" => {
            let read = behind(&args[0])?;
            let Value::Str(text) = &read else {
                unreachable!("checker asked for a string")
            };
            out.err(text);
            Ok(Value::Unit)
        }
        "resource_bytes" => {
            let Value::Resource(limit) = &args[0] else {
                unreachable!("checker asked for a Resource")
            };
            Ok(Value::Int((*limit).max(0), IntWidth::signed(64)))
        }
        "pool_next_id" => {
            static NEXT: AtomicU64 = AtomicU64::new(1);
            let id = NEXT.fetch_add(1, Ordering::Relaxed);
            Ok(Value::Int(i128::from(id), IntWidth::unsigned(64)))
        }
        "stale_handle" => Ok(absent_at(Reason::StaleHandle, at)),
        other => unreachable!("checker skipped `{other}`"),
    }
}

fn show(v: &Value) -> String {
    show_with_depth(v, Depth::Top)
}

fn show_with_depth(v: &Value, depth: Depth) -> String {
    let mut out = String::new();
    let mut todo = vec![Shown::Value(v.clone(), depth)];
    while let Some(step) = todo.pop() {
        match step {
            Shown::Text(t) => out.push_str(&t),
            Shown::Value(v, depth) => {
                show_one(&v, depth, &mut out, &mut todo)
            }
        }
    }
    out
}

enum Shown {
    Value(Value, Depth),
    Text(String),
}

fn show_one(
    v: &Value,
    depth: Depth,
    out: &mut String,
    todo: &mut Vec<Shown>,
) {
    match v {
        Value::Bool(b) => out.push_str(&b.to_string()),
        Value::Int(v, _) => out.push_str(&v.to_string()),
        Value::Float(v, _) => out.push_str(&v.to_string()),
        Value::Dec(d) => out.push_str(&d.to_string()),
        Value::Char(c) if depth == Depth::Inside => {
            quoted(out, std::iter::once(*c), CHAR_QUOTE);
        }
        Value::Str(s) if depth == Depth::Inside => {
            quoted(out, s.chars(), STRING_QUOTE);
        }
        Value::Char(c) => out.push(*c),
        Value::Str(s) => out.push_str(s),
        Value::Resource(n) => out.push_str(&format!("bytes({n})")),
        Value::Cell { type_name, .. }
        | Value::Machine { type_name, .. } => {
            out.push_str(&format!("cell {type_name}"))
        }
        Value::Addr { type_name, addr } => {
            out.push_str(&format!("Addr<{type_name}>({addr})"))
        }
        Value::Arena(_) => out.push_str("arena"),
        Value::Span { .. } => out.push_str("view"),
        Value::Range {
            next, end, through, ..
        } => {
            if *through {
                out.push_str(&format!("{next}.."));
            } else {
                out.push_str(&format!("{next}..{end}"));
            }
        }
        Value::Variant {
            enum_name,
            variant,
            fields,
        } if fields.is_empty() => {
            out.push_str(&format!("{enum_name}::{variant}"));
        }
        Value::Variant {
            enum_name,
            variant,
            fields,
        } => {
            out.push_str(&format!("{enum_name}::{variant} {{ "));
            todo.push(Shown::Text(" }".to_string()));
            show_fields(fields, todo);
        }
        Value::Opt(Opt::Empty(_)) => out.push_str("empty"),
        Value::Cause(cause) => {
            out.push_str(&checked_types::shown(*cause))
        }
        Value::Opt(Opt::Some(v)) => {
            todo.push(Shown::Value((**v).clone(), depth));
        }
        Value::Map(pairs, _) => {
            let taken = pairs.borrow().clone();
            if taken.is_empty() {
                out.push_str("Map {}");
            } else {
                out.push_str("Map { ");
                todo.push(Shown::Text(" }".to_string()));
            }
            for (i, (k, v)) in taken.into_iter().enumerate().rev() {
                todo.push(Shown::Value(v, Depth::Inside));
                todo.push(Shown::Text(" = ".to_string()));
                todo.push(Shown::Value(k, Depth::Inside));
                if i > 0 {
                    todo.push(Shown::Text(", ".to_string()));
                }
            }
        }
        Value::List(items, _) => {
            let taken = items.borrow().clone();
            out.push('[');
            todo.push(Shown::Text("]".to_string()));
            for (i, x) in taken.into_iter().enumerate().rev() {
                todo.push(Shown::Value(x, Depth::Inside));
                if i > 0 {
                    todo.push(Shown::Text(", ".to_string()));
                }
            }
        }
        Value::Struct { type_name, fields } => {
            out.push_str(&format!("{type_name} {{ "));
            todo.push(Shown::Text(" }".to_string()));
            show_fields(fields, todo);
        }
        Value::Entity { type_name, fields } => {
            let taken = fields.borrow().clone();
            out.push_str(&format!("{type_name} {{ "));
            todo.push(Shown::Text(" }".to_string()));
            show_fields(&taken, todo);
        }
        Value::Function { .. } | Value::Nested(..) => {
            out.push_str("<function>")
        }
        Value::Unit => {}
        Value::Pinned(_) | Value::Ref(..) => {
            let shown = behind(v).unwrap_or(Value::Unit);
            todo.push(Shown::Value(shown, depth))
        }
        Value::Ptr { .. } => {
            let shown = pointed(v).unwrap_or(Value::Unit);
            todo.push(Shown::Value(shown, depth))
        }
    }
}

fn show_fields(fields: &[(String, Value)], todo: &mut Vec<Shown>) {
    for (i, (name, value)) in fields.iter().enumerate().rev() {
        todo.push(Shown::Value(value.clone(), Depth::Inside));
        let sep = if i > 0 { ", " } else { "" };
        todo.push(Shown::Text(format!("{sep}{name} = ")));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use lang_diagnostics::{Sink, SourceFile};
    use lang_lexer::Lexer;

    pub(super) fn build(src: &str) -> Program {
        let file = SourceFile::new(0, "проба", src);
        let mut sink = Sink::new();
        let tokens = Lexer::new(&file, &mut sink).tokenize();
        let program = lang_parser::parse(tokens, &mut sink);
        lang_check::check(&program, &mut sink);
        assert!(
            !sink.has_errors(),
            "не собралось: {:?}",
            sink.diagnostics()
        );
        program
    }

    pub(super) fn output(src: &str) -> Vec<String> {
        let program = build(src);
        let mut out: Vec<String> = Vec::new();
        run(&program, &mut out).expect("без аварий");
        out
    }

    #[test]
    fn hello_prints() {
        assert_eq!(
            output("main() { print(\"Привет\"); }"),
            vec!["Привет"]
        );
    }

    #[test]
    fn statements_run_in_order() {
        assert_eq!(
            output("main() { print(\"раз\"); print(\"два\"); }"),
            vec!["раз", "два"]
        );
    }
}

fn narrow(value: f64, bits: u32) -> f64 {
    if bits == 32 {
        value as f32 as f64
    } else {
        value
    }
}

fn retag(value: Value, ty: &TypeExpr, program: &Program) -> Value {
    let mut value = value;
    if let Some(inner) = ty.optional_inner() {
        return match value.take_opt() {
            Some(Opt::Some(held)) => Value::Opt(Opt::Some(Box::new(
                retag(*held, inner, program),
            ))),
            Some(empty) => Value::Opt(empty),
            None => value,
        };
    }
    if let Some([inner]) = container_args(ty, "List") {
        if let Value::List(items, old_type) = &value {
            let spelling = inner.to_string();
            if old_type.as_deref() == Some(&spelling) {
                return value;
            }
            let (items, old_type) =
                (Rc::clone(items), old_type.clone());
            let laid: Vec<Value> = items
                .borrow()
                .iter()
                .map(|v| retag(v.clone(), inner, program))
                .collect();
            *items.borrow_mut() = laid;
            let item_type = if concrete_type(inner, program) {
                Some(spelling)
            } else {
                old_type.or(Some(spelling))
            };
            return Value::List(items, item_type);
        }
        return value;
    }
    if let Some([k, v]) = container_args(ty, "Map") {
        if let Value::Map(pairs, old_types) = &value {
            let key_type = k.to_string();
            let value_type = format!(" {v}");
            if old_types.as_ref().is_some_and(|(old_k, old_v)| {
                old_k == &key_type && old_v == &value_type
            }) {
                return value;
            }
            let laid: Vec<(Value, Value)> = pairs
                .borrow()
                .iter()
                .map(|(a, b)| {
                    (retag(a.clone(), k, program), retag(b.clone(), v, program))
                })
                .collect();
            *pairs.borrow_mut() = laid;
            let types = match old_types.clone() {
                Some((old_k, old_v)) => (
                    if concrete_type(k, program) { key_type } else { old_k },
                    old_v,
                ),
                None => (key_type, value_type),
            };
            return Value::Map(pairs.clone(), Some(types));
        }
        return value;
    }
    match (&mut value, Ty::from_builtin(ty)) {
        (Value::Int(v, _), Some(Ty::Int(w))) => Value::Int(*v, w),
        (Value::Int(v, _), Some(Ty::Decimal)) => {
            Value::Dec(Decimal::from_int(*v))
        }
        (Value::Int(v, _), Some(Ty::Float(bits))) => {
            Value::Float(narrow(*v as f64, bits), bits)
        }
        (Value::Float(v, _), Some(Ty::Float(bits))) => {
            Value::Float(narrow(*v, bits), bits)
        }
        (Value::Struct { type_name, fields }, _) => {
            let type_name = std::mem::take(type_name);
            let fields = std::mem::take(fields);
            let layout = lang_check::Layout::new(program);
            let types = layout
                .resolve_expr(ty)
                .and_then(|ty| layout.field_types(&ty))
                .unwrap_or_default();
            let fields = fields
                .into_iter()
                .map(|(name, value)| {
                    let value = match types
                        .iter()
                        .find(|(field, _)| field == &name)
                    {
                        Some((_, ty)) => {
                            retag_spelling(value, &ty.name(), program)
                        }
                        None => value,
                    };
                    (name, value)
                })
                .collect();
            Value::Struct { type_name, fields }
        }
        (Value::Entity { fields, .. }, _) => {
            let cells = Rc::clone(fields);
            let layout = lang_check::Layout::new(program);
            let types = layout
                .resolve_expr(ty)
                .and_then(|ty| layout.field_types(&ty))
                .unwrap_or_default();
            for (name, slot) in cells.borrow_mut().iter_mut() {
                let scalar =
                    matches!(slot, Value::Int(..) | Value::Float(..));
                let ty = types.iter().find(|(f, _)| f == name);
                let Some((_, ty)) = ty.filter(|_| scalar) else {
                    continue;
                };
                let old = std::mem::replace(slot, Value::Unit);
                *slot = retag_spelling(old, &ty.name(), program);
            }
            value
        }
        _ => value,
    }
}

fn retag_spelling(value: Value, spelling: &str, program: &Program) -> Value {
    match lang_tree::parse_canonical(spelling) {
        Some(ty) => retag(value, &ty, program),
        None => value,
    }
}

fn concrete_type(ty: &TypeExpr, program: &Program) -> bool {
    Ty::from_builtin(ty).is_some()
        || ty.plain_name().is_some_and(|name| {
            program.types.iter().any(|d| d.name == name)
        })
        || container_args(ty, "List")
            .is_some_and(|[inner]| concrete_type(inner, program))
}

fn container_args<'a, const N: usize>(
    ty: &'a TypeExpr,
    outer: &str,
) -> Option<&'a [TypeExpr; N]> {
    let TypeExprKind::Named { name, args, .. } = &ty.ungrouped().kind else {
        return None;
    };
    if name != outer {
        return None;
    }
    args.as_slice().try_into().ok()
}

fn convert(owner: Value, to: Numeric) -> Value {
    let from = match owner {
        Value::Int(_, w) => Numeric::Int {
            bits: w.bits,
            signed: w.signed,
        },
        Value::Float(_, bits) => Numeric::Float(bits),
        _ => Numeric::Decimal,
    };
    match (to.holds(from), converted(owner, to)) {
        (true, Some(v)) => v,
        (false, Some(v)) => Value::Opt(Opt::Some(Box::new(v))),
        (false, None) => absent(Reason::ArithmeticOverflow),
        (true, None) => unreachable!("a sure conversion failed"),
    }
}

fn converted(owner: Value, to: Numeric) -> Option<Value> {
    match to {
        Numeric::Int { bits, signed } => {
            let n = match owner {
                Value::Int(v, _) => v,
                Value::Float(v, _) => {
                    let cut = v.trunc();
                    let edge = 2f64.powi(127);
                    if !(cut >= -edge && cut < edge) {
                        return None;
                    }
                    cut as i128
                }
                Value::Dec(d) => {
                    let (units, scale) = d.parts();
                    units / 10i128.pow(scale)
                }
                _ => unreachable!("checker saw a number"),
            };
            let fits = match (signed, bits) {
                (true, 128) => true,
                (true, _) => {
                    let half = 1i128 << (bits - 1);
                    -half <= n && n < half
                }
                (false, _) => 0 <= n && n < 1i128 << bits,
            };
            fits.then_some(Value::Int(n, IntWidth { bits, signed }))
        }
        Numeric::Float(bits) => {
            let v = match owner {
                Value::Int(v, w) if w.bits == 128 => wide_to_f64(v),
                Value::Int(v, _) => v as f64,
                Value::Float(v, _) => v,
                Value::Dec(d) => {
                    let (units, scale) = d.parts();
                    wide_to_f64(units) / wide_to_f64(10i128.pow(scale))
                }
                _ => unreachable!("checker saw a number"),
            };
            let r = narrow(v, bits);
            (!(v.is_finite() && r.is_infinite()))
                .then_some(Value::Float(r, bits))
        }
        Numeric::Decimal => match owner {
            Value::Int(v, _) => Some(Value::Dec(Decimal::from_int(v))),
            _ => unreachable!("checker allows only integers"),
        },
    }
}

fn wide_to_f64(n: i128) -> f64 {
    match i64::try_from(n) {
        Ok(small) => small as f64,
        Err(_) => {
            let hi = (n >> 64) as i64 as f64;
            hi * 2f64.powi(64) + n as u64 as f64
        }
    }
}

fn eval_binary(
    program: &Program,
    op: BinOp,
    left: &Expr,
    right: &Expr,
    env: &mut Vec<Scope>,
    out: &mut dyn Output,
    depth: u32,
) -> Outcome<Value> {
    let l = eval(program, left, env, out, depth)?;
    if let (BinOp::And, Value::Bool(false)) = (op, &l) {
        return Ok(Value::Bool(false));
    }
    if let (BinOp::Or, Value::Bool(true)) = (op, &l) {
        return Ok(Value::Bool(true));
    }
    binary(op, l, eval(program, right, env, out, depth)?)
}

fn eval_chain(
    program: &Program,
    first: &Expr,
    rest: &[(BinOp, Expr)],
    env: &mut Vec<Scope>,
    out: &mut dyn Output,
    depth: u32,
) -> Outcome<Value> {
    let mut prev = eval(program, first, env, out, depth)?;
    for (op, next) in rest {
        let value = eval(program, next, env, out, depth)?;
        let Value::Bool(ok) = binary(*op, prev, value.clone())? else {
            unreachable!("comparison yields bool");
        };
        if !ok {
            return Ok(Value::Bool(false));
        }
        prev = value;
    }
    Ok(Value::Bool(true))
}

use lang_trap::{Cause, Reason};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Internal {
    UnresolvedBinding,
    ConstBudgetExhausted,
}

impl Internal {
    pub const fn name(self) -> &'static str {
        match self {
            Internal::UnresolvedBinding => "UnresolvedBinding",
            Internal::ConstBudgetExhausted => {
                "ConstBudgetExhausted"
            }
        }
    }

    pub const fn code(self) -> &'static str {
        match self {
            Internal::UnresolvedBinding => codes::I1001.text(),
            Internal::ConstBudgetExhausted => codes::E9002.text(),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum Detail {
    #[default]
    None,
    Pair(i128, i128),
    Literal(Span),
    Arena(Span),
    Said(u32),
}

thread_local! {
    static SAID: RefCell<Vec<String>> = const { RefCell::new(Vec::new()) };
}

fn said_index(text: &str) -> u32 {
    SAID.with(|s| {
        let mut s = s.borrow_mut();
        s.push(text.to_string());
        (s.len() - 1) as u32
    })
}

pub fn said(index: u32) -> String {
    SAID.with(|s| s.borrow().get(index as usize).cloned().unwrap_or_default())
}

#[derive(Debug, Clone, Copy)]
pub struct Fault {
    reason: Option<Reason>,
    internal: Option<Internal>,
    site: Option<Span>,
    detail: Detail,
    because: Option<u32>,
}

impl PartialEq for Fault {
    fn eq(&self, other: &Fault) -> bool {
        self.reason == other.reason && self.internal == other.internal
    }
}

impl Eq for Fault {}

#[allow(non_upper_case_globals)]
impl Fault {
    pub const UnresolvedBinding: Fault =
        Fault::inside(Internal::UnresolvedBinding);
    pub const ArithmeticOverflow: Fault =
        Fault::named(Reason::ArithmeticOverflow);
    pub const DivisionByZero: Fault =
        Fault::named(Reason::DivisionByZero);
    pub const StackLimitExceeded: Fault =
        Fault::named(Reason::StackLimitExceeded);
    pub const IndexOutOfBounds: Fault =
        Fault::named(Reason::IndexOutOfBounds);
    pub const KeyNotFound: Fault = Fault::named(Reason::KeyNotFound);
    pub const ArenaExhausted: Fault =
        Fault::named(Reason::ArenaExhausted);
    pub const ArenaSizeUnknown: Fault =
        Fault::named(Reason::ArenaSizeUnknown);
    pub const EscapedArena: Fault = Fault::named(Reason::EscapedArena);
    pub const CellBusy: Fault = Fault::named(Reason::CellBusy);
    pub const CellStopped: Fault = Fault::named(Reason::CellStopped);
    pub const ExpectationFailed: Fault =
        Fault::named(Reason::ExpectationFailed);
    pub const ConstBudgetExhausted: Fault =
        Fault::inside(Internal::ConstBudgetExhausted);
    pub const CollectionModifiedDuringIteration: Fault =
        Fault::named(Reason::CollectionModifiedDuringIteration);

    pub const ALL: &[Fault] = &[
        Fault::UnresolvedBinding,
        Fault::ArithmeticOverflow,
        Fault::DivisionByZero,
        Fault::StackLimitExceeded,
        Fault::IndexOutOfBounds,
        Fault::KeyNotFound,
        Fault::ArenaExhausted,
        Fault::ArenaSizeUnknown,
        Fault::EscapedArena,
        Fault::CellBusy,
        Fault::CellStopped,
        Fault::ConstBudgetExhausted,
        Fault::CollectionModifiedDuringIteration,
        Fault::ExpectationFailed,
    ];

    pub fn from_reason(reason: Reason) -> Option<Fault> {
        if !reason.channel().is_trap() {
            return None;
        }
        Some(Fault::named(reason))
    }

    const fn named(reason: Reason) -> Fault {
        Fault {
            reason: Some(reason),
            internal: None,
            site: None,
            detail: Detail::None,
            because: None,
        }
    }

    const fn inside(internal: Internal) -> Fault {
        Fault {
            reason: None,
            internal: Some(internal),
            site: None,
            detail: Detail::None,
            because: None,
        }
    }

    pub fn reason(&self) -> Option<Reason> {
        self.reason
    }

    pub fn internal(&self) -> Option<Internal> {
        self.internal
    }

    pub fn site(&self) -> Option<Span> {
        self.site
    }

    pub fn detail(&self) -> Detail {
        self.detail
    }

    pub fn located(self, span: Span) -> Fault {
        if self.site.is_some() {
            return self;
        }
        Fault {
            site: Some(span),
            ..self
        }
    }

    pub fn with_detail(self, detail: Detail) -> Fault {
        Fault { detail, ..self }
    }

    pub fn because(self, cause: Cause) -> Fault {
        let said = said_index(&checked_types::shown(cause));
        Fault {
            because: Some(said),
            ..self
        }
    }

    pub fn because_said(&self) -> Option<String> {
        self.because.map(said)
    }

    pub fn code(&self) -> &'static str {
        if let Some(internal) = self.internal {
            return internal.code();
        }
        match self.reason {
            Some(reason) => reason.id(),
            None => codes::I1004.text(),
        }
    }

    pub fn name(&self) -> &'static str {
        if let Some(internal) = self.internal {
            return internal.name();
        }
        match self.reason {
            Some(reason) => reason.name(),
            None => "UnknownFault",
        }
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum Escape {
    Fault(Fault),
    Broken(Span),
    Left(Flow),
}

impl From<Fault> for Escape {
    fn from(f: Fault) -> Escape {
        Escape::Fault(f)
    }
}

impl Escape {
    fn located(self, span: Span) -> Escape {
        match self {
            Escape::Fault(fault) => {
                Escape::Fault(fault.located(span))
            }
            other => other,
        }
    }

    pub fn name(&self) -> String {
        match self {
            Escape::Fault(f) => f.name().to_string(),
            Escape::Broken(_) => "mismatch".to_string(),
            Escape::Left(_) => "exit from the body".to_string(),
        }
    }
}

type Outcome<T> = Result<T, Escape>;

#[cfg(test)]
mod fault_tests {
    use super::*;
    use lang_trap::Channel;

    #[test]
    fn every_fault_has_reason() {
        for fault in Fault::ALL {
            match fault.reason() {
                Some(reason) => {
                    assert!(fault.internal().is_none());
                    assert!(
                        reason.channel().is_trap(),
                        "{reason:?} не бывает аварией"
                    );
                    assert_eq!(fault.code(), reason.id());
                    assert_eq!(fault.name(), reason.name());
                }
                None => {
                    assert!(fault.internal().is_some());
                    let code = fault.code();
                    assert!(
                        code.starts_with('I') || code.starts_with('E'),
                        "{code}"
                    );
                }
            }
        }
    }

    #[test]
    fn a_cause_only_reason_never_becomes_a_fault() {
        for reason in Reason::ALL {
            let made = Fault::from_reason(*reason);
            assert_eq!(
                made.is_some(),
                reason.channel().is_trap(),
                "{reason:?}"
            );
            assert_eq!(
                made.is_none(),
                reason.channel() == Channel::Cause,
                "{reason:?}"
            );
        }
    }

    #[test]
    fn a_fault_keeps_the_innermost_expression() {
        let src = "main() { x as i8 = 127; x + 1~; }";
        let program = super::tests::build(src);
        let mut out: Vec<String> = Vec::new();
        let why = run(&program, &mut out).expect_err("переполнение");
        let Escape::Fault(fault) = why else {
            panic!("не авария: {why:?}");
        };
        assert_eq!(fault.reason(), Some(Reason::ArithmeticOverflow));
        let site = fault.site().expect("место названо");
        assert_eq!(
            &src[site.start as usize..site.end as usize],
            "x + 1"
        );
    }
}

fn unary(op: UnOp, value: Value) -> Outcome<Value> {
    match (op, value) {
        (UnOp::Neg, Value::Int(v, w)) => {
            let r =
                v.checked_neg().ok_or(Fault::ArithmeticOverflow)?;
            fit(r, w)
        }
        (UnOp::Neg, Value::Float(v, bits)) => {
            Ok(Value::Float(-v, bits))
        }
        (UnOp::Neg, Value::Dec(d)) => Ok(Value::Dec(
            Decimal::from_int(0)
                .sub(d)
                .ok_or(Fault::ArithmeticOverflow)?,
        )),
        (UnOp::Not, Value::Bool(b)) => Ok(Value::Bool(!b)),
        (UnOp::Deref, value @ Value::Ptr { .. }) => Ok(pointed(&value)?),
        _ => unreachable!("checker would not allow this operation"),
    }
}

enum RawStep<'a> {
    Field(&'a str),
    Index(&'a Expr),
}

fn place_steps(place: &Expr) -> (&Expr, Vec<RawStep<'_>>) {
    let mut steps = Vec::new();
    let mut root = place;
    loop {
        match &root.kind {
            ExprKind::Member { base, name, .. } => {
                steps.push(RawStep::Field(name));
                root = base;
            }
            ExprKind::Index { base, at } => {
                steps.push(RawStep::Index(at));
                root = base;
            }
            _ => break,
        }
    }
    steps.reverse();
    (root, steps)
}

fn place_path<'a>(
    program: &Program,
    place: &'a Expr,
    env: &mut Vec<Scope>,
    out: &mut dyn Output,
    depth: u32,
) -> Outcome<(&'a Expr, Vec<Place>)> {
    let (root, raw) = place_steps(place);
    let mut steps = Vec::with_capacity(raw.len());
    for step in raw {
        steps.push(match step {
            RawStep::Field(name) => Place::Field(name.to_string()),
            RawStep::Index(at) => {
                Place::Index(eval(program, at, env, out, depth)?)
            }
        });
    }
    Ok((root, steps))
}

fn address_of(
    program: &Program,
    op: UnOp,
    place: &Expr,
    env: &mut Vec<Scope>,
    out: &mut dyn Output,
    depth: u32,
) -> Outcome<Value> {
    let (root, steps) = place_path(program, place, env, out, depth)?;
    match &root.kind {
        ExprKind::Name(name) => {
            let slot = env
                .iter_mut()
                .rev()
                .find_map(|s| s.get_mut(name))
                .expect("checker found this name");
            if let (UnOp::Addr, Value::Cell { type_name, addr }) =
                (op, &*slot)
                && steps.is_empty()
            {
                return Ok(Value::Addr {
                    type_name: type_name.clone(),
                    addr: *addr,
                });
            }
            let at = match slot {
                Value::Pinned(at) => Rc::clone(at),
                held => {
                    let at = Rc::new(RefCell::new(held.clone()));
                    *held = Value::Pinned(Rc::clone(&at));
                    at
                }
            };
            reach(&at.borrow(), &steps)?;
            Ok(Value::Ptr {
                at,
                path: Rc::new(steps),
            })
        }
        ExprKind::Unary {
            op: UnOp::Deref,
            value,
        } => {
            let inner = eval(program, value, env, out, depth)?;
            let Value::Ptr { at, path, .. } = &inner else {
                unreachable!("checker saw a pointer under `*`")
            };
            let mut whole = path.as_ref().clone();
            whole.extend(steps);
            reach(&at.borrow(), &whole)?;
            Ok(Value::Ptr {
                at: Rc::clone(at),
                path: Rc::new(whole),
            })
        }
        _ => unreachable!("checker made a pointer only to a place"),
    }
}

fn binary(op: BinOp, left: Value, right: Value) -> Outcome<Value> {
    use BinOp::*;
    let (left, right) = match (left, right) {
        (Value::Dec(a), Value::Int(b, _)) => {
            (Value::Dec(a), Value::Dec(Decimal::from_int(b)))
        }
        (Value::Int(a, _), Value::Dec(b)) => {
            (Value::Dec(Decimal::from_int(a)), Value::Dec(b))
        }
        (Value::Float(a, bits), Value::Int(b, _)) => (
            Value::Float(a, bits),
            Value::Float(narrow(b as f64, bits), bits),
        ),
        (Value::Int(a, _), Value::Float(b, bits)) => (
            Value::Float(narrow(a as f64, bits), bits),
            Value::Float(b, bits),
        ),
        pair => pair,
    };
    if is_comparison(op) {
        return Ok(Value::Bool(compare(op, &left, &right)?));
    }
    match (left, right) {
        (Value::Int(a, w), Value::Int(b, _)) => int_op(op, a, b, w),
        (Value::Float(a, bits), Value::Float(b, _)) => {
            float_op(op, a, b, bits)
        }
        (Value::Dec(a), Value::Dec(b)) => {
            let r = match op {
                Add => a.add(b),
                Sub => a.sub(b),
                Mul => a.mul(b),
                Div => {
                    if b.is_zero() {
                        return Err(Fault::DivisionByZero.into());
                    }
                    a.div(b)
                }
                Rem => {
                    if b.is_zero() {
                        return Err(Fault::DivisionByZero.into());
                    }
                    a.rem(b)
                }
                _ => unreachable!("checker would not allow it"),
            };
            Ok(Value::Dec(r.ok_or(Fault::ArithmeticOverflow)?))
        }
        (Value::Bool(a), Value::Bool(b)) => {
            Ok(Value::Bool(match op {
                And => a && b,
                Or => a || b,
                _ => unreachable!("checker would not allow it"),
            }))
        }
        _ => unreachable!("checker would not allow these operands"),
    }
}

fn int_op(op: BinOp, a: i128, b: i128, w: IntWidth) -> Outcome<Value> {
    use BinOp::*;
    let r = match op {
        Add => a.checked_add(b),
        Sub => a.checked_sub(b),
        Mul => a.checked_mul(b),
        Div | Rem => {
            if b == 0 {
                return Err(Fault::DivisionByZero.into());
            }
            if op == Div {
                a.checked_div(b)
            } else {
                Some(a.wrapping_rem(b))
            }
        }
        Shl | Shr => {
            if b < 0 || b >= w.bits as i128 {
                return Err(Fault::ArithmeticOverflow.into());
            }
            if op == Shl {
                a.checked_shl(b as u32).filter(|r| r >> b == a)
            } else {
                a.checked_shr(b as u32)
            }
        }
        BitAnd => Some(a & b),
        BitXor => Some(a ^ b),
        BitOr => Some(a | b),
        _ => unreachable!("checker would not allow it"),
    };
    fit(r.ok_or(Fault::ArithmeticOverflow)?, w)
}

fn float_op(op: BinOp, a: f64, b: f64, bits: u32) -> Outcome<Value> {
    use BinOp::*;
    if matches!(op, Div | Rem) && b == 0.0 {
        return Err(Fault::DivisionByZero.into());
    }
    let r = match op {
        Add => a + b,
        Sub => a - b,
        Mul => a * b,
        Div => a / b,
        Rem => a % b,
        _ => unreachable!("checker would not allow it"),
    };
    let r = narrow(r, bits);
    if !r.is_finite() && a.is_finite() && b.is_finite() {
        return Err(Fault::ArithmeticOverflow.into());
    }
    Ok(Value::Float(r, bits))
}

fn fit(value: i128, w: IntWidth) -> Outcome<Value> {
    if w.holds(value) {
        Ok(Value::Int(value, w))
    } else {
        Err(Fault::ArithmeticOverflow.into())
    }
}

pub fn same(left: &Value, right: &Value) -> bool {
    checked_same(left, right).unwrap_or(false)
}

pub fn checked_same(left: &Value, right: &Value) -> Outcome<bool> {
    let mut todo = vec![(left.clone(), right.clone())];
    while let Some((a, b)) = todo.pop() {
        if !same_one(&a, &b, &mut todo)? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn same_one(
    left: &Value,
    right: &Value,
    todo: &mut Vec<(Value, Value)>,
) -> Outcome<bool> {
    Ok(match (left, right) {
        (Value::Int(a, _), Value::Int(b, _)) => a == b,
        (Value::Int(a, _), Value::Dec(b))
        | (Value::Dec(b), Value::Int(a, _)) => Decimal::from_int(*a)
            .checked_eq(*b)
            .ok_or(Fault::ArithmeticOverflow)?,
        (Value::Int(a, _), Value::Float(b, bits))
        | (Value::Float(b, bits), Value::Int(a, _)) => {
            narrow(*a as f64, *bits) == *b
        }
        (Value::List(a, _), Value::List(b, _)) => {
            let (x, y) = (a.borrow().clone(), b.borrow().clone());
            if x.len() != y.len() {
                return Ok(false);
            }
            for (x, y) in x.into_iter().zip(y).rev() {
                todo.push((x, y));
            }
            true
        }
        (Value::Map(a, _), Value::Map(b, _)) => {
            let (x, y) = (a.borrow().clone(), b.borrow().clone());
            if x.len() != y.len() {
                return Ok(false);
            }
            for (k, v) in x.into_iter().rev() {
                let mut found = None;
                for (k2, v2) in &y {
                    if checked_same(&k, k2)? {
                        found = Some(v2.clone());
                        break;
                    }
                }
                let Some(v2) = found else {
                    return Ok(false);
                };
                todo.push((v, v2));
            }
            true
        }
        (
            Value::Entity {
                type_name: an,
                fields: af,
            },
            Value::Entity {
                type_name: bn,
                fields: bf,
            },
        ) => {
            if an != bn {
                return Ok(false);
            }
            let (x, y) = (af.borrow().clone(), bf.borrow().clone());
            same_fields(&x, &y, todo)
        }
        (
            Value::Cell { addr: a, .. },
            Value::Cell { addr: b, .. },
        )
        | (
            Value::Addr { addr: a, .. },
            Value::Addr { addr: b, .. },
        )
        | (
            Value::Machine { addr: a, .. },
            Value::Machine { addr: b, .. },
        ) => a == b,
        (
            Value::Struct {
                type_name: an,
                fields: af,
            },
            Value::Struct {
                type_name: bn,
                fields: bf,
            },
        ) => an == bn && same_fields(af, bf, todo),
        (
            Value::Variant {
                enum_name: ae,
                variant: av,
                fields: af,
            },
            Value::Variant {
                enum_name: be,
                variant: bv,
                fields: bf,
            },
        ) => ae == be && av == bv && same_fields(af, bf, todo),
        (Value::Opt(Opt::Some(a)), Value::Opt(Opt::Some(b))) => {
            todo.push(((**a).clone(), (**b).clone()));
            true
        }
        (Value::Opt(Opt::Empty(_)), Value::Opt(Opt::Empty(_))) => true,
        (Value::Bool(a), Value::Bool(b)) => a == b,
        (Value::Char(a), Value::Char(b)) => a == b,
        (Value::Str(a), Value::Str(b)) => a == b,
        (Value::Dec(a), Value::Dec(b)) => {
            a.checked_eq(*b).ok_or(Fault::ArithmeticOverflow)?
        }
        (Value::Float(a, _), Value::Float(b, _)) => a == b,
        (Value::Resource(a), Value::Resource(b)) => a == b,
        (Value::Unit, Value::Unit) => true,
        (
            Value::Range {
                next: an,
                end: ae,
                through: at,
                ..
            },
            Value::Range {
                next: bn,
                end: be,
                through: bt,
                ..
            },
        ) => an == bn && ae == be && at == bt,
        (
            Value::Ptr {
                at: aat,
                path: apath,
                ..
            },
            Value::Ptr {
                at: bat,
                path: bpath,
                ..
            },
        ) => Rc::ptr_eq(aat, bat) && apath == bpath,
        (
            Value::Span {
                store: a,
                from: af,
                len: al,
                ..
            },
            Value::Span {
                store: b,
                from: bf,
                len: bl,
                ..
            },
        ) => {
            if !Rc::ptr_eq(a, b) || al != bl {
                false
            } else if af == bf {
                true
            } else if *al > 0 {
                false
            } else {
                let s = a.borrow();
                let (lo, hi) = if af < bf { (*af, *bf) } else { (*bf, *af) };
                s.types[lo..hi].iter().all(|ty| {
                    matches!(ty, Ty::Str)
                        || matches!(
                            ty,
                            Ty::Optional(inner) if matches!(**inner, Ty::Str)
                        )
                })
            }
        }
        _ => false,
    })
}

fn same_fields(
    a: &[(String, Value)],
    b: &[(String, Value)],
    todo: &mut Vec<(Value, Value)>,
) -> bool {
    if a.len() != b.len()
        || a.iter().zip(b).any(|((an, _), (bn, _))| an != bn)
    {
        return false;
    }
    for ((_, av), (_, bv)) in a.iter().zip(b).rev() {
        todo.push((av.clone(), bv.clone()));
    }
    true
}

fn pair_index(
    items: &[(Value, Value)],
    key: &Value,
) -> Outcome<Option<usize>> {
    for (index, (candidate, _)) in items.iter().enumerate() {
        if checked_same(candidate, key)? {
            return Ok(Some(index));
        }
    }
    Ok(None)
}

fn is_comparison(op: BinOp) -> bool {
    use BinOp::*;
    matches!(op, Eq | Ne | Lt | Le | Gt | Ge)
}

fn order(
    left: &Value,
    right: &Value,
) -> Outcome<Option<std::cmp::Ordering>> {
    Ok(match (left, right) {
        (Value::Int(a, _), Value::Int(b, _)) => a.partial_cmp(b),
        (Value::Float(a, _), Value::Float(b, _)) => a.partial_cmp(b),
        (Value::Dec(a), Value::Dec(b)) => {
            Some(a.partial_cmp(b).ok_or(Fault::ArithmeticOverflow)?)
        }
        (Value::Char(a), Value::Char(b)) => a.partial_cmp(b),
        (Value::Str(a), Value::Str(b)) => a.partial_cmp(b),
        (Value::Bool(a), Value::Bool(b)) => a.partial_cmp(b),
        _ => None,
    })
}

fn compare(op: BinOp, left: &Value, right: &Value) -> Outcome<bool> {
    use BinOp::*;
    match op {
        Eq => return checked_same(left, right),
        Ne => return Ok(!checked_same(left, right)?),
        _ => {}
    }
    let Some(ord) = order(left, right)? else {
        return Ok(false);
    };
    use std::cmp::Ordering::*;
    Ok(match op {
        Lt => ord == Less,
        Le => ord != Greater,
        Gt => ord == Greater,
        Ge => ord != Less,
        _ => unreachable!("only comparisons reach here"),
    })
}

#[cfg(test)]
mod value_tests {
    use super::tests::{build, output};
    use super::*;

    fn fault(src: &str) -> Fault {
        const ROOM: usize = 64 * 1024 * 1024;
        let program = build(src);
        std::thread::scope(|s| {
            std::thread::Builder::new()
                .stack_size(ROOM)
                .spawn_scoped(s, || {
                    let mut out: Vec<String> = Vec::new();
                    match run(&program, &mut out)
                        .expect_err("ожидалась авария")
                    {
                        Escape::Fault(f) => f,
                        other => panic!(
                            "ожидалась авария, а получено {other:?}"
                        ),
                    }
                })
                .expect("поток прогона")
                .join()
                .expect("прогон не паникует")
        })
    }
    #[test]
    fn arithmetic_and_substitution() {
        assert_eq!(
            output(
                "main() { a as int = 2; b as int = 3;
                    print(\"{a + b * 4}\"); }"
            ),
            vec!["14"]
        );
    }

    #[test]
    fn a_number_equals_itself_at_any_width() {
        assert_eq!(
            output(
                "main() { a as i8 = 1;
                             print(\"{a == 1} {a != 1}\"); }"
            ),
            vec!["true false"]
        );
        assert_eq!(
            output(
                "main() { a as i8 = 1;
                             print(match a { 1 => \"один\",
                                             _ => \"другое\" }); }"
            ),
            vec!["один"]
        );
        assert_eq!(
            output(
                "main() { xs as List<i8> = [1, 2];
                             ys as List<i8> = [1, 2];
                             print(\"{xs == ys}\"); }"
            ),
            vec!["true"]
        );
    }

    #[test]
    fn width_reaches_places_and_fields() {
        assert_eq!(
            fault(
                "main() { xs as List<i8> = [127];
                            print(\"{xs[0] + 1}\"); }"
            ),
            Fault::ArithmeticOverflow
        );
        assert_eq!(
            fault(
                "struct P { n as i8; }
                   main() { p as P = P { n = 127 };
                            print(\"{p.n + 1}\"); }"
            ),
            Fault::ArithmeticOverflow
        );
    }

    #[test]
    fn a_whole_number_in_a_fractional_place_becomes_fractional() {
        assert_eq!(
            output(
                "main() { f as float = 1;
                             print(\"{f + 0.5}\"); }"
            ),
            vec!["1.5"]
        );
    }

    #[test]
    fn a_decimal_and_a_whole_number_compare() {
        assert_eq!(
            output(
                "main() { a as decimal = 1;
                             print(\"{a == 1} {a < 2} {a >= 1}\"); }"
            ),
            vec!["true true true"]
        );
    }

    #[test]
    fn an_impossible_alignment_is_a_fault_not_a_crash() {
        assert_eq!(
            fault(
                "main() {
                 big as decimal =
                     170141183460469231731687303715884105727d;
                 small as decimal = 0.1d;
                 print(\"{big < small}\");
                 }"
            ),
            Fault::ArithmeticOverflow
        );
    }

    #[test]
    fn a_decimal_remainder_takes_the_sign_of_the_dividend() {
        assert_eq!(
            output(
                "main() { print(\"{5.0d % 2.0d} {-7.5d % 2.0d}\"); }"
            ),
            vec!["1.00 -1.50"]
        );
        assert_eq!(
            fault("main() { print(\"{5.0d % 0.0d}\"); }"),
            Fault::DivisionByZero
        );
    }

    #[test]
    fn the_lowest_number_is_reachable() {
        assert_eq!(
            output(
                "main() { a as i128 =
                        -170141183460469231731687303715884105728;
                    print(\"{a}\"); }"
            ),
            vec!["-170141183460469231731687303715884105728"]
        );
    }

    #[test]
    fn division_rounds_away_from_zero_on_both_sides() {
        assert_eq!(
            output(
                "main() { print(\"{-2.0d / 3.0d} {2.0d / 3.0d}\"); }"
            ),
            vec!["-0.666666667 0.666666667"]
        );
        assert_eq!(
            output("main() { print(\"{2.0d / -3.0d}\"); }"),
            vec!["-0.666666667"]
        );
    }

    #[test]
    fn a_narrow_float_counts_narrowly() {
        assert_eq!(
            output(
                "main() { a as f32 = 0.1;
                             b as f64 = 0.1;
                             print(\"{a + a + a}\");
                             print(\"{b + b + b}\"); }"
            ),
            vec!["0.30000001192092896", "0.30000000000000004"]
        );
        assert_eq!(
            output(
                "main() { d as f32 = 16777217.0; print(\"{d}\"); }"
            ),
            vec!["16777216"]
        );
    }

    #[test]
    fn a_left_shift_loses_no_bits() {
        assert_eq!(
            fault("main() { a as i128 = 1; print(\"{a << 127}\"); }"),
            Fault::ArithmeticOverflow
        );
        assert_eq!(
            fault("main() { a as i128 = 2; print(\"{a << 127}\"); }"),
            Fault::ArithmeticOverflow
        );
        assert_eq!(
            output("main() { a as int = 1; print(\"{a << 10}\"); }"),
            vec!["1024"]
        );
    }

    #[test]
    fn overflow_is_a_fault_not_a_wrap() {
        assert_eq!(
            fault(
                "main() { a as i8 = 127; b as i8 = a + 1;
                   print(\"{b}\"); }"
            ),
            Fault::ArithmeticOverflow
        );
        assert_eq!(
            fault(
                "main() { a as u8 = 0; b as u8 = a - 1;
                   print(\"{b}\"); }"
            ),
            Fault::ArithmeticOverflow
        );
    }

    #[test]
    fn division_by_zero_is_a_fault() {
        assert_eq!(
            fault(
                "main() { a as int = 1; b as int = 0;
                   print(\"{a / b}\"); }"
            ),
            Fault::DivisionByZero
        );
    }

    #[test]
    fn width_travels_with_the_value() {
        assert_eq!(
            output(
                "main() { a as i32 = 127; b as i32 = a + 1;
                    print(\"{b}\"); }"
            ),
            vec!["128"]
        );
    }

    #[test]
    fn decimal_is_exact() {
        assert_eq!(
            output(
                "main() { a as decimal = 0.10d;
                    b as decimal = 0.20d; print(\"{a + b}\"); }"
            ),
            vec!["0.30"]
        );
        assert_eq!(
            output("main() { a as decimal = 1; print(\"{a}\"); }"),
            vec!["1.00"]
        );
        assert_eq!(
            output(
                "main() { p as decimal = 19.99d;
                    print(\"{p * 3}\"); }"
            ),
            vec!["59.97"]
        );
    }

    #[test]
    fn comparison_chain_evaluates_the_middle_once() {
        assert_eq!(
            output(
                "main() { i as int = 5; n as int = 9;
                    print(\"{0 <= i < n}\"); }"
            ),
            vec!["true"]
        );
        assert_eq!(
            output(
                "main() { i as int = 9; n as int = 9;
                    print(\"{0 <= i < n}\"); }"
            ),
            vec!["false"]
        );
    }

    #[test]
    fn logic_short_circuits() {
        assert_eq!(
            output(
                "main() { a as int = 0;
                    print(\"{false && 1 / a > 0}\"); }"
            ),
            vec!["false"]
        );
    }

    #[test]
    fn shift_beyond_the_width_is_a_fault() {
        assert_eq!(
            fault(
                "main() { a as i8 = 1; b as i8 = a << 8;
                   print(\"{b}\"); }"
            ),
            Fault::ArithmeticOverflow
        );
    }

    #[test]
    fn float_overflow_is_a_fault_not_infinity() {
        assert_eq!(
            fault(
                "main() { a as f32 = 100000000000000000000.0;
                          print(\"{a * a}\"); }"
            ),
            Fault::ArithmeticOverflow
        );
        assert_eq!(
            output(
                "main() { a as f64 = 100000000000000000000.0;
                          print(\"{a * a}\"); }"
            ),
            vec!["10000000000000000000000000000000000000000"]
        );
        assert_eq!(
            fault(
                "main() { a as f64 = 100000000000000000000.0;
                          b as f64 = a * a;
                          c as f64 = b * b;
                          d as f64 = c * c;
                          print(\"{d * d}\"); }"
            ),
            Fault::ArithmeticOverflow
        );
    }

    #[test]
    fn float_division_by_zero_is_a_fault() {
        assert_eq!(
            fault(
                "main() { z as float = 0.0;
                          print(\"{1.0 / z}\"); }"
            ),
            Fault::DivisionByZero
        );
        assert_eq!(
            fault(
                "main() { z as float = 0.0;
                          print(\"{0.0 / z}\"); }"
            ),
            Fault::DivisionByZero
        );
        assert_eq!(
            fault(
                "main() { z as float = 0.0;
                          print(\"{1.0 % z}\"); }"
            ),
            Fault::DivisionByZero
        );
    }

    #[test]
    fn a_non_finite_argument_travels_without_a_fault() {
        let got = float_op(BinOp::Add, f64::NAN, 1.0, 64);
        assert!(
            matches!(got, Ok(Value::Float(v, 64)) if v.is_nan()),
            "не-число обязано пройти насквозь: {got:?}"
        );
        let got = float_op(BinOp::Mul, f64::INFINITY, 2.0, 64);
        assert!(
            matches!(
                got,
                Ok(Value::Float(v, 64)) if v == f64::INFINITY
            ),
            "бесконечность обязана пройти насквозь: {got:?}"
        );
        let nan = Value::Float(f64::NAN, 64);
        let one = Value::Float(1.0, 64);
        assert_eq!(compare(BinOp::Lt, &nan, &one), Ok(false));
        assert_eq!(compare(BinOp::Ge, &nan, &one), Ok(false));
        assert_eq!(compare(BinOp::Eq, &nan, &nan), Ok(false));
    }

    #[test]
    fn an_integer_literal_uses_the_float_operand_type() {
        assert_eq!(
            output(
                "main() { a as float = 1.5;
                          print(\"{a + 1}\"); }"
            ),
            vec!["2.5"]
        );
        assert_eq!(
            output(
                "main() { a as mut float = 1.5;
                          a = 1; print(\"{a + 1}\"); }"
            ),
            vec!["2"]
        );
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum Flow {
    Normal,
    Break,
    Continue,
    Return(Option<Value>),
}

mod scenario_steps;
use scenario_steps::{
    HOLDING, Holding, begin_scenario_step, eval_proof_condition,
    finish_scenario_step,
};

fn unwound(got: Outcome<Flow>) -> Outcome<Flow> {
    match got {
        Err(Escape::Left(flow)) => Ok(flow),
        other => other,
    }
}

fn bind_nested(f: &Function, env: &mut Vec<Scope>) {
    env.last_mut().expect("scope exists").insert(
        f.name.clone(),
        Value::Nested(Rc::new(f.clone()), None),
    );
}

fn exec_statements(
    program: &Program, statements: &[Stmt],
    env: &mut Vec<Scope>, out: &mut dyn Output,
    depth: u32,
) -> Outcome<Flow> {
    for stmt in statements {
        let step = begin_scenario_step(depth);
        let flow = (|| {
            match stmt {
                Stmt::Let(l) => {
                    let value = if named_ref(l.name_span) {
                        eval_arg(program, &l.value, env, out, depth)?
                    } else {
                        eval(program, &l.value, env, out, depth)?
                    };
                    let value = retag(value, &l.ty, program);
                    env.last_mut().expect("scope exists")
                        .insert(l.name.clone(), value);
                }
                Stmt::Fn(f) => bind_nested(f, env),
                Stmt::Expr(e) => {
                    eval(program, e, env, out, depth)?;
                }
                Stmt::If(i) => {
                    let flow = exec_if(program, i, env, out, depth)?;
                    if flow != Flow::Normal {
                        return Ok(flow);
                    }
                }
                Stmt::Assign(a) => {
                    if let Some(ptr) = &a.deref {
                        let held = eval(program, ptr, env, out, depth)?;
                        let Value::Ptr { at, path, .. } = &held else {
                            unreachable!("checker saw a pointer")
                        };
                        let mut whole = path.as_ref().clone();
                        for step in &a.path {
                            whole.push(match step {
                                Step::Field(name, _) => {
                                    Place::Field(name.clone())
                                }
                                Step::Index(expr) => Place::Index(eval(
                                    program, expr, env, out, depth,
                                )?),
                            });
                        }
                        let value = match a.op {
                            Some(op) => {
                                let read = read_at(&at.borrow(), &whole)
                                    .map_err(|why| {
                                        why.located(a.place_span())
                                    })?;
                                let right = eval(
                                    program, &a.value, env, out, depth,
                                )?;
                                binary(op, read, right).map_err(|why| {
                                    why.located(compound_span(a))
                                })?
                            }
                            None => eval(
                                program, &a.value, env, out, depth,
                            )?,
                        };
                        write_at(program, at, &whole, value)?;
                        return Ok(Flow::Normal);
                    }
                    if !a.path.is_empty() {
                        let mut path = Vec::new();
                        for step in &a.path {
                            path.push(match step {
                                Step::Field(name, _) => {
                                    Place::Field(name.clone())
                                }
                                Step::Index(at) => {
                                    let v = eval(
                                        program, at, env, out, depth,
                                    )?;
                                    Place::Index(v)
                                }
                            });
                        }
                        let value = match a.op {
                            Some(op) => {
                                let read =
                                    place_value(env, &a.name, &path)
                                        .map_err(|why| {
                                            why.located(a.place_span())
                                        })?;
                                let right = eval(
                                    program, &a.value, env, out, depth,
                                )?;
                                binary(op, read, right).map_err(|why| {
                                    why.located(compound_span(a))
                                })?
                            }
                            None => eval(
                                program, &a.value, env, out, depth,
                            )?,
                        };
                        assign_field(
                            program, env, &a.name, &path, value,
                        )?;
                        return Ok(Flow::Normal);
                    }
                    let value = match a.op {
                        Some(op) => {
                            let read = place_value(env, &a.name, &[])
                                .map_err(|why| {
                                    why.located(a.place_span())
                                })?;
                            let right = eval(
                                program, &a.value, env, out, depth,
                            )?;
                            binary(op, read, right).map_err(|why| {
                                why.located(compound_span(a))
                            })?
                        }
                        None => {
                            eval(program, &a.value, env, out, depth)?
                        }
                    };
                    let scope = env
                        .iter_mut()
                        .rev()
                        .find(|s| s.contains_key(&a.name))
                        .expect("checker found this name");
                    match &scope[&a.name] {
                        Value::Pinned(at) => {
                            write_at(program, at, &[], value)?;
                        }
                        Value::Ref(at, path) => {
                            write_at(program, at, path, value)?;
                        }
                        held => {
                            let value =
                                keep_type(program, held, value);
                            scope.insert(a.name.clone(), value);
                        }
                    }
                }
                Stmt::Undo(b) => {
                    ARMED.with(|a| {
                        if let Some(top) = a.borrow_mut().last_mut() {
                            top.push(Armed::Undo(b.clone()));
                        }
                    });
                }
                Stmt::While(w) => {
                    let flow =
                        exec_while(program, w, env, out, depth)?;
                    if flow != Flow::Normal {
                        return Ok(flow);
                    }
                }
                Stmt::For(f) => {
                    let flow = exec_for(program, f, env, out, depth)?;
                    if flow != Flow::Normal {
                        return Ok(flow);
                    }
                }
                Stmt::Break(_) => return Ok(Flow::Break),
                Stmt::Continue(_) => return Ok(Flow::Continue),
                Stmt::Discard(e) if checked_types::is_reset(e.span) => {
                    let (name, name_span, path) = lang_tree::as_place(e)
                        .expect("checker found this place");
                    let write = Stmt::Assign(AssignStmt {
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
                    let flow = exec_statements(
                        program,
                        std::slice::from_ref(&write),
                        env,
                        out,
                        depth,
                    )?;
                    if flow != Flow::Normal {
                        return Ok(flow);
                    }
                }
                Stmt::Discard(e) => {
                    eval(program, e, env, out, depth)?;
                }
                Stmt::Post(e) => post(program, e, env, out, depth)?,
                Stmt::Drain(e) => {
                    let cell = eval(program, e, env, out, depth)?;
                    stop(program, &cell, out, depth)?;
                }
                Stmt::Assert(e) | Stmt::Invariant(e) => {
                    let held = eval_proof_condition(
                        program, e, env, out, depth,
                    )?;
                    if held != Value::Bool(true) {
                        return Err(Escape::Broken(e.span));
                    }
                    if let Stmt::Invariant(_) = stmt {
                        HOLDING.with(|h| {
                            if let Some(top) =
                                h.borrow_mut().last_mut()
                            {
                                top.conditions
                                    .push((e.clone(), top.serial));
                            }
                        });
                    }
                }
                Stmt::Emit(e) => {
                    let (cell, letter) =
                        address(program, e, env, out, depth)?;
                    hold(cell, letter);
                }
                Stmt::Return(r) => {
                    let value = match &r.value {
                        Some(v) => {
                            Some(eval(program, v, env, out, depth)?)
                        }
                        None => None,
                    };
                    return Ok(Flow::Return(value));
                }
            }
            Ok(Flow::Normal)
        })()
        .map_err(|why| why.located(stmt.span()))?;
        let structural = matches!(
            stmt,
            Stmt::If(_) | Stmt::While(_) | Stmt::For(_)
        );
        finish_scenario_step(
            program,
            env,
            out,
            step,
            structural,
            stmt.span(),
        )
        .map_err(|why| why.located(stmt.span()))?;
        if flow != Flow::Normal {
            return Ok(flow);
        }
    }
    Ok(Flow::Normal)
}

fn judge(
    program: &Program,
    cond: &Expr,
    env: &mut Vec<Scope>,
    out: &mut dyn Output,
    depth: u32,
) -> Outcome<bool> {
    let Value::Bool(yes) = eval(program, cond, env, out, depth)? else {
        unreachable!("checker ensured the condition is `bool`");
    };
    Ok(yes)
}

fn exec_if(
    program: &Program,
    i: &IfStmt,
    env: &mut Vec<Scope>,
    out: &mut dyn Output,
    depth: u32,
) -> Outcome<Flow> {
    let step = begin_scenario_step(depth);
    let taken = judge(program, &i.cond, env, out, depth)?;
    finish_scenario_step(program, env, out, step, false, i.cond.span)?;
    if taken {
        enter_block(env, scope());
        let flow = unwound(exec_statements(
            program,
            &i.then_block.statements,
            env,
            out,
            depth,
        ));
        let closed = leave_scope(program, env, out, depth);
        after_block(flow, closed)
    } else if let Some(b) = &i.else_block {
        enter_block(env, scope());
        let flow = unwound(exec_statements(
            program,
            &b.statements,
            env,
            out,
            depth,
        ));
        let closed = leave_scope(program, env, out, depth);
        after_block(flow, closed)
    } else {
        Ok(Flow::Normal)
    }
}

#[cfg(test)]
mod branch_tests {
    use super::tests::output;

    #[test]
    fn one_branch_runs_not_both() {
        assert_eq!(
            output(
                "main() { a as int = 1;
                    if a > 0 { print(\"плюс\"); } else {
                    print(\"минус\"); } }"
            ),
            vec!["плюс"]
        );
    }

    #[test]
    fn else_if_chains() {
        let src = "main() { a as int = 5;
                   if a < 0 { print(\"мало\"); }
                   else if a < 10 { print(\"средне\"); }
                   else { print(\"много\"); } }";
        assert_eq!(output(src), vec!["средне"]);
    }
}

fn exec_while(
    program: &Program,
    w: &WhileStmt,
    env: &mut Vec<Scope>,
    out: &mut dyn Output,
    depth: u32,
) -> Outcome<Flow> {
    loop {
        let step = begin_scenario_step(depth);
        let go = judge(program, &w.cond, env, out, depth)?;
        let at = w.cond.span;
        finish_scenario_step(program, env, out, step, false, at)?;
        if !go {
            return Ok(Flow::Normal);
        }
        enter_block(env, scope());
        let flow = unwound(exec_statements(
            program,
            &w.body.statements,
            env,
            out,
            depth,
        ));
        let closed = leave_scope(program, env, out, depth);
        match after_block(flow, closed)? {
            Flow::Normal | Flow::Continue => {}
            Flow::Break => return Ok(Flow::Normal),
            other => return Ok(other),
        }
    }
}

fn exec_for(
    program: &Program,
    f: &ForStmt,
    env: &mut Vec<Scope>,
    out: &mut dyn Output,
    depth: u32,
) -> Outcome<Flow> {
    let step = begin_scenario_step(depth);
    let source = eval(program, &f.source, env, out, depth)?;
    let at = f.source.span;
    finish_scenario_step(program, env, out, step, false, at)?;
    let named = checked_types::of(f.name_span);
    let by_ref = match (&f.source.kind, named) {
        (ExprKind::Name(n), Some(Ty::Ref(_) | Ty::MutRef(_))) => {
            match env.iter().rev().find_map(|s| s.get(n)) {
                Some(Value::Ref(at, path)) => {
                    Some((Rc::clone(at), path.as_ref().clone()))
                }
                _ => None,
            }
        }
        _ => None,
    };
    if let Value::List(items, _) = &source {
        let long = items.borrow().len();
        for i in 0..long {
            if items.borrow().len() != long {
                return Err(
                    Fault::CollectionModifiedDuringIteration.into()
                );
            }
            let value = match &by_ref {
                Some((at, path)) => {
                    let mut to = path.clone();
                    to.push(Place::Index(Value::Int(
                        i as i128,
                        IntWidth::signed(64),
                    )));
                    Value::Ref(Rc::clone(at), Rc::new(to))
                }
                None => items.borrow()[i].clone(),
            };
            enter_block(env, scope_with(&f.name, value));
            let flow = unwound(exec_statements(
                program,
                &f.body.statements,
                env,
                out,
                depth,
            ));
            let closed = leave_scope(program, env, out, depth);
            let flow = after_block(flow, closed)?;
            match flow {
                Flow::Break => break,
                Flow::Return(v) => {
                    if items.borrow().len() != long {
                        return Err(
                            Fault::CollectionModifiedDuringIteration
                                .into(),
                        );
                    }
                    return Ok(Flow::Return(v));
                }
                _ => {}
            }
        }
        if items.borrow().len() != long {
            return Err(
                Fault::CollectionModifiedDuringIteration.into()
            );
        }
        return Ok(Flow::Normal);
    }
    if let Value::Map(pairs, _) = &source {
        let long = pairs.borrow().len();
        for i in 0..long {
            if pairs.borrow().len() != long {
                return Err(
                    Fault::CollectionModifiedDuringIteration.into()
                );
            }
            let key = pairs.borrow()[i].0.clone();
            enter_block(env, scope_with(&f.name, key));
            let flow = unwound(exec_statements(
                program,
                &f.body.statements,
                env,
                out,
                depth,
            ));
            let closed = leave_scope(program, env, out, depth);
            let flow = after_block(flow, closed)?;
            match flow {
                Flow::Break => break,
                Flow::Return(v) => {
                    if pairs.borrow().len() != long {
                        return Err(
                            Fault::CollectionModifiedDuringIteration
                                .into(),
                        );
                    }
                    return Ok(Flow::Return(v));
                }
                _ => {}
            }
        }
        if pairs.borrow().len() != long {
            return Err(
                Fault::CollectionModifiedDuringIteration.into()
            );
        }
        return Ok(Flow::Normal);
    }
    let Value::Range {
        mut next,
        end,
        through,
        width,
    } = source
    else {
        unreachable!(
            "checker ensured the source is a range, a list or a map"
        );
    };
    while next < end || (through && next == end) {
        enter_block(env, scope_with(&f.name, Value::Int(next, width)));
        let flow = unwound(exec_statements(
            program,
            &f.body.statements,
            env,
            out,
            depth,
        ));
        let closed = leave_scope(program, env, out, depth);
        match after_block(flow, closed)? {
            Flow::Normal | Flow::Continue => {}
            Flow::Break => return Ok(Flow::Normal),
            other => return Ok(other),
        }
        if through && next == end {
            break;
        }
        next += 1;
    }
    Ok(Flow::Normal)
}

fn make_range(start: &Value, end: Option<&Value>) -> Value {
    let Value::Int(a, width) = start else {
        unreachable!("checker ensured the bounds are integers");
    };
    let (end, through) = match end {
        Some(Value::Int(b, _)) => (*b, false),
        Some(_) => {
            unreachable!("checker ensured the bounds are integers")
        }
        None => (width.max(), true),
    };
    Value::Range {
        next: *a,
        end,
        through,
        width: *width,
    }
}

#[cfg(test)]
mod loop_tests {
    use super::tests::output;

    #[test]
    fn an_open_range_reaches_the_largest_number() {
        assert_eq!(
            output(
                "main() {
                        a as i128 =
                            170141183460469231731687303715884105726;
                        for i in a.. {
                            print(\"{i}\");
                        }
                    }"
            ),
            vec![
                "170141183460469231731687303715884105726",
                "170141183460469231731687303715884105727"
            ]
        );
    }

    #[test]
    fn while_checks_before_the_first_pass() {
        assert_eq!(
            output(
                "main() { n as mut int = 0; while n > 0 {
                    print(\"раз\"); }
                    print(\"конец {n}\"); }"
            ),
            vec!["конец 0"]
        );
    }

    #[test]
    fn a_range_leaves_its_right_end_out() {
        assert_eq!(
            output(
                "main() { n as mut int = 0;
                    for i in 0..3 { n = n + 1; }
                    print(\"{n}\"); }"
            ),
            vec!["3"]
        );
    }

    #[test]
    fn backwards_range_is_empty_not_reversed() {
        assert_eq!(
            output(
                "main() { n as mut int = 0;
                    for i in 10..0 { n = n + 1; }
                    print(\"{n}\"); }"
            ),
            vec!["0"]
        );
    }

    #[test]
    fn break_and_continue_reach_the_nearest_loop() {
        assert_eq!(
            output(
                "main() { for i in 0..10 {
                    if i == 1 { continue; } if i > 2 { break; }
                    print(\"{i}\"); } }"
            ),
            vec!["0", "2"]
        );
    }

    #[test]
    fn an_open_range_stops_at_the_top_of_the_width() {
        assert_eq!(
            output(
                "main() { low as u8 = 253;
                    for b in low.. { print(\"{b}\"); } }"
            ),
            vec!["253", "254", "255"]
        );
    }

    #[test]
    fn a_range_is_printed_as_written() {
        assert_eq!(
            output(
                "main() { r as Range<int> = 2..5; low as u8 = 7;
                    print(\"{r} {low..}\"); }"
            ),
            vec!["2..5 7.."]
        );
    }

    #[test]
    fn assignment_writes_where_the_name_lives() {
        assert_eq!(
            output(
                "main() { total as mut int = 0;
                    for i in 1..4 { total = total + i; }
                    print(\"{total}\"); }"
            ),
            vec!["6"]
        );
    }
}

thread_local! {
    static SPARE_SCOPES: RefCell<Vec<Scope>> =
        const { RefCell::new(Vec::new()) };
    static SPARE_FRAMES: RefCell<Vec<Vec<Scope>>> =
        const { RefCell::new(Vec::new()) };
}

fn scope() -> Scope {
    SPARE_SCOPES.with(|s| s.borrow_mut().pop()).unwrap_or_default()
}

fn scope_with(name: &str, value: Value) -> Scope {
    let mut s = scope();
    s.insert(name.to_string(), value);
    s
}

fn leave_scope(
    program: &Program,
    env: &mut Vec<Scope>,
    out: &mut dyn Output,
    depth: u32,
) -> Outcome<()> {
    let owners = OWNERS.with(|o| o.borrow_mut().leave());
    if let Some(mut s) = env.pop() {
        s.clear();
        SPARE_SCOPES.with(|spare| spare.borrow_mut().push(s));
    }
    close_owners(program, owners, out, depth)
}

fn close_owners(
    program: &Program,
    owners: Vec<CellAddr>,
    out: &mut dyn Output,
    depth: u32,
) -> Outcome<()> {
    let mut first = None;
    for addr in owners {
        if let Err(why) = close_cell(program, addr, out, depth) {
            if first.is_none() {
                first = Some(why);
            }
        }
    }
    match first {
        Some(why) => Err(why),
        None => Ok(()),
    }
}

fn close_cell(
    program: &Program,
    addr: CellAddr,
    out: &mut dyn Output,
    depth: u32,
) -> Outcome<()> {
    if !cell_alive(addr) {
        return Ok(());
    }
    let played = work(program, addr, out, depth);
    discard_queue(addr);
    let closed = CELLS
        .with(|c| c.borrow_mut().close(addr))
        .map_err(|why| Escape::Fault(fault_of(why)));
    match played {
        Err(primary) => {
            let _ = closed;
            Err(primary)
        }
        Ok(()) => closed,
    }
}

fn frame() -> Vec<Scope> {
    let mut f = SPARE_FRAMES
        .with(|s| s.borrow_mut().pop())
        .unwrap_or_default();
    OWNERS.with(|o| o.borrow_mut().enter());
    f.push(scope());
    f
}

fn leave_frame(
    program: &Program,
    mut f: Vec<Scope>,
    out: &mut dyn Output,
    depth: u32,
) -> Outcome<()> {
    let mut first = None;
    while !f.is_empty() {
        if let Err(why) = leave_scope(program, &mut f, out, depth) {
            if first.is_none() {
                first = Some(why);
            }
        }
    }
    SPARE_FRAMES.with(|s| s.borrow_mut().push(f));
    match first {
        Some(why) => Err(why),
        None => Ok(()),
    }
}

fn enter_block(env: &mut Vec<Scope>, s: Scope) {
    OWNERS.with(|o| o.borrow_mut().enter());
    env.push(s);
}

fn after_block(
    flow: Outcome<Flow>,
    closed: Outcome<()>,
) -> Outcome<Flow> {
    match flow {
        Err(primary) => Err(primary),
        Ok(flow) => closed.map(|()| flow),
    }
}

fn after_value(
    answer: Outcome<Value>,
    closed: Outcome<()>,
) -> Outcome<Value> {
    match answer {
        Err(primary) => Err(primary),
        Ok(value) => closed.map(|()| value),
    }
}

fn closing_frame(
    program: &Program,
    frame: Vec<Scope>,
    flow: Outcome<Flow>,
    out: &mut dyn Output,
    depth: u32,
) -> Outcome<Flow> {
    after_block(flow, leave_frame(program, frame, out, depth))
}

fn received_here(value: Value, call: Span) -> Value {
    let reason = Reason::StackLimitExceeded;
    let Some(site) = checked_types::site(call, reason) else {
        return value;
    };
    fn mark(mut value: Value, site: u32) -> Value {
        if !matches!(value, Value::Opt(_)) {
            return value;
        }
        match value.take_opt().expect("checked as `~T`") {
            Opt::Empty(c) => {
                Value::Opt(Opt::Empty(c.received_at(site)))
            }
            Opt::Some(inner) if matches!(*inner, Value::Opt(_)) => {
                Value::Opt(Opt::Some(Box::new(mark(*inner, site))))
            }
            Opt::Some(inner) => Value::Opt(Opt::Some(inner)),
        }
    }
    mark(value, site)
}

pub(crate) fn entry_holds(
    program: &Program,
    f: &Function,
    args: &[Value],
    out: &mut dyn Output,
    depth: u32,
) -> Outcome<bool> {
    if f.requires.is_empty() {
        return Ok(true);
    }
    let mut frame = frame();
    for (p, value) in f.params.iter().zip(args) {
        let value = retag(value.clone(), &p.ty, program);
        frame[0].insert(p.name.clone(), value);
    }
    let mut holds = true;
    for c in &f.requires {
        match eval(program, c, &mut frame, out, depth) {
            Ok(Value::Bool(true)) => {}
            Ok(_) => {
                holds = false;
                break;
            }
            Err(e) => {
                let _ = leave_frame(program, frame, out, depth);
                return Err(e);
            }
        }
    }
    leave_frame(program, frame, out, depth)?;
    Ok(holds)
}

fn call_value(
    program: &Program,
    target: usize,
    args: &[Expr],
    env: &mut Vec<Scope>,
    out: &mut dyn Output,
    depth: u32,
) -> Outcome<Value> {
    let mut values = Vec::with_capacity(args.len());
    for arg in args {
        values.push(eval_arg(program, arg, env, out, depth)?);
    }
    call_user(program, &program.functions[target], values, out, depth)
}

fn call_user(
    program: &Program,
    f: &Function,
    args: Vec<Value>,
    out: &mut dyn Output,
    depth: u32,
) -> Outcome<Value> {
    call_body(program, f, args, None, &[], out, depth)
}

fn call_nested(
    program: &Program,
    f: Rc<Function>,
    captured: Option<Rc<Vec<(String, Value)>>>,
    args: &[Expr],
    env: &mut Vec<Scope>,
    out: &mut dyn Output,
    depth: u32,
) -> Outcome<Value> {
    let owner = Value::Nested(Rc::clone(&f), captured.clone());
    let mut values = Vec::with_capacity(args.len());
    for arg in args {
        values.push(eval_arg(program, arg, env, out, depth)?);
    }
    let captured = captured.as_deref().map(Vec::as_slice).unwrap_or(&[]);
    call_body(
        program,
        &f,
        values,
        Some((&f.name, owner)),
        captured,
        out,
        depth,
    )
}

fn call_body(
    program: &Program,
    f: &Function,
    args: Vec<Value>,
    own: Option<(&str, Value)>,
    captured: &[(String, Value)],
    out: &mut dyn Output,
    depth: u32,
) -> Outcome<Value> {
    if depth >= MAX_CALL_DEPTH {
        return Err(Fault::StackLimitExceeded.into());
    }
    let mut frame = frame();
    if let Some((name, value)) = own {
        frame[0].insert(name.to_string(), value);
    }
    for (name, value) in captured {
        frame[0].insert(name.clone(), value.clone());
    }
    for (p, value) in f.params.iter().zip(args) {
        frame[0].insert(p.name.clone(), retag(value, &p.ty, program));
    }
    ARMED.with(|a| a.borrow_mut().push(Vec::new()));
    let flow = unwound(exec_statements(
        program,
        &f.body.statements,
        &mut frame,
        out,
        depth + 1,
    ));
    let armed = ARMED.with(|a| a.borrow_mut().pop());

    if let Ok(Flow::Return(Some(Value::Opt(Opt::Empty(cause))))) = &flow {
        let undone = with_reason(Some(*cause), || {
            roll_back(
                program,
                armed.unwrap_or_default(),
                &mut frame,
                out,
                depth,
            )
        });
        if let Err(e) = undone {
            let _ = leave_frame(program, frame, out, depth);
            return Err(e);
        }
    }
    let flow = closing_frame(program, frame, flow, out, depth)?;
    Ok(match flow {
        Flow::Return(Some(value)) => match &f.result {
            Some(ty) => retag(value, ty, program),
            None => value,
        },
        _ => Value::Unit,
    })
}

fn roll_back(
    program: &Program,
    armed: Vec<Armed>,
    frame: &mut Vec<Scope>,
    out: &mut dyn Output,
    depth: u32,
) -> Outcome<()> {
    for undo in armed.into_iter().rev() {
        match undo {
            Armed::Undo(b) => {
                frame.push(Scope::default());
                let done = exec_statements(
                    program,
                    &b.statements,
                    frame,
                    out,
                    depth + 1,
                );
                frame.pop();
                done?;
            }
            Armed::Cut(items, len) => {
                items.borrow_mut().truncate(len)
            }
            Armed::Back(pairs, key, old) => {
                let mut taken = pairs.borrow_mut();
                let at = pair_index(&taken, &key).ok().flatten();
                match (at, old) {
                    (Some(i), Some(v)) => taken[i].1 = v,
                    (Some(i), None) => {
                        taken.remove(i);
                    }
                    (None, Some(v)) => taken.push((key, v)),
                    (None, None) => {}
                }
            }
        }
    }
    Ok(())
}

#[cfg(test)]
mod function_tests {
    use super::tests::output;

    #[test]
    fn arguments_arrive_in_the_frame() {
        assert_eq!(
            output(
                "main() { print(\"{add(20, 22)}\"); }
                    add(a as int, b as int) as int { return a + b; }"
            ),
            vec!["42"]
        );
    }

    #[test]
    fn names_of_the_caller_are_not_visible() {
        assert_eq!(
            output(
                "main() { a as int = 1; print(\"{twice(5)} {a}\"); }
                    twice(a as int) as int { return a + a; }"
            ),
            vec!["10 1"]
        );
    }

    #[test]
    fn argument_is_preserved_across_recursive_call() {
        assert_eq!(
            output(
                "countdown(n as int) {
                    if n > 0 { countdown(n - 1); }
                    print(\"{n}\");
                }
                main() { countdown(3); }"
            ),
            vec!["0", "1", "2", "3"]
        );
    }

    #[test]
    fn return_leaves_the_function_not_just_the_block() {
        assert_eq!(
            output(
                "main() { print(\"{first_even()}\"); }
                    first_even() as int {
                        for i in 1..10 { if i % 2 == 0 { return
                        i; } }
                        return 0; }"
            ),
            vec!["2"]
        );
    }

    #[test]
    fn result_keeps_the_declared_width() {
        assert_eq!(
            output(
                "main() { print(\"{small(1)}\"); }
                    small(x as i8) as i8 { return x + 1; }"
            ),
            vec!["2"]
        );
    }

    #[test]
    fn function_without_result_gives_nothing() {
        assert_eq!(
            output(
                "main() { greet(\"мир\"); }
                    greet(who as string) { print(\"привет, {who}\");
                    }"
            ),
            vec!["привет, мир"]
        );
    }
}

fn eval_match(
    program: &Program,
    m: &MatchExpr,
    env: &mut Vec<Scope>,
    out: &mut dyn Output,
    depth: u32,
) -> Outcome<Value> {
    let by_ref = raw_ref(env, &m.scrutinee);
    let subject = eval(program, &m.scrutinee, env, out, depth)?;
    let layers = checked_types::of(m.scrutinee.span)
        .map(|t| optional_layers(&t))
        .unwrap_or(0);
    for arm in &m.arms {
        let bound = match &arm.pattern {
            Pattern::Absent(_) => match &subject {
                Value::Opt(Opt::Empty(_)) => Some(Scope::default()),
                _ => None,
            },
            Pattern::Typed { name, ty, .. } => {
                let peel = layers.saturating_sub(name_layers(ty));
                peeled(&subject, peel).map(|v| {
                    let mut s = Scope::default();
                    s.insert(name.clone(), v);
                    s
                })
            }
            _ => match_arm(
                &arm.pattern,
                &subject,
                program,
                env,
                out,
                depth,
            )?,
        };
        let Some(mut bound) = bound else { continue };
        if let Some((cell, path)) = &by_ref {
            bind_ref_paths(
                &arm.pattern,
                cell,
                path,
                &subject,
                &mut bound,
            );
        }
        let empty = match (&arm.pattern, &subject) {
            (Pattern::Absent(_), Value::Opt(Opt::Empty(c))) => {
                Some(*c)
            }
            (Pattern::Typed { name, .. }, _) => match bound.get(name) {
                Some(Value::Opt(Opt::Empty(c))) => Some(*c),
                _ => None,
            },
            _ => None,
        };
        enter_block(env, bound);
        let got = with_reason(empty, || {
            eval(program, &arm.value, env, out, depth)
        });
        let closed = leave_scope(program, env, out, depth);
        return after_value(got, closed);
    }
    unreachable!("checker ensured the match is complete");
}

#[derive(Clone)]
enum Armed {
    Undo(Block),
    Cut(Rc<RefCell<Vec<Value>>>, usize),
    Back(Rc<RefCell<Vec<(Value, Value)>>>, Value, Option<Value>),
}

thread_local! {
    static ARMED: RefCell<Vec<Vec<Armed>>> = const { RefCell::new(Vec::new()) };
}

fn remember_undo(program: &Program, owner: &Value, args: &[Value]) {
    let armed = match owner {
        Value::List(items, _) => {
            let first = ARMED.with(|a| {
                a.borrow().last().is_some_and(|top| {
                    !top.iter().any(|x| {
                        matches!(x, Armed::Cut(c, _) if Rc::ptr_eq(c, items))
                    })
                })
            });
            if !first {
                return;
            }
            Armed::Cut(Rc::clone(items), items.borrow().len())
        }
        Value::Map(pairs, types) => {
            let Some(key) = args.first() else {
                return;
            };
            let key = match types {
                Some((k, _)) => retag_spelling(key.clone(), k, program),
                None => key.clone(),
            };
            let old = {
                let taken = pairs.borrow();
                pair_index(&taken, &key)
                    .ok()
                    .flatten()
                    .map(|i| taken[i].1.clone())
            };
            Armed::Back(Rc::clone(pairs), key, old)
        }
        _ => return,
    };
    ARMED.with(|a| {
        if let Some(top) = a.borrow_mut().last_mut() {
            top.push(armed);
        }
    });
}

thread_local! {
    static REASONS: RefCell<Vec<Cause>> = const { RefCell::new(Vec::new()) };
}

fn with_reason<T>(cause: Option<Cause>, run: impl FnOnce() -> T) -> T {
    let Some(cause) = cause else {
        return run();
    };
    REASONS.with(|r| r.borrow_mut().push(cause));
    let got = run();
    REASONS.with(|r| r.borrow_mut().pop());
    got
}

fn eval_block(
    program: &Program,
    b: &Block,
    env: &mut Vec<Scope>,
    out: &mut dyn Output,
    depth: u32,
) -> Outcome<Value> {
    enter_block(env, Scope::default());
    let (rest, tail) = match b.statements.split_last() {
        Some((Stmt::Expr(e), rest)) if b.tail => (rest, Some(e)),
        _ => (&b.statements[..], None),
    };
    let got = exec_statements(program, rest, env, out, depth);
    let answer = match got {
        Ok(Flow::Normal) => match tail {
            Some(e) => eval(program, e, env, out, depth),
            None => Ok(Value::Unit),
        },
        Ok(flow) => Err(Escape::Left(flow)),
        Err(gone) => Err(gone),
    };
    let closed = leave_scope(program, env, out, depth);
    after_value(answer, closed)
}

fn optional_layers(t: &Ty) -> usize {
    match t {
        Ty::Optional(inner) => 1 + optional_layers(inner),
        _ => 0,
    }
}

fn name_layers(ty: &TypeExpr) -> usize {
    ty.optional_inner().map_or(0, |inner| 1 + name_layers(inner))
}

fn peeled(value: &Value, n: usize) -> Option<Value> {
    let mut here = value.clone();
    for _ in 0..n {
        here = match &here {
            Value::Opt(Opt::Some(inner)) => (**inner).clone(),
            _ => return None,
        };
    }
    Some(here)
}

fn match_arm(
    pattern: &Pattern,
    subject: &Value,
    program: &Program,
    env: &mut Vec<Scope>,
    out: &mut dyn Output,
    depth: u32,
) -> Outcome<Option<Scope>> {
    let empty = Scope::default();
    Ok(match pattern {
        Pattern::Wildcard => Some(empty),
        Pattern::Bind { name, .. } => {
            let mut s = Scope::default();
            s.insert(name.clone(), subject.clone());
            Some(s)
        }
        Pattern::Absent(_) | Pattern::Typed { .. } => None,
        Pattern::Range { start, end, .. } => {
            let a = eval(program, start, env, out, depth)?;
            let b = match end {
                Some(end) => Some(eval(program, end, env, out, depth)?),
                None => None,
            };
            let range = make_range(&a, b.as_ref());
            let (Value::Range { next, end, through, .. }, Value::Int(x, _)) =
                (&range, subject)
            else {
                unreachable!("checker matched the range to subject");
            };
            let ok = *x >= *next
                && if *through { *x <= *end } else { *x < *end };
            if ok { Some(empty) } else { None }
        }
        Pattern::Record { fields, .. } => {
            let vals = match subject {
                Value::Struct { fields, .. } => fields.clone(),
                Value::Entity { fields, .. } => fields.borrow().clone(),
                _ => unreachable!("checker matched record to struct"),
            };
            let mut acc = Scope::default();
            for fp in fields {
                let Some((_, v)) =
                    vals.iter().find(|(n, _)| *n == fp.name)
                else {
                    return Ok(None);
                };
                let Some(sub) =
                    match_arm(&fp.pattern, v, program, env, out, depth)?
                else {
                    return Ok(None);
                };
                acc.extend(sub);
            }
            Some(acc)
        }
        Pattern::VariantWith { variant, args, .. } => match subject {
            Value::Variant {
                variant: got,
                fields,
                ..
            } if got == variant => {
                let mut acc = Scope::default();
                for (arg_pat, (_, v)) in args.iter().zip(fields.iter()) {
                    let Some(sub) = match_arm(
                        arg_pat, v, program, env, out, depth,
                    )?
                    else {
                        return Ok(None);
                    };
                    acc.extend(sub);
                }
                Some(acc)
            }
            _ => None,
        },
        Pattern::Literal(v) => {
            if checked_same(
                &eval(program, v, env, out, depth)?,
                subject,
            )? {
                Some(empty)
            } else {
                None
            }
        }
    })
}

fn bind_ref_paths(
    pattern: &Pattern,
    cell: &Rc<RefCell<Value>>,
    path: &[Place],
    subject: &Value,
    bound: &mut Scope,
) {
    match (pattern, subject) {
        (Pattern::Bind { name, span }, _) => {
            if named_ref(*span) {
                let r = Value::Ref(
                    Rc::clone(cell),
                    Rc::new(path.to_vec()),
                );
                bound.insert(name.clone(), r);
            }
        }
        (
            Pattern::Record { fields, .. },
            Value::Struct { .. } | Value::Entity { .. },
        ) => {
            let vals = match subject {
                Value::Struct { fields, .. } => fields.clone(),
                Value::Entity { fields, .. } => fields.borrow().clone(),
                _ => unreachable!(),
            };
            for fp in fields {
                if let Some((_, v)) =
                    vals.iter().find(|(n, _)| *n == fp.name)
                {
                    let mut to = path.to_vec();
                    to.push(Place::Field(fp.name.clone()));
                    bind_ref_paths(&fp.pattern, cell, &to, v, bound);
                }
            }
        }
        (
            Pattern::VariantWith { args, .. },
            Value::Variant { fields, .. },
        ) => {
            for (arg, (fname, v)) in args.iter().zip(fields.iter()) {
                let mut to = path.to_vec();
                to.push(Place::Payload(fname.clone()));
                bind_ref_paths(arg, cell, &to, v, bound);
            }
        }
        _ => {}
    }
}

#[cfg(test)]
mod match_tests {
    use super::tests::output;

    #[test]
    fn first_matching_arm_wins() {
        assert_eq!(
            output(
                "main() { n as int = 3;
                    s as string = match n {
                    1 => \"раз\", 3 => \"три\", _ => \"и\" };
                    print(\"{s}\"); }"
            ),
            vec!["три"]
        );
    }

    #[test]
    fn wildcard_catches_the_rest() {
        assert_eq!(
            output(
                "main() { n as int = 99;
                    s as string = match n {
                    1 => \"раз\", _ => \"иначе\" };
                    print(\"{s}\"); }"
            ),
            vec!["иначе"]
        );
    }

    #[test]
    fn no_fallthrough_between_arms() {
        assert_eq!(
            output(
                "main() { n as int = 1;
                    s as string = match n {
                    1 => \"раз\", 2 => \"два\", _ => \"и\" };
                    print(\"{s}\"); }"
            ),
            vec!["раз"]
        );
    }

    #[test]
    fn subject_is_evaluated_once() {
        assert_eq!(
            output(
                "main() { s as string = match two() {
                    2 => \"два\", _ => \"и\" };
                    print(\"{s}\"); }
                    two() as int { return 2; }"
            ),
            vec!["два"]
        );
    }

    #[test]
    fn a_decimal_subject_recognizes_an_integer_literal() {
        assert_eq!(
            output(
                "main() { x as decimal = 1.0d;
                    y as int = match x {
                        1 => 7, 1.0d => 8, _ => 0 };
                    print(\"{y}\"); }"
            ),
            vec!["7"]
        );
    }
}

pub const MAX_CALL_DEPTH: u32 = 120;

#[cfg(test)]
mod recursion_tests {
    use super::tests::{build, output};
    use super::*;

    fn fault(src: &str) -> Fault {
        const ROOM: usize = 64 * 1024 * 1024;
        let program = build(src);
        std::thread::scope(|s| {
            std::thread::Builder::new()
                .stack_size(ROOM)
                .spawn_scoped(s, || {
                    let mut out: Vec<String> = Vec::new();
                    match run(&program, &mut out)
                        .expect_err("ожидалась авария")
                    {
                        Escape::Fault(f) => f,
                        other => panic!(
                            "ожидалась авария, а получено {other:?}"
                        ),
                    }
                })
                .expect("поток прогона")
                .join()
                .expect("прогон не паникует")
        })
    }

    #[test]
    fn recursion_works_because_frames_are_separate() {
        assert_eq!(
            output(
                "main() { print(\"{factorial(5)}\"); }
                    factorial(n as int) as int {
                        if n <= 1 { return 1; }
                        return n * factorial(n - 1); }"
            ),
            vec!["120"]
        );
    }

    #[test]
    fn endless_recursion_stops_with_a_fault() {
        assert_eq!(
            fault(
                "main() { print(\"{deeper(1)}\"); }
                   deeper(n as int) as int { return deeper(n + 1); }"
            ),
            Fault::StackLimitExceeded
        );
    }

    #[test]
    fn mutual_recursion_counts_too() {
        assert_eq!(
            fault(
                "main() { print(\"{ping(1)}\"); }
                   ping(n as int) as int { return pong(n + 1); }
                   pong(n as int) as int { return ping(n + 1); }"
            ),
            Fault::StackLimitExceeded
        );
    }

    #[test]
    fn depth_goes_back_down_after_a_call() {
        assert_eq!(
            output(
                "main() { n as mut int = 0;
                    for i in 0..300 { n = n + one(); }
                    print(\"{n}\"); }
                    one() as int { return 1; }"
            ),
            vec!["300"]
        );
    }
}

#[cfg(test)]
mod optional_tests {
    use super::tests::output;

    #[test]
    fn empty_and_a_value_are_different() {
        assert_eq!(
            output(
                "main() { a_from as List<int> = []; a as ~int =
                 a_from.first(); b as ~int = 7;
                    x as int = a.or(-1); y as int = b.or(-1);
                    print(\"{x} {y}\"); }"
            ),
            vec!["-1 7"]
        );
    }

    #[test]
    fn a_value_of_zero_is_not_empty() {
        assert_eq!(
            output(
                "main() { a as ~int = 0; n as int = a.or(-1);
                    print(\"{n}\"); }"
            ),
            vec!["0"]
        );
    }

    #[test]
    fn nesting_keeps_the_layers_apart() {
        assert_eq!(
            output(
                "main() { a_from as List<int> = []; a as ~int =
                 a_from.first(); b as ~(~int) = a;
                    n as int = b.then { |inner| inner.or(-1) }
                        .or(-2);
                    print(\"{n}\"); }"
            ),
            vec!["-1"]
        );
    }

    #[test]
    fn generic_substitution_wraps_instead_of_unwrapping() {
        assert_eq!(
            output(
                "keep<T>(v as T) as ~T { return v; }
                 main() { a_from as List<int> = []; a as ~int =
                 a_from.first(); b as ~(~int) = keep(a);
                     n as int = b.then { |inner| inner.or(-1) }
                         .or(-2);
                     print(\"{n}\"); }"
            ),
            vec!["-1"]
        );
    }

    #[test]
    fn all_names_the_first_absence_and_keeps_the_source() {
        let lines = output(
            "main() { xs as List<int> = [];
                 a as ~int = xs.first();
                 b_from as List<int> = []; b as ~int = b_from.first();
                 items as List<~int> = [a, b];
                 all as ~List<int> = items.all();
                 none as List<int> = [];
                 n as List<int> =
                     all.or_else { print(\"{~}\"); none };
                 print(\"{items.len()} {n.len()}\"); }",
        );
        assert!(
            lines[0].starts_with("R1004 IndexOutOfBounds"),
            "{:?}",
            lines
        );
        assert_eq!(lines[1], "2 0");
    }

    #[test]
    fn found_drops_empties_and_keeps_the_source() {
        assert_eq!(
            output(
                "main() { a as ~int = 1; b_from as List<int> = []; b
                 as ~int = b_from.first();
                     c as ~int = 3;
                     items as List<~int> = [a, b, c];
                     found as List<int> = items.found();
                     print(\"{items.len()} {found}\"); }"
            ),
            vec!["3 [1, 3]"]
        );
    }

    #[test]
    fn or_is_eager_and_or_else_is_lazy() {
        assert_eq!(
            output(
                "side() as int { print(\"side\"); return 5; }
                 main() {
                     a_from as List<int> = []; a as ~int =
                     a_from.first();
                     b as int = a.or(side());
                     print(\"{b}\");
                     c as ~int = 1;
                     d as int = c.or_else { side() };
                     print(\"{d}\");
                     e as ~int = 2;
                     f as int = e.or(side());
                     print(\"{f}\");
                 }"
            ),
            vec!["side", "5", "1", "side", "2"]
        );
    }

    #[test]
    fn with_evaluates_other_even_when_the_first_is_empty() {
        assert_eq!(
            output(
                "other() as ~int { print(\"other\"); return 7; }
                 main() { a_from as List<int> = []; a as ~int =
                 a_from.first();
                     pair as ~int = a.with(other()).then {
                         |x, y| x + y };
                     n as int = pair.or(0);
                     print(\"{n}\"); }"
            ),
            vec!["other", "0"]
        );
    }

    #[test]
    fn with_takes_the_first_cause() {
        let lines = output(
            "main() { xs as List<int> = [];
                 a as ~int = xs.first();
                 b_from as List<int> = []; b as ~int = b_from.first();
                 pair as ~int = a.with(b).then { |x, y| x + y };
                 n as int = pair.or_else { print(\"{~}\"); 0 };
                 print(\"{n}\"); }",
        );
        assert!(
            lines[0].starts_with("R1004 IndexOutOfBounds"),
            "{:?}",
            lines
        );
        assert_eq!(lines[1], "0");
    }

    #[test]
    fn decimals_compare_by_value_not_by_scale() {
        assert_eq!(
            output(
                "main() { a as decimal = 1.50d; b as decimal = 1.6d;
                    print(\"{a < b} {a == 1.5d}\"); }"
            ),
            vec!["true true"]
        );
    }
}

fn chain_step(
    program: &Program,
    base: &Expr,
    op: ChainOp,
    at: Span,
    block: &InlineBlock,
    env: &mut Vec<Scope>,
    out: &mut dyn Output,
    depth: u32,
) -> Outcome<Value> {
    if op == ChainOp::Then
        && let ExprKind::MethodCall {
            base: first,
            name,
            args,
            ..
        } = &base.kind
        && name == "with"
    {
        let mut a = eval(program, first, env, out, depth)?;
        let Some(a) = a.take_opt() else {
            let mut values = Vec::new();
            for x in args {
                values.push(eval(program, x, env, out, depth)?);
            }
            let owner =
                call_method(program, a, name, values, out, depth, at)?;
            return then_on(program, owner, block, env, out, depth);
        };
        let mut b = eval(program, &args[0], env, out, depth)?;
        let b = b.take_opt().expect("checker saw a `~B`");
        let (x, y) = match (a, b) {
            (Opt::Empty(cause), _) | (_, Opt::Empty(cause)) => {
                return Ok(Value::Opt(Opt::Empty(cause)));
            }
            (Opt::Some(x), Opt::Some(y)) => (*x, *y),
        };
        let args = vec![x, y];
        let r = run_block(program, block, args, env, out, depth)?;
        return Ok(then_answer(r, block));
    }
    if op == ChainOp::Then
        && let Some((cell, path)) = raw_ref(env, base)
        && block.params.first().is_some_and(|(_, s)| named_ref(*s))
    {
        let mut held = read_at(&cell.borrow(), &path)?;
        let Some(inside) = held.take_opt() else {
            unreachable!("checker saw a `~T`");
        };
        if let Opt::Empty(_) = inside {
            return Ok(Value::Opt(inside));
        }
        let mut to = path;
        to.push(Place::Inside);
        let args = vec![Value::Ref(cell, Rc::new(to))];
        let r = run_block(program, block, args, env, out, depth)?;
        return Ok(then_answer(r, block));
    }
    let owner = eval(program, base, env, out, depth)?;
    match op {
        ChainOp::Then => {
            then_on(program, owner, block, env, out, depth)
        }
        ChainOp::When => {
            let mut owner = owner;
            let inside = owner.take_opt().expect("checker saw a `~T`");
            let v = match inside {
                Opt::Some(v) => *v,
                empty => return Ok(Value::Opt(empty)),
            };
            let keep = Box::new(v.clone());
            let args = vec![v];
            match run_block(program, block, args, env, out, depth)? {
                Value::Bool(true) => Ok(Value::Opt(Opt::Some(keep))),
                _ => Ok(absent_at(Reason::Rejected, at)),
            }
        }
        ChainOp::OrElse => {
            let mut owner = owner;
            match owner.take_opt().expect("checker saw a `~T`") {
                Opt::Some(v) => Ok(*v),
                Opt::Empty(cause) => with_reason(Some(cause), || {
                    run_block(program, block, vec![], env, out, depth)
                }),
            }
        }
    }
}

fn search_call(
    program: &Program,
    base: &Expr,
    op: SearchOp,
    (at, whole): (Span, Span),
    head: &SearchHead,
    env: &mut Vec<Scope>,
    out: &mut dyn Output,
    depth: u32,
) -> Outcome<Value> {
    let (root, steps) = place_steps(base);
    let fields: Option<Vec<_>> = steps
        .into_iter()
        .map(|step| match step {
            RawStep::Field(name) => Some(Place::Field(name.to_owned())),
            RawStep::Index(_) => None,
        })
        .collect();
    let place = match (&root.kind, fields) {
        (ExprKind::Name(name), Some(path))
            if env.iter().rev().any(|s| s.contains_key(name)) =>
        {
            Some((name, path))
        }
        _ => None,
    };
    let held = match &place {
        Some(_) => None,
        None => Some(eval(program, base, env, out, depth)?),
    };
    let current = |env: &[Scope]| -> Outcome<_> {
        let value;
        let owner = match &place {
            Some((name, path)) => {
                value = place_value(env, name, path)?;
                &value
            }
            None => held.as_ref().expect("source evaluated once"),
        };
        let Value::List(items, _) = owner else {
            unreachable!("checker saw a list");
        };
        Ok(Rc::clone(items))
    };
    enum Rule<'a> {
        Within(Value),
        Equal(Value),
        Predicate(&'a Function, bool),
        Pat(&'a Pattern),
        Cond(&'a Pattern, &'a Expr),
    }
    let rule = match head {
        SearchHead::Arg(arg) => {
            if let ExprKind::Range { start, end } = &arg.kind {
                let a = eval(program, start, env, out, depth)?;
                let b = match end {
                    Some(end) => {
                        Some(eval(program, end, env, out, depth)?)
                    }
                    None => None,
                };
                Rule::Within(make_range(&a, b.as_ref()))
            } else if let ExprKind::Name(name) = &arg.kind
                && let Some(takes_ref) = checked_types::predicate(arg.span)
                && let Some(f) =
                    program.functions.iter().find(|f| f.name == *name)
            {
                Rule::Predicate(f, takes_ref)
            } else {
                Rule::Equal(eval(program, arg, env, out, depth)?)
            }
        }
        SearchHead::Pattern { pattern, .. } => Rule::Pat(pattern),
        SearchHead::Bind { pattern, cond, .. } => {
            Rule::Cond(pattern, cond.as_ref())
        }
    };
    let mut items = current(env)?;
    let long = items.borrow().len();
    let mut found: i128 = 0;
    for i in 0..long {
        let item = items.borrow()[i].clone();
        let hit = match &rule {
            Rule::Within(range) => {
                let Value::Range { next, end, through, .. } = range
                else {
                    unreachable!("make_range builds a range");
                };
                let Value::Int(x, _) = &item else {
                    unreachable!("checker matched the range to `T`");
                };
                Ok(*x >= *next
                    && if *through { *x <= *end } else { *x < *end })
            }
            Rule::Equal(target) => checked_same(&item, target),
            Rule::Predicate(f, takes_ref) => {
                let arg_val = if *takes_ref {
                    Value::Ref(
                        Rc::new(RefCell::new(item.clone())),
                        Rc::new(Vec::new()),
                    )
                } else {
                    item.clone()
                };
                match call_user(program, f, vec![arg_val], out, depth)? {
                    Value::Bool(b) => Ok(b),
                    _ => unreachable!("checker saw a bool"),
                }
            }
            Rule::Pat(pattern) => {
                match_arm(pattern, &item, program, env, out, depth)
                    .map(|bound| bound.is_some())
            }
            Rule::Cond(pattern, cond) => {
                if let Some(bound) =
                    match_arm(pattern, &item, program, env, out, depth)?
                {
                    enter_block(env, bound);
                    let r = eval(program, cond, env, out, depth);
                    let closed = leave_scope(program, env, out, depth);
                    after_value(r, closed).map(|v| match v {
                        Value::Bool(b) => b,
                        _ => unreachable!("checker saw a bool"),
                    })
                } else {
                    Ok(false)
                }
            }
        };
        if hit.is_ok() || matches!(hit, Err(Escape::Left(_))) {
            items = current(env)?;
            if items.borrow().len() != long {
                return Err(Fault::CollectionModifiedDuringIteration
                    .located(whole)
                    .into());
            }
        }
        let hit = hit?;
        match op {
            SearchOp::Find if hit => {
                return Ok(Value::Opt(Opt::Some(Box::new(item))));
            }
            SearchOp::Any if hit => return Ok(Value::Bool(true)),
            SearchOp::Count if hit => found += 1,
            _ => {}
        }
    }
    Ok(match op {
        SearchOp::Find => absent_at(Reason::NotFound, at),
        SearchOp::Any => Value::Bool(false),
        SearchOp::Count => {
            Value::Int(found, IntWidth::signed(64))
        }
    })
}

fn then_on(
    program: &Program,
    mut owner: Value,
    block: &InlineBlock,
    env: &mut Vec<Scope>,
    out: &mut dyn Output,
    depth: u32,
) -> Outcome<Value> {
    match owner.take_opt().expect("checker saw a `~T`") {
        Opt::Some(v) => {
            let args = vec![*v];
            let r = run_block(program, block, args, env, out, depth)?;
            Ok(then_answer(r, block))
        }
        empty => Ok(Value::Opt(empty)),
    }
}

fn then_answer(r: Value, block: &InlineBlock) -> Value {
    let flat = match block.body.statements.last() {
        Some(Stmt::Expr(e)) if block.body.tail => {
            matches!(checked_types::of(e.span), Some(Ty::Optional(_)))
        }
        _ => false,
    };
    if flat {
        r
    } else {
        Value::Opt(Opt::Some(Box::new(r)))
    }
}

fn run_block(
    program: &Program,
    block: &InlineBlock,
    args: Vec<Value>,
    env: &mut Vec<Scope>,
    out: &mut dyn Output,
    depth: u32,
) -> Outcome<Value> {
    let names = block.params.iter().map(|(n, _)| n.clone());
    enter_block(env, names.zip(args).collect());
    let (rest, tail) = match block.body.statements.split_last() {
        Some((Stmt::Expr(e), rest)) if block.body.tail => {
            (rest, Some(e))
        }
        _ => (&block.body.statements[..], None),
    };
    let got = exec_statements(program, rest, env, out, depth);
    let answer = match got {
        Ok(Flow::Normal) => match tail {
            Some(e) => eval(program, e, env, out, depth),
            None => Ok(Value::Unit),
        },
        Ok(flow) => Err(Escape::Left(flow)),
        Err(gone) => Err(gone),
    };
    let closed = leave_scope(program, env, out, depth);
    after_value(answer, closed)
}

fn absent_at(reason: Reason, at: Span) -> Value {
    let site = checked_types::site(at, reason).unwrap_or(UNPLACED);
    let cause = Cause::new(reason, site)
        .expect("причина пустоты ходит значением");
    Value::Opt(Opt::Empty(cause))
}

fn field_of(owner: &Value, name: &str) -> Value {
    let found = match owner {
        Value::Struct { fields, .. } => fields
            .iter()
            .find(|(n, _)| n == name)
            .map(|(_, v)| v.clone()),
        Value::Entity { fields, .. } => {
            fields
                .borrow()
                .iter()
                .find(|(n, _)| n == name)
                .map(|(_, v)| v.clone())
        }
        Value::Machine { addr, .. } => cell_field(*addr, name),
        Value::Span { len, .. } if name == "len" => {
            Some(Value::Int(*len as i128, IntWidth::signed(64)))
        }
        _ => None,
    };
    found.expect("checker found this field")
}

fn assign_field(
    program: &Program,
    env: &mut [Scope],
    name: &str,
    path: &[Place],
    value: Value,
) -> Outcome<()> {
    let scope = env
        .iter_mut()
        .rev()
        .find(|s| s.contains_key(name))
        .expect("checker found this name");
    let owner = scope.get_mut(name).expect("the name was just found");
    match owner {
        Value::Pinned(at) => write_at(program, at, path, value),
        Value::Ref(at, start) => {
            let mut whole = start.as_ref().clone();
            whole.extend(path.iter().cloned());
            write_at(program, at, &whole, value)
        }
        _ => descend(program, owner, path, value),
    }
}

#[derive(Debug, Clone, PartialEq)]
pub enum Place {
    Field(String),
    Index(Value),
    Inside,
    Payload(String),
}

fn slot_of(at: i128, len: usize) -> Option<usize> {
    if at < 0 || at >= len as i128 {
        return None;
    }
    Some(at as usize)
}

fn descend(
    program: &Program,
    owner: &mut Value,
    path: &[Place],
    value: Value,
) -> Outcome<()> {
    let (first, rest) = path.split_first().expect("path is not empty");
    match (owner, first) {
        (Value::Map(pairs, types), Place::Index(key)) => {
            let key = match types {
                Some((k, _)) => retag_spelling(key.clone(), k, program),
                None => key.clone(),
            };
            if rest.is_empty() {
                put_pair(program, pairs, types.as_ref(), key, value)?;
            } else {
                let taken = {
                    let seen = pairs.borrow();
                    let Some(i) = pair_index(&seen, &key)? else {
                        return Err(Fault::KeyNotFound.into());
                    };
                    seen[i].1.clone()
                };
                let mut inner = taken;
                descend(program, &mut inner, rest, value)?;
                let index = pair_index(&pairs.borrow(), &key)?;
                if let Some(i) = index {
                    pairs.borrow_mut()[i].1 = inner;
                }
            }
        }
        (Value::List(items, _), Place::Index(Value::Int(at, _))) => {
            let (i, was) = {
                let seen = items.borrow();
                let Some(i) = slot_of(*at, seen.len()) else {
                    return Err(Fault::IndexOutOfBounds
                        .with_detail(Detail::Pair(
                            *at,
                            seen.len() as i128,
                        ))
                        .into());
                };
                (i, seen[i].clone())
            };
            if rest.is_empty() {
                let fixed = keep_type(program, &was, value);
                items.borrow_mut()[i] = fixed;
            } else {
                let mut inner = was;
                descend(program, &mut inner, rest, value)?;
                let mut back = items.borrow_mut();
                if i < back.len() {
                    back[i] = inner;
                }
            }
        }
        (
            Value::Struct {
                type_name, fields, ..
            },
            Place::Field(name),
        ) => {
            if rest.is_empty() {
                set_field(program, type_name, fields, name, value);
            } else {
                let slot = fields
                    .iter_mut()
                    .find(|(n, _)| n == name)
                    .map(|(_, v)| v)
                    .expect("checker found this field");
                descend(program, slot, rest, value)?;
            }
        }
        (
            Value::Entity {
                type_name, fields, ..
            },
            Place::Field(name),
        ) => {
            if rest.is_empty() {
                let mut taken = fields.borrow().clone();
                set_field(program, type_name, &mut taken, name, value);
                *fields.borrow_mut() = taken;
            } else {
                let mut inner = {
                    let seen = fields.borrow();
                    seen.iter()
                        .find(|(n, _)| n == name)
                        .map(|(_, v)| v.clone())
                        .expect("checker found this field")
                };
                descend(program, &mut inner, rest, value)?;
                let mut back = fields.borrow_mut();
                if let Some(slot) =
                    back.iter_mut().find(|(n, _)| n == name)
                {
                    slot.1 = inner;
                }
            }
        }
        (
            Value::Machine {
                type_name, addr, ..
            },
            Place::Field(name),
        ) => {
            let mut taken = cell_fields(*addr)
                .expect("checker ensured the cell is alive");
            if rest.is_empty() {
                set_field(program, type_name, &mut taken, name, value);
            } else {
                let slot = taken
                    .iter_mut()
                    .find(|(n, _)| n == name)
                    .map(|(_, v)| v)
                    .expect("checker found this field");
                descend(program, slot, rest, value)?;
            }
            put_cell_fields(*addr, taken);
        }
        (Value::Opt(Opt::Some(inner)), Place::Inside) => {
            if rest.is_empty() {
                **inner = value;
            } else {
                descend(program, inner, rest, value)?;
            }
        }
        (Value::Variant { fields, .. }, Place::Payload(name)) => {
            let slot = fields
                .iter_mut()
                .find(|(n, _)| n == name)
                .map(|(_, v)| v)
                .expect("checker found this field");
            if rest.is_empty() {
                *slot = value;
            } else {
                descend(program, slot, rest, value)?;
            }
        }
        _ => {
            unreachable!("checker matched the path with what it walks")
        }
    }
    Ok(())
}

fn keep_type(program: &Program, slot: &Value, value: Value) -> Value {
    match slot {
        Value::Int(_, w) => retag_spelling(value, &w.name(), program),
        Value::Float(_, bits) => {
            retag_spelling(value, &format!("f{bits}"), program)
        }
        Value::Dec(_) => retag_spelling(value, "decimal", program),
        Value::List(_, Some(inner)) => {
            retag_spelling(value, &format!("List<{inner}>"), program)
        }
        Value::Map(_, Some((key, val))) => {
            retag_spelling(value, &format!("Map<{key}, \
                                            {val}>"), program)
        }
        _ => value,
    }
}

fn set_field(
    program: &Program,
    owner: &str,
    fields: &mut Vec<(String, Value)>,
    name: &str,
    value: Value,
) {
    let declared = program
        .types
        .iter()
        .find(|d| d.name == owner)
        .and_then(|d| d.fields.iter().find(|f| f.name == name))
        .map(|f| f.ty.clone());
    for (field, slot) in fields.iter_mut() {
        if field == name {
            *slot = match &declared {
                Some(ty) => retag(value, ty, program),
                None => keep_type(program, slot, value),
            };
            return;
        }
    }
    unreachable!("checker found this field");
}

#[cfg(test)]
mod data_tests {
    use super::tests::output;

    #[test]
    fn a_value_is_copied() {
        assert_eq!(
            output(
                "struct Point { x as mut int; y as int; }
                  main() { p as Point = Point { x = 1, y = 2 };
                           q as mut Point = p.copy();
                           q.x = 9;
                           print(\"{p.x} {q.x}\"); }"
            ),
            vec!["1 9"]
        );
    }

    #[test]
    fn an_object_is_given_away() {
        assert_eq!(
            output(
                "entity Box { value as mut int; }
                  main() { a as mut Box = Box { value = 1 };
                           c as mut Box = a;
                           c.value = 9;
                           print(\"{c.value}\"); }"
            ),
            vec!["9"]
        );
    }

    #[test]
    fn an_object_goes_into_a_call_and_comes_back() {
        assert_eq!(
            output(
                "entity Box { value as mut int; }
                  bump(b as mut Box) as Box {
                      b.value = b.value + 1;
                      return b;
                  }
                  main() { a as Box = Box { value = 1 };
                           c as Box = bump(a);
                           print(\"{c.value}\"); }"
            ),
            vec!["2"]
        );
    }

    #[test]
    fn a_value_does_not_survive_a_call() {
        assert_eq!(
            output(
                "struct Point { x as mut int; }
                  bump(p as mut Point) { p.x = p.x + 1; }
                  main() { a as Point = Point { x = 1 };
                           bump(a.copy());
                           print(\"{a.x}\"); }"
            ),
            vec!["1"]
        );
    }

    #[test]
    fn printing_looks_like_writing() {
        assert_eq!(
            output(
                "struct Point { x as int; y as int; }
                  main() {
                      p as Point = Point { x = 1, y = 2 };
                      print(\"{p}\");
                  }"
            ),
            vec!["Point { x = 1, y = 2 }"]
        );
    }

    #[test]
    fn a_write_goes_up_through_values() {
        assert_eq!(
            output(
                "struct Inner { n as mut int; }
                    struct Outer { inner as mut Inner; }
                    main() { o as mut Outer = Outer { inner = Inner {
                    n = 1 } };
                             copy as Outer = o.copy();
                             o.inner.n = 9;
                             print(\"{o.inner.n} {copy.inner.n}\");
                             }"
            ),
            vec!["9 1"]
        );
    }

    #[test]
    fn an_object_inside_a_value_is_written_in_place() {
        assert_eq!(
            output(
                "entity Shared { n as mut int; }
                    struct Holder { link as mut Shared; }
                    main() { s as Shared = Shared { n = 1 };
                             h as mut Holder = Holder { link = s };
                             h.link.n = 9;
                             print(\"{h.link.n}\"); }"
            ),
            vec!["9"]
        );
    }
}

impl Drop for Value {
    fn drop(&mut self) {
        let mut rest = Vec::new();
        self.give_children(&mut rest);
        while let Some(mut next) = rest.pop() {
            next.give_children(&mut rest);
        }
    }
}

impl Value {
    fn give_children(&mut self, rest: &mut Vec<Value>) {
        match self {
            Value::Opt(Opt::Some(inner)) => {
                let taken =
                    std::mem::replace(&mut **inner, Value::Unit);
                rest.push(taken);
            }
            Value::Struct { fields, .. }
            | Value::Variant { fields, .. } => {
                let taken = std::mem::take(fields);
                rest.extend(taken.into_iter().map(|(_, v)| v));
            }
            Value::Entity { fields, .. } => {
                if Rc::strong_count(fields) == 1 {
                    if let Ok(mut own) = fields.try_borrow_mut() {
                        let taken = std::mem::take(&mut *own);
                        rest.extend(taken.into_iter().map(|(_, v)| v));
                    }
                }
            }
            Value::List(items, _) => {
                if Rc::strong_count(items) == 1 {
                    if let Ok(mut own) = items.try_borrow_mut() {
                        rest.append(&mut own);
                    }
                }
            }
            Value::Map(pairs, _) => {
                if Rc::strong_count(pairs) == 1 {
                    if let Ok(mut own) = pairs.try_borrow_mut() {
                        for (k, v) in std::mem::take(&mut *own) {
                            rest.push(k);
                            rest.push(v);
                        }
                    }
                }
            }
            _ => {}
        }
    }
}

#[cfg(test)]
mod deep_tests {
    use super::tests::output;

    fn long_list(n: usize, then: &str) -> String {
        format!(
            "entity N {{ v as int; next as mut ~N; }}
             build(n as int) as ~N {{
                 head_from as List<N> = []; head as mut ~N =
                 head_from.first();
                 for i in 0..n {{
                     node as mut N = N {{ v = 1, next~ }};
                     node.next = head;
                     head = node;
                 }}
                 return head;
             }}
             main() {{ a as ~N = build({n}); {then} }}"
        )
    }

    #[test]
    fn a_long_chain_is_freed() {
        let freed = long_list(50_000, "print(\"готово\");");
        assert_eq!(output(&freed), ["готово"]);
    }

    #[test]
    fn a_long_chain_is_compared_and_printed() {
        let same = long_list(
            20_000,
            "b as ~N = build(20000); print(\"{a == b}\");",
        );
        assert_eq!(output(&same), ["true"]);
        let shown = output(&long_plain(20_000));
        assert!(shown[0].starts_with(
            "N { v = 1, next = [N { v = 1, next = ["
        ));
        assert_eq!(shown[0].matches("N {").count(), 20_000);
    }

    fn long_plain(n: usize) -> String {
        format!(
            "entity N {{ v as int; next as mut List<N>; }}
             build(n as int) as N {{
                 node as mut N = N {{ v = 1, next = [] }};
                 for i in 0..n - 1 {{
                     node = N {{ v = 1, next = [node] }};
                 }}
                 return node;
             }}
             main() {{ a as N = build({n}); print(\"{{a}}\"); }}"
        )
    }
}

fn own_method(program: &Program, owner: &Value, name: &str) -> bool {
    let Value::Struct { type_name, .. } = owner else {
        return false;
    };
    program
        .types
        .iter()
        .find(|d| d.name == *type_name)
        .is_some_and(|d| d.methods.iter().any(|m| m.name == name))
}

fn copy_whole(value: &Value) -> Value {
    match value {
        Value::Struct { type_name, fields } => Value::Struct {
            type_name: type_name.clone(),
            fields: fields
                .iter()
                .map(|(n, v)| (n.clone(), copy_whole(v)))
                .collect(),
        },
        Value::Variant {
            enum_name,
            variant,
            fields,
        } => Value::Variant {
            enum_name: enum_name.clone(),
            variant: variant.clone(),
            fields: fields
                .iter()
                .map(|(n, v)| (n.clone(), copy_whole(v)))
                .collect(),
        },
        Value::Opt(Opt::Some(inner)) => {
            Value::Opt(Opt::Some(Box::new(copy_whole(inner))))
        }
        Value::List(items, item_type) => Value::List(
            Rc::new(RefCell::new(items.borrow().clone())),
            item_type.clone(),
        ),
        Value::Map(pairs, types) => Value::Map(
            Rc::new(RefCell::new(pairs.borrow().clone())),
            types.clone(),
        ),
        other => other.clone(),
    }
}

fn build(
    program: &Program,
    d: &TypeDecl,
    args: Vec<Value>,
    out: &mut dyn Output,
    depth: u32,
) -> Outcome<Value> {
    let Some(make) = d.make.as_ref() else {
        let mut laid: Vec<(String, Value)> = Vec::new();
        for f in &d.fields {
            let v = match &f.default {
                Some(e) => eval(program, e, &mut vec![], out, depth)?,
                None => Value::Unit,
            };
            laid.push((f.name.clone(), retag(v, &f.ty, program)));
        }
        return Ok(publish(wrap(d, laid)));
    };
    if depth >= MAX_CALL_DEPTH {
        return Err(Fault::StackLimitExceeded.into());
    }
    let mut frame = frame();
    for (p, value) in make.params.iter().zip(args) {
        frame[0].insert(p.name.clone(), retag(value, &p.ty, program));
    }
    let flow = unwound(exec_statements(
        program,
        &make.body.statements,
        &mut frame,
        out,
        depth + 1,
    ));
    let closed = leave_frame(program, frame, out, depth);
    let Flow::Return(Some(value)) = after_block(flow, closed)? else {
        unreachable!("проверка требует ответа на каждом пути");
    };
    Ok(publish(match &make.result {
        Some(ty) => retag(value, ty, program),
        None => value,
    }))
}

fn publish(value: Value) -> Value {
    if let Value::Machine { type_name, addr } = &value {
        OWNERS.with(|o| o.borrow_mut().own(*addr));
        return Value::Cell {
            type_name: type_name.clone(),
            addr: *addr,
        };
    }
    let mut value = value;
    if matches!(&value, Value::Opt(Opt::Some(_))) {
        let Some(Opt::Some(inner)) = value.take_opt() else {
            unreachable!("just matched")
        };
        return Value::Opt(Opt::Some(Box::new(publish(*inner))));
    }
    value
}

fn wrap(d: &TypeDecl, fields: Vec<(String, Value)>) -> Value {
    match d.kind {
        TypeKind::Struct => Value::Struct {
            type_name: d.name.clone(),
            fields,
        },
        TypeKind::Cell => {
            let addr = cell_create(CellState {
                type_name: d.name.clone(),
                fields,
                post: Mailbox::default(),
            });
            Value::Machine {
                type_name: d.name.clone(),
                addr,
            }
        }
        TypeKind::Entity => Value::Entity {
            type_name: d.name.clone(),
            fields: Rc::new(RefCell::new(fields)),
        },
    }
}
fn call_method(
    program: &Program,
    owner: Value,
    name: &str,
    args: Vec<Value>,
    out: &mut dyn Output,
    depth: u32,
    at: Span,
) -> Outcome<Value> {
    if let Value::Cell { type_name, .. }
    | Value::Addr { type_name, .. }
    | Value::Machine { type_name, .. } = &owner
        && program
            .types
            .iter()
            .find(|d| d.name == *type_name)
            .and_then(|d| d.methods.iter().find(|m| m.name == name))
            .is_some_and(|m| m.atomic)
    {
        return turn(program, &owner, name, args, out, depth, at);
    }
    call_method_body(program, owner, name, args, out, depth, at)
}

fn call_method_body(
    program: &Program,
    owner: Value,
    name: &str,
    args: Vec<Value>,
    out: &mut dyn Output,
    depth: u32,
    at: Span,
) -> Outcome<Value> {
    let owner = match owner {
        Value::Cell { .. } | Value::Addr { .. } => machine_of(&owner),
        other => other,
    };
    let name = match name.strip_suffix('~') {
        Some(plain) => {
            remember_undo(program, &owner, &args);
            plain
        }
        None => name,
    };
    if matches!(owner, Value::List(..)) {
        return list_method(program, &owner, name, args, at);
    }
    if matches!(owner, Value::Map(..)) {
        return map_method(program, &owner, name, args);
    }
    if matches!(owner, Value::Arena(_) | Value::Span { .. }) {
        return arena_method(program, owner, name, args, None);
    }
    if let Value::Str(text) = &owner {
        return Ok(Value::Int(
            text.chars().count() as i128,
            IntWidth::signed(64),
        ));
    }
    let type_name = match &owner {
        Value::Struct { type_name, .. }
        | Value::Entity { type_name, .. }
        | Value::Machine { type_name, .. } => type_name,
        _ => unreachable!(
            "checker ensured the receiver has methods"
        ),
    };
    let d = program
        .types
        .iter()
        .find(|t| t.name == *type_name)
        .expect("checker found this type");
    let m = d
        .methods
        .iter()
        .find(|m| m.name == name)
        .expect("checker found this method");
    let (answer, _) = run_with_receiver(
        program, owner, &m.params, args, &m.body, out, depth,
    )?;
    Ok(match &m.result {
        Some(ty) => retag(answer, ty, program),
        None => answer,
    })
}

fn run_with_receiver(
    program: &Program,
    receiver: Value,
    params: &[Param],
    args: Vec<Value>,
    body: &Block,
    out: &mut dyn Output,
    depth: u32,
) -> Outcome<(Value, Value)> {
    if depth >= MAX_CALL_DEPTH {
        return Err(Fault::StackLimitExceeded.into());
    }
    let mut frame = frame();
    frame[0].insert("state".to_string(), receiver);
    for (p, value) in params.iter().zip(args) {
        frame[0].insert(p.name.clone(), retag(value, &p.ty, program));
    }
    let flow = unwound(exec_statements(
        program,
        &body.statements,
        &mut frame,
        out,
        depth + 1,
    ));
    let receiver = frame[0].remove("state").unwrap_or(Value::Unit);
    let closed = leave_frame(program, frame, out, depth);
    let flow = after_block(flow, closed)?;
    let answer = match flow {
        Flow::Return(Some(value)) => value,
        _ => Value::Unit,
    };
    Ok((answer, receiver))
}

#[cfg(test)]
mod method_tests {
    use super::Fault;
    use super::arena_tests::fault_of;
    use super::tests::output;

    #[test]
    fn a_constructor_fills_the_fields() {
        assert_eq!(
            output(
                "entity Box { value as int;
                                 make(value as int) as State {
                                 State { value = value } }
                                 shown() as int {
                                 return state.value; } }
                    main() { b as Box = Box(7);
                    print(\"{b.shown()}\"); }"
            ),
            vec!["7"]
        );
    }

    #[test]
    fn a_default_is_computed_at_every_build() {
        assert_eq!(
            output(
                "entity Counter { n as mut int = 0;
                                     make() as State { State { } }
                                     bump() mut { state.n =
                                     state.n + 1; }
                                     shown() as int {
                                     return state.n; } }
                    main() { a as mut Counter = Counter();
                             b as Counter = Counter();
                             a.bump();
                             print(\"{a.shown()} {b.shown()}\"); }"
            ),
            vec!["1 0"]
        );
    }

    #[test]
    fn a_method_of_a_value_sees_a_copy() {
        assert_eq!(
            output(
                "struct Money { amount as int;
                                   doubled() as int {
                                   return state.amount * 2; } }
                    main() { m as Money = Money { amount = 21 };
                             print(\"{m.doubled()} {m.amount}\"); }"
            ),
            vec!["42 21"]
        );
    }

    #[test]
    fn a_method_through_a_mut_ref_changes_the_original() {
        assert_eq!(
            output(
                "entity Box { value as mut int;
                                 make(value as int) as State {
                                 State { value = value } }
                                 bump() mut { state.value =
                                 state.value + 1; } }
                    main() { a as mut Box = Box(1);
                             edit as MutRef<Box> = a.mut_ref();
                             edit.bump();
                             print(\"{a.value}\"); }"
            ),
            vec!["2"]
        );
    }

    #[test]
    fn a_constructor_fills_the_object_itself() {
        assert_eq!(
            output(
                "struct S {
                     n as mut i8;

                     make() as State {
                         State { n = 7 }
                     }
                 }

                 main() {
                     s as S = S();
                     print(\"{s.n}\");
                 }"
            ),
            vec!["7"]
        );
    }

    #[test]
    fn a_field_keeps_the_width_its_declaration_gave() {
        assert_eq!(
            fault_of(
                "struct S {
                     n as mut i8;

                     make() as State {
                         State { n = 127 }
                     }
                 }

                 main() {
                     s as S = S();
                     s.n + 1~;
                 }"
            ),
            Fault::ArithmeticOverflow
        );
    }

    #[test]
    fn a_variant_payload_keeps_its_declared_width() {
        assert_eq!(
            fault_of(
                "enum E { N(x as i8) }

                 main() {
                     e as E = E::N { x = 127 };
                     got as i8 = match e {
                         E::N(x) => x + 1,
                     };
                     got~;
                 }"
            ),
            Fault::ArithmeticOverflow
        );
    }

    #[test]
    fn through_an_empty_value() {
        assert_eq!(
            output(
                "struct P {
                     x as int;
                     add(n as int) as int { return state.x + n; }
                 }
                 loud() as int { print(\"считал\"); return 1; }
                 main() {
                     p_from as List<P> = []; p as ~P = p_from.first();
                     q as ~P = P { x = 4 };
                     px as int = p?.x.or(0);
                     pc as int = p.then { |v| v.add(loud()) }.or(0);
                     qx as int = q?.x.or(0);
                     qc as int = q.then { |v| v.add(loud()) }.or(0);
                     print(\"{px} {pc} {qx} {qc}\");
                 }"
            ),
            vec!["считал", "0 0 4 5"]
        );
    }
}

#[cfg(test)]
mod variant_tests {
    use super::tests::output;

    const ANSWER: &str = "enum Answer { Yes, No, Later(days as int) }
                          ";

    #[test]
    fn data_travel_with_the_variant() {
        assert_eq!(
            output(&format!(
                "{ANSWER}main() {{
                a as Answer = Answer::Later {{ days = 3 }};
                s as string = match a {{
                    Answer::Yes => \"да\",
                    Answer::No => \"нет\",
                    Answer::Later(days) => \"через {{days}}\",
                }};
                print(s); }}"
            )),
            vec!["через 3"]
        );
    }

    #[test]
    fn printing_looks_like_writing() {
        assert_eq!(
            output(&format!(
                "{ANSWER}main() {{
                print(\"{{Answer::Yes}}\");
                a as Answer = Answer::Later {{ days = 3 }};
                print(\"{{a}}\"); }}"
            )),
            vec!["Answer::Yes", "Answer::Later { days = 3 }"]
        );
    }
}

fn list_method(
    program: &Program,
    owner: &Value,
    name: &str,
    mut args: Vec<Value>, at: Span,
) -> Outcome<Value> {
    let Value::List(items, item_type) = owner else {
        unreachable!("checker saw a list");
    };
    Ok(match name {
        "len" => Value::Int(
            items.borrow().len() as i128,
            IntWidth::signed(64),
        ),
        "is_empty" => Value::Bool(items.borrow().is_empty()),
        "pop" => match items.borrow_mut().pop() {
            Some(value) => {
                Value::Opt(Opt::Some(Box::new(value)))
            }
            None => absent_at(Reason::IndexOutOfBounds, at),
        },
        "push" => {
            let value = args.remove(0);
            let value = match item_type {
                Some(ty) => retag_spelling(value, ty, program),
                None => value,
            };
            items.borrow_mut().push(value);
            Value::Unit
        }
        "copy" => Value::List(
            Rc::new(RefCell::new(items.borrow().clone())),
            item_type.clone(),
        ),
        "first" | "last" | "at" => {
            let taken = items.borrow();
            let at = match name {
                "first" => 0,
                "last" => taken.len() as i128 - 1,
                _ => {
                    let Value::Int(at, _) = args[0] else {
                        unreachable!("place is an integer");
                    };
                    at
                }
            };
            match slot_of(at, taken.len()) {
                Some(i) => {
                    Value::Opt(Opt::Some(Box::new(taken[i].clone())))
                }
                None => absent(Reason::IndexOutOfBounds),
            }
        }
        "all" | "found" => {
            let inner = item_type.as_deref().and_then(|t| {
                lang_tree::parse_canonical(t)?
                    .optional_inner()
                    .map(ToString::to_string)
            });
            let mut kept = Vec::new();
            for item in items.borrow().iter() {
                match item {
                    Value::Opt(Opt::Some(v)) => {
                        kept.push((**v).clone())
                    }
                    Value::Opt(Opt::Empty(cause)) if name == "all" => {
                        return Ok(Value::Opt(Opt::Empty(*cause)));
                    }
                    _ => {}
                }
            }
            let list = Value::List(Rc::new(RefCell::new(kept)), inner);
            if name == "all" {
                Value::Opt(Opt::Some(Box::new(list)))
            } else {
                list
            }
        }
        other => unreachable!("checker missed method `{other}`"),
    })
}

#[cfg(test)]
mod list_tests {
    use super::tests::{build, output};
    use super::*;

    #[test]
    fn a_list_prints_as_it_is_written() {
        assert_eq!(
            output(
                "main() { a as List<int> = [1, 2, 3];
                    print(\"{a}\"); }"
            ),
            vec!["[1, 2, 3]"]
        );
    }

    #[test]
    fn pop_shortens_the_list_and_returns_the_last() {
        assert_eq!(
            output(
                "main() { a as mut List<int> = [1, 2, 3];
                     print(\"{a.pop().or(0)}\");
                     print(\"{a.pop().or(0)}\");
                     print(\"{a.pop().or(0)}\");
                     print(\"{a.pop().or(-1)}\");
                     print(\"{a.len()}\"); }"
            ),
            vec!["3", "2", "1", "-1", "0"]
        );
    }

    #[test]
    fn assignment_does_not_copy_the_list() {
        assert_eq!(
            output(
                "main() { a as mut List<int> = [1];
                             b as mut List<int> = a;
                             b.push(2);
                             print(\"{b}\"); }"
            ),
            vec!["[1, 2]"]
        );
    }

    #[test]
    fn a_walk_asks_for_the_copy_by_word() {
        assert_eq!(
            output(
                "main() { a as mut List<int> = [1, 2];
                             for n in a.copy() { a.push(n); }
                             print(\"{a}\"); }"
            ),
            vec!["[1, 2, 1, 2]"]
        );
    }

    #[test]
    fn a_growing_list_names_its_fault() {
        let program = build(
            "main() { a as mut List<int> = [1, 2];
                      for n in a { a.push(n); } }",
        );
        let mut lines: Vec<String> = Vec::new();
        assert_eq!(
            run(&program, &mut lines).expect_err("ожидалась авария"),
            Escape::Fault(Fault::CollectionModifiedDuringIteration)
        );
        let program = build(
            "f(xs as mut List<int>) as int {
                 for x in xs { xs.push(2); return 1; }
                 return 0;
             }
             main() { xs as mut List<int> = [1]; print(f(xs)); }",
        );
        let mut lines: Vec<String> = Vec::new();
        assert_eq!(
            run(&program, &mut lines).expect_err("ожидалась авария"),
            Escape::Fault(Fault::CollectionModifiedDuringIteration)
        );
    }

    #[test]
    fn a_walk_sees_a_write_to_the_element() {
        assert_eq!(
            output(
                "main() { a as mut List<int> = [1, 2];
                             for n in a {
                                 print(\"{n}\");
                                 if n == 1 { a[1] = 9; } } }"
            ),
            vec!["1", "9"]
        );
    }

    #[test]
    fn a_copy_is_a_second_list() {
        assert_eq!(
            output(
                "main() { a as mut List<int> = [1];
                             b as mut List<int> = a.copy();
                             b.push(2);
                             print(\"{a} {b}\"); }"
            ),
            vec!["[1] [1, 2]"]
        );
    }

    #[test]
    fn a_nested_copy_is_written_by_a_walk() {
        assert_eq!(
            output(
                "main() { outer as List<List<int>> = [[1], [2]];
                             twin as mut List<List<int>> = [];
                             for i in 0..outer.len() {
                                 twin.push(outer[i].copy());
                             }
                             twin[0].push(5);
                             print(\"{outer} {twin}\"); }"
            ),
            vec!["[[1], [2]] [[1, 5], [2]]"]
        );
    }

    #[test]
    fn a_list_grows_by_one() {
        assert_eq!(
            output(
                "main() { a as mut List<int> = [];
                             a.push(7);
                             print(\"{a.len()} {a.is_empty()}\"); }"
            ),
            vec!["1 false"]
        );
    }
}

fn at_list(items: &Rc<RefCell<Vec<Value>>>, at: i128)
    -> Outcome<Value>
{
    let xs = items.borrow();
    let Some(i) = slot_of(at, xs.len()) else {
        return Err(Fault::IndexOutOfBounds.into());
    };
    Ok(xs[i].clone())
}

fn behind(v: &Value) -> Outcome<Value> {
    match v {
        Value::Pinned(at) => Ok(at.borrow().clone()),
        Value::Ref(at, path) => read_at(&at.borrow(), path),
        other => Ok(other.clone()),
    }
}

fn pointed(v: &Value) -> Outcome<Value> {
    match v {
        Value::Ptr { at, path, .. } => read_at(&at.borrow(), path),
        other => Ok(other.clone()),
    }
}

fn read_at(owner: &Value, path: &[Place]) -> Outcome<Value> {
    let mut here = owner.clone();
    for step in path {
        here = match (step, &here) {
            (Place::Field(name), _) => field_of(&here, name),
            (Place::Index(Value::Int(i, _)), Value::List(xs, _)) => {
                at_list(xs, *i)?
            }
            (Place::Inside, Value::Opt(Opt::Some(v))) => (**v).clone(),
            (Place::Payload(name), Value::Variant { fields, .. }) => {
                fields
                    .iter()
                    .find(|(n, _)| n == name)
                    .map(|(_, v)| v.clone())
                    .expect("checker found this field")
            }
            (Place::Index(key), Value::Map(pairs, _)) => {
                let at = pair_index(&pairs.borrow(), key)?
                    .ok_or(Fault::KeyNotFound)?;
                pairs.borrow()[at].1.clone()
            }
            _ => unreachable!("checker walked this path"),
        };
    }
    Ok(here)
}

fn place_value(
    env: &[Scope],
    name: &str,
    path: &[Place],
) -> Outcome<Value> {
    let held = env
        .iter()
        .rev()
        .find_map(|s| s.get(name))
        .expect("checker found this name");
    match held {
        Value::Pinned(at) => read_at(&at.borrow(), path),
        Value::Ref(at, start) => {
            let mut whole = start.as_ref().clone();
            whole.extend(path.iter().cloned());
            read_at(&at.borrow(), &whole)
        }
        other => read_at(other, path),
    }
}

fn compound_span(a: &AssignStmt) -> Span {
    a.name_span.to(a.value.span)
}

fn raw_ref(
    env: &[Scope],
    e: &Expr,
) -> Option<(Rc<RefCell<Value>>, Vec<Place>)> {
    let ExprKind::Name(name) = &e.kind else {
        return None;
    };
    match env.iter().rev().find_map(|s| s.get(name)) {
        Some(Value::Ref(at, path)) => {
            Some((Rc::clone(at), path.as_ref().clone()))
        }
        _ => None,
    }
}

fn named_ref(at: Span) -> bool {
    matches!(checked_types::of(at), Some(Ty::Ref(_) | Ty::MutRef(_)))
}

fn eval_arg(
    program: &Program,
    e: &Expr,
    env: &mut Vec<Scope>,
    out: &mut dyn Output,
    depth: u32,
) -> Outcome<Value> {
    if let ExprKind::Name(name) = &e.kind {
        let raw = env.iter().rev().find_map(|s| s.get(name));
        if let Some(r @ Value::Ref(..)) = raw {
            return Ok(r.clone());
        }
    }
    eval(program, e, env, out, depth)
}

fn make_ref(
    program: &Program,
    place: &Expr,
    env: &mut Vec<Scope>,
    out: &mut dyn Output,
    depth: u32,
) -> Outcome<Value> {
    let (root, steps) =
        place_path(program, place, env, out, depth)?;
    let ExprKind::Name(name) = &root.kind else {
        unreachable!("checker made a reference only to a place");
    };
    let slot = env
        .iter_mut()
        .rev()
        .find_map(|s| s.get_mut(name))
        .expect("checker found this name");
    let (at, path) = match slot {
        Value::Ref(at, path) => {
            let mut path = path.as_ref().clone();
            path.extend(steps);
            (Rc::clone(at), path)
        }
        Value::Pinned(at) => (Rc::clone(at), steps),
        held => {
            let at = Rc::new(RefCell::new(held.clone()));
            *held = Value::Pinned(Rc::clone(&at));
            (at, steps)
        }
    };
    reach(&at.borrow(), &path)?;
    Ok(Value::Ref(at, Rc::new(path)))
}

fn reach(owner: &Value, path: &[Place]) -> Outcome<()> {
    let mut here = owner.clone();
    for step in path {
        if let (Place::Index(Value::Int(i, _)), Value::List(xs, _)) =
            (step, &here)
        {
            let len = xs.borrow().len();
            if slot_of(*i, len).is_none() {
                return Err(Fault::IndexOutOfBounds
                    .with_detail(Detail::Pair(*i, len as i128))
                    .into());
            }
        }
        if let (Place::Index(key), Value::Map(pairs, _)) =
            (step, &here)
        {
            if pair_index(&pairs.borrow(), key)?.is_none() {
                return Err(Fault::KeyNotFound.into());
            }
        }
        here = read_at(&here, std::slice::from_ref(step))?;
    }
    Ok(())
}

fn write_at(
    program: &Program,
    at: &Rc<RefCell<Value>>,
    path: &[Place],
    value: Value,
) -> Outcome<()> {
    if path.is_empty() {
        let fixed = keep_type(program, &at.borrow(), value);
        *at.borrow_mut() = fixed;
        return Ok(());
    }
    let mut inner = at.borrow().clone();
    descend(program, &mut inner, path, value)?;
    *at.borrow_mut() = inner;
    Ok(())
}

#[cfg(test)]
mod ref_tests {
    use super::tests::output;

    const P: &str = "struct P { x as mut int; }
        bump(w as MutRef<P>) { w.x = w.x + 1; }
        ";

    fn run(body: &str) -> Vec<String> {
        output(&[P, body].concat())
    }

    #[test]
    fn a_mut_ref_changes_the_place_of_the_caller() {
        assert_eq!(
            run("main() {
                     p as mut P = P { x = 1 };
                     edit as MutRef<P> = p.mut_ref();
                     bump(edit);
                     print(\"{p.x}\");
                 }"),
            vec!["2"]
        );
    }

    #[test]
    fn a_reference_to_an_element_changes_the_element() {
        assert_eq!(
            run("main() {
                     ps as mut List<P> = [P { x = 1 }, P { x = 5 }];
                     second as MutRef<P> = ps[1].mut_ref();
                     bump(second);
                     print(\"{ps[0].x} {ps[1].x}\");
                 }"),
            vec!["1 6"]
        );
    }

    #[test]
    fn a_walk_through_a_mut_ref_changes_every_element() {
        assert_eq!(
            run("main() {
                     ps as mut List<P> = [P { x = 1 }, P { x = 5 }];
                     all as MutRef<List<P>> = ps.mut_ref();
                     for p in all {
                         bump(p);
                     }
                     all.push(P { x = 9 });
                     print(\"{ps}\");
                 }"),
            vec!["[P { x = 2 }, P { x = 6 }, P { x = 9 }]"]
        );
    }

    #[test]
    fn a_walk_through_a_map_reference_gives_keys_in_order() {
        assert_eq!(
            run("main() {
                     m as mut Map<string, int> = Map();
                     m.put(\"b\", 2);
                     m.put(\"a\", 1);
                     view as Ref<Map<string, int>> = m.ref();
                     for key in view {
                         print(\"{key} {view.get(key).or(0)}\");
                     }
                     s as string = \"a\";
                     r as Ref<string> = s.ref();
                     print(\"{m.get(r).or(0)}\");
                 }"),
            vec!["b 2", "a 1", "1"]
        );
    }

    #[test]
    fn a_whole_write_through_a_mut_ref_replaces_the_value() {
        assert_eq!(
            run("main() {
                     p as mut P = P { x = 1 };
                     edit as MutRef<P> = p.mut_ref();
                     edit = P { x = 7 };
                     print(\"{p.x}\");
                 }"),
            vec!["7"]
        );
    }

    #[test]
    fn a_step_through_a_mut_ref_changes_what_is_inside() {
        assert_eq!(
            run("main() {
                     found as mut ~P = P { x = 1 };
                     edit as MutRef<~P> = found.mut_ref();
                     edit.then { |p|
                         bump(p);
                     };
                     z as P = P { x = 0 };
                     print(\"{found.or(z).x}\");
                 }"),
            vec!["2"]
        );
    }

    #[test]
    fn a_match_through_a_mut_ref_changes_the_data() {
        assert_eq!(
            run("enum Held { One(p as P), Nothing, }
                 seven(w as MutRef<P>) as int {
                     w.x = 7;
                     return w.x;
                 }
                 main() {
                     h as mut Held = Held::One { p = P { x = 1 } };
                     edit as MutRef<Held> = h.mut_ref();
                     n as int = match edit {
                         Held::One(p) => seven(p),
                         Held::Nothing => 0,
                     };
                     print(\"{n} {h}\");
                 }"),
            vec!["7 Held::One { p = P { x = 7 } }"]
        );
    }
}

#[cfg(test)]
mod index_tests {
    #[test]
    fn a_place_is_counted_before_a_value() {
        assert_eq!(
            output(
                "at() as int { print(\"место\"); return 0; }
                 what() as int { print(\"значение\"); return 7; }
                 main() {
                     items as mut List<int> = [1];
                     items[at()] = what();
                     print(\"{items[0]}\");
                 }"
            ),
            vec!["место", "значение", "7"]
        );
    }

    use super::tests::{build, output};
    use super::*;

    fn fault(src: &str) -> Fault {
        let program = build(src);
        let mut out: Vec<String> = Vec::new();
        match run(&program, &mut out).expect_err("ожидалась авария")
        {
            Escape::Fault(f) => f,
            other => panic!("ожидалась авария, а получено {other:?}"),
        }
    }

    #[test]
    fn a_place_is_read_and_written() {
        assert_eq!(
            output(
                "main() { nums as mut List<int> = [10, 20, 30];
                             nums[1] = 25;
                             nums[0] = nums[0] + 5;
                             print(\"{nums}\"); }"
            ),
            vec!["[15, 25, 30]"]
        );
    }

    #[test]
    fn a_place_past_the_end_is_a_fault() {
        assert_eq!(
            fault(
                "main() { nums as List<int> = [1, 2];
                            print(\"{nums[5]}\"); }"
            ),
            Fault::IndexOutOfBounds
        );
        assert_eq!(
            fault(
                "main() { nums as mut List<int> = [1];
                            nums[9] = 0; }"
            ),
            Fault::IndexOutOfBounds
        );
    }

    #[test]
    fn a_stale_list_path_is_a_fault_not_a_panic() {
        let xs = Rc::new(RefCell::new(vec![Value::Int(
            1,
            IntWidth::signed(64),
        )]));
        let seen = read_at(
            &Value::List(Rc::clone(&xs), None),
            &[Place::Index(Value::Int(4, IntWidth::signed(64)))],
        );
        assert!(matches!(
            seen,
            Err(Escape::Fault(f)) if f == Fault::IndexOutOfBounds
        ));
    }

    #[test]
    fn there_are_no_places_from_the_end() {
        assert_eq!(
            fault(
                "main() { nums as List<int> = [1, 2];
                            print(\"{nums[0 - 1]}\"); }"
            ),
            Fault::IndexOutOfBounds
        );
    }

    #[test]
    fn within_answers_yes_and_no() {
        assert_eq!(
            output(
                "main() { nums as List<int> = [1, 2];
                             if 1 within nums { print(\"да\"); }
                             if 9 within nums { print(\"нет\"); }
                             else { print(\"за краем\"); } }"
            ),
            vec!["да", "за краем"]
        );
    }

    #[test]
    fn the_strict_end_is_a_sign() {
        assert_eq!(
            fault(
                "main() { none as List<int> = [];
                   print(\"{none[0]}\"); }"
            ),
            Fault::IndexOutOfBounds
        );
    }

    #[test]
    fn a_soft_read_never_faults() {
        assert_eq!(
            output(
                "main() { none as List<int> = [];
                             print(\"{none.first().or(42)}\");
                             print(\"{none.at(3).or(-1)}\"); }"
            ),
            vec!["42", "-1"]
        );
    }

    #[test]
    fn an_integer_map_key_remains_a_key_on_write() {
        assert_eq!(
            output(
                "main() { m as mut Map<int, int> = Map();
                          m[0] = 7; m[0] = 8;
                          print(\"{m.len()} {m[0]}\"); }"
            ),
            vec!["1 8"]
        );
    }

    #[test]
    fn empty_collections_keep_their_element_width() {
        for src in [
            "main() { xs as mut List<i8> = [];
                      xs.push(127); xs[0] + 1~; }",
            "main() { xs as mut List<i8> = []; xs = [];
                      xs.push(127); xs[0] + 1~; }",
            "main() { xs as mut List<i8> = [];
                      ys as mut List<i8> = xs.copy();
                      ys.push(127); ys[0] + 1~; }",
            "main() { m as mut Map<int, i8> = Map();
                      m.put(0, 127); m[0] + 1~; }",
            "main() { m as mut Map<int, i8> = Map();
                      m[0] = 127; m[0] + 1~; }",
            "main() { m as mut Map<int, i8> = Map();
                      m = Map(); m[0] = 127;
                      m[0] + 1~; }",
        ] {
            assert_eq!(fault(src), Fault::ArithmeticOverflow);
        }
    }

    #[test]
    fn a_map_copy_is_a_second_map() {
        assert_eq!(
            output(
                "main() { m as mut Map<int, int> = Map();
                             m.put(1, 1);
                             n as mut Map<int, int> = m.copy();
                             n.put(2, 2);
                             print(\"{m} {n}\"); }"
            ),
            vec!["Map { 1 = 1 } Map { 1 = 1, 2 = 2 }"]
        );
    }

    #[test]
    fn an_empty_map_is_shown_without_inner_spaces() {
        assert_eq!(
            output(
                "main() { m as Map<int, int> = Map();
                             print(\"[{m}]\"); }"
            ),
            vec!["[Map {}]"]
        );
    }
}

fn map_method(
    program: &Program,
    owner: &Value,
    name: &str,
    mut args: Vec<Value>,
) -> Outcome<Value> {
    let Value::Map(pairs, types) = owner else {
        unreachable!("checker ensured this is a map");
    };
    Ok(match name {
        "len" => Value::Int(
            pairs.borrow().len() as i128,
            IntWidth::signed(64),
        ),
        "is_empty" => Value::Bool(pairs.borrow().is_empty()),
        "put" => {
            let value = args.remove(1);
            let key = args.remove(0);
            put_pair(program, pairs, types.as_ref(), key, value)?;
            Value::Unit
        }
        "get" => {
            let key = behind(&args.remove(0))?;
            let key = match types {
                Some((k, _)) => retag_spelling(key, k, program),
                None => key,
            };
            let taken = pairs.borrow();
            match pair_index(&taken, &key)? {
                Some(i) => {
                    Value::Opt(Opt::Some(Box::new(taken[i].1.clone())))
                }
                None => absent(Reason::KeyNotFound),
            }
        }
        "keys" => {
            let taken: Vec<Value> = pairs
                .borrow()
                .iter()
                .map(|(k, _)| k.clone())
                .collect();
            Value::List(
                Rc::new(RefCell::new(taken)),
                types.as_ref().map(|(k, _)| k.clone()),
            )
        }
        "copy" => Value::Map(
            Rc::new(RefCell::new(pairs.borrow().clone())),
            types.clone(),
        ),
        other => unreachable!("checker missed method `{other}`"),
    })
}

fn put_pair(
    program: &Program,
    pairs: &Rc<RefCell<Vec<(Value, Value)>>>,
    types: Option<&(String, String)>,
    key: Value,
    value: Value,
) -> Outcome<()> {
    let (key, value) = match types {
        Some((k, v)) => {
            (retag_spelling(key, k, program), retag_spelling(value, v, program))
        }
        None => (key, value),
    };
    let candidates = pairs.borrow().clone();
    let index = pair_index(&candidates, &key)?;
    let mut taken = pairs.borrow_mut();
    if let Some(i) = index {
        taken[i].1 = value;
        return Ok(());
    }
    taken.push((key, value));
    Ok(())
}

#[cfg(test)]
mod generic_tests {
    use super::tests::output;

    #[test]
    fn one_body_runs_for_every_type() {
        assert_eq!(
            output(
                "identity<T>(value as T) as T { return value; }
                    main() { a as int = identity(1);
                             b as string = identity(\"раз\");
                             print(\"{a} {b}\"); }"
            ),
            vec!["1 раз"]
        );
    }

    #[test]
    fn a_generic_builds_a_list_of_anything() {
        assert_eq!(
            output(
                "pair<T>(a as T, b as T) as List<T> {
                        result as mut List<T> = [];
                        result.push(a);
                        result.push(b);
                        return result; }
                    main() {
                        nums as List<int> = pair(1, 2);
                        words as List<string> =
                            pair(\"a\", \"b\");
                        print(\"{nums} {words}\"); }"
            ),
            vec![r#"[1, 2] ["a", "b"]"#]
        );
    }
}

fn fits(at: i128, len: usize) -> Option<usize> {
    let i = usize::try_from(at).ok()?;
    if i >= len {
        return None;
    }
    Some(i)
}

fn arena_method(
    program: &Program,
    owner: Value,
    name: &str,
    args: Vec<Value>,
    element: Option<Ty>,
) -> Outcome<Value> {
    let label = match &owner {
        Value::Arena(store) | Value::Span { store, .. } => {
            store.borrow().label
        }
        _ => unreachable!("checker found an arena method"),
    };
    let got = arena_call(program, owner, name, args, element);
    got.map_err(|e| match e {
        Escape::Fault(f) if f == Fault::ArenaExhausted => {
            Escape::Fault(f.with_detail(Detail::Arena(label)))
        }
        other => other,
    })
}

fn arena_call(
    program: &Program,
    owner: Value,
    name: &str,
    args: Vec<Value>,
    element: Option<Ty>,
) -> Outcome<Value> {
    let read = std::iter::once(&owner).chain(args.iter());
    for v in read {
        let alive = match v {
            Value::Arena(store) | Value::Span { store, .. } => {
                store.borrow().alive
            }
            _ => true,
        };
        if !alive {
            return Err(Fault::EscapedArena.into());
        }
    }
    match (&owner, name) {
        (Value::Arena(store), "alloc") => {
            let value = args.into_iter().next().expect("checker");
            let ty = element.ok_or(Fault::ArenaSizeUnknown)?;
            let value = retag_spelling(value, &ty.name(), program);
            let cost = arena_sizes::cost(&ty, &value)?;
            let mut s = store.borrow_mut();
            if s.left < cost {
                return Err(Fault::ArenaExhausted.into());
            }
            let from = s.slots.len();
            s.slots
                .try_reserve(1)
                .map_err(|_| Fault::ArenaExhausted)?;
            s.costs
                .try_reserve(1)
                .map_err(|_| Fault::ArenaExhausted)?;
            s.types
                .try_reserve(1)
                .map_err(|_| Fault::ArenaExhausted)?;
            s.left -= cost;
            s.slots.push(value);
            s.costs.push(cost);
            s.types.push(ty);
            drop(s);
            Ok(Value::Span {
                store: Rc::clone(store),
                from,
                len: 1,
                writable: false,
            })
        }
        (Value::Arena(store), "alloc_zeroed") => {
            let Value::Int(count, _) = args[0] else {
                unreachable!("checked integer count")
            };
            let count = usize::try_from(count)
                .map_err(|_| Fault::ArenaExhausted)?;
            let ty = element.ok_or(Fault::ArenaSizeUnknown)?;
            let zero = arena_sizes::zero(&ty)?;
            let unit = arena_sizes::cost(&ty, &zero)?;
            let cost = (count as i128)
                .checked_mul(unit)
                .ok_or(Fault::ArenaExhausted)?;
            let mut s = store.borrow_mut();
            if s.left < cost {
                return Err(Fault::ArenaExhausted.into());
            }
            let from = s.slots.len();
            from.checked_add(count).ok_or(Fault::ArenaExhausted)?;
            s.slots
                .try_reserve(count)
                .map_err(|_| Fault::ArenaExhausted)?;
            s.costs
                .try_reserve(count)
                .map_err(|_| Fault::ArenaExhausted)?;
            s.types
                .try_reserve(count)
                .map_err(|_| Fault::ArenaExhausted)?;
            s.left -= cost;
            s.slots.extend(std::iter::repeat_n(zero, count));
            s.costs.extend(std::iter::repeat_n(unit, count));
            s.types.extend(std::iter::repeat_n(ty, count));
            drop(s);
            Ok(Value::Span {
                store: Rc::clone(store),
                from,
                len: count,
                writable: true,
            })
        }
        (Value::Arena(_), "copy_out") => {
            let Some(Value::Span {
                store, from, len, ..
            }) = args.first()
            else {
                unreachable!("checker asked for a view")
            };
            let (from, len) = (*from, *len);
            let s = store.borrow();
            let end =
                from.checked_add(len).ok_or(Fault::EscapedArena)?;
            if end > s.slots.len() {
                return Err(Fault::EscapedArena.into());
            }
            let items: Vec<Value> = s.slots[from..end].to_vec();
            drop(s);
            Ok(Value::List(Rc::new(RefCell::new(items)), None))
        }
        (
            Value::Span {
                store, from, len, ..
            },
            "get",
        ) => {
            let Value::Int(at, _) = args[0] else {
                unreachable!("checker asked for an integer")
            };
            let Some(i) = fits(at, *len) else {
                return Ok(absent(Reason::IndexOutOfBounds));
            };
            let s = store.borrow();
            let got = s.slots[from + i].clone();
            Ok(Value::Opt(Opt::Some(Box::new(got))))
        }
        (
            Value::Span {
                store, from, len, ..
            },
            "set",
        ) => {
            let Value::Int(at, _) = args[0] else {
                unreachable!("checker asked for an integer")
            };
            let Some(i) = fits(at, *len) else {
                return Ok(absent(Reason::IndexOutOfBounds));
            };
            let value = args.into_iter().nth(1).expect("checker");
            let (ty, old_cost) = {
                let s = store.borrow();
                (s.types[from + i].clone(), s.costs[from + i])
            };
            let value = retag_spelling(value, &ty.name(), program);
            let cost = arena_sizes::cost(&ty, &value)?;
            let delta = cost
                .checked_sub(old_cost)
                .ok_or(Fault::ArenaExhausted)?;
            let mut s = store.borrow_mut();
            if s.left < delta {
                return Err(Fault::ArenaExhausted.into());
            }
            s.left = s
                .left
                .checked_sub(delta)
                .ok_or(Fault::ArenaExhausted)?;
            s.costs[from + i] = cost;
            s.slots[from + i] = value;
            Ok(Value::Opt(Opt::Some(Box::new(Value::Unit))))
        }
        _ => unreachable!("checker found this method"),
    }
}

#[cfg(test)]
mod arena_tests {
    use super::tests::build;
    use super::*;

    pub(super) fn out_of(src: &str) -> Vec<String> {
        let program = build(src);
        let mut lines: Vec<String> = Vec::new();
        run(&program, &mut lines).expect("прогон без аварии");
        lines
    }

    pub(super) fn fault_of(src: &str) -> Fault {
        let program = build(src);
        let mut lines: Vec<String> = Vec::new();
        match run(&program, &mut lines).expect_err("ожидалась авария")
        {
            Escape::Fault(f) => f,
            other => panic!("ожидалась авария, а вышло {other:?}"),
        }
    }

    #[test]
    fn a_slot_keeps_what_was_put_in_it() {
        assert_eq!(
            out_of(
                "main() {
                        arena(bytes(64), \"т\") { |a|
                            s as Span<int> = a.alloc(42);
                            v as ~int = s.get(0);
                            v.then { |x| print(\"{x}\"); };
                        };
                    }"
            ),
            vec!["42"]
        );
    }

    #[test]
    fn zeroed_slots_start_at_zero_and_take_writing() {
        assert_eq!(
            out_of(
                "main() {
                        arena(bytes(64), \"т\") { |a|
                            b as MutSpan<int> = a.alloc_zeroed(3);
                            b.set(1, 7)~;
                            v0 as ~int = b.get(0);
                            v1 as ~int = b.get(1);
                            v0.then { |x|
                                v1.then { |y|
                                    print(\"{x} {y} {b.len}\");
                                };
                            };
                        };
                    }"
            ),
            vec!["0 7 3"]
        );
    }

    #[test]
    fn reading_past_the_edge_gives_emptiness() {
        assert_eq!(
            out_of(
                "main() {
                        arena(bytes(64), \"т\") { |a|
                            b as MutSpan<int> = a.alloc_zeroed(2);
                            far as ~int = b.get(9);
                            far.then { |x| print(\"{x}\"); };
                            print(\"дальше\");
                        };
                    }"
            ),
            vec!["дальше"]
        );
    }

    #[test]
    fn writing_past_the_edge_is_empty() {
        assert_eq!(
            out_of(
                "main() {
                          arena(bytes(64), \"т\") { |a|
                              b as MutSpan<int> = a.alloc_zeroed(2);
                              far as int = b.set(9, 1)
                                  .then { |u| 1 }.or(0);
                              near as int = b.set(1, 1)
                                  .then { |u| 1 }.or(0);
                              print(\"{far} {near}\");
                          };
                      }"
            ),
            ["0 1"]
        );
    }

    #[test]
    fn capacity_runs_out() {
        let src = "capacity() as Resource { return bytes(4); }
                      main() {
                          arena(capacity(), \"мало\") { |a|
                              one as Span<int> = a.alloc(1);
                              two as Span<int> = a.alloc(2);
                          };
                      }";
        let fault = fault_of(src);
        assert_eq!(fault, Fault::ArenaExhausted);
        let Detail::Arena(label) = fault.detail() else {
            panic!("метки нет: {:?}", fault.detail());
        };
        let at = label.start as usize..label.end as usize;
        assert_eq!(&src[at], "\"мало\"");
    }

    #[test]
    fn a_huge_count_is_a_fault_not_an_overflow() {
        assert_eq!(
            fault_of(
                "capacity() as Resource { return bytes(8); }
                      main() {
                          arena(capacity(), \"т\") { |a|
                              b as MutSpan<int> =
                                  a.alloc_zeroed(1000000000);
                          };
                      }"
            ),
            Fault::ArenaExhausted
        );
    }
}

#[cfg(test)]
mod escape_tests {
    use super::arena_tests::{fault_of, out_of};
    use super::*;

    #[test]
    fn a_scalar_and_a_copy_come_out() {
        assert_eq!(
            out_of(
                "main() {
                        xs as List<int> =
                            arena(bytes(64), \"т\") { |a|
                                b as MutSpan<int> = a.alloc_zeroed(3);
                                b.set(0, 5)~;
                                a.copy_out(b)
                            };
                        print(\"{xs}\");
                    }"
            ),
            vec!["[5, 0, 0]"]
        );
    }

    #[test]
    fn a_view_that_outlived_its_arena_is_a_fault() {
        assert_eq!(
            fault_of(
                "entity Box { view as mut Span<int>; }
                      keep(b as MutRef<Box>, s as Span<int>) {
                          b.view = s;
                      }
                      fill(b as MutRef<Box>) {
                          arena(bytes(64), \"в\") { |a|
                              keep(b, a.alloc(7));
                          };
                      }
                      main() {
                          arena(bytes(64), \"н\") { |a|
                              seed as Span<int> = a.alloc(1);
                              b as mut Box = Box { view = seed };
                              edit as MutRef<Box> = b.mut_ref();
                              fill(edit);
                              b.view.get(0)~;
                          };
                      }"
            ),
            Fault::EscapedArena
        );
    }

    #[test]
    fn the_arena_dies_on_a_failing_path_too() {
        assert_eq!(
            fault_of(
                "capacity() as Resource { return bytes(4); }
                      main() {
                          arena(capacity(), \"мало\") { |a|
                              one as Span<int> = a.alloc(1);
                              two as Span<int> = a.alloc(2);
                          };
                      }"
            ),
            Fault::ArenaExhausted
        );
    }
}

fn post(
    program: &Program,
    what: &Expr,
    env: &mut Vec<Scope>,
    out: &mut dyn Output,
    depth: u32,
) -> Outcome<()> {
    let (cell, letter) = address(program, what, env, out, depth)?;
    deliver(program, &cell, letter, out, depth)
}

fn ask(
    program: &Program,
    what: &Expr,
    env: &mut Vec<Scope>,
    out: &mut dyn Output,
    depth: u32,
) -> Outcome<Value> {
    let (cell, letter) = address(program, what, env, out, depth)?;
    answer(program, &cell, letter, out, depth)
}

fn address(
    program: &Program,
    what: &Expr,
    env: &mut Vec<Scope>,
    out: &mut dyn Output,
    depth: u32,
) -> Outcome<(Value, Letter)> {
    let ExprKind::MethodCall {
        base, name, args, ..
    } = &what.kind
    else {
        unreachable!("checker reduced this to a handler call")
    };
    let cell = eval(program, base, env, out, depth)?;
    let mut ready = Vec::with_capacity(args.len());
    for a in args {
        ready.push(eval(program, a, env, out, depth)?);
    }
    Ok((
        cell,
        Letter {
            handler: name.clone(),
            args: ready,
        },
    ))
}

#[cfg(test)]
mod message_tests {
    use super::tests::output;

    #[test]
    fn messages_from_one_sender_keep_their_order() {
        assert_eq!(
            output(
                "cell Log {
                     text as mut string = \"\";
                     make() as State { State { text = \"\" } }
                     add(s as string) mut {
                         state.text = \"{state.text}{s}\"; }
                     shown() as string {
                         return state.text.copy(); } }
                 main() {
                     l as Cell<Log> = create Log();
                     l.post().add(\"а\");
                     l.post().add(\"б\");
                     l.post().add(\"в\");
                     print(l.ask().shown());
                 }"
            ),
            vec!["абв"]
        );
    }

    #[test]
    fn a_handler_writes_only_its_own_state() {
        assert_eq!(
            output(
                "cell Counter {
                     count as mut int = 0;
                     make(start as int) as State { State { count =
                     start } }
                     bump() mut {
                         state.count = state.count + 1; }
                     current() as int { return state.count; } }
                 main() {
                     a as Cell<Counter> = create Counter(0);
                     b as Cell<Counter> = create Counter(100);
                     a.post().bump();
                     n as int = b.ask().current();
                     print(\"{a.ask().current()} {n}\");
                 }"
            ),
            vec!["1 100"]
        );
    }
}

impl PartialEq for Mailbox {
    fn eq(&self, _other: &Mailbox) -> bool {
        true
    }
}

#[derive(Debug, Default)]
pub struct Mailbox {
    busy: bool,
}

#[derive(Debug)]
struct Letter {
    handler: String,
    args: Vec<Value>,
}

fn fault_of(e: CellError) -> Fault {
    match e {
        CellError::Stopped => Fault::CellStopped,
        CellError::Busy | CellError::Pending => Fault::CellBusy,
    }
}

fn set_cell_busy(addr: CellAddr, busy: bool) {
    CELLS.with(|c| {
        if let Ok(state) = c.borrow_mut().resolve_mut(addr) {
            state.post.busy = busy;
        }
    });
}

fn cell_busy(addr: CellAddr) -> bool {
    CELLS.with(|c| match c.borrow().resolve(addr) {
        Ok(state) => state.post.busy,
        Err(_) => true,
    })
}

fn ready_for_answer(addr: CellAddr) -> Outcome<()> {
    let ready = CELLS.with(|c| {
        let cells = c.borrow();
        cells.resolve(addr).map(|s| s.post.busy)
    });
    match ready {
        Err(CellError::Stopped) => {
            Err(Escape::Fault(Fault::CellStopped))
        }
        Err(_) | Ok(true) => Err(Escape::Fault(Fault::CellBusy)),
        Ok(false) => Ok(()),
    }
}

fn deliver(
    program: &Program,
    cell: &Value,
    letter: Letter,
    out: &mut dyn Output,
    depth: u32,
) -> Outcome<()> {
    let (_, addr) = cell_handle(cell)
        .expect("checker ensured this is a cell");
    CELLS
        .with(|c| c.borrow_mut().enqueue(addr, letter))
        .map_err(|why| Escape::Fault(fault_of(why)))?;
    if cell_busy(addr) {
        return Ok(());
    }
    work(program, addr, out, depth)
}

fn answer(
    program: &Program,
    cell: &Value,
    letter: Letter,
    out: &mut dyn Output,
    depth: u32,
) -> Outcome<Value> {
    let (_, addr) = cell_handle(cell)
        .expect("checker ensured this is a cell");
    ready_for_answer(addr)?;
    work(program, addr, out, depth)?;
    set_cell_busy(addr, true);
    let got = run_letter(program, addr, letter, out, depth);
    set_cell_busy(addr, false);
    if !matches!(got, Err(Escape::Fault(_))) {
        work(program, addr, out, depth)?;
    }
    got
}

fn discard_queue(addr: CellAddr) {
    let mut next = CELLS.with(|c| c.borrow_mut().pop_next(addr));
    while let Ok(Some(_)) = next {
        next = CELLS.with(|c| c.borrow_mut().pop_next(addr));
    }
}

fn work(
    program: &Program,
    addr: CellAddr,
    out: &mut dyn Output,
    depth: u32,
) -> Outcome<()> {
    loop {
        let next = CELLS.with(|c| c.borrow_mut().pop_next(addr));
        let letter = match next {
            Ok(Some(letter)) => letter,
            Ok(None) | Err(_) => return Ok(()),
        };
        set_cell_busy(addr, true);
        let done = run_letter(program, addr, letter, out, depth);
        set_cell_busy(addr, false);
        done?;
    }
}

fn run_letter(
    program: &Program,
    addr: CellAddr,
    letter: Letter,
    out: &mut dyn Output,
    depth: u32,
) -> Outcome<Value> {
    let cell = Value::Machine {
        type_name: cell_type_name(addr),
        addr,
    };
    call_method(
        program,
        cell,
        &letter.handler,
        letter.args,
        out,
        depth,
        Span::new(0, 0, 0),
    )
}

fn stop(
    program: &Program,
    cell: &Value,
    out: &mut dyn Output,
    depth: u32,
) -> Outcome<()> {
    let (_, addr) = cell_handle(cell)
        .expect("checker ensured this is a cell");
    ready_for_answer(addr)?;
    work(program, addr, out, depth)?;
    CELLS
        .with(|c| c.borrow_mut().begin_close(addr))
        .map_err(|why| Escape::Fault(fault_of(why)))?;
    CELLS
        .with(|c| c.borrow_mut().finish_close(addr))
        .map_err(|why| Escape::Fault(fault_of(why)))?;
    OWNERS.with(|o| o.borrow_mut().drain(addr));
    Ok(())
}

#[cfg(test)]
mod deliver_tests {
    use super::tests::{build, output};
    use super::*;

    const TALKER: &str = "cell Talker {
        n as mut int = 0;
        make() as State { State { n = 0 } }
        later() mut {
            state.n = state.n + 1;
            print(\"отложенное {state.n}\"); }
        now(me as Addr<Talker>) mut {
            print(\"начал\");
            me.post().later();
            print(\"кончил\"); } }
    ";

    #[test]
    fn a_message_sent_from_inside_waits_its_turn() {
        assert_eq!(
            output(&format!(
                "{TALKER}main() {{
                     t as Cell<Talker> = create Talker();
                     t.post().now(&t);
                     print(\"main дальше\");
                 }}"
            )),
            vec!["начал", "кончил", "отложенное 1", "main дальше"]
        );
    }

    #[test]
    fn an_ask_into_a_busy_cell_is_a_named_fault() {
        let program = build(
            "cell B {
                 idle as int = 0;
                 make() as State { State { } }
                 hit(a as Addr<A>) as int { return a.ask().value(); } }
             cell A {
                 other as Addr<B>;
                 n as int = 1;
                 make(b as Addr<B>) as State { State { other = b } }
                 value() as int { return state.n; }
                 go(me as Addr<A>) as int {
                     return state.other.ask().hit(me); } }
             main() {
                 b as Cell<B> = create B();
                 a as Cell<A> = create A(&b);
                 n as int = a.ask().go(&a);
                 print(\"{n}\");
             }",
        );
        let mut out: Vec<String> = Vec::new();
        let got = run(&program, &mut out);
        assert_eq!(got.unwrap_err().name(), "CellBusy");
    }

    #[test]
    fn a_stopped_cell_takes_nothing() {
        let program = build(
            "cell Log {
                 t as mut string = \"\";
                 make() as State { State { t = \"\" } }
                 add(s as string) mut {
                     state.t = \"{state.t}{s}\"; } }
             main() {
                 l as Cell<Log> = create Log();
                 l.post().add(\"а\");
                 l.drain();
                 l.post().add(\"б\");
             }",
        );
        let mut out: Vec<String> = Vec::new();
        let got = run(&program, &mut out);
        assert_eq!(got.unwrap_err().name(), "CellStopped");
    }

    #[test]
    fn a_drain_finishes_what_was_taken() {
        assert_eq!(
            output(&format!(
                "{TALKER}main() {{
                     t as Cell<Talker> = create Talker();
                     t.post().now(&t);
                     t.drain();
                     print(\"закрыто\");
                 }}"
            )),
            vec!["начал", "кончил", "отложенное 1", "закрыто"]
        );
    }
}

thread_local! {
    static HELD: RefCell<Vec<Vec<(Value, Letter)>>> =
        const { RefCell::new(Vec::new()) };
}

fn hold(cell: Value, letter: Letter) {
    HELD.with(|held| {
        if let Some(top) = held.borrow_mut().last_mut() {
            top.push((cell, letter));
        }
    });
}

fn turn(
    program: &Program,
    cell: &Value,
    handler: &str,
    args: Vec<Value>,
    out: &mut dyn Output,
    depth: u32, at: Span,
) -> Outcome<Value> {
    let (_, addr) = cell_handle(cell)
        .expect("checker ensured this is a cell");
    let mut linked: Linked = Vec::new();
    let before: Vec<(String, Value)> = cell_fields(addr)
        .expect("checker ensured the cell is alive")
        .iter()
        .map(|(n, v)| (n.clone(), snapshot(v, &mut linked)))
        .collect();
    HELD.with(|held| held.borrow_mut().push(Vec::new()));

    let got = call_method_body(
        program,
        machine_of(cell),
        handler,
        args,
        out,
        depth,
        at,
    );
    let mine = HELD
        .with(|held| held.borrow_mut().pop())
        .unwrap_or_default();

    match got {
        Ok(Value::Opt(Opt::Empty(_))) => {
            put_cell_fields(addr, before);
            put_back(linked);
            return got;
        }
        Err(Escape::Fault(_) | Escape::Broken(_)) => return got,
        _ => {}
    }
    for (to, letter) in mine {
        deliver(program, &to, letter, out, depth)?;
    }
    got
}

enum Held {
    Fields(Rc<RefCell<Fields>>, Fields),
    Items(Rc<RefCell<Vec<Value>>>, Vec<Value>),
    Pairs(Rc<RefCell<Vec<(Value, Value)>>>, Vec<(Value, Value)>),
}

type Linked = Vec<Held>;

type Fields = Vec<(String, Value)>;

fn snapshot(value: &Value, linked: &mut Linked) -> Value {
    let mut todo = vec![value.clone()];
    while let Some(v) = todo.pop() {
        match &v {
            Value::List(items, _) => {
                let taken = items.borrow().clone();
                todo.extend(taken.iter().cloned());
                linked.push(Held::Items(Rc::clone(items), taken));
            }
            Value::Map(pairs, _) => {
                let taken = pairs.borrow().clone();
                for (k, v) in &taken {
                    todo.push(k.clone());
                    todo.push(v.clone());
                }
                linked.push(Held::Pairs(Rc::clone(pairs), taken));
            }
            Value::Entity { fields, .. } => {
                let taken = fields.borrow().clone();
                todo.extend(taken.iter().map(|(_, v)| v.clone()));
                linked.push(Held::Fields(Rc::clone(fields), taken));
            }
            Value::Struct { fields, .. }
            | Value::Variant { fields, .. } => {
                todo.extend(fields.iter().map(|(_, v)| v.clone()));
            }
            Value::Opt(Opt::Some(inner)) => {
                todo.push((**inner).clone())
            }
            _ => {}
        }
    }
    value.clone()
}

fn put_back(linked: Linked) {
    for held in linked {
        match held {
            Held::Fields(node, was) => *node.borrow_mut() = was,
            Held::Items(node, was) => *node.borrow_mut() = was,
            Held::Pairs(node, was) => *node.borrow_mut() = was,
        }
    }
}

#[cfg(test)]
mod atomic_tests {
    use super::tests::output;
    use super::*;

    const BANK: &str = "cell Audit {
            lines as mut int;
            make() as State { State { lines = 0 } }
            record(n as int) mut {
                state.lines = state.lines + 1; }
            count() as int { return state.lines; }
            shout() { print(\"письмо\"); } }
        cell Account {
            money as mut int;
            log as mut List<int>;
            book as Addr<Audit>;
            make(start as int, a as Addr<Audit>) as State {
                State { money = start, log = [], book = a } }
            atomic take(n as int) as ~int mut {
                state.log.push(n);
                emit state.book.record(n);
                if n > state.money { nothing as List<int> = []; return
                nothing.first(); }
                state.money = state.money - n;
                return state.money; }
            atomic burst() {
                emit state.book.shout();
                small as i8 = 127;
                small + 1~; }
            current() as string {
                return \"{state.money} {state.log.len()}\"; } }
    ";

    #[test]
    fn a_failed_turn_puts_everything_back() {
        assert_eq!(
            output(&format!(
                "{BANK}main() {{
                     au as Cell<Audit> = create Audit();
                     a as Cell<Account> = create Account(100, &au);
                     a.ask().take(30).or(-1)~;
                     print(a.ask().current());
                     a.ask().take(500).or(-1)~;
                     print(a.ask().current());
                 }}"
            )),
            vec!["70 1", "70 1"]
        );
    }

    #[test]
    fn a_held_letter_goes_only_on_commit() {
        assert_eq!(
            output(&format!(
                "{BANK}main() {{
                     au as Cell<Audit> = create Audit();
                     a as Cell<Account> = create Account(100, &au);
                     a.ask().take(30).or(-1)~;
                     a.ask().take(500).or(-1)~;
                     print(\"{{au.ask().count()}}\");
                 }}"
            )),
            vec!["1"]
        );
    }

    #[test]
    fn a_faulted_turn_sends_nothing() {
        let program = super::tests::build(&format!(
            "{BANK}main() {{
                 au as Cell<Audit> = create Audit();
                 a as Cell<Account> = create Account(100, &au);
                 a.post().burst();
             }}"
        ));
        let mut lines: Vec<String> = Vec::new();
        let got = run(&program, &mut lines);
        assert_eq!(
            got.expect_err("ожидалась авария"),
            Escape::Fault(Fault::ArithmeticOverflow)
        );
        assert!(lines.is_empty(), "напечатано: {lines:?}");
    }

    #[test]
    fn a_direct_atomic_call_rolls_back_in_place() {
        assert_eq!(
            output(
                "cell Box {
                     n as mut int = 0;
                     m as mut int = 0;
                     atomic inner() as ~int mut {
                         state.m = 5;
                         nothing as List<int> = []; return
                         nothing.first();
                     }
                     atomic outer() as ~int mut {
                         state.n = 1;
                         (state.inner()).or(0)~;
                         return 2;
                     }
                     current() as string {
                         return \"{state.n} {state.m}\";
                     }
                 }
                 main() {
                     b as Cell<Box> = create Box();
                     b.ask().outer().or(-1)~;
                     print(b.ask().current());
                 }"
            ),
            vec!["1 0"]
        );
    }

    #[test]
    fn a_direct_atomic_call_outside_a_deal_is_still_a_deal() {
        assert_eq!(
            output(
                "cell Audit {
                     lines as mut int = 0;
                     record(n as int) mut {
                         state.lines = state.lines + n;
                     }
                     count() as int { return state.lines; }
                 }
                 cell Box {
                     a as Addr<Audit>;
                     m as mut int = 0;
                     make(x as Addr<Audit>) as State { State { a = x }
                     }
                     atomic inner() as ~int mut {
                         state.m = 5;
                         emit state.a.record(1);
                         nothing as List<int> = []; return
                         nothing.first();
                     }
                     probe() as int mut {
                         (state.inner()).or(0)~;
                         return state.m;
                     }
                 }
                 main() {
                     au as Cell<Audit> = create Audit();
                     b as Cell<Box> = create Box(&au);
                     print(b.ask().probe());
                     print(au.ask().count());
                 }"
            ),
            vec!["0", "0"]
        );
    }

    #[test]
    fn a_long_chain_survives_a_failed_deal() {
        let src = "entity N { v as int; next as mut ~N; }
            cell Keep {
                head as mut ~N;
                make(n as int) as State {
                    head_from as List<N> = []; head as mut ~N =
                    head_from.first();
                    for i in 0..n {
                        node as mut N = N { v = i, next~ };
                        node.next = head;
                        head = node;
                    }
                    State { head = head }
                }
                atomic touch() as ~int mut {
                    nothing as List<int> = [];
                    return nothing.first();
                }
                alive() as int { return 1; }
            }
            main() {
                k as Cell<Keep> = create Keep(50000);
                k.ask().touch().or(0)~;
                print(\"{k.ask().alive()}\");
            }";
        assert_eq!(output(src), ["1"]);
    }

    #[test]
    fn a_failed_assert_drops_the_letters_of_its_deal() {
        let src = "cell Log {
                lines as mut int = 0;
                add() mut {
                    state.lines = state.lines + 1;
                    print(\"письмо дошло\");
                }
            }
            cell Worker {
                log as Addr<Log>;
                make(l as Addr<Log>) as State { State { log = l } }
                atomic work() mut {
                    emit state.log.add();
                    assert false;
                }
            }
            main() {
                l as Cell<Log> = create Log();
                w as Cell<Worker> = create Worker(&l);
                w.post().work();
                w.drain();
            }";
        let program = super::tests::build(src);
        let mut lines: Vec<String> = Vec::new();
        let got = run(&program, &mut lines);
        assert!(
            matches!(got, Err(Escape::Broken(_))),
            "ожидалось невыполненное assert: {got:?}"
        );
        assert!(lines.is_empty(), "напечатано: {lines:?}");
    }
}

pub enum Proof {
    Passed,
    Broke(Span, Option<Span>),
    Fell(Escape),
}

pub fn run_proofs(
    program: &Program,
    out: &mut dyn Output,
) -> Vec<(String, Proof)> {
    let checked = checked(program);
    let prepared = prepare_consts(program, &checked, CONST_BUDGET);
    let values = match prepared {
        Ok(values) => values,
        Err(why) => {
            return vec![(
                "constants".into(),
                Proof::Fell(const_eval::preparation_fault(why, out)),
            )];
        }
    };
    run_proofs_prepared(program, &checked, &values, out)
}

pub fn run_proofs_prepared(
    program: &Program,
    checked: &CheckArtifact,
    constants: &ConstValues,
    out: &mut dyn Output,
) -> Vec<(String, Proof)> {
    let _types = checked_types::enter(checked);
    let _constants = const_eval::enter(constants);
    let _arena_types = arena_sizes::enter(program);
    match resolved::program(program, &checked.resolution) {
        Ok(program) => run_proofs_inner(&program, out),
        Err(_) => vec![(
            "bindings".to_string(),
            Proof::Fell(Fault::UnresolvedBinding.into()),
        )],
    }
}

fn run_proofs_inner(
    program: &Program,
    out: &mut dyn Output,
) -> Vec<(String, Proof)> {
    let mut done = Vec::new();
    for d in &program.tests {
        let got = run_proof(program, d, out);
        done.push((d.name.clone(), got));
    }
    done
}

fn run_proof(
    program: &Program,
    d: &TestDecl,
    out: &mut dyn Output,
) -> Proof {
    reset_cells();
    let mut env: Vec<Scope> = vec![Scope::default()];
    OWNERS.with(|o| o.borrow_mut().enter());
    HOLDING.with(|h| {
        h.borrow_mut().push(Holding {
            root_scopes: env.len(),
            conditions: Vec::new(),
            serial: 0,
            scenario: d.kind == TestKind::Scenario,
            checking: false,
            broke_after: None,
        })
    });
    let got = proof_body(program, d, &mut env, out);
    let closed = leave_scope(program, &mut env, out, 0);
    let got = match got {
        Ok(()) => closed,
        Err(primary) => {
            let _ = closed;
            Err(primary)
        }
    };
    let after = HOLDING.with(|h| {
        h.borrow_mut().pop().and_then(|top| top.broke_after)
    });
    match got {
        Ok(()) => Proof::Passed,
        Err(Escape::Broken(at)) => Proof::Broke(at, after),
        Err(other) => Proof::Fell(other),
    }
}

fn proof_body(
    program: &Program,
    d: &TestDecl,
    env: &mut Vec<Scope>,
    out: &mut dyn Output,
) -> Outcome<()> {
    unwound(exec_statements(
        program,
        &d.body.statements,
        env,
        out,
        0,
    ))?;
    Ok(())
}
