use super::const_data::Frozen;
use super::*;

pub const CONST_BUDGET: u32 = 200_000;

thread_local! {
    static CONSTS: RefCell<HashMap<String, Value>> =
        RefCell::new(HashMap::new());
    static LEFT: Cell<Option<u32>> = const { Cell::new(None) };
}

pub(super) fn spend_step() -> Outcome<()> {
    LEFT.with(|left| match left.get() {
        None => Ok(()),
        Some(0) => Err(Fault::ConstBudgetExhausted.into()),
        Some(n) => {
            left.set(Some(n - 1));
            Ok(())
        }
    })
}

pub(super) fn constant(name: &str) -> Option<Value> {
    CONSTS.with(|c| c.borrow().get(name).cloned())
}

#[derive(Debug, Clone, PartialEq)]
pub enum ConstStop {
    Budget(String),
    Refused(String),
    Fell(String, Fault),
}

pub fn prepare_consts(
    program: &Program,
    checked: &CheckArtifact,
    budget: u32,
) -> Result<ConstValues, ConstStop> {
    let program =
        resolved::program(program, &checked.resolution).map_err(|_| {
            ConstStop::Fell(
                "bindings".into(),
                Fault::UnresolvedBinding,
            )
        })?;
    let _guard = install(HashMap::new());
    let _types = crate::checked_types::enter(checked);
    let mut entries = Vec::new();
    let mut out = Nowhere;
    for c in &program.consts {
        LEFT.set(Some(budget));
        let got =
            eval(&program, &c.value, &mut Vec::new(), &mut out, 0);
        let left = LEFT.replace(None).unwrap_or(budget);
        match got {
            Ok(value) => {
                let value = retag(value, &c.ty, &program);
                let frozen = Frozen::freeze(&value, &program)
                    .ok_or_else(|| {
                        ConstStop::Refused(c.name.clone())
                    })?;
                CONSTS.with(|all| {
                    all.borrow_mut().insert(c.name.clone(), value)
                });
                entries.push((c.name.clone(), frozen, budget - left));
            }
            Err(Escape::Fault(why))
                if why.internal()
                    == Some(Internal::ConstBudgetExhausted) =>
            {
                return Err(ConstStop::Budget(c.name.clone()));
            }
            Err(Escape::Fault(why)) => {
                return Err(ConstStop::Fell(c.name.clone(), why));
            }
            Err(_) => {
                return Err(ConstStop::Refused(c.name.clone()));
            }
        }
    }
    let settled = settle_entries(&program, checked, budget);
    Ok(ConstValues { entries, settled })
}

fn settle_entries(
    program: &Program,
    checked: &CheckArtifact,
    budget: u32,
) -> Vec<((u32, u32, u32), bool)> {
    let mut calls: Vec<&Expr> = Vec::new();
    lang_tree::walk::expressions(program, &mut |e| {
        if let ExprKind::Call { callee, args, .. } = &e.kind {
            let guarded = program
                .functions
                .iter()
                .any(|f| f.name == *callee && !f.requires.is_empty());
            if guarded && args.iter().all(|a| fixed(a, checked)) {
                calls.push(e);
            }
        }
    });
    let mut out = Vec::new();
    let mut sink = Nowhere;
    for call in calls {
        let ExprKind::Call { callee, args, .. } = &call.kind else {
            continue;
        };
        let Some(f) = program.functions.iter().find(|f| f.name == *callee)
        else {
            continue;
        };
        LEFT.set(Some(budget));
        let mut values = Vec::new();
        let mut known = true;
        for a in args {
            match eval(program, a, &mut Vec::new(), &mut sink, 0) {
                Ok(v) => values.push(v),
                Err(_) => {
                    known = false;
                    break;
                }
            }
        }
        let held = if known {
            entry_holds(program, f, &values, &mut sink, 0).ok()
        } else {
            None
        };
        LEFT.set(None);
        if let Some(holds) = held {
            out.push(((call.span.file, call.span.start, call.span.end), holds));
        }
    }
    out
}

fn fixed(e: &Expr, checked: &CheckArtifact) -> bool {
    match &e.kind {
        ExprKind::Int(_)
        | ExprKind::Dec(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Char(_) => true,
        ExprKind::Str(parts) => {
            parts.iter().all(|p| matches!(p, StrPart::Text(_)))
        }
        ExprKind::Name(_) => checked
            .resolution
            .use_at(e.span)
            .and_then(|id| checked.resolution.binding(id))
            .is_some_and(|b| b.kind == lang_tree::BindingKind::Constant),
        ExprKind::Unary { value, .. } => fixed(value, checked),
        ExprKind::Binary { left, right, .. } => {
            fixed(left, checked) && fixed(right, checked)
        }
        _ => false,
    }
}

pub fn const_values(
    program: &Program,
    budget: u32,
) -> Result<Vec<(String, u32)>, ConstStop> {
    let checked = checked(program);
    prepare_consts(program, &checked, budget)
        .map(|values| values.statistics())
}

pub fn const_shown(name: &str) -> Option<String> {
    constant(name).map(|v| show(&v))
}

pub(super) struct Guard {
    previous: HashMap<String, Value>,
    left: Option<u32>,
}

fn install(values: HashMap<String, Value>) -> Guard {
    let previous = CONSTS.with(|all| all.replace(values));
    Guard {
        previous,
        left: LEFT.replace(None),
    }
}

pub(super) fn enter(values: &ConstValues) -> Guard {
    install(
        values
            .entries
            .iter()
            .map(|(name, value, _)| (name.clone(), value.thaw()))
            .collect(),
    )
}

impl Drop for Guard {
    fn drop(&mut self) {
        CONSTS.with(|all| {
            all.replace(std::mem::take(&mut self.previous));
        });
        LEFT.set(self.left);
    }
}

pub(super) fn preparation_fault(
    why: ConstStop,
    out: &mut dyn Output,
) -> Escape {
    match why {
        ConstStop::Budget(name) => {
            out.line(&format!(
                "constant {name}: not done in {CONST_BUDGET} steps"
            ));
            Fault::ConstBudgetExhausted.into()
        }
        ConstStop::Fell(name, why) => {
            out.line(&format!("constant {name}: {}", why.name()));
            why.into()
        }
        ConstStop::Refused(name) => {
            out.line(&format!("constant {name}: failed"));
            Fault::ConstBudgetExhausted.into()
        }
    }
}

struct Nowhere;

impl Output for Nowhere {
    fn line(&mut self, _: &str) {}
    fn text(&mut self, _: &str) {}
    fn err(&mut self, _: &str) {}
}
