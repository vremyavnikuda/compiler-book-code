use std::collections::{BTreeMap, BTreeSet, HashMap};

use lang_diagnostics::{codes, Diagnostic, Sink, SourceFile, Span};
use lang_tree::{
    pattern_span, Anonymous, ArenaExpr, AssignStmt, BinOp, Block,
    ChainOp, Expr, ExprKind, FieldPattern, ForStmt, Function,
    GenericParam, GenericParamKind, IfStmt, InlineBlock, LetStmt,
    Make, MatchExpr, Numeric, Param, Pattern, Program, Resolution,
    ReturnStmt, SearchHead, SearchOp, Step, Stmt, StrPart, TestKind,
    TypeDecl, TypeKind, UnOp, Vis, WhileStmt,
};

use lang_tree::{Capability, Caps, TypeExpr, TypeExprKind};

mod capabilities;
mod const_rules;
mod const_scalars;
mod contracts;
mod decimal;
mod lost;
mod moves;
mod primitives;
mod proof_lifetimes;
mod specializations;
mod static_arena;
mod ty;
mod type_sizes;
mod visibility;
mod write_analysis;
pub use const_scalars::{ConstScalar, ConstScalars};
pub use contracts::{
    effect_scope, ContractSpec, EffectMask, EffectParamId, EffectScope,
    EffectSet, EffectSubst,
};
pub use decimal::Decimal;
pub use primitives::{
    ArgMode, PrimAlloc, StdPrimitive, builtin_reads, is_io_primitive,
    is_nondet_primitive, is_pure_primitive, primitive, with_std,
};
pub use specializations::copy_name;
pub use static_arena::check_constants;
pub use ty::{FnType, IntWidth, Ty};

pub fn builtins() -> HashMap<&'static str, Builtin> {
    primitives::with_std(HashMap::from([
        ("print", vec![None]),
        ("bytes", vec![Some(Ty::Int(IntWidth::signed(64)))]),
    ]))
}

pub type Builtin = Vec<Option<Ty>>;

pub fn check(program: &Program, sink: &mut Sink) -> Resolution {
    check_typed(
        program,
        sink,
        &mut HashMap::new(),
        &mut Notes::default(),
        true,
        true,
    )
}

pub type Types = HashMap<(u32, u32, u32), Ty>;

use lang_trap::{Part, Reason};

fn behind_ref(ty: &Ty) -> &Ty {
    match ty {
        Ty::Ref(inner) | Ty::MutRef(inner) => inner,
        other => other,
    }
}

fn condition_span(block: &lang_tree::InlineBlock) -> Span {
    let body = &block.body;
    match body.statements.last() {
        Some(Stmt::Expr(e)) if body.tail => e.span,
        _ => body.span,
    }
}

#[derive(Debug, Clone)]
pub struct CheckArtifact {
    pub resolution: Resolution,
    pub types: Types,
    pub injections: Types,
    pub sites: SiteTable,
    pub instances: Instances,
    pub nested: HashMap<(u32, u32, u32), (Vec<Ty>, Option<Ty>)>,
}

pub type Instances =
    HashMap<(u32, u32, u32), (String, Vec<(String, Ty)>)>;

#[derive(Debug, Clone, Default)]
pub struct Notes {
    pub lazy_stops: BTreeSet<(u32, u32, u32)>,
    pub shown: BTreeSet<(u32, u32, u32)>,
    pub peels: Vec<((u32, u32, u32), usize)>,
    pub injections: Types,
    pub sites: SiteTable,
    pub instances: Instances,
    pub subst: HashMap<(u32, u32, u32), EffectSubst>,
    pub resets: BTreeSet<(u32, u32, u32)>,
    pub unset: BTreeMap<(u32, u32, u32), String>,
    pub predicates: BTreeMap<(u32, u32, u32), bool>,
    pub variant_fields: BTreeMap<(u32, u32, u32), Vec<String>>,
    pub nested: HashMap<(u32, u32, u32), (Vec<Ty>, Option<Ty>)>,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Site {
    pub at: (u32, u32, u32),
    pub reason: Reason,
    pub said: Option<Vec<Part>>,
}

#[derive(Debug, Clone, Default)]
pub struct SiteTable {
    entries: Vec<Site>,
    keys: HashMap<((u32, u32, u32), u16), u32>,
    places: Vec<(String, u32, String)>,
}

impl SiteTable {
    pub fn note(&mut self, at: Span, reason: Reason) -> u32 {
        let at = (at.file, at.start, at.end);
        let key = (at, reason.code());
        if let Some(index) = self.keys.get(&key) {
            return *index;
        }
        let index = self.entries.len() as u32;
        self.keys.insert(key, index);
        self.entries.push(Site {
            at,
            reason,
            said: None,
        });
        index
    }

    pub fn note_said(&mut self, at: Span, reason: Reason, said: Vec<Part>) {
        let index = self.note(at, reason);
        self.entries[index as usize].said = Some(said);
    }

    pub fn index_of(&self, at: Span, reason: Reason) -> Option<u32> {
        let at = (at.file, at.start, at.end);
        self.keys.get(&(at, reason.code())).copied()
    }

    pub fn entries(&self) -> &[Site] {
        &self.entries
    }

    pub fn locate(&mut self, files: &[SourceFile]) {
        self.places = self
            .entries
            .iter()
            .map(|site| {
                let (file, start, end) = site.at;
                let found = files.iter().find(|f| f.id == file);
                let Some(f) = found else {
                    return Default::default();
                };
                let text = match &site.said {
                    Some(parts) => lang_trap::said_text(parts, |id| {
                        let found = files.iter().find(|f| f.id == id);
                        found.map(|f| f.src.as_str())
                    }),
                    None => f
                        .src
                        .get(start as usize..end as usize)
                        .unwrap_or("")
                        .to_string(),
                };
                let line = f.line_col(start).0;
                (f.name.clone(), line, text)
            })
            .collect();
    }

    pub fn show(&self, cause: lang_trap::Cause) -> String {
        let Some(reason) = cause.reason() else {
            return format!("R{} unknown reason", cause.code());
        };
        let mut said = match self.places.get(cause.site() as usize) {
            Some((file, line, text)) if !file.is_empty() => {
                lang_trap::cause_line(reason, text, file, *line)
            }
            _ => format!("{} at an unknown place", reason.label()),
        };
        let got = cause.received().and_then(|r| self.places.get(r as usize));
        if let Some((file, line, _)) = got {
            said.push_str(&lang_trap::received_line(file, *line));
        }
        said
    }
}

pub fn check_artifact(
    program: &Program,
    sink: &mut Sink,
) -> CheckArtifact {
    let mut types = HashMap::new();
    let mut notes = Notes::default();
    let mut resolution = check_typed(
        program, sink, &mut types, &mut notes, true, false,
    );
    for at in &notes.resets {
        resolution.mark_reset(*at);
    }
    for (at, layers) in &notes.peels {
        resolution.mark_peel(*at, *layers);
    }
    for at in &notes.shown {
        resolution.mark_shown(*at);
    }
    for at in &notes.lazy_stops {
        resolution.mark_lazy_stop(*at);
    }
    for (at, takes_ref) in &notes.predicates {
        resolution.mark_predicate(*at, *takes_ref);
    }
    CheckArtifact {
        resolution,
        types,
        injections: notes.injections,
        sites: notes.sites,
        instances: notes.instances,
        nested: notes.nested,
    }
}

pub fn expression_types(
    program: &Program,
) -> HashMap<(u32, u32, u32), Ty> {
    let mut typed = HashMap::new();
    check_typed(
        program,
        &mut Sink::new(),
        &mut typed,
        &mut Notes::default(),
        false,
        false,
    );
    typed
}

fn check_typed(
    program: &Program,
    sink: &mut Sink,
    typed: &mut HashMap<(u32, u32, u32), Ty>,
    notes: &mut Notes,
    effects: bool,
    arena: bool,
) -> Resolution {
    if sink.has_errors() {
        return Resolution::default();
    }
    let mut resolution = Resolution::resolve(program);
    refuse_reserved_names(program, &resolution, sink);
    contracts::check_program(program, sink);
    let builtins = builtins();
    let enums = collect_enums(program, sink);
    let types = collect_types(program, &enums, sink);
    check_type_params(program, &enums, &types, sink);
    let payloads = collect_payloads(program, &enums, &types, sink);
    let layout = Layout::new(program);
    refuse_value_rings(program, &types, &payloads, sink);
    refuse_default_rings(program, sink);
    check_ref_types(program, &enums, &types, &payloads, sink);
    check_cell_types(program, &enums, &types, sink);
    check_ptr_types(program, &enums, &types, sink);
    let consts = const_rules::check_consts(
        program, &resolution, &enums, &types, &payloads, sink,
    );
    let one_name = kinds_share_no_name(program, sink);
    let mut declared: HashMap<&str, Signature> = HashMap::new();
    for f in &program.functions {
        if declared.contains_key(f.name.as_str()) {
            sink.push(
                Diagnostic::error(
                    codes::E3002,
                    format!(
                        "function `{}` is already declared",
                        f.name
                    ),
                    f.name_span,
                )
                .with_label("this function is declared twice")
                .with_note("a program must declare a single entry"),
            );
            continue;
        }
        if builtins.contains_key(f.name.as_str()) {
            sink.error(
                codes::E3006,
                format!(
                    "`{}` is a builtin function and cannot be \
                         redeclared",
                    f.name
                ),
                f.name_span,
            );
            continue;
        }
        let bare = f.name.rsplit("::").next().unwrap_or(&f.name);
        if bare.starts_with("lang_") {
            sink.push(
                Diagnostic::error(
                    codes::E3006,
                    format!(
                        "name `{}` is taken: the `lang_` prefix \
belongs to the runtime",
                        f.name
                    ),
                    f.name_span,
                )
                .with_note(
                    "generated code calls freeing, memory, traps and \
printing by these names",
                ),
            );
            continue;
        }
        match signature(f, sink, &enums, &types, &resolution) {
            Some(sig) => {
                declared.insert(&f.name, sig);
            }
            None => {
                declared.insert(
                    &f.name,
                    Signature {
                        params: Vec::new(),
                        result: None,
                        generics: Vec::new(),
                        bounds: HashMap::new(),
                        refused: true,
                        requires: Vec::new(),
                        spec: ContractSpec::default(),
                        scope: Vec::new(),
                    },
                );
            }
        }
    }
    check_map_keys(program, &enums, &types, sink);
    let mut panics = Vec::new();
    let mut question_panics = Vec::new();

    if !declared.contains_key("main") && program.tests.is_empty() {
        sink.error(
            codes::E3007,
            "the program has no `main` function",
            None,
        );
    }

    for c in &program.consts {
        let Some(want) = consts
            .get(&c.name)
            .filter(|b| b.kind != BindKind::Refused)
            .map(|b| b.ty.clone())
        else {
            continue;
        };
        let mut aside = Vec::new();
        let mut question_aside = Vec::new();
        let got = {
            let mut k = Checker {
                typed,
                notes,
                sink,
                consts: &consts,
                builtins: &builtins,
                functions: &declared,
                enums: &enums,
                types: &types,
                payloads: &payloads,
                layout: &layout,
                panics: &mut aside,
                question_panics: &mut question_aside,
                result: None,
                result_place: None,
                scopes: Vec::new(),
                loops: 0,
                generics: Vec::new(),
                caps: HashMap::new(),
                effect_scope: Vec::new(),
                in_check: false,
                frames: Vec::new(),
                top_undos: BTreeSet::new(),
                undoable: Vec::new(),
                mut_aliases: HashMap::new(),
                next_frame: None,
                making: None,
                answering: false,
                in_atomic: false,
                in_arena: 0,
                arena_level: 0,
                floors: Vec::new(),
                };
            let got = k.expr(&c.value, Some(&want));
            got.filter(|got| {
                !k.takes_declared(
                    got,
                    &want,
                    c.value.span,
                    Some(&c.ty),
                )
            })
        };
        if let Some(got) = got {
            {
                sink.push(
                    Diagnostic::error(
                        codes::E4001,
                        format!(
                            "`{}` is declared as `{}`, but `{}` is \
                             assigned",
                            c.name,
                            want.name(),
                            got.name()
                        ),
                        c.value.span,
                    )
                    .with_note(
                        "a constant's initial value is checked like \
                         any expression",
                    ),
                );
            }
        }
    }

    for d in &program.types {
        let mut c = Checker {
            typed,
            notes,
            sink,
            consts: &consts,
            builtins: &builtins,
            functions: &declared,
            enums: &enums,
            types: &types,
            payloads: &payloads,
            layout: &layout,
            panics: &mut panics,
            question_panics: &mut question_panics,
            result: None,
            result_place: None,
            scopes: Vec::new(),
            loops: 0,
            generics: Vec::new(),
            caps: HashMap::new(),
            effect_scope: Vec::new(),
            in_check: false,
            frames: Vec::new(),
            top_undos: BTreeSet::new(),
            undoable: Vec::new(),
            mut_aliases: HashMap::new(),
            next_frame: None,
            making: None,
            answering: false,
            in_atomic: false,
            in_arena: 0,
            arena_level: 0,
            floors: Vec::new(),
        };
        c.type_body(d);
    }

    for f in &program.functions {
        let Some(sig) =
            declared.get(f.name.as_str()).filter(|s| !s.refused)
        else {
            continue;
        };
        let mut c = Checker {
            typed,
            notes,
            sink,
            consts: &consts,
            builtins: &builtins,
            functions: &declared,
            enums: &enums,
            types: &types,
            payloads: &payloads,
            layout: &layout,
            panics: &mut panics,
            question_panics: &mut question_panics,
            result: sig.result.clone(),
            result_place: f.result.clone(),
            scopes: Vec::new(),
            loops: 0,
            generics: Vec::new(),
            caps: HashMap::new(),
            effect_scope: Vec::new(),
            in_check: false,
            frames: Vec::new(),
            top_undos: BTreeSet::new(),
            undoable: Vec::new(),
            mut_aliases: HashMap::new(),
            next_frame: None,
            making: None,
            answering: false,
            in_atomic: false,
            in_arena: 0,
            arena_level: 0,
            floors: Vec::new(),
        };
        c.function(f);
    }

    check_proofs(
        program,
        &declared,
        &consts,
        &builtins,
        &enums,
        &types,
        &payloads,
        &mut panics,
        &mut question_panics,
        sink,
        &resolution,
        typed,
        notes,
    );
    const_rules::check_indirect_method_consts(
        program,
        &resolution,
        typed,
        sink,
    );
    if one_name && effects {
        visibility::check(program, &resolution, typed, sink);
    }
    if !effects {
        return resolution;
    }
    if arena {
        static_arena::check(program, typed, sink);
    }
    for at in &notes.resets {
        resolution.mark_reset(*at);
    }
    for (at, fields) in &notes.variant_fields {
        resolution.mark_variant_fields(*at, fields.clone());
    }
    if !sink.has_errors() {
        lost::check(program, typed, &resolution, sink);
    }
    if !sink.has_errors() {
        moves::check_given(
            program,
            typed,
            &resolution,
            &types,
            &payloads,
            sink,
        );
    }
    let cost = cost::Cost::with_types(program, typed.clone());
    let writes = write_analysis::WriteAnalysis::analyze(
        program,
        &cost,
        &resolution,
        &declared,
        &enums,
        &types,
        &notes.subst,
    );
    let reach = graph(program, &panics, &cost, &notes.subst);
    for f in &program.functions {
        check_effects(
            f,
            &writes,
            program,
            &cost,
            &panics,
            &question_panics,
            sink,
        );
        check_reach(f, &reach, sink);
        check_write_reach(f, &writes, sink);
    }
    check_deals(program, &reach, &cost, sink);
    check_conditions(
        program,
        &cost,
        &panics,
        &reach,
        &writes,
        &resolution,
        &declared,
        &enums,
        &types,
        sink,
    );
    for f in signed_bodies(program) {
        check_effects(
            &f,
            &writes,
            program,
            &cost,
            &panics,
            &question_panics,
            sink,
        );
        check_reach(&f, &reach, sink);
        check_write_reach(&f, &writes, sink);
    }
    for f in nested_signed(program) {
        check_effects(
            &f,
            &writes,
            program,
            &cost,
            &panics,
            &question_panics,
            sink,
        );
        check_reach(&f, &reach, sink);
        check_write_reach(&f, &writes, sink);
    }
    check_map_instances(program, &enums, &types, &notes.instances, sink);
    if effects {
        let tables = Tables { enums: &enums, types: &types, payloads: &payloads };
        capabilities::check_all_bodies(program, typed, &tables, sink);
        if !sink.has_errors() {
            specializations::check(
                program,
                &notes.instances,
                typed,
                &tables,
                sink,
            );
        }
    }

    resolution
}

#[cfg(test)]
mod tests {
    use lang_diagnostics::{Sink, SourceFile};
    use lang_lexer::Lexer;

    pub(super) fn errors(src: &str) -> Vec<String> {
        let file = SourceFile::new(0, "проба", src);
        let mut sink = Sink::new();
        let tokens = Lexer::new(&file, &mut sink).tokenize();
        let program = lang_parser::parse(tokens, &mut sink);
        super::check(&program, &mut sink);
        sink.diagnostics()
            .iter()
            .map(|d| d.message.clone())
            .collect()
    }

    pub(super) fn ok(src: &str) {
        let e = errors(src);
        assert!(
            e.is_empty(),
            "ожидалось без ошибок, а получено {e:?}"
        );
    }

    pub(super) fn fails_with(src: &str, needle: &str) {
        let e = errors(src);
        assert!(
            e.iter().any(|m| m.contains(needle)),
            "ожидалось «{needle}», а получено {e:?}"
        );
    }

    pub(super) fn diagnostics(
        src: &str,
    ) -> Vec<lang_diagnostics::Diagnostic> {
        let file = SourceFile::new(0, "проба", src);
        let mut sink = Sink::new();
        let tokens = Lexer::new(&file, &mut sink).tokenize();
        let program = lang_parser::parse(tokens, &mut sink);
        super::check(&program, &mut sink);
        sink.diagnostics().to_vec()
    }

    #[test]
    fn left_literal_hint_allows_reordering_addition() {
        let notes = diagnostics(
            "main() { a as u8 = 1; print(200 + a); }",
        );
        assert!(notes.iter().any(|d| d.code == super::codes::E4018
            && d.notes.iter().any(|n| n.contains("put it on the \
                                                  right"))),
            "{notes:?}");
    }

    #[test]
    fn left_literal_hint_preserves_subtraction_order() {
        let notes = diagnostics(
            "main() { a as u8 = 1; print(200 - a); }",
        );
        assert!(notes.iter().any(|d| d.code == super::codes::E4018
            && d.notes.iter().any(|n| n.contains("name it")
                && !n.contains("put it on the right"))),
            "{notes:?}");
    }

    #[test]
    fn a_later_argument_cannot_replace_the_borrowed_receiver() {
        for (loan, receiver) in [
            ("", "xs"),
            ("r as MutRef<List<int>> = xs.mut_ref();", "r"),
            ("p as *mut List<int> = &mut xs;", "(*p)"),
        ] {
            let text = format!(r#"main() {{
                xs as mut List<int> = [1];
                {loan}
                empty as List<int> = [];
                missing as ~int = empty.first();
                {receiver}.push(missing.or_else {{ {receiver} = [2]; 3
                }});
                print(xs);
            }}"#);
            let errors = diagnostics(&text);
            assert!(errors.iter().any(|d| d.code == super::codes::E5020),
                "{errors:?}");
        }
    }

    #[test]
    fn hello_passes() {
        ok("main() { print(\"Привет\"); }");
    }

    #[test]
    fn a_nested_function_is_visible_from_its_declaration() {
        ok("main() {
                inner(x as int) as int { x + 1 }
                print(inner(1));
                if true { print(inner(2)); }
                while false { print(inner(3)); }
            }");
    }

    #[test]
    fn a_nested_function_is_invisible_before_and_after() {
        fails_with(
            "main() { print(inner()); inner() as int { 1 } }",
            "function `inner` is not declared",
        );
        fails_with(
            "main() {
                if true { inner() as int { 1 } print(inner()); }
                print(inner());
             }",
            "function `inner` is not declared",
        );
    }

    #[test]
    fn a_nested_function_cannot_read_an_outer_local() {
        fails_with(
            "main() {
                a as int = 1;
                inner() as int { return a; }
                print(inner());
             }",
            "a nested function cannot use `a` from the enclosing \
             function",
        );
    }

    #[test]
    fn a_nested_function_repeats_only_by_mistake() {
        fails_with(
            "main() { inner() { } inner() { } }",
            "is already taken in this scope",
        );
        fails_with(
            "main() { a as int = 1; if true { a() { } } }",
            "shadows an outer one",
        );
    }

    #[test]
    fn a_nested_function_in_a_generic_uses_its_type() {
        ok("wrap<T>(x as T) as T {
                id(v as T) as T { v }
                return id(x);
            }
            main() { print(\"{wrap(1)} {wrap(true)}\"); }");
    }

    #[test]
    fn an_anonymous_function_is_a_value_without_capture() {
        ok("main() {
                f as (int) as int (no_capture) =
                    (x as int) as int { x + 1 };
                g as (int) as int = f;
                print(\"{g(1)}\");
            }");
        fails_with(
            "main() {
                f as () as int = () as int { return f(); };
            }",
            "function `f` is not declared",
        );
    }

    #[test]
    fn an_anonymous_body_is_isolated_like_a_nested_one() {
        fails_with(
            "main() {
                a as int = 1;
                f as () as int = () as int { return a; };
                print(\"{f()}\");
             }",
            "an anonymous function cannot use `a` from the enclosing \
             function",
        );
        fails_with(
            "cell C {
                n as mut int = 0;
                make() as State { State { } }
                show() as int {
                    f as () as int = () as int { return state.n; };
                    return f();
                }
             }
             main() { }",
            "an anonymous function cannot use `state` from the \
             enclosing function",
        );
        fails_with(
            "scenario s {
                a as int = 1;
                f as () as () = () { invariant 1 > 0; };
                f();
                assert a == 1;
             }",
            "`invariant` cannot appear in an anonymous function",
        );
    }

    #[test]
    fn an_anonymous_contract_is_checked_by_its_body() {
        ok("main() {
                f as (int) as int (pure) =
                    (x as int) as int (pure) { x + 1 };
                print(\"{f(1)}\");
            }");
        fails_with(
            "main() {
                f as (int) as int (pure) =
                    (x as int) as int (pure) {
                        print(x);
                        x
                    };
                print(\"{f(1)}\");
             }",
            "contract `pure`: body touches the outside world",
        );
        fails_with(
            "main() {
                f as (MutRef<List<int>>) as () (pure) =
                    (r as MutRef<List<int>>) (pure) {
                        r[0] = 1;
                    };
                xs as mut List<int> = [0];
                v as MutRef<List<int>> = xs.mut_ref();
                f(v);
             }",
            "contract `pure`: body touches the outside world",
        );
    }

    #[test]
    fn an_anonymous_value_does_not_pass_for_pure() {
        fails_with(
            "pure_use(f as (int) as int (pure)) as int { f(1) }
             main() {
                 noisy as (int) as int = (x as int) as int {
                     print(x);
                     return x;
                 };
                 print(\"{pure_use(noisy)}\");
             }",
            "argument of type `(i64) as i64`, parameter \
             `(i64) as i64 (pure)`",
        );
    }

    #[test]
    fn a_nested_contract_is_checked_by_its_body() {
        ok("outer() as int (pure) {
                good(x as int) as int (pure) { x + 1 }
                return good(1);
            }
            main() { print(\"{outer()}\"); }");
        fails_with(
            "outer() as int (pure) {
                bad() as int (pure) { print(\"x\"); return 1; }
                return bad();
             }
             main() { }",
            "contract `pure`: body touches the outside world",
        );
        fails_with(
            "outer(r as MutRef<List<int>>) as int (pure) {
                bad(x as MutRef<List<int>>) as int (pure) {
                    x[0] = 1;
                    return 0;
                }
                return bad(r);
             }
             main() { }",
            "contract `pure`: body touches the outside world",
        );
    }

    #[test]
    fn missing_main_rejected() {
        fails_with(
            "other() { }",
            "the program has no `main` function",
        );
    }

    #[test]
    fn duplicate_main_rejected() {
        fails_with("main() { } main() { }", "is already declared");
    }

    #[test]
    fn unknown_callee_rejected() {
        fails_with(
            "main() { zzz(\"a\"); }",
            "function `zzz` is not declared",
        );
    }

    #[test]
    fn argument_count_checked() {
        fails_with(
            "main() { print(); }",
            "arguments for `print`: expected 1, passed 0",
        );
    }
}

fn compound_span(a: &AssignStmt) -> Span {
    a.name_span.to(a.value.span)
}

fn arithmetic(op: BinOp) -> bool {
    matches!(
        op,
        BinOp::Add
            | BinOp::Sub
            | BinOp::Mul
            | BinOp::Div
            | BinOp::Rem
            | BinOp::Shl
            | BinOp::Shr
    )
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum BindKind {
    Local,
    Param,
    LoopVar,
    StepParam,
    Receiver,
    Const,
    Function,
    Capture,
    Other,
    Refused,
}

#[derive(Clone)]
struct Binding {
    ty: Ty,
    is_mut: bool,
    kind: BindKind,
}

struct Checker<'a> {
    typed: &'a mut HashMap<(u32, u32, u32), Ty>,
    notes: &'a mut Notes,
    sink: &'a mut Sink,
    consts: &'a HashMap<String, Binding>,
    builtins: &'a HashMap<&'static str, Builtin>,
    functions: &'a HashMap<&'a str, Signature>,
    enums: &'a HashMap<String, Vec<String>>,
    types: &'a HashMap<String, TypeInfo>,
    payloads: &'a HashMap<String, Vec<(String, Ty)>>,
    layout: &'a Layout,
    panics: &'a mut Vec<Span>,
    question_panics: &'a mut Vec<Span>,
    result: Option<Ty>,
    result_place: Option<TypeExpr>,
    loops: u32,
    generics: Vec<String>,
    caps: HashMap<String, Caps>,
    effect_scope: Vec<(String, EffectParamId)>,

    in_check: bool,
    top_undos: BTreeSet<(u32, u32, u32)>,
    undoable: Vec<(String, Span)>,
    mut_aliases: HashMap<String, String>,
    frames: Vec<Result<Span, &'static str>>,
    next_frame: Option<Result<Span, &'static str>>,
    making: Option<String>,
    answering: bool,
    in_atomic: bool,
    in_arena: u32,
    arena_level: usize,
    scopes: Vec<HashMap<String, Binding>>,
    floors: Vec<(usize, bool)>,
}

fn type_complexity(ty: &Ty) -> usize {
    match ty {
        Ty::Data(_, args) => {
            1 + args.iter().map(type_complexity).sum::<usize>()
        }
        Ty::Optional(t)
        | Ty::List(t)
        | Ty::Span(t)
        | Ty::MutSpan(t) => 1 + type_complexity(t),
        Ty::Map(k, v) => 1 + type_complexity(k) + type_complexity(v),
        Ty::Fn(sig) => 1 + sig.params.iter().map(type_complexity).sum::<usize>()
            + sig.result.as_deref().map_or(0, type_complexity),
        _ => 1,
    }
}

fn decimal_comparison(
    ty: &Ty,
    types: &HashMap<String, TypeInfo>,
    payloads: &HashMap<String, Vec<(String, Ty)>>,
) -> bool {
    reaches(ty, types, payloads, &|t| {
        matches!(t, Ty::Decimal | Ty::Var(_))
    })
}

fn may_be_absent(
    ty: &Ty,
    types: &HashMap<String, TypeInfo>,
    payloads: &HashMap<String, Vec<(String, Ty)>>,
) -> bool {
    reaches(ty, types, payloads, &|t| {
        matches!(t, Ty::Optional(_) | Ty::Var(_))
    })
}

fn holds_optional(
    ty: &Ty,
    types: &HashMap<String, TypeInfo>,
    payloads: &HashMap<String, Vec<(String, Ty)>>,
) -> bool {
    reaches(ty, types, payloads, &|t| matches!(t, Ty::Optional(_)))
}

fn reaches(
    ty: &Ty,
    types: &HashMap<String, TypeInfo>,
    payloads: &HashMap<String, Vec<(String, Ty)>>,
    leaf: &dyn Fn(&Ty) -> bool,
) -> bool {
    reaches_with_growth(ty, types, payloads, true, leaf)
}

fn reaches_with_growth(
    ty: &Ty,
    types: &HashMap<String, TypeInfo>,
    payloads: &HashMap<String, Vec<(String, Ty)>>,
    assume_match_on_growth: bool,
    leaf: &dyn Fn(&Ty) -> bool,
) -> bool {
    fn visit(
        ty: &Ty,
        types: &HashMap<String, TypeInfo>,
        payloads: &HashMap<String, Vec<(String, Ty)>>,
        assume_match_on_growth: bool,
        leaf: &dyn Fn(&Ty) -> bool,
        seen: &mut Vec<Ty>,
    ) -> bool {
        if leaf(ty) {
            return true;
        }
        match ty {
            Ty::Optional(t)
            | Ty::List(t)
            | Ty::Span(t)
            | Ty::MutSpan(t)
            | Ty::Ref(t)
            | Ty::MutRef(t)
            | Ty::Ptr(t)
            | Ty::MutPtr(t) => visit(t, types, payloads, assume_match_on_growth, leaf, seen),
            Ty::Map(k, v) => {
                visit(k, types, payloads, assume_match_on_growth, leaf, seen)
                    || visit(v, types, payloads, assume_match_on_growth, leaf, seen)
            }
            Ty::Data(name, args) => {
                if seen.contains(ty) {
                    return false;
                }
                if seen.iter().any(|prev| {
                    matches!(prev, Ty::Data(n, _) if n == name)
                        && type_complexity(ty) >= type_complexity(prev)
                }) {
                    return assume_match_on_growth || args.iter().any(|arg| {
                        visit(arg, types, payloads, assume_match_on_growth, leaf, seen)
                    });
                }
                seen.push(ty.clone());
                let found = types.get(name).is_some_and(|d| {
                    let bound = d
                        .generics
                        .iter()
                        .cloned()
                        .zip(args.iter().cloned())
                        .collect();
                    d.fields.iter().any(|(_, t, _)| {
                        visit(
                            &Checker::substitute(t, &bound),
                            types,
                            payloads,
                            assume_match_on_growth,
                            leaf,
                            seen,
                        )
                    })
                });
                seen.pop();
                found
            }
            Ty::Enum(name) => {
                if seen.contains(ty) {
                    return false;
                }
                seen.push(ty.clone());
                let found =
                    payloads.iter().any(|(variant, fields)| {
                        variant.starts_with(&format!("{name}."))
                            && fields.iter().any(|(_, t)| {
                                visit(t, types, payloads, assume_match_on_growth, leaf, seen)
                            })
                    });
                seen.pop();
                found
            }
            Ty::Decimal
            | Ty::Var(_)
            | Ty::Cause
            | Ty::Bool
            | Ty::Int(_)
            | Ty::Float(_)
            | Ty::Char
            | Ty::Str
            | Ty::Range(_)
            | Ty::Resource
            | Ty::Arena
            | Ty::Cell(_)
            | Ty::Addr(_)
            | Ty::Fn(_)
            | Ty::Unit => false,
        }
    }
    visit(ty, types, payloads, assume_match_on_growth, leaf, &mut Vec::new())
}

fn layers_apart(actual: &Ty, expected: &Ty) -> usize {
    let mut place = expected;
    let mut layers = 0;
    while let Ty::Optional(inner) = place {
        layers += 1;
        if **inner == *actual {
            return layers;
        }
        place = inner;
    }
    0
}

fn arithmetic_reasons(op: BinOp, ty: Option<&Ty>) -> &'static [Reason] {
    const OVERFLOW: [Reason; 1] = [Reason::ArithmeticOverflow];
    const BY_ZERO: [Reason; 1] = [Reason::DivisionByZero];
    const DIVISION: [Reason; 2] =
        [Reason::DivisionByZero, Reason::ArithmeticOverflow];
    match op {
        BinOp::Add
        | BinOp::Sub
        | BinOp::Mul
        | BinOp::Shl
        | BinOp::Shr => &OVERFLOW,
        BinOp::Div => &DIVISION,
        BinOp::Rem if matches!(ty, Some(Ty::Decimal)) => &DIVISION,
        BinOp::Rem => &BY_ZERO,
        _ => &[],
    }
}

fn payload(expected: Option<&Ty>) -> Option<&Ty> {
    match expected {
        Some(Ty::Optional(inner)) => Some(inner),
        other => other,
    }
}

impl<'a> Checker<'a> {
    fn refuse_show(&mut self, ty: &Ty, at: Span, shows: &str) {
        let says = if matches!(ty, Ty::Optional(_) | Ty::Var(_)) {
            format!(
                "`{}` may be absent: {shows} a value, not an absence",
                ty.name()
            )
        } else {
            format!(
                "`{}` may hold an absence: {shows} a value, not an \
                 absence",
                ty.name()
            )
        };
        let note = match ty {
            Ty::Optional(_) => {
                "decide whether there is a value first: `.or(...)` \
                 or `.then { |v| ... }`"
            }
            Ty::Var(_) => {
                "a type parameter may stand for `~T`: show a value \
                 whose type is known"
            }
            _ => "reach the absent part first, then show the value",
        };
        self.sink.push(
            Diagnostic::error(codes::E4006, says, at).with_note(note),
        );
    }

    fn expr(&mut self, e: &Expr, expected: Option<&Ty>) -> Option<Ty> {
        self.note_sites(e);
        let ty = match &e.kind {
            ExprKind::Int(text) => {
                self.int_literal(text, e.span, payload(expected))
            }
            ExprKind::Dec(text) => {
                self.dec_literal(text, e.span);
                Some(Ty::Decimal)
            }
            ExprKind::Float(text) => {
                let bits = match payload(expected) {
                    Some(Ty::Float(bits)) => *bits,
                    _ => 64,
                };
                self.float_holds(text, bits, e.span);
                Some(Ty::Float(bits))
            }
            ExprKind::Bool(_) => Some(Ty::Bool),
            ExprKind::Char(_) => Some(Ty::Char),
            ExprKind::Str(parts) => {
                for p in parts {
                    if let StrPart::Why(at) = p {
                        self.reason_shown(*at);
                        continue;
                    }
                    let StrPart::Expr(x) = p else { continue };
                    let Some(t) = self.expr(x, None) else {
                        continue;
                    };
                    if matches!(
                        t,
                        Ty::Arena | Ty::Span(_) | Ty::MutSpan(_)
                    ) {
                        self.sink.push(
                            Diagnostic::error(
                                codes::E4027,
                                format!(
                                    "`{}` cannot be inserted into a \
                                        string",
                                    t.name()
                                ),
                                x.span,
                            )
                            .with_note("print what you read from it"),
                        );
                    }
                    if may_be_absent(
                        &t,
                        self.types,
                        self.payloads,
                    ) {
                        self.refuse_show(
                            &t,
                            x.span,
                            "a string shows",
                        );
                    }
                }
                Some(Ty::Str)
            }
            ExprKind::Name(name) => match self.lookup(name) {
                Some(b) if b.kind == BindKind::Refused => None,
                Some(b) => Some(b.ty.clone()),
                None if self.functions.contains_key(name.as_str()) => {
                    self.function_value(name, e.span)
                }
                None => {
                    if self.hidden_outer(name) {
                        self.hidden_name(name, e.span);
                    } else {
                        self.undeclared(name, e.span);
                    }
                    None
                }
            },
            ExprKind::Unary { op, value } => {
                let expected = payload(expected);
                let unsigned_expected = matches!(expected,
                    Some(t) if t.is_number() && !t.is_signed_number());
                if let (UnOp::Neg, ExprKind::Int(text), false) =
                    (op, &value.kind, unsigned_expected)
                {
                    let signed = String::from("-") + text;
                    self.int_literal(&signed, e.span, expected)
                } else if matches!(op, UnOp::Addr | UnOp::AddrMut) {
                    self.addr_expr(*op, value, e.span)
                } else {
                    let t = self.expr(value, expected)?;
                    match op {
                        UnOp::Neg if t.is_signed_number() => Some(t),
                        UnOp::Neg => {
                            self.sink.error(
                                codes::E4017,
                                format!(
                                    "`-` does not apply to `{}`",
                                    t.name()
                                ),
                                e.span,
                            );
                            None
                        }
                        UnOp::Not if t == Ty::Bool => Some(Ty::Bool),
                        UnOp::Not => {
                            self.sink.error(
                                codes::E4017,
                                format!(
                                    "`!` applies to `bool`, not to \
                                     `{}`",
                                    t.name()
                                ),
                                e.span,
                            );
                            None
                        }
                        UnOp::Deref => match t {
                            Ty::Ptr(inner) | Ty::MutPtr(inner) => {
                                Some(*inner)
                            }
                            other => {
                                self.sink.error(
                                    codes::E4017,
                                    format!(
                                        "`*` applies to a pointer, \
                                         not to `{}`",
                                        other.name()
                                    ),
                                    e.span,
                                );
                                None
                            }
                        },
                        UnOp::Addr | UnOp::AddrMut => unreachable!(),
                    }
                }
            }
            ExprKind::Binary { op, left, right } => {
                self.binary(*op, left, right, e.span, expected)
            }
            ExprKind::Create { name, args } => {
                self.create(name, args, e.span)
            }
            ExprKind::Arena(a) => self.arena(a),
            ExprKind::Block(b) => self.block_value(b, expected),
            ExprKind::ChainCall {
                base,
                op,
                op_span,
                block,
            } => self.chain_call(base, *op, *op_span, block),
            ExprKind::SearchCall {
                base,
                op,
                op_span,
                head,
            } => self.search_call(base, *op, *op_span, e.span, head),
            ExprKind::Chain { first, rest } => {
                let mut prev =
                    self.expr(first, None).map(|t| t.behind().clone());
                for (op, next) in rest {
                    let t = self
                        .expr(next, prev.as_ref())
                        .map(|t| t.behind().clone());
                    self.same_type(&prev, &t, next.span);
                    if let Some(ty) = &t {
                        self.ordered(*op, ty, next.span);
                        if decimal_comparison(
                            ty,
                            self.types,
                            self.payloads,
                        ) {
                            self.panics.push(e.span);
                        }
                    }
                    prev = t;
                }
                Some(Ty::Bool)
            }
            ExprKind::Call {
                callee,
                generic_args,
                args,
            } => {
                if self.lookup(callee).is_some_and(|b| {
                    b.kind != BindKind::Const || !generic_args.is_empty()
                }) {
                    self.call_local(callee, generic_args, args, e.span)
                } else {
                    self.call(callee, generic_args, args, e.span, expected)
                }
            }
            ExprKind::CallValue { callee, args } => self.call_value(callee, args, e.span),
            ExprKind::Fn(f) => self.anonymous_function(f, e.span),
            ExprKind::Match(m) => self.match_expr(m, e.span, expected),
            ExprKind::StructLit {
                name,
                generic_args,
                fields,
            } => self.struct_lit(
                name,
                generic_args,
                fields,
                e.span,
                expected,
            ),
            ExprKind::MethodCall {
                base,
                name,
                name_span,
                args,
            } => self.method_call(
                base, name, *name_span, args, expected, e.span,
            ),
            ExprKind::VariantLit {
                base,
                variant,
                variant_span,
                generic_args: _,
                fields,
            } => {
                self.variant_lit(base, variant, *variant_span, fields)
            }
            ExprKind::ListLit(items) => {
                self.list_lit(items, e.span, payload(expected))
            }
            ExprKind::Range { start, end } => self.range_value(
                start,
                end.as_deref(),
                payload(expected),
                e.span,
            ),
            ExprKind::Index { base, at } => {
                let owner = self.expr(base, None)?;
                self.item_at(owner.behind(), at, e.span, true)
            }
            ExprKind::Within { at, list } => {
                self.within(at, list, e.span)
            }
            ExprKind::Empty => self.empty_literal(e.span, expected),
            ExprKind::Member {
                base,
                name,
                name_span,
                path,
            } => {
                self.variant_path(base, name, e.span, *path)?;
                self.member(base, name, *name_span)
            }
            ExprKind::Maybe {
                base,
                name,
                name_span,
            } => self.maybe(base, name, *name_span),
            ExprKind::Ask(inner) => self.ask(inner, e.span),
            ExprKind::OrReturn { base } => {
                self.or_return(base, e.span)
            }
        };
        let numeric_fault =
            matches!(ty.as_ref(), Some(Ty::Int(_) | Ty::Decimal));
        let float_fault = matches!(ty.as_ref(), Some(Ty::Float(_)));
        let may_panic = match &e.kind {
            ExprKind::Binary { op, .. } => {
                (numeric_fault || float_fault) && arithmetic(*op)
            }
            ExprKind::Unary {
                op: UnOp::Neg,
                value,
            } => {
                numeric_fault
                    && !matches!(value.kind, ExprKind::Int(_))
            }
            ExprKind::Index { .. } | ExprKind::Arena(_) => {
                ty.is_some()
            }
            ExprKind::MethodCall { base, name, .. } => {
                let at = base.span;
                let at = (at.file, at.start, at.end);
                let key_fault = match self.typed.get(&at) {
                    Some(Ty::Map(key, _)) => {
                        matches!(name.trim_end_matches('~'), "put" | "get")
                            && decimal_comparison(
                                key,
                                self.types,
                                self.payloads,
                            )
                    }
                    _ => false,
                };
                ty.is_some() && key_fault
            }
            ExprKind::Within { list, .. } => self
                .typed
                .get(&(list.span.file, list.span.start, list.span.end))
                .is_some_and(|t| match t {
                    Ty::Map(key, _) => decimal_comparison(
                        key,
                        self.types,
                        self.payloads,
                    ),
                    _ => false,
                }),
            ExprKind::Match(m) => {
                m.arms
                    .iter()
                    .any(|a| matches!(&a.pattern, Pattern::Literal(_)))
                    && self
                        .typed
                        .get(&(
                            m.scrutinee.span.file,
                            m.scrutinee.span.start,
                            m.scrutinee.span.end,
                        ))
                        .is_some_and(|t| {
                            decimal_comparison(
                                t,
                                self.types,
                                self.payloads,
                            )
                        })
            }
            _ => false,
        };
        let question = match &e.kind {
            ExprKind::Binary { op, .. } => {
                (numeric_fault || float_fault) && arithmetic(*op)
            }
            ExprKind::Unary {
                op: UnOp::Neg,
                value,
            } => {
                numeric_fault
                    && !matches!(value.kind, ExprKind::Int(_))
            }
            ExprKind::Index { .. } => ty.is_some(),
            _ => false,
        };
        if may_panic {
            self.panics.push(e.span);
            if question {
                self.question_panics.push(e.span);
            }
        }
        if let Some(t) = &ty {
            self.typed.insert(
                (e.span.file, e.span.start, e.span.end),
                t.clone(),
            );
        }
        self.note_answer_sites(e);
        ty
    }

    fn arith_method(
        &mut self,
        owner: &Ty,
        name: &str,
        span: Span,
        args: &[Expr],
    ) -> Option<Ty> {
        if let Some(to) = Numeric::from_method(name) {
            return self.conversion(owner, to, name, span, args);
        }
        let op = BinOp::from_method(name);
        if op.is_none() && name != "neg" {
            self.sink.push(
                Diagnostic::error(
                    codes::E4012,
                    format!(
                        "`{}` has no method `{name}`",
                        owner.name()
                    ),
                    span,
                )
                .with_note("there are: add, sub, mul, div, rem, neg, \
                            shl, shr, to_i8 ... to_i128, to_u8 ... \
                            to_u64, to_f32, to_f64, to_decimal"),
            );
            return None;
        }
        if name == "neg" && matches!(owner, Ty::Int(w) if !w.signed) {
            self.sink.error(
                codes::E4017,
                format!("`.neg` does not apply to `{}`", owner.name()),
                span,
            );
            return None;
        }
        if matches!(op, Some(BinOp::Shl | BinOp::Shr))
            && !matches!(owner, Ty::Int(_))
        {
            self.sink.error(
                codes::E4017,
                format!(
                    "`.{name}` applies only to integers, not to `{}`",
                    owner.name()
                ),
                span,
            );
            return None;
        }
        let want = usize::from(name != "neg");
        if args.len() != want {
            self.sink.error(
                codes::E4009,
                format!("`.{name}` takes {want} value(s)"),
                span,
            );
            return None;
        }
        if let [arg] = args {
            let got = self.expr(arg, Some(owner));
            self.same_type(&Some(owner.clone()), &got, arg.span);
        }
        Some(Ty::Optional(Box::new(owner.clone())))
    }

    fn optional_method(
        &mut self,
        owner: &Ty,
        inner: &Ty,
        name: &str,
        span: Span,
        args: &[Expr],
    ) -> Option<Ty> {
        match name {
            "or" => {
                let [d] = args else {
                    self.sink.error(
                        codes::E4009,
                        "`.or` takes one value".to_string(),
                        span,
                    );
                    return None;
                };
                let t = self.expr(d, Some(inner))?;
                if self.static_view(d, &t, inner) {
                    return Some(inner.clone());
                }
                if !self.takes(&t, inner, d.span) {
                    let mut said = Diagnostic::error(
                        codes::E4001,
                        format!(
                            "the replacement has type `{}`, but `{}` is \
                             needed",
                            t.name(),
                            inner.name()
                        ),
                        d.span,
                    )
                    .with_label(format!("this is `{}`", t.name()));
                    if let Ty::Ref(seen) = inner
                        && **seen == t
                    {
                        let ty = t.name();
                        said = said
                            .with_note(
                                "the answer looks at an element in place, \
                                 so the spare is a view too",
                            )
                            .with_help(format!(
                                "use a string without substitutions, \
                                 `.or(\"нет\")`, look at a named spare: \
                                 `seen as Ref<{ty}> = spare.ref();` and \
                                 `.or(seen)`, or take your own first: \
                                 `.then {{ |w| w.copy() }}.or(...)`"
                            ));
                        if matches!(
                            &d.kind,
                            ExprKind::Str(parts)
                                if !parts
                                    .iter()
                                    .all(|p| matches!(p, StrPart::Text(_)))
                        ) {
                            said = said.with_note(
                                "this string is made at run time, and a \
                                 view cannot look at a value nobody \
                                 keeps",
                            );
                        }
                    }
                    self.sink.push(said);
                    return None;
                }
                Some(inner.clone())
            }
            "or_stop" => {
                let [message] = args else {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E4001,
                            "`.or_stop` takes one string: the message",
                            span,
                        )
                        .with_note("`.or_stop(\"нет имени для {id}\")`"),
                    );
                    return None;
                };
                self.frames.push(Ok(message.span));
                let said = self.expr(message, Some(&Ty::Str));
                self.frames.pop();
                let said = said?;
                if said != Ty::Str {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E4001,
                            format!(
                                "`.or_stop` takes a string, but this is \
                                 `{}`",
                                said.name()
                            ),
                            message.span,
                        )
                        .with_note("`.or_stop(\"нет имени для {id}\")`"),
                    );
                    return None;
                }
                let text = |p: &StrPart| matches!(p, StrPart::Text(_));
                let literal = matches!(
                    &message.kind,
                    ExprKind::Str(parts) if parts.iter().all(text)
                );
                if !literal {
                    let at = message.span;
                    self.notes.lazy_stops.insert((at.file, at.start, at.end));
                }
                Some(inner.clone())
            }
            "with" => {
                self.block_arity(
                    span,
                    "`.with(...)` is followed by \
                     `.then { |a, b| ... }`",
                );
                None
            }
            _ => {
                self.sink.push(
                    Diagnostic::error(
                        codes::E4006,
                        format!(
                            "`{}` may be absent: `{name}` belongs to \
                             its value",
                            owner.name()
                        ),
                        span,
                    )
                    .with_note(format!(
                        "reach the value first: \
                         `.then {{ |v| v.{name}(...) }}`"
                    )),
                );
                None
            }
        }
    }

    fn note_answer_sites(&mut self, e: &Expr) {
        if let ExprKind::Index { base, .. } = &e.kind {
            let at = (
                base.span.file,
                base.span.start,
                base.span.end,
            );
            let owner = self.typed.get(&at).map(behind_ref);
            if let Some(Ty::Map(key, _)) = owner {
                self.notes.sites.note(e.span, Reason::KeyNotFound);
                if key_may_overflow(key, &self.types) {
                    self.notes
                        .sites
                        .note(e.span, Reason::ArithmeticOverflow);
                }
            }
            return;
        }
        let ExprKind::MethodCall { base, name, .. } = &e.kind else {
            return;
        };
        let at = (base.span.file, base.span.start, base.span.end);
        let owner = self.typed.get(&at).map(behind_ref);
        let span = matches!(owner, Some(Ty::Span(_) | Ty::MutSpan(_)));
        if name == "get" && span {
            self.notes.sites.note(e.span, Reason::IndexOutOfBounds);
        }
        const INDEX: &[Reason] = &[Reason::IndexOutOfBounds];
        const DEAD: &[Reason] = &[Reason::EscapedArena];
        const SPEND: &[Reason] =
            &[Reason::ArenaExhausted, Reason::EscapedArena];
        const WRITE: &[Reason] = &[
            Reason::IndexOutOfBounds,
            Reason::ArenaExhausted,
            Reason::EscapedArena,
        ];
        let reasons: &[Reason] = match (owner, name.as_str()) {
            (Some(Ty::List(_)), "first" | "last" | "at" | "pop") => {
                INDEX
            }
            (Some(Ty::MutSpan(_)), "set") => WRITE,
            (Some(Ty::Arena), "alloc" | "alloc_zeroed") => SPEND,
            (Some(Ty::Arena), "copy_out")
            | (Some(Ty::Span(_) | Ty::MutSpan(_)), "get") => DEAD,
            (Some(Ty::Map(_, _)), "get") => &[Reason::KeyNotFound],
            (Some(t), "neg") if t.is_number() => {
                &[Reason::ArithmeticOverflow]
            }
            (Some(t), n) if Numeric::from_method(n).is_some() => {
                match (Self::numeric(t), Numeric::from_method(n)) {
                    (Some(from), Some(to)) if !to.holds(from) => {
                        &[Reason::ArithmeticOverflow]
                    }
                    _ => &[],
                }
            }
            (Some(t), _) if t.is_number() => BinOp::from_method(name)
                .map_or(&[], |op| arithmetic_reasons(op, Some(t))),
            _ => &[],
        };
        for reason in reasons {
            self.notes.sites.note(e.span, *reason);
        }
        let optional = matches!(owner, Some(Ty::Optional(_)));
        if name == "or_stop" && optional {
            self.notes.sites.note(e.span, Reason::ExpectationFailed);
            self.panics.push(e.span);
        }
    }

    fn int_literal(
        &mut self,
        text: &str,
        span: Span,
        expected: Option<&Ty>,
    ) -> Option<Ty> {
        let ty = match expected {
            Some(t) if t.is_number() => t.clone(),
            _ => Ty::Int(IntWidth::signed(64)),
        };
        if ty == Ty::Decimal && text.parse::<i128>().is_err() {
            self.sink.error(codes::E4003, "number is too long", span);
        }
        if let Ty::Float(bits) = &ty {
            self.float_fits(text, *bits, span);
        }
        if let Ty::Int(w) = &ty {
            match text.parse::<i128>() {
                Ok(v) if w.holds(v) => {}
                Ok(v) => {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E4003,
                            format!(
                                "{v} does not fit in `{}`",
                                ty.name()
                            ),
                            span,
                        )
                        .with_note(format!(
                            "bounds of `{}`: from {} to {}",
                            ty.name(),
                            w.min(),
                            w.max()
                        )),
                    );
                }
                Err(_) => {
                    self.sink.error(
                        codes::E4003,
                        "number is too long",
                        span,
                    );
                }
            }
        }
        Some(ty)
    }
    fn significant(text: &str) -> usize {
        let body: String =
            text.chars().filter(|c| c.is_ascii_digit()).collect();
        let trimmed = body.trim_start_matches('0');
        if trimmed.is_empty() {
            1
        } else {
            trimmed.len()
        }
    }

    fn float_fits(&mut self, text: &str, bits: u32, span: Span) {
        let digits = Self::significant(text);
        let room = if bits == 32 { 7 } else { 15 };
        if digits <= room {
            return;
        }
        self.sink.push(
            Diagnostic::error(
                codes::E4003,
                format!(
                    "the number is not exact in `f{bits}`: {digits} \
                     significant digits"
                ),
                span,
            )
            .with_note(format!(
                "`f{bits}` holds at most {room}; write it shorter or \
                 use `decimal`"
            )),
        );
    }

    fn float_holds(&mut self, text: &str, bits: u32, span: Span) {
        let Ok(value) = text.parse::<f64>() else {
            return;
        };
        let narrowed = if bits == 32 {
            value as f32 as f64
        } else {
            value
        };
        if narrowed.is_finite() {
            return;
        }
        self.sink.push(
            Diagnostic::error(
                codes::E4003,
                format!("the number does not fit in `f{bits}`"),
                span,
            )
            .with_note(format!(
                "`f{bits}` cannot hold this number; use a wider \
                 width or another type"
            )),
        );
    }

    fn dec_literal(&mut self, text: &str, span: Span) {
        if Decimal::parse(text).is_some() {
            return;
        }
        self.sink.push(
            Diagnostic::error(
                codes::E4003,
                "the number is not exact",
                span,
            )
            .with_note(format!(
                "at most {} digits after the point",
                decimal::MAX_SCALE
            )),
        );
    }

    fn binary(
        &mut self,
        op: BinOp,
        left: &Expr,
        right: &Expr,
        span: Span,
        expected: Option<&Ty>,
    ) -> Option<Ty> {
        let place = match expected {
            Some(Ty::Optional(inner)) => Some(&**inner),
            other => other,
        }
        .filter(|t| t.is_number());
        let lt = self.expr(left, place).map(|t| t.behind().clone());
        let rt =
            self.expr(right, lt.as_ref()).map(|t| t.behind().clone());
        self.binary_typed(op, lt, rt, span, Some((left, right)))
    }

    fn binary_typed(
        &mut self,
        op: BinOp,
        lt: Option<Ty>,
        rt: Option<Ty>,
        span: Span,
        hint: Option<(&Expr, &Expr)>,
    ) -> Option<Ty> {
        if matches!(op, BinOp::Eq | BinOp::Ne | BinOp::Lt | BinOp::Le | BinOp::Gt | BinOp::Ge)
            && [&lt, &rt].into_iter().flatten().any(|ty| {
                let tables = self.tables();
                capabilities::holds_fn(ty, &tables)
            })
        {
            self.sink.error(
                codes::E4019,
                "function values cannot be compared",
                span,
            );
            return None;
        }
        let decimal = [&lt, &rt].iter().any(|t| {
            t.as_ref().is_some_and(|ty| {
                matches!(ty, Ty::Decimal)
                    || decimal_comparison(
                        ty,
                        self.types,
                        self.payloads,
                    )
            })
        });
        let shifts = matches!(
            op,
            BinOp::Rem
                | BinOp::Eq
                | BinOp::Ne
                | BinOp::Lt
                | BinOp::Le
                | BinOp::Gt
                | BinOp::Ge
        );
        if decimal && shifts {
            self.notes.sites.note(span, Reason::ArithmeticOverflow);
        }
        if let (Some(a), Some(b)) = (&lt, &rt) {
            let note = if a != b {
                hint.and_then(|(l, r)| self.apart_note(op, l, r, b))
            } else {
                None
            };
            if let Some(note) = note {
                self.sink.push(
                    Diagnostic::error(
                        codes::E4018,
                        format!(
                            "operands of different types: `{}` and \
                             `{}`",
                            a.name(),
                            b.name()
                        ),
                        span,
                    )
                    .with_note(note),
                );
                return None;
            }
        }
        self.same_type(&lt, &rt, span)?;
        let t = lt?;
        if matches!(
            op,
            BinOp::Eq
                | BinOp::Ne
                | BinOp::Lt
                | BinOp::Le
                | BinOp::Gt
                | BinOp::Ge
        ) && decimal_comparison(&t, self.types, self.payloads)
        {
            self.panics.push(span);
        }
        match op {
            BinOp::Add
            | BinOp::Sub
            | BinOp::Mul
            | BinOp::Div
            | BinOp::Rem => {
                if !t.is_number() {
                    self.sink.error(
                        codes::E4017,
                        format!(
                            "`{}` does not apply to `{}`",
                            op.name(),
                            t.name()
                        ),
                        span,
                    );
                    return None;
                }
                Some(t)
            }
            BinOp::Shl
            | BinOp::Shr
            | BinOp::BitAnd
            | BinOp::BitXor
            | BinOp::BitOr => {
                if !matches!(t, Ty::Int(_)) {
                    self.sink.error(
                        codes::E4017,
                        format!(
                            "`{}` applies only to integers, not to \
                                 `{}`",
                            op.name(),
                            t.name()
                        ),
                        span,
                    );
                    return None;
                }
                Some(t)
            }
            BinOp::And | BinOp::Or => {
                if t != Ty::Bool {
                    self.sink.error(
                        codes::E4017,
                        format!(
                            "`{}` applies to `bool`, not to `{}`",
                            op.name(),
                            t.name()
                        ),
                        span,
                    );
                    return None;
                }
                Some(Ty::Bool)
            }
            BinOp::Eq | BinOp::Ne => {
                let tables = self.tables();
                if let Some(name) = capabilities::missing(
                    &t,
                    Capability::Equatable,
                    &cap_env(&self.caps),
                    &tables,
                ) {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E4019,
                            format!("`{name}` cannot be compared"),
                            span,
                        )
                        .with_note(format!(
                            "declare the parameter as \
                             `<{name}: equatable>`; `ordered` gives \
                             equality too"
                        )),
                    );
                    return None;
                }
                if capabilities::grows_in(&t, &tables) {
                    self.sink.error(
                        codes::E4019,
                        format!(
                            "`{}` cannot be compared: recursive type \
                             grows without bound",
                            t.name()
                        ),
                        span,
                    );
                    return None;
                }
                Some(Ty::Bool)
            }
            _ => {
                self.ordered(op, &t, span)?;
                Some(Ty::Bool)
            }
        }
    }

    fn ordered(
        &mut self,
        op: BinOp,
        t: &Ty,
        span: Span,
    ) -> Option<()> {
        if t.is_ordered() {
            return Some(());
        }
        if let Ty::Var(name) = t {
            if self
                .caps
                .get(name)
                .is_some_and(|c| c.has(Capability::Ordered))
            {
                return Some(());
            }
            self.sink.push(
                Diagnostic::error(
                    codes::E4019,
                    format!("`{name}` is not ordered"),
                    span,
                )
                .with_note(format!(
                    "declare the parameter as `<{name}: ordered>`"
                ))
                .with_note("order compares numbers, chars and \
                            strings"),
            );
            return None;
        }
        self.sink.push(
            Diagnostic::error(
                codes::E4019,
                format!(
                    "`{}` does not order `{}`",
                    op.name(),
                    t.name()
                ),
                span,
            )
            .with_note("order compares numbers, chars and strings"),
        );
        None
    }

    fn note_unset(&mut self, written: &[(String, Span, Expr)], owner: &str) {
        for (field, field_span, value) in written {
            if matches!(value.kind, ExprKind::Empty)
                && value.span.start == field_span.start
            {
                let at = (value.span.file, value.span.start, value.span.end);
                self.notes.unset.insert(at, format!("{field} у \
                                                     {owner}"));
            }
        }
    }

    fn note_sites(&mut self, e: &Expr) {
        self.passed_for_change(e);
        match &e.kind {
            ExprKind::Empty => {
                let at = (e.span.file, e.span.start, e.span.end);
                if self.notes.resets.contains(&at) {
                    let said = vec![
                        Part::Word("отпущено: ".to_string()),
                        Part::Source(at.0, at.1, at.2),
                    ];
                    self.notes.sites.note_said(e.span, Reason::LetGo, said);
                } else {
                    let field = self.notes.unset.get(&at).cloned();
                    let said = vec![Part::Word(format!(
                        "конец: {}",
                        field.unwrap_or_default()
                    ))];
                    self.notes.sites.note_said(
                        e.span,
                        Reason::FieldUnset,
                        said,
                    );
                }
            }
            ExprKind::Binary { op, .. } => {
                let at = (e.span.file, e.span.start, e.span.end);
                let ty = self.typed.get(&at);
                for reason in arithmetic_reasons(*op, ty) {
                    self.notes.sites.note(e.span, *reason);
                }
            }
            ExprKind::Unary { op: UnOp::Neg, .. } => {
                self.notes.sites.note(e.span, Reason::ArithmeticOverflow);
            }
            ExprKind::Call { callee, .. }
                if self.functions.contains_key(callee.as_str())
                    || self.types.contains_key(callee.as_str()) =>
            {
                let conditions = self
                    .functions
                    .get(callee.as_str())
                    .map(|s| s.requires.clone())
                    .unwrap_or_default();
                if !conditions.is_empty() {
                    let mut said = Vec::new();
                    for (i, (file, start, end)) in
                        conditions.into_iter().enumerate()
                    {
                        let lead = if i == 0 { "requires(" } else { ", requires(" };
                        said.push(Part::Word(lead.to_string()));
                        said.push(Part::Source(file, start, end));
                        said.push(Part::Word(")".to_string()));
                    }
                    said.push(Part::Word(format!(" у {callee}")));
                    self.notes.sites.note_said(
                        e.span,
                        Reason::ContractUnmet,
                        said,
                    );
                    let ExprKind::Call { args, .. } = &e.kind else {
                        unreachable!("matched a call");
                    };
                    let params = self
                        .functions
                        .get(callee.as_str())
                        .map(|s| s.params.clone())
                        .unwrap_or_default();
                    for (a, t) in args.iter().zip(params) {
                        let at = (a.span.file, a.span.start, a.span.start);
                        self.typed.insert(at, t);
                    }
                }
                self.notes
                    .sites
                    .note(e.span, Reason::StackLimitExceeded);
            }
            ExprKind::MethodCall { name, .. }
                if !matches!(
                    name.as_str(),
                    "len" | "copy" | "ref" | "mut_ref" | "push" | "or"
                ) =>
            {
                self.notes
                    .sites
                    .note(e.span, Reason::StackLimitExceeded);
            }
            ExprKind::Index { .. } => {
                self.notes.sites.note(e.span, Reason::IndexOutOfBounds);
            }
            ExprKind::ChainCall {
                op: ChainOp::When,
                op_span,
                block,
                ..
            } => {
                let c = condition_span(block);
                let said = vec![
                    Part::Word("не прошло: ".to_string()),
                    Part::Source(c.file, c.start, c.end),
                ];
                self.notes.sites.note_said(*op_span, Reason::Rejected, said);
            }
            ExprKind::SearchCall {
                op,
                op_span,
                head,
                ..
            } => {
                if *op == SearchOp::Find {
                    let said = match &**head {
                        SearchHead::Bind {
                            pattern,
                            pattern_span,
                            cond,
                        } => {
                            let prefix = match pattern {
                                Pattern::Bind { name, .. } => {
                                    vec![Part::Word(format!(
                                        "нет {name}, где "
                                    ))]
                                }
                                _ => vec![
                                    Part::Word("нет ".to_string()),
                                    Part::Source(
                                        pattern_span.file,
                                        pattern_span.start,
                                        pattern_span.end,
                                    ),
                                    Part::Word(", где ".to_string()),
                                ],
                            };
                            let mut out = prefix;
                            out.push(Part::Source(
                                cond.span.file,
                                cond.span.start,
                                cond.span.end,
                            ));
                            out
                        }
                        SearchHead::Pattern { span, .. } => vec![
                            Part::Word(
                                "нет элемента по образцу ".to_string(),
                            ),
                            Part::Source(span.file, span.start, span.end),
                        ],
                        SearchHead::Arg(arg) => vec![
                            Part::Word(
                                "нет элемента по правилу ".to_string(),
                            ),
                            Part::Source(
                                arg.span.file,
                                arg.span.start,
                                arg.span.end,
                            ),
                        ],
                    };
                    self.notes.sites.note_said(
                        *op_span,
                        Reason::NotFound,
                        said,
                    );
                }
                self.notes.sites.note(
                    e.span,
                    Reason::CollectionModifiedDuringIteration,
                );
            }
            _ => {}
        }
    }

    fn note_pattern_sites(
        &mut self,
        pattern: &Pattern,
        at: Span,
        shown: Span,
    ) {
        let may = |self_: &Self, e: &Expr| {
            let at = (e.span.file, e.span.start, e.span.end);
            self_.typed.get(&at).is_some_and(|ty| {
                key_may_overflow(ty, &self_.types)
            })
        };
        let said = vec![Part::Source(shown.file, shown.start, shown.end)];
        match pattern {
            Pattern::Literal(v) => {
                if may(self, v) {
                    self.notes.sites.note_said(
                        at,
                        Reason::ArithmeticOverflow,
                        said,
                    );
                }
            }
            Pattern::Range { start, end, span } => {
                if may(self, start)
                    || end.as_deref().is_some_and(|e| may(self, e))
                {
                    self.notes.sites.note_said(
                        *span,
                        Reason::ArithmeticOverflow,
                        said,
                    );
                }
            }
            Pattern::Record { fields, .. } => {
                for f in fields {
                    self.note_pattern_sites(&f.pattern, f.name_span, shown);
                }
            }
            Pattern::VariantWith { args, variant_span, .. } => {
                for a in args {
                    let fspan =
                        pattern_span(a).unwrap_or(*variant_span);
                    self.note_pattern_sites(a, fspan, shown);
                }
            }
            _ => {}
        }
    }

    fn accepts(&mut self, actual: &Ty, expected: &Ty, at: Span) -> bool {
        fn fits(actual: &Ty, expected: &Ty) -> bool {
            match (actual, expected) {
                (Ty::Fn(got), Ty::Fn(want)) => want.accepts(got),
                (Ty::Optional(got), Ty::Optional(want)) => fits(got, want),
                _ => actual == expected,
            }
        }
        if fits(actual, expected) {
            return true;
        }
        let Ty::Optional(inner) = expected else {
            return false;
        };
        if !fits(actual, inner) {
            return false;
        }
        self.notes
            .injections
            .insert((at.file, at.start, at.end), expected.clone());
        true
    }

    fn takes(&mut self, actual: &Ty, expected: &Ty, at: Span) -> bool {
        self.takes_declared(actual, expected, at, None)
    }

    fn static_view(&mut self, e: &Expr, got: &Ty, want: &Ty) -> bool {
        let plain = matches!(&e.kind, ExprKind::Str(parts)
            if parts.iter().all(|p| matches!(p, StrPart::Text(_))));
        let view = *want == Ty::Ref(Box::new(Ty::Str));
        if !(plain && view && *got == Ty::Str) {
            return false;
        }
        self.typed.insert(
            (e.span.file, e.span.start, e.span.end),
            want.clone(),
        );
        true
    }

    fn takes_declared(
        &mut self,
        actual: &Ty,
        expected: &Ty,
        at: Span,
        declared: Option<&TypeExpr>,
    ) -> bool {
        if self.accepts(actual, expected, at) {
            return true;
        }
        if layers_apart(actual, expected) > 1 {
            self.sink.push(
                Diagnostic::error(
                    codes::E4001,
                    format!(
                        "`{}` does not go into `{}`: only one `~` \
                         layer is added",
                        actual.name(),
                        expected.name()
                    ),
                    at,
                )
                .with_label(format!("this is `{}`", actual.name()))
                .with_note(
                    "put the value into the inner optional first, then \
                     that one into the outer",
                ),
            );
            return true;
        }
        let Ty::Optional(inner) = actual else {
            return false;
        };
        if **inner != *expected {
            return false;
        }
        let mut said = Diagnostic::error(
            codes::E4006,
            format!(
                "`{}` may be absent where `{}` is required",
                actual.name(),
                expected.name()
            ),
            at,
        )
        .with_label(format!("this is `{}`", actual.name()))
        .with_help(
            "reach the value first: `.or(...)`, \
             `.then { |v| ... }` or `.or_return()`",
        );
        if let Some(written) = declared {
            said = said
                .with_place(written.span, declared_here(written, expected));
        }
        self.sink.push(said);
        true
    }

    fn same_type(
        &mut self,
        a: &Option<Ty>,
        b: &Option<Ty>,
        span: Span,
    ) -> Option<()> {
        let (a, b) = (a.as_ref()?, b.as_ref()?);
        if a == b {
            return Some(());
        }
        self.sink.push(
            Diagnostic::error(
                codes::E4018,
                format!(
                    "operands of different types: `{}` and `{}`",
                    a.name(),
                    b.name()
                ),
                span,
            )
            .with_note(self.how_to_match(a, b)),
        );
        None
    }

    fn how_to_match(&self, a: &Ty, b: &Ty) -> String {
        let narrows = |x: &Ty, y: &Ty| match x {
            Ty::Optional(inner) => inner.as_ref() == y,
            _ => false,
        };
        if narrows(a, b) || narrows(b, a) {
            return "the value may be missing: reach it with \
                    `.then { |v| ... }` or `.or(...)`"
                .into();
        }
        let (Some(x), Some(y)) = (Self::numeric(a), Self::numeric(b))
        else {
            return "declare both of one type".into();
        };
        let sure = |from: Numeric, to: Numeric, f: &Ty, t: &Ty| {
            (to.reaches(from) && to.holds(from)).then(|| {
                let (f, t) = (f.name(), t.name());
                format!(
                    "`.to_{t}()` turns the `{f}` one into `{t}`: it \
                     always fits"
                )
            })
        };
        sure(x, y, a, b).or_else(|| sure(y, x, b, a)).unwrap_or_else(
            || {
                "declare both of one type, or turn one with \
                 `.to_...()`: it answers `~T`"
                    .into()
            },
        )
    }

    fn apart_note(
        &self, op: BinOp, left: &Expr, right: &Expr, rt: &Ty,
    ) -> Option<String> {
        let bitwise = matches!(
            op,
            BinOp::BitAnd
                | BinOp::BitXor
                | BinOp::BitOr
                | BinOp::Shl
                | BinOp::Shr
        );
        let cmp = match &right.kind {
            ExprKind::Binary { op: c, .. } if c.direction().is_some()
                || matches!(c, BinOp::Eq | BinOp::Ne) => Some(*c),
            ExprKind::Chain { rest, .. } => {
                rest.first().map(|(c, _)| *c)
            }
            _ => None,
        };
        if let (true, Some(cmp)) = (bitwise, cmp) {
            let (op, cmp) = (op.name(), cmp.name());
            return Some(format!(
                "`{cmp}` binds tighter than `{op}`: put the `{op}` in \
                 parentheses, `(a {op} b) {cmp} c`"
            ));
        }
        match &left.kind {
            ExprKind::Int(text) if matches!(rt, Ty::Int(_)) => {
                let advice = if matches!(op,
                    BinOp::Add
                        | BinOp::Mul
                        | BinOp::BitAnd
                        | BinOp::BitXor
                        | BinOp::BitOr
                        | BinOp::Eq
                        | BinOp::Ne
                ) {
                    "put it on the right, or name it"
                } else {
                    "name it"
                };
                Some(format!(
                    "a literal on the left becomes `int`: \
                     {advice}, `k as {} = {text};`",
                    rt.name()
                ))
            }
            _ => None,
        }
    }

    fn conversion(
        &mut self,
        owner: &Ty,
        to: Numeric,
        name: &str,
        span: Span,
        args: &[Expr],
    ) -> Option<Ty> {
        let from = Self::numeric(owner)?;
        if !to.reaches(from) {
            let why = match from {
                Numeric::Decimal => "it is `decimal` already",
                _ => "a binary fraction does not turn into a decimal \
                      one exactly",
            };
            self.sink.push(
                Diagnostic::error(
                    codes::E4012,
                    format!(
                        "`{}` has no method `{name}`",
                        owner.name()
                    ),
                    span,
                )
                .with_note(why),
            );
            return None;
        }
        if !args.is_empty() {
            self.sink.error(
                codes::E4009,
                format!("`.{name}` takes 0 value(s)"),
                span,
            );
            return None;
        }
        let ty = match to {
            Numeric::Int { bits, signed } => {
                Ty::Int(IntWidth { bits, signed })
            }
            Numeric::Float(bits) => Ty::Float(bits),
            Numeric::Decimal => Ty::Decimal,
        };
        match to.holds(from) {
            true => Some(ty),
            false => Some(Ty::Optional(Box::new(ty))),
        }
    }

    fn numeric(ty: &Ty) -> Option<Numeric> {
        Some(match ty {
            Ty::Int(w) => Numeric::Int {
                bits: w.bits,
                signed: w.signed,
            },
            Ty::Float(bits) => Numeric::Float(*bits),
            Ty::Decimal => Numeric::Decimal,
            _ => return None,
        })
    }

    fn turned(from: &Ty, to: &Ty) -> Option<String> {
        let (x, y) = (Self::numeric(from)?, Self::numeric(to)?);
        if !y.reaches(x) {
            return None;
        }
        let t = to.name();
        let (into, how) = match y.holds(x) {
            true => (t.clone(), "it always fits"),
            false => (format!("~{t}"), "it may not fit"),
        };
        Some(format!("`.to_{t}()` turns it into `{into}`: {how}"))
    }

    fn statement(&mut self, s: &Stmt) {
        match s {
            Stmt::Let(l) => {
                let Some(declared) = resolve_in(
                    &l.ty,
                    self.enums,
                    self.types,
                    &self.generics,
                    &self.effect_scope,
                ) else {
                    self.sink.error(
                        codes::E4002,
                        format!("unknown type `{}`", l.ty),
                        l.ty.span,
                    );
                    self.expr(&l.value, None);
                    let scope =
                        self.scopes.last_mut().expect("scope exists");
                    scope.insert(
                        l.name.clone(),
                        Binding {
                            ty: Ty::Unit,
                            is_mut: false,
                            kind: BindKind::Refused,
                        },
                    );
                    return;
                };
                pointer_mut_refused(
                    l.is_mut,
                    &declared,
                    &l.name,
                    l.name_span,
                    self.sink,
                );
                let made = match &l.value.kind {
                    ExprKind::MethodCall {
                        base, name, args, ..
                    } if args.is_empty()
                        && matches!(
                            name.as_str(),
                            "ref" | "mut_ref"
                        ) =>
                    {
                        let at = l.value.span;
                        let change = name == "mut_ref";
                        let t = self.make_ref(base, change, at);
                        if let Some(t) = &t {
                            let key = (at.file, at.start, at.end);
                            self.typed.insert(key, t.clone());
                        }
                        Some(t)
                    }
                    _ => None,
                };
                let actual = match made {
                    Some(t) => t,
                    None => self.expr(&l.value, Some(&declared)),
                };
                if let Some(actual) = actual {
                    if !self.takes_declared(
                        &actual,
                        &declared,
                        l.value.span,
                        Some(&l.ty),
                    ) {
                        let mut said = Diagnostic::error(
                            codes::E4001,
                            format!(
                                "declared type `{}`, but the value \
                                 has type `{}`",
                                declared.name(),
                                actual.name()
                            ),
                            l.value.span,
                        )
                        .with_label(format!(
                            "this is `{}`",
                            actual.name()
                        ))
                        .with_place(
                            l.ty.span,
                            declared_here(&l.ty, &declared),
                        )
                        .with_note(
                            "the language has no implicit conversions",
                        );
                        let how = Self::turned(&actual, &declared);
                        if let Some(how) = how {
                            said = said.with_note(how);
                        }
                        self.sink.push(said);
                    }
                }
                let at = l.name_span;
                let key = (at.file, at.start, at.end);
                self.typed.insert(key, declared.clone());
                self.declare(l, declared);
            }
            Stmt::Expr(e) => {
                let acting_match = matches!(
                    &e.kind,
                    ExprKind::Match(m) if m.arms.iter().any(|a| {
                        matches!(a.value.kind, ExprKind::Block(_))
                    })
                );
                if !acting_match
                    && !matches!(
                        e.kind,
                        ExprKind::Call { .. }
                            | ExprKind::CallValue { .. }
                            | ExprKind::MethodCall { .. }
                            | ExprKind::Arena(_)
                            | ExprKind::OrReturn { .. }
                            | ExprKind::ChainCall { .. }
                    )
                {
                    self.sink.error(
                        codes::E7009,
                        "the statement does nothing",
                        e.span,
                    );
                    return;
                }
                self.expr(e, None);
            }
            Stmt::If(i) => self.if_stmt(i),
            Stmt::Fn(f) => self.nested_function(f),
            Stmt::Assign(a) => self.assignment(a),
            Stmt::Return(r) => self.return_stmt(r),
            Stmt::Discard(e) => self.end_of_value(e),
            Stmt::Post(e) => self.post(e),
            Stmt::Drain(e) => self.drain(e),
            Stmt::Emit(e) => self.emit(e),
            Stmt::Assert(e) => {
                self.notes.sites.note(e.span, Reason::AssertionFailed);
                self.panics.push(e.span);
                self.proof(e, "assert")
            }
            Stmt::Invariant(e) => self.proof(e, "invariant"),
            Stmt::While(w) => self.while_stmt(w),
            Stmt::Undo(b) => self.undo_stmt(b),
            Stmt::For(f) => self.for_stmt(f),
            Stmt::Break(span) | Stmt::Continue(span) => {
                if self.loops == 0 {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E7005,
                            "`break` and `continue` exist only \
                                           inside a loop",
                            *span,
                        )
                        .with_note("there is no enclosing loop"),
                    );
                }
            }
        }
        if let Stmt::Let(l) = s {
            self.note_alias(l);
        }
    }

    fn note_alias(&mut self, l: &LetStmt) {
        let declared = resolve_in(
            &l.ty,
            self.enums,
            self.types,
            &self.generics,
            &self.effect_scope,
        );
        let alias =
            declared.and_then(|t| self.mut_alias(&l.value, &t));
        match alias {
            Some(place) => {
                self.mut_aliases.insert(l.name.clone(), place);
            }
            None => {
                self.mut_aliases.remove(&l.name);
            }
        }
    }
}

fn declared_here(written: &TypeExpr, declared: &Ty) -> String {
    let written = written.to_string();
    if written == declared.name() {
        return "expected due to this".to_string();
    }
    format!(
        "expected due to this: `{written}` is `{}`",
        declared.name()
    )
}

#[cfg(test)]
mod undo_tests {
    use super::tests::{fails_with, ok};

    #[test]
    fn a_place_handed_on_as_mut_ref_after_an_undoable_change_is_refused() {
        fails_with(
            "more(log as MutRef<List<int>>) { log.push(2); }
             f(log as MutRef<List<int>>, k as int) as ~int {
                 log.push~(1);
                 more(log);
                 return k.when { |v| v > 0 };
             }
             main() { }",
            "changes without `~` after an undoable change",
        );
    }

    #[test]
    fn a_rollback_is_armed_at_the_top_of_a_body_with_an_absence() {
        ok("f(xs as List<int>) as ~int {
                ~{ print(\"назад\"); }
                v as int = xs.first().or_return();
                return v; }
            main() { xs as List<int> = [1]; print(\"{f(xs).or(0)}\");
            }");
        fails_with(
            "f(n as int) as ~int { if n > 0 { ~{ print(\"x\"); } }
                return n; }
             main() { print(\"{f(1).or(0)}\"); }",
            "a rollback is armed only at the top of the body",
        );
        fails_with(
            "f(n as int) as int { ~{ print(\"x\"); } return n; }
             main() { print(\"{f(1)}\"); }",
            "a rollback runs on an absence, but the function answers",
        );
        fails_with(
            "f(xs as List<int>) as ~int {
                ~{ v as int = xs.first().or_return(); }
                return 1; }
             main() { xs as List<int> = [1]; print(\"{f(xs).or(0)}\");
             }",
            "a rollback does not leave the function",
        );
    }

    #[test]
    fn a_reversible_change_keeps_its_discipline() {
        const LOG: &str = "l as mut List<string> = [];
            v as MutRef<List<string>> = l.mut_ref();";
        ok(&format!(
            "f(log as MutRef<List<string>>) as ~int {{
                log.push~(\"a\"); log.push~(\"b\");
                xs as List<int> = []; return xs.first(); }}
             main() {{ {LOG} print(\"{{f(v).or(0)}}\"); }}"
        ));
        fails_with(
            &format!(
                "f(log as MutRef<List<string>>) as ~int {{
                    log.push~(\"a\"); log.push(\"b\");
                    xs as List<int> = []; return xs.first(); }}
                 main() {{ {LOG} print(\"{{f(v).or(0)}}\"); }}"
            ),
            "`log` changes without `~` after an undoable change",
        );
        fails_with(
            "f(m as MutRef<Map<int, int>>) as ~int { i as mut int = 0;
                while i < 2 { m.put~(i, i); i = i + 1; } return 1; }
             main() { mm as mut Map<int, int> = Map();
                v as MutRef<Map<int, int>> = mm.mut_ref();
                print(\"{f(v).or(0)}\"); }",
            "`put~` inside a loop",
        );
        fails_with(
            &format!(
                "f(log as MutRef<List<string>>) {{ log.push~(\"a\"); }}
                 main() {{ {LOG} f(v); }}"
            ),
            "`push~` is undone on an absence",
        );
        fails_with(
            &format!(
                "f(log as MutRef<List<string>>) as ~int {{
                    n as int = log.len~(); return n; }}
                 main() {{ {LOG} print(\"{{f(v).or(0)}}\"); }}"
            ),
            "`len~` is not a change the compiler can undo",
        );
    }

    #[test]
    fn what_a_rollback_reads_stays_until_the_exit() {
        fails_with(
            "keep(s as string) { print(s); }
             f(s as string) as ~int {
                ~{ print(\"{s}\"); }
                keep(s);
                xs as List<int> = [];
                return xs.first(); }
             main() { print(\"{f(\"a\").or(0)}\"); }",
            "`s` is gone before the rollback reads it",
        );
    }

    #[test]
    fn an_alias_of_an_undoable_place_changes_without_a_tilde() {
        fails_with(
            "f(log as MutRef<List<string>>) as ~int {
                log.push~(\"first\");
                view as MutRef<List<string>> = log.mut_ref();
                view.push(\"helper\");
                xs as List<int> = [];
                return xs.first(); }
             main() { log as mut List<string> = [];
                v as MutRef<List<string>> = log.mut_ref();
                print(\"{f(v).or(0)}\"); }",
            "`log` changes without `~` after an undoable change",
        );
        fails_with(
            "f(log as MutRef<List<string>>) as ~int {
                view as MutRef<List<string>> = log.mut_ref();
                log.push~(\"first\");
                view.push(\"helper\");
                xs as List<int> = [];
                return xs.first(); }
             main() { log as mut List<string> = [];
                v as MutRef<List<string>> = log.mut_ref();
                print(\"{f(v).or(0)}\"); }",
            "`log` changes without `~` after an undoable change",
        );
        fails_with(
            "f(log as MutRef<List<string>>) as ~int {
                log.push~(\"first\");
                view as MutRef<List<string>> = log.mut_ref();
                v2 as MutRef<List<string>> = view;
                v2.push(\"helper\");
                xs as List<int> = [];
                return xs.first(); }
             main() { log as mut List<string> = [];
                v as MutRef<List<string>> = log.mut_ref();
                print(\"{f(v).or(0)}\"); }",
            "`log` changes without `~` after an undoable change",
        );
        fails_with(
            "f() as ~int {
                log as mut List<string> = [];
                log.push~(\"first\");
                p as *mut List<string> = &mut log;
                (*p).push(\"helper\");
                xs as List<int> = [];
                return xs.first(); }
             main() { print(\"{f().or(0)}\"); }",
            "`log` changes without `~` after an undoable change",
        );
        fails_with(
            "note(log as MutRef<List<string>>) as int {
                return log.len(); }
             f(log as MutRef<List<string>>) as ~int {
                log.push~(\"first\");
                v as MutRef<List<string>> = log.mut_ref();
                note(v)~;
                xs as List<int> = [];
                return xs.first(); }
             main() { log as mut List<string> = [];
                v as MutRef<List<string>> = log.mut_ref();
                print(\"{f(v).or(0)}\"); }",
            "`log` changes without `~` after an undoable change",
        );
        fails_with(
            "f(log as MutRef<List<string>>) as ~int {
                log.push~(\"first\");
                view as MutRef<List<string>> = log.mut_ref();
                view.pop();
                xs as List<int> = [];
                return xs.first(); }
             main() { log as mut List<string> = [];
                v as MutRef<List<string>> = log.mut_ref();
                print(\"{f(v).or(0)}\"); }",
            "`log` changes without `~` after an undoable change",
        );
    }
}

#[cfg(test)]
mod view_tests {
    use super::tests::{diagnostics, fails_with, ok};

    const MAP: &str = "m as mut Map<int, string> = Map(); m.put(1,
                       \"ab\");
        v as Ref<Map<int, string>> = m.ref();";

    #[test]
    fn a_query_through_a_view_gives_a_view() {
        ok(&format!(
            "main() {{ {MAP}
                name as Ref<string> = v.get(1).or_stop(\"нет\");
                own as string = v.get(1).then {{ |s| s.copy()
                }}.or(\"x\");
                print(\"{{name}} {{own}}\"); }}"
        ));
        ok("main() { xs as List<int> = [5];
            v as Ref<List<int>> = xs.ref();
            n as int = v.at(0).or(0); print(\"{n}\"); }");
        fails_with(
            &format!(
                "main() {{ {MAP} w as string = v.get(1).or(3);
                    print(w); }}"
            ),
            "`i64`, but `Ref<string>` is needed",
        );
    }

    #[test]
    fn a_literal_without_substitutions_is_a_static_spare() {
        ok(&format!(
            "main() {{ {MAP}
                shown as Ref<string> = v.get(2).or(\"нет\");
                print(\"{{shown}}\"); }}"
        ));
        ok(&format!(
            "main() {{ {MAP}
                shown as Ref<string> = v.get(2).or_else {{ \"нет\" }};
                print(\"{{shown}}\"); }}"
        ));
        let said = diagnostics(&format!(
            "main() {{ {MAP} id as int = 3;
                w as Ref<string> = v.get(1).or(\"нет {{id}}\");
                print(w); }}"
        ));
        assert!(
            said.iter().any(|d| d
                .notes
                .iter()
                .any(|n| n.contains("made at run time"))),
            "ожидалось замечание про run time, а получено {said:?}"
        );
        assert!(
            said.iter().any(|d| d
                .help
                .iter()
                .any(|h| h.contains("use a string without \
                                     substitutions"))),
            "ожидалась подсказка про литерал, а получено {said:?}"
        );
        fails_with(
            &format!(
                "main() {{ {MAP}
                    found as Ref<string> = v.get(2).or(\"нет\");
                    m.put(2, \"Вера\");
                    print(\"{{found}}\"); }}"
            ),
            "`m` is lent to",
        );
    }

    #[test]
    fn the_source_does_not_change_while_the_view_lives() {
        fails_with(
            &format!(
                "main() {{ {MAP}
                    name as Ref<string> = v.get(1).or_stop(\"нет\");
                    m.put(1, \"x\"); print(\"{{name.len()}}\"); }}"
            ),
            "`m` is lent to `name` for reading",
        );
        fails_with(
            &format!(
                "main() {{ {MAP}
                    n as int = v.get(1).then {{ |s| m.put(2, \"c\");
                        s.len() }}.or(0);
                    print(\"{{n}}\"); }}"
            ),
            "`m` is lent to `v` for reading",
        );
        ok(&format!(
            "main() {{ {MAP}
                name as Ref<string> = v.get(1).or_stop(\"нет\");
                print(\"{{name.len()}}\");
                m.put(1, \"x\"); print(\"{{m.len()}}\"); }}"
        ));
    }

    #[test]
    fn map_get_on_owning_value_requires_view() {
        let said = super::tests::diagnostics(
            "main() {
                 m as mut Map<int, string> = Map();
                 m.put(1, \"a\");
                 got as ~string = m.get(1);
                 print(\"{got.or(\"\")}\");
             }",
        );
        assert!(
            said.iter().any(|d| {
                d.code == lang_diagnostics::codes::E5028
                    && d.help.iter().any(|h| h.contains(".ref()"))
            }),
            "{said:?}"
        );
        ok("main() {
                m as mut Map<string, int> = Map();
                m.put(\"a\", 1);
                print(\"{m.get(\"a\").or(0)}\");
            }");
        ok(&format!(
            "main() {{ {MAP}
                print(\"{{v.get(1).or(\"нет\")}}\"); }}"
        ));
    }
}

#[cfg(test)]
mod lost_tests {
    use super::tests::{fails_with, ok};

    const HALF: &str = "half(n as int) as ~int { return n / 2; }";

    #[test]
    fn a_thrown_away_absence_is_an_error() {
        fails_with(
            &format!("{HALF} main() {{ half(4); }}"),
            "the absence is thrown away",
        );
        fails_with(
            &format!(
                "{HALF} main() {{ x as ~int = 1; x.then {{ |v| v }};
                 }}"
            ),
            "the absence is thrown away",
        );
        fails_with(
            &format!(
                "{HALF} leave() as ~int {{ a as ~int = 8;
                    a.then {{ |v| half(v); }}.or_return();
                    return 0; }}
                 main() {{ leave()~; }}"
            ),
            "the absence is thrown away",
        );
    }

    #[test]
    fn an_answer_a_handling_and_an_end_are_not_lost() {
        ok(&format!(
            "{HALF} deep() as ~(~int) {{ xs as List<int> = [];
                 return xs.first(); }}
             take() as ~int {{
                 deep().or_return();
                 deep().or_stop(\"none\");
                 return half(2);
             }}
             main() {{
                 deep()~;
                 take()~;
                 a as ~int = 8;
                 b as ~int = a.then {{ |v| half(v) }};
                 print(\"{{b.or(0)}}\");
                 a.then {{ |v| print(\"{{v}}\") }};
             }}"
        ));
    }

    #[test]
    fn an_absence_overwritten_unread_is_an_error() {
        fails_with(
            &format!(
                "{HALF} main() {{ x as mut ~int = half(3);
                     x = half(4); print(\"{{x.or(0)}}\"); }}"
            ),
            "the absence is overwritten unread",
        );
        ok(&format!(
            "{HALF} struct Box {{ v as mut ~int; }}
             main() {{
                 x as mut ~int = half(3);
                 print(\"{{x.or(0)}}\");
                 x = half(4);
                 y as mut ~int = half(3);
                 y = half(y.or(2));
                 z as mut ~int = half(3);
                 if x.or(0) > 0 {{ z = half(4); }}
                 p as mut Box = Box {{ v = half(3) }};
                 p.v = half(4);
                 n as mut int = 1;
                 n = 2;
                 print(\"{{x.or(0)}} {{y.or(0)}} {{z.or(0)}} {{p.v.or(0)}} {{n}}\");
             }}"
        ));
    }
}

#[cfg(test)]
mod refused_tests {
    use super::tests::diagnostics;
    use lang_diagnostics::{codes, Code};

    fn said(src: &str) -> Vec<Code> {
        diagnostics(src).iter().map(|d| d.code).collect()
    }

    #[test]
    fn a_refused_variable_is_not_named_again() {
        assert_eq!(
            said(
                "main() { x as Foo = 1; print(\"{x}\");
                          y as int = x + 1; }"
            ),
            vec![codes::E4002]
        );
    }

    #[test]
    fn a_refused_variable_takes_writes_quietly() {
        assert_eq!(
            said(
                "main() { x as Foo = 1; x = 2;
                          y as mut int = 0; y = x; }"
            ),
            vec![codes::E4002]
        );
    }

    #[test]
    fn a_refused_loop_variable_is_not_named_again() {
        assert_eq!(
            said(
                "main() { word as string = \"привет\";
                          for letter in word { print(letter); } }"
            ),
            vec![codes::E4021]
        );
    }

    #[test]
    fn a_refused_constant_is_not_named_again() {
        assert_eq!(
            said("const N as Foo = 3; main() { print(\"{N}\"); }"),
            vec![codes::E4002]
        );
    }

    #[test]
    fn a_refused_function_is_not_named_again() {
        assert_eq!(
            said(
                "twice(n as int) as Foo { return n * 2; }
                 main() { a as int = twice(2); }"
            ),
            vec![codes::E4002]
        );
        assert_eq!(
            said("show(p as Foo) { } main() { show(1); }"),
            vec![codes::E4002]
        );
    }

    #[test]
    fn a_refused_field_is_not_named_again() {
        assert_eq!(
            said(
                "struct Point { x as Foo; y as int; }
                 main() { p as Point = Point { x = 1, y = 2 };
                          print(\"{p.y}\"); }"
            ),
            vec![codes::E4002]
        );
    }

    #[test]
    fn an_independent_error_is_still_named() {
        assert_eq!(
            said("main() { x as Foo = 1; z as int = \"два\"; }"),
            vec![codes::E4002, codes::E4001]
        );
    }

    #[test]
    fn an_undeclared_name_is_still_named() {
        assert_eq!(
            said("main() { print(\"{total}\"); }"),
            vec![codes::E3001]
        );
    }
}

#[cfg(test)]
mod type_tests {
    use super::tests::{fails_with, ok};

    #[test]
    fn declared_type_must_match() {
        ok("main() { a as int = 1; print(\"{a}\"); }");
        fails_with(
            "main() { a as int = 1.5; }",
            "declared type `i64`, but the value has type `f64`",
        );
        fails_with(
            "main() { a as bool = 1; }",
            "declared type `bool`, but the value has type `i64`",
        );
    }

    #[test]
    fn a_literal_must_be_writable_at_all() {
        fails_with(
            "main() { a as decimal = 1.123456789012345678901234567890d;
                      print(\"{a}\"); }",
            "the number is not exact",
        );
        fails_with(
            "main() { a as decimal =
                          9999999999999999999999999999999999999999;
                      print(\"{a}\"); }",
            "number is too long",
        );
        ok("main() { a as i128 =
                -170141183460469231731687303715884105728;
            print(\"{a}\"); }");
    }

    #[test]
    fn literal_width_comes_from_declaration() {
        ok("main() { a as i8 = 127; print(\"{a}\"); }");
        fails_with(
            "main() { a as i8 = 128; }",
            "128 does not fit in `i8`",
        );
        ok("main() { a as i8 = -128; }");
        fails_with(
            "main() { a as i8 = -129; }",
            "-129 does not fit in `i8`",
        );
        fails_with(
            "main() { a as u8 = 256; }",
            "does not fit in `u8`",
        );
        fails_with(
            "main() { a as u8 = -1; }",
            "`-` does not apply to `u8`",
        );
    }

    #[test]
    fn mixed_widths_rejected() {
        fails_with(
            "main() { a as i32 = 1; b as i64 = 2; c as i64 = a + b; }",
            "operands of different types",
        );
    }

    #[test]
    fn the_place_types_literal_arithmetic() {
        ok("f(a as i8) as i8 { return a; }
            main() { x as i8 = 1 + 1; y as f64 = 1 + 2;
                     print(\"{x} {y} {f(2 * 3)}\"); }");
    }

    #[test]
    fn the_note_reads_what_is_written() {
        let notes = |src: &str| -> Vec<String> {
            super::tests::diagnostics(src)
                .into_iter()
                .flat_map(|d| d.notes)
                .collect()
        };
        let got = notes(
            "main() { f as u8 = 6; m as u8 = 2;
                      b as bool = f & m > 0; }",
        );
        assert!(
            got.iter().any(|n| n.contains("`(a & b) > c`")),
            "{got:?}"
        );
        let got = notes("main() { a as u8 = 20; print(200 + a); }");
        assert!(
            got.iter().any(|n| n.contains("`k as u8 = 200;`")),
            "{got:?}"
        );
        ok("main() { f as u8 = 6; m as u8 = 2;
                     b as bool = (f & m) > 0; a as u8 = 20;
                     c as u8 = a + 200; d as u8 = 30 + a;
                     e as ~i8 = 1 + 1;
                     print(\"{b} {c} {d} {e.or(0)}\"); }");
    }

    #[test]
    fn aliases_are_the_same_type() {
        ok("main() { a as int = 1; b as i64 = 2; c as int = a + b;
            print(\"{c}\"); }");
    }

    #[test]
    fn bit_operations_want_integers() {
        ok("main() { a as int = 6; b as int = 3; c as int = a & b;
            print(\"{c}\"); }");
        fails_with(
            "main() { a as decimal = 1.00d; b as decimal = 2.00d;
             c as decimal = a & b; }",
            "`&` applies only to integers, not to `decimal`",
        );
    }

    #[test]
    fn logic_wants_bool() {
        ok("main() { a as bool = true; b as bool = false;
            c as bool = a && b; print(\"{c}\"); }");
        fails_with(
            "main() { a as int = 1; b as int = 2;
                    c as bool = a && b; }",
            "`&&` applies to `bool`, not to `i64`",
        );
    }
}

impl<'a> Checker<'a> {
    fn block(&mut self, statements: &[Stmt]) {
        self.scopes.push(HashMap::new());
        for s in statements {
            self.statement(s);
        }
        self.scopes.pop();
    }

    fn lookup(&self, name: &str) -> Option<&Binding> {
        let floor = self.floors.last().copied();
        self.scopes
            .iter()
            .enumerate()
            .rev()
            .filter(|(i, _)| {
                floor.map_or(true, |(floor, _)| *i >= floor)
            })
            .find_map(|(_, s)| s.get(name))
            .or_else(|| self.consts.get(name))
    }

    fn taken_here(&self, name: &str) -> bool {
        self.scopes.last().map_or(false, |s| s.contains_key(name))
    }

    fn hidden_outer(&self, name: &str) -> bool {
        let Some((floor, _)) = self.floors.last().copied() else {
            return false;
        };
        self.scopes[..floor]
            .iter()
            .rev()
            .any(|s| s.contains_key(name))
    }

    fn hidden_name(&mut self, name: &str, span: Span) {
        let anonymous =
            self.floors.last().is_some_and(|(_, anonymous)| *anonymous);
        let (who, whose) = if anonymous {
            ("an anonymous function", "anonymous function's")
        } else {
            ("a nested function", "nested function's")
        };
        let help = if anonymous {
            format!(
                "pass the value as an argument: add `{name} as ...` \
                 to the {whose} parameters, or name it in \
                 `capture({name})`"
            )
        } else {
            format!(
                "pass the value as an argument: add `{name} as ...` \
                 to the {whose} parameters"
            )
        };
        self.sink.push(
            Diagnostic::error(
                codes::E3001,
                format!(
                    "{who} cannot use `{name}` from the \
                     enclosing function"
                ),
                span,
            )
            .with_label("this name belongs to the enclosing function")
            .with_help(help),
        );
    }
}

impl<'a> Checker<'a> {
    fn declare(&mut self, l: &LetStmt, declared: Ty) {
        if self.lookup(&l.name).is_some() && !l.is_shadow {
            let here = self.taken_here(&l.name);
            let (says, label) = if here {
                (
                    format!(
                        "name `{}` is already taken in this scope",
                        l.name
                    ),
                    "this name is already in this scope",
                )
            } else {
                (
                    format!("name `{}` shadows an outer one", l.name),
                    "this name hides an outer one",
                )
            };
            self.sink.push(
                Diagnostic::error(codes::E3004, says, l.name_span)
                    .with_label(label)
                    .with_note(
                        "if the shadowing is deliberate, write \
                         `shadow`",
                    ),
            );
        }
        if l.is_shadow && self.lookup(&l.name).is_none() {
            self.sink.push(
                Diagnostic::error(
                    codes::E3005,
                    format!("`shadow` with a free name `{}`", l.name),
                    l.name_span,
                )
                .with_label("there is nothing to shadow")
                .with_note("nothing to shadow — remove `shadow`"),
            );
        }
        let scope =
            self.scopes.last_mut().expect("scope always exists");
        scope.insert(
            l.name.clone(),
            Binding {
                ty: declared,
                is_mut: l.is_mut,
                kind: BindKind::Local,
            },
        );
    }
}

#[cfg(test)]
mod scope_tests {
    use super::tests::{diagnostics, fails_with, ok};

    #[test]
    fn unknown_name_rejected() {
        fails_with("main() { print(\"{zzz}\"); }", "is not declared");
    }

    #[test]
    fn scope_ends_with_the_block() {
        fails_with(
            "helper() { a as int = 1; print(\"{a}\"); } main() {
             print(\"{a}\"); }",
            "is not declared",
        );
    }

    #[test]
    fn repeat_in_one_scope_needs_shadow() {
        fails_with(
            "main() { a as int = 1; a as int = 2; }",
            "is already taken in this scope",
        );
    }

    #[test]
    fn shadowing_an_outer_scope_needs_shadow() {
        fails_with(
            "main() { a as int = 1; if true { a as int = 2; } }",
            "shadows an outer one",
        );
    }

    #[test]
    fn shadow_over_nothing_rejected() {
        fails_with(
            "main() { shadow a as int = 1; }",
            "`shadow` with a free name `a`",
        );
    }

    #[test]
    fn a_float_literal_must_be_written_exactly() {
        fails_with(
            "main() {
                 a as f64 = 170141183460469231731687303715884105727;
                 print(\"{a}\");
             }",
            "the number is not exact in `f64`: 39 significant digits",
        );
        fails_with(
            "main() {
                 b as f32 = 16777217;
                 print(\"{b}\");
             }",
            "the number is not exact in `f32`: 8 significant digits",
        );
    }

    #[test]
    fn a_float_literal_must_fit_the_declared_width() {
        let wide = "1".to_string() + &"0".repeat(300);
        fails_with(
            &format!("main() {{ a as f32 = {wide}.0; print(a); }}"),
            "the number does not fit in `f32`",
        );
        let wider = "1".to_string() + &"0".repeat(400);
        fails_with(
            &format!("main() {{ a as f64 = {wider}.0; print(a); }}"),
            "the number does not fit in `f64`",
        );
    }

    #[test]
    fn float_arithmetic_carries_the_panic_effect() {
        fails_with(
            "sum() as float (io) { return 1.5 + 2.0; }
             main() { print(\"{sum()}\"); }",
            "effect `panic` is not declared",
        );
    }

    #[test]
    fn an_absence_names_the_way_out_and_the_declaration() {
        let said = diagnostics(
            "main() { a as ~int = 1; b as int = a; }",
        );
        let d = said
            .iter()
            .find(|d| d.code == lang_diagnostics::codes::E4006)
            .expect("E4006 сказан");
        assert!(
            d.help.iter().any(|h| h.contains(".or(...)")
                && h.contains(".then { |v| ... }")
                && h.contains(".or_return()")),
            "{:?}",
            d.help
        );
        assert!(
            d.secondary.iter().any(|l| l.text
                == "expected due to this: `int` is `i64`"),
            "{:?}",
            d.secondary
        );
    }

    #[test]
    fn an_argument_has_no_declaration_to_point_at() {
        let said = diagnostics(
            "g(n as int) { } main() { a as ~int = 1; g(a); }",
        );
        let d = said
            .iter()
            .find(|d| d.code == lang_diagnostics::codes::E4006)
            .expect("E4006 сказан");
        assert!(d.help.iter().any(|h| h.contains(".or(...)")));
        assert!(d.secondary.is_empty(), "{:?}", d.secondary);
    }

    #[test]
    fn a_return_points_at_the_function_result() {
        let said = diagnostics(
            "f() as int { a as ~int = 1; return a; } main() { }",
        );
        let d = said
            .iter()
            .find(|d| d.code == lang_diagnostics::codes::E4006)
            .expect("E4006 сказан");
        assert!(
            d.secondary.iter().any(|l| l.text
                == "expected due to this: `int` is `i64`"),
            "{:?}",
            d.secondary
        );
    }

    #[test]
    fn an_undeclared_panic_points_at_questions() {
        let said = diagnostics(
            "split(a as int, b as int) as int (io) {
                 c as int = a / b; return c;
             }
             main() { print(split(7, 2)); }",
        );
        let d = said
            .iter()
            .find(|d| {
                d.code == lang_diagnostics::codes::E6001
                    && d.message.contains("panic")
            })
            .expect("E6001 про panic сказан");
        assert!(
            d.notes.iter().any(|n| n.contains("xs.at(i)")
                && n.contains("a.div(b)")
                && n.contains("within")),
            "{:?}",
            d.notes
        );
    }

    #[test]
    fn a_deliberate_stop_does_not_mention_questions() {
        let said = diagnostics(
            "tell(a as ~int) (io) { a.or_stop(\"lost\"); }
             main() { tell(7); }",
        );
        let d = said
            .iter()
            .find(|d| {
                d.code == lang_diagnostics::codes::E6001
                    && d.message.contains("panic")
            })
            .expect("E6001 про panic сказан");
        assert!(
            !d.notes.iter().any(|n| n.contains("xs.at(i)")),
            "{:?}",
            d.notes
        );
    }

    #[test]
    fn an_undeclared_index_panic_points_at_questions() {
        let said = diagnostics(
            "pick(xs as List<int>, i as int) as int (io) {
                 return xs[i];
             }
             main() { values as List<int> = [1];
                      print(pick(values, 0)); }",
        );
        let d = said
            .iter()
            .find(|d| {
                d.code == lang_diagnostics::codes::E6001
                    && d.message.contains("panic")
            })
            .expect("E6001 про panic сказан");
        assert!(
            d.notes.iter().any(|n| n.contains("xs.at(i)")),
            "{:?}",
            d.notes
        );
    }

    #[test]
    fn a_map_index_panic_points_at_get() {
        let said = diagnostics(
            "look() as int (io) {
                 m as mut Map<string, int> = Map();
                 m.put(\"a\", 1);
                 return m[\"a\"];
             }
             main() { print(look()); }",
        );
        let d = said
            .iter()
            .find(|d| {
                d.code == lang_diagnostics::codes::E6001
                    && d.message.contains("panic")
            })
            .expect("E6001 про panic сказан");
        assert!(
            d.notes.iter().any(|n| n.contains("m.get(k)")),
            "{:?}",
            d.notes
        );
    }

    #[test]
    fn a_borrowed_panic_does_not_offer_a_question_at_the_call() {
        let said = diagnostics(
            "split(a as int, b as int) as int { return a / b; }
             show(a as int, b as int) (io) {
                 print(\"{split(a, b)}\");
             }
             main() { show(7, 2); }",
        );
        let d = said
            .iter()
            .find(|d| {
                d.code == lang_diagnostics::codes::E6001
                    && d.message.contains("panic")
            })
            .expect("E6001 про panic сказан");
        assert!(
            !d.notes.iter().any(|n| n.contains("xs.at(i)")),
            "{:?}",
            d.notes
        );
    }

    #[test]
    fn an_undeclared_allocation_does_not_mention_questions() {
        let said = diagnostics(
            "tell(n as int) (io) { s = \"{n}\"; }
             main() { tell(7); }",
        );
        let d = said
            .iter()
            .find(|d| d.code == lang_diagnostics::codes::E6001)
            .expect("E6001 сказан");
        assert!(
            !d.notes.iter().any(|n| n.contains("xs.at(i)")),
            "{:?}",
            d.notes
        );
    }

    #[test]
    fn there_is_no_unsigned_width_of_a_hundred_and_twenty_eight() {
        fails_with(
            "main() {
                 a as u128 = 1;
                 print(\"{a}\");
             }",
            "unknown type `u128`",
        );
    }

    #[test]
    fn loop_step_and_match_bindings_refuse_silent_shadowing() {
        for (what, code) in [
            (
                "for",
                "main() { x as int = 9; for x in 0..2 { print(x); } }",
            ),
            (
                "step",
                "half(n as int) as ~int (requires(n % 2 == 0)) {
                 return n / 2; }
                 main() {
                     x as int = 9;
                     half(4).then { |x| x + 1 }~;
                     print(x);
                 }",
            ),
            (
                "match",
                "enum E { A(x as int), B }
                 main() {
                     x as int = 9;
                     e as E = E::A { x = 1 };
                     v as int = match e { E::A(x) => x, E::B => 0 };
                     print(v);
                 }",
            ),
            (
                "search",
                "main() {
                     x as int = 9;
                     xs as List<int> = [1, 2, 3];
                     found as bool = xs.any[x](x > 1);
                     print(\"{x} {found}\");
                 }",
            ),
        ] {
            let said = diagnostics(code);
            assert!(
                said.iter().any(|d| d.code == lang_diagnostics::codes::E3004),
                "{what}: {said:?}"
            );
        }
        ok("main() {
                for x in 0..2 { print(x); }
                for x in 0..2 { print(x); }
            }");
    }
}

impl<'a> Checker<'a> {
    fn if_stmt(&mut self, i: &IfStmt) {
        self.condition(&i.cond);
        self.branch(&i.then_block.statements);
        if let Some(b) = &i.else_block {
            self.branch(&b.statements);
        }
    }

    fn condition(&mut self, cond: &Expr) {
        let Some(t) = self.expr(cond, None) else {
            return;
        };
        if t == Ty::Bool {
            return;
        }
        self.sink.push(
            Diagnostic::error(
                codes::E4020,
                format!(
                    "the condition must be `bool`, but this is `{}`",
                    t.name()
                ),
                cond.span,
            )
            .with_note(match t {
                Ty::Int(_) | Ty::Float(_) | Ty::Decimal => {
                    "the language has no truthiness: write `!= 0`"
                }
                Ty::Str => {
                    "the language has no truthiness: compare \
                    the length"
                }
                Ty::Optional(_) => {
                    "ask the optional with a step: `name.then \
                    { |_v| true }.or(false)`; in a header, put the \
                    whole question in parentheses"
                }
                _ => {
                    "the language has no truthiness: write the \
                    comparison"
                }
            }),
        );
    }
}

#[cfg(test)]
mod branch_tests {
    use super::tests::{diagnostics, fails_with, ok};

    #[test]
    fn an_optional_in_a_condition_points_at_the_step() {
        let said = diagnostics(
            "main() { s_from as List<string> = []; s as ~string =
             s_from.first();
                      if s { print(\"да\"); } }",
        );
        let d = said
            .iter()
            .find(|d| d.code == lang_diagnostics::codes::E4020)
            .expect("E4020 сказан");
        assert!(
            d.notes.iter().any(|n| n.contains(".then")
                && n.contains(".or(false)")
                && n.contains("parentheses")),
            "{:?}",
            d.notes
        );
    }

    #[test]
    fn condition_must_be_bool() {
        ok("main() { a as int = 1; if a != 0 { print(\"да\"); } }");
        fails_with(
            "main() { a as int = 1; if a { print(\"да\"); } }",
            "the condition must be `bool`",
        );
        fails_with(
            "main() { a as string = \"x\"; while a {
                    print(\"да\"); } }",
            "the condition must be `bool`",
        );
    }

    #[test]
    fn branch_is_its_own_scope() {
        fails_with(
            "main() { r as bool = true; if r { a as int = 1;
             } print(\"{a}\"); }",
            "is not declared",
        );
    }
}

impl<'a> Checker<'a> {
    fn end_of_value(&mut self, e: &Expr) {
        let ty = self.expr(e, None);
        if ty == Some(Ty::Unit) {
            let mut said = Diagnostic::error(
                codes::E7009,
                "`~` throws away nothing: the statement gives no \
                 answer",
                e.span,
            );
            if let ExprKind::MethodCall { name, .. } = &e.kind {
                if matches!(name.as_str(), "push" | "put") {
                    said = said.with_help(format!(
                        "to undo the `{name}` on an absence, write \
                         `{name}~(...)`"
                    ));
                }
            }
            self.sink.push(said.with_note("remove the `~`"));
            return;
        }
        let Some((name, name_span, path)) = lang_tree::as_place(e) else {
            return;
        };
        let Some(ty) = ty else {
            return;
        };
        if !matches!(ty, Ty::Optional(_)) {
            if !path.is_empty() {
                self.sink.push(
                    Diagnostic::error(
                        codes::E4039,
                        format!(
                            "`{}` has no absence: this part cannot be \
                             ended",
                            ty.name()
                        ),
                        e.span,
                    )
                    .with_label("only a `~T` place can stay empty")
                    .with_note(format!(
                        "to end the whole value, write `{name}~;`"
                    )),
                );
            }
            return;
        }
        if path.is_empty() {
            let open = self.lookup(&name).is_some_and(|b| {
                b.is_mut || matches!(b.ty, Ty::MutRef(_))
            });
            if !open {
                return;
            }
        }
        self.notes.resets.insert((e.span.file, e.span.start, e.span.end));
        let write = AssignStmt {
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
        };
        self.assignment(&write);
    }

    fn deref_assignment(&mut self, a: &AssignStmt, ptr: &Expr) {
        let Some(ptr_ty) = self.expr(ptr, None) else {
            self.expr(&a.value, None);
            return;
        };
        let declared = match ptr_ty {
            Ty::MutPtr(inner) => *inner,
            Ty::Ptr(inner) => {
                self.sink.push(
                    Diagnostic::error(
                        codes::E5005,
                        format!(
                            "cannot write through read-only pointer \
                             `*{}`",
                            inner.name()
                        ),
                        a.name_span,
                    )
                    .with_note(format!(
                        "use `*mut {}` and `&mut` to write through \
                         a pointer",
                        inner.name()
                    )),
                );
                self.expr(&a.value, None);
                return;
            }
            other => {
                self.sink.error(
                    codes::E4017,
                    format!(
                        "`*` applies to a pointer, not to `{}`",
                        other.name()
                    ),
                    a.name_span,
                );
                self.expr(&a.value, None);
                return;
            }
        };
        let view = matches!(declared, Ty::Span(_) | Ty::MutSpan(_));
        if view && matches!(a.path.first(), Some(Step::Index(_))) {
            self.sink.push(
                Diagnostic::error(
                    codes::E4025,
                    format!(
                        "indexing takes from a list or a map, but \
                         this is `{}`",
                        declared.name()
                    ),
                    a.name_span,
                )
                .with_note(
                    "a view is written with `.set(i, v)` and read \
                     with `.get(i)`",
                ),
            );
            return;
        }
        let root_ty = declared.clone();
        let Some(target) = self.walk_path(
            declared,
            &a.path,
            a.name_span,
            root_ty,
            &a.ends,
        ) else {
            self.expr(&a.value, None);
            return;
        };
        if let Some(op) = a.op {
            self.compound_value(a, op, &target);
        } else if let Some(actual) = self.expr(&a.value, Some(&target)) {
            if !self.takes(&actual, &target, a.value.span) {
                self.sink.push(
                    Diagnostic::error(
                        codes::E4001,
                        format!(
                            "place has type `{}`, but `{}` is \
                             assigned",
                            target.name(),
                            actual.name()
                        ),
                        a.value.span,
                    )
                    .with_note(
                        "the language has no implicit conversions",
                    ),
                );
            }
            self.escapes_arena(&actual, "*", a.value.span);
        }
        for step in &a.path {
            if let Step::Index(_) = step {
                self.notes
                    .sites
                    .note(a.name_span, Reason::IndexOutOfBounds);
            }
        }
    }

    fn compound_value(
        &mut self,
        a: &AssignStmt,
        op: BinOp,
        target: &Ty,
    ) {
        let Some(actual) = self.expr(&a.value, Some(target)) else {
            return;
        };
        let at = compound_span(a);
        let Some(result) = self.binary_typed(
            op,
            Some(target.clone()),
            Some(actual.clone()),
            at,
            None,
        ) else {
            return;
        };
        self.typed.insert((at.file, at.start, at.end), result.clone());
        for reason in arithmetic_reasons(op, Some(target)) {
            self.notes.sites.note(at, *reason);
        }
        if arithmetic(op)
            && matches!(target, Ty::Int(_) | Ty::Decimal | Ty::Float(_))
        {
            self.panics.push(at);
        }
        if !self.takes(&result, target, at) {
            self.sink.push(
                Diagnostic::error(
                    codes::E4001,
                    format!(
                        "`{}` gives `{}`, but the place is `{}`",
                        op.name(),
                        result.name(),
                        target.name()
                    ),
                    at,
                )
                .with_note("the language has no implicit conversions"),
            );
        }
    }

    fn assignment(&mut self, a: &AssignStmt) {
        if let Some(ptr) = &a.deref {
            self.deref_assignment(a, ptr);
            return;
        }
        if !self.undoable.is_empty() {
            let mut place = a.name.clone();
            for step in &a.path {
                match step {
                    Step::Field(f, _) => {
                        place.push('.');
                        place.push_str(f);
                    }
                    Step::Index(_) => break,
                }
            }
            self.changed_after_undoable(&place, a.name_span);
        }
        if a.name == "state" && a.path.is_empty() {
            self.sink.push(
                Diagnostic::error(
                    codes::E3010,
                    "`state` cannot be assigned whole",
                    a.name_span,
                )
                .with_label(
                    "this is the called object, not a variable",
                )
                .with_note("write to fields: `state.field = ...`"),
            );
            return;
        }
        let Some(binding) = self.lookup(&a.name) else {
            if self.hidden_outer(&a.name) {
                self.hidden_name(&a.name, a.name_span);
            } else {
                self.undeclared(&a.name, a.name_span);
            }
            return;
        };
        let (declared, is_mut, kind) =
            (binding.ty.clone(), binding.is_mut, binding.kind);
        let root_ty = declared.clone();
        if let Ty::Ref(_) = declared {
            self.sink.push(
                Diagnostic::error(
                    codes::E5005,
                    format!(
                        "`{}` cannot be written: a `Ref` only reads",
                        a.name
                    ),
                    a.name_span,
                )
                .with_note(
                    "to change through it, make a `MutRef<T>` with \
                     `.mut_ref()`",
                ),
            );
            self.expr(&a.value, None);
            return;
        }
        let is_mut = is_mut || matches!(declared, Ty::MutRef(_));
        let declared = declared.behind().clone();
        if kind == BindKind::Refused {
            self.expr(&a.value, None);
            return;
        }
        if let (Ty::Cell(cell) | Ty::Addr(cell), false) =
            (&declared, a.path.is_empty())
        {
            self.sink.push(
                Diagnostic::error(
                    codes::E5007,
                    format!("`{cell}` is changed by its cell"),
                    a.name_span,
                )
                .with_note("from outside send a message: \
                            `c.post().handler()`"),
            );
            return;
        }
        if a.path.is_empty() && holds_cell(&declared) {
            self.sink.push(
                Diagnostic::error(
                    codes::E5005,
                    format!(
                        "cell owner `{}` cannot be reassigned",
                        a.name
                    ),
                    a.name_span,
                )
                .with_note(
                    "move it into a new local declaration instead",
                ),
            );
            self.expr(&a.value, None);
            return;
        }
        if a.path.is_empty() && holds_ptr(&declared) {
            self.sink.push(
                Diagnostic::error(
                    codes::E5005,
                    format!(
                        "pointer `{}` cannot be reassigned in this \
                         version",
                        a.name
                    ),
                    a.name_span,
                )
                .with_note(
                    "write through `*p = ...` or declare a new \
                     pointer",
                ),
            );
            self.expr(&a.value, None);
            return;
        }
        let view = matches!(declared, Ty::Span(_) | Ty::MutSpan(_));
        if view && matches!(a.path.first(), Some(Step::Index(_))) {
            self.sink.push(
                Diagnostic::error(
                    codes::E4025,
                    format!(
                        "indexing takes from a list or a map, but \
                         this is `{}`",
                        declared.name()
                    ),
                    a.name_span,
                )
                .with_note(
                    "a view is written with `.set(i, v)` and read \
                     with `.get(i)`",
                ),
            );
            return;
        }
        if !is_mut {
            let (why, note) = match kind {
                BindKind::Const => (
                    "a constant does not change",
                    "copy it into a mutable local",
                ),
                BindKind::LoopVar => (
                    "a loop variable is immutable",
                    "the walk is defined by its source: keep the \
                     running value in a mutable local",
                ),
                BindKind::StepParam => (
                    "a step parameter is a value",
                    "keep the running value in a mutable local",
                ),
                BindKind::Receiver => (
                    "the method is not marked `mut`",
                    "if it must change, write `mut` at the end of its \
                     signature",
                ),
                BindKind::Other | BindKind::Refused => (
                    "the binding is not mutable",
                    "copy it into a mutable local",
                ),
                BindKind::Local | BindKind::Param => (
                    "declared without `mut`",
                    "if it must change, write `as mut`",
                ),
                BindKind::Function => (
                    "a nested function does not change",
                    "drop the assignment",
                ),
                BindKind::Capture => (
                    "a captured name is read-only",
                    "capture a copy and change the outer value \
                     instead",
                ),
            };
            self.sink.push(
                Diagnostic::error(
                    codes::E5005,
                    format!("`{}` cannot be written: {why}", a.name),
                    a.name_span,
                )
                .with_note(note),
            );
        }
        let Some(target) = self.walk_path(
            declared,
            &a.path,
            a.name_span,
            root_ty,
            &a.ends,
        ) else {
            return;
        };
        if let Some(op) = a.op {
            self.compound_value(a, op, &target);
        } else if let Some(actual) = self.expr(&a.value, Some(&target)) {
            if !self.takes(&actual, &target, a.value.span) {
                self.sink.push(
                    Diagnostic::error(
                        codes::E4001,
                        format!(
                            "`{}` is declared as `{}`, but `{}` is \
                                 assigned",
                            a.name,
                            target.name(),
                            actual.name()
                        ),
                        a.value.span,
                    )
                    .with_note(
                        "the language has no implicit \
                        conversions",
                    ),
                );
            }
            self.escapes_arena(&actual, &a.name, a.value.span);
        }
        for step in &a.path {
            if let Step::Index(_) = step {
                self.notes
                    .sites
                    .note(a.name_span, Reason::IndexOutOfBounds);
            }
        }
    }

    fn while_stmt(&mut self, w: &WhileStmt) {
        self.condition(&w.cond);
        self.loops += 1;
        self.branch(&w.body.statements);
        self.loops -= 1;
    }

    fn for_stmt(&mut self, f: &ForStmt) {
        let source = self.expr(&f.source, None);
        if !matches!(source, Some(Ty::Range(_)) | None) {
            self.notes.sites.note(
                f.name_span.to(f.source.span),
                Reason::CollectionModifiedDuringIteration,
            );
        }
        let item = match source {
            Some(Ty::Range(w)) => Some(Ty::Int(w)),
            Some(Ty::List(t)) => Some(*t),
            Some(source @ (Ty::Ref(_) | Ty::MutRef(_)))
                if matches!(source.behind(), Ty::List(_)) =>
            {
                let Ty::List(t) = source.behind().clone() else {
                    unreachable!("checked just above")
                };
                Some(self.through(&source, *t))
            }
            Some(source @ (Ty::Ref(_) | Ty::MutRef(_)))
                if matches!(source.behind(), Ty::Map(_, _)) =>
            {
                let Ty::Map(key, _) = source.behind().clone() else {
                    unreachable!("checked just above")
                };
                Some(self.through(&Ty::Ref(key.clone()), *key))
            }
            Some(other) => {
                let note = if matches!(other, Ty::Map(_, _)) {
                    "a map is walked through a reference: \
                     `view as Ref<...> = m.ref(); for key in view`"
                } else {
                    "a range is written `a..b`, or `a..` up to \
                     the edge of the type"
                };
                self.sink.push(
                    Diagnostic::error(
                        codes::E4021,
                        format!(
                            "a range or a list can be walked, but \
                                 this is `{}`",
                            other.name()
                        ),
                        f.source.span,
                    )
                    .with_note(note),
                );
                None
            }
            None => None,
        };
        if self.lookup(&f.name).is_some() {
            self.sink.push(
                Diagnostic::error(
                    codes::E3004,
                    format!("name `{}` shadows an outer one", f.name),
                    f.name_span,
                )
                .with_label("this name hides an outer one")
                .with_note(
                    "choose another name: a loop variable cannot use \
                     `shadow`",
                ),
            );
        }
        self.scopes.push(HashMap::new());
        if let Some(ty) = item {
            let at = f.name_span;
            let key = (at.file, at.start, at.end);
            self.typed.insert(key, ty.clone());
            self.scopes.last_mut().expect("scope exists").insert(
                f.name.clone(),
                Binding {
                    ty,
                    is_mut: false,
                    kind: BindKind::LoopVar,
                },
            );
        } else {
            self.scopes.last_mut().expect("scope exists").insert(
                f.name.clone(),
                Binding {
                    ty: Ty::Unit,
                    is_mut: false,
                    kind: BindKind::Refused,
                },
            );
        }
        self.loops += 1;
        self.block(&f.body.statements);
        self.loops -= 1;
        self.scopes.pop();
    }

    fn range_value(
        &mut self,
        start: &Expr,
        end: Option<&Expr>,
        expected: Option<&Ty>,
        span: Span,
    ) -> Option<Ty> {
        let want = match expected {
            Some(Ty::Range(w)) => Some(Ty::Int(*w)),
            _ => None,
        };
        let literal = |e: &Expr| matches!(e.kind, ExprKind::Int(_));
        let (a, b) = match end {
            None => (self.expr(start, want.as_ref())?, None),
            Some(end) if literal(start) && !literal(end) => {
                let b = self.expr(end, want.as_ref())?;
                (self.expr(start, Some(&b))?, Some(b))
            }
            Some(end) => {
                let a = self.expr(start, want.as_ref())?;
                let b = self.expr(end, Some(&a))?;
                (a, Some(b))
            }
        };
        let Ty::Int(wa) = a else {
            let other = b.as_ref().unwrap_or(&a);
            self.range_refused(&a, other, span);
            None?
        };
        if let Some(b) = b.filter(|b| *b != Ty::Int(wa)) {
            self.range_refused(&a, &b, span);
        }
        Some(Ty::Range(wa))
    }

    fn range_refused(
        &mut self,
        a: &Ty,
        b: &Ty,
        span: Span,
    ) {
        let both_int = matches!((a, b), (Ty::Int(_), Ty::Int(_)));
        let said = if both_int {
            format!(
                "range bounds of different types: `{}` and `{}`",
                a.name(),
                b.name()
            )
        } else {
            format!(
                "range bounds must be integers, but these are `{}` \
                     and `{}`",
                a.name(),
                b.name()
            )
        };
        let mut d = Diagnostic::error(codes::E4022, said, span);
        if both_int {
            d = d.with_note(
                "the language has no implicit conversions",
            );
        }
        self.sink.push(d);
    }
}

#[cfg(test)]
mod loop_tests {
    use super::tests::{errors, fails_with, ok};

    #[test]
    fn jumps_need_a_loop_around() {
        ok("main() { for i in 0..3 { break; } }");
        fails_with(
            "main() { break; }",
            "`break` and `continue` exist only inside a loop",
        );
        fails_with(
            "main() { r as bool = true; if r { continue; } }",
            "`break` and `continue` exist only inside a loop",
        );
    }

    #[test]
    fn range_bounds_are_one_type() {
        ok("main() { for i in 0..3 { print(\"{i}\"); } }");
        fails_with(
            "main() { a as i32 = 0; b as i64 = 3;
             for i in a..b { } }",
            "range bounds of different types",
        );
        fails_with(
            "main() { for i in 3 { } }",
            "a range or a list can be walked, but this is `i64`",
        );
    }

    #[test]
    fn a_range_is_a_value_with_a_written_type() {
        ok("walk(r as Range<int>) { for i in r { print(\"{i}\"); } }
            window(a as int, n as int) as Range<int> {
                return a..a + n;
            }
            main() { r as Range<int> = 1..8; walk(r);
                     walk(window(2, 3)); }");
        fails_with(
            "main() { r as Range<bool> = 1..8; }",
            "unknown type `Range<bool>`",
        );
    }

    #[test]
    fn a_literal_bound_takes_the_other_width() {
        ok("main() { n as u8 = 9;
                     for i in 0..n { x as u8 = i;
                         print(\"{x}\"); } }");
        ok("main() { low as u8 = 250;
                     for b in low.. { x as u8 = b;
                         print(\"{x}\"); } }");
    }

    #[test]
    fn a_refused_range_is_named_once() {
        let e = errors(
            "main() { a as i32 = 0; b as i64 = 3;
                      for i in a..b { print(\"{i}\"); } }",
        );
        assert_eq!(e.len(), 1, "{e:?}");
    }

    #[test]
    fn range_bounds_must_be_integers() {
        fails_with(
            "main() { for i in true..3 { } }",
            "range bounds must be integers",
        );
    }

    #[test]
    fn loop_variable_keeps_the_width_of_the_bounds() {
        fails_with(
            "main() { a as u8 = 0; b as u8 = 3; c as i64 = 1;
             for i in a..b { d as i64 = i + c; } }",
            "operands of different types",
        );
    }

    #[test]
    fn writing_needs_mut() {
        ok("main() { a as mut int = 1; a = 2; print(\"{a}\"); }");
        fails_with(
            "main() { a as int = 1; a = 2; }",
            "`a` cannot be written: declared without `mut`",
        );
        fails_with(
            "main() { for i in 0..3 { i = 1; } }",
            "`i` cannot be written: a loop variable is immutable",
        );
        fails_with(
            "const N as int = 1; main() { N = 2; }",
            "`N` cannot be written: a constant does not change",
        );
        fails_with(
            "main() { x as ~int = 7;
                      x.then { |v| v = 2; v }~; }",
            "`v` cannot be written: a step parameter is a value",
        );
    }

    #[test]
    fn a_receiver_cannot_be_replaced_whole() {
        fails_with(
            "entity Box { n as int = 1;
                          reset() mut { state = Box { n = 9 }; } }
             main() { b as mut Box = Box {}; b.reset(); }",
            "`state` cannot be assigned whole",
        );
        ok("entity Box { n as mut int = 1;
                         bump() mut { state.n = 9; } }
            main() { b as mut Box = Box {}; b.bump();
                     print(\"{b.n}\"); }");
    }

    #[test]
    fn assignment_keeps_the_type() {
        fails_with(
            "main() { a as mut int = 1; a = \"x\"; }",
            "`a` is declared as `i64`, but `string` is assigned",
        );
        fails_with("main() { a = 1; }", "is not declared");
    }
}

pub struct Signature {
    params: Vec<Ty>,
    result: Option<Ty>,
    generics: Vec<String>,
    bounds: HashMap<String, Caps>,
    refused: bool,
    requires: Vec<(u32, u32, u32)>,
    spec: ContractSpec,
    scope: Vec<(String, EffectParamId)>,
}

fn signature(
    f: &Function,
    sink: &mut Sink,
    enums: &HashMap<String, Vec<String>>,
    types: &HashMap<String, TypeInfo>,
    resolution: &Resolution,
) -> Option<Signature> {
    if f.name == "main"
        && (!f.params.is_empty()
            || !f.generics.is_empty()
            || f.result.is_some()
            || f.effects.is_some())
    {
        sink.push(
            Diagnostic::error(
                codes::E3008,
                "`main` has one signature: `main() { ... }`",
                f.name_span,
            )
            .with_label("this entry point has a different signature")
            .with_note("no parameters, no `<T>`, no result, no list"),
        );
        return None;
    }
    let generics: Vec<String> = type_names(&f.generics);
    let scope = effect_scope(&f.generics, f.name_span);
    let mut params = Vec::new();
    for p in &f.params {
        match resolve_in(&p.ty, enums, types, &generics, &scope) {
            Some(t) => params.push(t),
            None => {
                sink.error(
                    codes::E4002,
                    format!("unknown type `{}`", p.ty),
                    p.ty.span,
                );
                return None;
            }
        }
    }
    let result = match &f.result {
        None => None,
        Some(name) => {
            match resolve_in(name, enums, types, &generics, &scope) {
                Some(t) => Some(t),
                None => {
                    sink.error(
                        codes::E4002,
                        format!("unknown type `{name}`"),
                        name.span,
                    );
                    return None;
                }
            }
        }
    };
    let _ = resolution;
    Some(Signature {
        params,
        result,
        generics,
        bounds: capabilities::caps_of(&f.generics),
        refused: false,
        spec: ContractSpec::from_effects(f.effects.as_deref(), &scope),
        scope,
        requires: f
            .requires
            .iter()
            .map(|c| (c.span.file, c.span.start, c.span.end))
            .collect(),
    })
}

fn refuse_reserved_names(
    program: &Program,
    resolution: &Resolution,
    sink: &mut Sink,
) {
    use lang_tree::BindingKind;
    let mut refuse = |name: &str, what: &str, at: Span| {
        let name = name.rsplit("::").next().unwrap_or(name);
        if name != "state" && name != "State" {
            return;
        }
        let says = if name == "state" {
            format!("`state` is the receiver of a method; a {what} \
                     cannot take its name")
        } else {
            format!("`State` is the type a declaration stands in; a \
                     {what} cannot take its name")
        };
        sink.push(
            Diagnostic::error(codes::E3006, says, at)
                .with_label("this name is reserved")
                .with_note("choose another name"),
        );
    };
    for f in &program.functions {
        refuse(&f.name, "function", f.name_span);
    }
    for e in &program.enums {
        refuse(&e.name, "type", e.name_span);
    }
    for d in &program.types {
        refuse(&d.name, "type", d.name_span);
        for f in &d.fields {
            refuse(&f.name, "field", f.name_span);
        }
        for m in &d.methods {
            refuse(&m.name, "method", m.name_span);
        }
    }
    for b in &resolution.bindings {
        let what = match b.kind {
            BindingKind::Local => "variable",
            BindingKind::Iteration => "loop variable",
            BindingKind::PatternBinding => "pattern name",
            BindingKind::Arena => "arena name",
            BindingKind::BlockParam => "block parameter",
            BindingKind::Function => "nested function",
            BindingKind::Capture => "captured name",
            BindingKind::Parameter
            | BindingKind::Receiver
            | BindingKind::Constant => continue,
        };
        refuse(&b.name, what, b.span);
    }
}

fn kinds_share_no_name(program: &Program, sink: &mut Sink) -> bool {
    let mut all: Vec<(&str, &str, Span)> = Vec::new();
    for f in &program.functions {
        let bare = f.name.rsplit("::").next().unwrap_or(&f.name);
        all.push((bare, "a function", f.name_span));
    }
    for d in &program.types {
        all.push((&d.name, "a type", d.name_span));
    }
    for e in &program.enums {
        all.push((&e.name, "an enum", e.name_span));
    }
    for c in &program.consts {
        all.push((&c.name, "a constant", c.name_span));
    }
    all.sort_by_key(|(_, _, at)| (at.file, at.start));
    let mut first: HashMap<(u32, &str), &str> = HashMap::new();
    let mut kept = true;
    for (name, kind, at) in all {
        let bare = name.rsplit("::").next().unwrap_or(name);
        let key = (at.file, bare);
        let Some(was) = first.get(&key).copied() else {
            first.insert(key, kind);
            continue;
        };
        let typed = |k: &str| k == "a type" || k == "an enum";
        let same = was == kind || (typed(was) && typed(kind));
        if same {
            continue;
        }
        sink.push(
            Diagnostic::error(
                codes::E3002,
                format!("`{name}` is already declared as {was}"),
                at,
            )
            .with_label(format!("this is {kind}"))
            .with_note(
                "a type, an enum or a constant shares its name with \
                 nothing else in the file",
            ),
        );
        kept = false;
    }
    kept
}

fn collect_enums(
    program: &Program,
    sink: &mut Sink,
) -> HashMap<String, Vec<String>> {
    let mut out: HashMap<String, Vec<String>> = HashMap::new();
    let mut names = BTreeSet::new();
    for e in &program.enums {
        if !names.insert((e.name_span.file, &e.name)) {
            sink.error(
                codes::E3002,
                format!("enum `{}` is already declared", e.name),
                e.name_span,
            );
            continue;
        }
        let mut variants = Vec::new();
        let mut seen = std::collections::HashSet::new();
        for v in &e.variants {
            if !seen.insert(v.name.as_str()) {
                sink.error(
                    codes::E3003,
                    format!("variant `{}` is repeated", v.name),
                    v.name_span,
                );
                continue;
            }
            variants.push(v.name.clone());
        }
        out.insert(e.name.clone(), variants);
    }
    out
}

impl<'a> Checker<'a> {
    fn bind_params(&mut self, params: &[Param]) {
        let mut seen: Vec<&str> = Vec::new();
        for p in params {
            if p.name == "state" || p.name == "State" {
                self.sink.push(
                    Diagnostic::error(
                        codes::E3006,
                        format!(
                            "`{}` is reserved: an argument cannot \
                             take its name",
                            p.name
                        ),
                        p.name_span,
                    )
                    .with_label("this name is reserved")
                    .with_note("give this argument another name"),
                );
                continue;
            }
            if seen.contains(&p.name.as_str()) {
                self.sink.push(
                    Diagnostic::error(
                        codes::E3003,
                        format!(
                            "argument `{}` is named twice",
                            p.name
                        ),
                        p.name_span,
                    )
                    .with_label("this argument is declared twice")
                    .with_note(
                        "inside a body one name must stand for one \
                         value",
                    ),
                );
                continue;
            }
            seen.push(&p.name);
            let Some(ty) = resolve_in(
                &p.ty,
                self.enums,
                self.types,
                &self.generics,
                &self.effect_scope,
            ) else {
                self.sink.error(
                    codes::E4002,
                    format!("unknown type `{}`", p.ty),
                    p.ty.span,
                );
                continue;
            };
            pointer_mut_refused(
                p.is_mut,
                &ty,
                &p.name,
                p.name_span,
                self.sink,
            );
            self.scopes.last_mut().expect("scope exists").insert(
                p.name.clone(),
                Binding {
                    ty,
                    is_mut: p.is_mut,
                    kind: BindKind::Param,
                },
            );
        }
    }

    fn function(&mut self, f: &Function) {
        self.generics =
            type_names(&f.generics);
        self.caps = capabilities::caps_of(&f.generics);
        self.effect_scope = effect_scope(&f.generics, f.name_span);
        self.scopes.push(HashMap::new());
        self.bind_params(&f.params);
        for c in &f.requires {
            self.entry_condition(c);
        }
        self.top_undos = f
            .body
            .statements
            .iter()
            .filter_map(|s| match s {
                Stmt::Undo(b) => {
                    let at = b.span;
                    Some((at.file, at.start, at.end))
                }
                _ => None,
            })
            .collect();
        self.block(&f.body.statements);
        self.top_undos.clear();
        self.undoable.clear();
        self.scopes.pop();

        if self.result.is_some() && !always_returns(&f.body.statements)
        {
            self.sink.push(
                Diagnostic::error(
                    codes::E4028,
                    format!(
                        "function `{}` does not return a value on \
                             every path",
                        f.name
                    ),
                    f.name_span,
                )
                .with_note(missing_return_note(&f.body.statements)),
            );
        }
    }

    fn nested_function(&mut self, f: &Function) {
        let module = self.functions.contains_key(f.name.as_str())
            || self.builtins.contains_key(f.name.as_str());
        if module || self.lookup(&f.name).is_some() {
            let here = self.taken_here(&f.name);
            let says = if here {
                format!(
                    "name `{}` is already taken in this scope",
                    f.name
                )
            } else if module {
                format!("name `{}` is already taken in this \
                         module", f.name)
            } else {
                format!("name `{}` shadows an outer one", f.name)
            };
            self.sink.push(
                Diagnostic::error(codes::E3004, says, f.name_span)
                    .with_label("this name is already in scope")
                    .with_note(
                        "a nested function cannot use `shadow`; \
                         choose another name",
                    ),
            );
        }
        let mut params = Vec::new();
        let mut typed = true;
        for p in &f.params {
            match resolve_in(
                &p.ty,
                self.enums,
                self.types,
                &self.generics,
                &self.effect_scope,
            ) {
                Some(ty) => params.push(ty),
                None => typed = false,
            }
        }
        let result = match &f.result {
            None => Some(None),
            Some(written) => {
                match resolve_in(
                    written,
                    self.enums,
                    self.types,
                    &self.generics,
                    &self.effect_scope,
                ) {
                    Some(ty) => Some(Some(ty)),
                    None => {
                        typed = false;
                        None
                    }
                }
            }
        };
        let Some(result) = result else {
            self.sink.error(
                codes::E4002,
                format!(
                    "unknown type `{}`",
                    f.result
                        .as_ref()
                        .map(ToString::to_string)
                        .unwrap_or_default()
                ),
                f.result.as_ref().map_or(f.name_span, |t| t.span),
            );
            self.bind_params(&f.params);
            self.body_of_nested(f, false, &[], &[]);
            return;
        };
        if typed {
            let mut spec = ContractSpec::from_effects(
                f.effects.as_deref(),
                &self.effect_scope,
            );
            spec.no_capture = true;
            let ty = Ty::Fn(FnType::new(
                params.clone(),
                result.clone().map(Box::new),
                spec,
            ));
            self.scopes.last_mut().expect("scope exists").insert(
                f.name.clone(),
                Binding {
                    ty,
                    is_mut: false,
                    kind: BindKind::Function,
                },
            );
            let key =
                (f.name_span.file, f.name_span.start, f.name_span.end);
            self.notes.nested.insert(key, (params, result.clone()));
        }
        self.body_of_nested(f, false, &[], &[]);
        if result.is_some() && !always_returns(&f.body.statements) {
            self.sink.push(
                Diagnostic::error(
                    codes::E4028,
                    format!(
                        "nested function `{}` does not return a value \
                         on every path",
                        f.name
                    ),
                    f.name_span,
                )
                .with_note(missing_return_note(&f.body.statements)),
            );
        }
    }

    fn anonymous_function(
        &mut self,
        f: &Anonymous,
        at: Span,
    ) -> Option<Ty> {
        let lifted = f.lifted();
        let mut params = Vec::new();
        let mut typed = true;
        for p in &lifted.params {
            match resolve_in(
                &p.ty,
                self.enums,
                self.types,
                &self.generics,
                &self.effect_scope,
            ) {
                Some(ty) => params.push(ty),
                None => {
                    self.sink.error(
                        codes::E4002,
                        format!("unknown type `{}`", p.ty),
                        p.ty.span,
                    );
                    typed = false;
                }
            }
        }
        let result = match &lifted.result {
            None => Some(None),
            Some(written) => match resolve_in(
                written,
                self.enums,
                self.types,
                &self.generics,
                &self.effect_scope,
            ) {
                Some(ty) => Some(Some(ty)),
                None => {
                    self.sink.error(
                        codes::E4002,
                        format!("unknown type `{written}`"),
                        written.span,
                    );
                    typed = false;
                    None
                }
            },
        };
        let mut captures: Vec<(String, Ty)> = Vec::new();
        let mut refused: Vec<String> = Vec::new();
        for c in &f.captures {
            let Some(binding) = self.lookup(&c.name).cloned() else {
                if self.hidden_outer(&c.name) {
                    self.hidden_name(&c.name, c.name_span);
                } else {
                    self.undeclared(&c.name, c.name_span);
                }
                typed = false;
                refused.push(c.name.clone());
                continue;
            };
            let source = binding.ty;
            if carried(&source, &self.tables()) == Carries::View {
                self.sink.push(
                    Diagnostic::error(
                        codes::E5018,
                        format!(
                            "`{}` is a view: a closure captures values, \
                             not places",
                            source.name()
                        ),
                        c.span,
                    )
                    .with_note(
                        "a view does not outlive the place it looks at; \
                         capture the value itself",
                    ),
                );
                typed = false;
                refused.push(c.name.clone());
                continue;
            }
            if holds_cell(&source) {
                self.sink.push(
                    Diagnostic::error(
                        codes::E5018,
                        format!(
                            "cell owner `{}` cannot be captured: it \
                             lives and closes with its block",
                            source.name()
                        ),
                        c.span,
                    )
                    .with_note(
                        "capture `&c` as `Addr<...>` instead: the \
                         address outlives the block",
                    ),
                );
                typed = false;
                refused.push(c.name.clone());
                continue;
            }
            let ty = if c.copy {
                let Some(copied) = self.capture_copy(c, &source) else {
                    typed = false;
                    refused.push(c.name.clone());
                    continue;
                };
                if self.has_own_copy(&source) {
                    self.notes
                        .sites
                        .note(c.span, Reason::StackLimitExceeded);
                }
                copied
            } else {
                source.clone()
            };
            let key = (c.name_span.file, c.name_span.start, c.name_span.end);
            self.typed.insert(key, source);
            if c.copy {
                let key = (c.span.file, c.span.start, c.span.end);
                self.typed.insert(key, ty.clone());
            }
            captures.push((c.name.clone(), ty));
        }
        for p in &lifted.params {
            if captures.iter().any(|(name, _)| name == &p.name) {
                self.sink.push(
                    Diagnostic::error(
                        codes::E3004,
                        format!(
                            "argument `{}` is named like a captured \
                             name",
                            p.name
                        ),
                        p.name_span,
                    )
                    .with_note(
                        "a captured name is a local of the closure; \
                         give the argument another name",
                    ),
                );
                typed = false;
            }
        }
        let Some(result) = result else {
            self.body_of_nested(&lifted, true, &captures, &refused);
            return None;
        };
        self.notes.nested.insert(
            (
                lifted.name_span.file,
                lifted.name_span.start,
                lifted.name_span.end,
            ),
            (params.clone(), result.clone()),
        );
        self.body_of_nested(&lifted, true, &captures, &refused);
        if result.is_some() && !always_returns(&lifted.body.statements) {
            self.sink.push(
                Diagnostic::error(
                    codes::E4028,
                    "anonymous function does not return a value on \
                     every path",
                    at,
                )
                .with_note(missing_return_note(&lifted.body.statements)),
            );
        }
        typed.then(|| {
            let mut spec = ContractSpec::from_effects(
                lifted.effects.as_deref(),
                &self.effect_scope,
            );
            spec.no_capture = f.captures.is_empty();
            Ty::Fn(FnType::new(
                params,
                result.map(Box::new),
                spec,
            ))
        })
    }

    fn capture_copy(
        &mut self,
        c: &lang_tree::Capture,
        ty: &Ty,
    ) -> Option<Ty> {
        let own = match ty {
            Ty::Optional(inner) => inner.as_ref(),
            other => other,
        };
        if matches!(own, Ty::Fn(sig) if !sig.has("no_capture")) {
            self.sink.push(
                Diagnostic::error(
                    codes::E5016,
                    "a closure with captures has no `.copy()`: one \
                     word would not copy its environment",
                    c.span,
                )
                .with_note(
                    "the name is captured as it is: `.copy()` copies \
                     only values without an environment",
                ),
            );
            return None;
        }
        let base = Expr {
            kind: ExprKind::Name(c.name.clone()),
            span: c.name_span,
        };
        self.method_on(ty, &base, "copy", c.span, &[], None)
    }

    fn has_own_copy(&self, ty: &Ty) -> bool {
        let own = match ty {
            Ty::Optional(inner) => inner.as_ref(),
            other => other,
        };
        matches!(
            own,
            Ty::Data(name, _)
                if self
                    .types
                    .get(name)
                    .is_some_and(|i| i.methods.contains_key("copy"))
        )
    }

    fn body_of_nested(
        &mut self,
        f: &Function,
        anonymous: bool,
        captures: &[(String, Ty)],
        refused: &[String],
    ) {
        let binding = self
            .scopes
            .last()
            .and_then(|s| s.get(&f.name))
            .cloned();
        let saved_result = self.result.clone();
        let saved_place = self.result_place.clone();
        let saved_loops = std::mem::replace(&mut self.loops, 0);
        let saved_frames = std::mem::take(&mut self.frames);
        let saved_undoable = std::mem::take(&mut self.undoable);
        let saved_aliases = std::mem::take(&mut self.mut_aliases);
        let saved_making = self.making.take();
        let saved_answering =
            std::mem::replace(&mut self.answering, false);
        let saved_arena = std::mem::replace(&mut self.in_arena, 0);
        let saved_level = std::mem::replace(&mut self.arena_level, 0);
        let saved_atomic = std::mem::replace(&mut self.in_atomic, false);
        let saved_undos = std::mem::replace(
            &mut self.top_undos,
            f.body
                .statements
                .iter()
                .filter_map(|s| match s {
                    Stmt::Undo(b) => Some((
                        b.span.file,
                        b.span.start,
                        b.span.end,
                    )),
                    _ => None,
                })
                .collect(),
        );
        self.result = match &f.result {
            None => None,
            Some(written) => resolve_in(
                written,
                self.enums,
                self.types,
                &self.generics,
                &self.effect_scope,
            ),
        };
        self.result_place = f.result.clone();
        self.scopes.push(HashMap::new());
        self.floors.push((self.scopes.len() - 1, anonymous));
        for name in refused {
            self.scopes.last_mut().expect("scope exists").insert(
                name.clone(),
                Binding {
                    ty: Ty::Unit,
                    is_mut: false,
                    kind: BindKind::Refused,
                },
            );
        }
        for (name, ty) in captures {
            self.scopes.last_mut().expect("scope exists").insert(
                name.clone(),
                Binding {
                    ty: ty.clone(),
                    is_mut: false,
                    kind: BindKind::Capture,
                },
            );
        }
        if let Some(binding) = binding {
            self.scopes
                .last_mut()
                .expect("scope exists")
                .insert(f.name.clone(), binding);
        }
        self.bind_params(&f.params);
        self.block(&f.body.statements);
        self.floors.pop();
        self.scopes.pop();
        self.result = saved_result;
        self.result_place = saved_place;
        self.loops = saved_loops;
        self.frames = saved_frames;
        self.undoable = saved_undoable;
        self.mut_aliases = saved_aliases;
        self.making = saved_making;
        self.answering = saved_answering;
        self.in_arena = saved_arena;
        self.arena_level = saved_level;
        self.in_atomic = saved_atomic;
        self.top_undos = saved_undos;
    }

    fn undo_stmt(&mut self, b: &Block) {
        let at = (b.span.file, b.span.start, b.span.end);
        if !self.top_undos.contains(&at) {
            self.sink.push(
                Diagnostic::error(
                    codes::E5023,
                    "a rollback is armed only at the top of the body",
                    b.span,
                )
                .with_note(
                    "inside a branch or a loop it would be armed on some \
                     paths and not on others",
                )
                .with_help(
                    "move it out, right after what it undoes, or put \
                     the branch into its own function with a `~` \
                     answer",
                ),
            );
        }
        if !matches!(self.result, Some(Ty::Optional(_))) {
            let shown = self
                .result
                .as_ref()
                .map(|t| format!("`{}`", t.name()))
                .unwrap_or_else(|| "nothing".to_string());
            self.sink.push(
                Diagnostic::error(
                    codes::E5026,
                    format!(
                        "a rollback runs on an absence, but the function \
                         answers {shown}"
                    ),
                    b.span,
                )
                .with_help("the answer of the function is `~T`"),
            );
        }
        let leaves = first_where(&b.statements, &mut |e| match &e.kind {
            ExprKind::OrReturn { .. } => Some(e.span),
            _ => None,
        })
        .or_else(|| {
            b.statements.iter().find_map(|s| match s {
                Stmt::Return(r) => Some(r.span),
                _ => None,
            })
        });
        if let Some(span) = leaves {
            self.sink.push(
                Diagnostic::error(
                    codes::E5023,
                    "a rollback does not leave the function",
                    span,
                )
                .with_note(
                    "it runs while the function leaves with an absence \
                     already",
                ),
            );
        }
        self.frames.push(Ok(b.span));
        self.scopes.push(HashMap::new());
        self.block(&b.statements);
        self.scopes.pop();
        self.frames.pop();
    }

    fn return_stmt(&mut self, r: &ReturnStmt) {
        match (&self.result, &r.value) {
            (None, None) => {}
            (None, Some(v)) => {
                self.expr(v, None);
                let (said, note) = if self.in_check {
                    (
                        "a check gives no result",
                        "drop the value: `return;`",
                    )
                } else {
                    (
                        "the function declared no result",
                        "write the type after `as` or drop the value",
                    )
                };
                self.sink.push(
                    Diagnostic::error(codes::E4029, said, v.span)
                        .with_note(note),
                );
            }
            (Some(want), None) => {
                let mut said = Diagnostic::error(
                    codes::E4001,
                    format!("the function must return \
                             `{}`", want.name()),
                    r.span,
                );
                if matches!(want, Ty::Optional(_)) {
                    said = said.with_help(
                        "say why there is no answer: a condition on the \
                         arguments — `(requires(...))`; a check of a \
                         value — `x.when { |v| ... }.or_return()`; a \
                         search — `xs.find[x](...)`",
                    );
                }
                self.sink.push(said);
            }
            (Some(want), Some(v)) => {
                let want = want.clone();
                self.answering = self.making.is_some()
                    && matches!(v.kind, ExprKind::StructLit { .. });
                let got = self.expr(v, Some(&want));
                self.answering = false;
                if let Some(actual) = got {
                    self.return_from_arena(&actual, v.span);
                    let place = self.result_place.clone();
                    let declared = place.as_ref();
                    if !self.takes_declared(
                        &actual, &want, v.span, declared,
                    ) {
                        self.sink.push(
                            Diagnostic::error(
                                codes::E4001,
                                format!(
                                    "declared result `{}`, but `{}` \
                                         is returned",
                                    want.name(),
                                    actual.name()
                                ),
                                v.span,
                            )
                            .with_note(
                                "the language has no implicit \
                                        conversions",
                            ),
                        );
                    }
                }
            }
        }
    }

    fn function_value(&mut self, name: &str, at: Span) -> Option<Ty> {
        let sig = &self.functions[name];
        if sig.refused {
            return None;
        }
        let why = if !sig.requires.is_empty() {
            Some(
                "a function with `requires` cannot be taken \
                 as a value",
            )
        } else if !sig.generics.is_empty() || !sig.scope.is_empty() {
            Some("a generic function cannot be taken as a value")
        } else {
            None
        };
        if let Some(why) = why {
            self.sink.error(codes::E4001, why, at);
            return None;
        }
        let mut spec = sig.spec.clone();
        spec.no_capture = true;
        Some(Ty::Fn(FnType::new(
            sig.params.clone(),
            sig.result.clone().map(Box::new),
            spec,
        )))
    }

    fn call_value(&mut self, callee: &Expr, args: &[Expr], at: Span) -> Option<Ty> {
        let ty = self.expr(callee, None)?;
        let Ty::Fn(sig) = ty else {
            self.sink.error(
                codes::E4001,
                format!("a value of type `{}` is not a \
                         function", ty.name()),
                callee.span,
            );
            return None;
        };
        self.notes.sites.note(at, Reason::StackLimitExceeded);
        if args.len() != sig.params.len() {
            self.sink.error(
                codes::E4009,
                format!(
                    "wrong number of arguments for function value: \
                     expected {}, passed {}",
                    sig.params.len(), args.len()
                ),
                at,
            );
        }
        for (i, arg) in args.iter().enumerate() {
            let want = sig.params.get(i);
            if sig.permits(WRITE)
                && matches!(want, Some(Ty::MutRef(_) | Ty::MutPtr(_)))
                && let Some(place) = place_words(arg)
            {
                self.changed_after_undoable(&place, arg.span);
            }
            if let (Some(got), Some(want)) = (self.expr(arg, want), want)
                && !self.takes(&got, want, arg.span)
                && !self.static_view(arg, &got, want)
            {
                self.sink.error(
                    codes::E4001,
                    format!("argument of type `{}`, parameter \
                             `{}`", got.name(), want.name()),
                    arg.span,
                );
            }
        }
        Some(sig.result.as_deref().cloned().unwrap_or(Ty::Unit))
    }

    fn call_local(
        &mut self,
        callee: &str,
        explicit: &[TypeExpr],
        args: &[Expr],
        at: Span,
    ) -> Option<Ty> {
        if explicit.is_empty() {
            return self.call_value(&Expr::call_head(callee, at), args, at);
        }
        if self.explicit_bound(explicit, &[], &mut HashMap::new()) {
            let callable = self
                .lookup(callee)
                .is_some_and(|b| matches!(b.ty, Ty::Fn(_)));
            if callable {
                self.type_arity(callee, 0, explicit, at, false);
            } else {
                self.call_value(&Expr::call_head(callee, at), args, at);
            }
        }
        for a in args {
            self.expr(a, None);
        }
        None
    }

    fn empty_map(
        &mut self,
        explicit: &[TypeExpr],
        args: &[Expr],
        span: Span,
        expected: Option<&Ty>,
    ) -> Option<Ty> {
        let out = if !explicit.is_empty() {
            if explicit.len() != 2 {
                self.type_arity("Map", 2, explicit, span, false);
                None
            } else {
                let mut bound = HashMap::new();
                let places = ["K".to_string(), "V".to_string()];
                if self.explicit_bound(explicit, &places, &mut bound) {
                    let key = bound["K"].clone();
                    let value = bound["V"].clone();
                    if unfit_key(&key, self.types, &mut Vec::new())
                        .is_none()
                        && let Some(why) = unfit_part(&key, self.types)
                    {
                        say_unfit_key(
                            self.sink,
                            &why,
                            explicit[0].span,
                        );
                    }
                    Some(Ty::Map(Box::new(key), Box::new(value)))
                } else {
                    None
                }
            }
        } else {
            if let Some(Ty::Map(k, v)) = expected {
                Some(Ty::Map(k.clone(), v.clone()))
            } else {
                self.sink.push(
                    Diagnostic::error(
                        codes::E4024,
                        "an empty map has nowhere to take its type \
                         from",
                        span,
                    )
                    .with_note("declare it: `as Map<string, int>`"),
                );
                None
            }
        };
        if !args.is_empty() && (explicit.is_empty() || out.is_some()) {
            self.sink.push(
                Diagnostic::error(
                    codes::E4009,
                    format!(
                        "`Map` is built without arguments, but \
                         {} were passed",
                        args.len()
                    ),
                    span,
                )
                .with_note("pairs are added later: `put`"),
            );
        }
        for a in args {
            self.expr(a, None);
        }
        out
    }

    fn type_arity(
        &mut self,
        callee: &str,
        expected: usize,
        written: &[TypeExpr],
        at: Span,
        effect_scope: bool,
    ) {
        let list = match (written.first(), written.last()) {
            (Some(first), Some(last)) => first.span.to(last.span),
            _ => at,
        };
        let message = if expected == 0 {
            format!("`{callee}` takes no type arguments")
        } else {
            format!(
                "`{callee}` takes {expected} type arguments, \
                 passed {}",
                written.len()
            )
        };
        let note = if effect_scope {
            "an effect parameter is inferred from the callbacks, \
             not passed as a type"
        } else {
            "the list is written in full or left out for inference"
        };
        self.sink.push(
            Diagnostic::error(codes::E4004, message, list).with_note(note),
        );
    }

    fn explicit_bound(
        &mut self,
        written: &[TypeExpr],
        names: &[String],
        bound: &mut HashMap<String, Ty>,
    ) -> bool {
        let mut types = Vec::new();
        let mut fits = true;
        for arg in written {
            if !self.words_ok(arg) {
                fits = false;
                continue;
            }
            let Some(ty) =
                resolve_in(
                    arg,
                    self.enums,
                    self.types,
                    &self.generics,
                    &self.effect_scope,
                )
            else {
                self.sink.error(
                    codes::E4002,
                    format!("unknown type `{arg}`"),
                    arg.span,
                );
                fits = false;
                continue;
            };
            types.push(ty);
        }
        if !fits {
            return false;
        }
        for (i, ty) in types.iter().enumerate() {
            let name = names.get(i).map(|n| n.as_str());
            if !self.binding_fits(name, ty, written[i].span) {
                fits = false;
            }
        }
        if !fits {
            return false;
        }
        for (name, ty) in names.iter().zip(types) {
            bound.insert(name.clone(), ty);
        }
        true
    }

    fn words_ok(&self, ty: &TypeExpr) -> bool {
        match &ty.kind {
            TypeExprKind::Named { args, .. } => {
                args.iter().all(|a| self.words_ok(a))
            }
            TypeExprKind::Optional(inner) | TypeExprKind::Group(inner) => {
                self.words_ok(inner)
            }
            TypeExprKind::Ptr { inner, .. } => self.words_ok(inner),
            TypeExprKind::Fn {
                params,
                result,
                contracts,
            } => {
                params.iter().all(|p| self.words_ok(p))
                    && result
                        .as_ref()
                        .is_none_or(|r| self.words_ok(r))
                    && contracts
                        .as_deref()
                        .unwrap_or(&[])
                        .iter()
                        .all(|(n, _)| {
                            contracts::contract_word(n).is_some()
                                || self
                                    .effect_scope
                                    .iter()
                                    .any(|(w, _)| w == n)
                        })
            }
        }
    }

    fn call(
        &mut self,
        callee: &str,
        explicit: &[TypeExpr],
        args: &[Expr],
        span: Span,
        expected: Option<&Ty>,
    ) -> Option<Ty> {
        if callee == "Map" {
            return self.empty_map(explicit, args, span, expected);
        }
        if self.types.contains_key(callee) {
            return self.build(callee, explicit, args, span, expected);
        }
        if let Some(sig) = self.functions.get(callee) {
            if sig.refused {
                if !explicit.is_empty() {
                    self.explicit_bound(
                        explicit,
                        &[],
                        &mut HashMap::new(),
                    );
                }
                for a in args {
                    self.expr(a, None);
                }
                return None;
            }
            let (params, result) =
                (sig.params.clone(), sig.result.clone());
            let generics = sig.generics.clone();
            let bounds = sig.bounds.clone();
            let scope = sig.scope.clone();
            if !explicit.is_empty() && explicit.len() != generics.len() {
                self.type_arity(
                    callee,
                    generics.len(),
                    explicit,
                    span,
                    !scope.is_empty(),
                );
                for a in args {
                    self.expr(a, None);
                }
                return None;
            }
            if args.len() != params.len() {
                self.sink.error(
                    codes::E4009,
                    format!(
                        "wrong number of arguments for `{callee}`: \
                        expected {}, passed {}",
                        params.len(),
                        args.len()
                    ),
                    span,
                );
                return result;
            }
            let mut bound: HashMap<String, Ty> = HashMap::new();
            let mut said: Vec<usize> = Vec::new();
            if !generics.is_empty() {
                if explicit.is_empty() {
                    said = self.bind_args(args, &params, &mut bound);
                    let missing: Vec<&String> = generics
                        .iter()
                        .filter(|g| !bound.contains_key(*g))
                        .collect();
                    if !said.is_empty() {
                        return None;
                    }
                    if let Some(first) = missing.first() {
                        self.sink.push(
                            Diagnostic::error(
                                codes::E4004,
                                format!(
                                    "nothing to infer `{first}` from"
                                ),
                                span,
                            )
                            .with_note(
                                "a type parameter is inferred from \
                                 the arguments, not from where the \
                                 answer goes",
                            ),
                        );
                        return None;
                    }
                } else if !self.explicit_bound(
                    explicit,
                    &generics,
                    &mut bound,
                ) {
                    for a in args {
                        self.expr(a, None);
                    }
                    return None;
                }
                let got = generics
                    .iter()
                    .map(|g| (g.clone(), bound[g].clone()))
                    .collect();
                self.notes.instances.insert(
                    (span.file, span.start, span.end),
                    (callee.to_string(), got),
                );
            }
            if !bounds.is_empty() && !bound.is_empty() {
                let wanted: Vec<(String, Caps, Ty, Span)> = bounds
                    .iter()
                    .filter_map(|(name, caps)| {
                        let ty = bound.get(name)?.clone();
                        let at = if explicit.is_empty() {
                            args.iter()
                                .zip(&params)
                                .find(|(_, p)| p.mentions_var(Some(name)))
                                .map_or(span, |(a, _)| a.span)
                        } else {
                            generics
                                .iter()
                                .position(|g| g == name)
                                .and_then(|i| explicit.get(i))
                                .map_or(span, |t| t.span)
                        };
                        Some((name.clone(), *caps, ty, at))
                    })
                    .collect();
                self.check_bounds(&wanted);
            }
            let params: Vec<Ty> = params
                .iter()
                .map(|t| Self::substitute(t, &bound))
                .collect();
            let result = result.map(|t| Self::substitute(&t, &bound));
            let mut esubst: EffectSubst = EffectSubst::new();
            let mut actuals: Vec<Option<Ty>> = Vec::new();
            for (i, (a, want)) in
                args.iter().zip(params.iter()).enumerate()
            {
                if said.contains(&i) {
                    actuals.push(None);
                    continue;
                }
                let actual = self.expr(a, Some(want));
                if let Some(actual) = &actual
                    && let Ty::Fn(want) = want
                    && want.has_trace_vars()
                {
                    let boundary = match actual {
                        Ty::Fn(got) => got.boundary(),
                        _ => ContractSpec::default().boundary(),
                    };
                    for id in want.trace_vars() {
                        let entry = esubst
                            .entry(id)
                            .or_insert_with(EffectSet::empty);
                        *entry = entry.union(&boundary);
                    }
                }
                actuals.push(actual);
            }
            for (name, id) in &scope {
                if !esubst.contains_key(id) {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E4004,
                            format!(
                                "nothing to infer `{name}` from"
                            ),
                            span,
                        )
                        .with_note(
                            "an effect parameter is inferred from \
                             the callbacks, not from where the \
                             answer goes",
                        ),
                    );
                    return None;
                }
            }
            if !esubst.is_empty() {
                self.notes.subst.insert(
                    (span.file, span.start, span.end),
                    esubst.clone(),
                );
            }
            let params: Vec<Ty> = params
                .iter()
                .map(|t| {
                    Self::substituted(t, &HashMap::new(), &esubst)
                })
                .collect();
            let result = result.map(|t| {
                Self::substituted(&t, &HashMap::new(), &esubst)
            });
            for (i, (a, want)) in
                args.iter().zip(params.iter()).enumerate()
            {
                if said.contains(&i) {
                    continue;
                }
                let Some(actual) = &actuals[i] else { continue };
                if !self.takes(actual, want, a.span)
                    && !self.static_view(a, actual, want)
                {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E4001,
                            format!(
                                "argument of type `{}`, \
                                 parameter `{}`",
                                actual.name(),
                                want.name()
                            ),
                            a.span,
                        )
                        .with_note(
                            "the language has no implicit \
                             conversions",
                        ),
                    );
                }
            }
            for (a, t) in args.iter().zip(&params) {
                let at = (a.span.file, a.span.start, a.span.start);
                self.typed.insert(at, t.clone());
            }
            return Some(result.unwrap_or(Ty::Unit));
        }
        let Some(params) = self.builtins.get(callee).cloned() else {
            if self.hidden_outer(callee) {
                self.hidden_name(callee, span);
            } else {
                self.sink.error(
                    codes::E3001,
                    format!("function `{callee}` is not declared"),
                    span,
                );
            }
            return None;
        };
        if !explicit.is_empty() {
            self.type_arity(callee, 0, explicit, span, false);
            for a in args {
                self.expr(a, None);
            }
            return None;
        }
        let arity = params.len();
        if args.len() != arity {
            self.sink.error(
                codes::E4009,
                format!(
                    "wrong number of arguments for `{callee}`: \
                    expected {arity}, passed {}",
                    args.len()
                ),
                span,
            );
        }
        let wanted = params.iter().chain(std::iter::repeat(&None));
        for (a, want) in args.iter().zip(wanted) {
            let got = self.expr(a, want.as_ref());
            if callee == "print" {
                if let Some(actual) = &got {
                    if holds_optional(
                        actual,
                        self.types,
                        self.payloads,
                    ) {
                        self.refuse_show(
                            actual,
                            a.span,
                            "`print` shows",
                        );
                    } else {
                        let tables = self.tables();
                        if let Some(name) = capabilities::missing(
                            actual,
                            Capability::Printable,
                            &cap_env(&self.caps),
                            &tables,
                        ) {
                            self.sink.push(
                                Diagnostic::error(
                                    codes::E4006,
                                    format!(
                                        "`{name}` has no printed form"
                                    ),
                                    a.span,
                                )
                                .with_note(format!(
                                    "declare the parameter as \
                                     `<{name}: printable>`"
                                )),
                            );
                        }
                    }
                }
            }
            if let (Some(want), Some(actual)) = (want, &got) {
                if !self.takes(actual, want, a.span)
                    && !self.static_view(a, actual, want)
                {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E4001,
                            format!(
                            "argument of type `{}`, but `{}` \
                                is needed",
                            actual.name(),
                            want.name()
                        ),
                            a.span,
                        )
                        .with_note(format!(
                            "`{callee}` takes `{}`",
                            want.name()
                        )),
                    );
                }
            }
        }
        if let Some(p) = primitives::primitive(callee) {
            for &why in p.reasons {
                self.notes.sites.note(span, why);
            }
        }
        self.builtin_result(callee)
    }

    fn builtin_result(&mut self, callee: &str) -> Option<Ty> {
        if callee == "bytes" {
            return Some(Ty::Resource);
        }
        if let Some(p) = primitives::primitive(callee) {
            return Some((p.result)());
        }
        Some(Ty::Unit)
    }
}

fn place_words(e: &Expr) -> Option<String> {
    let (name, _, steps) = lang_tree::as_place(e)?;
    let mut out = name;
    for step in steps {
        match step {
            Step::Field(f, _) => {
                out.push('.');
                out.push_str(&f);
            }
            Step::Index(_) => return None,
        }
    }
    Some(out)
}

fn missing_return_note(statements: &[Stmt]) -> &'static str {
    match statements.last() {
        Some(Stmt::Expr(_)) => {
            "the last line ends in `;`: remove it to return the value"
        }
        _ => {
            "end the body with the value or add `return` in every \
             branch"
        }
    }
}

fn always_returns(statements: &[Stmt]) -> bool {
    statements.iter().any(|s| match s {
        Stmt::Return(_) => true,
        Stmt::If(i) => match &i.else_block {
            Some(b) => {
                always_returns(&i.then_block.statements)
                    && always_returns(&b.statements)
            }
            None => false,
        },
        Stmt::Expr(e) | Stmt::Discard(e) => match &e.kind {
            ExprKind::Arena(a) => always_returns(&a.body.statements),
            ExprKind::Match(m) => m.arms.iter().all(|a| match &a.value.kind {
                ExprKind::Block(b) => always_returns(&b.statements),
                _ => false,
            }),
            _ => false,
        },
        _ => false,
    })
}

fn always_leaves(statements: &[Stmt]) -> bool {
    statements.iter().any(|s| match s {
        Stmt::Return(_) | Stmt::Break(_) | Stmt::Continue(_) => true,
        Stmt::If(i) => match &i.else_block {
            Some(b) => {
                always_leaves(&i.then_block.statements)
                    && always_leaves(&b.statements)
            }
            None => false,
        },
        Stmt::Expr(e) | Stmt::Discard(e) => match &e.kind {
            ExprKind::Arena(a) => always_leaves(&a.body.statements),
            ExprKind::Match(m) => m.arms.iter().all(|a| match &a.value.kind {
                ExprKind::Block(b) => always_leaves(&b.statements),
                _ => false,
            }),
            _ => false,
        },
        _ => false,
    })
}

#[cfg(test)]
mod function_tests {
    use super::tests::{diagnostics, fails_with, ok};

    #[test]
    fn call_checks_the_signature() {
        ok("main() { print(\"{add(1, 2)}\"); }
            add(a as int, b as int) as int { return a + b; }");
        fails_with(
            "main() { print(\"{add(1)}\"); }
                    add(a as int, b as int) as int { return a + b; }",
            "arguments for `add`: expected 2, passed 1",
        );
        fails_with(
            "main() { s as string = \"x\"; print(\"{twice(s)}\"); }
                    twice(a as int) as int { return a + a; }",
            "argument of type `string`, parameter `i64`",
        );
    }

    #[test]
    fn declaration_order_does_not_matter() {
        ok("main() { print(\"{one()}\"); }
            one() as int { return 1; }");
    }

    #[test]
    fn result_type_is_checked() {
        fails_with(
            "main() { }
                    one() as int { return \"один\"; }",
            "declared result `i64`, but `string` is returned",
        );
        fails_with(
            "main() { }
                    nothing() { return 1; }",
            "the function declared no result",
        );
        fails_with(
            "main() { }
                    one() as int { return; }",
            "must return `i64`",
        );
    }

    #[test]
    fn every_path_must_return() {
        ok("main() { }
            sign(x as int) as int { if x > 0 { return 1; } else {
            return 0; } }");
        fails_with(
            "main() { }
                    sign(x as int) as int { if x > 0 { return 1; } }",
            "function `sign` does not return a value on every path",
        );
    }

    #[test]
    fn parameter_is_a_variable_of_the_body() {
        fails_with(
            "main() { }
                    f(x as int) as int { x = 1; return x; }",
            "`x` cannot be written: declared without `mut`",
        );
        ok("main() { }
            f(x as mut int) as int { x = 1; return x; }");
    }

    #[test]
    fn main_has_one_signature() {
        fails_with(
            "main() as int { return 0; }",
            "`main` has one signature",
        );
        fails_with("main(x as int) { }", "`main` has one signature");
        fails_with("main<T>() { }", "`main` has one signature");
    }

    #[test]
    fn literal_takes_width_from_the_parameter() {
        ok("main() { small(127); }
            small(x as i8) { print(\"{x}\"); }");
        fails_with(
            "main() { small(128); }
                    small(x as i8) { print(\"{x}\"); }",
            "128 does not fit in `i8`",
        );
    }

    #[test]
    fn an_early_return_gives_no_object() {
        fails_with(
            "struct S {
                 n as int;

                 make() as State {
                     return;
                     State { n = 1 }
                 }
             }

             main() { s as S = S(); print(\"{s.n}\"); }",
            "the function must return `S`",
        );
    }

    #[test]
    fn a_bare_return_of_an_optional_asks_for_the_reason() {
        let said = diagnostics(
            "half(n as int) as ~int { return; } main() { }",
        );
        let help = said[0].help.join(" ");
        assert!(help.contains("requires"), "{said:?}");
        assert!(help.contains(".when"), "{said:?}");
    }

    #[test]
    fn a_constructor_does_not_write_into_a_built_object() {
        fails_with(
            "entity S { n as int; }

             entity B {
                 s as S;

                 make(given as mut S) as State {
                     given.n = 9;
                     State { s = given }
                 }
             }

             main() {
                 one as S = S { n = 1 };
                 b as B = B(one);
                 print(\"{b.s.n}\");
             }",
            "cannot be written",
        );
    }

    #[test]
    fn a_parameter_may_not_be_called_receiver() {
        fails_with(
            "struct S {
                 n as int;

                 make(state as mut S) as State {
                     State { n = 9 }
                 }
             }

             main() { print(\"готово\"); }",
            "`state` is reserved: an argument cannot take its name",
        );
    }

    #[test]
    fn there_is_no_state_in_make() {
        fails_with(
            "entity S {
                 n as int;

                 make() as State {
                     print(\"{state.n}\");
                     State { n = 1 }
                 }
             }

             main() { s as S = S(); print(\"{s.n}\"); }",
            "name `state` is not declared",
        );
    }

    #[test]
    fn a_literal_names_a_field_once() {
        fails_with(
            "entity C {
                 n as int;

                 make() as State {
                     State { n = 1, n = 2 }
                 }
             }

             main() { c as C = C(); print(\"{c.n}\"); }",
            "field `n` is named twice",
        );
    }

    #[test]
    fn a_constructor_answers_on_every_path() {
        ok("entity D {
                 n as int;

                 make(one as bool) as State {
                     if one { return State { n = 1 }; }
                     State { n = 2 }
                 }
             }

             main() { d as D = D(true); print(\"{d.n}\"); }");
        fails_with(
            "entity D {
                 n as int;

                 make(one as bool) as State {
                     if one { return State { n = 1 }; }
                 }
             }

             main() { d as D = D(true); print(\"{d.n}\"); }",
            "the constructor of `D` does not return a value",
        );
    }

    #[test]
    fn the_own_literal_is_only_the_answer() {
        fails_with(
            "entity D {
                 n as int;

                 make() as State {
                     spare as D = State { n = 0 };
                     State { n = 1 }
                 }
             }

             main() { d as D = D(); print(\"{d.n}\"); }",
            "it is not built with a literal",
        );
    }

    #[test]
    fn the_constructor_gives_its_own_type() {
        fails_with(
            "entity D {
                 n as int;

                 make() as int {
                     1
                 }
             }

             main() { d as D = D(); print(\"{d.n}\"); }",
            "the constructor of `D` gives `State` or `~State`",
        );
    }
}

impl<'a> Checker<'a> {
    fn match_arm_type(&mut self, result: &mut Option<Ty>, arm: Ty, at: Span) {
        let Some(first) = result else {
            *result = Some(arm);
            return;
        };
        if *first == arm {
            return;
        }
        if let (Ty::Fn(first), Ty::Fn(other)) = (&*first, &arm)
            && let Some(shared) = first.common_type(other)
        {
            *result = Some(Ty::Fn(shared));
            return;
        }
        self.sink.push(
            Diagnostic::error(
                codes::E7008,
                format!(
                    "arms give different types: `{}` and `{}`",
                    first.name(),
                    arm.name()
                ),
                at,
            )
            .with_note("every arm of a match must give one type"),
        );
    }

    fn optional_match(
        &mut self,
        m: &MatchExpr,
        subject: Ty,
        span: Span,
        expected: Option<&Ty>,
    ) -> Option<Ty> {
        let mut layers = 0usize;
        let mut core = &subject;
        while let Ty::Optional(inner) = core {
            layers += 1;
            core = inner;
        }
        let mut covered = vec![false; layers + 1];
        let mut result: Option<Ty> = None;
        for arm in &m.arms {
            let (cases, bound): (Vec<usize>, Option<(String, Ty)>) =
                match &arm.pattern {
                    Pattern::Wildcard => ((0..=layers).collect(), None),
                    Pattern::Absent(_) => (vec![0], None),
                    Pattern::Typed {
                        name,
                        name_span,
                        ty,
                    } => {
                        let ty_span = ty.span;
                        let Some(want) = resolve_in(
                            ty,
                            self.enums,
                            self.types,
                            &self.generics,
                            &self.effect_scope,
                        ) else {
                            self.sink.error(
                                codes::E4002,
                                format!("unknown type `{ty}`"),
                                ty_span,
                            );
                            continue;
                        };
                        let mut peel = 0usize;
                        let mut here = &subject;
                        while *here != want {
                            match here {
                                Ty::Optional(inner) => {
                                    peel += 1;
                                    here = inner;
                                }
                                _ => break,
                            }
                        }
                        if *here != want {
                            self.sink.push(
                                Diagnostic::error(
                                    codes::E4035,
                                    format!(
                                        "pattern of type `{}`, but the \
                                         subject is `{}`",
                                        want.name(),
                                        subject.name()
                                    ),
                                    ty_span,
                                )
                                .with_note(
                                    "a pattern names the subject or what \
                                     lies under its outer `~` layers",
                                ),
                            );
                            continue;
                        }
                        self.notes.peels.push((
                            (ty_span.file, ty_span.start, ty_span.end),
                            peel,
                        ));
                        self.typed.insert(
                            (name_span.file, name_span.start, name_span.end),
                            want.clone(),
                        );
                        ((peel..=layers).collect(), Some((name.clone(), want)))
                    }
                    Pattern::Literal(_)
                    | Pattern::Range { .. }
                    | Pattern::Bind { .. }
                    | Pattern::Record { .. }
                    | Pattern::VariantWith { .. } => {
                        self.sink.push(
                            Diagnostic::error(
                                codes::E4035,
                                format!(
                                    "`{}` is matched by layers",
                                    subject.name()
                                ),
                                arm.span,
                            )
                            .with_note(
                                "write `v as T` for a value, `~` for \
                                 an \
                                 absence, or `_`",
                            ),
                        );
                        continue;
                    }
                };
            if cases.iter().all(|c| covered[*c]) {
                self.sink.push(
                    Diagnostic::error(
                        codes::E7002,
                        "this arm never runs",
                        arm.span,
                    )
                    .with_note("the arms above take every such case"),
                );
            }
            let empty_here = match &arm.pattern {
                Pattern::Absent(_) => true,
                Pattern::Typed { .. } => {
                    let first = cases.first().copied().unwrap_or(layers);
                    first < layers
                        && covered[first + 1..].iter().all(|c| *c)
                }
                _ => false,
            };
            for c in cases {
                covered[c] = true;
            }
            let want = result.clone().or_else(|| expected.cloned());
            self.scopes.push(HashMap::new());
            if let Some((n, t)) = bound {
                self.bind_here(&n, t, BindKind::Other);
            }
            self.frames.push(if empty_here {
                Ok(arm.span)
            } else {
                Err("here the value may be present")
            });
            let arm_ty = self.expr(&arm.value, want.as_ref());
            self.frames.pop();
            self.scopes.pop();
            if let Some(t) = arm_ty {
                self.ref_left(&t, arm.value.span);
                self.match_arm_type(&mut result, t, arm.value.span);
            }
        }
        if covered.iter().any(|c| !c) {
            let note = if !covered[0] {
                "add the arm `~ => ...`: the value may be absent"
                    .to_string()
            } else if !covered[layers] {
                format!("add the arm `v as {} => ...`", core.name())
            } else {
                "an inner layer may be absent: add `v as ~… => ...` \
                 or `_ => ...`"
                    .to_string()
            };
            self.sink.push(
                Diagnostic::error(
                    codes::E7001,
                    format!(
                        "the match is incomplete: `{}` has {} cases",
                        subject.name(),
                        layers + 1
                    ),
                    span,
                )
                .with_note(note),
            );
        }
        result
    }

    fn match_expr(
        &mut self,
        m: &MatchExpr,
        span: Span,
        expected: Option<&Ty>,
    ) -> Option<Ty> {
        let subject = self.expr(&m.scrutinee, None);
        let through = subject
            .clone()
            .filter(|t| matches!(t, Ty::Ref(_) | Ty::MutRef(_)));
        let subject = subject.map(|t| t.behind().clone());
        if m.arms.is_empty() {
            self.sink.error(codes::E7006, "match has no arms", span);
            return None;
        }
        if let Some(t @ Ty::Optional(_)) = &subject {
            return self.optional_match(m, t.clone(), span, expected);
        }

        let mut result: Option<Ty> = None;
        let mut wildcard_at: Option<usize> = None;
        let mut seen: Vec<String> = Vec::new();
        let mut covered: Vec<String> = Vec::new();
        let mut arm_scope: Option<Vec<(String, Ty, Span)>> = None;
        let mut arms_so_far: Vec<&Pattern> = Vec::new();

        for (i, arm) in m.arms.iter().enumerate() {
            let dead = wildcard_at.is_some();
            if dead {
                self.sink.push(
                    Diagnostic::error(
                        codes::E7002,
                        "this arm never runs",
                        arm.span,
                    )
                    .with_note("wildcard above accepts everything"),
                );
            }
            let both = matches!(subject, Some(Ty::Bool))
                && ["true", "false"]
                    .iter()
                    .all(|v| covered.iter().any(|c| c == v));
            if both && !dead {
                self.sink.push(
                    Diagnostic::error(
                        codes::E7002,
                        "this arm never runs",
                        arm.span,
                    )
                    .with_note(
                        "`true` and `false` above cover every \
                             value",
                    ),
                );
            }
            let every = match &subject {
                Some(Ty::Enum(name)) => {
                    self.enums.get(name).is_some_and(|all| {
                        all.iter().all(|v| covered.contains(v))
                    })
                }
                _ => false,
            };
            let dead = dead || both;
            if every && !dead {
                self.sink.push(
                    Diagnostic::error(
                        codes::E7002,
                        "this arm never runs",
                        arm.span,
                    )
                    .with_note("the variants above cover every value"),
                );
            }
            let dead = dead || every;
            match &arm.pattern {
                Pattern::Wildcard => wildcard_at = Some(i),
                Pattern::Absent(_) | Pattern::Typed { .. } => {
                    let at = match &arm.pattern {
                        Pattern::Absent(at) => *at,
                        Pattern::Typed { ty, .. } => ty.span,
                        _ => unreachable!(),
                    };
                    self.sink.push(
                        Diagnostic::error(
                            codes::E4035,
                            format!(
                                "`{}` has no `~` layers to match",
                                subject
                                    .as_ref()
                                    .map(|t| t.name())
                                    .unwrap_or_default()
                            ),
                            at,
                        )
                        .with_note("`v as T` and `~` match a `~T` \
                                    value"),
                    );
                }
                Pattern::VariantWith { .. } => {
                    let bound = self.check_pattern(
                        &arm.pattern,
                        subject.as_ref(),
                        through.as_ref(),
                        true,
                    );
                    arm_scope = Some(bound);
                    if !dead
                        && let Some(ty) = &subject
                        && !self.pattern_useful(
                            ty,
                            &arm.pattern,
                            &arms_so_far,
                        )
                    {
                        self.sink.push(
                            Diagnostic::error(
                                codes::E7002,
                                "this arm never runs",
                                arm.span,
                            )
                            .with_note(
                                "this variant already appeared \
                                 above",
                            ),
                        );
                    }
                }
                Pattern::Record { .. } => {
                    let bound = self.check_pattern(
                        &arm.pattern,
                        subject.as_ref(),
                        through.as_ref(),
                        true,
                    );
                    arm_scope = Some(bound);
                    if !dead
                        && let Some(ty) = &subject
                        && !self.pattern_useful(
                            ty,
                            &arm.pattern,
                            &arms_so_far,
                        )
                    {
                        self.sink.push(
                            Diagnostic::error(
                                codes::E7002,
                                "this arm never runs",
                                arm.span,
                            )
                            .with_note(
                                "this pattern already appeared above",
                            ),
                        );
                    }
                }
                Pattern::Range { start, end, .. } => {
                    let text = format!(
                        "{}..{}",
                        pattern_text(start),
                        end.as_deref().map_or(String::new(), pattern_text)
                    );
                    if seen.contains(&text) {
                        self.sink.push(
                            Diagnostic::error(
                                codes::E7002,
                                "this arm never runs",
                                arm.span,
                            )
                            .with_note(
                                "this pattern already appeared above",
                            ),
                        );
                    } else {
                        seen.push(text);
                    }
                    self.check_pattern(
                        &arm.pattern,
                        subject.as_ref(),
                        through.as_ref(),
                        false,
                    );
                }
                Pattern::Bind { .. } => {}
                Pattern::Literal(v) => {
                    if let ExprKind::Bool(yes) = v.kind {
                        covered.push(yes.to_string());
                    }
                    let mut enum_variant = false;
                    if let ExprKind::Member { base, name, .. } =
                        &v.kind
                    {
                        if let ExprKind::Name(head) = &base.kind {
                            if self.enums.contains_key(head) {
                                enum_variant = true;
                                if covered.contains(name) && !dead {
                                    self.sink.push(
                                        Diagnostic::error(
                                            codes::E7002,
                                            "this arm never runs",
                                            arm.span,
                                        )
                                        .with_note(
                                            "this variant already \
                                             appeared above",
                                        ),
                                    );
                                }
                                covered.push(name.clone());
                            }
                        }
                    }
                    if !enum_variant {
                        let text = pattern_text(v);
                        if seen.contains(&text) {
                            self.sink.push(
                                Diagnostic::error(
                                    codes::E7002,
                                    "this arm never runs",
                                    arm.span,
                                )
                                .with_note(
                                    "this pattern already \
                                    appeared above",
                                ),
                            );
                        } else {
                            seen.push(text);
                        }
                    }
                    self.check_pattern(
                        &arm.pattern,
                        subject.as_ref(),
                        through.as_ref(),
                        false,
                    );
                }
            }
            arms_so_far.push(&arm.pattern);
            if let Some(Ty::Enum(name)) = &subject {
                let variants =
                    self.enums.get(name).cloned().unwrap_or_default();
                covered = variants
                    .iter()
                    .filter(|v| {
                        self.variant_covered(name, v, &arms_so_far)
                    })
                    .cloned()
                    .collect();
            }
            self.note_pattern_sites(&arm.pattern, arm.span, span);
            let want = result.clone().or_else(|| expected.cloned());
            self.scopes.push(HashMap::new());
            if let Some(bound) = arm_scope.take() {
                self.bind_pattern_scope(bound, BindKind::Other);
            }
            let arm_ty = self.expr(&arm.value, want.as_ref());
            self.scopes.pop();
            if let Some(t) = arm_ty {
                self.ref_left(&t, arm.value.span);
                self.match_arm_type(&mut result, t, arm.value.span);
            }
        }

        if matches!(subject, Some(Ty::Enum(_))) {
            self.enum_exhaustive(
                subject.as_ref(),
                &covered,
                wildcard_at.is_some(),
                span,
            );
        } else if matches!(subject, Some(Ty::Bool)) {
            let missed = ["true", "false"]
                .into_iter()
                .find(|v| !covered.iter().any(|c| c == v));
            if let (Some(missed), None) = (missed, wildcard_at) {
                let says = format!(
                    "the match is incomplete: not covered `{missed}`"
                );
                self.sink.push(
                    Diagnostic::error(codes::E7001, says, span)
                        .with_note(format!(
                            "add the arm `{missed} => ...`"
                        )),
                );
            }
        } else if wildcard_at.is_none() {
            self.sink.push(
                Diagnostic::error(
                    codes::E7001,
                    "the match is incomplete: not every value is \
                        covered",
                    span,
                )
                .with_note("add the arm `_ => ...`"),
            );
        }
        result
    }
}

fn pattern_text(e: &Expr) -> String {
    match &e.kind {
        ExprKind::Int(v) => format!("int:{v}"),
        ExprKind::Dec(v) => format!("dec:{v}"),
        ExprKind::Float(v) => format!("float:{v}"),
        ExprKind::Bool(v) => format!("bool:{v}"),
        ExprKind::Char(v) => format!("char:{v}"),
        ExprKind::Name(v) => format!("name:{v}"),
        ExprKind::Member { base, name, .. } => {
            format!("member:{}::{name}", pattern_text(base))
        }
        ExprKind::Empty => "empty".to_string(),
        ExprKind::Unary {
            op: UnOp::Neg,
            value,
        } if matches!(
            &value.kind,
            ExprKind::Int(_)
                | ExprKind::Dec(_)
                | ExprKind::Float(_)
                | ExprKind::Name(_)
                | ExprKind::Member { .. }
        ) =>
        {
            format!("-{}", pattern_text(value))
        }
        ExprKind::Str(parts) => {
            let whole: Option<String> = parts
                .iter()
                .map(|part| match part {
                    StrPart::Text(s) => Some(s.clone()),
                    _ => None,
                })
                .collect();
            match whole {
                Some(text) => format!("str:{text:?}"),
                None => format!("site:{:?}", e.span),
            }
        }
        _ => format!("site:{:?}", e.span),
    }
}

#[derive(Clone, Copy)]
enum PatCell<'a> {
    Wild,
    Pat(&'a Pattern),
}

fn pat_cell(p: &Pattern) -> PatCell<'_> {
    match p {
        Pattern::Wildcard | Pattern::Bind { .. } => PatCell::Wild,
        other => PatCell::Pat(other),
    }
}

fn member_variant(e: &Expr) -> Option<(&str, &str)> {
    if let ExprKind::Member { base, name, .. } = &e.kind
        && let ExprKind::Name(head) = &base.kind
    {
        return Some((head, name));
    }
    None
}

fn cell_text(p: &Pattern) -> String {
    match p {
        Pattern::Literal(e) => pattern_text(e),
        Pattern::Range { start, end, .. } => format!(
            "{}..{}",
            pattern_text(start),
            end.as_deref().map_or(String::new(), pattern_text)
        ),
        _ => format!("{:?}", pattern_span(p)),
    }
}

fn variant_arg_cells<'p>(
    args: &'p [Pattern],
    count: usize,
) -> Vec<PatCell<'p>> {
    let mut out: Vec<PatCell<'p>> =
        args.iter().take(count).map(pat_cell).collect();
    out.resize(count, PatCell::Wild);
    out
}

fn record_pattern_cells<'p>(
    fields: &'p [FieldPattern],
    declared: &[(String, Ty)],
) -> Vec<PatCell<'p>> {
    declared
        .iter()
        .map(|(name, _)| {
            fields
                .iter()
                .find(|f| f.name == *name)
                .map_or(PatCell::Wild, |f| pat_cell(&f.pattern))
        })
        .collect()
}

impl<'a> Checker<'a> {
    fn cells_cover<'p>(
        &self,
        types: &[Ty],
        candidate: &[PatCell<'p>],
        prev: &[Vec<PatCell<'p>>],
    ) -> bool {
        if types.is_empty() {
            return !prev.is_empty();
        }
        if prev.is_empty() {
            return false;
        }
        if prev
            .iter()
            .any(|row| row.iter().all(|c| matches!(c, PatCell::Wild)))
        {
            return true;
        }
        let ty = &types[0];
        let c0 = candidate[0];
        let rest_types = &types[1..];
        let c_rest = &candidate[1..];
        match ty {
            Ty::Bool => {
                let branches: Vec<bool> = match c0 {
                    PatCell::Wild => vec![true, false],
                    PatCell::Pat(Pattern::Literal(e)) => match &e.kind {
                        ExprKind::Bool(v) => vec![*v],
                        _ => vec![true, false],
                    },
                    _ => vec![true, false],
                };
                for branch in branches {
                    let nprev: Vec<Vec<PatCell<'p>>> = prev
                        .iter()
                        .filter_map(|row| match &row[0] {
                            PatCell::Wild => Some(row[1..].to_vec()),
                            PatCell::Pat(Pattern::Literal(e)) => {
                                let exact = matches!(
                                    &e.kind,
                                    ExprKind::Bool(v) if *v == branch
                                );
                                let same = match c0 {
                                    PatCell::Pat(
                                        Pattern::Literal(c),
                                    ) if !matches!(
                                        c.kind,
                                        ExprKind::Bool(_)
                                    ) =>
                                    {
                                        pattern_text(c)
                                            == pattern_text(e)
                                    }
                                    _ => false,
                                };
                                (exact || same)
                                    .then(|| row[1..].to_vec())
                            }
                            _ => None,
                        })
                        .collect();
                    if !self.cells_cover(
                        rest_types,
                        c_rest,
                        &nprev,
                    ) {
                        return false;
                    }
                }
                true
            }
            Ty::Enum(enum_name) => {
                let Some(variants) = self.enums.get(enum_name) else {
                    return false;
                };
                let allowed: Vec<String> = match c0 {
                    PatCell::Wild => variants.clone(),
                    PatCell::Pat(Pattern::Literal(e)) => {
                        match member_variant(e) {
                            Some((en, vn))
                                if en == enum_name
                                    && variants.iter().any(|v| {
                                        v.as_str() == vn
                                    }) =>
                            {
                                vec![vn.to_string()]
                            }
                            _ => variants.clone(),
                        }
                    }
                    PatCell::Pat(Pattern::VariantWith {
                        base,
                        variant,
                        ..
                    }) if matches!(
                        &base.kind,
                        ExprKind::Name(en) if en == enum_name
                    ) && variants
                        .iter()
                        .any(|v| v == variant) =>
                    {
                        vec![variant.clone()]
                    }
                    _ => variants.clone(),
                };
                for v in allowed {
                    let fields: Vec<Ty> = self
                        .payload(enum_name, &v)
                        .map(|fs| {
                            fs.iter().map(|(_, t)| t.clone()).collect()
                        })
                        .unwrap_or_default();
                    let c_fields: Vec<PatCell<'p>> = match c0 {
                        PatCell::Pat(Pattern::VariantWith {
                            base,
                            variant: vn,
                            args,
                            ..
                        }) if vn.as_str() == v.as_str()
                            && matches!(
                                &base.kind,
                                ExprKind::Name(en) if en == enum_name
                            ) =>
                        {
                            variant_arg_cells(args, fields.len())
                        }
                        _ => vec![PatCell::Wild; fields.len()],
                    };
                    let nprev: Vec<Vec<PatCell<'p>>> = prev
                        .iter()
                        .filter_map(|row| {
                            let matched = match &row[0] {
                                PatCell::Wild => {
                                    Some(vec![
                                        PatCell::Wild;
                                        fields.len()
                                    ])
                                }
                                PatCell::Pat(Pattern::Literal(e)) => {
                                    let exact = fields.is_empty()
                                        && matches!(
                                            member_variant(e),
                                            Some((en, vn))
                                                if en == enum_name
                                                    && vn
                                                        == v.as_str()
                                        );
                                    let same = match c0 {
                                        PatCell::Pat(
                                            Pattern::Literal(c),
                                        ) if member_variant(c)
                                            .is_none()
                                            && member_variant(e)
                                                .is_none() =>
                                        {
                                            pattern_text(c)
                                                == pattern_text(e)
                                        }
                                        _ => false,
                                    };
                                    if exact || same {
                                        Some(vec![
                                            PatCell::Wild;
                                            fields.len()
                                        ])
                                    } else {
                                        None
                                    }
                                }
                                PatCell::Pat(Pattern::VariantWith {
                                    base,
                                    variant: vn,
                                    args,
                                    ..
                                }) => {
                                    if vn.as_str() == v.as_str()
                                        && matches!(
                                            &base.kind,
                                            ExprKind::Name(en)
                                                if en == enum_name
                                        )
                                    {
                                        Some(variant_arg_cells(
                                            args,
                                            fields.len(),
                                        ))
                                    } else {
                                        None
                                    }
                                }
                                PatCell::Pat(_) => None,
                            }?;
                            let mut out = matched;
                            out.extend_from_slice(&row[1..]);
                            Some(out)
                        })
                        .collect();
                    let mut cand = c_fields;
                    cand.extend_from_slice(c_rest);
                    let mut ntypes = fields;
                    ntypes.extend_from_slice(rest_types);
                    if !self.cells_cover(&ntypes, &cand, &nprev) {
                        return false;
                    }
                }
                true
            }
            Ty::Data(name, args) => {
                let Some(info) = self.types.get(name) else {
                    return false;
                };
                let subst: HashMap<String, Ty> = info
                    .generics
                    .iter()
                    .cloned()
                    .zip(args.iter().cloned())
                    .collect();
                let fields: Vec<(String, Ty)> = info
                    .fields
                    .iter()
                    .map(|(n, t, _)| {
                        (n.clone(), Self::substitute(t, &subst))
                    })
                    .collect();
                let c_fields: Vec<PatCell<'p>> = match c0 {
                    PatCell::Pat(Pattern::Record {
                        name: pname,
                        fields: pfields,
                        ..
                    }) if pname == name => {
                        record_pattern_cells(pfields, &fields)
                    }
                    _ => vec![PatCell::Wild; fields.len()],
                };
                let nprev: Vec<Vec<PatCell<'p>>> = prev
                    .iter()
                    .filter_map(|row| {
                        let cells = match &row[0] {
                            PatCell::Wild => {
                                Some(vec![
                                    PatCell::Wild;
                                    fields.len()
                                ])
                            }
                            PatCell::Pat(Pattern::Record {
                                name: pname,
                                fields: pfields,
                                ..
                            }) if pname == name => Some(
                                record_pattern_cells(pfields, &fields),
                            ),
                            PatCell::Pat(Pattern::Literal(e)) => {
                                match c0 {
                                    PatCell::Pat(
                                        Pattern::Literal(c),
                                    ) if pattern_text(c)
                                        == pattern_text(e) =>
                                    {
                                        Some(vec![
                                            PatCell::Wild;
                                            fields.len()
                                        ])
                                    }
                                    _ => None,
                                }
                            }
                            _ => None,
                        }?;
                        let mut out = cells;
                        out.extend_from_slice(&row[1..]);
                        Some(out)
                    })
                    .collect();
                let mut cand = c_fields;
                cand.extend_from_slice(c_rest);
                let mut ntypes: Vec<Ty> = fields
                    .iter()
                    .map(|(_, t)| t.clone())
                    .collect();
                ntypes.extend_from_slice(rest_types);
                self.cells_cover(&ntypes, &cand, &nprev)
            }
            _ => {
                if matches!(c0, PatCell::Wild) {
                    let nprev: Vec<Vec<PatCell<'p>>> = prev
                        .iter()
                        .filter(|row| {
                            matches!(row[0], PatCell::Wild)
                        })
                        .map(|row| row[1..].to_vec())
                        .collect();
                    if nprev.is_empty() {
                        return false;
                    }
                    self.cells_cover(rest_types, c_rest, &nprev)
                } else {
                    let PatCell::Pat(cp) = c0 else {
                        unreachable!()
                    };
                    let ctext = cell_text(cp);
                    let nprev: Vec<Vec<PatCell<'p>>> = prev
                        .iter()
                        .filter_map(|row| match &row[0] {
                            PatCell::Wild => {
                                Some(row[1..].to_vec())
                            }
                            PatCell::Pat(pp) => (cell_text(pp)
                                == ctext)
                                .then(|| row[1..].to_vec()),
                        })
                        .collect();
                    if nprev.is_empty() {
                        return false;
                    }
                    self.cells_cover(rest_types, c_rest, &nprev)
                }
            }
        }
    }

    fn variant_row<'p>(
        &self,
        pattern: &'p Pattern,
        enum_name: &str,
        variant: &str,
        fields: usize,
    ) -> Option<Vec<PatCell<'p>>> {
        match pattern {
            Pattern::Wildcard | Pattern::Bind { .. } => {
                Some(vec![PatCell::Wild; fields])
            }
            Pattern::Literal(e) => {
                let (en, vn) = member_variant(e)?;
                (en == enum_name
                    && vn == variant
                    && fields == 0)
                    .then(Vec::new)
            }
            Pattern::VariantWith {
                base,
                variant: vn,
                args,
                ..
            } => {
                if vn.as_str() == variant
                    && matches!(
                        &base.kind,
                        ExprKind::Name(en) if en == enum_name
                    )
                {
                    Some(variant_arg_cells(args, fields))
                } else {
                    None
                }
            }
            _ => None,
        }
    }

    fn variant_covered(
        &self,
        enum_name: &str,
        variant: &str,
        arms: &[&Pattern],
    ) -> bool {
        let fields: Vec<Ty> = self
            .payload(enum_name, variant)
            .map(|fs| fs.iter().map(|(_, t)| t.clone()).collect())
            .unwrap_or_default();
        let candidate = vec![PatCell::Wild; fields.len()];
        let prev: Vec<Vec<PatCell<'_>>> = arms
            .iter()
            .filter_map(|p| {
                self.variant_row(p, enum_name, variant, fields.len())
            })
            .collect();
        self.cells_cover(&fields, &candidate, &prev)
    }

    fn pattern_useful(
        &self,
        ty: &Ty,
        pattern: &Pattern,
        prev: &[&Pattern],
    ) -> bool {
        let candidate = [pat_cell(pattern)];
        let rows: Vec<Vec<PatCell<'_>>> =
            prev.iter().map(|p| vec![pat_cell(p)]).collect();
        !self.cells_cover(
            std::slice::from_ref(ty),
            &candidate,
            &rows,
        )
    }
}

#[cfg(test)]
mod match_tests {
    use super::tests::{diagnostics, errors, fails_with, ok};

    #[test]
    fn a_negative_literal_named_twice_is_dead() {
        fails_with(
            "main() { n as int = -1;
                r as int = match n { -1 => 1, -1 => 2, _ => 0 };
                print(\"{r}\"); }",
            "this arm never runs",
        );
    }

    #[test]
    fn wildcard_is_required() {
        ok("main() { n as int = 1;
            s as string = match n { 1 => \"раз\", _ => \"иначе\" };
                                           print(\"{s}\"); }");
        fails_with(
            "main() { n as int = 1;
                    s as string = match n { 1 => \"раз\" };
                    print(\"{s}\"); }",
            "the match is incomplete",
        );
    }

    #[test]
    fn truth_is_covered_by_its_two_values() {
        ok("main() { f as bool = true;
            n as int = match f { true => 1, false => 2 };
            print(\"{n}\"); }");
        assert_eq!(
            errors(
                "main() { f as bool = true;
                          n as int = match f { true => 1 };
                          print(\"{n}\"); }"
            ),
            ["the match is incomplete: not covered `false`"]
        );
        fails_with(
            "main() { f as bool = true;
                    n as int = match f { true => 1, false => 2,
                                         _ => 3 };
                    print(\"{n}\"); }",
            "never runs",
        );
    }

    #[test]
    fn every_variant_named_leaves_nothing_below() {
        fails_with(
            "enum Phase { Open, Closed }
             main() { s as Phase = Phase::Open;
                    n as int = match s {
                        Phase::Open => 1, Phase::Closed => 2, _ => 3 };
                    print(\"{n}\"); }",
            "never runs",
        );
    }

    #[test]
    fn a_variant_named_twice_is_dead() {
        fails_with(
            "enum Phase { Open, Closed }
             main() { s as Phase = Phase::Open;
                    n as int = match s {
                        Phase::Open => 1, Phase::Open => 3,
                        Phase::Closed => 2 };
                    print(\"{n}\"); }",
            "never runs",
        );
    }

    #[test]
    fn arm_below_wildcard_is_dead() {
        fails_with(
            "main() { n as int = 1;
                    s as string = match n {
                    _ => \"иначе\", 1 => \"раз\" };
                    print(\"{s}\"); }",
            "never runs",
        );
    }

    #[test]
    fn repeated_pattern_is_dead() {
        fails_with(
            "main() { n as int = 1;
                    s as string = match n {
                    1 => \"раз\", 1 => \"ещё\", _ => \"и\" };
                    print(\"{s}\"); }",
            "never runs",
        );
    }

    #[test]
    fn repeated_string_pattern_is_dead() {
        fails_with(
            "main() {
                    s as string = match \"one\" {
                    \"one\" => 1, \"one\" => 2, _ => 3 };
                    print(\"{s}\"); }",
            "never runs",
        );
    }

    #[test]
    fn different_strings_are_both_alive() {
        ok(
            "main() {
                    n as int = match \"one\" {
                    \"one\" => 1, \"two\" => 2, _ => 3 };
                    print(\"{n}\"); }",
        );
    }

    #[test]
    fn substituted_strings_are_not_repeats() {
        ok(
            "main() {
                    a as string = \"one\";
                    b as string = \"one\";
                    n as int = match a {
                    \"{a}\" => 1, \"{b}\" => 2, _ => 3 };
                    print(\"{n}\"); }",
        );
    }

    #[test]
    fn arms_give_one_type() {
        fails_with(
            "main() { n as int = 1;
                    x as int = match n { 1 => 10, _ => \"много\" };
                    print(\"{x}\"); }",
            "arms give different types",
        );
    }

    #[test]
    fn pattern_matches_the_subject_type() {
        fails_with(
            "main() { n as int = 1;
                    s as string = match n {
                    \"раз\" => \"раз\", _ => \"и\" };
                    print(\"{s}\"); }",
            "pattern of type `string`, but the subject is `i64`",
        );
    }

    #[test]
    fn literal_in_the_arm_takes_width_from_the_place() {
        ok(
            "main() { n as int = 1;
            x as i8 = match n { 1 => 127, _ => 0 }; print(\"{x}\"); }",
        );
        fails_with(
            "main() { n as int = 1;
                    x as i8 = match n { 1 => 128, _ => 0 };
                    print(\"{x}\"); }",
            "128 does not fit in `i8`",
        );
    }

    #[test]
    fn a_dash_does_not_stop_the_walk() {
        let said = errors(
            "main() {
                 n as int = 1;
                 s as string = match n {
                     _ => \"что-то\",
                     1 => not_defined_anywhere,
                 };
                 print(\"{s}\");
             }",
        );
        assert!(
            said.iter().any(|e| e.contains("never runs")),
            "{said:?}"
        );
        assert!(
            said.iter().any(|e| e.contains("is not declared")),
            "{said:?}"
        );
    }

    #[test]
    fn a_variant_pattern_is_checked_against_anything() {
        fails_with(
            "enum E { X(n as int) }

             main() {
                 s as string = match 1 {
                     E::X(n) => \"вариант\",
                     _ => \"прочее\",
                 };
                 print(\"{s}\");
             }",
            "pattern about `E`, but the subject is `i64`",
        );
    }

    #[test]
    fn operators_are_refused_in_match_patterns() {
        for (src, need_bar_help) in [
            (
                "main() {
                     n as int = 3;
                     s as string = match n { 1 | 2 => \"a\", _ =>
                     \"b\" };
                     print(s);
                 }",
                true,
            ),
            (
                "const BASE as int = 1;
                 main() {
                     n as int = 2;
                     s as string = match n { BASE + 1 => \"a\", _ =>
                     \"b\" };
                     print(s);
                 }",
                false,
            ),
            (
                "const READY as bool = true;
                 main() {
                     flag as bool = false;
                     s as string = match flag { !READY => \"a\", _ =>
                     \"b\" };
                     print(s);
                 }",
                false,
            ),
        ] {
            let said = diagnostics(src);
            let d = said
                .iter()
                .find(|d| d.code == lang_diagnostics::codes::E7011)
                .expect("E7011");
            if need_bar_help {
                assert!(
                    d.help.iter().any(|h| h.contains("separate")),
                    "{d:?}"
                );
            }
        }
        ok("const NEG as int = -2;
            main() {
                n as int = -1;
                s as string = match n {
                    -1 => \"minus one\",
                    NEG => \"minus two\",
                    _ => \"other\",
                };
                print(s);
            }");
    }

    #[test]
    fn repeated_constant_patterns_are_dead() {
        for patterns in [
            "MAX => 1, MAX => 2, _ => 0",
            "MAX.. => 1, MAX.. => 2, _ => 0",
            "-MAX => 1, -MAX => 2, _ => 0",
        ] {
            let src = format!(
                "const MAX as int = 5;
                 main() {{
                     n as int = 5;
                     s as int = match n {{ {patterns} }};
                     print(\"{{s}}\");
                 }}"
            );
            fails_with(&src, "this arm never runs");
        }
        ok("const MAX as int = 5;
            main() {
                n as int = 5;
                s as int = match n {
                    MAX => 1,
                    5 => 2,
                    -MAX => 3,
                    -5 => 4,
                    _ => 0,
                };
                print(\"{s}\");
            }");
        ok("const MAX as string = \"1\";
            main() {
                t as string = \"1\";
                n as int = match t {
                    MAX => 1,
                    \"1\" => 2,
                    _ => 0,
                };
                print(\"{n}\");
            }");
    }

    #[test]
    fn an_enum_variant_duplicate_is_reported_once() {
        let said = diagnostics(
            "enum Phase { Open, Closed }
             main() {
                 s as Phase = Phase::Open;
                 n as int = match s {
                     Phase::Open => 1,
                     Phase::Open => 2,
                     Phase::Closed => 3,
                 };
                 print(\"{n}\");
             }",
        );
        let dead = said
            .iter()
            .filter(|d| {
                d.code == lang_diagnostics::codes::E7002
            })
            .count();
        assert_eq!(dead, 1, "{said:?}");
    }

    #[test]
    fn enum_payload_bools_are_exhaustive_by_arms() {
        ok("enum E { A(b as bool), B }
            main() {
                e as E = E::B;
                n as int = match e {
                    E::A(true) => 1,
                    E::A(false) => 2,
                    E::B => 3,
                };
                print(\"{n}\");
            }");
        assert_eq!(
            errors(
                "enum E { A(b as bool), B }
                 main() {
                     e as E = E::B;
                     n as int = match e {
                         E::A(true) => 1,
                         E::B => 2,
                     };
                     print(\"{n}\");
                 }"
            ),
            ["the match is incomplete: not covered A"]
        );
    }

    #[test]
    fn nested_enum_payload_is_exhaustive_by_inner_variants() {
        ok("enum Inner { X, Y }
            enum E { A(i as Inner), B }
            main() {
                e as E = E::B;
                n as int = match e {
                    E::A(Inner::X) => 1,
                    E::A(Inner::Y) => 2,
                    E::B => 3,
                };
                print(\"{n}\");
            }");
        assert_eq!(
            errors(
                "enum Inner { X, Y }
                 enum E { A(i as Inner), B }
                 main() {
                     e as E = E::B;
                     n as int = match e {
                         E::A(Inner::X) => 1,
                         E::B => 2,
                     };
                     print(\"{n}\");
                 }"
            ),
            ["the match is incomplete: not covered A"]
        );
    }

    #[test]
    fn multi_argument_payload_is_exhaustive_by_arms() {
        ok("enum E { A(x as bool, y as bool), B }
            main() {
                e as E = E::B;
                n as int = match e {
                    E::A(true, true) => 1,
                    E::A(true, false) => 2,
                    E::A(false, _) => 3,
                    E::B => 4,
                };
                print(\"{n}\");
            }");
        assert_eq!(
            errors(
                "enum E { A(x as bool, y as bool), B }
                 main() {
                     e as E = E::B;
                     n as int = match e {
                         E::A(true, true) => 1,
                         E::A(true, false) => 2,
                         E::A(false, true) => 3,
                         E::B => 4,
                     };
                     print(\"{n}\");
                 }"
            ),
            ["the match is incomplete: not covered A"]
        );
    }

    #[test]
    fn record_payload_is_exhaustive_when_fields_are() {
        ok("struct P { x as bool; y as bool; }
            enum E { A(p as P), B }
            main() {
                e as E = E::B;
                n as int = match e {
                    E::A(P { x = _, y = true }) => 1,
                    E::A(P { x = _, y = false }) => 2,
                    E::B => 3,
                };
                print(\"{n}\");
            }");
        ok("struct P { x as int; y as bool; }
            enum E { A(p as P), B }
            main() {
                e as E = E::B;
                n as int = match e {
                    E::A(P { .. }) => 1,
                    E::B => 2,
                };
                print(\"{n}\");
            }");
        assert_eq!(
            errors(
                "struct P { x as bool; y as bool; }
                 enum E { A(p as P), B }
                 main() {
                     e as E = E::B;
                     n as int = match e {
                         E::A(P { x = true, y = _ }) => 1,
                         E::B => 2,
                     };
                     print(\"{n}\");
                 }"
            ),
            ["the match is incomplete: not covered A"]
        );
    }

    #[test]
    fn duplicate_or_subsumed_nested_variant_arms_are_dead() {
        for arms in [
            "E::A(true) => 1, E::A(true) => 2, \
             E::A(false) => 3, E::B => 4",
            "E::A(_) => 1, E::A(true) => 2, \
             E::A(false) => 3, E::B => 4",
        ] {
            let src = format!(
                "enum E {{ A(b as bool), B }}
                 main() {{
                     e as E = E::B;
                     n as int = match e {{ {arms} }};
                     print(\"{{n}}\");
                 }}"
            );
            fails_with(&src, "this arm never runs");
        }
        let multi = format!(
            "enum E {{ A(x as bool, y as bool), B }}
             main() {{
                 e as E = E::B;
                 n as int = match e {{
                     {} }};
                 print(\"{{n}}\");
             }}",
            "E::A(true, _) => 1, E::A(true, false) => 2, \
             E::A(false, _) => 3, E::B => 4"
        );
        fails_with(&multi, "this arm never runs");
        fails_with(
            "enum Inner { X, Y }
             enum E { A(i as Inner), B }
             main() {
                 e as E = E::B;
                 n as int = match e {
                     E::A(Inner::X) => 1,
                     E::A(Inner::X) => 2,
                     E::A(Inner::Y) => 3,
                     E::B => 4,
                 };
                 print(\"{n}\");
             }",
            "this arm never runs",
        );
        fails_with(
            "struct P { x as int; }
             enum E { A(p as P), B }
             main() {
                 e as E = E::B;
                 n as int = match e {
                     E::A(P { x = 1 }) => 1,
                     E::A(P { x = 1 }) => 2,
                     E::A(_) => 3,
                     E::B => 4,
                 };
                 print(\"{n}\");
             }",
            "this arm never runs",
        );
    }

    #[test]
    fn decimal_range_end_notes_its_overflow_site() {
        let src = "const ZERO as int = 0;
                   main() {
                       d as decimal = 1.0d;
                       n as int = match d { ZERO..1.0d => 1, _ => 0 };
                       print(\"{n}\");
                   }";
        let file = lang_diagnostics::SourceFile::new(0, "проба", src);
        let mut sink = lang_diagnostics::Sink::new();
        let tokens = lang_lexer::Lexer::new(&file, &mut sink).tokenize();
        let program = lang_parser::parse(tokens, &mut sink);
        let checked = super::check_artifact(&program, &mut sink);
        let start = src.find("ZERO..1.0d").unwrap() as u32;
        let end = start + "ZERO..1.0d".len() as u32;
        let site = checked
            .sites
            .entries()
            .iter()
            .find(|s| {
                s.reason == lang_trap::Reason::ArithmeticOverflow
            })
            .expect("место переполнения границы диапазона");
        assert_eq!(site.at, (0, start, end));
    }
}

impl<'a> Checker<'a> {
    fn empty_literal(
        &mut self,
        span: Span,
        expected: Option<&Ty>,
    ) -> Option<Ty> {
        match expected {
            Some(Ty::Optional(_)) => expected.cloned(),
            Some(other) => {
                self.sink.push(
                    Diagnostic::error(
                        codes::E4039,
                        format!(
                            "`{}` has no absence: this field cannot \
                             start empty",
                            other.name()
                        ),
                        span,
                    )
                    .with_label("only a `~T` field can be named so"),
                );
                None
            }
            None => None,
        }
    }
}

impl<'a> Checker<'a> {
    fn entry_condition(&mut self, c: &Expr) {
        if !matches!(self.result, Some(Ty::Optional(_))) {
            let shown = self
                .result
                .as_ref()
                .map(|t| format!("`~{}`", t.name()))
                .unwrap_or_else(|| "`~T`".to_string());
            self.sink.push(
                Diagnostic::error(
                    codes::E6017,
                    "`requires` needs an answer that may be absent",
                    c.span,
                )
                .with_note(
                    "a false condition leaves the call without an \
                     answer",
                )
                .with_help(format!("declare the result as {shown}")),
            );
        }
        let Some(t) = self.expr(c, Some(&Ty::Bool)) else {
            return;
        };
        if let Some(why) = requires_control_flow(c) {
            self.sink.push(
                Diagnostic::error(codes::E6020, why.0, why.1)
                    .with_note(
                        "a `requires` condition must be a single pure \
                         boolean expression",
                    )
                    .with_help(
                        "move exits or blocks into the function body",
                    ),
            );
            return;
        }
        if t != Ty::Bool {
            self.sink.push(
                Diagnostic::error(
                    codes::E4020,
                    format!(
                        "the condition of `requires` gives `bool`, \
                         but this is `{}`",
                        t.name()
                    ),
                    c.span,
                )
                .with_note("compare: `requires(count > 0)`"),
            );
        }
    }
}

fn requires_control_flow(c: &Expr) -> Option<(&'static str, Span)> {
    let mut hit: Option<(&'static str, Span)> = None;
    expr_where(c, &mut |e| {
        hit = match &e.kind {
            ExprKind::OrReturn { .. } => {
                Some(("`.or_return()` is not allowed in \
                       `requires`", e.span))
            }
            ExprKind::MethodCall { name, .. } if name == "or_stop" => {
                Some(("`.or_stop()` is not allowed in \
                       `requires`", e.span))
            }
            ExprKind::Block(_)
            | ExprKind::Arena(_)
            | ExprKind::ChainCall { .. } => {
                Some(("blocks are not allowed in `requires`", e.span))
            }
            _ => None,
        };
        hit.map(|(_, at)| at)
    });
    hit
}

fn requires_panic(
    requires: &[Expr],
    panics: &[Span],
    program: &Program,
    resolution: &Resolution,
) -> Option<Span> {
    let stmts: Vec<Stmt> =
        requires.iter().cloned().map(Stmt::Expr).collect();
    first_abort(&stmts, panics).or_else(|| {
        defaults_in(&stmts, program, resolution)
            .into_iter()
            .find_map(|(d, site)| {
                expr_where(d, &mut |e| {
                    panics.contains(&e.span).then_some(e.span)
                })
                .map(|_| site)
            })
    })
}

fn absent_help(declared: &[(String, Ty)], missing: &[&str]) -> Option<String> {
    let absent: Vec<String> = missing
        .iter()
        .filter(|m| {
            declared
                .iter()
                .any(|(n, t)| n == *m && matches!(t, Ty::Optional(_)))
        })
        .map(|m| format!("`{m}~`"))
        .collect();
    (!absent.is_empty()).then(|| {
        format!("a field left empty is named so: \
                 {}", absent.join(", "))
    })
}

#[cfg(test)]
mod optional_tests {
    use super::tests::{fails_with, ok};

    #[test]
    fn an_absence_needs_a_place_that_tells_its_type() {
        ok("main() { a_from as List<int> = []; a as ~int =
            a_from.first(); n as int = a.or(0); }");
        fails_with(
            "struct B { v as int; } main() { b as B = B { v~ }; }",
            "`i64` has no absence: this field cannot start empty",
        );
    }

    #[test]
    fn optional_is_a_different_type() {
        fails_with(
            "main() { a as ~int = 1; b as int = a; }",
            "`~i64` may be absent where `i64` is required",
        );
        fails_with(
            "main() { a as ~int = 1; b as int = a + 1; }",
            "operands of different types: `~i64` and `i64`",
        );
    }

    #[test]
    fn an_absence_is_not_shown() {
        fails_with(
            "main() { a as ~int = 7; print(\"{a}\"); }",
            "`~i64` may be absent: a string shows a value",
        );
        fails_with(
            "main() { a as ~int = 7; print(a); }",
            "`~i64` may be absent: `print` shows a value",
        );
        ok("main() { a as ~int = 7; n as int = a.or(0);
            print(\"{n}\"); }");
        ok("main() { a_from as List<int> = []; a as ~int =
            a_from.first();
                n as int = a.or_else { print(\"почему: {~}\"); 0 };
                }");
        fails_with(
            "struct Node { next as ~int; }
             main() { n as Node = Node { next = 7 };
                      print(\"{n}\"); }",
            "`Node` may hold an absence",
        );
        fails_with(
            "main() { a as ~int = 7; xs as List<~int> = [a];
                print(\"{xs}\"); }",
            "`List<~i64>` may hold an absence",
        );
    }

    #[test]
    fn a_type_parameter_may_stand_for_an_absence() {
        fails_with(
            "same<T>(a as T) { print(\"{a}\"); }
             main() { same(1); }",
            "`T` may be absent: a string shows a value",
        );
    }

    #[test]
    fn a_value_goes_into_an_optional_by_itself() {
        ok("main() { a as ~string = \"текст\";
            b as string = a.or(\"\"); }");
        fails_with(
            "main() { a as ~int = \"текст\"; }",
            "declared type `~i64`, but the value has type `string`",
        );
        ok("main() { a as ~i8 = 1; b as i8 = a.or(0); }");
        fails_with(
            "main() { a as ~i8 = 300; }",
            "300 does not fit in `i8`",
        );
        fails_with(
            "main() { n as int = 1; a as ~i8 = n; }",
            "declared type `~i8`, but the value has type `i64`",
        );
    }

    #[test]
    fn optionals_nest() {
        ok("main() { a as ~int = 1;
            b as ~(~int) = a; }");
        fails_with(
            "main() { a as ~int = 1; b as ~(~int) = a;
                    c as ~int = b; }",
            "`~(~i64)` may be absent where `~i64` is required",
        );
    }

    #[test]
    fn a_value_goes_into_an_optional_place_with_one_layer() {
        ok("const N as ~int = 1;
            struct P { x as ~int; }
            f(a as ~int) as ~int { return 2; }
            main() {
                a as mut ~i8 = -5;
                a = 7;
                b as ~int = f(3);
                p as P = P { x = 4 };
                nothing as List<int> = [];
                xs as List<~int> = [1, nothing.first(), 3];
            }");
        ok("main() { a_from as List<int> = []; a as ~int =
            a_from.first(); b as ~(~int) = a; }");
    }

    #[test]
    fn two_layers_at_once_are_not_added() {
        fails_with(
            "main() { a as ~(~int) = 5; }",
            "`i64` does not go into `~(~i64)`: only one `~` layer",
        );
        fails_with(
            "f(a as ~(~int)) { } main() { f(1); }",
            "only one `~` layer is added",
        );
    }

    #[test]
    fn match_arms_get_no_layer_of_their_own() {
        fails_with(
            "main() { n as int = 1; none as ~int = 6;
                x as ~int = match n { 1 => 5, _ => none }; }",
            "arms give different types",
        );
        ok("main() { n as int = 1;
            x as ~int = match n { 1 => 5, _ => 6 };
            y as int = x.or(0); }");
    }

    #[test]
    fn a_double_tilde_is_not_a_type() {
        fails_with("main() { a as ~~int = 1; }", "need brackets");
        ok("main() { a as ~((int)) = 1; b as ~int = a; }");
    }

    #[test]
    fn a_chain_obeys_the_same_rules_as_a_pair() {
        fails_with(
            "main() { a as bool = false < true; }",
            "`<` does not order `bool`",
        );
        fails_with(
            "main() { a as bool = false < true < true; }",
            "does not order `bool`",
        );
    }

    #[test]
    fn equality_works_but_order_does_not() {
        ok("main() { a_from as List<int> = []; a as ~int =
            a_from.first(); b as ~int = 1;
            print(\"{a == b}\"); }");
        fails_with(
            "main() { a_from as List<int> = []; a as ~int =
             a_from.first(); b as ~int = 1;
                    print(\"{a < b}\"); }",
            "`<` does not order `~i64`",
        );
        fails_with(
            "main() { print(\"{true < false}\"); }",
            "`<` does not order `bool`",
        );
    }
}

impl<'a> Checker<'a> {
    fn chain_call(
        &mut self,
        base: &Expr,
        op: ChainOp,
        at: Span,
        block: &InlineBlock,
    ) -> Option<Ty> {
        if op == ChainOp::Then
            && let ExprKind::MethodCall {
                base: first,
                name,
                name_span,
                args,
            } = &base.kind
            && name == "with"
        {
            let owner = self.expr(first, None)?;
            let Ty::Optional(a) = &owner else {
                let t = self.method_on(
                    &owner, first, name, *name_span, args, None,
                )?;
                return self.then_step(&t, at, block);
            };
            let b = self.with_other(args, *name_span)?;
            if block.params.len() != 2 {
                self.block_arity(
                    at,
                    "after `.with(...)`, `.then` takes two \
                     parameters: `{ |a, b| ... }`",
                );
                return None;
            }
            let params = [(**a).clone(), b];
            return self.then_result(block, &params);
        }
        let owner = self.expr(base, None)?;
        if op == ChainOp::Then
            && matches!(owner, Ty::Ref(_) | Ty::MutRef(_))
        {
            return self.then_through(&owner, at, block);
        }
        let owner = owner.behind().clone();
        match op {
            ChainOp::Then => self.then_step(&owner, at, block),
            ChainOp::When => {
                let owner = self.when_owner(owner, base);
                let Ty::Optional(inner) = &owner else {
                    unreachable!("wrapped above");
                };
                if block.params.len() != 1 {
                    self.block_arity(
                        at,
                        "`.when` takes a block with one parameter: \
                         `{ |v| ... }`",
                    );
                    return None;
                }
                let params = [(**inner).clone()];
                self.condition_block(block, &params, "when")?;
                Some(owner)
            }
            ChainOp::OrElse => {
                let Ty::Optional(inner) = &owner else {
                    return self.not_optional(&owner, "or_else", at);
                };
                if !block.params.is_empty() {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E4008,
                            "`.or_else` takes a block without \
                             parameters",
                            at,
                        )
                        .with_label("this step")
                        .with_note(
                            "the block runs when there is no value: \
                             there is nothing to name",
                        )
                        .with_help(
                            "show the reason in a string: \
                             `.or_else { \"нет: {~}\" }`",
                        ),
                    );
                    return None;
                }
                self.replacement_block(block, &[], inner)?;
                Some((**inner).clone())
            }
        }
    }

    fn then_step(
        &mut self,
        owner: &Ty,
        at: Span,
        block: &InlineBlock,
    ) -> Option<Ty> {
        let Ty::Optional(inner) = owner else {
            return self.not_optional(owner, "then", at);
        };
        if block.params.len() != 1 {
            self.block_arity(
                at,
                if block.params.len() == 2 {
                    "`.then` with two parameters follows `.with(...)`"
                } else {
                    "`.then` takes a block with one parameter: \
                     `{ |v| ... }`"
                },
            );
            return None;
        }
        self.then_result(block, &[(**inner).clone()])
    }

    fn then_result(
        &mut self,
        block: &InlineBlock,
        params: &[Ty],
    ) -> Option<Ty> {
        let r = self.step_block(block, params, None)?;
        Some(match r {
            Ty::Optional(_) => r,
            other => Ty::Optional(Box::new(other)),
        })
    }

    fn with_other(&mut self, args: &[Expr], at: Span) -> Option<Ty> {
        let [other] = args else {
            self.sink.error(
                codes::E4009,
                "`.with` takes one value".to_string(),
                at,
            );
            return None;
        };
        let t = self.expr(other, None)?;
        let Ty::Optional(b) = t else {
            self.sink.push(
                Diagnostic::error(
                    codes::E4007,
                    format!(
                        "`.with` joins values that may be absent, but \
                         this is `{}`",
                        t.name()
                    ),
                    other.span,
                )
                .with_note(
                    "an ordinary value is passed into the block as it \
                     is",
                ),
            );
            return None;
        };
        Some(*b)
    }

    fn condition_block(
        &mut self,
        block: &InlineBlock,
        params: &[Ty],
        step: &str,
    ) -> Option<()> {
        self.next_frame = Some(Err("the condition has not decided \
                                    yet"));
        let t = self.step_block(block, params, Some(&Ty::Bool))?;
        if t != Ty::Bool {
            self.sink.push(
                Diagnostic::error(
                    codes::E4020,
                    format!(
                        "the block of `.{step}` gives `bool`, but \
                         this is `{}`",
                        t.name()
                    ),
                    block.body.span,
                )
                .with_note(
                    "compare inside the block: `{ |v| v > 0 }`",
                ),
            );
            return None;
        }
        Some(())
    }

    fn search_call(
        &mut self,
        base: &Expr,
        op: SearchOp,
        at: Span,
        whole: Span,
        head: &SearchHead,
    ) -> Option<Ty> {
        let owner = self.expr(base, None)?;
        let item = match (op, &owner) {
            (_, Ty::List(item)) => item,
            (SearchOp::Any | SearchOp::Count, Ty::Ref(inner) | Ty::MutRef(inner)) => {
                if let Ty::List(item) = &**inner {
                    item
                } else {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E4012,
                            format!("`{}` has no search \
                                     `{}`", owner.name(), op.name()),
                            at,
                        )
                        .with_note("a search walks a list"),
                    );
                    return None;
                }
            }
            (SearchOp::Find, Ty::Ref(inner) | Ty::MutRef(inner))
                if matches!(&**inner, Ty::List(_)) =>
            {
                self.sink.push(
                    Diagnostic::error(
                        codes::E5015,
                        "what is behind a reference stays with its \
                         owner",
                        base.span,
                    )
                    .with_note("`find` moves the found element out of \
                                the list")
                    .with_help("use `any` or `count` to inspect \
                                through a reference"),
                );
                return None;
            }
            _ => {
                self.sink.push(
                    Diagnostic::error(
                        codes::E4012,
                        format!("`{}` has no search \
                                 `{}`", owner.name(), op.name()),
                        at,
                    )
                    .with_note("a search walks a list"),
                );
                return None;
            }
        };
        match head {
            SearchHead::Arg(arg) => {
                if let ExprKind::Range { start, end } = &arg.kind {
                    let r =
                        self.range_value(start, end.as_deref(), None, arg.span);
                    if let Some(Ty::Range(w)) = r {
                        self.typed.insert(
                            (arg.span.file, arg.span.start, arg.span.end),
                            Ty::Range(w),
                        );
                        self.same_type(
                            &Some((**item).clone()),
                            &Some(Ty::Int(w)),
                            arg.span,
                        );
                    }
                } else if let ExprKind::Name(name) = &arg.kind
                    && self.lookup(name).is_none()
                {
                    if let Some((refused, generics_empty, params, result)) =
                        self.functions.get(name.as_str()).map(|sig| {
                            (
                                sig.refused,
                                sig.generics.is_empty(),
                                sig.params.clone(),
                                sig.result.clone(),
                            )
                        })
                    {
                        if !refused {
                            let tables = Tables {
                                enums: self.enums,
                                types: self.types,
                                payloads: self.payloads,
                            };
                            let needs_ref = carries_owned(item, &tables);
                            let ok_sig = generics_empty
                                && params.len() == 1
                                && result.as_ref() == Some(&Ty::Bool);
                            let takes_ref = ok_sig
                                && matches!(
                                    &params[0],
                                    Ty::Ref(inner) if **inner == **item
                                );
                            let takes_val = ok_sig && params[0] == **item;
                            if takes_ref || (takes_val && !needs_ref) {
                                let arg_key = (
                                    arg.span.file,
                                    arg.span.start,
                                    arg.span.end,
                                );
                                self.typed
                                    .insert(arg_key, (**item).clone());
                                if takes_ref {
                                    let ref_key = (
                                        arg.span.file,
                                        arg.span.end,
                                        arg.span.end,
                                    );
                                    self.typed.insert(
                                        ref_key,
                                        Ty::Ref(item.clone()),
                                    );
                                }
                                self.typed.insert(
                                    (at.file, at.start, at.end),
                                    Ty::Bool,
                                );
                                self.notes
                                    .predicates
                                    .insert(arg_key, takes_ref);
                                self.notes.sites.note(
                                    at,
                                    Reason::StackLimitExceeded,
                                );
                            } else if takes_val && needs_ref {
                                self.sink.push(
                                    Diagnostic::error(
                                        codes::E4042,
                                        format!(
                                            "predicate `{name}` takes `{}` \
                                             by ownership",
                                            item.name()
                                        ),
                                        arg.span,
                                    )
                                    .with_help(format!(
                                        "use a reference parameter `Ref<{}>` \
                                         so the search does not consume \
                                         elements",
                                        item.name()
                                    )),
                                );
                            } else {
                                let want = if needs_ref {
                                    format!("(Ref<{}>) as
                                             bool", item.name())
                                } else {
                                    format!("({}) as
                                             bool", item.name())
                                };
                                let got = {
                                    let ps: Vec<String> = params
                                        .iter()
                                        .map(Ty::name)
                                        .collect();
                                    let ret = result
                                        .as_ref()
                                        .map_or("unit".to_string(), Ty::name);
                                    format!("({}) as \
                                             {ret}", ps.join(", "))
                                };
                                self.sink.push(Diagnostic::error(
                                    codes::E4042,
                                    format!(
                                        "predicate `{name}` has type \
                                         `{got}`, expected `{want}`"
                                    ),
                                    arg.span,
                                ));
                            }
                        }
                    } else {
                        self.sink.push(
                            Diagnostic::error(
                                codes::E3001,
                                format!("name `{name}` is not \
                                         declared"),
                                arg.span,
                            )
                            .with_help(format!(
                                "to name the current element, use \
                                 `{}[{name}](...)`",
                                op.name()
                            )),
                        );
                    }
                } else {
                    let t = self.expr(arg, Some(item));
                    if let Some(ty) = &t
                        && key_may_overflow(ty, &self.types)
                    {
                        self.notes.sites.note(
                            whole,
                            Reason::ArithmeticOverflow,
                        );
                    }
                    if let Some(actual) = t
                        && !self.takes(&actual, item, arg.span)
                    {
                        self.sink.push(
                            Diagnostic::error(
                                codes::E4001,
                                format!(
                                    "the search rule has type `{}`, \
                                     but the list holds `{}`",
                                    actual.name(),
                                    item.name()
                                ),
                                arg.span,
                            )
                            .with_label(format!(
                                "this is `{}`",
                                actual.name()
                            )),
                        );
                        return None;
                    }
                }
            }
            SearchHead::Pattern { pattern, span } => {
                let key = (span.file, span.start, span.end);
                self.typed.insert(key, (**item).clone());
                self.check_pattern(pattern, Some(item), None, false);
                self.note_pattern_sites(pattern, *span, whole);
            }
            SearchHead::Bind {
                pattern,
                pattern_span,
                cond,
            } => {
                let key = (
                    pattern_span.file,
                    pattern_span.start,
                    pattern_span.end,
                );
                self.typed.insert(key, (**item).clone());
                let bound = self.check_pattern(
                    pattern,
                    Some(item),
                    None,
                    true,
                );
                self.note_pattern_sites(pattern, *pattern_span, whole);
                self.scopes.push(HashMap::new());
                self.bind_pattern_scope(bound, BindKind::StepParam);
                let t = self.expr(cond, Some(&Ty::Bool));
                self.scopes.pop();
                if let Some(t) = t
                    && t != Ty::Bool
                {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E4041,
                            format!(
                                "the condition of `.{}` gives `bool`, \
                                 but this is `{}`",
                                op.name(),
                                t.name()
                            ),
                            cond.span,
                        )
                        .with_note(
                            "compare inside the condition: \
                             `find[v](v > 0)`",
                        ),
                    );
                    return None;
                }
            }
        }
        let answer = match op {
            SearchOp::Find => Ty::Optional(item.clone()),
            SearchOp::Any => Ty::Bool,
            SearchOp::Count => Ty::Int(IntWidth::signed(64)),
        };
        Some(answer)
    }

    fn replacement_block(
        &mut self,
        block: &InlineBlock,
        params: &[Ty],
        want: &Ty,
    ) -> Option<()> {
        self.next_frame = Some(Ok(block.body.span));
        let t = self.step_block(block, params, Some(want))?;
        let tail = match block.body.statements.last() {
            Some(Stmt::Expr(e)) if block.body.tail => Some(e),
            _ => None,
        };
        let at = tail.map_or(block.body.span, |e| e.span);
        if let Some(e) = tail
            && self.static_view(e, &t, want)
        {
            return Some(());
        }
        if !self.takes(&t, want, at) {
            self.sink.push(
                Diagnostic::error(
                    codes::E4001,
                    format!(
                        "the replacement has type `{}`, but `{}` is \
                         needed",
                        t.name(),
                        want.name()
                    ),
                    at,
                )
                .with_label(format!("this is `{}`", t.name())),
            );
            return None;
        }
        Some(())
    }

    fn step_block(
        &mut self,
        block: &InlineBlock,
        params: &[Ty],
        expected: Option<&Ty>,
    ) -> Option<Ty> {
        let frame = self
            .next_frame
            .take()
            .unwrap_or(Err("here the value is present"));
        self.frames.push(frame);
        let value = self.step_body(block, params, expected);
        self.frames.pop();
        value
    }

    fn reason_shown(&mut self, at: Span) {
        match self.frames.last() {
            Some(Ok(frame)) => {
                let frame = *frame;
                self.typed.insert((at.file, at.start, at.end), Ty::Cause);
                self.typed
                    .insert((frame.file, frame.start, frame.start), Ty::Cause);
                self.notes.shown.insert((frame.file, frame.start, frame.end));
            }
            inner => {
                let label = match inner {
                    Some(Err(label)) => *label,
                    _ => "nothing here handles an absence",
                };
                self.sink.push(
                    Diagnostic::error(
                        codes::E4038,
                        "`{~}` shows why a value is absent",
                        at,
                    )
                    .with_label(label)
                    .with_help(
                        "show the reason where the absence is handled: \
                         `.or_else { \"нет: {~}\" }` or the arm `~ =>
                         ...`",
                    ),
                );
            }
        }
    }

    fn step_body(
        &mut self,
        block: &InlineBlock,
        params: &[Ty],
        expected: Option<&Ty>,
    ) -> Option<Ty> {
        let mut seen: Vec<String> = Vec::new();
        for ((name, at), ty) in block.params.iter().zip(params) {
            let key = (at.file, at.start, at.end);
            self.typed.insert(key, ty.clone());
            if seen.contains(name) {
                self.sink.push(
                    Diagnostic::error(
                        codes::E3003,
                        format!("name `{name}` is already bound in \
                                 step"),
                        *at,
                    )
                    .with_note("every step parameter must be \
                                distinct"),
                );
                continue;
            }
            if self.lookup(name).is_some() {
                self.sink.push(
                    Diagnostic::error(
                        codes::E3004,
                        format!("name `{name}` shadows an outer one"),
                        *at,
                    )
                    .with_label("this name hides an outer one")
                    .with_note(
                        "choose another name: a block parameter cannot \
                         use `shadow`",
                    ),
                );
            }
            seen.push(name.clone());
        }
        self.scopes.push(HashMap::new());
        for ((name, _), ty) in block.params.iter().zip(params) {
            self.bind_here(name, ty.clone(), BindKind::StepParam);
        }
        let (rest, tail) = match block.body.statements.split_last() {
            Some((Stmt::Expr(e), rest)) if block.body.tail => {
                (rest, Some(e))
            }
            _ => (&block.body.statements[..], None),
        };
        for st in rest {
            self.statement(st);
        }
        let value = match tail {
            Some(e) => self.expr(e, expected),
            None => Some(Ty::Unit),
        };
        self.scopes.pop();
        value
    }

    fn block_arity(&mut self, at: Span, why: &str) {
        self.sink.push(
            Diagnostic::error(codes::E4008, why.to_string(), at)
                .with_label("this step"),
        );
    }

    fn when_owner(&mut self, owner: Ty, base: &Expr) -> Ty {
        match owner {
            Ty::Optional(_) => owner,
            plain => {
                let wrapped = Ty::Optional(Box::new(plain));
                self.notes.injections.insert(
                    (base.span.file, base.span.start, base.span.end),
                    wrapped.clone(),
                );
                wrapped
            }
        }
    }

    fn not_optional(
        &mut self,
        owner: &Ty,
        step: &str,
        at: Span,
    ) -> Option<Ty> {
        self.sink.push(
            Diagnostic::error(
                codes::E4007,
                format!(
                    "`.{step}` handles a value that may be absent, \
                     but `{}` is always there",
                    owner.name()
                ),
                at,
            )
            .with_note("there is nothing to handle: use the value"),
        );
        None
    }
}

fn resolve_ty(
    ty: &TypeExpr,
    enums: &HashMap<String, Vec<String>>,
    types: &HashMap<String, TypeInfo>,
) -> Option<Ty> {
    resolve_in(ty, enums, types, &[], &[])
}

fn resolve_in(
    ty: &TypeExpr,
    enums: &HashMap<String, Vec<String>>,
    types: &HashMap<String, TypeInfo>,
    generics: &[String],
    scope: &EffectScope,
) -> Option<Ty> {
    let resolve = |inner| {
        resolve_in(inner, enums, types, generics, scope)
    };
    let (name, args) = match &ty.kind {
        TypeExprKind::Named { name, args, .. } => {
            (name.as_str(), args)
        }
        TypeExprKind::Optional(inner) => {
            return Some(Ty::Optional(Box::new(resolve(inner)?)));
        }
        TypeExprKind::Ptr { mutable, inner } => {
            let inner = Box::new(resolve(inner)?);
            return Some(if *mutable {
                Ty::MutPtr(inner)
            } else {
                Ty::Ptr(inner)
            });
        }
        TypeExprKind::Group(inner) => return resolve(inner),
        TypeExprKind::Fn { params, result, contracts } => {
            let params = params.iter().map(resolve).collect::<Option<Vec<_>>>()?;
            let result = match result {
                Some(ty) => Some(Box::new(resolve(ty)?)),
                None => None,
            };
            let spec = ContractSpec::from_effects(
                contracts.as_deref(),
                scope,
            );
            return Some(Ty::Fn(FnType::new(params, result, spec)));
        }
    };
    if !args.is_empty() {
        return match name {
            "Cell" | "Addr" | "std::cell::Addr" => {
                let [inner] = args.as_slice() else { return None };
                let cell = inner.plain_name()?;
                if types.get(cell)?.kind != TypeKind::Cell {
                    return None;
                }
                Some(if name == "Cell" {
                    Ty::Cell(cell.to_string())
                } else {
                    Ty::Addr(cell.to_string())
                })
            }
            "Map" => {
                let [key, value] = args.as_slice() else { return None };
                Some(Ty::Map(Box::new(resolve(key)?), Box::new(resolve(value)?)))
            }
            "Range" | "List" | "Span" | "MutSpan" | "Ref" | "std::Ref"
            | "MutRef" | "std::MutRef" => {
                let [item] = args.as_slice() else { return None };
                let item = resolve(item)?;
                Some(match name {
                    "Range" => match item {
                        Ty::Int(width) => Ty::Range(width),
                        _ => return None,
                    },
                    "List" => Ty::List(Box::new(item)),
                    "Span" => Ty::Span(Box::new(item)),
                    "MutSpan" => Ty::MutSpan(Box::new(item)),
                    "Ref" | "std::Ref" => Ty::Ref(Box::new(item)),
                    _ => Ty::MutRef(Box::new(item)),
                })
            }
            _ => resolve_data(name, args, types, resolve),
        };
    }
    if generics.iter().any(|g| g == name) {
        return Some(Ty::Var(name.to_string()));
    }
    if name == "Arena" {
        return Some(Ty::Arena);
    }
    if name == "Resource" {
        return Some(Ty::Resource);
    }
    if let Some(builtin) = Ty::from_name(name) {
        return Some(builtin);
    }
    if enums.contains_key(name) {
        return Some(Ty::Enum(name.to_string()));
    }
    if types.get(name)?.kind == TypeKind::Cell {
        return Some(Ty::Cell(name.to_string()));
    }
    resolve_data(name, args, types, resolve)
}

fn resolve_data<'a>(
    name: &str,
    args: &'a [TypeExpr],
    types: &HashMap<String, TypeInfo>,
    resolve: impl FnMut(&'a TypeExpr) -> Option<Ty>,
) -> Option<Ty> {
    let info = types.get(name)?;
    if args.len() != info.generics.len() {
        return None;
    }
    let args = args.iter().map(resolve).collect::<Option<_>>()?;
    Some(Ty::Data(name.to_string(), args))
}

impl<'a> Checker<'a> {
    fn or_return(&mut self, base: &Expr, span: Span) -> Option<Ty> {
        let t = self.expr(base, None)?;
        if self.taken_behind(&t, base) {
            return None;
        }
        let Ty::Optional(inner) = t else {
            self.sink.push(
                Diagnostic::error(
                    codes::E4007,
                    format!(
                        "`.or_return()` handles a value that may be \
                         absent, but `{}` is always there",
                        t.name()
                    ),
                    span,
                )
                .with_note(
                    "there is nothing to handle: use the value",
                ),
            );
            return None;
        };
        if !matches!(self.result, Some(Ty::Optional(_))) {
            let has = match &self.result {
                Some(t) => format!("returns `{}`", t.name()),
                None => "returns nothing".to_string(),
            };
            self.sink.push(
                Diagnostic::error(
                    codes::E4006,
                    format!(
                        "`.or_return()` leaves with an empty value, \
                         but the function {has}"
                    ),
                    span,
                )
                .with_note(
                    "an empty value leaves a function that returns \
                     `~T`; here handle it: `.or(...)`",
                ),
            );
            return None;
        }
        Some(*inner)
    }
}

#[cfg(test)]
mod handling_tests {
    use super::tests::{fails_with, ok};

    #[test]
    fn or_return_leaves_with_the_same_absence() {
        ok("g(x as ~string) as ~int { s as string = x.or_return();
                return s.len(); }
            main() { nothing as List<string> = [];
                n as int = g(nothing.first()).or(0); }");
        fails_with(
            "g(x as ~int) { x.or_return(); } main() { }",
            "but the function returns nothing",
        );
        fails_with(
            "f(x as int) as ~int { return x.or_return(); } main() { }",
            "`.or_return()` handles a value that may be absent",
        );
    }

    #[test]
    fn then_gives_exactly_one_layer() {
        ok("half(n as int) as ~int { return n / 2; }
            main() { a as ~int = 8;
                b as ~int = a.then { |v| v + 1 };
                c as ~int = a.then { |v| half(v) };
                d as ~(~int) = c; }");
        fails_with(
            "main() { a as ~int = 8; b as ~(~int) = a.then { |v| 1 }; \
             c as int = a.then { |v| 1 }; }",
            "may be absent where `i64` is required",
        );
    }

    #[test]
    fn generic_substitution_keeps_the_nesting() {
        ok("keep<T>(v as T) as ~T { return v; }
            main() { a as ~int = 5; b as ~(~int) = keep(a); }");
        fails_with(
            "keep<T>(v as T) as ~T { return v; }
             main() { a as ~int = 5; b as ~int = keep(a); }",
            "may be absent where `~i64` is required",
        );
    }

    #[test]
    fn a_step_has_a_fixed_form() {
        fails_with(
            "main() { a as ~int = 1;
                b as ~int = a.then { |x, y| x }; }",
            "`.then` with two parameters follows `.with(...)`",
        );
        fails_with(
            "main() { a as ~int = 1; b as ~int = a.with(a); }",
            "`.with(...)` is followed by `.then { |a, b| ... }`",
        );
        fails_with(
            "main() { a as ~int = 1;
                b as int = a.or_else { |p, q| 0 }; }",
            "`.or_else` takes a block without parameters",
        );
        ok("main() { a as ~int = 1; b as ~int = 2;
            c as ~int = a.with(b).then { |x, y| x + y }; }");
    }

    #[test]
    fn steps_of_absence_ask_an_optional() {
        fails_with(
            "main() { a as int = 1; b as int = a.or(2); }",
            "`.or` handles a value that may be absent, but `i64` is \
             always there",
        );
        fails_with(
            "main() { xs as List<int> = [1]; ys as List<int> = \
             xs.found(); }",
            "`.found` collects values that may be absent",
        );
        ok("main() { a as ~int = 1; nothing as List<int> = [];
            xs as List<~int> = [a, nothing.first()];
            ys as List<int> = xs.found();
            zs as ~List<int> = xs.all(); }");
    }

    #[test]
    fn a_reason_is_shown_not_compared() {
        ok("main() { a_from as List<int> = []; a as ~int =
            a_from.first();
            b as int = a.or_else { print(\"{~}\"); 0 }; }");
        fails_with(
            "main() { a_from as List<int> = []; a as ~int =
             a_from.first();
                b as int = a.or_else { |w| 0 }; }",
            "`.or_else` takes a block without parameters",
        );
        fails_with(
            "same<T>(a as T, b as T) as bool { return a == b; }
             main() {}",
            "`T` cannot be compared",
        );
        ok("same<T: equatable>(a as T, b as T) as bool {
                return a == b; }
            main() {}");
        ok("struct Box<T> { value as T; }
            same<T: equatable>(a as Box<T>, b as Box<T>) as bool {
                return a == b; }
            main() {}");
        ok("struct Tag<T> { n as int; }
            same<T>(a as Tag<T>, b as Tag<T>) as bool {
                return a == b; }
            main() {}");
    }

    #[test]
    fn or_stop_takes_a_string() {
        ok("main() { a as ~int = 1;
            b as int = a.or_stop(\"none\"); }");
        ok("main() { a as ~int = 1; m as string = \"x\";
            b as int = a.or_stop(m); }");
        ok("main() { a as ~int = 1; id as int = 7;
            b as int = a.or_stop(\"нет {id}: {~}\"); }");
        fails_with(
            "main() { a as ~int = 1; b as int = a.or_stop(5); }",
            "`.or_stop` takes a string, but this is `i64`",
        );
    }

    #[test]
    fn steps_belong_to_the_function_effects() {
        fails_with(
            "g(a as ~int) as int (fs) { return a.or_stop(\"x\"); }
             main() { }",
            "effect `panic` is not declared",
        );
        ok("g(a as ~int) as int (fs) { return a.or(1); } main() { }");
        fails_with(
            "g(a as ~int) as ~int (fs) {
                 return a.then { |v| print(\"{v}\"); v }; }
             main() { }",
            "effect `io` is not declared",
        );
    }

    #[test]
    fn arithmetic_questions_keep_the_width() {
        ok("main() { a as i8 = 1; b as ~i8 = a.add(100); }");
        fails_with(
            "main() { a as i8 = 1; b as ~i8 = a.add(200); }",
            "does not fit",
        );
        fails_with(
            "main() { a as f64 = 1.0; b as ~f64 = a.shl(1); }",
            "`.shl` applies only to integers",
        );
        fails_with(
            "main() { a as u8 = 5; b as ~u8 = a.neg(); }",
            "`.neg` does not apply to `u8`",
        );
        ok("f(a as int, b as int) as ~int (fs) { return a.div(b); }
            main() { }");
    }

    #[test]
    fn a_method_of_the_value_is_reached_through_then() {
        fails_with(
            "main() { a as ~string = \"x\"; n as int = a.len(); }",
            "`~string` may be absent: `len` belongs to its value",
        );
    }
}

pub struct TypeInfo {
    kind: TypeKind,
    generics: Vec<String>,
    fields: Vec<(String, Ty, bool)>,
    make: Option<Vec<Ty>>,
    make_leaves: bool,
    methods: HashMap<String, MethodSig>,
    defaults: Vec<String>,
    refused: Vec<String>,
}

pub struct MethodSig {
    params: Vec<Ty>,
    result: Option<Ty>,
    writes: bool,
    atomic: bool,
}

fn is_builtin_type(name: &str) -> bool {
    Ty::from_name(name).is_some()
        || matches!(
            name,
            "List"
                | "Map"
                | "Outcome"
                | "Cell"
                | "Addr"
                | "Span"
                | "MutSpan"
                | "Ref"
                | "MutRef"
                | "Arena"
                | "Resource"
        )
}

fn collect_types(
    program: &Program,
    enums: &HashMap<String, Vec<String>>,
    sink: &mut Sink,
) -> HashMap<String, TypeInfo> {
    let named =
        program.types.iter().map(|d| (&d.name, d.name_span)).chain(
            program.enums.iter().map(|e| (&e.name, e.name_span)),
        );
    for (name, at) in named {
        if is_builtin_type(name.rsplit("::").next().unwrap_or(name)) {
            sink.push(
                Diagnostic::error(
                    codes::E3006,
                    format!("`{name}` is a built-in type"),
                    at,
                )
                .with_label("this name is reserved")
                .with_note("choose another name"),
            );
        }
    }

    let mut known: HashMap<String, TypeInfo> = HashMap::new();
    let mut names: BTreeSet<_> = program
        .enums
        .iter()
        .map(|e| (e.name_span.file, &e.name))
        .collect();
    for d in &program.types {
        if !names.insert((d.name_span.file, &d.name)) {
            sink.error(
                codes::E3002,
                format!("`{}` is already declared", d.name),
                d.name_span,
            );
            continue;
        }
        known.insert(
            d.name.clone(),
            TypeInfo {
                kind: d.kind,
                generics: d
                    .generics
                    .iter()
                    .map(|(g, _)| g.clone())
                    .collect(),
                fields: Vec::new(),
                make: None,
                make_leaves: false,
                methods: HashMap::new(),
                defaults: Vec::new(),
                refused: Vec::new(),
            },
        );
    }

    for d in &program.types {
        let own: Vec<String> =
            d.generics.iter().map(|(g, _)| g.clone()).collect();
        let mut fields: Vec<(String, Ty, bool)> = Vec::new();
        let mut refused: Vec<String> = Vec::new();
        for f in &d.fields {
            if fields.iter().any(|(name, _, _)| *name == f.name) {
                sink.error(
                    codes::E3003,
                    format!("`{}` is already declared", f.name),
                    f.name_span,
                );
                continue;
            }
            match resolve_in(&f.ty, enums, &known, &own, &[]) {
                Some(t) => fields.push((f.name.clone(), t, f.is_mut)),
                None => {
                    sink.error(
                        codes::E4002,
                        format!("unknown type `{}`", f.ty),
                        f.ty.span,
                    );
                    refused.push(f.name.clone());
                }
            }
        }

        let make = d.make.as_ref().map(|m| {
            m.params
                .iter()
                .map(|p| {
                    resolve_in(&p.ty, enums, &known, &own, &[])
                        .unwrap_or(Ty::Unit)
                })
                .collect()
        });

        let mut methods: HashMap<String, MethodSig> = HashMap::new();
        for m in &d.methods {
            if methods.contains_key(&m.name) {
                sink.error(
                    codes::E3003,
                    format!("method `{}` is already declared", m.name),
                    m.name_span,
                );
                continue;
            }
            if m.writes && d.kind == TypeKind::Struct {
                sink.push(
                    Diagnostic::error(
                        codes::E5005,
                        format!(
                            "method `{}` is marked `mut`, but `{}` \
                                 is a value",
                            m.name, d.name
                        ),
                        m.name_span,
                    )
                    .with_note(
                        "a method of a value only reads it: return a \
                         new value, or make the type an `entity`",
                    ),
                );
            }
            let params = m
                .params
                .iter()
                .map(|p| {
                    resolve_in(&p.ty, enums, &known, &own, &[])
                        .unwrap_or(Ty::Unit)
                })
                .collect();
            let result = m.result.as_ref().and_then(|name| {
                resolve_in(name, enums, &known, &own, &[])
            });
            methods.insert(
                m.name.clone(),
                MethodSig {
                    params,
                    result,
                    writes: m.writes,
                    atomic: m.atomic,
                },
            );
        }

        if let Some(info) = known.get_mut(&d.name) {
            info.fields = fields;
            info.refused = refused;
            info.make = make;
            info.make_leaves = d
                .make
                .as_ref()
                .and_then(|m| m.result.as_ref())
                .is_some_and(|r| matches!(r.kind, TypeExprKind::Optional(_)));
            info.methods = methods;
            info.defaults = d
                .fields
                .iter()
                .filter(|f| f.default.is_some())
                .map(|f| f.name.clone())
                .collect();
        }
    }
    known
}

fn refuse_value_rings(
    program: &Program,
    types: &HashMap<String, TypeInfo>,
    payloads: &HashMap<String, Vec<(String, Ty)>>,
    sink: &mut Sink,
) {
    let records = program.types.iter().filter_map(|d| {
        let t = types.get(&d.name)?;
        (t.kind == TypeKind::Struct).then_some(())?;
        let own = d.fields.iter().filter_map(|f| {
            let (_, ty, _) =
                t.fields.iter().find(|(n, _, _)| *n == f.name)?;
            Some((ty.clone(), f.ty.span))
        });
        Some((&d.name, own.collect::<Vec<_>>()))
    });
    let variants = program.enums.iter().map(|e| {
        let own = e.variants.iter().flat_map(|v| {
            let data = payloads.get(&format!("{}.{}", e.name, v.name));
            v.fields.iter().filter_map(move |f| {
                let found = data?.iter().find(|(n, _)| *n == f.name);
                Some((found?.1.clone(), f.ty.span))
            })
        });
        (&e.name, own.collect::<Vec<_>>())
    });
    for (name, fields) in records.chain(variants) {
        let mut walk = RingWalk::default();
        let back = fields.iter().find(|(ty, _)| {
            leads_back(ty, name, types, payloads, &mut walk)
        });
        if let Some((_, at)) = back {
            sink.push(
                Diagnostic::error(
                    codes::E4036,
                    format!(
                        "`{name}` lies in itself by value: such a \
                         value has no size"
                    ),
                    *at,
                )
                .with_label(format!("this field holds `{name}` again"))
                .with_help(
                    "keep the inner one apart from the value: behind \
                     `~` or in a list",
                ),
            );
        }
    }
}

fn refuse_default_rings(program: &Program, sink: &mut Sink) {
    let mut nodes: Vec<(&str, &str, &Expr)> = Vec::new();
    for d in &program.types {
        for f in &d.fields {
            if let Some(def) = &f.default {
                nodes.push((&d.name, &f.name, def));
            }
        }
    }
    let edges: Vec<Vec<usize>> = nodes
        .iter()
        .map(|(_, _, def)| {
            let mut building = Vec::new();
            expr_where(def, &mut |e| {
                built(e, e.span, None, &mut building);
                None
            });
            let mut to = Vec::new();
            for (ty, written, _, by_call) in building {
                let found = program.types.iter().find(|d| d.name == ty);
                let Some(d) = found else { continue };
                if by_call && d.make.is_some() {
                    continue;
                }
                to.extend(nodes.iter().enumerate().filter_map(
                    |(i, (t, f, _))| {
                        (*t == ty && !written.iter().any(|w| w == f))
                            .then_some(i)
                    },
                ));
            }
            to
        })
        .collect();
    let mut state = vec![0u8; nodes.len()];
    let mut path: Vec<usize> = Vec::new();
    let name = |i: usize| format!("`{}.{}`", nodes[i].0, nodes[i].1);
    let mut refuse = |ring: &[usize]| {
        let (ty, field, def) = nodes[ring[0]];
        let chain: Vec<String> =
            ring.iter().chain(&ring[..1]).map(|&i| name(i)).collect();
        sink.push(
            Diagnostic::error(
                codes::E4040,
                format!(
                    "the default of `{ty}.{field}` builds itself \
                     again: the value never ends"
                ),
                def.span,
            )
            .with_note(format!("defaults: {}", chain.join(" → ")))
            .with_help(
                "write the field in the inner literal, and its \
                 default is not taken",
            ),
        );
    };
    for start in 0..nodes.len() {
        if state[start] == 0 {
            default_ring(start, &edges, &mut state, &mut path, &mut refuse);
        }
    }
}

fn default_ring(
    at: usize,
    edges: &[Vec<usize>],
    state: &mut [u8],
    path: &mut Vec<usize>,
    found: &mut dyn FnMut(&[usize]),
) {
    state[at] = 1;
    path.push(at);
    for &next in &edges[at] {
        if state[next] == 1 {
            let from = path.iter().position(|&i| i == next).unwrap_or(0);
            found(&path[from..]);
        } else if state[next] == 0 {
            default_ring(next, edges, state, path, found);
        }
    }
    path.pop();
    state[at] = 2;
}

#[derive(Default)]
struct RingWalk {
    seen: Vec<Ty>,
    path: Vec<String>,
}

fn leads_back(
    ty: &Ty,
    name: &str,
    types: &HashMap<String, TypeInfo>,
    payloads: &HashMap<String, Vec<(String, Ty)>>,
    walk: &mut RingWalk,
) -> bool {
    let (now, inner): (&String, Vec<Ty>) = match ty {
        Ty::Data(n, args) => {
            let Some(t) = types.get(n) else {
                return false;
            };
            if t.kind != TypeKind::Struct {
                return false;
            }
            let bound = bind_of(&t.generics, args);
            let fields = t.fields.iter();
            let held =
                fields.map(|f| Checker::substitute(&f.1, &bound));
            (n, held.collect())
        }
        Ty::Enum(n) => {
            let head = format!("{n}.");
            let data =
                payloads.iter().filter(|(k, _)| k.starts_with(&head));
            let held = data.flat_map(|(_, v)| v.iter().map(|f| &f.1));
            (n, held.cloned().collect())
        }
        _ => return false,
    };
    if now == name {
        return true;
    }
    if walk.seen.contains(ty) || walk.path.contains(now) {
        return false;
    }
    walk.seen.push(ty.clone());
    walk.path.push(now.clone());
    let found = inner
        .iter()
        .any(|t| leads_back(t, name, types, payloads, walk));
    walk.path.pop();
    found
}

impl<'a> Checker<'a> {
    fn struct_lit(
        &mut self,
        name: &str,
        explicit: &[TypeExpr],
        written: &[(String, Span, Expr)],
        span: Span,
        expected: Option<&Ty>,
    ) -> Option<Ty> {
        self.note_unset(written, name);
        let Some(info) = self.types.get(name) else {
            self.sink.error(
                codes::E4002,
                format!("unknown type `{name}`"),
                span,
            );
            for (_, _, value) in written {
                self.expr(value, None);
            }
            return None;
        };
        let answer = std::mem::take(&mut self.answering)
            && self.making.as_deref() == Some(name);
        if info.make.is_some() && !answer {
            self.sink.push(
                Diagnostic::error(
                    codes::E4034,
                    format!(
                        "`{name}` has a constructor: it is not built \
                             with a literal"
                    ),
                    span,
                )
                .with_note(format!(
                    "it is built with a call: `{name}(...)`"
                )),
            );
            return None;
        }
        let own = info.generics.clone();
        if !explicit.is_empty() && explicit.len() != own.len() {
            self.type_arity(name, own.len(), explicit, span, false);
            for (_, _, value) in written {
                self.expr(value, None);
            }
            return None;
        }
        let from_place = if explicit.is_empty() {
            let place = expected.map(|t| match t {
                Ty::Optional(inner) => inner.as_ref(),
                other => other,
            });
            match place {
                Some(Ty::Data(want, args))
                    if want == name && args.len() == own.len() =>
                {
                    Some(args.clone())
                }
                _ => None,
            }
        } else {
            None
        };
        let declared: Vec<(String, Ty)> = info
            .fields
            .iter()
            .map(|(n, t, _)| (n.clone(), t.clone()))
            .collect();
        let optional = info.defaults.clone();
        let mut bound: HashMap<String, Ty> = HashMap::new();
        let mut said: Vec<usize> = Vec::new();
        if !explicit.is_empty() {
            if !self.explicit_bound(explicit, &own, &mut bound) {
                for (_, _, value) in written {
                    self.expr(value, None);
                }
                return None;
            }
        } else if let Some(args) = &from_place {
            for (g, a) in own.iter().zip(args.iter()) {
                bound.insert(g.clone(), a.clone());
            }
        } else if !own.is_empty() {
            for (i, (field, at, value)) in written.iter().enumerate() {
                let Some((_, want)) =
                    declared.iter().find(|(n, _)| n == field)
                else {
                    continue;
                };
                let before = self.sink.error_count();
                if let Some(actual) = self.expr(value, None) {
                    self.bind_vars(want, &actual, &mut bound, *at);
                }
                if self.sink.error_count() > before {
                    said.push(i);
                }
            }
        }
        let declared: Vec<(String, Ty)> = declared
            .iter()
            .map(|(n, t)| (n.clone(), Self::substitute(t, &bound)))
            .collect();

        let mut seen: Vec<&str> = Vec::new();
        for (i, (field, field_span, value)) in
            written.iter().enumerate()
        {
            match declared.iter().find(|(n, _)| n == field) {
                Some((_, want)) => {
                    if seen.contains(&field.as_str()) {
                        self.sink.error(
                            codes::E4014,
                            format!("field `{field}` is named twice"),
                            *field_span,
                        );
                    }
                    seen.push(field);
                    if said.contains(&i) {
                        continue;
                    }
                    if let Some(actual) =
                        self.expr(value, Some(want))
                    {
                        if !self.takes(&actual, want, value.span) {
                            self.sink.push(
                                Diagnostic::error(
                                    codes::E4001,
                                    format!(
                                        "field `{field}` of type \
                                             `{}` is assigned `{}`",
                                        want.name(),
                                        actual.name()
                                    ),
                                    value.span,
                                )
                                .with_note(
                                    "the language has no implicit \
                                            conversions",
                                ),
                            );
                        }
                    }
                }
                None if info.refused.contains(field) => {
                    self.expr(value, None);
                }
                None => {
                    self.sink.error(
                        codes::E4010,
                        format!("`{name}` has no field `{field}`"),
                        *field_span,
                    );
                    self.expr(value, None);
                }
            }
        }

        let missing: Vec<&str> = declared
            .iter()
            .map(|(n, _)| n.as_str())
            .filter(|n| {
                !seen.contains(n) && !optional.iter().any(|d| d == n)
            })
            .collect();
        if !missing.is_empty() {
            let mut said = Diagnostic::error(
                codes::E4013,
                format!("unnamed fields: {}", missing.join(", ")),
                span,
            )
            .with_note("every field without a default must be named");
            if let Some(help) = absent_help(&declared, &missing) {
                said = said.with_help(help);
            }
            self.sink.push(said);
        }
        let args: Vec<Ty> = own
            .iter()
            .map(|g| {
                bound.get(g).cloned().unwrap_or(Ty::Var(g.clone()))
            })
            .collect();
        if let Some(g) = own.iter().find(|g| !bound.contains_key(*g)) {
            if said.is_empty() {
                self.sink.push(
                    Diagnostic::error(
                        codes::E4004,
                        format!("nothing to infer `{g}` from"),
                        span,
                    )
                    .with_note(
                        "declare the type or name a field that shows \
                         it",
                    ),
                );
            }
            return None;
        }
        Some(Ty::Data(name.to_string(), args))
    }

    fn field_ty(
        &mut self,
        base: &Ty,
        name: &str,
        span: Span,
    ) -> Option<(Ty, bool)> {
        let base = base.behind();
        if let Ty::Cell(cell) | Ty::Addr(cell) = base {
            self.sink.push(
                Diagnostic::error(
                    codes::E5013,
                    format!("field `{name}` lives inside `{cell}`"),
                    span,
                )
                .with_note(
                    "from outside, a cell is spoken to with a \
                    message",
                ),
            );
            return None;
        }
        if matches!(base, Ty::Span(_) | Ty::MutSpan(_)) {
            if name == "len" {
                return Some((Ty::Int(IntWidth::signed(64)), false));
            }
            self.sink.push(
                Diagnostic::error(
                    codes::E4010,
                    format!("`{}` has no field `{name}`", base.name()),
                    span,
                )
                .with_note("there is one: `len`"),
            );
            return None;
        }
        let Ty::Data(type_name, args) = base else {
            self.sink.push(
                Diagnostic::error(
                    codes::E4010,
                    format!("`{}` has no fields", base.name()),
                    span,
                )
                .with_note("fields exist on `struct` and `entity`"),
            );
            return None;
        };
        let info = self.types.get(type_name)?;
        let bound = bind_of(&info.generics, args);
        match info.fields.iter().find(|(n, _, _)| n == name) {
            Some((_, t, is_mut)) => {
                Some((Self::substitute(t, &bound), *is_mut))
            }
            None if info.refused.iter().any(|n| n == name) => None,
            None => {
                let all: Vec<&str> = info
                    .fields
                    .iter()
                    .map(|(n, _, _)| n.as_str())
                    .collect();
                self.sink.push(
                    Diagnostic::error(
                        codes::E4010,
                        format!("`{type_name}` has no field `{name}`"),
                        span,
                    )
                    .with_note(format!("one of: {}", all.join(", "))),
                );
                None
            }
        }
    }
}
impl<'a> Checker<'a> {
    fn walk_path(
        &mut self,
        mut current: Ty,
        path: &[Step],
        root_span: Span,
        root_ty: Ty,
        ends: &[Span],
    ) -> Option<Ty> {
        self.typed.insert(
            (root_span.file, root_span.start, root_span.end),
            root_ty,
        );
        for (i, step) in path.iter().enumerate() {
            let end = ends.get(i).copied().unwrap_or_else(|| step.span());
            let (field, span) = match step {
                Step::Index(at) => {
                    let list = matches!(current, Ty::List(_));
                    let map_key = matches!(current, Ty::Map(_, _));
                    let comparison_fault = match &current {
                        Ty::Map(key, _) => decimal_comparison(
                            key,
                            self.types,
                            self.payloads,
                        ),
                        _ => false,
                    };
                    current =
                        self.item_at(&current, at, at.span, false)?;
                    let prefix = root_span.to(end);
                    if list {
                        self.panics.push(at.span);
                        self.question_panics.push(at.span);
                        self.notes
                            .sites
                            .note(prefix, Reason::IndexOutOfBounds);
                    } else if comparison_fault {
                        self.panics.push(at.span);
                        self.notes
                            .sites
                            .note(prefix, Reason::ArithmeticOverflow);
                    }
                    if map_key {
                        self.notes
                            .sites
                            .note(prefix, Reason::KeyNotFound);
                    }
                    self.typed.insert(
                        (prefix.file, prefix.start, prefix.end),
                        current.clone(),
                    );
                    continue;
                }
                Step::Field(field, span) => (field, span),
            };
            let (ty, field_mut) =
                self.field_ty(&current, field, *span)?;
            if !field_mut {
                self.sink.push(
                    Diagnostic::error(
                        codes::E5005,
                        format!(
                            "field `{field}` cannot be written: \
                                 declared without `mut`"
                        ),
                        *span,
                    )
                    .with_note(
                        "if it must change, write `as mut` on the \
                                field",
                    ),
                );
            }
            current = ty;
            let prefix = root_span.to(end);
            self.typed.insert(
                (prefix.file, prefix.start, prefix.end),
                current.clone(),
            );
        }
        Some(current)
    }
}

#[cfg(test)]
mod data_tests {
    use super::tests::{fails_with, ok};

    const POINT: &str = "struct Point { x as mut int; y as int; }
                         ";

    #[test]
    fn a_literal_names_every_field() {
        ok(&format!(
            "{POINT}main() {{ p as Point = Point {{ x = 1, y = 2 }};
                     print(\"{{p.x}}\"); }}"
        ));
        ok(&format!(
            "{POINT}main() {{ p as Point = Point {{ y = 2, x = 1 }};
                     print(\"{{p.y}}\"); }}"
        ));
        fails_with(
            &format!(
                "{POINT}main() {{ p as Point = Point {{ x = 1 }}; }}"
            ),
            "unnamed fields: y",
        );
        fails_with(
            &format!(
                "{POINT}main() {{ p as Point = Point {{
                             x = 1, y = 2, z = 3 }}; }}"
            ),
            "has no field `z`",
        );
        fails_with(
            &format!(
                "{POINT}main() {{ p as Point = Point {{
                             x = 1, x = 2, y = 3 }}; }}"
            ),
            "is named twice",
        );
    }

    #[test]
    fn a_field_keeps_its_type() {
        fails_with(
            &format!(
                "{POINT}main() {{ p as Point = Point {{
                             x = \"раз\", y = 2 }}; }}"
            ),
            "is assigned `string`",
        );
    }

    #[test]
    fn writing_a_field_needs_mut_twice() {
        ok(&format!(
            "{POINT}main() {{ p as mut Point = Point {{
                     x = 1, y = 2 }};
                     p.x = 9; print(\"{{p.x}}\"); }}"
        ));
        fails_with(
            &format!(
                "{POINT}main() {{ p as Point = Point {{
                             x = 1, y = 2 }};
                            p.x = 9; }}"
            ),
            "`p` cannot be written",
        );
        fails_with(
            &format!(
                "{POINT}main() {{
                             p as mut Point = Point {{ x = 1, y = 2 }};
                            p.y = 9; }}"
            ),
            "field `y` cannot be written",
        );
    }

    #[test]
    fn a_name_that_is_a_type_is_not_a_value() {
        fails_with(
            &format!("{POINT}main() {{ print(\"{{Point.x}}\"); }}"),
            "`Point` is a type, not a value",
        );
        fails_with(
            "main() { p as int = 1; print(\"{p.x}\"); }",
            "`i64` has no fields",
        );
    }

    #[test]
    fn a_type_name_is_taken_once() {
        fails_with(
            "struct A { x as int; }
                    entity A { x as int; }
                    main() { }",
            "is already declared",
        );
        fails_with(
            "struct A { x as int; x as int; }
                    main() { }",
            "is already declared",
        );
    }

    #[test]
    fn a_built_in_type_name_is_taken() {
        fails_with(
            "struct int { v as i64; }
                    main() { }",
            "`int` is a built-in type",
        );
        fails_with(
            "entity List { v as int; }
                    main() { }",
            "`List` is a built-in type",
        );
        fails_with(
            "enum string { A }
                    main() { }",
            "`string` is a built-in type",
        );
        ok("main() { string as int = 1; print(\"{string}\"); }");
    }

    #[test]
    fn a_field_may_hold_another_type() {
        ok("struct Inner { n as int; }
            struct Outer { inner as Inner; }
            main() { o as Outer = Outer { inner = Inner { n = 1 } };
                     print(\"{o.inner.n}\"); }");
    }

    #[test]
    fn a_path_asks_permission_at_every_step() {
        const NEST: &str = "struct Inner { n as mut int; }
                            struct Outer { inner as mut Inner; }
                            ";
        ok(&format!(
            "{NEST}main() {{ o as mut Outer = Outer {{
                     inner = Inner {{ n = 1 }} }};
                     o.inner.n = 9; print(\"{{o.inner.n}}\"); }}"
        ));
        fails_with(
            "struct Inner { n as int; }
                    struct Outer { inner as mut Inner; }
                    main() { o as mut Outer = Outer { inner = Inner {
                    n = 1 } };
                             o.inner.n = 9; }",
            "field `n` cannot be written",
        );
        fails_with(
            "struct Inner { n as mut int; }
                    struct Outer { inner as Inner; }
                    main() { o as mut Outer = Outer { inner = Inner {
                    n = 1 } };
                             o.inner.n = 9; }",
            "field `inner` cannot be written",
        );
        fails_with(
            &format!(
                "{NEST}main() {{ o as mut Outer = Outer {{
                             inner = Inner {{ n = 1 }} }};
                            o.inner.missing = 9; }}"
            ),
            "has no field",
        );
    }

    #[test]
    fn a_type_does_not_lie_in_itself() {
        let ring = "lies in itself by value";
        fails_with("struct Node { next as Node; } main() { }", ring);
        fails_with(
            "struct A { b as B; } struct B { a as A; } main() { }",
            ring,
        );
        fails_with(
            "struct Box<T> { v as T; } struct Node { b as Box<Node>; }
             main() { }",
            ring,
        );
        ok("struct Node { next as ~Node; } main() { }");
        ok("struct Tree { kids as List<Tree>; } main() { }");
        ok("entity Item { next as ~Item; }
            struct Link { to as Item; } main() { }");
    }

    #[test]
    fn a_field_default_does_not_build_itself() {
        let ring = "builds itself again";
        fails_with(
            "struct Node { next as ~Node = Node {}; } main() { }",
            ring,
        );
        fails_with(
            "struct A { next as ~B = B {}; }
             struct B { next as ~A = A {}; } main() { }",
            ring,
        );
        fails_with(
            "struct Node { next as ~Node = match false {
                 true => Node {}, false => Node { next~ } }; }
             main() { }",
            ring,
        );
        ok("struct Node { next as ~Node = Node { next~ };
                tag as string = \"x\"; }
            main() { n as Node = Node {}; print(n.tag); }");
    }
}

impl<'a> Checker<'a> {
    fn variant_path(
        &mut self,
        base: &Expr,
        name: &str,
        at: Span,
        path: bool,
    ) -> Option<()> {
        let ExprKind::Name(head) = &base.kind else {
            return Some(());
        };
        let variant = self.lookup(head).is_none()
            && self
                .enums
                .get(head)
                .is_some_and(|vs| vs.iter().any(|v| v == name));
        if !path && variant {
            self.sink.push(
                Diagnostic::error(
                    codes::E2015,
                    format!("`{head}.{name}` was removed"),
                    at,
                )
                .with_label("this form is not in the language")
                .with_note(format!(
                    "a variant is named with `::`: `{head}::{name}`"
                )),
            );
        }
        let an_enum = self.lookup(head).is_none()
            && self.enums.contains_key(head);
        if path && !an_enum {
            self.sink.push(
                Diagnostic::error(
                    codes::E4011,
                    format!("`{head}::{name}` names no variant"),
                    at,
                )
                .with_note(
                    "`::` names a variant of an enum or a function of \
                     a module; a field is read with a dot"
                        .to_string(),
                ),
            );
            return None;
        }
        Some(())
    }

    fn member(
        &mut self,
        base: &Expr,
        name: &str,
        span: Span,
    ) -> Option<Ty> {
        if let ExprKind::Name(head) = &base.kind {
            if self.types.contains_key(head.as_str())
                && self.lookup(head).is_none()
            {
                self.sink.error(
                    codes::E4033,
                    format!("`{head}` is a type, not a value"),
                    base.span,
                );
                return None;
            }
        }
        if let ExprKind::Name(head) = &base.kind {
            if let Some(variants) = self.enums.get(head) {
                if variants.iter().any(|v| v == name) {
                    if self.payload(head, name).is_some() {
                        self.sink.push(
                            Diagnostic::error(
                                codes::E4011,
                                format!("variant `{name}` needs data"),
                                span,
                            )
                            .with_note(
                                format!(
                                    "it is built with named fields: \
                                 `{head}::{name} {{ ... }}`"
                                ),
                            ),
                        );
                        return None;
                    }
                    return Some(Ty::Enum(head.clone()));
                }
                self.sink.push(
                    Diagnostic::error(
                        codes::E4011,
                        format!("`{head}` has no variant `{name}`"),
                        span,
                    )
                    .with_note(format!(
                        "one of: {}",
                        variants.join(", ")
                    )),
                );
                return None;
            }
        }
        let t = self.expr(base, None)?;
        self.field_ty(&t, name, span).map(|(ty, _)| ty)
    }

    fn maybe_built(&self, name: &str, built: Ty) -> Ty {
        let leaves = self
            .types
            .get(name)
            .is_some_and(|t| t.make_leaves);
        if leaves {
            Ty::Optional(Box::new(built))
        } else {
            built
        }
    }

    fn bind_here(&mut self, name: &str, ty: Ty, kind: BindKind) {
        self.scopes.last_mut().expect("scope exists").insert(
            name.to_string(),
            Binding {
                ty,
                is_mut: false,
                kind,
            },
        );
    }

    fn branch(&mut self, statements: &[Stmt]) {
        self.scopes.push(HashMap::new());
        for s in statements {
            self.statement(s);
        }
        self.scopes.pop();
    }
}

impl<'a> Checker<'a> {
    fn build(
        &mut self,
        name: &str,
        explicit: &[TypeExpr],
        args: &[Expr],
        span: Span,
        expected: Option<&Ty>,
    ) -> Option<Ty> {
        let area = self
            .types
            .get(name)
            .is_some_and(|t| t.kind == TypeKind::Cell);
        if area {
            self.sink.push(
                Diagnostic::error(
                    codes::E6016,
                    format!(
                        "`{name}` is a cell: it is not built with a \
                             call"
                    ),
                    span,
                )
                .with_note("a cell is created with `create`"),
            );
            for a in args {
                self.expr(a, None);
            }
            return Some(Ty::Cell(name.to_string()));
        }
        let Some(params) =
            self.types.get(name).and_then(|t| t.make.clone())
        else {
            self.sink.push(
                Diagnostic::error(
                    codes::E4011,
                    format!("`{name}` has no constructor"),
                    span,
                )
                .with_note(
                    "a value is built with a literal: `Name { field \
                                = value }`",
                ),
            );
            for a in args {
                self.expr(a, None);
            }
            return if explicit.is_empty() {
                Some(Ty::Data(name.to_string(), Vec::new()))
            } else {
                None
            };
        };
        let own = self
            .types
            .get(name)
            .map(|t| t.generics.clone())
            .unwrap_or_default();
        if !explicit.is_empty() && explicit.len() != own.len() {
            self.type_arity(name, own.len(), explicit, span, false);
            for a in args {
                self.expr(a, None);
            }
            return None;
        }
        let mut bound: HashMap<String, Ty> = HashMap::new();
        let mut said: Vec<usize> = Vec::new();
        if !own.is_empty() {
            if explicit.is_empty() {
                said = self.bind_args(args, &params, &mut bound);
                let place = expected.map(|t| match t {
                    Ty::Optional(inner) => inner.behind(),
                    other => other.behind(),
                });
                if let Some(Ty::Data(found, args)) = place
                    && found == name
                    && args.len() == own.len()
                {
                    for (g, a) in own.iter().zip(args.iter()) {
                        if !bound.contains_key(g) {
                            bound.insert(g.clone(), a.clone());
                        }
                    }
                }
                let unbound = own.iter().find(|g| !bound.contains_key(*g));
                if let Some(g) = unbound.filter(|_| said.is_empty()) {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E4004,
                            format!("nothing to infer `{g}` from"),
                            span,
                        )
                        .with_note(
                            "a type parameter is inferred from the \
                                construction arguments",
                        ),
                    );
                }
            } else if !self.explicit_bound(explicit, &own, &mut bound)
            {
                for a in args {
                    self.expr(a, None);
                }
                return None;
            }
        }
        let params: Vec<Ty> = params
            .iter()
            .map(|t| Self::substitute(t, &bound))
            .collect();
        if args.len() != params.len() {
            self.sink.error(
                codes::E4009,
                format!(
                    "wrong number of arguments to build `{name}`: \
                    expected {}, passed {}",
                    params.len(),
                    args.len()
                ),
                span,
            );
        }
        for (i, (a, want)) in
            args.iter().zip(params.iter()).enumerate()
        {
            if !said.contains(&i) {
                self.arguments(
                    std::slice::from_ref(a),
                    std::slice::from_ref(want),
                );
            }
        }
        let unbound = own.iter().any(|g| !bound.contains_key(g));
        if !said.is_empty() || unbound {
            return None;
        }
        if !own.is_empty() {
            let got = own
                .iter()
                .map(|g| (g.clone(), bound[g].clone()))
                .collect();
            self.notes.instances.insert(
                (span.file, span.start, span.end),
                (name.to_string(), got),
            );
        }
        let args: Vec<Ty> = own
            .iter()
            .map(|g| {
                bound.get(g).cloned().unwrap_or(Ty::Var(g.clone()))
            })
            .collect();
        let built = Ty::Data(name.to_string(), args);
        Some(self.maybe_built(name, built))
    }

    fn maybe(
        &mut self,
        base: &Expr,
        name: &str,
        name_span: Span,
    ) -> Option<Ty> {
        let owner = self.expr(base, None)?;
        if self.taken_behind(&owner, base) {
            return None;
        }
        let Ty::Optional(inner) = owner else {
            self.sink.push(
                Diagnostic::error(
                    codes::E4007,
                    format!(
                        "`?.` asks a `~T`, but this is `{}`",
                        owner.name()
                    ),
                    base.span,
                )
                .with_note("an ordinary value is read with `.`"),
            );
            return None;
        };
        const HIDDEN: &str = "?";
        let receiver = Expr {
            kind: ExprKind::Name(HIDDEN.to_string()),
            span: Span::new(
                base.span.file,
                base.span.end,
                base.span.end,
            ),
        };
        self.scopes.push(HashMap::from([(
            HIDDEN.to_string(),
            Binding {
                ty: (*inner).clone(),
                is_mut: false,
                kind: BindKind::Other,
            },
        )]));
        let got = self.member(&receiver, name, name_span);
        self.scopes.pop();
        Some(match got? {
            got @ (Ty::Optional(_) | Ty::Unit) => got,
            other => Ty::Optional(Box::new(other)),
        })
    }

    fn method_call(
        &mut self,
        base: &Expr,
        name: &str,
        span: Span,
        args: &[Expr],
        expected: Option<&Ty>,
        whole: Span,
    ) -> Option<Ty> {
        let owner = self.expr(base, None)?;
        let own = matches!(owner.behind(), Ty::Data(n, _)
            if self.types.contains_key(n.as_str()));
        if let Ty::Data(ty, _) = owner.behind()
            && self.types.get(ty)
                .and_then(|info| info.methods.get(name))
                .is_some_and(|method| method.atomic)
        {
            self.notes.sites.note(whole, Reason::CellStopped);
        }
        if own
            && matches!(
                name,
                "len" | "copy" | "ref" | "mut_ref" | "push" | "or"
            )
        {
            self.notes.sites.note(whole, Reason::StackLimitExceeded);
        }
        if let Ty::Map(key, _) = owner.behind() {
            if key_may_overflow(key, &self.types) {
                self.notes
                    .sites
                    .note(whole, Reason::ArithmeticOverflow);
            }
        }
        if let Some(plain) = name.strip_suffix('~') {
            self.undoable_change(&owner, base, plain, span);
            let got =
                self.method_on(&owner, base, plain, span, args, expected);
            self.method_instance(&owner, plain, whole);
            return got;
        }
        self.plain_change(&owner, base, name, span);
        let got =
            self.method_on(&owner, base, name, span, args, expected);
        self.method_instance(&owner, name, whole);
        got
    }

    fn undoable_change(
        &mut self,
        owner: &Ty,
        base: &Expr,
        plain: &str,
        span: Span,
    ) {
        let known = matches!(
            (owner.behind(), plain),
            (Ty::List(_), "push") | (Ty::Map(_, _), "put")
        );
        if !known {
            self.sink.push(
                Diagnostic::error(
                    codes::E5027,
                    format!("`{plain}~` is not a change the compiler \
                             can undo"),
                    span,
                )
                .with_note(
                    "the compiler undoes `push~` on a list and `put~` on \
                     a map",
                ),
            );
            return;
        }
        if !matches!(self.result, Some(Ty::Optional(_))) {
            self.sink.push(
                Diagnostic::error(
                    codes::E5026,
                    format!(
                        "`{plain}~` is undone on an absence, but the \
                         function has no `~` answer"
                    ),
                    span,
                )
                .with_help(format!(
                    "give the function a `~T` answer, or write \
                     `{plain}`"
                )),
            );
        }
        if plain == "put" && self.loops > 0 {
            self.sink.push(
                Diagnostic::error(
                    codes::E5025,
                    "`put~` inside a loop: each write would need its own \
                     old value",
                    span,
                )
                .with_help(
                    "put the loop into its own function with a `~` \
                     answer, or write the map after the last step that \
                     may be absent",
                ),
            );
        }
        if let Some(place) = self.method_place(base) {
            let place = self.canonical_place(&place);
            if !self.undoable.iter().any(|(p, _)| *p == place) {
                self.undoable.push((place, span));
            }
        }
        let start = (span.file, span.start, span.start);
        let end = (span.file, span.end, span.end);
        self.typed.insert(start, Ty::Int(IntWidth::signed(64)));
        if let Ty::Map(_, value) = owner.behind() {
            self.typed.insert(end, Ty::Optional(value.clone()));
        }
    }

    fn plain_change(
        &mut self,
        owner: &Ty,
        base: &Expr,
        name: &str,
        span: Span,
    ) {
        if self.undoable.is_empty() {
            return;
        }
        let writes = match owner.behind() {
            Ty::List(_) => matches!(name, "push" | "pop"),
            Ty::Map(_, _) => name == "put",
            Ty::Data(t, _) => self
                .types
                .get(t)
                .and_then(|i| i.methods.get(name))
                .is_some_and(|m| m.writes),
            _ => false,
        };
        if !writes {
            return;
        }
        let Some(place) = self.method_place(base) else {
            return;
        };
        self.changed_after_undoable(&place, span);
    }

    fn passed_for_change(&mut self, e: &Expr) {
        if self.undoable.is_empty() {
            return;
        }
        let ExprKind::Call { callee, args, .. } = &e.kind else {
            return;
        };
        let Some(sig) = self.functions.get(callee.as_str()) else {
            return;
        };
        let params = sig.params.clone();
        for (a, p) in args.iter().zip(params) {
            if !matches!(p, Ty::MutRef(_) | Ty::MutPtr(_)) {
                continue;
            }
            if let Some(place) = place_words(a) {
                self.changed_after_undoable(&place, a.span);
            }
        }
    }

    fn method_place(&self, e: &Expr) -> Option<String> {
        match &e.kind {
            ExprKind::Unary {
                op: UnOp::Deref,
                value,
            } => self.method_place(value),
            _ => place_words(e),
        }
    }

    fn canonical_place(&self, place: &str) -> String {
        let mut cur = place.to_string();
        for _ in 0..16 {
            let head = cur.split('.').next().unwrap_or("").to_string();
            let Some(next) = self.mut_aliases.get(&head) else {
                break;
            };
            let next = format!("{next}{}", &cur[head.len()..]);
            if next == cur {
                break;
            }
            cur = next;
        }
        cur
    }

    fn mut_alias(&self, value: &Expr, declared: &Ty) -> Option<String> {
        match &value.kind {
            ExprKind::MethodCall {
                base, name, args, ..
            } if args.is_empty() && name == "mut_ref" => {
                let place = self.method_place(base)?;
                Some(self.canonical_place(&place))
            }
            ExprKind::Unary {
                op: UnOp::AddrMut,
                value,
            } => {
                let place = self.method_place(value)?;
                Some(self.canonical_place(&place))
            }
            ExprKind::Name(_)
            | ExprKind::Unary {
                op: UnOp::Deref, ..
            } if matches!(declared, Ty::MutRef(_) | Ty::MutPtr(_)) => {
                let place = self.method_place(value)?;
                Some(self.canonical_place(&place))
            }
            _ => None,
        }
    }

    fn changed_after_undoable(&mut self, place: &str, span: Span) {
        let place = &self.canonical_place(place);
        let hit = self.undoable.iter().find(|(p, _)| {
            p == place
                || place.starts_with(&format!("{p}."))
                || p.starts_with(&format!("{place}."))
        });
        let Some((undone, at)) = hit.cloned() else {
            return;
        };
        self.sink.push(
            Diagnostic::error(
                codes::E5024,
                format!(
                    "`{undone}` changes without `~` after an undoable \
                     change"
                ),
                span,
            )
            .with_place(at, "undone on an absence from here on")
            .with_note("on an absence this change would be undone too")
            .with_help(
                "make it undoable as well, or make it before the \
                 first undoable change",
            ),
        );
    }

    fn method_instance(&mut self, owner: &Ty, name: &str, at: Span) {
        let owner = match owner {
            Ty::Ref(t) | Ty::MutRef(t) => t.as_ref(),
            t => t,
        };
        let Ty::Data(type_name, args) = owner else {
            return;
        };
        let Some(info) = self.types.get(type_name) else {
            return;
        };
        if args.is_empty() || !info.methods.contains_key(name) {
            return;
        }
        let got = info.generics.iter().cloned().zip(args.clone());
        self.notes.instances.insert(
            (at.file, at.start, at.end),
            (format!("{type_name}.{name}"), got.collect()),
        );
    }

    fn copyable(&self, ty: &Ty) -> bool {
        capabilities::has_capability(
            ty,
            Capability::Copyable,
            &cap_env(&self.caps),
            &self.tables(),
        )
    }

    fn missing_copyable(&self, ty: &Ty) -> Option<String> {
        capabilities::missing(
            ty,
            Capability::Copyable,
            &cap_env(&self.caps),
            &self.tables(),
        )
    }

    fn refuse_copy(&mut self, copy: &Ty, owner: &Ty, span: Span) {
        let Some(name) = self.missing_copyable(copy) else {
            self.deep_copy_refused(owner, span);
            return;
        };
        self.sink.push(
            Diagnostic::error(
                codes::E5016,
                format!(
                    "`{}` is copied in one word, and `{name}` is not \
                     copyable",
                    copy.name()
                ),
                span,
            )
            .with_note(format!(
                "declare the parameter as `<{name}: copyable>`"
            )),
        );
    }

    fn deep_copy_refused(&mut self, owner: &Ty, span: Span) {
        if reaches(owner, self.types, self.payloads, &|t| {
            matches!(t, Ty::Data(n, _) if self.types.get(n)
                .is_some_and(|i| i.kind == TypeKind::Entity))
        }) {
            self.sink.push(
                Diagnostic::error(
                    codes::E5016,
                    format!(
                        "`{}` holds an object: an object has no copy",
                        owner.name()
                    ),
                    span,
                )
                .with_help(
                    "build a new object with its constructor, or look \
                     through a reference",
                ),
            );
            return;
        }
        let ring = Checker::ring_in(
            owner,
            self.types,
            self.payloads,
            &mut Vec::new(),
        );
        if let Some(ring) = ring {
            let said = if owner.name() == ring {
                format!("`{ring}` holds a `{ring}` inside")
            } else {
                format!(
                    "`{}` holds `{ring}`, and `{ring}` holds a \
                     `{ring}` inside",
                    owner.name()
                )
            };
            self.sink.push(
                Diagnostic::error(
                    codes::E5016,
                    format!("{said}: one word would copy every link"),
                    span,
                )
                .with_help(
                    "look at it through a reference, or build a new \
                     value from its parts",
                ),
            );
            return;
        }
        let closure = reaches(owner, self.types, self.payloads, &|t| {
            matches!(t, Ty::Fn(sig) if !sig.has("no_capture"))
        });
        self.sink.push(
            Diagnostic::error(
                codes::E5016,
                format!(
                    "`{}` holds storage of its own: one word would \
                     copy all of it",
                    owner.name()
                ),
                span,
            )
            .with_help(if closure {
                "walk the container and rebuild it; a closure with \
                 captures has no `.copy()`"
            } else {
                "copy the inner strings, lists and maps by name, \
                 each with its own `.copy()`"
            }),
        );
    }

    fn inline(&self, ty: &Ty, seen: &mut Vec<String>) -> bool {
        match ty {
            Ty::Fn(sig) => sig.has("no_capture"),
            Ty::Str | Ty::List(_) | Ty::Map(_, _) | Ty::Var(_) => false,
            Ty::Arena | Ty::Span(_) | Ty::MutSpan(_) | Ty::Cell(_) => {
                false
            }
            Ty::Optional(inner) => self.inline(inner, seen),
            Ty::Data(name, args) => {
                let Some(t) = self.types.get(name) else {
                    return false;
                };
                if t.kind == TypeKind::Entity {
                    return false;
                }
                if t.kind != TypeKind::Struct {
                    return true;
                }
                let whole = ty.name();
                if seen.contains(&whole) {
                    return false;
                }
                seen.push(whole);
                let bound = bind_of(&t.generics, args);
                let all = t.fields.iter().all(|(_, f, _)| {
                    self.inline(&Checker::substitute(f, &bound), seen)
                });
                seen.pop();
                all
            }
            Ty::Enum(name) => {
                if seen.contains(name) {
                    return false;
                }
                seen.push(name.clone());
                let head = format!("{name}.");
                let fields: Vec<Ty> = self
                    .payloads
                    .iter()
                    .filter(|(k, _)| k.starts_with(&head))
                    .flat_map(|(_, v)| {
                        v.iter().map(|(_, t)| t.clone())
                    })
                    .collect();
                let all = fields.iter().all(|f| self.inline(f, seen));
                seen.pop();
                all
            }
            _ => true,
        }
    }

    pub(crate) fn ring_in(
        ty: &Ty,
        types: &HashMap<String, TypeInfo>,
        payloads: &HashMap<String, Vec<(String, Ty)>>,
        seen: &mut Vec<String>,
    ) -> Option<String> {
        let (name, fields): (String, Vec<Ty>) = match ty {
            Ty::Optional(t) | Ty::List(t) => {
                return Checker::ring_in(t, types, payloads, seen);
            }
            Ty::Map(k, v) => {
                return Checker::ring_in(k, types, payloads, seen)
                    .or_else(|| {
                        Checker::ring_in(v, types, payloads, seen)
                    });
            }
            Ty::Data(name, args) => {
                let t = types.get(name)?;
                if t.kind != TypeKind::Struct {
                    return None;
                }
                let bound = bind_of(&t.generics, args);
                let fields = t
                    .fields
                    .iter()
                    .map(|(_, f, _)| Checker::substitute(f, &bound))
                    .collect();
                (name.clone(), fields)
            }
            Ty::Enum(name) => {
                let head = format!("{name}.");
                let fields = payloads
                    .iter()
                    .filter(|(k, _)| k.starts_with(&head))
                    .flat_map(|(_, v)| {
                        v.iter().map(|(_, t)| t.clone())
                    })
                    .collect();
                (name.clone(), fields)
            }
            _ => return None,
        };
        if seen.contains(&name) {
            return Some(name);
        }
        seen.push(name);
        let found = fields
            .iter()
            .find_map(|f| Checker::ring_in(f, types, payloads, seen));
        seen.pop();
        found
    }

    fn has_copy(&self, owner: &Ty) -> bool {
        match owner {
            Ty::Str | Ty::Fn(_) => true,
            Ty::Data(name, _) => self.types.get(name).is_some_and(|t| {
                t.kind == TypeKind::Struct
                    && !t.methods.contains_key("copy")
            }),
            Ty::Enum(_) => true,
            Ty::Optional(inner) => {
                !matches!(
                    **inner,
                    Ty::Data(_, _)
                        | Ty::Cell(_)
                        | Ty::Ptr(_)
                        | Ty::MutPtr(_)
                ) || self.has_copy(inner)
            }
            _ => false,
        }
    }

    fn viewed_answer(&self, through: bool, item: &Ty, got: Ty) -> Ty {
        if !through || self.inline(item, &mut Vec::new()) {
            return got;
        }
        Ty::Optional(Box::new(Ty::Ref(Box::new(item.clone()))))
    }

    fn method_on(
        &mut self,
        owner: &Ty,
        base: &Expr,
        name: &str,
        span: Span,
        args: &[Expr],
        expected: Option<&Ty>,
    ) -> Option<Ty> {
        if matches!(name, "ref" | "mut_ref") && args.is_empty() {
            self.ref_outside(name, span);
            return None;
        }
        let readonly = matches!(owner, Ty::Ref(_));
        let through = matches!(owner, Ty::Ref(_) | Ty::MutRef(_));
        let owner = owner.behind().clone();
        if name == "copy" && args.is_empty() && self.has_copy(&owner) {
            let own = match &owner {
                Ty::Optional(inner) => inner.as_ref(),
                other => other,
            };
            if *own != Ty::Str && !self.copyable(&owner) {
                self.refuse_copy(&owner, &owner, span);
                return None;
            }
            return Some(owner);
        }
        if let Ty::Optional(inner) = &owner {
            let inner = (**inner).clone();
            return self
                .optional_method(&owner, &inner, name, span, args);
        }
        let own = match &owner {
            Ty::Data(type_name, _) => self
                .types
                .get(type_name)
                .is_some_and(|info| info.methods.contains_key(name)),
            _ => false,
        };
        if !own && matches!(name, "or" | "or_stop" | "with") {
            return self.not_optional(&owner, name, span);
        }
        if let Ty::List(item) = &owner {
            let item = (**item).clone();
            if name == "pop" && readonly {
                self.sink.push(
                    Diagnostic::error(
                        codes::E5015,
                        "what is behind a reference stays with its \
                         owner",
                        base.span,
                    )
                    .with_note(
                        "`pop` moves the last element out of the list",
                    )
                    .with_help(
                        "take the list itself as `mut`, or read it \
                         with `.at(...)`",
                    ),
                );
                return None;
            }
            let got = self.list_method(&item, name, span, args, base)?;
            let query = matches!(name, "first" | "last" | "at");
            return Some(self.viewed_answer(through && query, &item, got));
        }
        if let Ty::Map(key, value) = &owner {
            let (key, value) = ((**key).clone(), (**value).clone());
            let got = self
                .map_method(&key, &value, name, span, args, base)?;
            if !through
                && name == "get"
                && !self.inline(&value, &mut Vec::new())
            {
                self.sink.push(
                    Diagnostic::error(
                        codes::E5028,
                        format!(
                            "getting `{}` from a map takes the whole \
                             map",
                            value.name()
                        ),
                        span,
                    )
                    .with_label(
                        "this `.get` would move the element out",
                    )
                    .with_help(
                        "take a view with `.ref()` first and call \
                         `.get(...)` on it",
                    ),
                );
                return None;
            }
            let query = name == "get";
            return Some(self.viewed_answer(through && query, &value, got));
        }
        if let Ty::Cell(cell) = &owner {
            if name == "copy" && args.is_empty() {
                self.sink.push(
                    Diagnostic::error(
                        codes::E4012,
                        format!(
                            "`Cell<{cell}>` cannot be copied: a cell \
                             has one owner"
                        ),
                        span,
                    )
                    .with_note(format!(
                        "take a copyable address with `&c` \
                         (`Addr<{cell}>`)"
                    )),
                );
                return None;
            }
        }
        if let Ty::Cell(cell) | Ty::Addr(cell) = &owner {
            self.sink.push(
                Diagnostic::error(
                    codes::E6012,
                    format!("`{name}` is a handler of `{cell}`"),
                    span,
                )
                .with_note(
                    "it is not called from outside: it works inside \
                     its cell",
                ),
            );
            return None;
        }
        if matches!(owner, Ty::Arena | Ty::Span(_) | Ty::MutSpan(_)) {
            return self
                .arena_method(&owner, name, span, args, expected);
        }
        if owner.is_number() {
            return self.arith_method(&owner, name, span, args);
        }
        if owner == Ty::Str {
            if name == "len" && args.is_empty() {
                return Some(Ty::Int(IntWidth::signed(64)));
            }
            self.sink.push(
                Diagnostic::error(
                    codes::E4012,
                    format!("`string` has no method `{name}`"),
                    span,
                )
                .with_note("there are two: `len()` and `copy()`"),
            );
            return None;
        }
        let Ty::Data(type_name, type_args) = &owner else {
            self.sink.push(
                Diagnostic::error(
                    codes::E4012,
                    format!("`{}` has no methods", owner.name()),
                    span,
                )
                .with_note(
                    "methods exist on lists, maps, `struct` and \
`entity`",
                ),
            );
            return None;
        };
        let Some(info) = self.types.get(type_name) else {
            return None;
        };
        let Some(sig) = info.methods.get(name) else {
            let mut all: Vec<&str> =
                info.methods.keys().map(|k| k.as_str()).collect();
            all.sort_unstable();
            self.sink.push(
                Diagnostic::error(
                    codes::E4012,
                    format!("`{type_name}` has no method `{name}`"),
                    span,
                )
                .with_note(if all.is_empty() {
                    "it has no methods at all".to_string()
                } else {
                    format!("one of: {}", all.join(", "))
                }),
            );
            return None;
        };
        let bound = bind_of(&info.generics, type_args);
        let params: Vec<Ty> = sig
            .params
            .iter()
            .map(|t| Self::substitute(t, &bound))
            .collect();
        let result =
            sig.result.as_ref().map(|t| Self::substitute(t, &bound));
        let writes = sig.writes;

        if writes && !self.writable(base) {
            let mut root = base;
            while let ExprKind::Member { base, .. }
            | ExprKind::Index { base, .. } = &root.kind
            {
                root = base;
            }
            let whom = match &root.kind {
                ExprKind::Name(n) => format!("`{n}`"),
                ExprKind::Call { .. }
                | ExprKind::MethodCall { .. } => {
                    "a call result".to_string()
                }
                _ => "the receiver".to_string(),
            };
            let (why, note) = self.not_writable(base);
            self.sink.push(
                Diagnostic::error(
                    codes::E5005,
                    format!(
                        "`{name}` changes its receiver, but {whom} \
                         {why}"
                    ),
                    base.span,
                )
                .with_note(note),
            );
        }
        if args.len() != params.len() {
            self.sink.error(
                codes::E4009,
                format!(
                    "wrong number of arguments for `{name}`: \
                    expected {}, passed {}",
                    params.len(),
                    args.len()
                ),
                span,
            );
        }
        self.arguments(args, &params);
        Some(result.unwrap_or(Ty::Unit))
    }

    fn arguments(&mut self, args: &[Expr], params: &[Ty]) {
        self.arguments_by(args, params, false);
    }

    fn read_arguments(&mut self, args: &[Expr], params: &[Ty]) {
        self.arguments_by(args, params, true);
    }

    fn arguments_by(
        &mut self,
        args: &[Expr],
        params: &[Ty],
        reads: bool,
    ) {
        for (a, want) in args.iter().zip(params.iter()) {
            if let Some(actual) = self.expr(a, Some(want)) {
                let actual = if reads {
                    actual.behind().clone()
                } else {
                    actual
                };
                if !self.takes(&actual, want, a.span) {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E4001,
                            format!(
                                "argument of type `{}`, but `{}` is \
                                    needed",
                                actual.name(),
                                want.name()
                            ),
                            a.span,
                        )
                        .with_note(
                            "the language has no implicit conversions",
                        ),
                    );
                }
            }
        }
    }

    fn writable(&mut self, place: &Expr) -> bool {
        match &place.kind {
            ExprKind::Index { base, .. } => self.writable(base),
            ExprKind::Name(name) => self.lookup(name).is_some_and(|b| {
                b.is_mut || matches!(b.ty, Ty::MutRef(_))
            }),
            ExprKind::Unary {
                op: UnOp::Deref,
                value,
            } => {
                let key = (
                    value.span.file,
                    value.span.start,
                    value.span.end,
                );
                let ty = self
                    .typed
                    .get(&key)
                    .cloned()
                    .or_else(|| self.expr(value, None));
                matches!(ty, Some(Ty::MutPtr(_)))
            }
            ExprKind::Member { base, name, .. } => {
                if !self.writable(base) {
                    return false;
                }
                let key =
                    (base.span.file, base.span.start, base.span.end);
                let Some(owner) = self
                    .typed
                    .get(&key)
                    .cloned()
                    .or_else(|| self.expr(base, None))
                else {
                    return false;
                };
                let Ty::Data(type_name, _) = owner.behind().clone()
                else {
                    return false;
                };
                self.types
                    .get(&type_name)
                    .and_then(|t| {
                        t.fields.iter().find(|(n, _, _)| n == name)
                    })
                    .is_some_and(|(_, _, is_mut)| *is_mut)
            }
            _ => false,
        }
    }

    fn tables(&self) -> Tables<'_> {
        Tables {
            enums: self.enums,
            types: self.types,
            payloads: self.payloads,
        }
    }

    fn cell_callback_type(&mut self, ty: &Ty, span: Span) -> bool {
        if !reaches_with_growth(ty, self.types, self.payloads, false, &|t| {
            matches!(t, Ty::Fn(sig) if !sig.has("no_capture"))
        }) {
            return true;
        }
        self.sink.push(
            Diagnostic::error(
                codes::E5010,
                format!("`{}` holds a function that may \
                         capture", ty.name()),
                span,
            )
            .with_note("a cell can keep or receive a function with \
                        `(no_capture)`"),
        );
        false
    }

    fn type_body(&mut self, d: &TypeDecl) {
        self.generics =
            d.generics.iter().map(|(g, _)| g.clone()).collect();
        let args: Vec<Ty> =
            self.generics.iter().map(|g| Ty::Var(g.clone())).collect();
        let owner = Ty::Data(d.name.clone(), args);

        for m in &d.methods {
            if d.fields.iter().any(|f| f.name == m.name) {
                self.sink.push(
                    Diagnostic::error(
                        codes::E3003,
                        format!(
                            "`{}` has a field `{}`",
                            d.name, m.name
                        ),
                        m.name_span,
                    )
                    .with_note(
                        "a method and a field cannot share a name",
                    ),
                );
            }
        }

        if d.kind == TypeKind::Cell {
            let mut written = Vec::new();
            for field in &d.fields {
                if let Some(ty) = resolve_in(
                    &field.ty,
                    self.enums,
                    self.types,
                    &self.generics,
                    &[],
                ) {
                    self.cell_callback_type(&ty, field.ty.span);
                }
            }
            let params =
                d.make.iter().flat_map(|m| m.params.iter()).chain(
                    d.methods.iter().flat_map(|m| m.params.iter()),
                );
            for p in params {
                written.push((&p.ty, p.ty.span));
            }
            for m in &d.methods {
                if let Some(name) = &m.result {
                    written.push((name, name.span));
                }
            }
            for (name, span) in written {
                let generics = self.generics.clone();
                let Some(ty) = resolve_in(
                    name, self.enums, self.types, &generics, &[],
                ) else {
                    continue;
                };
                if holds_ref(&ty) {
                    continue;
                }
                if !self.cell_callback_type(&ty, span) {
                    continue;
                }
                let load = carried(&ty, &self.tables());
                let (message, note) = match &load {
                    Carries::View => (
                        format!(
                            "`{name}` does not cross the cell boundary"
                        ),
                        "a view does not outlive the cell",
                    ),
                    Carries::Unknown(what) => (
                        format!(
                            "the checker does not know type \
                             `{what}`, and it decides what the value \
                             carries"
                        ),
                        "declare the type or write the record \
                            without it",
                    ),
                    _ => continue,
                };
                self.sink.push(
                    Diagnostic::error(codes::E5010, message, span)
                        .with_note(note),
                );
            }
        }

        self.scopes.push(HashMap::new());
        for f in &d.fields {
            let Some(default) = &f.default else {
                continue;
            };
            let Some(want) = resolve_in(
                &f.ty,
                self.enums,
                self.types,
                &self.generics,
                &[],
            ) else {
                continue;
            };
            let leaves = expr_where(default, &mut |e| {
                matches!(e.kind, ExprKind::OrReturn { .. })
                    .then_some(e.span)
            });
            if let Some(at) = leaves {
                let says = "a field default cannot leave \
                            with `.or_return()`";
                let said = Diagnostic::error(codes::E4006, says, at);
                self.sink.push(said.with_note(
                    "replace the absence here: `.or(...)`",
                ));
                continue;
            }
            let Some(actual) = self.expr(default, Some(&want))
            else {
                continue;
            };
            if self.takes(&actual, &want, default.span) {
                continue;
            }
            let says = format!(
                "field `{}` is declared `{}`, but the default is `{}`",
                f.name,
                want.name(),
                actual.name()
            );
            self.sink.push(
                Diagnostic::error(codes::E4001, says, default.span)
                    .with_note(
                        "the default has the same type as the \
                        field",
                    ),
            );
        }
        self.scopes.pop();

        self.mut_aliases.clear();
        if let Some(m) = &d.make {
            self.make_decl(d, m, &owner);
        }
        for m in &d.methods {
            let here = &self.generics;
            let result = m.result.as_ref().and_then(|name| {
                resolve_in(name, self.enums, self.types, here, &[])
            });
            if m.result.is_some() && result.is_none() {
                if let Some(name) = &m.result {
                    self.sink.error(
                        codes::E4002,
                        format!("unknown type `{name}`"),
                        name.span,
                    );
                }
            }
            let declared = result.is_some();
            if m.atomic && d.kind != TypeKind::Cell {
                self.sink.push(
                    Diagnostic::error(
                        codes::E6006,
                        format!(
                            "a deal belongs to a cell, but `{}` is \
                             `{}`",
                            d.name,
                            d.kind.word()
                        ),
                        m.name_span,
                    )
                    .with_note("declare the type with `cell`"),
                );
            }
            if m.atomic {
                self.no_trace(&m.body.statements);
            }
            self.in_atomic = m.atomic;
            self.with_receiver(
                owner.clone(),
                m.writes,
                &m.params,
                result,
                &m.body.statements,
            );
            self.in_atomic = false;
            if declared && !always_returns(&m.body.statements) {
                self.sink.push(
                    Diagnostic::error(
                        codes::E4028,
                        format!(
                            "method `{}` does not return a value on \
                             every path",
                            m.name
                        ),
                        m.name_span,
                    )
                    .with_note(missing_return_note(&m.body.statements)),
                );
            }
        }
    }

    fn undeclared(&mut self, name: &str, span: Span) {
        let said = Diagnostic::error(
            codes::E3001,
            format!("name `{name}` is not declared"),
            span,
        );
        self.sink.push(match self.making.is_some() && name == "state" {
            true => said.with_note(
                "in `make` there is no `state` yet: build the value \
                 with a literal, `State { ... }`",
            ),
            false => said,
        });
    }

    fn make_decl(&mut self, d: &TypeDecl, m: &Make, owner: &Ty) {
        let written = self.make_result(d, m, owner);
        let saved = std::mem::replace(&mut self.result, written);
        let outer = self.making.replace(d.name.clone());
        self.scopes.push(HashMap::new());
        self.bind_params(&m.params);
        self.block(&m.body.statements);
        self.scopes.pop();
        self.making = outer;
        let said = std::mem::replace(&mut self.result, saved);
        if said.is_some() && !always_returns(&m.body.statements) {
            self.sink.push(
                Diagnostic::error(
                    codes::E4028,
                    format!(
                        "the constructor of `{}` does not return a \
                         value on every path",
                        d.name
                    ),
                    m.span,
                )
                .with_note(missing_return_note(&m.body.statements)),
            );
        }
    }

    fn make_result(
        &mut self,
        d: &TypeDecl,
        m: &Make,
        owner: &Ty,
    ) -> Option<Ty> {
        let here = &self.generics;
        let resolve =
            |ty: &TypeExpr| {
                resolve_in(ty, self.enums, self.types, here, &[])
            };
        let own = resolve(&TypeExpr {
            kind: TypeExprKind::Named {
                name: d.name.clone(),
                name_span: d.name_span,
                args: d.generics.iter()
                    .map(|(name, at)| TypeExpr::named(name, *at))
                    .collect(),
            },
            span: d.name_span,
        });
        let written = m.result.as_ref().and_then(resolve);
        let maybe = |t: Ty| Ty::Optional(Box::new(t));
        match (&own, &written) {
            (Some(o), Some(w)) if o == w => return Some(owner.clone()),
            (Some(o), Some(w)) if maybe(o.clone()) == *w => {
                return Some(maybe(owner.clone()));
            }
            _ => {}
        }
        let at = m.result.as_ref().map_or(m.span, |ty| ty.span);
        self.sink.push(
            Diagnostic::error(
                codes::E4037,
                format!(
                    "the constructor of `{}` gives `State` or \
                     `~State`",
                    d.name
                ),
                at,
            )
            .with_note("write `make(...) as State { State { ... } }`"),
        );
        written
    }

    fn with_receiver(
        &mut self,
        owner: Ty,
        writes: bool,
        params: &[Param],
        result: Option<Ty>,
        body: &[Stmt],
    ) {
        let saved = std::mem::replace(&mut self.result, result);
        self.mut_aliases.clear();
        self.scopes.push(HashMap::new());
        self.bind_here("state", owner, BindKind::Receiver);
        if let Some(b) =
            self.scopes.last_mut().and_then(|s| s.get_mut("state"))
        {
            b.is_mut = writes;
        }
        self.bind_params(params);
        self.block(body);
        self.scopes.pop();
        self.result = saved;
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub enum Carries {
    Nothing,
    Unknown(String),
    Owned,
    View,
}

pub struct Tables<'a> {
    pub enums: &'a HashMap<String, Vec<String>>,
    pub types: &'a HashMap<String, TypeInfo>,
    pub payloads: &'a HashMap<String, Vec<(String, Ty)>>,
}

fn cap_env(caps: &HashMap<String, Caps>) -> impl Fn(&str) -> Caps + '_ {
    |name| caps.get(name).copied().unwrap_or_default()
}

fn has_zero(ty: &Ty) -> bool {
    matches!(
        ty,
        Ty::Int(_) | Ty::Float(_) | Ty::Decimal | Ty::Resource
    )
}

pub fn carried(ty: &Ty, tables: &Tables) -> Carries {
    carries_parts(ty, tables).0
}

pub fn carries_owned(ty: &Ty, tables: &Tables) -> bool {
    carries_parts(ty, tables).1
}

fn carries_parts(ty: &Ty, tables: &Tables) -> (Carries, bool) {
    let mut queue = vec![(ty.clone(), Vec::<Ty>::new())];
    let mut seen: BTreeSet<String> = BTreeSet::new();
    let mut answer = Carries::Nothing;
    let mut owned = false;
    while let Some((cur, mut ancestors)) = queue.pop() {
        if ancestors.iter().any(|prev| prev == &cur) {
            let has_opt = ancestors
                .iter()
                .any(|a| matches!(a, Ty::Optional(_)));
            if has_opt {
                answer = answer.max(Carries::Owned);
                owned = true;
            }
            continue;
        }
        if !seen.insert(cur.name()) {
            continue;
        }
        if let Ty::Data(name, _) = &cur {
            if ancestors.iter().any(|prev| {
                matches!(prev, Ty::Data(n, _) if n == name)
                    && type_complexity(&cur) >= type_complexity(prev)
            }) {
                return (Carries::Unknown(name.clone()), false);
            }
        }
        ancestors.push(cur.clone());
        match &cur {
            Ty::Span(_)
            | Ty::MutSpan(_)
            | Ty::Arena
            | Ty::Ref(_)
            | Ty::MutRef(_)
            | Ty::Ptr(_)
            | Ty::MutPtr(_) => {
                answer = answer.max(Carries::View);
            }
            Ty::Str => {
                answer = answer.max(Carries::Owned);
                owned = true;
            }
            Ty::Fn(sig) => {
                if !sig.has("no_capture") {
                    answer = answer.max(Carries::Owned);
                    owned = true;
                }
            }
            Ty::List(inner) => {
                answer = answer.max(Carries::Owned);
                owned = true;
                queue.push(((**inner).clone(), ancestors.clone()));
            }
            Ty::Map(key, value) => {
                answer = answer.max(Carries::Owned);
                owned = true;
                queue.push(((**key).clone(), ancestors.clone()));
                queue.push(((**value).clone(), ancestors.clone()));
            }
            Ty::Cell(_) => {
                answer = answer.max(Carries::Owned);
                owned = true;
            }
            Ty::Addr(_) => {}
            Ty::Optional(inner) => {
                queue.push(((**inner).clone(), ancestors.clone()))
            }
            Ty::Data(name, args) => {
                let Some(info) = tables.types.get(name) else {
                    return (Carries::Unknown(name.clone()), false);
                };
                if info.kind == TypeKind::Entity {
                    answer = answer.max(Carries::Owned);
                    owned = true;
                }
                let bound = bind_of(&info.generics, args);
                for (_, field, _) in &info.fields {
                    queue.push((
                        Checker::substitute(field, &bound),
                        ancestors.clone(),
                    ));
                }
            }
            Ty::Enum(name) => {
                let head = format!("{name}.");
                let own = Ty::Optional(Box::new(cur.clone()));
                for (key, fields) in tables.payloads {
                    if key.starts_with(&head) {
                        for (_, field) in fields {
                            if *field == own {
                                answer = answer.max(Carries::Owned);
                                owned = true;
                            }
                            queue.push((
                                field.clone(),
                                ancestors.clone(),
                            ));
                        }
                    }
                }
            }
            _ => {}
        }
    }
    (answer, owned)
}

#[cfg(test)]
mod method_tests {
    use super::tests::{errors, fails_with, ok};

    const USER: &str = "entity User {
                            id as int;
                            name as mut string;
                            points as mut int = 0;
                            make(id as int, name as string) as State {
                                State { id = id, name = name } }
                            rename(name as string) mut {
                            state.name = name; }
                            shown() as string {
                                return state.name.copy(); } }
                        ";

    #[test]
    fn a_parameter_named_twice_is_refused() {
        fails_with(
            "f(x as int, x as string) as string { return x; }
             main() { print(f(1, \"да\")); }",
            "is named twice",
        );
        fails_with(
            "entity B { f(x as int, x as int) as int { return x; } }
             main() { b as B = B {}; print(\"{b.f(1, 2)}\"); }",
            "is named twice",
        );
    }

    #[test]
    fn an_unknown_type_in_a_method_signature_is_refused() {
        fails_with(
            "entity B { x as int = 0; f() as Missing {} }
             main() { b as B = B {}; b.f(); }",
            "unknown type",
        );
        fails_with(
            "entity B { x as int = 0; f(y as Missing) {} }
             main() { b as B = B {}; }",
            "unknown type",
        );
    }

    #[test]
    fn a_method_answer_may_be_absent() {
        fails_with(
            "entity B { n as int = 1; get() as ~int { nothing as
             List<int> = []; return nothing.first(); } }
             main() { b as B = B {}; n as int = b.get(); }",
            "may be absent where `i64` is required",
        );
        ok("entity B { n as int = 1; get() as ~int { nothing as
            List<int> = []; return nothing.first(); } }
            main() {
                b as B = B {};
                n as int = b.get().or(0);
                print(\"{n}\");
            }");
    }

    #[test]
    fn an_inexact_key_is_refused() {
        fails_with(
            "main() { m as mut Map<float, int> = Map(); }",
            "cannot be a map key",
        );
        fails_with(
            "main() { m as mut Map<List<float>, int> = Map(); }",
            "cannot be a map key",
        );
        fails_with(
            "test t { m as mut Map<float, int> = Map(); }
             main() { }",
            "cannot be a map key",
        );
        fails_with(
            "struct Box<T> { value as mut T; }
             main() {
                 item as mut Box<Map<float, int>> = Box {
                     value = Map()
                 };
             }",
            "cannot be a map key",
        );
        fails_with(
            "struct Box<T> { value as mut T; }
             struct DoubleBox<T> { outer as Box<T>; }
             main() {
                 item as DoubleBox<Map<float, int>> = DoubleBox {
                     outer = Box { value = Map() }
                 };
             }",
            "cannot be a map key",
        );
        fails_with(
            "struct Box<T> { value as mut T; }
             main() {
                 item as Box<Box<Map<float, int>>> = Box {
                     value = Box { value = Map() }
                 };
             }",
            "cannot be a map key",
        );
        fails_with(
            "struct Box<T> { value as mut T; }
             main() {
                 m as mut Map<Box<float>, int> = Map();
             }",
            "cannot be a map key",
        );
        ok(
            "struct Box<T> { value as mut T; }
             struct DoubleBox<T> { outer as Box<T>; }
             make<T>(v as T) as Box<T> {
                 return Box { value = v };
             }
             main() {
                 a as mut Box<Map<int, int>> = Box {
                     value = Map()
                 };
                 b as DoubleBox<Map<int, int>> = DoubleBox {
                     outer = Box { value = Map() }
                 };
                 c as mut Map<Box<int>, int> = Map();
                 e as mut Box<Map<decimal, int>> = Box {
                     value = Map()
                 };
                 d as Box<int> = make(3);
             }",
        );
        ok("entity K { n as int; }
            main() {
                m as mut Map<List<int>, int> = Map();
                m[[1]] = 3;
                o as mut Map<K, int> = Map();
                k as K = K { n = 1 };
                o[K { n = 1 }] = 4;
                print(\"{m[[1]]} {o[k]}\");
            }");
        ok("struct P { x as int; y as int; }
            main() {
                m as mut Map<P, int> = Map();
                m[P { x = 1, y = 2 }] = 7;
                print(\"{m.len()}\");
            }");
    }

    #[test]
    fn a_constructor_builds_and_a_method_reads() {
        ok(&format!(
            "{USER}main() {{ u as User = User(1, \"а\");
                     print(u.shown()); }}"
        ));
    }

    #[test]
    fn the_constructor_privilege_covers_its_own_receiver_only() {
        fails_with(
            "entity Box { n as int; }
             entity Maker {
                 tag as int = 0;
                 make(b as Box) as State {
                     other as mut Box = b;
                     other.n = 9;
                     State { }
                 }
             }
             main() {
                 b as Box = Box { n = 1 };
                 Maker(b)~;
                 print(\"{b.n}\");
             }",
            "field `n` cannot be written: declared without `mut`",
        );
    }

    #[test]
    fn a_constructor_fills_every_field() {
        fails_with(
            "entity Box { n as int; make() as State { State { } } }
             main() { b as Box = Box(); print(\"{b.n}\"); }",
            "unnamed fields: n",
        );
        ok("entity Box { n as int = 0; make() as State { State { } } }
            main() { b as Box = Box(); print(\"{b.n}\"); }");
    }

    #[test]
    fn a_default_is_checked_like_any_expression() {
        fails_with(
            "struct Box { n as int = \"нет \"; }
             main() { b as Box = Box {}; print(\"{b.n}\"); }",
            "field `n` is declared `i64`, but the default is `string`",
        );
        assert_eq!(
            super::tests::errors(
                "probe() as ~int { nothing as List<int> = []; return
                 nothing.first(); }
                 struct S { x as int = probe().or_return(); }
                 main() { s as S = S {}; print(\"{s.x}\"); }"
            ),
            ["a field default cannot leave with `.or_return()`"]
        );
        ok("probe() as ~int { nothing as List<int> = []; return
            nothing.first(); }
            struct S { x as int = probe().or(7); }
            main() { s as S = S {}; print(\"{s.x}\"); }");
    }

    #[test]
    fn a_method_returns_on_every_path() {
        fails_with(
            "entity Box { n as int = 1; get() as int {} }
             main() { b as Box = Box {}; print(\"{b.get()}\"); }",
            "method `get` does not return a value on every path",
        );
        fails_with(
            "entity Box {
                 n as int = 1;
                 get(f as bool) as int { if f { return 1; } }
             }
             main() { b as Box = Box {}; print(\"{b.get(true)}\"); }",
            "method `get` does not return a value on every path",
        );
    }

    #[test]
    fn a_field_without_mut_is_filled_in_make_only() {
        fails_with(
            &format!(
                "{USER}main() {{ u as mut User = User(1, \"а\");
                            u.id = 2; }}"
            ),
            "field `id` cannot be written",
        );
    }

    #[test]
    fn a_writing_method_needs_a_mut_receiver() {
        ok(&format!(
            "{USER}main() {{ u as mut User = User(1, \"а\");
                     u.rename(\"б\"); print(u.shown()); }}"
        ));
        fails_with(
            &format!(
                "{USER}main() {{ u as User = User(1, \"а\");
                            u.rename(\"б\"); }}"
            ),
            "`rename` changes its receiver, but `u` is declared \
             without `mut`",
        );
        fails_with(
            &format!(
                "{USER}
                 make_u() as User {{ return User(1, \"а\"); }}
                 main() {{ make_u().rename(\"б\"); }}"
            ),
            "`rename` changes its receiver, but a call result \
             has no cell",
        );
    }

    #[test]
    fn a_type_with_a_constructor_is_not_built_by_a_literal() {
        fails_with(
            &format!(
                "{USER}main() {{ u as User = User {{
                             id = 1, name = \"а\" }}; }}"
            ),
            "`User` has a constructor: it is not built with a literal",
        );
    }

    #[test]
    fn a_default_may_be_left_out() {
        ok("struct Point { x as int; y as int = 0; }
            main() { p as Point = Point { x = 1 }; print(\"{p.y}\");
            }");
        fails_with(
            "struct Point { x as int; y as int = 0; }
                    main() { p as Point = Point { y = 1 }; }",
            "unnamed fields: x",
        );
    }

    #[test]
    fn a_value_has_no_writing_methods() {
        let src = "struct Point { x as mut int;
                                   move() mut { state.x = 1; } }
                    main() { }";
        fails_with(
            src,
            "method `move` is marked `mut`, but `Point` is a value",
        );
        let notes: Vec<String> = super::tests::diagnostics(src)
            .into_iter()
            .flat_map(|d| d.notes)
            .collect();
        assert!(
            notes.iter().any(|n| n.contains("only reads it")),
            "{notes:?}"
        );
        assert!(
            notes.iter().all(|n| !n.contains("copy")),
            "{notes:?}"
        );
    }

    #[test]
    fn a_ring_is_not_copied_even_by_parts() {
        const NODE: &str = "struct Node { n as int; next as ~Node; }
            enum Chain { End, Link(n as int, next as ~Chain) }";
        for (body, said) in [
            (
                "a as Node = Node { n = 1, next~ };
                 b as Node = a.copy();",
                "`Node` holds a `Node` inside",
            ),
            (
                "a as Chain = Chain::End; b as Chain = a.copy();",
                "`Chain` holds a `Chain` inside",
            ),
            (
                "a as List<Node> = []; b as List<Node> = a.copy();",
                "`List<Node>` holds `Node`, and `Node` holds",
            ),
        ] {
            let src = format!("{NODE} main() {{ {body} }}");
            fails_with(&src, said);
            let help: Vec<String> = super::tests::diagnostics(&src)
                .into_iter()
                .flat_map(|d| d.help)
                .collect();
            assert!(
                help.iter().all(|h| !h.contains("strings")),
                "{help:?}"
            );
        }
        ok(&format!(
            "{NODE} main() {{
                 a as Node = Node {{ n = 1, next~ }};
                 view as Ref<Node> = a.ref();
                 b as Node = Node {{ n = view.n, next~ }};
                 print(\"{{b.n}}\");
             }}"
        ));
    }

    #[test]
    fn a_method_does_not_take_a_field_name() {
        fails_with(
            "struct P { x as int; x() as int { return state.x; } }
                    main() { }",
            "`P` has a field `x`",
        );
        ok("struct P { x as int; }
            struct Q { y as int; x() as int { return state.y; } }
            main() { }");
    }

    #[test]
    fn an_unknown_method_is_named_as_such() {
        fails_with(
            &format!(
                "{USER}main() {{
                             u as User = User(1, \"а\"); u.missing();
                             }}"
            ),
            "`User` has no method `missing`",
        );
        fails_with(
            "main() { a as int = 1; a.shown(); }",
            "`i64` has no method `shown`",
        );
    }

    #[test]
    fn a_reference_behind_a_type_argument_does_not_cross_either() {
        fails_with(
            "entity Shared { n as mut int; }
             struct Box<T> { x as T; }

             cell C {
                 k as mut int = 0;

                 make() as State {
                     State { k = 0 }
                 }

                 take(b as Box<Shared>) mut {
                     state.k = 1;
                 }
             }

             main() {
                 c as Cell<C> = create C();
                 b as Box<Shared> =
                     Box { x = Shared { n = 1 } };
                 c.post().take(b);
                 c.post().take(b);
                 c.drain();
             }",
            "value was moved; name still needed",
        );
        ok("entity Shared { n as mut int; }
            struct Box<T> { x as T; }

            cell C {
                k as mut int = 0;

                make() as State {
                    State { k = 0 }
                }

                take(b as Box<Shared>) mut {
                    state.k = 1;
                }
            }

            main() {
                c as Cell<C> = create C();
                b as Box<Shared> = Box { x = Shared { n = 1 } };
                c.post().take(b);
                c.drain();
            }");
    }

    #[test]
    fn a_list_shares_memory_and_does_not_cross() {
        fails_with(
            "cell C {
                 n as mut int = 0;

                 make() as State {
                     State { n = 0 }
                 }

                 take(items as List<int>) mut {
                     state.n = items.len();
                 }
             }

             main() {
                 c as Cell<C> = create C();
                 items as List<int> = [1, 2];
                 c.post().take(items);
                 c.post().take(items);
                 c.drain();
             }",
            "value was moved; name still needed",
        );
    }

    #[test]
    fn a_name_that_someone_else_holds_does_not_move() {
        let cell = "entity Shared { n as mut int;
                 make(n as int) as State { State { n = n } } }
             struct Holder { s as Shared; }
             cell C {
                 k as mut int = 0;
                 make() as State { State { k = 0 } }
                 take(s as Shared) mut { state.k = s.n; }
                 keep(h as Holder) mut { state.k = h.s.n; }
             }";
        for (body, said) in [
            (
                "main() {
                     c as Cell<C> = create C();
                     t as mut Shared = Shared(1);
                     s as Shared = t;
                     c.post().take(s);
                     t.n = 99;
                     c.drain();
                 }",
                "value was moved; name still needed",
            ),
            (
                "pass_on(t as Shared, c as Addr<C>) {
                     c.post().take(t);
                 }
                 main() {
                     c as Cell<C> = create C();
                     t as mut Shared = Shared(1);
                     pass_on(t, &c);
                     t.n = 99;
                     c.drain();
                 }",
                "value was moved; name still needed",
            ),
            (
                "main() {
                     c as Cell<C> = create C();
                     s as mut Shared = Shared(1);
                     h as Holder = Holder { s = s };
                     c.post().keep(h);
                     s.n = 77;
                     c.drain();
                 }",
                "value was moved; name still needed",
            ),
        ] {
            assert_eq!(
                super::tests::errors(&format!("{cell} {body}")),
                [said],
                "{body}"
            );
        }
        ok(&format!(
            "{cell}
             main() {{
                 c as Cell<C> = create C();
                 h as Holder = Holder {{ s = Shared(1) }};
                 c.post().keep(h);
                 s as Shared = Shared(2);
                 c.post().take(s);
                 c.drain();
             }}"
        ));
    }

    #[test]
    fn a_cell_handle_crosses_freely() {
        ok("cell Other {
                k as mut int = 0;

                make() as State {
                    State { k = 0 }
                }
            }

            cell C {
                n as mut int = 0;

                make() as State {
                    State { n = 0 }
                }

                take(o as Addr<Other>) mut {
                    state.n = 1;
                }
            }

            main() {
                c as Cell<C> = create C();
                c.drain();
            }");
    }

    #[test]
    fn a_leaving_constructor_builds_an_optional() {
        fails_with(
            "entity User {
                 name as string;
                 make(name as string) as ~State {
                     n as ~string = name;
                     checked as ~string = n.when { |v| v != \"\" };
                     State { name = checked.or_return() }
                 }
             }
             main() { u as User = User(\"\"); print(\"{u.name}\"); }",
            "may be absent where `User` is required",
        );
        ok("entity User {
                name as string;
                make(name as string) as ~State {
                    n as ~string = name;
                    checked as ~string = n.when { |v| v != \"\" };
                    State { name = checked.or_return() }
                }
            }
            main() {
                shown as string =
                    User(\"\").then { |u| u.name }.or(\"безымянный\");
                print(\"{shown}\");
            }");
    }

    #[test]
    fn a_constructor_without_failures_is_unchanged() {
        ok("entity Point {
                x as int;
                make(x as int) as State { State { x = x } }
            }
            main() { p as Point = Point(1); print(\"{p.x}\"); }");
    }

    #[test]
    fn through_an_empty_value() {
        const NODE: &str = "entity N {
                                v as int;
                                next as mut ~N;
                                touch() mut { }
                            }";
        ok(&format!(
            "{NODE} main() {{
                 p_from as List<N> = []; p as ~N = p_from.first();
                 a as ~int = p?.v;
                 c as ~int = p?.next?.v;
                 d as int = a.or(0);
                 e as int = c.or(0);
                 b as ~N = p?.next;
             }}"
        ));
        fails_with(
            &format!(
                "{NODE} main() {{ p as N = N {{ v = 1, next~ }};
                         print(\"{{p?.v}}\"); }}"
            ),
            "`?.` asks a `~T`, but this is `N`",
        );
        fails_with(
            &format!(
                "{NODE} main() {{ p_from as List<N> = []; p as ~N =
                 p_from.first();
                         p?.touch(); }}"
            ),
            "`?.touch(...)` calls a method through `?.`",
        );
    }

    #[test]
    fn a_method_through_the_question_dot_is_one_error() {
        let e = errors(
            "entity N { v as int; touch() mut { } }
             main() { p_from as List<N> = []; p as ~N =
             p_from.first(); p?.touch(); }",
        );
        assert_eq!(e.len(), 1, "{e:?}");
        assert!(e[0].contains("calls a method through `?.`"), "{e:?}");
    }

    #[test]
    fn a_ring_is_not_copied_by_one_word() {
        for ring in [
            "struct Node { v as int; next as ~Node; }
             main() { a as Node = Node { v = 1, next~ };
                      b as Node = a.copy(); }",
            "enum E { X(n as ~E), Y }
             main() { a as E = E::Y; b as E = a.copy(); }",
        ] {
            fails_with(ring, "one word would copy every link");
        }
        ok("struct P { x as int; y as ~int; }
            main() { a as P = P { x = 1, y~ };
                     b as P = a.copy(); print(\"{b.x}\"); }");
    }
}

fn collect_payloads(
    program: &Program,
    enums: &HashMap<String, Vec<String>>,
    types: &HashMap<String, TypeInfo>,
    sink: &mut Sink,
) -> HashMap<String, Vec<(String, Ty)>> {
    let mut out = HashMap::new();
    for e in &program.enums {
        for v in &e.variants {
            let mut fields: Vec<(String, Ty)> = Vec::new();
            for f in &v.fields {
                if fields.iter().any(|(n, _)| *n == f.name) {
                    sink.error(
                        codes::E3003,
                        format!("`{}` is already declared", f.name),
                        f.name_span,
                    );
                    continue;
                }
                match resolve_ty(&f.ty, enums, types) {
                    Some(t) => fields.push((f.name.clone(), t)),
                    None => sink.error(
                        codes::E4002,
                        format!("unknown type `{}`", f.ty),
                        f.ty.span,
                    ),
                }
            }
            if !fields.is_empty() {
                out.insert(format!("{}.{}", e.name, v.name), fields);
            }
        }
    }
    out
}

impl<'a> Checker<'a> {
    fn payload(
        &self,
        enum_name: &str,
        variant: &str,
    ) -> Option<&Vec<(String, Ty)>> {
        self.payloads.get(&format!("{enum_name}.{variant}"))
    }

    fn variant_lit(
        &mut self,
        base: &Expr,
        variant: &str,
        span: Span,
        written: &[(String, Span, Expr)],
    ) -> Option<Ty> {
        let owner = match &base.kind {
            ExprKind::Name(e) => format!("{e}.{variant}"),
            _ => variant.to_string(),
        };
        self.note_unset(written, &owner);
        let ExprKind::Name(enum_name) = &base.kind else {
            self.sink.error(
                codes::E4011,
                "an enum is expected left of the dot",
                base.span,
            );
            return None;
        };
        let Some(variants) = self.enums.get(enum_name) else {
            self.sink.error(
                codes::E4011,
                format!("`{enum_name}` is not an enum"),
                base.span,
            );
            return None;
        };
        if !variants.iter().any(|v| v == variant) {
            self.sink.push(
                Diagnostic::error(
                    codes::E4011,
                    format!(
                        "`{enum_name}` has no variant `{variant}`"
                    ),
                    span,
                )
                .with_note(format!("one of: {}", variants.join(", "))),
            );
            return None;
        }
        let Some(declared) = self.payload(enum_name, variant).cloned()
        else {
            self.sink.push(
                Diagnostic::error(
                    codes::E4011,
                    format!("variant `{variant}` carries no data"),
                    span,
                )
                .with_note("it is written by name: `Enum::Variant`"),
            );
            return None;
        };
        self.named_fields(&declared, written, span, variant);
        Some(Ty::Enum(enum_name.clone()))
    }

    fn named_fields(
        &mut self,
        declared: &[(String, Ty)],
        written: &[(String, Span, Expr)],
        span: Span,
        what: &str,
    ) {
        let mut seen: Vec<&str> = Vec::new();
        for (field, field_span, value) in written {
            match declared.iter().find(|(n, _)| n == field) {
                Some((_, want)) => {
                    if seen.contains(&field.as_str()) {
                        self.sink.error(
                            codes::E4014,
                            format!("field `{field}` is named twice"),
                            *field_span,
                        );
                    }
                    seen.push(field);
                    if let Some(actual) =
                        self.expr(value, Some(want))
                    {
                        if !self.takes(&actual, want, value.span) {
                            self.sink.push(
                                Diagnostic::error(
                                    codes::E4001,
                                    format!(
                                        "field `{field}` of type \
                                             `{}` is assigned `{}`",
                                        want.name(),
                                        actual.name()
                                    ),
                                    value.span,
                                )
                                .with_note(
                                    "the language has no implicit \
                                            conversions",
                                ),
                            );
                        }
                    }
                }
                None => {
                    self.sink.error(
                        codes::E4010,
                        format!("`{what}` has no field `{field}`"),
                        *field_span,
                    );
                    self.expr(value, None);
                }
            }
        }
        let missing: Vec<&str> = declared
            .iter()
            .map(|(n, _)| n.as_str())
            .filter(|n| !seen.contains(n))
            .collect();
        if !missing.is_empty() {
            let mut said = Diagnostic::error(
                codes::E4013,
                format!("fields not named: {}", missing.join(", ")),
                span,
            )
            .with_note(
                "a variant is built whole: everything must be named",
            );
            if let Some(help) = absent_help(declared, &missing) {
                said = said.with_help(help);
            }
            self.sink.push(said);
        }
    }

    fn bind_pattern_scope(
        &mut self,
        bound: Vec<(String, Ty, Span)>,
        kind: BindKind,
    ) {
        let mut seen: Vec<String> = Vec::new();
        for (name, ty, at) in bound {
            if seen.contains(&name) {
                self.sink.push(
                    Diagnostic::error(
                        codes::E3003,
                        format!("name `{name}` is bound twice in \
                                 pattern"),
                        at,
                    )
                    .with_note(
                        "every bound name in a pattern must be \
                         distinct",
                    ),
                );
                continue;
            }
            seen.push(name.clone());
            if self.lookup(&name).is_some() {
                self.sink.push(
                    Diagnostic::error(
                        codes::E3004,
                        format!("name `{name}` shadows an outer one"),
                        at,
                    )
                    .with_label("this name hides an outer one")
                    .with_note(
                        "choose another name: a pattern binding cannot \
                         use `shadow`",
                    ),
                );
            }
            self.bind_here(&name, ty, kind);
        }
    }

    fn check_pattern(
        &mut self,
        pattern: &Pattern,
        subject: Option<&Ty>,
        through: Option<&Ty>,
        bind_allowed: bool,
    ) -> Vec<(String, Ty, Span)> {
        match pattern {
            Pattern::Wildcard | Pattern::Absent(_) | Pattern::Typed { .. } => {
                Vec::new()
            }
            Pattern::Bind { name, span } => {
                if !bind_allowed {
                    return Vec::new();
                }
                let Some(subj) = subject else {
                    return Vec::new();
                };
                let ty = match through {
                    Some(src) => {
                        if self.layout.is_boxed_field(src.behind(), subj) {
                            let at = *span;
                            self.boxed_field_refused(name, at);
                            return Vec::new();
                        }
                        let t = self.through(src, subj.clone());
                        self.name_ref(&t, *span);
                        t
                    }
                    None => subj.clone(),
                };
                self.typed
                    .insert((span.file, span.start, span.end), ty.clone());
                vec![(name.clone(), ty, *span)]
            }
            Pattern::Range { start, end, span } => {
                let r = self.range_value(
                    start,
                    end.as_deref(),
                    None,
                    *span,
                );
                if let Some(Ty::Range(w)) = r {
                    self.typed.insert(
                        (span.file, span.start, span.end),
                        Ty::Range(w),
                    );
                    if let Some(want) = subject
                        && *want != Ty::Int(w)
                    {
                        self.sink.push(
                            Diagnostic::error(
                                codes::E4035,
                                format!(
                                    "pattern of type `{}`, but the \
                                     subject is `{}`",
                                    Ty::Int(w).name(),
                                    want.name()
                                ),
                                *span,
                            )
                            .with_note(
                                "the language has no implicit \
                                 conversions",
                            ),
                        );
                    }
                }
                Vec::new()
            }
            Pattern::Record {
                name,
                name_span,
                fields,
                rest,
                span,
            } => self.record_pattern(
                name,
                *name_span,
                fields,
                *rest,
                *span,
                subject,
                through,
                bind_allowed,
            ),
            Pattern::VariantWith {
                base,
                variant,
                variant_span,
                args,
            } => self.variant_pattern_with(
                base,
                variant,
                *variant_span,
                args,
                subject,
                through,
                bind_allowed,
            ),
            Pattern::Literal(v) => {
                if !pattern_atom_ok(v) {
                    let diag = if matches!(
                        v.kind,
                        ExprKind::Binary {
                            op: BinOp::BitOr,
                            ..
                        }
                    ) {
                        Diagnostic::error(
                            codes::E7011,
                            "operator `|` is not allowed in a `match` \
                             pattern",
                            v.span,
                        )
                        .with_note("patterns are not joined with `|`")
                        .with_help(
                            "write a separate branch for each value",
                        )
                    } else {
                        Diagnostic::error(
                            codes::E7011,
                            "operators are not allowed in a `match` \
                             pattern",
                            v.span,
                        )
                        .with_note(
                            "a pattern matches a literal, constant, \
                             variant, range, binding, or `_`",
                        )
                    };
                    self.sink.push(diag);
                } else if let Some(t) = self.expr(v, subject)
                    && let Some(want) = subject
                    && t != *want
                {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E4035,
                            format!(
                                "pattern of type `{}`, but the \
                                 subject is `{}`",
                                t.name(),
                                want.name()
                            ),
                            v.span,
                        )
                        .with_note(
                            "the language has no implicit conversions",
                        ),
                    );
                }
                Vec::new()
            }
        }
    }
}

fn pattern_atom_ok(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Int(_)
        | ExprKind::Dec(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Char(_)
        | ExprKind::Empty
        | ExprKind::Name(_)
        | ExprKind::Str(_)
        | ExprKind::VariantLit { .. } => true,
        ExprKind::Member { base, .. } => {
            matches!(
                base.kind,
                ExprKind::Name(_) | ExprKind::Member { .. }
            )
        }
        ExprKind::Unary {
            op: UnOp::Neg,
            value,
        } => matches!(
            value.kind,
            ExprKind::Int(_)
                | ExprKind::Dec(_)
                | ExprKind::Float(_)
                | ExprKind::Name(_)
                | ExprKind::Member { .. }
        ),
        _ => false,
    }
}

impl<'a> Checker<'a> {
    fn record_pattern(
        &mut self,
        name: &str,
        name_span: Span,
        fields: &[FieldPattern],
        rest: bool,
        span: Span,
        subject: Option<&Ty>,
        through: Option<&Ty>,
        bind_allowed: bool,
    ) -> Vec<(String, Ty, Span)> {
        let Some(info) = self.types.get(name) else {
            self.sink.error(
                codes::E4002,
                format!("unknown type `{name}`"),
                name_span,
            );
            return Vec::new();
        };
        let mut type_args = Vec::new();
        if let Some(want) = subject {
            let ok = match want {
                Ty::Data(w, args) if w == name => {
                    type_args = args.clone();
                    true
                }
                Ty::Cell(w) if w == name => true,
                _ => false,
            };
            if !ok {
                self.sink.push(
                    Diagnostic::error(
                        codes::E4035,
                        format!(
                            "pattern about `{name}`, but the subject \
                             is `{}`",
                            want.name()
                        ),
                        name_span,
                    )
                    .with_note(
                        "the language has no implicit conversions",
                    ),
                );
                return Vec::new();
            }
        }
        let owner_ty = subject.cloned().unwrap_or_else(|| {
            Ty::Data(name.to_string(), type_args.clone())
        });
        let owner_through = through.map(|src| match src {
            Ty::MutRef(_) => Ty::MutRef(Box::new(owner_ty.clone())),
            _ => Ty::Ref(Box::new(owner_ty.clone())),
        });
        if let Some(want) = subject {
            let pattern_ty =
                owner_through.as_ref().unwrap_or(want).clone();
            self.typed
                .insert((span.file, span.start, span.end), pattern_ty);
        }
        let subst: HashMap<String, Ty> = info
            .generics
            .iter()
            .cloned()
            .zip(type_args)
            .collect();
        let declared: Vec<(String, Ty)> = info
            .fields
            .iter()
            .map(|(n, t, _)| (n.clone(), Self::substitute(t, &subst)))
            .collect();
        let mut seen_fields: Vec<String> = Vec::new();
        let mut bound = Vec::new();
        for f in fields {
            if seen_fields.contains(&f.name) {
                self.sink.error(
                    codes::E3003,
                    format!(
                        "field `{}` appears twice in pattern",
                        f.name
                    ),
                    f.name_span,
                );
                continue;
            }
            seen_fields.push(f.name.clone());
            let Some((_, field_ty)) =
                declared.iter().find(|(n, _)| *n == f.name)
            else {
                self.sink.push(
                    Diagnostic::error(
                        codes::E4010,
                        format!("`{name}` has no field `{}`", f.name),
                        f.name_span,
                    )
                    .with_note(
                        "check the field name in the type declaration",
                    ),
                );
                continue;
            };
            let mut sub = self.check_pattern(
                &f.pattern,
                Some(field_ty),
                owner_through.as_ref(),
                bind_allowed,
            );
            bound.append(&mut sub);
        }
        if !rest && seen_fields.len() < declared.len() {
            self.sink.push(
                Diagnostic::error(
                    codes::E4016,
                    format!(
                        "`{name}` has {} fields, but {} named",
                        declared.len(),
                        seen_fields.len()
                    ),
                    span,
                )
                .with_note(
                    "list every field or add `, ..` to ignore the \
                     rest",
                ),
            );
        }
        bound
    }

    fn variant_pattern_with(
        &mut self,
        base: &Expr,
        variant: &str,
        span: Span,
        args: &[Pattern],
        subject: Option<&Ty>,
        through: Option<&Ty>,
        bind_allowed: bool,
    ) -> Vec<(String, Ty, Span)> {
        let ExprKind::Name(enum_name) = &base.kind else {
            self.sink.error(
                codes::E4011,
                "an enum is expected left of the dot",
                base.span,
            );
            return Vec::new();
        };
        if let Some(subject) = subject {
            let mismatch = match subject {
                Ty::Enum(want) => want != enum_name,
                _ => true,
            };
            if mismatch {
                self.sink.push(
                    Diagnostic::error(
                        codes::E4035,
                        format!(
                            "pattern about `{enum_name}`, but the \
                                 subject is `{}`",
                            subject.name()
                        ),
                        base.span,
                    )
                    .with_note(
                        "the language has no implicit \
                        conversions",
                    ),
                );
                return Vec::new();
            }
        }
        let Some(declared) = self.payload(enum_name, variant).cloned()
        else {
            self.sink.push(
                Diagnostic::error(
                    codes::E4011,
                    format!("variant `{variant}` carries no data"),
                    span,
                )
                .with_note(
                    "an extracting pattern exists only for a variant \
                            with data",
                ),
            );
            return Vec::new();
        };
        let field_names: Vec<String> =
            declared.iter().map(|(n, _)| n.clone()).collect();
        self.notes
            .variant_fields
            .insert((span.file, span.start, span.end), field_names);
        if args.len() != declared.len() {
            self.sink.push(
                Diagnostic::error(
                    codes::E4016,
                    format!(
                        "`{variant}` has {} fields, but {} are named",
                        declared.len(),
                        args.len()
                    ),
                    span,
                )
                .with_note("extract everything or nothing"),
            );
            return Vec::new();
        }
        let enum_ty = Ty::Enum(enum_name.clone());
        let variant_through = through.map(|src| match src {
            Ty::MutRef(_) => Ty::MutRef(Box::new(enum_ty.clone())),
            _ => Ty::Ref(Box::new(enum_ty.clone())),
        });
        if let Some(t) = &variant_through {
            self.typed
                .insert((span.file, span.start, span.end), t.clone());
        }
        let mut bound = Vec::new();
        for (arg, (declared_name, ty)) in args.iter().zip(declared.iter()) {
            match arg {
                Pattern::Bind { name, span: at } if bind_allowed => {
                    if name != declared_name {
                        self.sink.push(
                            Diagnostic::error(
                                codes::E4010,
                                format!(
                                    "`{variant}` has field \
                                     `{declared_name}` here"
                                ),
                                *at,
                            )
                            .with_note(
                                "names in a pattern are field names and \
                                 cannot be renamed",
                            ),
                        );
                        continue;
                    }
                    let final_ty = match through {
                        Some(src) => {
                            if self.layout.is_boxed_field(&enum_ty, ty) {
                                self.boxed_field_refused(name, *at);
                                continue;
                            }
                            let t = self.through(src, ty.clone());
                            self.name_ref(&t, *at);
                            t
                        }
                        None => ty.clone(),
                    };
                    self.typed.insert(
                        (at.file, at.start, at.end),
                        final_ty.clone(),
                    );
                    bound.push((name.clone(), final_ty, *at));
                }
                _ => {
                    if let Some(s) = arg_span_opt(arg) {
                        self.typed.insert((s.file, s.start, s.end), ty.clone());
                    }
                    let mut sub = self.check_pattern(
                        arg,
                        Some(ty),
                        variant_through.as_ref(),
                        bind_allowed,
                    );
                    bound.append(&mut sub);
                }
            }
        }
        bound
    }
}

fn arg_span_opt(pattern: &Pattern) -> Option<Span> {
    match pattern {
        Pattern::Literal(e) => Some(e.span),
        Pattern::Range { span, .. }
        | Pattern::Bind { span, .. }
        | Pattern::Record { span, .. }
        | Pattern::Absent(span) => Some(*span),
        Pattern::VariantWith { variant_span, .. } => Some(*variant_span),
        Pattern::Typed { name_span, .. } => Some(*name_span),
        Pattern::Wildcard => None,
    }
}
impl<'a> Checker<'a> {
    fn enum_exhaustive(
        &mut self,
        subject: Option<&Ty>,
        covered: &[String],
        wildcard: bool,
        span: Span,
    ) {
        if wildcard {
            return;
        }
        let Some(Ty::Enum(name)) = subject else {
            return;
        };
        let Some(variants) = self.enums.get(name) else {
            return;
        };
        let missing: Vec<&str> = variants
            .iter()
            .map(|v| v.as_str())
            .filter(|v| !covered.iter().any(|c| c == v))
            .collect();
        if missing.is_empty() {
            return;
        }
        self.sink.push(
            Diagnostic::error(
                codes::E7001,
                format!(
                    "the match is incomplete: not covered {}",
                    missing.join(", ")
                ),
                span,
            )
            .with_note(format!(
                "`{name}` has {} variants, and all must be named",
                variants.len()
            )),
        );
    }
}

#[cfg(test)]
mod variant_tests {
    use super::tests::{fails_with, ok};

    const ANSWER: &str = "enum Answer { Yes, No, Later(days as int) }
                          ";

    #[test]
    fn a_variant_with_data_is_built_by_naming_its_fields() {
        ok(&format!(
            "{ANSWER}main() {{ a as Answer = \
             Answer::Later {{ days = 3 }};
                     print(\"{{a}}\"); }}"
        ));
        fails_with(
            &format!(
                "{ANSWER}main() {{ a as Answer = \
                 Answer::Later {{ }}; }}"
            ),
            "fields not named: days",
        );
        fails_with(
            &format!(
                "{ANSWER}main() {{
                             a as Answer = \
                             Answer::Later {{ missing = 3 }};
                             }}"
            ),
            "has no field",
        );
        fails_with(
            &format!(
                "{ANSWER}main() {{
                             a as Answer = \
                             Answer::Later {{ days = \"x\" }};
                             }}"
            ),
            "is assigned `string`",
        );
    }

    #[test]
    fn a_variant_is_named_with_a_path_not_a_dot() {
        fails_with(
            &format!("{ANSWER}main() {{ a as Answer = Answer.Yes; }}"),
            "`Answer.Yes` was removed",
        );
        fails_with(
            "struct P { x as int; }
             main() { p as P = P { x = 1 }; n as int = p::x; }",
            "`p::x` names no variant",
        );
    }

    #[test]
    fn a_variant_with_data_has_no_bare_name() {
        fails_with(
            &format!(
                "{ANSWER}main() {{ a as Answer = Answer::Later; }}"
            ),
            "variant `Later` needs data",
        );
        ok(&format!(
            "{ANSWER}main() {{ a as Answer = Answer::Yes;
                     print(\"{{a}}\"); }}"
        ));
    }

    #[test]
    fn a_pattern_extracts_by_field_name() {
        ok(&format!(
            "{ANSWER}main() {{ a as Answer = \
             Answer::Later {{ days = 3 }};
                     s as string = match a {{
                         Answer::Yes => \"да\",
                         Answer::No => \"нет\",
                         Answer::Later(days) => \"через {{days}}\",
                     }};
                     print(s); }}"
        ));
        fails_with(
            &format!(
                "{ANSWER}main() {{
                             a as Answer = Answer::Yes;
                            s as string = match a {{
                                Answer::Yes => \"да\", Answer::No =>
                                \"нет\",
                                Answer::Later(d) => \"поздно\", }};
                            print(s); }}"
            ),
            "`Later` has field `days` here",
        );
    }

    #[test]
    fn an_enum_is_exhaustive_without_a_wildcard() {
        fails_with(
            &format!(
                "{ANSWER}main() {{ a as Answer = Answer::Yes;
                            s as string = match a {{
                                Answer::Yes => \"да\",
                                Answer::Later(days) => \"поздно\", }};
                            print(s); }}"
            ),
            "the match is incomplete: not covered No",
        );
        ok(&format!(
            "{ANSWER}main() {{ a as Answer = Answer::Yes;
                     s as string = match a {{
                     Answer::Yes => \"да\", _ => \"иначе\", }};
                     print(s); }}"
        ));
    }

    #[test]
    fn a_variant_does_not_hold_its_enum_by_value() {
        let ring = "lies in itself by value";
        fails_with("enum E { X(n as E), Y } main() { }", ring);
        fails_with(
            "enum E { X(s as S), Y } struct S { e as E; } main() { }",
            ring,
        );
        ok("enum E { X(n as ~E), Y } main() { }");
    }
}

impl<'a> Checker<'a> {
    fn list_lit(
        &mut self,
        items: &[Expr],
        span: Span,
        expected: Option<&Ty>,
    ) -> Option<Ty> {
        let want_item = match expected {
            Some(Ty::List(t)) => Some((**t).clone()),
            _ => None,
        };
        let Some((first, rest)) = items.split_first() else {
            let Some(item) = want_item else {
                self.sink.push(
                    Diagnostic::error(
                        codes::E4024,
                        "an empty list has nowhere to take its type \
                            from",
                        span,
                    )
                    .with_note("declare it: `as List<int>`"),
                );
                return None;
            };
            return Some(Ty::List(Box::new(item)));
        };
        if let Some(want) = want_item {
            for one in items {
                let Some(t) = self.expr(one, Some(&want)) else {
                    continue;
                };
                if !self.takes(&t, &want, one.span) {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E4023,
                            format!(
                                "list holds `{}`, but this is `{}`",
                                want.name(),
                                t.name()
                            ),
                            one.span,
                        )
                        .with_note("list elements share one type"),
                    );
                }
            }
            return Some(Ty::List(Box::new(want)));
        }
        let item = self.expr(first, None)?;
        if holds_cell(&item) {
            self.sink.push(
                Diagnostic::error(
                    codes::E5018,
                    format!(
                        "cell owner `{}` cannot be placed in a list",
                        item.name()
                    ),
                    first.span,
                )
                .with_note("store `Addr<...>` in lists instead"),
            );
        }
        if holds_ptr(&item) {
            self.sink.push(
                Diagnostic::error(
                    codes::E5018,
                    format!(
                        "pointer `{}` cannot be placed in a list",
                        item.name()
                    ),
                    first.span,
                )
                .with_note(
                    "a pointer lives only in a local or parameter",
                ),
            );
        }
        for other in rest {
            if let Some(t) = self.expr(other, Some(&item)) {
                if t != item {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E4023,
                            format!(
                                "list holds `{}`, but this is `{}`",
                                item.name(),
                                t.name()
                            ),
                            other.span,
                        )
                        .with_note("list elements share one type"),
                    );
                }
            }
        }
        Some(Ty::List(Box::new(item)))
    }

    fn list_method(
        &mut self,
        item: &Ty,
        name: &str,
        span: Span,
        args: &[Expr],
        receiver: &Expr,
    ) -> Option<Ty> {
        let (params, result, writes): (Vec<Ty>, Ty, bool) = match name
        {
            "len" => (vec![], Ty::Int(IntWidth::signed(64)), false),
            "is_empty" => (vec![], Ty::Bool, false),
            "push" => (vec![item.clone()], Ty::Unit, true),
            "pop" => (vec![], Ty::Optional(Box::new(item.clone())), true),
            "copy" => {
                let whole = Ty::List(Box::new(item.clone()));
                if !self.copyable(item) {
                    self.refuse_copy(item, &whole, span);
                    return None;
                }
                (vec![], whole, false)
            }
            "first" | "last" => {
                (vec![], Ty::Optional(Box::new(item.clone())), false)
            }
            "at" => (
                vec![Ty::Int(IntWidth::signed(64))],
                Ty::Optional(Box::new(item.clone())),
                false,
            ),
            "all" | "found" => {
                let Ty::Optional(inside) = item else {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E4007,
                            format!(
                                "`.{name}` collects values that may \
                                 be absent, but the list holds `{}`",
                                item.name()
                            ),
                            span,
                        )
                        .with_note("there is nothing to collect"),
                    );
                    return None;
                };
                let whole = Ty::List(Box::new(item.clone()));
                if !self.copyable(inside) {
                    self.refuse_copy(inside, &whole, span);
                    return None;
                }
                let list = Ty::List(inside.clone());
                if name == "all" {
                    (vec![], Ty::Optional(Box::new(list)), false)
                } else {
                    (vec![], list, false)
                }
            }
            other => {
                let said = Diagnostic::error(
                    codes::E4012,
                    format!("list has no method `{other}`"),
                    span,
                );
                self.sink.push(if other == "get_or" {
                    said.with_note("ask and replace: `xs.at(i).or(d)`")
                } else {
                    said.with_note(
                        "there are: len, is_empty, push, pop, copy, \
                         first, last, at, all, found",
                    )
                });
                return None;
            }
        };
        if writes && !self.writable(receiver) {
            self.sink.push(
                Diagnostic::error(
                    codes::E5005,
                    format!(
                        "`{name}` changes the list, but it is \
                             declared without `mut`"
                    ),
                    receiver.span,
                )
                .with_note(
                    "if it must change, write `as mut` on the \
                            declaration",
                ),
            );
        }
        if args.len() != params.len() {
            self.sink.error(
                codes::E4009,
                format!(
                    "wrong number of arguments for `{name}`: \
                    expected {}, passed {}",
                    params.len(),
                    args.len()
                ),
                span,
            );
        }
        self.arguments(args, &params);
        if writes {
            self.args_escape(receiver, args);
        }
        Some(result)
    }

    fn args_escape(&mut self, receiver: &Expr, args: &[Expr]) {
        let Some(root) = Self::place_root(receiver) else {
            return;
        };
        for arg in args {
            let at = (arg.span.file, arg.span.start, arg.span.end);
            if let Some(ty) = self.typed.get(&at).cloned() {
                self.escapes_arena(&ty, &root, arg.span);
            }
        }
    }
}

#[cfg(test)]
mod list_tests {
    use super::tests::{fails_with, ok};

    #[test]
    fn a_list_holds_one_type() {
        ok("main() { a as List<int> = [1, 2, 3]; print(\"{a.len()}\");
            }");
        ok("main() { a as List<string> = [\"раз\", \"два\"];
            print(\"{a.len()}\"); }");
        fails_with(
            "main() { a as List<int> = [1, \"два\"]; }",
            "list holds `i64`, but this is `string`",
        );
    }

    #[test]
    fn an_empty_list_takes_its_type_from_the_declaration() {
        ok("main() { a as List<int> = []; print(\"{a.len()}\"); }");
        fails_with(
            "main() { print(\"{[]}\"); }",
            "an empty list has nowhere to take its type from",
        );
    }

    #[test]
    fn a_string_knows_its_length_in_characters() {
        ok("main() { s as string = \"привет\";
                     print(\"{s.len()}\"); }");
        fails_with(
            "main() { s as string = \"да\"; print(\"{s.upper()}\"); }",
            "`string` has no method `upper`",
        );
    }

    #[test]
    fn a_list_type_carries_its_content() {
        fails_with(
            "main() { a as List<int> = [1]; b as List<string> = a; }",
            "declared type `List<string>`, but the value has type \
             `List<i64>`",
        );
        ok("main() { a as List<List<int>> = [[1, 2], [3]];
            print(\"{a.len()}\"); }");
    }

    #[test]
    fn growing_a_list_needs_mut() {
        ok("main() { a as mut List<int> = []; a.push(1);
            print(\"{a.len()}\"); }");
        fails_with(
            "main() { a as List<int> = []; a.push(1); }",
            "`push` changes the list, but it is declared without \
             `mut`",
        );
        fails_with(
            "main() { a as mut List<int> = []; a.push(\"раз\"); }",
            "argument of type `string`, but `i64` is needed",
        );
    }

    #[test]
    fn a_list_has_only_the_methods_it_has() {
        fails_with(
            "main() { a as List<int> = [1]; print(\"{a.shuffle()}\");
             }",
            "list has no method `shuffle`",
        );
    }

    #[test]
    fn pop_asks_for_a_mutable_list_of_its_own() {
        fails_with(
            "main() { a as List<int> = [1]; p as ~int = a.pop(); }",
            "`pop` changes the list",
        );
        fails_with(
            "main() { a as mut List<int> = [1];
             v as Ref<List<int>> = a.ref(); p as ~int = v.pop(); }",
            "stays with its owner",
        );
        fails_with(
            "main() { a as mut List<int> = [1, 2];
             for x in a { p as ~int = a.pop(); print(\"{x}\"); } }",
            "is walked: its length does not change",
        );
        ok("main() { a as mut List<int> = [1, 2];
             p as ~int = a.pop(); print(\"{p.or(0)}\"); }");
    }

    #[test]
    fn a_copy_is_written_out() {
        ok("main() { a as mut List<int> = [1];
                     b as mut List<int> = a.copy();
                     b.push(2);
                     print(\"{a} {b}\"); }");
        ok("main() { a as List<int> = [1]; b as List<int> = a.copy();
                     print(\"{b}\"); }");
    }

    #[test]
    fn collecting_copies_like_copy() {
        ok("main() { nothing as List<int> = [];
                     a as List<~int> = [1, nothing.first()];
                     print(\"{a.found()} {a.all().or([])}\"); }");
        for step in ["found()", "all().or([])"] {
            fails_with(
                &format!(
                    "main() {{ a as List<~List<int>> = [[1]];
                     b as List<List<int>> = a.{step}; }}"
                ),
                "holds storage of its own",
            );
        }
        fails_with(
            "main() { a as List<~string> = [\"раз\"];
                     b as List<string> = a.found(); }",
            "holds storage of its own",
        );
    }

    #[test]
    fn a_list_is_walked_like_a_range() {
        ok("main() { a as List<int> = [1, 2];
                     for n in a { print(\"{n}\"); } }");
        fails_with(
            "main() { a as List<string> = [\"раз\"];
                             for s in a { n as int = s; } }",
            "declared type `i64`, but the value has type `string`",
        );
    }
}

pub fn check_map_keys(
    program: &Program,
    enums: &HashMap<String, Vec<String>>,
    types: &HashMap<String, TypeInfo>,
    sink: &mut Sink,
) {
    let mut seen: Vec<(&TypeExpr, Span, Vec<String>)> = Vec::new();
    for f in &program.functions {
        let generics: Vec<String> =
            type_names(&f.generics);
        let mut here = Vec::new();
        written(&f.params, &f.body, &mut here);
        if let Some(r) = &f.result {
            here.push((r, r.span));
        }
        seen.extend(
            here.into_iter()
                .map(|(name, span)| (name, span, generics.clone())),
        );
    }
    for d in &program.types {
        let generics: Vec<String> =
            d.generics.iter().map(|(name, _)| name.clone()).collect();
        let mut here = Vec::new();
        for f in &d.fields {
            here.push((&f.ty, f.ty.span));
            if let Some(def) = &f.default {
                capabilities::written_expr(def, &mut here);
            }
        }
        if let Some(m) = &d.make {
            written(&m.params, &m.body, &mut here);
        }
        for m in &d.methods {
            written(&m.params, &m.body, &mut here);
            if let Some(r) = &m.result {
                here.push((r, r.span));
            }
        }
        seen.extend(
            here.into_iter()
                .map(|(name, span)| (name, span, generics.clone())),
        );
    }
    for c in &program.consts {
        let mut here = vec![(&c.ty, c.ty.span)];
        capabilities::written_expr(&c.value, &mut here);
        seen.extend(
            here.into_iter().map(|(name, span)| (name, span, vec![])),
        );
    }
    for test in &program.tests {
        let mut here = Vec::new();
        written(&[], &test.body, &mut here);
        seen.extend(
            here.into_iter().map(|(name, span)| (name, span, vec![])),
        );
    }
    for (name, span, generics) in seen {
        let Some(ty) = resolve_in(name, enums, types, &generics, &[])
        else {
            continue;
        };
        let Some(why) = unfit_key(&ty, types, &mut Vec::new()) else {
            continue;
        };
        say_unfit_key(sink, &why, span);
    }
}

fn say_unfit_key(sink: &mut Sink, why: &str, span: Span) {
    sink.push(
        Diagnostic::error(
            codes::E4005,
            format!("`{why}` cannot be a map key"),
            span,
        )
        .with_note(
            "a key is found by equality, and it must be exact; \
             allowed: integers and decimals, strings, chars, \
             `bool`, and lists, maps, `struct` and `entity` of \
             them",
        ),
    );
}

fn check_map_instances(
    program: &Program,
    enums: &HashMap<String, Vec<String>>,
    types: &HashMap<String, TypeInfo>,
    instances: &Instances,
    sink: &mut Sink,
) {
    for ((file, start, end), (callee, bound)) in instances {
        let Some(f) =
            program.functions.iter().find(|f| &f.name == callee)
        else {
            continue;
        };
        let mut here = Vec::new();
        written(&f.params, &f.body, &mut here);
        if let Some(r) = &f.result {
            here.push((r, r.span));
        }
        let generics: Vec<String> =
            type_names(&f.generics);
        let bound: HashMap<String, Ty> =
            bound.iter().cloned().collect();
        if bound
            .values()
            .any(|v| unfit_key(v, types, &mut Vec::new()).is_some())
        {
            continue;
        }
        for (name, _span) in here {
            let Some(ty) =
                resolve_in(name, enums, types, &generics, &[])
            else {
                continue;
            };
            if unfit_key(&ty, types, &mut Vec::new()).is_some() {
                continue;
            }
            let ty = Checker::substitute(&ty, &bound);
            let Some(why) =
                unfit_key(&ty, types, &mut Vec::new())
            else {
                continue;
            };
            say_unfit_key(
                sink,
                &why,
                Span::new(*file, *start, *end),
            );
        }
    }
}

fn written<'a>(
    params: &'a [Param],
    body: &'a Block,
    out: &mut Vec<(&'a TypeExpr, Span)>,
) {
    for p in params {
        out.push((&p.ty, p.ty.span));
    }
    capabilities::written_here(&body.statements, out);
}

fn lets_in<'a>(
    statements: &'a [Stmt],
    out: &mut Vec<(&'a TypeExpr, Span)>,
) {
    walk_body(statements, &mut |node| {
        if let BodyNode::Stmt(Stmt::Let(l)) = node {
            out.push((&l.ty, l.ty.span));
        }
        None
    });
}

fn unfit_key(
    t: &Ty,
    types: &HashMap<String, TypeInfo>,
    seen: &mut Vec<Ty>,
) -> Option<String> {
    match t {
        Ty::Map(key, value) => {
            unfit_part(key, types)
                .or_else(|| unfit_key(value, types, seen))
        }
        Ty::List(inner) | Ty::Optional(inner) => {
            unfit_key(inner, types, seen)
        }
        Ty::Ref(inner)
        | Ty::MutRef(inner)
        | Ty::Ptr(inner)
        | Ty::MutPtr(inner)
        | Ty::Span(inner)
        | Ty::MutSpan(inner) => unfit_key(inner, types, seen),
        Ty::Fn(sig) => sig
            .params
            .iter()
            .chain(sig.result.as_deref())
            .find_map(|part| unfit_key(part, types, seen)),
        Ty::Data(..) => unfit_inside(t, types, seen),
        _ => None,
    }
}

fn unfit_inside(
    t: &Ty,
    types: &HashMap<String, TypeInfo>,
    seen: &mut Vec<Ty>,
) -> Option<String> {
    let Ty::Data(name, args) = t else {
        return None;
    };
    if seen.contains(t) {
        return None;
    }
    if seen.iter().any(|prev| {
        matches!(prev, Ty::Data(n, _) if n == name)
            && type_complexity(t) >= type_complexity(prev)
    }) {
        return None;
    }
    seen.push(t.clone());
    let info = types.get(name);
    let bound = info.map(|i| bind_of(&i.generics, args));
    let found = args
        .iter()
        .find_map(|arg| unfit_key(arg, types, seen))
        .or_else(|| {
            info.zip(bound).and_then(|(i, b)| {
                i.fields.iter().find_map(|(_, ty, _)| {
                    let concrete = Checker::substitute(ty, &b);
                    unfit_key(&concrete, types, seen)
                })
            })
        });
    seen.pop();
    found
}

fn key_may_overflow(
    t: &Ty,
    types: &HashMap<String, TypeInfo>,
) -> bool {
    fn walk(
        t: &Ty,
        types: &HashMap<String, TypeInfo>,
        way: &mut Vec<String>,
    ) -> bool {
        match t {
            Ty::Decimal => true,
            Ty::Map(key, value) => {
                walk(key, types, way) || walk(value, types, way)
            }
            Ty::List(inner) | Ty::Optional(inner) => {
                walk(inner, types, way)
            }
            Ty::Data(..) => {
                if way.contains(&t.name()) {
                    return false;
                }
                way.push(t.name());
                let found = match t {
                    Ty::Data(name, args) => {
                        let info = types.get(name);
                        let bound = info.map(|i| {
                            bind_of(&i.generics, args)
                        });
                        info.zip(bound).map_or(false, |(i, b)| {
                            i.fields.iter().any(|(_, f, _)| {
                                let c = Checker::substitute(f, &b);
                                walk(&c, types, way)
                            })
                        })
                    }
                    _ => false,
                };
                way.pop();
                found
            }
            _ => false,
        }
    }
    walk(t, types, &mut Vec::new())
}

fn unfit_part(
    t: &Ty,
    types: &HashMap<String, TypeInfo>,
) -> Option<String> {
    unfit_seen(t, types, &mut Vec::new())
}

fn unfit_seen(
    t: &Ty,
    types: &HashMap<String, TypeInfo>,
    seen: &mut Vec<String>,
) -> Option<String> {
    match t {
        Ty::Bool
        | Ty::Int(_)
        | Ty::Decimal
        | Ty::Char
        | Ty::Str
        | Ty::Addr(_) => None,
        Ty::Optional(inner) | Ty::List(inner) => {
            unfit_seen(inner, types, seen)
        }
        Ty::Map(key, value) => unfit_seen(key, types, seen)
            .or_else(|| unfit_seen(value, types, seen)),
        Ty::Data(name, args) => {
            let info = types.get(name)?;
            if info.kind == TypeKind::Cell {
                return Some(name.clone());
            }
            let here = t.name();
            if seen.contains(&here) {
                return Some(name.clone());
            }
            seen.push(here);
            let bound = bind_of(&info.generics, args);
            let unstable =
                info.fields.iter().find_map(|(_, ty, _)| {
                    let concrete = Checker::substitute(ty, &bound);
                    if supplied_key_type(ty) {
                        unfit_part(&concrete, types)
                    } else {
                        unfit_seen(&concrete, types, seen)
                    }
                });
            seen.pop();
            unstable
        }
        _ => Some(t.name()),
    }
}

fn supplied_key_type(ty: &Ty) -> bool {
    match ty {
        Ty::Var(_) => true,
        Ty::Optional(inner) => supplied_key_type(inner),
        _ => false,
    }
}

pub(crate) fn boxed_field_diagnostic(
    field: &str,
    span: Span,
) -> Diagnostic {
    Diagnostic::error(
        codes::E5029,
        "a recursive heap-boxed field has no slot address",
        span,
    )
    .with_label(format!("`{field}` is kept in a heap block"))
    .with_note(
        "take `MutRef` to the owner (`head.mut_ref()`) and write \
         `r.next = ...`, write the field directly, or break the \
         recursion with an `entity` or `std::pool` handle",
    )
}

impl<'a> Checker<'a> {
    fn boxed_field_of(&self, place: &Expr) -> Option<String> {
        let ExprKind::Member {
            base,
            name,
            path: false,
            ..
        } = &place.kind
        else {
            return None;
        };
        let key = (base.span.file, base.span.start, base.span.end);
        let owner = self.typed.get(&key)?.behind();
        let fields = self.layout.field_types(owner)?;
        let (_, field_ty) = fields.iter().find(|(n, _)| n == name)?;
        self.layout
            .is_boxed_field(owner, field_ty)
            .then_some(name.clone())
    }

    fn boxed_field_refused(&mut self, field: &str, span: Span) {
        self.sink.push(boxed_field_diagnostic(field, span));
    }

    fn make_ref(
        &mut self,
        base: &Expr,
        change: bool,
        span: Span,
    ) -> Option<Ty> {
        if lang_tree::as_place(base).is_none() {
            self.sink.push(
                Diagnostic::error(
                    codes::E5017,
                    "a reference is made to a place: a name, a field \
                     or an element",
                    span,
                )
                .with_note("a computed value has no place to look at"),
            );
            return None;
        }
        let inner = self.expr(base, None)?.behind().clone();
        if change && let Some(field) = self.boxed_field_of(base) {
            self.boxed_field_refused(&field, base.span);
            return None;
        }
        if matches!(inner, Ty::Fn(_)) {
            self.sink.error(
                codes::E5019,
                "a reference to a function value is not allowed",
                span,
            );
            return None;
        }
        if matches!(inner, Ty::Ptr(_) | Ty::MutPtr(_)) {
            self.sink.push(
                Diagnostic::error(
                    codes::E5018,
                    format!(
                        "`.{}` does not apply to pointer `{}`",
                        if change { "mut_ref" } else { "ref" },
                        inner.name()
                    ),
                    span,
                )
                .with_note(
                    "reborrow a pointer with `&*p` or `&mut *p`",
                ),
            );
            return None;
        }
        if change && !self.writable(base) {
            let (why, note) = self.not_writable(base);
            let mut root = base;
            while let ExprKind::Member { base, .. }
            | ExprKind::Index { base, .. } = &root.kind
            {
                root = base;
            }
            let whom = match &root.kind {
                ExprKind::Name(n) => format!("`{n}`"),
                _ => "the place".to_string(),
            };
            self.sink.push(
                Diagnostic::error(
                    codes::E5005,
                    format!(
                        "`.mut_ref()` changes the place, but {whom} \
                         {why}"
                    ),
                    base.span,
                )
                .with_note(note),
            );
        }
        Some(if change {
            Ty::MutRef(Box::new(inner))
        } else {
            Ty::Ref(Box::new(inner))
        })
    }

    fn taken_behind(&mut self, owner: &Ty, base: &Expr) -> bool {
        let (Ty::Ref(inner) | Ty::MutRef(inner)) = owner else {
            return false;
        };
        let Ty::Optional(value) = inner.as_ref() else {
            return false;
        };
        let name = match &base.kind {
            ExprKind::Name(n) => n.clone(),
            _ => "the reference".to_string(),
        };
        let copies = self.has_copy(inner)
            && (**value == Ty::Str
                || self.inline(inner, &mut Vec::new()));
        let help = if copies {
            format!("copy it: `{name}.copy()`")
        } else {
            format!(
                "one word does not copy `{}`: look inside with a \
                 step, `{name}.then {{ |v| ... }}`",
                inner.name()
            )
        };
        self.sink.push(
            Diagnostic::error(
                codes::E5015,
                format!(
                    "what is behind `{name}` stays with its owner"
                ),
                base.span,
            )
            .with_help(help),
        );
        true
    }

    fn ref_outside(&mut self, word: &str, span: Span) {
        self.sink.push(
            Diagnostic::error(
                codes::E5017,
                "a reference is made only in a declaration",
                span,
            )
            .with_help(format!(
                "name it first: `view as Ref<T> = place.{word}();`"
            )),
        );
    }

    fn not_writable(
        &self,
        place: &Expr,
    ) -> (&'static str, &'static str) {
        let mut root = place;
        while let ExprKind::Member { base, .. }
        | ExprKind::Index { base, .. } = &root.kind
        {
            root = base;
        }
        let reads = match &root.kind {
            ExprKind::Name(n) => self
                .lookup(n)
                .is_some_and(|b| matches!(b.ty, Ty::Ref(_))),
            _ => false,
        };
        let ptr_reads = match &root.kind {
            ExprKind::Unary {
                op: UnOp::Deref,
                value,
            } => {
                let key = (
                    value.span.file,
                    value.span.start,
                    value.span.end,
                );
                matches!(self.typed.get(&key), Some(Ty::Ptr(_)))
            }
            _ => false,
        };
        if reads {
            (
                "is a `Ref`, which only reads",
                "to change through it, make a `MutRef<T>` with \
                 `.mut_ref()`",
            )
        } else if ptr_reads {
            (
                "is a read-only pointer `*T`",
                "to change through it, take `*mut T` with `&mut`",
            )
        } else if matches!(
            root.kind,
            ExprKind::Call { .. } | ExprKind::CallValue { .. } | ExprKind::MethodCall { .. }
        ) {
            (
                "has no cell",
                "a call result has no cell: it cannot be the \
                 receiver of a modifying method",
            )
        } else {
            (
                "is declared without `mut`",
                "if it must change, write `as mut` on the declaration",
            )
        }
    }

    fn then_through(
        &mut self,
        source: &Ty,
        at: Span,
        block: &InlineBlock,
    ) -> Option<Ty> {
        let Ty::Optional(inner) = source.behind().clone() else {
            return self.then_step(source.behind(), at, block);
        };
        let param = self.through(source, *inner);
        if let Some((_, s)) = block.params.first() {
            self.name_ref(&param, *s);
        }
        let wrapped = Ty::Optional(Box::new(param));
        let answer = self.then_step(&wrapped, at, block)?;
        self.ref_left(&answer, at);
        Some(answer)
    }

    fn name_ref(&mut self, ty: &Ty, at: Span) {
        if matches!(ty, Ty::Ref(_) | Ty::MutRef(_)) {
            self.typed.insert((at.file, at.start, at.end), ty.clone());
        }
    }

    fn ref_left(&mut self, answer: &Ty, at: Span) {
        if holds_ref(answer) {
            self.sink.push(
                Diagnostic::error(
                    codes::E5018,
                    format!(
                        "a reference does not leave its block: `{}` \
                         would keep it",
                        answer.name()
                    ),
                    at,
                )
                .with_note(
                    "a step or an arm gives a value, not a reference",
                ),
            );
            return;
        }
        if holds_ptr(answer) {
            self.sink.push(
                Diagnostic::error(
                    codes::E5018,
                    format!(
                        "a pointer does not leave its block: `{}` \
                         would keep it",
                        answer.name()
                    ),
                    at,
                )
                .with_note(
                    "a step or an arm gives a value, not a pointer",
                ),
            );
            return;
        }
        if holds_cell(answer) {
            self.sink.push(
                Diagnostic::error(
                    codes::E5018,
                    format!(
                        "cell owner `{}` does not leave its block",
                        answer.name()
                    ),
                    at,
                )
                .with_note(
                    "pass `&c` as `Addr<...>` instead of returning the \
                     owner",
                ),
            );
        }
    }

    fn through(&self, source: &Ty, item: Ty) -> Ty {
        if !moves_whole(&item, self.types, self.payloads) {
            return item;
        }
        match source {
            Ty::MutRef(_) => Ty::MutRef(Box::new(item)),
            _ => Ty::Ref(Box::new(item)),
        }
    }
}

pub(crate) fn moves_whole(
    ty: &Ty,
    types: &HashMap<String, TypeInfo>,
    payloads: &HashMap<String, Vec<(String, Ty)>>,
) -> bool {
    match ty {
        Ty::Data(name, _) => types
            .get(name)
            .is_none_or(|t| t.kind != TypeKind::Cell),
        Ty::Enum(name) => {
            let head = format!("{name}.");
            payloads
                .iter()
                .any(|(k, v)| k.starts_with(&head) && !v.is_empty())
        }
        Ty::Optional(inner) => moves_whole(inner, types, payloads),
        Ty::Fn(sig) => !sig.has("no_capture"),
        Ty::Str | Ty::List(_) | Ty::Map(_, _) | Ty::Var(_)
        | Ty::Cell(_)
        | Ty::Ptr(_)
        | Ty::MutPtr(_)
        => true,
        _ => false,
    }
}

pub(crate) fn holds_ref(ty: &Ty) -> bool {
    match ty {
        Ty::Ref(_) | Ty::MutRef(_) => true,
        Ty::Optional(t) | Ty::List(t) | Ty::Span(t) | Ty::MutSpan(t)
        | Ty::Ptr(t)
        | Ty::MutPtr(t)
        => holds_ref(t),
        Ty::Map(k, v) => holds_ref(k) || holds_ref(v),
        Ty::Data(_, args) => args.iter().any(holds_ref),
        Ty::Fn(sig) => fn_answer(sig, holds_ref),
        _ => false,
    }
}

fn fn_holds(sig: &FnType, what: fn(&Ty) -> bool) -> bool {
    sig.params.iter().any(what) || sig.result.as_deref().is_some_and(what)
}

fn fn_answer(sig: &FnType, what: fn(&Ty) -> bool) -> bool {
    sig.result.as_deref().is_some_and(what)
}

pub(crate) fn holds_ptr(ty: &Ty) -> bool {
    match ty {
        Ty::Ptr(_) | Ty::MutPtr(_) => true,
        Ty::Optional(t)
        | Ty::List(t)
        | Ty::Span(t)
        | Ty::MutSpan(t)
        | Ty::Ref(t)
        | Ty::MutRef(t) => holds_ptr(t),
        Ty::Map(k, v) => holds_ptr(k) || holds_ptr(v),
        Ty::Data(_, args) => args.iter().any(holds_ptr),
        Ty::Fn(sig) => fn_answer(sig, holds_ptr),
        _ => false,
    }
}

pub(crate) fn holds_cell(ty: &Ty) -> bool {
    match ty {
        Ty::Cell(_) => true,
        Ty::Optional(t)
        | Ty::List(t)
        | Ty::Span(t)
        | Ty::MutSpan(t)
        | Ty::Ref(t)
        | Ty::MutRef(t)
        | Ty::Ptr(t)
        | Ty::MutPtr(t) => holds_cell(t),
        Ty::Map(k, v) => holds_cell(k) || holds_cell(v),
        Ty::Data(_, args) => args.iter().any(holds_cell),
        Ty::Fn(sig) => fn_holds(sig, holds_cell),
        _ => false,
    }
}

pub(crate) fn check_ref_types(
    program: &Program,
    enums: &HashMap<String, Vec<String>>,
    types: &HashMap<String, TypeInfo>,
    payloads: &HashMap<String, Vec<(String, Ty)>>,
    sink: &mut Sink,
) {
    let mut written: Vec<(&TypeExpr, Span, bool, Vec<String>)> = Vec::new();
    let names = |g: &[(String, Span)]| -> Vec<String> {
        g.iter().map(|(n, _)| n.clone()).collect()
    };
    let mut bodies: Vec<(&Block, Vec<String>)> = Vec::new();
    let mut letters: Vec<Span> = Vec::new();
    for f in &program.functions {
        let g = crate::type_names(&f.generics);
        for p in &f.params {
            written.push((&p.ty, p.ty.span, true, g.clone()));
        }
        if let Some(r) = &f.result {
            written.push((r, r.span, false, g.clone()));
        }
        bodies.push((&f.body, g));
    }
    for (f, g) in nested_with_generics(program) {
        for p in &f.params {
            written.push((&p.ty, p.ty.span, true, g.clone()));
        }
        if let Some(r) = &f.result {
            written.push((r, r.span, false, g.clone()));
        }
        bodies.push((&f.body, g));
    }
    for d in &program.types {
        let g = names(&d.generics);
        let open = d.kind != TypeKind::Cell;
        for fl in &d.fields {
            written.push((&fl.ty, fl.ty.span, false, g.clone()));
        }
        if let Some(m) = &d.make {
            for p in &m.params {
                written.push((&p.ty, p.ty.span, open, g.clone()));
                if !open {
                    letters.push(p.ty.span);
                }
            }
            bodies.push((&m.body, g.clone()));
        }
        for m in &d.methods {
            for p in &m.params {
                written.push((&p.ty, p.ty.span, open, g.clone()));
                if !open {
                    letters.push(p.ty.span);
                }
            }
            if let Some(r) = &m.result {
                written.push((r, r.span, false, g.clone()));
            }
            bodies.push((&m.body, g.clone()));
        }
    }
    for e in &program.enums {
        for v in &e.variants {
            for fl in &v.fields {
                written.push((&fl.ty, fl.ty.span, false, Vec::new()));
            }
        }
    }
    for t in &program.tests {
        bodies.push((&t.body, Vec::new()));
    }
    for (body, g) in bodies {
        let mut lets = Vec::new();
        lets_in(&body.statements, &mut lets);
        for (ty, span) in lets {
            written.push((ty, span, true, g.clone()));
        }
    }
    for (text, span, top, g) in written {
        let Some(ty) = resolve_in(text, enums, types, &g, &[]) else {
            continue;
        };
        match &ty {
            Ty::Ref(_) | Ty::MutRef(_) if top => {}
            Ty::Ref(inner) | Ty::MutRef(inner)
                if letters.contains(&span) =>
            {
                sink.push(
                    Diagnostic::error(
                        codes::E5018,
                        format!(
                            "a reference does not cross into a cell: \
                             `{}` would reach the sender's place",
                            ty.name()
                        ),
                        span,
                    )
                    .with_note(format!(
                        "a letter gives its value away: declare the \
                         parameter `{}`",
                        inner.name()
                    )),
                );
                continue;
            }
            _ => {
                if holds_ref(&ty) {
                    sink.push(
                        Diagnostic::error(
                            codes::E5018,
                            format!(
                                "a reference does not leave its \
                                 block: `{}` would keep it",
                                ty.name()
                            ),
                            span,
                        )
                        .with_note(
                            "a reference is written in a declaration \
                             or a parameter, and nowhere else",
                        ),
                    );
                }
                continue;
            }
        };
        let tables = Tables { enums, types, payloads };
        if let Some(issue) = capabilities::ref_issue(&ty, &tables) {
            sink.push(issue.diagnostic(&ty, span));
        }
    }
}

pub(crate) fn check_cell_types(
    program: &Program,
    enums: &HashMap<String, Vec<String>>,
    types: &HashMap<String, TypeInfo>,
    sink: &mut Sink,
) {
    let mut written: Vec<(&TypeExpr, Span, bool, Vec<String>)> = Vec::new();
    let names = |g: &[(String, Span)]| -> Vec<String> {
        g.iter().map(|(n, _)| n.clone()).collect()
    };
    let mut bodies: Vec<(&Block, Vec<String>)> = Vec::new();
    for f in &program.functions {
        let g = crate::type_names(&f.generics);
        for p in &f.params {
            written.push((&p.ty, p.ty.span, false, g.clone()));
        }
        if let Some(r) = &f.result {
            written.push((r, r.span, false, g.clone()));
        }
        bodies.push((&f.body, g));
    }
    for (f, g) in nested_with_generics(program) {
        for p in &f.params {
            written.push((&p.ty, p.ty.span, false, g.clone()));
        }
        if let Some(r) = &f.result {
            written.push((r, r.span, false, g.clone()));
        }
        bodies.push((&f.body, g));
    }
    for d in &program.types {
        let g = names(&d.generics);
        for fl in &d.fields {
            written.push((&fl.ty, fl.ty.span, false, g.clone()));
        }
        if let Some(m) = &d.make {
            for p in &m.params {
                written.push((&p.ty, p.ty.span, false, g.clone()));
            }
            bodies.push((&m.body, g.clone()));
        }
        for m in &d.methods {
            for p in &m.params {
                written.push((&p.ty, p.ty.span, false, g.clone()));
            }
            if let Some(r) = &m.result {
                written.push((r, r.span, false, g.clone()));
            }
            bodies.push((&m.body, g.clone()));
        }
    }
    for e in &program.enums {
        for v in &e.variants {
            for fl in &v.fields {
                written.push((&fl.ty, fl.ty.span, false, Vec::new()));
            }
        }
    }
    for t in &program.tests {
        bodies.push((&t.body, Vec::new()));
    }
    for (body, g) in bodies {
        let mut lets = Vec::new();
        lets_in(&body.statements, &mut lets);
        for (ty, span) in lets {
            written.push((ty, span, true, g.clone()));
        }
    }
    for (text, span, local, g) in written {
        let Some(ty) = resolve_in(text, enums, types, &g, &[]) else {
            continue;
        };
        if !holds_cell(&ty) {
            continue;
        }
        if matches!(
            ty,
            Ty::Ref(_) | Ty::MutRef(_) | Ty::Ptr(_) | Ty::MutPtr(_)
        ) {
            continue;
        }
        if local {
            let ok = match &ty {
                Ty::Cell(_) => true,
                Ty::Optional(inner) => matches!(**inner, Ty::Cell(_)),
                _ => false,
            };
            if ok {
                continue;
            }
        }
        sink.push(
            Diagnostic::error(
                codes::E5018,
                format!(
                    "cell owner `{}` does not leave its block",
                    ty.name()
                ),
                span,
            )
            .with_note(
                "a `Cell<C>` lives only in a local declaration; use \
                 `Addr<C>` (`&c`) in fields, containers, parameters \
                 and results",
            ),
        );
    }
}

pub(crate) fn check_ptr_types(
    program: &Program,
    enums: &HashMap<String, Vec<String>>,
    types: &HashMap<String, TypeInfo>,
    sink: &mut Sink,
) {
    let mut written: Vec<(&TypeExpr, Span, bool, Vec<String>)> = Vec::new();
    let names = |g: &[(String, Span)]| -> Vec<String> {
        g.iter().map(|(n, _)| n.clone()).collect()
    };
    let mut bodies: Vec<(&Block, Vec<String>)> = Vec::new();
    let mut letters: Vec<Span> = Vec::new();
    for c in &program.consts {
        written.push((&c.ty, c.ty.span, false, Vec::new()));
    }
    for f in &program.functions {
        let g = crate::type_names(&f.generics);
        for p in &f.params {
            written.push((&p.ty, p.ty.span, true, g.clone()));
        }
        if let Some(r) = &f.result {
            written.push((r, r.span, false, g.clone()));
        }
        bodies.push((&f.body, g));
    }
    for (f, g) in nested_with_generics(program) {
        for p in &f.params {
            written.push((&p.ty, p.ty.span, true, g.clone()));
        }
        if let Some(r) = &f.result {
            written.push((r, r.span, false, g.clone()));
        }
        bodies.push((&f.body, g));
    }
    for d in &program.types {
        let g = names(&d.generics);
        let open = d.kind != TypeKind::Cell;
        for fl in &d.fields {
            written.push((&fl.ty, fl.ty.span, false, g.clone()));
        }
        if let Some(m) = &d.make {
            for p in &m.params {
                written.push((&p.ty, p.ty.span, open, g.clone()));
                if !open {
                    letters.push(p.ty.span);
                }
            }
            bodies.push((&m.body, g.clone()));
        }
        for m in &d.methods {
            for p in &m.params {
                written.push((&p.ty, p.ty.span, open, g.clone()));
                if !open {
                    letters.push(p.ty.span);
                }
            }
            if let Some(r) = &m.result {
                written.push((r, r.span, false, g.clone()));
            }
            bodies.push((&m.body, g.clone()));
        }
    }
    for e in &program.enums {
        for v in &e.variants {
            for fl in &v.fields {
                written.push((&fl.ty, fl.ty.span, false, Vec::new()));
            }
        }
    }
    for t in &program.tests {
        bodies.push((&t.body, Vec::new()));
    }
    for (body, g) in bodies {
        let mut lets = Vec::new();
        lets_in(&body.statements, &mut lets);
        for (ty, span) in lets {
            written.push((ty, span, true, g.clone()));
        }
    }
    for (text, span, top, g) in written {
        let Some(ty) = resolve_in(text, enums, types, &g, &[]) else {
            continue;
        };
        if !holds_ptr(&ty) {
            continue;
        }
        if matches!(ty, Ty::Ref(_) | Ty::MutRef(_)) {
            continue;
        }
        let inner = match &ty {
            Ty::Ptr(inner) | Ty::MutPtr(inner) if top => inner,
            Ty::Ptr(inner) | Ty::MutPtr(inner)
                if letters.contains(&span) =>
            {
                sink.push(
                    Diagnostic::error(
                        codes::E5018,
                        format!(
                            "a pointer does not cross into a cell: \
                             `{}` would reach the sender's place",
                            ty.name()
                        ),
                        span,
                    )
                    .with_note(format!(
                        "a letter gives its value away: declare the \
                         parameter `{}`",
                        inner.name()
                    )),
                );
                continue;
            }
            _ => {
                sink.push(
                    Diagnostic::error(
                        codes::E5018,
                        format!(
                            "a pointer does not leave its block: `{}` \
                             would keep it",
                            ty.name()
                        ),
                        span,
                    )
                    .with_note(
                        "a pointer is written in a declaration or a \
                         parameter, and nowhere else",
                    ),
                );
                continue;
            }
        };
        if matches!(inner.as_ref(), Ty::Fn(_)) {
            sink.error(codes::E5019, "a pointer to a function value \
                                      is not allowed", span);
            continue;
        }
        if holds_ref(inner) {
            continue;
        }
        if holds_ptr(inner) {
            sink.push(Diagnostic::error(
                codes::E5018,
                format!(
                    "`{}`: nested pointers are not supported in this \
                     version",
                    ty.name()
                ),
                span,
            ));
        } else if holds_cell(inner) {
            sink.push(
                Diagnostic::error(
                    codes::E5019,
                    format!(
                        "`{}`: a pointer to cell owner `{}` is not \
                         allowed",
                        ty.name(),
                        inner.name()
                    ),
                    span,
                )
                .with_note(
                    "take a copyable address with `&c` (`Addr<C>`)",
                ),
            );
        } else if matches!(
            inner.as_ref(),
            Ty::Addr(_)
                | Ty::Span(_)
                | Ty::MutSpan(_)
                | Ty::Arena
                | Ty::Range(_)
                | Ty::Unit
                | Ty::Cause
                | Ty::Resource
        ) {
            sink.push(Diagnostic::error(
                codes::E5019,
                format!(
                    "`{}`: a pointer to `{}` is not allowed in this \
                     version",
                    ty.name(),
                    inner.name()
                ),
                span,
            ));
        }
    }
}

fn pointer_mut_refused(
    is_mut: bool,
    ty: &Ty,
    name: &str,
    span: Span,
    sink: &mut Sink,
) {
    if !is_mut || !matches!(ty, Ty::Ptr(_) | Ty::MutPtr(_)) {
        return;
    }
    sink.push(
        Diagnostic::error(
            codes::E5005,
            format!(
                "pointer `{name}` cannot be reassigned in this \
                 version: `mut` on the binding has no effect"
            ),
            span,
        )
        .with_note(
            "write through it: `*p = ...`; `*mut T` marks a \
             writable place, not a rebindable name",
        ),
    );
}

fn is_addressable_place(e: &Expr) -> bool {
    match &e.kind {
        ExprKind::Name(_) => true,
        ExprKind::Member {
            base, path: false, ..
        } => is_addressable_place(base),
        ExprKind::Index { base, .. } => is_addressable_place(base),
        ExprKind::Unary {
            op: UnOp::Deref, ..
        } => true,
        _ => false,
    }
}

impl<'a> Checker<'a> {
    fn addr_expr(
        &mut self,
        op: UnOp,
        value: &Expr,
        span: Span,
    ) -> Option<Ty> {
        let op_str = if matches!(op, UnOp::AddrMut) {
            "&mut"
        } else {
            "&"
        };
        if !is_addressable_place(value) {
            self.expr(value, None);
            self.sink.push(
                Diagnostic::error(
                    codes::E4017,
                    format!(
                        "`{op_str}` requires a place, not a temporary \
                         value"
                    ),
                    span,
                )
                .with_note("bind the value to a local name first"),
            );
            return None;
        }
        let t = self.expr(value, None)?;
        if let Some(field) = self.boxed_field_of(value) {
            self.boxed_field_refused(&field, span);
            return None;
        }
        match (op, &t) {
            (UnOp::Addr, Ty::Cell(cell))
                if lang_tree::as_place(value).is_some() =>
            {
                return Some(Ty::Addr(cell.clone()));
            }
            (UnOp::AddrMut, Ty::Cell(cell)) => {
                self.sink.push(
                    Diagnostic::error(
                        codes::E4017,
                        format!(
                            "`&mut` does not apply to `Cell<{cell}>`: \
                             a cell address is taken with `&`"
                        ),
                        span,
                    )
                    .with_note(format!(
                        "use `&` to get `Addr<{cell}>`"
                    )),
                );
                return None;
            }
            (_, Ty::Var(name)) => {
                self.sink.push(Diagnostic::error(
                    codes::E4017,
                    format!(
                        "`{op_str}` cannot be applied to type \
                         parameter `{name}`: its category (`Cell` vs \
                         data) is unknown"
                    ),
                    span,
                ));
                return None;
            }
            _ => {}
        }
        if let ExprKind::Name(n) = &value.kind {
            if let Some(b) = self.lookup(n) {
                if b.kind == BindKind::Const {
                    self.sink.push(Diagnostic::error(
                        codes::E4017,
                        format!(
                            "`{op_str}` cannot take the address of \
                             constant `{n}`"
                        ),
                        span,
                    ));
                    return None;
                }
                if op == UnOp::AddrMut && b.kind == BindKind::Receiver
                {
                    self.sink.push(Diagnostic::error(
                        codes::E5005,
                        "`&mut state` is not allowed: take `&mut` of \
                         a field instead"
                            .to_string(),
                        span,
                    ));
                    return None;
                }
            }
        }
        let mut cur = value;
        loop {
            let key = (cur.span.file, cur.span.start, cur.span.end);
            if let Some(ty) = self.typed.get(&key) {
                if matches!(
                    ty,
                    Ty::Ref(_)
                        | Ty::MutRef(_)
                        | Ty::Span(_)
                        | Ty::MutSpan(_)
                        | Ty::Arena
                ) {
                    self.sink.push(Diagnostic::error(
                        codes::E4017,
                        format!(
                            "`{op_str}` cannot take a pointer through \
                             `{}` in this version",
                            ty.name()
                        ),
                        span,
                    ));
                    return None;
                }
            }
            match &cur.kind {
                ExprKind::Member { base, .. } => cur = base,
                ExprKind::Index { base, .. } => {
                    let bk = (
                        base.span.file,
                        base.span.start,
                        base.span.end,
                    );
                    if matches!(
                        self.typed.get(&bk).map(Ty::behind),
                        Some(Ty::Map(_, _))
                    ) {
                        self.sink.push(Diagnostic::error(
                            codes::E4017,
                            format!(
                                "`{op_str}` cannot take the address of \
                                 a map entry"
                            ),
                            span,
                        ));
                        return None;
                    }
                    cur = base;
                }
                _ => break,
            }
        }
        if matches!(t, Ty::Fn(_)) {
            self.sink.error(
                codes::E5019,
                "a pointer to a function value is not allowed",
                span,
            );
            return None;
        }
        if holds_ptr(&t) {
            self.sink.push(Diagnostic::error(
                codes::E5018,
                format!(
                    "`{op_str}` on `{}`: nested pointers are not \
                     supported in this version",
                    t.name()
                ),
                span,
            ));
            return None;
        }
        if holds_ref(&t)
            || holds_cell(&t)
            || matches!(
                t,
                Ty::Addr(_)
                    | Ty::Span(_)
                    | Ty::MutSpan(_)
                    | Ty::Arena
                    | Ty::Range(_)
                    | Ty::Unit
                    | Ty::Cause
                    | Ty::Resource
            )
        {
            self.sink.push(Diagnostic::error(
                codes::E4017,
                format!(
                    "`{op_str}` cannot take a pointer to `{}` in this \
                     version",
                    t.name()
                ),
                span,
            ));
            return None;
        }
        if op == UnOp::AddrMut {
            if !self.writable(value) {
                let (why, note) = self.not_writable(value);
                self.sink.push(
                    Diagnostic::error(
                        codes::E5005,
                        format!("`&mut` requires a mutable place, \
                                 but this {why}"),
                        span,
                    )
                    .with_note(note),
                );
                return None;
            }
            Some(Ty::MutPtr(Box::new(t)))
        } else {
            Some(Ty::Ptr(Box::new(t)))
        }
    }
}

#[cfg(test)]
mod ref_tests {
    use super::tests::{fails_with, ok};

    const RECT: &str = "struct Rect {
            width as mut int;
            height as int;
        }
        area(r as Ref<Rect>) as int { return r.width * r.height; }
        grow(r as MutRef<Rect>) { r.width = r.width + 1; }
        ";

    fn rect_program(body: &str) -> String {
        [RECT, body].concat()
    }

    #[test]
    fn a_reference_reads_and_changes_the_place() {
        ok(&rect_program(
            "main() {
                 f as mut Rect = Rect { width = 2, height = 3 };
                 view as Ref<Rect> = f.ref();
                 print(\"{area(view)}\");
                 edit as MutRef<Rect> = f.mut_ref();
                 grow(edit);
             }",
        ));
    }

    #[test]
    fn a_reference_is_made_only_in_a_declaration() {
        fails_with(
            &rect_program(
                "main() {
                     f as Rect = Rect { width = 2, height = 3 };
                     print(\"{area(f.ref())}\");
                 }",
            ),
            "a reference is made only in a declaration",
        );
    }

    #[test]
    fn a_reference_is_not_kept() {
        fails_with(
            &rect_program(
                "struct Holder { view as Ref<Rect>; } main() {}",
            ),
            "a reference does not leave its block",
        );
        fails_with(
            &rect_program(
                "first(v as Ref<Rect>) as Ref<Rect> { return v; }
                 main() {}",
            ),
            "a reference does not leave its block",
        );
        fails_with(
            &rect_program(
                "main() {
                     f as Rect = Rect { width = 2, height = 3 };
                     views as List<Ref<Rect>> = [];
                 }",
            ),
            "a reference does not leave its block",
        );
        fails_with(
            &rect_program(
                "same<T>(v as T) as T { return v; }
                 main() {
                     f as Rect = Rect { width = 2, height = 3 };
                     view as Ref<Rect> = f.ref();
                     print(\"{same(view).width}\");
                 }",
            ),
            "a reference does not go into `T`",
        );
    }

    #[test]
    fn a_reference_is_made_to_what_is_given_away() {
        fails_with(
            &rect_program(
                "main() { n as int = 1; view as Ref<int> = n.ref(); }",
            ),
            "`i64` is copied by reading",
        );
    }

    #[test]
    fn a_ref_only_reads() {
        fails_with(
            &rect_program(
                "main() {
                     f as mut Rect = Rect { width = 2, height = 3 };
                     view as Ref<Rect> = f.ref();
                     view.width = 5;
                 }",
            ),
            "a `Ref` only reads",
        );
        fails_with(
            &rect_program(
                "main() {
                     f as Rect = Rect { width = 2, height = 3 };
                     edit as MutRef<Rect> = f.mut_ref();
                 }",
            ),
            "but `f` is declared without `mut`",
        );
    }

    #[test]
    fn a_walk_through_a_reference_gives_references() {
        ok(&rect_program(
            "main() {
                 one as Rect = Rect { width = 1, height = 1 };
                 fs as mut List<Rect> = [one];
                 all as MutRef<List<Rect>> = fs.mut_ref();
                 for f in all {
                     grow(f);
                 }
             }",
        ));
    }

    #[test]
    fn a_step_and_a_match_look_through_a_reference() {
        ok(&rect_program(
            "enum Shape { Box(frame as Rect), Dot, }
             main() {
                 found as mut ~Rect = Rect { width = 2, height = 3 };
                 edit as MutRef<~Rect> = found.mut_ref();
                 edit.then { |r|
                     grow(r);
                 };
                 s as Shape = Shape::Dot;
                 look as Ref<Shape> = s.ref();
                 w as int = match look {
                     Shape::Box(frame) => area(frame),
                     Shape::Dot => 0,
                 };
             }",
        ));
    }

    #[test]
    fn a_map_is_walked_through_a_reference() {
        ok("main() {
                m as mut Map<string, int> = Map();
                m.put(\"a\", 1);
                best as mut string = \"\";
                view as Ref<Map<string, int>> = m.ref();
                for key in view {
                    if key == \"a\" && view.get(key).or(0) > 0 {
                        best = key.copy();
                    }
                    if key within view {
                        if \"a\" <= key < \"z\" {
                            print(\"{view[key]}\");
                        }
                    }
                }
                print(best);
            }");
        fails_with(
            "main() {
                 m as mut Map<string, int> = Map();
                 view as Ref<Map<string, int>> = m.ref();
                 other as mut Map<string, int> = Map();
                 for key in view {
                     other[key] = 1;
                 }
             }",
            "the key here is `string`, but this is `Ref<string>`",
        );
        fails_with(
            "main() {
                 m as Map<string, int> = Map();
                 for key in m {
                     print(key);
                 }
             }",
            "a range or a list can be walked",
        );
        fails_with(
            "main() {
                 m as Map<string, int> = Map();
                 print(\"{m.keys()}\");
             }",
            "`keys` would copy every `string` key",
        );
    }

    #[test]
    fn a_taking_step_does_not_go_behind_a_reference() {
        for step in ["view?.width", "view.or_return().width"] {
            let src = format!(
                "{RECT} pick(f as ~Rect) as ~int {{
                     view as Ref<~Rect> = f.ref();
                     return {step};
                 }}
                 main() {{ }}"
            );
            fails_with(
                &src,
                "what is behind `view` stays with its owner",
            );
            let help: Vec<String> = super::tests::diagnostics(&src)
                .into_iter()
                .flat_map(|d| d.help)
                .collect();
            assert!(
                help.iter().any(|h| h.contains("`view.copy()`")),
                "{help:?}"
            );
        }
        let src = "struct Bag { items as List<int>; }
            pick(f as ~Bag) as ~int {
                view as Ref<~Bag> = f.ref();
                n as int = view.or_return().items.len();
                return n;
            }
            main() { }";
        let help: Vec<String> = super::tests::diagnostics(src)
            .into_iter()
            .flat_map(|d| d.help)
            .collect();
        assert!(
            help.iter().any(|h| h.contains("`view.then")),
            "{help:?}"
        );
        ok(&rect_program(
            "pick(f as ~Rect) as ~int {
                 view as Ref<~Rect> = f.ref();
                 return view.copy()?.width;
             }
             main() { }",
        ));
    }

    #[test]
    fn a_step_does_not_give_the_reference_out() {
        fails_with(
            &rect_program(
                "main() {
                     found as ~Rect = Rect { width = 2, height = 3 };
                     view as Ref<~Rect> = found.ref();
                     view.then { |r| r }~;
                 }",
            ),
            "a reference does not leave its block",
        );
    }
}

impl<'a> Checker<'a> {
    fn item_at(
        &mut self,
        owner: &Ty,
        at: &Expr,
        span: Span,
        reads: bool,
    ) -> Option<Ty> {
        if let Ty::Map(key, value) = owner {
            let (key, value) = ((**key).clone(), (**value).clone());
            if let Some(t) = self.expr(at, Some(&key)) {
                let t = if reads { t.behind().clone() } else { t };
                if t != key {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E4026,
                            format!(
                                "the key here is `{}`, but this is \
                                    `{}`",
                                key.name(),
                                t.name()
                            ),
                            at.span,
                        )
                        .with_note(
                            "the language has no implicit conversions",
                        ),
                    );
                }
            }
            return Some(value);
        }
        let Ty::List(item) = owner else {
            self.sink.push(
                Diagnostic::error(
                    codes::E4025,
                    format!(
                        "indexing takes from a list or a map, but \
this is `{}`",
                        owner.name()
                    ),
                    span,
                )
                .with_note(match owner {
                    Ty::Str => {
                        "strings are not indexed: a place in a \
string is not a number"
                    }
                    Ty::Span(_) | Ty::MutSpan(_) => {
                        "a view is read with `.get(i)` and written \
                         with `.set(i, v)`"
                    }
                    _ => "lists and maps have places",
                }),
            );
            return None;
        };
        let want = Ty::Int(IntWidth::signed(64));
        if let Some(t) = self.expr(at, Some(&want)) {
            if !matches!(t, Ty::Int(_)) {
                self.sink.push(
                    Diagnostic::error(
                        codes::E4026,
                        format!(
                            "a place is an integer, but this is \
                            `{}`",
                            t.name()
                        ),
                        at.span,
                    )
                    .with_note(
                        "the language has no implicit \
                        conversions",
                    ),
                );
            }
        }
        Some((**item).clone())
    }
}
impl<'a> Checker<'a> {
    fn within(
        &mut self,
        at: &Expr,
        list: &Expr,
        span: Span,
    ) -> Option<Ty> {
        let right = self.expr(list, None).map(|t| t.behind().clone());
        if let Some(Ty::Map(key, _)) = right {
            let key = *key;
            if key_may_overflow(&key, &self.types) {
                self.notes
                    .sites
                    .note(span, Reason::ArithmeticOverflow);
            }
            if let Some(t) = self.expr(at, Some(&key)) {
                if *t.behind() != key {
                    self.sink.error(
                        codes::E4026,
                        format!(
                            "the key here is `{}`, but this is `{}`",
                            key.name(),
                            t.name()
                        ),
                        at.span,
                    );
                }
            }
            return Some(Ty::Bool);
        }
        let want = Ty::Int(IntWidth::signed(64));
        if let Some(t) = self.expr(at, Some(&want)) {
            if !matches!(t, Ty::Int(_)) {
                self.sink.error(
                    codes::E4026,
                    format!(
                        "left of `within`: a place, but this is `{}`",
                        t.name()
                    ),
                    at.span,
                );
            }
        }
        if let Some(t) = right {
            if !matches!(t, Ty::List(_)) {
                self.sink.push(
                    Diagnostic::error(
                        codes::E4025,
                        format!(
                            "right of `within` is a list or a map, \
but this is `{}`",
                            t.name()
                        ),
                        list.span,
                    )
                    .with_note("lists and maps have bounds"),
                );
            }
        }
        let _ = span;
        Some(Ty::Bool)
    }
}

#[cfg(test)]
mod index_tests {
    use super::tests::{fails_with, ok};

    #[test]
    fn a_place_reads_and_writes() {
        ok("main() { nums as mut List<int> = [10, 20];
                     nums[1] = 25;
                     nums[0] = nums[0] + 5;
                     print(\"{nums[0]} {nums[1]}\"); }");
        fails_with(
            "main() { nums as List<int> = [1]; nums[0] = 2; }",
            "`nums` cannot be written",
        );
    }

    #[test]
    fn a_place_is_an_integer_and_a_list_is_on_the_left() {
        fails_with(
            "main() { nums as List<int> = [1];
                             bad as int = nums[\"раз\"]; }",
            "a place is an integer, but this is `string`",
        );
        fails_with(
            "main() { n as int = 1; print(\"{n[0]}\"); }",
            "indexing takes from a list or a map, but this is `i64`",
        );
    }

    #[test]
    fn a_view_has_no_places() {
        let src = "main() { arena(bytes(64), \"т\") { |a|
                         buf as MutSpan<int> = a.alloc_zeroed(2);
                         buf[1] = 7; }; }";
        fails_with(src, "but this is `MutSpan<i64>`");
        let all = super::tests::diagnostics(src);
        assert!(
            all.iter().all(|d| !d.message.contains("`mut`")),
            "{:?}",
            all.iter().map(|d| &d.message).collect::<Vec<_>>()
        );
        ok("main() { arena(bytes(64), \"т\") { |a|
                buf as MutSpan<int> = a.alloc_zeroed(2);
                buf.set(1, 7)~; }; }");
    }

    #[test]
    fn a_string_is_not_indexed() {
        fails_with(
            "main() { text as string = \"AЖ\";
                             c as char = text[0]; }",
            "indexing takes from a list or a map, but this is \
             `string`",
        );
    }

    #[test]
    fn within_asks_about_a_place_in_a_list() {
        ok("main() { nums as List<int> = [1, 2]; i as int = 1;
                     if i within nums { print(\"{nums[i]}\"); } }");
        fails_with(
            "main() { nums as List<int> = [1];
                             if \"раз\" within nums { } }",
            "left of `within`: a place, but this is `string`",
        );
        fails_with(
            "main() { n as int = 1; if 0 within n { } }",
            "right of `within` is a list or a map, but this is `i64`",
        );
    }

    #[test]
    fn a_list_knows_its_ends() {
        ok("main() { nums as List<int> = [1, 2];
                     a as ~int = nums.first(); b as ~int = nums.last();
                     print(\"{nums.at(9).or(0)}\"); }");
        fails_with(
            "main() { nums as List<int> = [1];
                             bad as int = nums.at(0).or(\"раз\"); }",
            "the replacement has type `string`, but `i64` is needed",
        );
        fails_with(
            "main() { nums as List<int> = [1];
                             bad as int = nums.get_or(0, 1); }",
            "list has no method `get_or`",
        );
    }

    #[test]
    fn a_place_goes_through_fields() {
        ok("struct Row { cells as mut List<int>; }
            main() { r as mut Row = Row { cells = [1, 2] };
                     r.cells[0] = 9;
                     print(\"{r.cells[0]}\"); }");
    }

    #[test]
    fn a_map_copy_is_written_out() {
        ok("main() { m as mut Map<int, int> = Map();
                     m.put(1, 1);
                     n as Map<int, int> = m.copy();
                     print(\"{n}\"); }");
        fails_with(
            "main() { m as Map<int, List<int>> = Map();
                      n as Map<int, List<int>> = m.copy(); }",
            "holds storage of its own",
        );
        fails_with(
            "main() { m as Map<string, int> = Map();
                      n as Map<string, int> = m.copy(); }",
            "holds storage of its own",
        );
    }
}

impl<'a> Checker<'a> {
    fn map_method(
        &mut self,
        key: &Ty,
        value: &Ty,
        name: &str,
        span: Span,
        args: &[Expr],
        receiver: &Expr,
    ) -> Option<Ty> {
        let (params, result, writes): (Vec<Ty>, Ty, bool) = match name
        {
            "len" => (vec![], Ty::Int(IntWidth::signed(64)), false),
            "is_empty" => (vec![], Ty::Bool, false),
            "put" => {
                (vec![key.clone(), value.clone()], Ty::Unit, true)
            }
            "get" => (
                vec![key.clone()],
                Ty::Optional(Box::new(value.clone())),
                false,
            ),
            "keys" => {
                if !self.copyable(key) {
                    if self.missing_copyable(key).is_some() {
                        let whole = Ty::Map(
                            Box::new(key.clone()),
                            Box::new(value.clone()),
                        );
                        self.refuse_copy(key, &whole, span);
                    } else {
                        self.sink.push(
                            Diagnostic::error(
                                codes::E5016,
                                format!(
                                    "`keys` would copy every `{}` key: \
                                     one word would copy all of them",
                                    key.name()
                                ),
                                span,
                            )
                            .with_help(
                                "walk the map through a reference: \
                                 `view as Ref<...> = m.ref(); \
                                 for key in view`",
                            ),
                        );
                    }
                    return None;
                }
                (vec![], Ty::List(Box::new(key.clone())), false)
            }
            "copy" => {
                let whole = Ty::Map(
                    Box::new(key.clone()),
                    Box::new(value.clone()),
                );
                if !self.copyable(key) {
                    self.refuse_copy(key, &whole, span);
                    return None;
                }
                if !self.copyable(value) {
                    self.refuse_copy(value, &whole, span);
                    return None;
                }
                (vec![], whole, false)
            }
            other => {
                let said = Diagnostic::error(
                    codes::E4012,
                    format!("map has no method `{other}`"),
                    span,
                );
                self.sink.push(if other == "get_or" {
                    said.with_note("ask and replace: `m.get(k).or(d)`")
                } else {
                    said.with_note(
                        "there are: len, is_empty, put, get, keys, \
                         copy",
                    )
                });
                return None;
            }
        };
        if writes && !self.writable(receiver) {
            self.sink.push(
                Diagnostic::error(
                    codes::E5005,
                    format!(
                        "`{name}` changes the map, but it is \
declared without `mut`"
                    ),
                    receiver.span,
                )
                .with_note("if it must change, write `as mut`"),
            );
        }
        if args.len() != params.len() {
            self.sink.error(
                codes::E4009,
                format!(
                    "wrong number of arguments for `{name}`: \
                    expected {}, passed {}",
                    params.len(),
                    args.len()
                ),
                span,
            );
        }
        if name == "get" {
            self.read_arguments(args, &params);
        } else {
            self.arguments(args, &params);
        }
        if writes {
            self.args_escape(receiver, args);
        }
        Some(result)
    }
}

impl<'a> Checker<'a> {
    fn bind_vars(
        &mut self,
        declared: &Ty,
        actual: &Ty,
        bound: &mut HashMap<String, Ty>,
        at: Span,
    ) {
        match (declared, actual) {
            (Ty::Var(name), actual) => {
                if !self.binding_fits(Some(name), actual, at) {
                    return;
                }
                if effect_symbol(actual) {
                    self.untyped_symbol(name, at);
                    return;
                }
                match bound.get(name) {
                    None => {
                        bound.insert(name.clone(), actual.clone());
                    }
                    Some(first) if first != actual => {
                        self.sink.push(
                            Diagnostic::error(
                                codes::E4032,
                                format!(
                                    "`{name}` is already inferred as \
                                     `{}`, but here it is `{}`",
                                    first.name(),
                                    actual.name()
                                ),
                                at,
                            )
                            .with_note(
                                "one type parameter is one type for the \
                                 whole call",
                            ),
                        );
                    }
                    Some(_) => {}
                }
            }
            (Ty::Ref(a), Ty::Ref(b))
            | (Ty::MutRef(a), Ty::MutRef(b))
            | (Ty::Ptr(a), Ty::Ptr(b))
            | (Ty::MutPtr(a), Ty::MutPtr(b)) => {
                self.bind_vars(a, b, bound, at)
            }
            (Ty::List(a), Ty::List(b)) => {
                self.bind_vars(a, b, bound, at)
            }
            (Ty::Span(a), Ty::Span(b))
            | (Ty::MutSpan(a), Ty::MutSpan(b)) => {
                self.bind_vars(a, b, bound, at)
            }
            (Ty::Optional(a), Ty::Optional(b)) => {
                self.bind_vars(a, b, bound, at)
            }
            (Ty::Map(ka, va), Ty::Map(kb, vb)) => {
                self.bind_vars(ka, kb, bound, at);
                self.bind_vars(va, vb, bound, at);
            }
            (Ty::Fn(want), Ty::Fn(got)) => {
                for (a, b) in want.params.iter().zip(&got.params) {
                    self.bind_vars(a, b, bound, at);
                }
                if let (Some(a), Some(b)) = (&want.result, &got.result) {
                    self.bind_vars(a, b, bound, at);
                }
            }
            (Ty::Data(a, xs), Ty::Data(b, ys)) if a == b => {
                for (x, y) in xs.iter().zip(ys) {
                    self.bind_vars(x, y, bound, at);
                }
            }
            _ => {}
        }
    }

    fn untyped_symbol(&mut self, name: &str, at: Span) {
        self.sink.push(
            Diagnostic::error(
                codes::E4002,
                format!(
                    "`{name}` cannot carry the effect parameter \
                     of this value"
                ),
                at,
            )
            .with_note("an inferred type argument forgets whose `(E)` \
                        it was")
            .with_note(
                "write the type in full with `::<...>` or take a `(F)` \
                 parameter",
            ),
        );
    }

    fn binding_fits(
        &mut self,
        name: Option<&str>,
        actual: &Ty,
        at: Span,
    ) -> bool {
        let into = match name {
            Some(name) => format!("`{name}`"),
            None => "a type argument".to_string(),
        };
        let said = if matches!(actual, Ty::Ref(_) | Ty::MutRef(_)) {
            Some(format!(
                "a reference does not go into {into}: through it \
                 the reference could leave"
            ))
        } else if holds_ptr(actual) {
            Some(format!(
                "a pointer `{}` does not go into {into}: through it \
                 the pointer could leave",
                actual.name()
            ))
        } else if holds_cell(actual) {
            Some(format!(
                "cell owner `{}` does not go into {into}: pass `&c` \
                 as `Addr<...>` instead",
                actual.name()
            ))
        } else {
            None
        };
        let Some(message) = said else {
            return true;
        };
        self.sink.push(Diagnostic::error(codes::E5018, message, at));
        false
    }

    fn substitute(ty: &Ty, bound: &HashMap<String, Ty>) -> Ty {
        Self::substituted(ty, bound, &EffectSubst::new())
    }

    fn substituted(
        ty: &Ty,
        bound: &HashMap<String, Ty>,
        effects: &EffectSubst,
    ) -> Ty {
        match ty {
            Ty::Var(name) => {
                bound.get(name).cloned().unwrap_or_else(|| ty.clone())
            }
            Ty::List(t) => Ty::List(Box::new(Self::substituted(
                t, bound, effects,
            ))),
            Ty::Optional(t) => Ty::Optional(Box::new(Self::substituted(
                t, bound, effects,
            ))),
            Ty::Span(t) => Ty::Span(Box::new(Self::substituted(
                t, bound, effects,
            ))),
            Ty::MutSpan(t) => Ty::MutSpan(Box::new(Self::substituted(
                t, bound, effects,
            ))),
            Ty::Ref(t) => Ty::Ref(Box::new(Self::substituted(
                t, bound, effects,
            ))),
            Ty::MutRef(t) => Ty::MutRef(Box::new(Self::substituted(
                t, bound, effects,
            ))),
            Ty::Ptr(t) => Ty::Ptr(Box::new(Self::substituted(
                t, bound, effects,
            ))),
            Ty::MutPtr(t) => Ty::MutPtr(Box::new(Self::substituted(
                t, bound, effects,
            ))),
            Ty::Map(k, v) => Ty::Map(
                Box::new(Self::substituted(k, bound, effects)),
                Box::new(Self::substituted(v, bound, effects)),
            ),
            Ty::Data(name, args) => Ty::Data(
                name.clone(),
                args.iter()
                    .map(|arg| Self::substituted(arg, bound, effects))
                    .collect(),
            ),
            Ty::Fn(sig) => Ty::Fn(sig.substitute(
                |ty| Self::substituted(ty, bound, effects),
                effects,
            )),
            other => other.clone(),
        }
    }

    fn bind_args(
        &mut self,
        args: &[Expr],
        params: &[Ty],
        bound: &mut HashMap<String, Ty>,
    ) -> Vec<usize> {
        let mut said = Vec::new();
        let mut order: Vec<usize> =
            (0..args.len().min(params.len())).collect();
        order.sort_by_key(|&i| Self::leans_on_place(&args[i]));
        for i in order {
            let (a, want) = (&args[i], &params[i]);
            let hint = Self::substitute(want, bound);
            let place = (Self::leans_on_place(a) > 0
                && !Self::holds_var(&hint))
            .then_some(&hint);
            let before = self.sink.error_count();
            if let Some(actual) = self.expr(a, place) {
                self.bind_vars(want, &actual, bound, a.span);
            }
            if self.sink.error_count() > before {
                said.push(i);
            }
        }
        said
    }

    fn holds_var(ty: &Ty) -> bool {
        match ty {
            Ty::Var(_) => true,
            Ty::List(t) | Ty::Optional(t) => Self::holds_var(t),
            Ty::Map(k, v) => Self::holds_var(k) || Self::holds_var(v),
            Ty::Data(_, args) => args.iter().any(Self::holds_var),
            Ty::Fn(sig) => sig.params.iter().any(Self::holds_var)
                || sig.result.as_deref().is_some_and(Self::holds_var),
            _ => false,
        }
    }

    fn check_bounds(&mut self, wanted: &[(String, Caps, Ty, Span)]) {
        if wanted.is_empty() {
            return;
        }
        let tables = Tables {
            enums: self.enums,
            types: self.types,
            payloads: self.payloads,
        };
        for (name, want, ty, at) in wanted {
            capabilities::check_bound(
                name,
                *want,
                ty,
                &cap_env(&self.caps),
                *at,
                &tables,
                self.sink,
            );
        }
    }

    fn leans_on_place(e: &Expr) -> u8 {
        match &e.kind {
            ExprKind::Int(_) | ExprKind::Float(_) => 1,
            ExprKind::Unary {
                op: UnOp::Neg,
                value,
            } if matches!(
                value.kind,
                ExprKind::Int(_) | ExprKind::Float(_)
            ) =>
            {
                1
            }
            ExprKind::Empty => 2,
            ExprKind::ListLit(items) if items.is_empty() => 2,
            _ => 0,
        }
    }
}
fn bind_of(generics: &[String], args: &[Ty]) -> HashMap<String, Ty> {
    generics.iter().cloned().zip(args.iter().cloned()).collect()
}

fn effect_symbol(ty: &Ty) -> bool {
    match ty {
        Ty::Fn(sig) => {
            sig.has_trace_vars()
                || sig.params.iter().any(effect_symbol)
                || sig.result.as_deref().is_some_and(effect_symbol)
        }
        Ty::List(t) | Ty::Optional(t) | Ty::Span(t) | Ty::MutSpan(t)
        | Ty::Ref(t) | Ty::MutRef(t) | Ty::Ptr(t) | Ty::MutPtr(t) => {
            effect_symbol(t)
        }
        Ty::Map(k, v) => effect_symbol(k) || effect_symbol(v),
        Ty::Data(_, args) => args.iter().any(effect_symbol),
        _ => false,
    }
}

fn check_type_params(
    program: &Program,
    enums: &HashMap<String, Vec<String>>,
    types: &HashMap<String, TypeInfo>,
    sink: &mut Sink,
) {
    let params = program
        .functions
        .iter()
        .flat_map(|f| type_pairs(&f.generics))
        .chain(program.types.iter().flat_map(|d| d.generics.clone()));
    for (name, at) in params {
        let hides = types.contains_key(&name)
            || enums.contains_key(&name)
            || is_builtin_type(&name);
        if hides {
            sink.push(
                Diagnostic::error(
                    codes::E3009,
                    format!(
                        "type parameter `{name}` hides the type \
                         `{name}`"
                    ),
                    at,
                )
                .with_label("this parameter hides a type")
                .with_note("give the parameter another name"),
            );
        }
    }
}

#[cfg(test)]
mod generic_tests {
    use super::tests::{errors, fails_with, ok};

    const ID: &str = "identity<T>(value as T) as T { return value; }
                      ";

    #[test]
    fn one_body_serves_every_type() {
        ok(&format!(
            "{ID}main() {{ a as int = identity(1);
                     b as string = identity(\"раз\");
                     print(\"{{a}} {{b}}\"); }}"
        ));
    }

    #[test]
    fn the_answer_keeps_the_type_of_the_argument() {
        fails_with(
            &format!(
                "{ID}main() {{ a as string = identity(1);
                             }}"
            ),
            "declared type `string`, but the value has type `i64`",
        );
    }

    #[test]
    fn one_name_means_one_type_per_call() {
        fails_with(
            "pair<T>(a as T, b as T) as T { return a; }
                    main() { x as int = pair(1, \"два\"); }",
            "`T` is already inferred as `string`, but here it is \
             `i64`",
        );
    }

    #[test]
    fn a_parameter_is_inferred_through_a_declared_generic_type() {
        ok("struct Box<T> { v as T; }
            unbox<T>(b as Box<T>) as T { return b.v; }
            deep<U>(b as Box<Box<Box<U>>>) as U {
                return unbox(unbox(unbox(b)));
            }
            main() {
                b as Box<Box<Box<i8>>> =
                    Box { v = Box { v = Box { v = 7 } } };
                n as i8 = deep(b);
                print(\"{n}\");
            }");
        fails_with(
            "struct Box<T> { v as T; }
             same<T>(a as Box<T>, b as Box<T>) as T { return a.v; }
             main() {
                 x as Box<int> = Box { v = 1 };
                 y as Box<string> = Box { v = \"два\" };
                 same(x, y)~;
             }",
            "`T` is already inferred as `i64`, but here it is \
             `string`",
        );
    }

    #[test]
    fn a_literal_takes_its_type_from_the_other_arguments() {
        ok("same<T>(a as T, b as T) as T { return b; }
            pick<T>(a as ~T, d as T) as T { return a.or(d); }
            main() {
                x as i8 = 1;
                y as i8 = same(x, 2);
                z as i8 = same(2, x);
                small as ~i8 = 3;
                w as i8 = pick(small, 4);
                print(\"{y} {z} {w}\");
            }");
    }

    #[test]
    fn a_parameter_is_inferred_from_arguments_only() {
        fails_with(
            "default_value<T>() as ~T { nothing as List<T> = [];
             return nothing.first(); }
                    main() { x as ~int = default_value(); }",
            "nothing to infer `T` from",
        );
    }

    #[test]
    fn a_parameter_type_is_opaque() {
        fails_with(
            "twice<T>(v as T) as T { return v + v; }
                    main() { }",
            "`+` does not apply to `T`",
        );
        ok("hold<T>(v as T) as List<T> {
                result as mut List<T> = [];
                result.push(v);
                return result; }
            main() { got as List<int> = hold(1); print(\"{got}\"); }");
    }

    #[test]
    fn a_parameter_is_inferred_through_shape() {
        ok("firstOf<T>(items as List<T>, fallback as T) as T {
                return items.at(0).or(fallback); }
            main() { n as int = firstOf([1, 2], 0); print(\"{n}\");
            }");
    }

    #[test]
    fn a_type_name_lives_only_inside_its_function() {
        fails_with(
            "identity<T>(value as T) as T { return value; }
                    main() { x as T = 1; }",
            "unknown type `T`",
        );
    }

    #[test]
    fn a_type_may_be_generic_too() {
        ok("struct Box<T> { value as T; }
            main() { b as Box<int> = Box { value = 1 };
                     w as Box<string> = Box { value = \"раз\" };
                     print(\"{b.value} {w.value}\"); }");
    }

    #[test]
    fn a_generic_type_needs_its_arguments() {
        fails_with(
            "struct Box<T> { value as T; }
                    main() { b as Box = Box { value = 1 }; }",
            "unknown type `Box`",
        );
        fails_with(
            "struct Box<T> { value as T; }
                    main() { b as Box<int, string> = Box { value = 1
                    }; }",
            "unknown type `Box<int, string>`",
        );
    }

    #[test]
    fn a_field_of_a_generic_keeps_the_argument() {
        fails_with(
            "struct Box<T> { value as T; }
                    main() { b as Box<int> = Box { value = 1 };
                             s as string = b.value; }",
            "declared type `string`, but the value has type `i64`",
        );
    }

    #[test]
    fn a_generic_entity_builds_and_answers() {
        ok("entity Holder<T> {
                value as mut T;
                make(value as T) as State { State { value = value } }
                replace(value as T) mut { state.value = value; } }
            main() { c as mut Holder<int> = Holder(7);
                     c.replace(9);
                     print(\"{c.value}\"); }");
        fails_with(
            "entity Holder<T> {
                        value as mut T;
                        make(value as T) as State { State { value =
                        value } } }
                    main() { c as Holder<int> = Holder(\"раз\"); }",
            "declared type `Holder<i64>`, but the value has type \
             `Holder<string>`",
        );
    }

    #[test]
    fn a_type_parameter_does_not_hide_a_type() {
        fails_with(
            "struct Item { n as int; }
                    keep<Item>(value as Item) as Item { return value; }
                    main() { }",
            "type parameter `Item` hides the type `Item`",
        );
        fails_with(
            "keep<int>(value as int) as int { return value; }
                    main() { }",
            "type parameter `int` hides the type `int`",
        );
        fails_with(
            "struct Box<Box> { value as Box; }
                    main() { }",
            "type parameter `Box` hides the type `Box`",
        );
        ok("keep<Item>(value as Item) as Item { return value; }
            main() { print(\"{keep(1)}\"); }");
    }

    #[test]
    fn one_mistake_in_a_call_is_one_message() {
        let pair = "pair<T>(a as T, b as T) as T { return a; }
                    struct Two<T> { a as T; b as T; }
                    entity Held<T> { a as T; b as T;
                        make(a as T, b as T) as State {
                            State { a = a, b = b } } }";
        let cases = [
            (
                "x as int = pair(nope, 1);",
                "name `nope` is not declared",
            ),
            (
                "x as int = pair(1, \"два\");",
                "`T` is already inferred as `string`, but here it is \
                 `i64`",
            ),
            (
                "h as Held<int> = Held(nope, 1);",
                "name `nope` is not declared",
            ),
            (
                "h as Held<int> = Held(1, \"два\");",
                "`T` is already inferred as `string`, but here it is \
                 `i64`",
            ),
            (
                "x as Two<int> = pair(Two { a = nope, b = 1 },
                                      Two { a = 1, b = 2 });",
                "name `nope` is not declared",
            ),
        ];
        for (line, only) in cases {
            assert_eq!(
                errors(&format!("{pair} main() {{ {line} }}")),
                [only],
                "{line}"
            );
        }
    }

    #[test]
    fn an_empty_constructor_takes_the_parameter_from_the_place() {
        ok("entity Box<T> {
                filled as mut bool;
                make() as State { State { filled = false } }
                fill(_v as T) mut { state.filled = true; }
                ready() as bool { return state.filled; }
            }
            boxed() as Box<int> { return Box(); }
            main() {
                p as mut Box<int> = Box();
                p.fill(1);
                print(p.ready());
                q as mut Box<int> = boxed();
                q.fill(2);
                print(q.ready());
            }");
    }

    #[test]
    fn a_partially_inferred_constructor_takes_the_rest_from_the_place() {
        ok("entity Box<T, U> {
                first as mut ~T;
                second as mut ~U;
                make(a as T) as State { State { first = a, second~ } }
            }
            main() {
                p as Box<int, string> = Box(1);
                print(p.first.or(0));
            }");
    }

    #[test]
    fn a_place_does_not_save_a_constructor_from_nothing_to_infer() {
        fails_with(
            "entity Box<T> {
                filled as mut bool;
                make() as State { State { filled = false } }
             }
             main() { Box(); }",
            "nothing to infer `T` from",
        );
    }

    #[test]
    fn a_place_and_an_argument_must_mean_one_type() {
        fails_with(
            "entity Pair<T> {
                value as mut ~T;
                make(v as T) as State { State { value = v } }
             }
             main() { wrong as Pair<string> = Pair(1); }",
            "declared type `Pair<string>`, but the value has type \
             `Pair<i64>`",
        );
    }
}

mod cost;
pub use cost::{
    search_walks, spending, spending_in, spending_with_constants,
    SearchWalk, Spend, SpendKind,
};
pub use type_sizes::{Layout, Size, tag_bytes};

#[cfg(test)]
mod cost_tests {
    use super::spending;
    use super::tests::fails_with;
    use lang_diagnostics::{Sink, SourceFile};
    use lang_lexer::Lexer;

    fn spent(src: &str) -> Vec<&'static str> {
        let file = SourceFile::new(0, "проба", src);
        let mut sink = Sink::new();
        let tokens = Lexer::new(&file, &mut sink).tokenize();
        let program = lang_parser::parse(tokens, &mut sink);
        spending(&program).iter().map(|s| s.what).collect()
    }

    #[test]
    fn scalars_ask_for_nothing() {
        assert!(spent(
            "main() { a as mut int = 1;
                                while a < 10 { a = a + 1; }
                                if a > 5 { a = 0; } }"
        )
        .is_empty());
    }

    #[test]
    fn brackets_are_the_place() {
        assert_eq!(
            spent("main() { a as List<int> = [1, 2]; }"),
            vec!["list"]
        );
    }

    #[test]
    fn a_value_costs_nothing_and_a_reference_costs() {
        assert!(spent(
            "struct Point { x as int; }
                       main() { p as Point = Point { x = 1 }; }"
        )
        .is_empty());
        assert_eq!(
            spent(
                "entity Box { value as int; }
                          main() { b as Box = Box { value = 1 }; }"
            ),
            vec!["reference"]
        );
    }

    #[test]
    fn substitution_builds_a_string() {
        assert_eq!(
            spent("main() { a as int = 1; s = \"{a}\"; }"),
            vec!["string"]
        );
        assert!(
            spent("main() { a as int = 1; print(\"{a}\"); }")
                .is_empty()
        );
        assert!(spent("main() { print(\"раз\"); }").is_empty());
    }

    #[test]
    fn printed_substitution_spends_its_parts() {
        assert_eq!(
            spent(
                "main() {
                     xs as List<int> = [1];
                     print(\"{xs.copy()}\");
                 }"
            ),
            vec!["list", "copy", "indirection"]
        );
    }

    #[test]
    fn growth_is_a_place_too() {
        assert_eq!(
            spent(
                "main() { a as mut List<int> = [];
                                   a.push(1); }"
            ),
            vec!["list", "growth", "indirection"]
        );
    }

    #[test]
    fn a_default_is_a_place_too() {
        assert_eq!(
            spent(
                "struct Box { xs as List<int> = [1]; }
                   main() { b as Box = Box {}; }"
            ),
            vec!["list"]
        );
        assert_eq!(
            spent(
                "struct Box { xs as List<int> = [1]; }
                   main() { b as Box = Box { xs = [2] }; }"
            ),
            vec!["list"]
        );
    }

    #[test]
    fn places_come_in_the_order_of_the_text() {
        assert_eq!(
            spent(
                "main() { a as List<int> = [1];
                                   b as List<int> = [2];
                                   print(\"{a} {b}\"); }"
            ),
            vec![
                "list",
                "list",
                "indirection",
                "indirection"
            ]
        );
    }

    #[test]
    fn a_pure_body_may_not_write_through_a_list() {
        fails_with(
            "f(xs as MutRef<List<int>>) (pure) { xs[0] = 9; }

             main() {
                 xs as mut List<int> = [1];
                 edit as MutRef<List<int>> = xs.mut_ref();
                 f(edit);
                 print(\"{xs[0]}\");
             }",
            "pure",
        );
    }

    #[test]
    fn a_pure_body_may_not_write_through_a_field_holding_a_list() {
        fails_with(
            "struct P { items as mut List<int>; }

             f(p as MutRef<P>) (pure) { p.items[0] = p.items[0] + 1; }

             main() {
                 p as mut P = P { items = [1] };
                 edit as MutRef<P> = p.mut_ref();
                 f(edit);
                 print(\"{p.items[0]}\");
             }",
            "pure",
        );
    }

    #[test]
    fn a_contract_sees_through_a_call() {
        fails_with(
            "noisy() as int {
                 print(\"шум\");
                 return 1;
             }

             quiet() as int (pure) {
                 return noisy();
             }

             main() { print(\"{quiet()}\"); }",
            "pure",
        );
    }

    #[test]
    fn an_arena_a_realm_and_an_ask_are_all_spending() {
        let said = spent(
            "cell W {
                 n as mut int = 0;

                 make() as State {
                     State { n = 0 }
                 }

                 ping() as int {
                     return state.n;
                 }
             }

             main() {
                 got as int = arena(bytes(64), \"т\") {
                     |a| a.alloc_zeroed(4).len
                 };
                 w as Cell<W> = create W();
                 w.ask().ping()~;
                 got~;
             }",
        );
        assert!(said.contains(&"arena"), "{said:?}");
        assert!(said.contains(&"cell"), "{said:?}");
        assert!(said.contains(&"request"), "{said:?}");
    }
}

struct InferCall {
    name: String,
    at: Span,
    on_value: bool,
}

fn collect_acts(
    statements: &[Stmt],
    resolution: &Resolution,
    names: &mut Vec<InferCall>,
) {
    capture_copy_calls(statements, names);
    first_where(statements, &mut |e| {
        let (name, at, on_value) = match &e.kind {
            ExprKind::MethodCall { name, .. } => {
                (name.clone(), e.span, true)
            }
            ExprKind::Call { callee, .. } => {
                match nested_call_target(callee, e.span, resolution) {
                    Some(key) => (key, e.span, false),
                    None if resolution
                        .local_call(callee, e.span)
                        .is_some() =>
                    {
                        return None;
                    }
                    None => (callee.clone(), e.span, false),
                }
            }
            ExprKind::Create { name, .. } => {
                (name.clone(), e.span, false)
            }
            ExprKind::SearchCall { head, .. } => match &**head {
                SearchHead::Arg(arg) => match &arg.kind {
                    ExprKind::Name(name)
                        if resolution.use_at(arg.span).is_none() =>
                    {
                        (name.clone(), arg.span, false)
                    }
                    _ => return None,
                },
                _ => return None,
            },
            _ => return None,
        };
        names.push(InferCall {
            name,
            at,
            on_value,
        });
        None
    });
}

fn capture_copy_calls(statements: &[Stmt], names: &mut Vec<InferCall>) {
    first_where(statements, &mut |e| {
        if let ExprKind::Fn(f) = &e.kind {
            for c in &f.captures {
                if c.copy {
                    names.push(InferCall {
                        name: "copy".to_string(),
                        at: c.span,
                        on_value: true,
                    });
                }
            }
        }
        None
    });
}

fn nested_call_target(
    callee: &str,
    at: Span,
    resolution: &Resolution,
) -> Option<String> {
    let head = Expr::call_head(callee, at);
    let id = resolution.use_at(head.span)?;
    let info = resolution.binding(id)?;
    (info.kind == lang_tree::BindingKind::Function).then(|| {
        format!("{}@{}${}", info.name, info.span.file, info.span.start)
    })
}

fn call_edges(
    found: &[InferCall],
    program: &Program,
    receivers: &HashMap<(u32, u32, u32), Ty>,
) -> Vec<(String, Span)> {
    found
        .iter()
        .flat_map(|c| {
            let to = if is_nested_vertex(&c.name) {
                vec![c.name.clone()]
            } else {
                targets(c, program, receivers)
            };
            to.into_iter().map(|to| (to, c.at))
        })
        .collect()
}

pub const CONTRACT_WORDS: [(&str, &str); 7] = [
    ("no_alloc", "the body asks for no memory"),
    ("pure", "no observable actions at all"),
    ("stateless", "the body reads no external state"),
    ("idempotent", "a repeated call leaves no trace"),
    ("thread_safe", "a call from two threads is safe"),
    ("parallel", "the order of calls is not observable"),
    ("reentrant", "a call in the middle of a call is safe"),
];

pub const OBSERVABLE: [&str; 20] = [
    "alloc", "panic", "fs", "net", "env", "proc", "signal", "hw",
    "asm", "ffi", "irq", "conc", "block", "wait", "time", "crypto",
    "rand", "nondet", "unsafe", "io",
];

pub const WRITE: &str = "write";

const WIDER: [(&str, &str); 11] = [
    ("asm", "hw"),
    ("hw", "ffi"),
    ("ffi", "io"),
    ("io", "fs"),
    ("io", "net"),
    ("ffi", "alloc"),
    ("ffi", "panic"),
    ("hw", "alloc"),
    ("hw", "panic"),
    ("asm", "alloc"),
    ("asm", "panic"),
];

fn covers(declared: &str, used: &str) -> bool {
    declared == used
        || WIDER.iter().any(|(w, n)| *w == declared && covers(n, used))
}

const FORBIDS: [(&str, &[&str]); 6] = [
    ("no_alloc", &["alloc"]),
    ("stateless", &READS),
    ("idempotent", &WRITES),
    (
        "thread_safe",
        &["unsafe", "ffi", "asm", "hw", "irq", "block"],
    ),
    ("parallel", &WRITES),
    (
        "reentrant",
        &["conc", "unsafe", "ffi", "asm", "hw", "irq", "block"],
    ),
];

const READS: [&str; 13] = [
    "fs", "net", "env", "time", "rand", "nondet", "conc", "unsafe",
    "ffi", "asm", "hw", "irq", "block",
];

const WRITES: [&str; 16] = [
    "fs", "net", "env", "time", "rand", "nondet", "conc", "unsafe",
    "ffi", "asm", "hw", "irq", "block", "io", "panic", WRITE,
];

fn forbidden(contract_word: &str, fact: &str) -> bool {
    if fact == "panic" {
        return false;
    }
    if contract_word == "pure" {
        return true;
    }
    FORBIDS
        .iter()
        .find(|(p, _)| *p == contract_word)
        .is_some_and(|(_, list)| list.contains(&fact))
}

fn panic_may_be_a_question() -> &'static str {
    "`panic` may be a question: `xs.at(i)` and `a.div(b)` return \
     `~T` instead of stopping; `m.get(k)` asks whether the key \
     exists; `i within xs` asks whether the place exists"
}

fn broken(contract_word: &str) -> &'static str {
    match contract_word {
        "no_alloc" => "contract `no_alloc`: body allocates memory",
        "pure" => "contract `pure`: body touches the outside world",
        "idempotent" => "contract `idempotent`: call leaves a trace",
        "parallel" => "contract `parallel`: call order is observable",
        "stateless" => {
            "contract `stateless`: body reads external state"
        }
        "thread_safe" => {
            "contract `thread_safe`: two threads are unsafe"
        }
        _ => "contract `reentrant`: reentry is unsafe",
    }
}

fn check_effects(
    f: &Function,
    writes: &write_analysis::WriteAnalysis,
    program: &Program,
    cost: &cost::Cost,
    panics: &[Span],
    question_panics: &[Span],
    sink: &mut Sink,
) {
    let contracts = contract_words_of(f);
    let scope = effect_scope_around(program, f);
    let spec = ContractSpec::from_effects(
        f.effects.as_deref(),
        &scope,
    );
    let mut declared: Vec<(&'static str, Span)> = Vec::new();
    let mut vars: Vec<(&str, Span)> = Vec::new();
    let mut seen: Vec<&str> = Vec::new();
    for (name, span) in declared_effects(f) {
        if scope.iter().any(|(word, _)| word == name) {
            if seen.contains(&name.as_str()) {
                sink.error(
                    codes::E3003,
                    format!("`{name}` is already in the list"),
                    *span,
                );
                continue;
            }
            seen.push(name.as_str());
            vars.push((name.as_str(), *span));
            continue;
        }
        let contract_word =
            CONTRACT_WORDS.iter().find(|(p, _)| p == name);
        let observable = OBSERVABLE.iter().find(|e| *e == name);
        let Some(known) =
            contract_word.map(|(p, _)| *p).or(observable.copied())
        else {
            let said = Diagnostic::error(
                codes::E6001,
                format!(
                    "the word `{name}` is not allowed in the \
                    list"
                ),
                *span,
            )
            .with_note(
                "there are behaviour contracts and catalogue \
                    effects",
            );
            sink.push(if name == WRITE {
                said.with_note(
                    "`write` is a trace fact, not a catalogue \
                        effect",
                )
                .with_note(
                    "mutation permission is expressed by the \
                        signature: `MutRef<T>`, `MutSpan<T>`, \
                        `as mut`, or a `mut` method",
                )
            } else {
                said
            });
            continue;
        };
        if seen.contains(&known) {
            sink.error(
                codes::E3003,
                format!("`{name}` is already in the list"),
                *span,
            );
            continue;
        }
        seen.push(known);
        if contract_word.is_none() {
            declared.push((known, *span));
        }
    }

    let mut at_odds = false;
    for (effect, span) in &declared {
        let against = contracts.iter().find(|p| forbidden(p, effect));
        if let Some(contract_word) = against {
            at_odds = true;
            let mut d = Diagnostic::error(
                codes::E6014,
                format!("`{contract_word}` and `{effect}` contradict"),
                *span,
            )
            .with_note("one allows what the other forbids");
            if !seen.contains(contract_word) {
                d = d.with_note(format!(
                    "`{contract_word}` is not written but follows"
                ));
            }
            sink.push(d);
        }
    }
    if let Some((name, span)) = vars.first() {
        let against = declared_effects(f).iter().find_map(|(word, _)| {
            CONTRACT_WORDS
                .iter()
                .find(|(p, _)| p == word)
                .filter(|(p, _)| {
                    !contracts::contract_forbids(p).is_empty()
                })
        });
        if let Some((word, _)) = against {
            at_odds = true;
            sink.push(
                Diagnostic::error(
                    codes::E6014,
                    format!("`{word}` and `({name})` contradict"),
                    *span,
                )
                .with_note("one allows what the other forbids")
                .with_note(
                    "a contract parameter is not narrowed: its \
                     facts are known only at the call",
                ),
            );
        }
    }
    if at_odds {
        return;
    }

    let mut used = own_effects(&f.body, cost, panics, program);
    if !used.iter().any(|(e, _, _)| *e == "panic")
        && let Some(span) = requires_panic(
            &f.requires,
            panics,
            program,
            &cost.resolution,
        )
    {
        used.push(("panic", span, None));
    }
    if let Some(at) = writes.own_write(&f.name) {
        used.push((WRITE, at, None));
    }

    let mut said: Vec<(&str, Span)> = Vec::new();
    for (effect, span, _) in &used {
        if let Some(contract_word) = blamed(&contracts, effect) {
            if said.contains(&(contract_word, *span)) {
                continue;
            }
            said.push((contract_word, *span));
            sink.push(
                Diagnostic::error(
                    codes::E6002,
                    broken(contract_word),
                    *span,
                )
                .with_note(format!(
                    "here the body has effect `{effect}`"
                )),
            );
        }
    }

    let bounded = spec.trace.is_some()
        && (!declared.is_empty()
            || !vars.is_empty()
            || contracts.is_empty());
    if !bounded {
        return;
    }
    let mut shown: Vec<String> =
        declared.iter().map(|(word, _)| word.to_string()).collect();
    for (name, _) in &vars {
        shown.push(format!("({name})"));
    }
    if shown.is_empty() && spec.trace.is_some() {
        shown.push("()".to_string());
    }
    let trace = spec.trace.as_ref().expect("bounded trace");
    for (effect, span, condition) in &used {
        if !OBSERVABLE.contains(effect) {
            continue;
        }
        let covered = match condition {
            Some(id) => trace.vars.contains(id),
            None => contracts::effect_bit(effect).is_some_and(|bit| {
                spec.boundary().mask.contains(bit)
            }),
        };
        if covered {
            continue;
        }
        let mut said = Diagnostic::error(
            codes::E6001,
            format!("effect `{effect}` is not declared"),
            *span,
        )
        .with_note(format!("declared: {}", shown.join(", ")));
        if *effect == "panic" && question_panics.contains(span) {
            said = said.with_note(panic_may_be_a_question());
        }
        sink.push(said);
    }
}

fn blamed<'a>(contracts: &[&'a str], fact: &str) -> Option<&'a str> {
    contracts
        .iter()
        .find(|p| **p != "pure" && forbidden(p, fact))
        .or_else(|| contracts.iter().find(|p| forbidden(p, fact)))
        .copied()
}

fn signed_bodies(program: &Program) -> Vec<Function> {
    let mut out = Vec::new();
    for d in &program.types {
        let signed = d.make.as_ref().filter(|m| m.effects.is_some());
        if let Some(m) = signed {
            out.push(Function {
                vis: m.vis,
                name: format!("{}.make", d.name),
                effects: m.effects.clone(),
                requires: Vec::new(),
                generics: Vec::new(),
                name_span: m.span,
                params: m.params.clone(),
                result: None,
                body: m.body.clone(),
            });
        }
        for m in d.methods.iter().filter(|m| m.effects.is_some()) {
            out.push(Function {
                vis: m.vis,
                name: format!("{}.{}", d.name, m.name),
                effects: m.effects.clone(),
                requires: Vec::new(),
                generics: Vec::new(),
                name_span: m.name_span,
                params: m.params.clone(),
                result: m.result.clone(),
                body: m.body.clone(),
            });
        }
    }
    out
}

fn nested_functions(program: &Program) -> Vec<&Function> {
    let mut out = Vec::new();
    lang_tree::walk::blocks(program, &mut |b| {
        for s in &b.statements {
            if let Stmt::Fn(f) = s {
                out.push(f.as_ref());
            }
        }
    });
    lang_tree::walk::expressions(program, &mut |e| {
        if let ExprKind::Fn(f) = &e.kind {
            out.push(&f.function);
        }
    });
    out
}

fn nested_with_generics(
    program: &Program,
) -> Vec<(&Function, Vec<String>)> {
    nested_functions(program)
        .into_iter()
        .map(|f| (f, generics_around(program, f.name_span)))
        .collect()
}

fn generics_around(program: &Program, at: Span) -> Vec<String> {
    let names = |g: &[(String, Span)]| -> Vec<String> {
        g.iter().map(|(n, _)| n.clone()).collect()
    };
    let inside = |span: Span| {
        span.file == at.file
            && span.start <= at.start
            && at.end <= span.end
    };
    for f in &program.functions {
        if inside(f.body.span) {
            return type_names(&f.generics);
        }
    }
    for d in &program.types {
        if let Some(m) = &d.make
            && inside(m.body.span)
        {
            return names(&d.generics);
        }
        for m in &d.methods {
            if inside(m.body.span) {
                return names(&d.generics);
            }
        }
    }
    Vec::new()
}

fn nested_signed(program: &Program) -> Vec<Function> {
    let mut out = Vec::new();
    for f in nested_functions(program) {
        let mut copy = f.clone();
        copy.name = nested_key(f);
        out.push(copy);
    }
    out
}

fn nested_key(f: &Function) -> String {
    format!("{}@{}${}", f.name, f.name_span.file, f.name_span.start)
}

fn vertex_shown(vertex: &str) -> &str {
    vertex.split('@').next().unwrap_or(vertex)
}

fn is_nested_vertex(vertex: &str) -> bool {
    vertex.contains('@')
}

fn shown_path(path: &[String]) -> String {
    let shown: Vec<&str> = path.iter().map(|v| vertex_shown(v)).collect();
    shown.join(" → ")
}

pub(crate) fn declared_effects(f: &Function) -> &[(String, Span)] {
    f.effects.as_deref().unwrap_or(&[])
}

fn effect_scope_around(
    program: &Program,
    f: &Function,
) -> Vec<(String, EffectParamId)> {
    if !f.generics.is_empty() {
        return effect_scope(&f.generics, f.name_span);
    }
    let at = f.body.span;
    for outer in &program.functions {
        let body = outer.body.span;
        if body.file == at.file
            && body.start <= at.start
            && at.end <= body.end
        {
            return effect_scope(&outer.generics, outer.name_span);
        }
    }
    Vec::new()
}

pub fn type_names(generics: &[GenericParam]) -> Vec<String> {
    type_params(generics).map(|g| g.name.clone()).collect()
}

pub(crate) fn type_pairs(
    generics: &[GenericParam],
) -> Vec<(String, Span)> {
    type_params(generics)
        .map(|g| (g.name.clone(), g.span))
        .collect()
}

fn type_params(
    generics: &[GenericParam],
) -> impl Iterator<Item = &GenericParam> {
    generics
        .iter()
        .filter(|g| matches!(g.kind, GenericParamKind::Type { .. }))
}

fn contract_words_of(f: &Function) -> Vec<&'static str> {
    let mut out: Vec<&'static str> = Vec::new();
    for (name, _) in declared_effects(f) {
        let known = CONTRACT_WORDS.iter().find(|(p, _)| p == name);
        if let Some((p, _)) = known {
            if !out.contains(p) {
                out.push(p);
            }
        }
    }
    if out.contains(&"pure") && !out.contains(&"no_alloc") {
        out.push("no_alloc");
    }
    if out.contains(&"parallel") && !out.contains(&"thread_safe") {
        out.push("thread_safe");
    }
    out
}

fn own_effects(
    body: &Block,
    cost: &cost::Cost,
    panics: &[Span],
    program: &Program,
) -> Vec<(&'static str, Span, Option<EffectParamId>)> {
    let mut used = Vec::new();
    let defaults = defaults_in(&body.statements, program, &cost.resolution);
    let mut indirect = |e: &Expr, at: Span| {
        if let Some(sig) = cost.callback(e) {
            for (word, id) in callback_facts(&sig) {
                used.push((word, at, id));
            }
        }
    };
    first_where(&body.statements, &mut |e| {
        indirect(e, e.span);
        None
    });
    for (d, site) in &defaults {
        expr_where(d, &mut |e| {
            indirect(e, *site);
            None
        });
    }
    if let Some(first) = cost::spending_in_with(&body.statements, cost)
        .iter()
        .find(|s| s.kind.requests_memory())
    {
        used.push(("alloc", first.span, None));
    }
    let printed = first_output(&body.statements).or_else(|| {
        defaults.iter().find_map(|(d, site)| {
            expr_where(d, &mut printing).map(|_| *site)
        })
    });
    if let Some(span) = printed {
        used.push(("io", span, None));
    }
    let surprising = first_surprising(&body.statements).or_else(|| {
        defaults.iter().find_map(|(d, site)| {
            expr_where(d, &mut nondeterministic).map(|_| *site)
        })
    });
    if let Some(span) = surprising {
        used.push(("nondet", span, None));
    }
    let aborts = first_abort(&body.statements, panics).or_else(|| {
        defaults.iter().find_map(|(d, site)| {
            expr_where(d, &mut |e| {
                panics.contains(&e.span).then_some(e.span)
            })
            .map(|_| *site)
        })
    });
    if let Some(span) = aborts {
        used.push(("panic", span, None));
    }
    let mut messages = Vec::new();
    messages_in(&body.statements, &mut messages);
    for (d, site) in &defaults {
        let mut inner = Vec::new();
        messages_in(&[Stmt::Expr((*d).clone())], &mut inner);
        for (fact, _) in inner {
            messages.push((fact, *site));
        }
    }
    for fact in ["conc", "wait", "panic"] {
        if fact == "panic"
            && used.iter().any(|(e, _, _)| *e == "panic")
        {
            continue;
        }
        let first = messages.iter().find(|(f, _)| *f == fact);
        if let Some((_, span)) = first {
            used.push((fact, *span, None));
        }
    }
    used
}

fn callback_facts(
    sig: &FnType,
) -> Vec<(&'static str, Option<EffectParamId>)> {
    let mut out: Vec<(&'static str, Option<EffectParamId>)> =
        sig.boundary().facts().map(|word| (word, None)).collect();
    if let Some(trace) = sig.trace() {
        for id in &trace.vars {
            for word in OBSERVABLE.iter().copied() {
                if sig.forbids(word)
                    || out.iter().any(|(fact, known)| {
                        *fact == word
                            && (known.is_none() || known == &Some(*id))
                    })
                {
                    continue;
                }
                out.push((word, Some(*id)));
            }
        }
    }
    out
}

fn messages_in(
    statements: &[Stmt],
    out: &mut Vec<(&'static str, Span)>,
) {
    walk_body(statements, &mut |node| {
        let (span, waits) = match node {
            BodyNode::Stmt(Stmt::Post(e) | Stmt::Emit(e)) => {
                (e.span, false)
            }
            BodyNode::Stmt(Stmt::Drain(e)) => (e.span, true),
            BodyNode::Expr(e)
                if matches!(e.kind, ExprKind::Ask(_) | ExprKind::Create { .. }) =>
            {
                (e.span, true)
            }
            _ => return None,
        };
        out.push(("conc", span));
        if waits {
            out.push(("wait", span));
        }
        out.push(("panic", span));
        None
    });
}

fn defaults_in<'a>(
    statements: &[Stmt],
    program: &'a Program,
    resolution: &Resolution,
) -> Vec<(&'a Expr, Span)> {
    let mut pending: Vec<Building> = Vec::new();
    first_where(statements, &mut |e| {
        built(e, e.span, Some(resolution), &mut pending);
        None
    });
    let mut out: Vec<(&'a Expr, Span)> = Vec::new();
    while let Some((ty, written, site, by_call)) = pending.pop() {
        let found = program.types.iter().find(|d| d.name == ty);
        let Some(d) = found.filter(|d| !(by_call && d.make.is_some()))
        else {
            continue;
        };
        for f in &d.fields {
            let Some(def) = &f.default else { continue };
            let again = out
                .iter()
                .any(|(x, at)| std::ptr::eq(*x, def) && *at == site);
            if written.contains(&f.name) || again {
                continue;
            }
            out.push((def, site));
            expr_where(def, &mut |e| {
                built(e, site, Some(resolution), &mut pending);
                None
            });
        }
    }
    out
}

type Building = (String, Vec<String>, Span, bool);

fn built(
    e: &Expr,
    site: Span,
    resolution: Option<&Resolution>,
    out: &mut Vec<Building>,
) {
    match &e.kind {
        ExprKind::StructLit { name, fields, .. } => {
            let written =
                fields.iter().map(|(n, _, _)| n.clone()).collect();
            out.push((name.clone(), written, site, false));
        }
        ExprKind::Call { callee: name, .. } => {
            if let Some(res) = resolution
                && (res.local_call(name, e.span).is_some()
                    || nested_call_target(name, e.span, res).is_some())
            {
                return;
            }
            out.push((name.clone(), Vec::new(), site, true));
        }
        ExprKind::Create { name, .. } => {
            out.push((name.clone(), Vec::new(), site, true));
        }
        _ => {}
    }
}

fn printing(e: &Expr) -> Option<Span> {
    match &e.kind {
        ExprKind::Call { callee, .. }
            if callee == "print" || is_io_primitive(callee) =>
        {
            Some(e.span)
        }
        _ => None,
    }
}

fn nondeterministic(e: &Expr) -> Option<Span> {
    match &e.kind {
        ExprKind::Call { callee, .. } if is_nondet_primitive(callee) => {
            Some(e.span)
        }
        _ => None,
    }
}

pub fn first_where<'a>(
    statements: &'a [Stmt],
    mark: &mut dyn FnMut(&'a Expr) -> Option<Span>,
) -> Option<Span> {
    walk_body(statements, &mut |node| match node {
        BodyNode::Expr(e) => mark(e),
        BodyNode::Stmt(_) => None,
    })
}

pub fn expr_where<'a>(
    e: &'a Expr,
    mark: &mut dyn FnMut(&'a Expr) -> Option<Span>,
) -> Option<Span> {
    walk_expr(e, &mut |node| match node {
        BodyNode::Expr(e) => mark(e),
        BodyNode::Stmt(_) => None,
    })
}

enum BodyNode<'a> {
    Stmt(&'a Stmt),
    Expr(&'a Expr),
}

fn walk_body<'a>(
    statements: &'a [Stmt],
    mark: &mut dyn FnMut(BodyNode<'a>) -> Option<Span>,
) -> Option<Span> {
    for s in statements {
        if let Some(span) = mark(BodyNode::Stmt(s)) {
            return Some(span);
        }
        let found = match s {
            Stmt::Let(l) => walk_expr(&l.value, mark),
            Stmt::Expr(e)
            | Stmt::Discard(e)
            | Stmt::Post(e)
            | Stmt::Drain(e)
            | Stmt::Emit(e)
            | Stmt::Assert(e)
            | Stmt::Invariant(e) => walk_expr(e, mark),
            Stmt::Assign(a) => a
                .deref
                .as_deref()
                .and_then(|p| walk_expr(p, mark))
                .or_else(|| {
                    a.path.iter().find_map(|step| match step {
                        Step::Index(at) => walk_expr(at, mark),
                        _ => None,
                    })
                })
                .or_else(|| walk_expr(&a.value, mark)),
            Stmt::Return(r) => {
                r.value.as_ref().and_then(|v| walk_expr(v, mark))
            }
            Stmt::If(i) => walk_expr(&i.cond, mark)
                .or_else(|| {
                    walk_body(&i.then_block.statements, mark)
                })
                .or_else(|| {
                    i.else_block
                        .as_ref()
                        .and_then(|b| walk_body(&b.statements, mark))
                }),
            Stmt::While(w) => walk_expr(&w.cond, mark)
                .or_else(|| walk_body(&w.body.statements, mark)),
            Stmt::Undo(b) => walk_body(&b.statements, mark),
            Stmt::For(x) => walk_expr(&x.source, mark)
                .or_else(|| walk_body(&x.body.statements, mark)),
            Stmt::Break(_) | Stmt::Continue(_) => None,
            Stmt::Fn(_) => None,
        };
        if found.is_some() {
            return found;
        }
    }
    None
}

fn walk_expr<'a>(
    e: &'a Expr,
    mark: &mut dyn FnMut(BodyNode<'a>) -> Option<Span>,
) -> Option<Span> {
    if let Some(span) = mark(BodyNode::Expr(e)) {
        return Some(span);
    }
    match &e.kind {
        ExprKind::Call { args, .. }
        | ExprKind::Create { args, .. }
        | ExprKind::ListLit(args) => every(args, mark),
        ExprKind::Range { start, end } => {
            walk_expr(start, mark).or_else(|| {
                end.as_ref().and_then(|e| walk_expr(e, mark))
            })
        }
        ExprKind::CallValue { callee: base, args }
        | ExprKind::MethodCall { base, args, .. } => {
            walk_expr(base, mark).or_else(|| every(args, mark))
        }
        ExprKind::Binary { left, right, .. } => {
            walk_expr(left, mark).or_else(|| walk_expr(right, mark))
        }
        ExprKind::Chain { first, rest } => walk_expr(first, mark)
            .or_else(|| {
                rest.iter().find_map(|(_, x)| walk_expr(x, mark))
            }),
        ExprKind::Unary { value, .. } => walk_expr(value, mark),
        ExprKind::Index { base, at } => {
            walk_expr(base, mark).or_else(|| walk_expr(at, mark))
        }
        ExprKind::Within { at, list } => {
            walk_expr(at, mark).or_else(|| walk_expr(list, mark))
        }
        ExprKind::Member { base, .. } => walk_expr(base, mark),
        ExprKind::Maybe { base, .. } | ExprKind::OrReturn { base } => {
            walk_expr(base, mark)
        }
        ExprKind::VariantLit { base, fields, .. } => {
            walk_expr(base, mark).or_else(|| filled(fields, mark))
        }
        ExprKind::StructLit { fields, .. } => filled(fields, mark),
        ExprKind::Str(parts) => parts.iter().find_map(|p| match p {
            StrPart::Expr(x) => walk_expr(x, mark),
            StrPart::Text(_) | StrPart::Why(_) => None,
        }),
        ExprKind::Match(m) => {
            walk_expr(&m.scrutinee, mark).or_else(|| {
                m.arms.iter().find_map(|a| {
                    let mut hit = None;
                    a.pattern.visit_exprs(&mut |e| {
                        if hit.is_none() {
                            hit = walk_expr(e, mark);
                        }
                    });
                    hit.or_else(|| walk_expr(&a.value, mark))
                })
            })
        }
        ExprKind::Arena(a) => walk_expr(&a.cap, mark)
            .or_else(|| walk_expr(&a.site, mark))
            .or_else(|| walk_body(&a.body.statements, mark)),
        ExprKind::Block(b) => walk_body(&b.statements, mark),
        ExprKind::ChainCall { base, block, .. } => {
            walk_expr(base, mark)
                .or_else(|| walk_body(&block.body.statements, mark))
        }
        ExprKind::SearchCall { base, head, .. } => {
            walk_expr(base, mark).or_else(|| match &**head {
                SearchHead::Arg(e) => walk_expr(e, mark),
                SearchHead::Pattern { pattern, .. } => {
                    let mut hit = None;
                    pattern.visit_exprs(&mut |e| {
                        if hit.is_none() {
                            hit = walk_expr(e, mark);
                        }
                    });
                    hit
                }
                SearchHead::Bind { pattern, cond, .. } => {
                    let mut hit = None;
                    pattern.visit_exprs(&mut |e| {
                        if hit.is_none() {
                            hit = walk_expr(e, mark);
                        }
                    });
                    hit.or_else(|| walk_expr(cond, mark))
                }
            })
        }
        ExprKind::Ask(inner) => walk_expr(inner, mark),
        ExprKind::Int(_)
        | ExprKind::Dec(_)
        | ExprKind::Float(_)
        | ExprKind::Bool(_)
        | ExprKind::Char(_)
        | ExprKind::Name(_)
        | ExprKind::Empty
        | ExprKind::Fn(_) => None,
    }
}

fn every<'a>(
    xs: &'a [Expr],
    mark: &mut dyn FnMut(BodyNode<'a>) -> Option<Span>,
) -> Option<Span> {
    xs.iter().find_map(|x| walk_expr(x, mark))
}

fn filled<'a>(
    xs: &'a [(String, Span, Expr)],
    mark: &mut dyn FnMut(BodyNode<'a>) -> Option<Span>,
) -> Option<Span> {
    xs.iter().find_map(|(_, _, x)| walk_expr(x, mark))
}

fn first_output(statements: &[Stmt]) -> Option<Span> {
    first_where(statements, &mut printing)
}

fn first_surprising(statements: &[Stmt]) -> Option<Span> {
    first_where(statements, &mut nondeterministic)
}

fn first_abort(statements: &[Stmt], panics: &[Span]) -> Option<Span> {
    first_where(statements, &mut |e| {
        panics
            .iter()
            .find(|p| {
                p.file == e.span.file
                    && p.start <= e.span.start
                    && e.span.end <= p.end
            })
            .copied()
    })
}

#[cfg(test)]
mod effect_tests {
    use super::covers;
    use super::tests::{errors, fails_with, ok};

    #[test]
    fn a_kept_contract_is_silence() {
        ok("add(a as int, b as int) as int (pure, no_alloc, panic)
            { return a + b; }
            main() { print(\"add\"); }");
    }

    #[test]
    fn no_alloc_sees_the_brackets() {
        assert_eq!(
            errors(
                "f() (no_alloc) { a as List<int> = [1]; }
                    main() {}"
            ),
            vec!["contract `no_alloc`: body allocates memory"]
        );
    }

    #[test]
    fn no_alloc_sees_the_substitution() {
        assert_eq!(
            errors(
                "g(a as int) as string (no_alloc) { return \"{a}\"; }
                 main() {}"
            ),
            vec!["contract `no_alloc`: body allocates memory"]
        );
    }

    #[test]
    fn no_alloc_lets_printing_through() {
        ok("f(a as int) (no_alloc) { print(\"{a}\"); } main() {}");
    }

    #[test]
    fn a_compound_assignment_can_panic() {
        assert_eq!(
            errors(
                "add_mut(x as i8) as i8 (alloc) {
                     y as mut i8 = x;
                     y += 100;
                     return y;
                 }
                 main() { print(\"{add_mut(1)}\"); }"
            ),
            ["effect `panic` is not declared"]
        );
        ok("add_mut(x as i8) as i8 (alloc, panic) {
                y as mut i8 = x;
                y += 100;
                return y;
            }
            main() { print(\"{add_mut(1)}\"); }");
    }

    #[test]
    fn arithmetic_asks_for_nothing() {
        ok("f(a as int) as int (no_alloc)
            { b as mut int = a; while b < 10 { b = b + 1; }
              return b; }
            main() { print(\"f\"); }");
    }

    #[test]
    fn pure_forbids_printing() {
        assert_eq!(
            errors("f() (pure) { print(\"раз\"); } main() {}"),
            vec!["contract `pure`: body touches the outside world"]
        );
    }

    #[test]
    fn printing_inside_a_branch_counts_too() {
        assert_eq!(
            errors(
                "f(a as int) (pure)
                    { if a > 0 { print(\"да\"); } }
                    main() {}"
            ),
            vec!["contract `pure`: body touches the outside world"]
        );
    }

    #[test]
    fn idempotent_and_parallel_both_watch_the_trail() {
        assert_eq!(
            errors("f() (idempotent) { print(\"раз\"); } main() {}"),
            vec!["contract `idempotent`: call leaves a trace"]
        );
        assert_eq!(
            errors("f() (parallel) { print(\"раз\"); } main() {}"),
            vec!["contract `parallel`: call order is observable"]
        );
    }

    #[test]
    fn two_words_two_complaints() {
        assert_eq!(
            errors(
                "f() (pure, no_alloc)
                     { a as List<int> = [1]; print(\"да\"); }
                    main() {}"
            )
            .len(),
            2
        );
    }

    #[test]
    fn an_unknown_word_is_not_a_contract() {
        assert_eq!(
            errors("f() (fast) {} main() {}"),
            vec!["the word `fast` is not allowed in the list"]
        );
    }

    #[test]
    fn the_same_contract_word_twice_is_a_slip() {
        assert_eq!(
            errors("f() (pure, pure) {} main() {}"),
            vec!["`pure` is already in the list"]
        );
    }

    #[test]
    fn an_effect_is_an_upper_bound() {
        assert_eq!(
            errors("f() (alloc) { print(\"плохо\"); } main() {}"),
            vec!["effect `io` is not declared"]
        );
        ok("f() (io, alloc) { a as int = 1; print(\"{a}\"); }
            main() { f(); }");
    }

    #[test]
    fn a_wider_effect_covers_a_narrower_one() {
        assert!(covers("io", "fs"));
        assert!(covers("ffi", "fs"));
        assert!(covers("asm", "alloc"));
        assert!(covers("io", "io"));
        assert!(!covers("fs", "io"));
        assert!(!covers("alloc", "io"));
    }

    #[test]
    fn saying_nothing_binds_nothing() {
        ok("f() { print(\"раз\"); } main() { f(); }");
        ok("f() (stateless) { print(\"раз\"); } main() { f(); }");
    }

    #[test]
    fn a_contract_and_an_effect_can_contradict() {
        assert_eq!(
            errors("f() (pure, io) { print(\"раз\"); } main() {}"),
            vec!["`pure` and `io` contradict"]
        );
        assert_eq!(
            errors("f() (no_alloc, alloc) { } main() {}"),
            vec!["`no_alloc` and `alloc` contradict"]
        );
    }

    #[test]
    fn pure_implies_no_alloc() {
        assert_eq!(
            errors(
                "f() as List<int> (pure) { return [1]; }
                    main() {}"
            ),
            vec!["contract `no_alloc`: body allocates memory"]
        );
    }

    #[test]
    fn main_takes_no_list_at_all() {
        assert_eq!(
            errors("main() (io) { print(\"раз\"); }"),
            vec![
                "`main` has one signature: `main() { ... }`",
            ]
        );
    }

    #[test]
    fn a_write_through_a_reference_is_a_trail() {
        assert_eq!(
            errors(
                "entity Box { n as mut int; }
                    bump(b as MutRef<Box>) (idempotent) {
                        b.n = b.n + 1;
                    }
                    main() {}"
            ),
            vec!["contract `idempotent`: call leaves a trace"]
        );
    }

    #[test]
    fn a_write_into_an_owned_argument_stays_at_home() {
        ok("struct Point { x as mut int; }
            bump(p as mut Point) (idempotent, alloc, panic)
            { p.x = p.x + 1; }
            main() { q as mut Point = Point { x = 1 }; bump(q); }");
        ok("entity Box { n as mut int; }
            own(b as mut Box) (idempotent) { b.n = b.n + 1; }
            main() {}");
    }

    #[test]
    fn a_reference_made_from_a_reference_writes_just_as_much() {
        assert_eq!(
            errors(
                "entity Inner { n as mut int; }
                    entity Outer { inner as mut Inner; }
                    reach(o as MutRef<Outer>) (idempotent) {
                        i as MutRef<Inner> = o.inner.mut_ref();
                        i.n = i.n + 1;
                    }
                    main() {}"
            )
            .len(),
            1
        );
    }

    #[test]
    fn a_contextual_literal_does_not_convert_an_integer_variable() {
        assert!(!errors(
            "main() { a as float = 1.5; b as int = 1;
                      print(\"{a + b}\"); }"
        )
        .is_empty());
    }

    #[test]
    fn a_fresh_object_is_nobody_elses() {
        ok("entity Box { n as mut int; }
            fresh() as int (idempotent) {
                c as mut Box = Box { n = 1 };
                c.n = c.n + 1;
                return c.n;
            }
            main() { print(\"{fresh()}\"); }");
    }

    #[test]
    fn a_fresh_list_of_plain_values_is_nobody_elses() {
        ok("build() as List<int> (idempotent) {
                xs as mut List<int> = [1];
                xs[0] = 5;
                xs.push(6);
                return xs;
            }
            main() { print(\"{build().len()}\"); }");
    }

    #[test]
    fn growing_someone_elses_list_is_a_trail() {
        assert_eq!(
            errors(
                "grow(xs as MutRef<List<int>>) (idempotent) {
                     xs.push(9);
                 }
                 main() { }"
            ),
            vec!["contract `idempotent`: call leaves a trace"]
        );
        assert_eq!(
            errors(
                "fill(m as MutRef<Map<string, int>>) (parallel) {
                     m.put(\"a\", 1);
                 }
                 main() { }"
            ),
            vec!["contract `parallel`: call order is observable"]
        );
    }

    #[test]
    fn writing_through_someone_elses_view_is_a_trail() {
        assert_eq!(
            errors(
                "fill(w as MutSpan<int>) (pure) {
                     w.set(0, 7)~;
                 }
                 main() { }"
            ),
            vec!["contract `pure`: body touches the outside world"]
        );
        assert_eq!(
            errors(
                "bump(w as MutSpan<int>) (idempotent) {
                     v as MutSpan<int> = w;
                     v.set(0, 1)~;
                 }
                 main() { }"
            ),
            vec!["contract `idempotent`: call leaves a trace"]
        );
    }

    #[test]
    fn a_write_cannot_be_declared() {
        assert_eq!(
            errors("f() (write) {} main() {}"),
            vec!["the word `write` is not allowed in the list"]
        );
    }

    fn list_rejection(src: &str, word: &str) -> Vec<String> {
        use lang_diagnostics::{Severity, codes};
        let errors: Vec<_> = super::tests::diagnostics(src)
            .into_iter()
            .filter(|d| d.severity == Severity::Error)
            .collect();
        assert_eq!(errors.len(), 1, "{src}: {errors:?}");
        let d = &errors[0];
        assert_eq!(d.code, codes::E6001);
        assert_eq!(
            d.message,
            format!("the word `{word}` is not allowed in the list")
        );
        let at = d.span().expect("отказ указывает на слово");
        assert_eq!(at.file, 0);
        assert_eq!(&src[at.start as usize..at.end as usize], word);
        d.notes.clone()
    }

    fn assert_write_rejection(src: &str) {
        assert_eq!(
            list_rejection(src, "write"),
            vec![
                "there are behaviour contracts and catalogue effects",
                "`write` is a trace fact, not a catalogue effect",
                "mutation permission is expressed by the signature: \
                 `MutRef<T>`, `MutSpan<T>`, \
                 `as mut`, or a `mut` method",
            ]
        );
    }

    #[test]
    fn the_write_rejection_says_why_it_is_not_an_effect() {
        assert_write_rejection("f() (write) {} main() {}");
    }

    #[test]
    fn the_write_rejection_speaks_in_every_list() {
        for src in [
            "entity B { n as mut int = 0;
                 bump() mut (write) { state.n += 1; } }
             main() { }",
            "cell C { n as mut int = 0;
                 bump() mut (write) { state.n += 1; } }
             main() { }",
            "cell C { n as mut int = 0;
                 make() as State (write) { State { } } }
             main() { }",
            "struct B { n as int = 0;
                 make() as B (write) { B { n = 0 } } }
             main() { }",
        ] {
            assert_write_rejection(src);
        }
    }

    #[test]
    fn an_unknown_word_gets_no_write_note() {
        assert_eq!(
            list_rejection("f() (fast) {} main() {}", "fast"),
            vec!["there are behaviour contracts and catalogue effects"]
        );
    }

    #[test]
    fn the_catalogue_stays_without_write() {
        assert_eq!(super::OBSERVABLE.len(), 20);
        assert_eq!(super::CONTRACT_WORDS.len(), 7);
        assert!(!super::OBSERVABLE.contains(&super::WRITE));
    }

    #[test]
    fn a_write_without_allocation_passes_no_alloc() {
        ok("struct B { n as mut int; }
            set(b as MutRef<B>) (no_alloc) { b.n = 9; }
            main() { }");
    }

    #[test]
    fn print_needs_io_even_under_alloc() {
        fails_with(
            "f() (alloc) { print(1); } main() {}",
            "io",
        );
    }

    #[test]
    fn panic_composes_with_declared_contracts() {
        ok("f() (pure, panic) {} main() {}");
        fails_with(
            "struct B { n as mut int; }
             set(b as MutRef<B>) (parallel, panic) { b.n = 9; }
             main() { }",
            "contract `parallel`: call order is observable",
        );
    }

    #[test]
    fn a_generic_reference_is_still_a_reference() {
        assert_eq!(
            errors(
                "entity Box<T> { n as mut int = 0; v as T; }
                 set<T>(b as MutRef<Box<T>>) (pure) { b.n = 9; }
                 main() { }"
            ),
            ["contract `pure`: body touches the outside world"]
        );
        ok("entity Box<T> { n as mut int = 0; v as T; }
            set<T>(b as mut Box<T>) as int (pure) {
                b.n = 9;
                return b.n;
            }
            main() { }");
    }

    #[test]
    fn a_message_to_a_cell_is_an_action() {
        let cell = "cell C {
                        x as mut int = 0;
                        make() as State { State { } }
                        add() mut { state.x = state.x + 1; }
                    }";
        for body in [
            "f(c as Addr<C>) as int (pure) {
                 c.post().add(); return 1; }",
        ] {
            assert_eq!(
                errors(&format!("{cell} {body} main() {{ }}")),
                ["contract `pure`: body touches the outside world"],
                "{body}"
            );
        }
        let said = errors(&format!(
            "{cell} f() as int (pure) {{
                 c as Cell<C> = create C();
                 c.drain();
                 return 1;
             }} main() {{ }}"
        ));
        assert!(
            said.iter().any(|m| m.contains("contract `no_alloc`")),
            "{said:?}"
        );
        assert!(
            said.iter().any(|m| m.contains("contract `pure`")),
            "{said:?}"
        );
        ok(&format!(
            "{cell} f(c as Addr<C>) as int (pure) {{ return 1; }}
             main() {{ }}"
        ));
    }

    #[test]
    fn contract_words_stay_ordinary_names() {
        ok("main() { pure as int = 1; print(\"{pure}\"); }");
    }
}

struct Graph {
    own: HashMap<
        String,
        Vec<(&'static str, Span, Option<EffectParamId>)>,
    >,
    calls: HashMap<String, Vec<(String, Span, EffectSubst)>>,
    trace: HashMap<String, BTreeSet<&'static str>>,
    contracts: HashMap<String, Vec<&'static str>>,
    where_is: HashMap<String, (u32, bool)>,
    declared: HashMap<String, BTreeSet<&'static str>>,
    decl_spec: HashMap<String, ContractSpec>,
    substs: HashMap<(u32, u32, u32), EffectSubst>,
}

impl Graph {
    fn foreign(&self, file: u32, callee: &str) -> bool {
        self.where_is
            .get(callee)
            .is_some_and(|(from, _)| *from != file)
    }

    fn public(&self, callee: &str) -> bool {
        self.where_is.get(callee).is_some_and(|(_, public)| *public)
    }

    fn carries(&self, callee: &str, word: &str) -> bool {
        self.contracts
            .get(callee)
            .is_some_and(|p| p.contains(&word))
    }

    fn declares(&self, callee: &str) -> bool {
        self.decl_spec
            .get(callee)
            .is_some_and(|spec| spec.trace.is_some())
    }

    fn boundary_proves(&self, callee: &str, word: &str) -> bool {
        (word == "pure" || word == "no_alloc")
            && self.decl_spec.get(callee).is_some_and(|spec| {
                spec.trace
                    .as_ref()
                    .is_some_and(|trace| !trace.vars.is_empty())
            })
    }

    fn subst_at(&self, at: Span) -> EffectSubst {
        self.substs
            .get(&(at.file, at.start, at.end))
            .cloned()
            .unwrap_or_default()
    }

    fn facts_of(
        &self,
        file: u32,
        callee: &str,
        subst: &EffectSubst,
    ) -> BTreeSet<&'static str> {
        let mut out = BTreeSet::new();
        let mut seen: Vec<(String, EffectSubst)> =
            vec![(callee.to_string(), subst.clone())];
        let mut cursor = 0;
        while cursor < seen.len() {
            let (vertex, cur) = seen[cursor].clone();
            cursor += 1;
            if self.foreign(file, &vertex) {
                if let Some(declared) = self.declared.get(&vertex) {
                    out.extend(declared.iter().copied());
                }
                if let Some(spec) = self.decl_spec.get(&vertex)
                    && spec.trace.is_some()
                {
                    let bound = spec.substituted(&cur).boundary();
                    out.extend(bound.facts());
                    if !bound.vars.is_empty() {
                        for fact in OBSERVABLE.iter().copied() {
                            if !spec.forbids(fact) {
                                out.insert(fact);
                            }
                        }
                    }
                }
                continue;
            }
            for (fact, _, condition) in
                self.own.get(&vertex).into_iter().flatten()
            {
                let active = match condition {
                    None => true,
                    Some(id) => var_gives(cur.get(id), fact),
                };
                if active {
                    out.insert(*fact);
                }
            }
            for (next, _, edge) in
                self.calls.get(&vertex).into_iter().flatten()
            {
                let state = (next.clone(), compose_for(&cur, next, edge));
                if !seen.contains(&state) {
                    seen.push(state);
                }
            }
        }
        out
    }

    fn effects_from(
        &self,
        file: u32,
        callee: &str,
    ) -> Option<&BTreeSet<&'static str>> {
        if !self.foreign(file, callee) {
            self.trace.get(callee)
        } else if self.public(callee) {
            self.declared.get(callee)
        } else {
            None
        }
    }

    fn boundaries<'a>(
        &'a self,
        file: u32,
        calls: impl IntoIterator<Item = (&'a str, Span, EffectSubst)>,
    ) -> Vec<(&'a str, Span, EffectSubst)> {
        let mut todo: std::collections::VecDeque<_> =
            calls.into_iter().collect();
        let mut seen = BTreeSet::new();
        let mut out = Vec::new();
        while let Some((callee, site, subst)) = todo.pop_front() {
            if self.foreign(file, callee) {
                if self.public(callee) {
                    out.push((callee, site, subst));
                }
            } else if seen.insert(callee) {
                todo.extend(
                    self.calls
                        .get(callee)
                        .into_iter()
                        .flatten()
                        .map(|(next, _, edge)| {
                            (
                                next.as_str(),
                                site,
                                compose_for(&subst, next, edge),
                            )
                        }),
                );
            }
        }
        out
    }
}

fn observable(effects: &[(String, Span)]) -> BTreeSet<&'static str> {
    OBSERVABLE
        .iter()
        .copied()
        .filter(|e| effects.iter().any(|(name, _)| name == e))
        .collect()
}

const CARRIED: [&str; 5] = [
    "stateless",
    "idempotent",
    "thread_safe",
    "parallel",
    "reentrant",
];

fn bodies(program: &Program) -> Vec<(String, &Block)> {
    let mut out: Vec<(String, &Block)> = program
        .functions
        .iter()
        .map(|f| (f.name.clone(), &f.body))
        .collect();
    for d in &program.types {
        if let Some(m) = &d.make {
            out.push((format!("{}.make", d.name), &m.body));
        }
        for m in &d.methods {
            out.push((format!("{}.{}", d.name, m.name), &m.body));
        }
    }
    for f in nested_functions(program) {
        out.push((nested_key(f), &f.body));
    }
    out
}

fn targets(
    call: &InferCall,
    program: &Program,
    receivers: &HashMap<(u32, u32, u32), Ty>,
) -> Vec<String> {
    if call.on_value {
        let key = (call.at.file, call.at.start, call.at.end);
        return match receivers.get(&key).map(Ty::behind) {
            Some(
                Ty::Data(name, _) | Ty::Cell(name) | Ty::Addr(name),
            )
                if program.types.iter().any(|d| {
                    d.name == *name
                        && d.methods.iter().any(|m| {
                            m.name == call.name
                        })
                }) =>
            {
                vec![format!("{name}.{}", call.name)]
            }
            _ => Vec::new(),
        };
    }
    if program.functions.iter().any(|f| f.name == call.name) {
        return vec![call.name.clone()];
    }
    if program
        .types
        .iter()
        .any(|d| d.name == call.name && d.make.is_some())
    {
        return vec![format!("{}.make", call.name)];
    }
    Vec::new()
}

fn graph(
    program: &Program,
    panics: &[Span],
    cost: &cost::Cost,
    substs: &HashMap<(u32, u32, u32), EffectSubst>,
) -> Graph {
    let mut where_is = HashMap::new();
    let mut declared = HashMap::new();
    let mut decl_spec = HashMap::new();
    let mut signature =
        |name: String,
         at: Span,
         vis: Vis,
         spec: ContractSpec,
         effects: &[(String, Span)]| {
            let mut seen = observable(effects);
            if spec.has("pure") && seen.is_empty() {
                seen.insert("panic");
            }
            declared.insert(name.clone(), seen);
            decl_spec.insert(name.clone(), spec);
            where_is.insert(name, (at.file, vis.is_public()));
        };
    for f in &program.functions {
        let effects = declared_effects(f);
        signature(
            f.name.clone(),
            f.name_span,
            f.vis,
            ContractSpec::from_effects(
                f.effects.as_deref(),
                &effect_scope_around(program, f),
            ),
            effects,
        );
    }
    for f in nested_functions(program) {
        let effects = declared_effects(f);
        signature(
            nested_key(f),
            f.name_span,
            f.vis,
            ContractSpec::from_effects(
                f.effects.as_deref(),
                &effect_scope_around(program, f),
            ),
            effects,
        );
    }
    for d in &program.types {
        if let Some(m) = &d.make {
            let effects = m.effects.as_deref();
            signature(
                format!("{}.make", d.name),
                m.span,
                m.vis,
                ContractSpec::from_effects(effects, &[]),
                effects.unwrap_or(&[]),
            );
        }
        for m in &d.methods {
            let effects = m.effects.as_deref();
            signature(
                format!("{}.{}", d.name, m.name),
                m.name_span,
                m.vis,
                ContractSpec::from_effects(effects, &[]),
                effects.unwrap_or(&[]),
            );
        }
    }
    let all = bodies(program);
    let mut receivers = HashMap::new();
    let defaults: Vec<Block> = program
        .types
        .iter()
        .flat_map(|d| d.fields.iter())
        .filter_map(|f| f.default.clone())
        .map(|e| Block {
            span: e.span,
            statements: vec![Stmt::Expr(e)],
            tail: false,
        })
        .collect();
    for body in all.iter().map(|(_, b)| *b).chain(defaults.iter()) {
        first_where(&body.statements, &mut |e| {
            if let ExprKind::MethodCall { base, .. } = &e.kind {
                receivers.insert(
                    (e.span.file, e.span.start, e.span.end),
                    cost.ty(base),
                );
            }
            if let ExprKind::Fn(f) = &e.kind {
                for c in &f.captures {
                    if c.copy
                        && let Some(ty) = cost.ty_at(c.name_span)
                    {
                        receivers.insert(
                            (c.span.file, c.span.start, c.span.end),
                            ty,
                        );
                    }
                }
            }
            None
        });
    }
    for f in &program.functions {
        for c in &f.requires {
            expr_where(c, &mut |e| {
                if let ExprKind::MethodCall { base, .. } = &e.kind {
                    receivers.insert(
                        (e.span.file, e.span.start, e.span.end),
                        cost.ty(base),
                    );
                }
                None
            });
        }
    }
    let mut own: HashMap<
        String,
        Vec<(&'static str, Span, Option<EffectParamId>)>,
    > = HashMap::new();
    let mut calls: HashMap<String, Vec<(String, Span, EffectSubst)>> =
        HashMap::new();
    let mut contracts: HashMap<String, Vec<&'static str>> =
        HashMap::new();
    let sub = |at: Span| {
        substs
            .get(&(at.file, at.start, at.end))
            .cloned()
            .unwrap_or_default()
    };
    for (name, body) in &all {
        own.insert(
            name.clone(),
            own_effects(body, cost, panics, program),
        );
        let mut found = Vec::new();
        collect_acts(&body.statements, &cost.resolution, &mut found);
        let mut edges: Vec<(String, Span, EffectSubst)> =
            call_edges(&found, program, &receivers)
                .into_iter()
                .map(|(to, at)| (to, at, sub(at)))
                .collect();
        for (d, site) in
            defaults_in(&body.statements, program, &cost.resolution)
        {
            let mut inner = Vec::new();
            collect_acts(&[Stmt::Expr(d.clone())], &cost.resolution, &mut inner);
            edges.extend(
                call_edges(&inner, program, &receivers)
                    .into_iter()
                    .map(|(to, at)| (to, site, sub(at))),
            );
        }
        calls.insert(name.clone(), edges);
        contracts.insert(name.clone(), Vec::new());
    }
    for f in &program.functions {
        if !f.requires.is_empty() {
            let entry = own.entry(f.name.clone()).or_default();
            if !entry.iter().any(|(e, _, _)| *e == "panic")
                && let Some(span) = requires_panic(
                    &f.requires,
                    panics,
                    program,
                    &cost.resolution,
                )
            {
                entry.push(("panic", span, None));
            }
            let req_stmts: Vec<Stmt> =
                f.requires.iter().cloned().map(Stmt::Expr).collect();
            let mut found = Vec::new();
            collect_acts(&req_stmts, &cost.resolution, &mut found);
            let edges = calls.entry(f.name.clone()).or_default();
            edges.extend(
                call_edges(&found, program, &receivers)
                    .into_iter()
                    .map(|(to, at)| (to, at, sub(at))),
            );
            for (d, site) in
                defaults_in(&req_stmts, program, &cost.resolution)
            {
                let mut inner = Vec::new();
                collect_acts(&[Stmt::Expr(d.clone())], &cost.resolution, &mut inner);
                edges.extend(
                    call_edges(&inner, program, &receivers)
                        .into_iter()
                        .map(|(to, at)| (to, site, sub(at))),
                );
            }
        }
        contracts.insert(f.name.clone(), contract_words_of(f));
    }
    for f in signed_bodies(program) {
        contracts.insert(f.name.clone(), contract_words_of(&f));
    }
    for f in nested_functions(program) {
        contracts.insert(nested_key(f), contract_words_of(f));
    }

    let trace = own
        .iter()
        .map(|(name, effects)| {
            (
                name.clone(),
                effects
                    .iter()
                    .filter(|(_, _, condition)| condition.is_none())
                    .map(|(e, _, _)| *e)
                    .collect(),
            )
        })
        .collect();
    let mut graph = Graph {
        own,
        calls,
        trace,
        contracts,
        where_is,
        declared,
        decl_spec,
        substs: substs.clone(),
    };

    loop {
        let mut changed = false;
        for (name, _) in &all {
            let file = graph.where_is[name].0;
            let mut gained = BTreeSet::new();
            for (callee, _, _) in &graph.calls[name] {
                if let Some(t) = graph.effects_from(file, callee) {
                    gained.extend(t.iter().copied());
                }
            }
            let mine = graph.trace.get_mut(name).unwrap();
            for e in gained {
                changed |= mine.insert(e);
            }
        }
        if !changed {
            return graph;
        }
    }
}

fn path_to(
    start: &str,
    fact: &str,
    g: &Graph,
) -> Option<(Vec<String>, Span)> {
    let mut seen: Vec<String> = vec![start.to_string()];
    let mut came: HashMap<String, (String, Span)> = HashMap::new();
    let mut cursor = 0;
    while cursor < seen.len() {
        let here = seen[cursor].clone();
        cursor += 1;
        let foreign = g.foreign(g.where_is[start].0, &here);
        let born = if foreign {
            g.public(&here)
                && g.declared
                    .get(&here)
                    .is_some_and(|e| e.contains(fact))
        } else {
            g.own.get(&here).is_some_and(|o| {
                o.iter()
                    .any(|(e, _, cond)| *e == fact && cond.is_none())
            })
        };
        if here != start && born {
            return Some(walked(&came, start, &here));
        }
        if foreign {
            continue;
        }
        for (callee, at, _) in
            g.calls.get(&here).into_iter().flatten()
        {
            if seen.iter().any(|n| n == callee) {
                continue;
            }
            came.insert(callee.clone(), (here.clone(), *at));
            seen.push(callee.clone());
        }
    }
    None
}

fn walked(
    came: &HashMap<String, (String, Span)>,
    start: &str,
    here: &str,
) -> (Vec<String>, Span) {
    let mut path = vec![here.to_string()];
    let mut hop = here.to_string();
    let mut first = came[here].1;
    while let Some((prev, span)) = came.get(&hop) {
        path.push(prev.clone());
        if prev == start {
            first = *span;
        }
        hop = prev.clone();
    }
    path.reverse();
    (path, first)
}

fn compose_for(
    caller: &EffectSubst,
    next: &str,
    edge: &EffectSubst,
) -> EffectSubst {
    let mut out = match is_nested_vertex(next) {
        true => caller.clone(),
        false => EffectSubst::new(),
    };
    for (id, set) in edge {
        let mut mask = set.mask;
        let mut vars = std::collections::BTreeSet::new();
        for v in &set.vars {
            match caller.get(v) {
                Some(known) => {
                    mask = mask.union(known.mask);
                    vars.extend(known.vars.iter().copied());
                }
                None => {
                    vars.insert(*v);
                }
            }
        }
        out.insert(
            *id,
            EffectSet {
                mask,
                vars,
                settled: set.settled,
            },
        );
    }
    out
}

fn var_gives(set: Option<&EffectSet>, fact: &str) -> bool {
    match set {
        None => true,
        Some(set) => {
            !set.vars.is_empty()
                || contracts::effect_bit(fact)
                    .is_some_and(|bit| set.mask.contains(bit))
        }
    }
}

fn sym_set(id: EffectParamId) -> EffectSet {
    EffectSet {
        mask: EffectMask::EMPTY,
        vars: std::iter::once(id).collect(),
        settled: false,
    }
}

fn path_to_var_from(
    start: &str,
    start_subst: EffectSubst,
    fact: &str,
    g: &Graph,
    violates: impl Fn(&EffectSet) -> bool,
) -> Option<(Vec<String>, Span)> {
    type State = (String, EffectSubst);
    let root = (start.to_string(), start_subst);
    let mut seen: Vec<State> = vec![root];
    let mut came: std::collections::BTreeMap<State, (State, Span)> =
        std::collections::BTreeMap::new();
    let mut cursor = 0;
    let start_file = g.where_is[start].0;
    while cursor < seen.len() {
        let here = seen[cursor].clone();
        cursor += 1;
        let (vertex, subst) = &here;
        let foreign = g.foreign(start_file, vertex);
        let hits = |id: EffectParamId| {
            var_gives(subst.get(&id), fact)
                && violates(
                    &subst.get(&id).cloned().unwrap_or_else(|| sym_set(id)),
                )
        };
        let born = if foreign {
            g.public(vertex)
                && g.decl_spec.get(vertex).is_some_and(|spec| {
                    !spec.forbids(fact)
                        && spec.trace.as_ref().is_some_and(|trace| {
                            trace.vars.iter().any(|id| hits(*id))
                        })
                })
        } else {
            g.own.get(vertex).is_some_and(|own| {
                own.iter().any(|(e, _, cond)| {
                    *e == fact && cond.is_some_and(hits)
                })
            })
        };
        if vertex != start && born {
            let mut path = vec![vertex.clone()];
            let mut hop = here.clone();
            let mut first = came[&here].1;
            while let Some((prev, span)) = came.get(&hop) {
                path.push(prev.0.clone());
                if prev.0 == start {
                    first = *span;
                }
                hop = prev.clone();
            }
            path.reverse();
            return Some((path, first));
        }
        if foreign {
            continue;
        }
        for (callee, at, edge) in
            g.calls.get(vertex).into_iter().flatten()
        {
            let next = (callee.clone(), compose_for(subst, callee, edge));
            if seen.contains(&next) {
                continue;
            }
            came.insert(next.clone(), (here.clone(), *at));
            seen.push(next);
        }
    }
    None
}

fn allowed(spec: &ContractSpec, words: &[&str], fact: &str) -> bool {
    words.iter().any(|word| covers(word, fact))
        && match spec.trace.as_ref() {
            None => true,
            Some(_) => spec.boundary().facts().any(|known| known == fact),
        }
}

fn set_covered_by(
    spec: &ContractSpec,
    words: &[&str],
    fact: &str,
    set: &EffectSet,
) -> bool {
    let Some(trace) = spec.trace.as_ref() else {
        return true;
    };
    let concrete = contracts::effect_bit(fact)
        .is_some_and(|bit| set.mask.contains(bit));
    if concrete && !allowed(spec, words, fact) {
        return false;
    }
    set.vars.is_subset(&trace.vars)
}

fn shown_declared(f: &Function, words: &[&str]) -> String {
    let mut parts: Vec<String> =
        words.iter().map(|w| (*w).to_string()).collect();
    for (name, _) in declared_effects(f) {
        if !OBSERVABLE.contains(&name.as_str())
            && !CONTRACT_WORDS.iter().any(|(w, _)| w == name)
        {
            parts.push(format!("({name})"));
        }
    }
    match parts.is_empty() {
        true => "()".to_string(),
        false => parts.join(", "),
    }
}

fn path_notes(
    g: &Graph,
    file: u32,
    fact: &str,
    path: &[String],
) -> (String, String) {
    let born = path.last().cloned().unwrap_or_default();
    let source = match g.foreign(file, &born) {
        true => format!(
            "`{fact}` is declared by `{}`",
            vertex_shown(&born)
        ),
        false => format!("`{fact}` comes from \
                          `{}`", vertex_shown(&born)),
    };
    (format!("path: {}", shown_path(path)), source)
}

fn check_var_reach(f: &Function, g: &Graph, sink: &mut Sink) {
    let name = f.name.as_str();
    if !g.where_is.contains_key(name) {
        return;
    }
    let spec = match g.decl_spec.get(name) {
        Some(spec) => spec.clone(),
        None => return,
    };
    let declared: Vec<&str> = declared_effects(f)
        .iter()
        .map(|(word, _)| word.as_str())
        .filter(|word| OBSERVABLE.contains(word))
        .collect();
    let words = contract_words_of(f);
    let own = g.own.get(name);
    let trace = g.trace.get(name);
    for fact in OBSERVABLE.iter().copied() {
        if own.is_some_and(|o| {
            o.iter().any(|(e, _, condition)| {
                *e == fact && condition.is_none()
            })
        }) {
            continue;
        }
        let traced = trace.is_some_and(|t| t.contains(fact));
        if let Some(contract_word) = blamed(&words, fact) {
            if traced {
                continue;
            }
            let Some((path, at)) = path_to_var_from(
                name,
                EffectSubst::new(),
                fact,
                g,
                |_| true,
            ) else {
                continue;
            };
            let (shown, source) =
                path_notes(g, f.name_span.file, fact, &path);
            sink.push(
                Diagnostic::error(
                    codes::E6002,
                    broken(contract_word),
                    at,
                )
                .with_note(shown)
                .with_note(source),
            );
            continue;
        }
        if spec.trace.is_none()
            || traced && !allowed(&spec, &declared, fact)
        {
            continue;
        }
        let Some((path, at)) = path_to_var_from(
            name,
            EffectSubst::new(),
            fact,
            g,
            |set| !set_covered_by(&spec, &declared, fact, set),
        ) else {
            continue;
        };
        let (shown, _) = path_notes(g, f.name_span.file, fact, &path);
        sink.push(
            Diagnostic::error(
                codes::E6001,
                format!("effect `{fact}` is not declared"),
                at,
            )
            .with_note(format!(
                "declared: {}",
                shown_declared(f, &declared)
            ))
            .with_note(shown),
        );
    }
}

fn check_deals(
    program: &Program,
    g: &Graph,
    cost: &cost::Cost,
    sink: &mut Sink,
) {
    for d in &program.types {
        for m in d.methods.iter().filter(|m| m.atomic) {
            let name = format!("{}.{}", d.name, m.name);
            let mut letters = Vec::new();
            emits_in(&m.body.statements, &mut letters);
            first_where(
                &m.body.statements,
                &mut |e| {
                    if cost
                        .callback(e)
                        .is_some_and(|sig| !sig.has("pure"))
                    {
                        sink.push(
                            Diagnostic::error(
                                codes::E6007,
                                "not allowed in a deal: a call of a \
                                 function value lacks `pure`",
                                e.span,
                            )
                            .with_note(
                                "a rollback cannot undo a trace it \
                                 did not see",
                            )
                            .with_note(
                                "mark the function `(pure)` or call it \
                                 outside the deal",
                            ),
                        );
                    }
                    None
                },
            );
            let default_trace = defaults_in(
                &m.body.statements,
                program,
                &cost.resolution,
            )
            .into_iter()
                .find_map(|(d, site)| {
                    deal_default_issue(d, cost).map(|what| (site, what))
                });
            if let Some((at, what)) = default_trace {
                let mut diag = Diagnostic::error(
                    codes::E6007,
                    format!("not allowed in a deal: {what}"),
                    at,
                )
                .with_note(
                    "a rollback cannot undo a trace it did not \
                     see",
                );
                if what == "a call of a function value lacks `pure`" {
                    diag = diag.with_note(
                        "mark the function `(pure)` or call it \
                         outside the deal",
                    );
                }
                sink.push(diag);
            }
            let file = m.name_span.file;
            let edges = || {
                g.calls
                    .get(&name)
                    .into_iter()
                    .flatten()
                    .filter(|(_, at, _)| !letters.contains(at))
            };
            let forbidden =
                ["io", "conc", "wait", "ffi", "hw", "asm", "nondet"];
            let foreign = g.boundaries(
                file,
                edges().map(|(callee, at, subst)| {
                    (callee.as_str(), *at, subst.clone())
                }),
            );
            if let Some((callee, at, _)) =
                foreign.iter().find(|(callee, _, _)| {
                    !g.declares(callee) && !g.carries(callee, "pure")
                })
            {
                sink.push(
                    Diagnostic::error(
                        codes::E6007,
                        "not allowed in a deal: a foreign call lacks \
                         an effect declaration",
                        *at,
                    )
                    .with_note(format!(
                        "`{}` must declare \
                                        `pure` or its effects",
                        vertex_shown(callee)
                    )),
                );
                continue;
            }
            let found = edges().find_map(|(callee, at, subst)| {
                let facts = g.facts_of(file, callee, subst);
                let fact = forbidden
                    .iter()
                    .find(|fact| facts.contains(*fact))?;
                let rest = match g.foreign(file, callee) {
                    true => vec![callee.clone()],
                    false => tail(callee, subst, fact, g),
                };
                Some((rest, *at, *fact))
            });
            let Some((rest, at, fact)) = found else {
                continue;
            };
            let mut path = vec![name.to_string()];
            path.extend(rest);
            let (shown, source) = path_notes(g, file, fact, &path);
            sink.push(
                Diagnostic::error(
                    codes::E6007,
                    "not allowed in a deal: a call leaves a trace",
                    at,
                )
                .with_note(shown)
                .with_note(source),
            );
        }
    }
}

fn tail(
    callee: &str,
    subst: &EffectSubst,
    fact: &str,
    g: &Graph,
) -> Vec<String> {
    let here = vec![callee.to_string()];
    if g.own.get(callee).is_some_and(|own| {
        own.iter().any(|(e, _, cond)| {
            *e == fact
                && cond.is_none_or(|id| var_gives(subst.get(&id), fact))
        })
    }) {
        return here;
    }
    path_to(callee, fact, g)
        .or_else(|| {
            path_to_var_from(callee, subst.clone(), fact, g, |_| true)
        })
        .map(|(path, _)| path)
        .unwrap_or(here)
}

fn deal_default_issue(
    d: &Expr,
    cost: &cost::Cost,
) -> Option<&'static str> {
    let stmts = [Stmt::Expr(d.clone())];
    let mut issue = None;
    walk_body(&stmts, &mut |node| {
        if issue.is_some() {
            return None;
        }
        issue = match node {
            BodyNode::Stmt(Stmt::Post(_)) => Some("`post`"),
            BodyNode::Stmt(Stmt::Drain(_)) => Some("`drain`"),
            BodyNode::Expr(e)
                if matches!(e.kind, ExprKind::Ask(_)) =>
            {
                Some("`ask`")
            }
            BodyNode::Expr(e)
                if matches!(e.kind, ExprKind::Create { .. }) =>
            {
                Some("`create`")
            }
            BodyNode::Expr(e) if printing(e).is_some() => Some("print"),
            BodyNode::Expr(e) if nondeterministic(e).is_some() => {
                Some("a nondeterministic call")
            }
            BodyNode::Expr(e)
                if cost
                    .callback(e)
                    .is_some_and(|sig| !sig.has("pure")) =>
            {
                Some("a call of a function value lacks `pure`")
            }
            _ => None,
        };
        None
    });
    issue
}

fn emits_in(statements: &[Stmt], out: &mut Vec<Span>) {
    walk_body(statements, &mut |node| {
        if let BodyNode::Stmt(Stmt::Emit(e)) = node {
            out.push(e.span);
        }
        None
    });
}

fn check_conditions(
    program: &Program,
    cost: &cost::Cost,
    panics: &[Span],
    g: &Graph,
    writes: &write_analysis::WriteAnalysis,
    resolution: &Resolution,
    functions: &HashMap<&str, Signature>,
    enums: &HashMap<String, Vec<String>>,
    types: &HashMap<String, TypeInfo>,
    sink: &mut Sink,
) {
    enum ConditionKind<'a> {
        When(String, &'a InlineBlock),
        Requires(&'a Function, &'a Expr),
    }

    let mut conditions: Vec<(&str, Block, ConditionKind<'_>)> = Vec::new();
    for (body_name, body) in bodies(program) {
        first_where(&body.statements, &mut |e| {
            if let ExprKind::ChainCall {
                op: ChainOp::When,
                block,
                ..
            } = &e.kind
            {
                conditions.push((
                    "`.when`",
                    block.body.clone(),
                    ConditionKind::When(body_name.clone(), block),
                ));
            }
            None
        });
    }
    for f in &program.functions {
        for c in &f.requires {
            took_argument(program, c, f, cost, sink);
            conditions.push((
                "`requires`",
                Block {
                    span: c.span,
                    statements: vec![Stmt::Expr(c.clone())],
                    tail: true,
                },
                ConditionKind::Requires(f, c),
            ));
        }
    }
    let refuse = |sink: &mut Sink, word: &str, at: Span, why: String| {
        sink.push(
            Diagnostic::error(
                codes::E6002,
                format!("the condition of {word} must be pure"),
                at,
            )
            .with_note(why)
            .with_note(
                "a condition only answers yes or no: act on the \
                 value after the check",
            ),
        );
    };
    for (word, body, kind) in &conditions {
        let own = own_effects(body, cost, panics, program);
        let found = own.iter().find(|(f, _, _)| *f != "panic");
        if let Some((fact, at, _)) = found {
            let said = format!("here it has effect `{fact}`");
            refuse(sink, word, *at, said);
            continue;
        }
        let write_hit = match kind {
            ConditionKind::When(enclosing, block) => writes.when_write(
                enclosing,
                block,
                cost,
                resolution,
                program,
                functions,
                enums,
                types,
            ),
            ConditionKind::Requires(f, c) => writes.requires_write(
                f,
                c,
                cost,
                resolution,
                program,
                functions,
                enums,
                types,
            ),
        };
        if let Some((at, callee)) = write_hit {
            let why = match callee {
                Some(name) => format!("`{name}` has effect `{WRITE}`"),
                None => format!("here it has effect `{WRITE}`"),
            };
            refuse(sink, word, at, why);
            continue;
        }
        let defaults =
            defaults_in(&body.statements, program, &cost.resolution);
        let mut receivers = HashMap::new();
        let mut record_receiver = |e: &Expr| {
            if let ExprKind::MethodCall { base, .. } = &e.kind {
                receivers.insert(
                    (e.span.file, e.span.start, e.span.end),
                    cost.ty(base),
                );
            }
        };
        first_where(&body.statements, &mut |e| {
            record_receiver(e);
            None
        });
        for (d, _) in &defaults {
            expr_where(d, &mut |e| {
                record_receiver(e);
                None
            });
        }
        let mut acts = Vec::new();
        collect_acts(&body.statements, &cost.resolution, &mut acts);
        let file = body.span.file;
        let mut calls: Vec<(String, Span, EffectSubst)> =
            call_edges(&acts, program, &receivers)
                .into_iter()
                .map(|(callee, at)| {
                    let subst = g.subst_at(at);
                    (callee, at, subst)
                })
                .collect();
        for (d, site) in &defaults {
            let mut inner = Vec::new();
            collect_acts(
                &[Stmt::Expr((*d).clone())],
                &cost.resolution,
                &mut inner,
            );
            for (callee, at) in
                call_edges(&inner, program, &receivers)
            {
                calls.push((callee, *site, g.subst_at(at)));
            }
        }
        let called = calls.iter().find_map(|(callee, at, subst)| {
            let facts = g.facts_of(file, callee, subst);
            let fact = facts.iter().find(|fact| **fact != "panic")?;
            Some((callee, *fact, *at))
        });
        if let Some((callee, fact, at)) = called {
            refuse(
                sink,
                word,
                at,
                format!(
                    "`{}` has effect `{fact}`",
                    vertex_shown(callee)
                ),
            );
        } else if let Some((callee, at, _)) = g
            .boundaries(
                file,
                calls.iter().map(|(name, at, subst)| {
                    (name.as_str(), *at, subst.clone())
                }),
            )
            .into_iter()
            .find(|(callee, _, _)| {
                !g.declares(callee) && !g.carries(callee, "pure")
            })
        {
            sink.push(lacks_contract(callee, "pure", at));
        }
    }
}

fn took_argument(
    program: &Program,
    c: &Expr,
    f: &Function,
    cost: &cost::Cost,
    sink: &mut Sink,
) {
    let params: Vec<&str> =
        f.params.iter().map(|p| p.name.as_str()).collect();
    let takes = |e: &Expr| {
        takes_type(program, &cost.ty(e))
            && root_param(e, &params, cost).is_some()
    };
    expr_where(c, &mut |e| {
        let taken = match &e.kind {
            ExprKind::Call { args, .. }
            | ExprKind::CallValue { args, .. }
            | ExprKind::Create { args, .. }
            | ExprKind::MethodCall { args, .. } => {
                args.iter().find(|a| takes(a))
            }
            ExprKind::ListLit(items) => {
                items.iter().find(|a| takes(a))
            }
            ExprKind::StructLit { fields, .. }
            | ExprKind::VariantLit { fields, .. } => {
                fields.iter().map(|(_, _, a)| a).find(|a| takes(a))
            }
            ExprKind::ChainCall {
                base,
                op: ChainOp::Then,
                ..
            } => takes(base).then_some(&**base),
            _ => None,
        };
        let Some(a) = taken else {
            return None;
        };
        let n = root_param(a, &params, cost).expect("found above");
        sink.push(
            Diagnostic::error(
                codes::E6019,
                format!("the condition of `requires` takes `{n}`"),
                a.span,
            )
            .with_note(
                "the argument goes to the call after the \
                 check and must stay whole",
            )
            .with_help(
                "inspect a property directly, such as \
                 `.len() > 0`, or move the check into the body \
                 with `.when`",
            ),
        );
        None
    });
}

fn takes_type(program: &Program, ty: &Ty) -> bool {
    match ty {
        Ty::Str | Ty::List(_) | Ty::Map(..) | Ty::Cell(_) => true,
        Ty::Optional(inner) => takes_type(program, inner),
        Ty::Data(..) | Ty::Enum(_) => owns_memory(program, ty),
        _ => false,
    }
}

fn root_param<'a>(
    e: &'a Expr,
    params: &[&str],
    cost: &cost::Cost,
) -> Option<&'a str> {
    match &e.kind {
        ExprKind::Name(n) if params.contains(&n.as_str()) => Some(n),
        ExprKind::Member { base, .. }
        | ExprKind::Index { base, .. }
        | ExprKind::Maybe { base, .. } => {
            root_param(base, params, cost)
        }
        ExprKind::MethodCall { base, name, .. }
            if matches!(name.as_str(), "or" | "or_stop")
                && matches!(cost.ty(base).behind(), Ty::Optional(_)) =>
        {
            root_param(base, params, cost)
        }
        ExprKind::ChainCall {
            base,
            op: ChainOp::OrElse,
            ..
        } if matches!(cost.ty(base).behind(), Ty::Optional(_)) => {
            root_param(base, params, cost)
        }
        _ => None,
    }
}

#[cfg(test)]
mod requires_argument_tests {
    use super::tests::{diagnostics, ok};
    use lang_diagnostics::codes;

    #[test]
    fn a_field_of_a_parameter_is_taken_by_the_condition() {
        let said = diagnostics(
            r#"struct Person { name as string; }
               count(s as string) as int { return s.len(); }
               greet(p as Person) as ~string
                   (requires(count(p.name) > 0)) {
                   return p.name;
               }
               main() {
                   p as Person = Person { name = "Анна" };
                   print("{greet(p).or("нет")}");
               }"#,
        );
        assert!(
            said.iter().any(|d| d.code == codes::E6019),
            "{said:?}"
        );
        assert!(
            said.iter().filter(|d| d.code == codes::E6019).all(|d| d
                .help
                .iter()
                .all(|h| !h.contains(".ref()"))),
            "{said:?}"
        );
    }

    #[test]
    fn an_optional_argument_is_taken_by_the_condition() {
        let said = diagnostics(
            r#"consume(xs as ~List<int>) as bool {
                   return xs.then { |v| v.len() > 0 }.or(false);
               }
               guard(xs as ~List<int>) as ~int (requires(consume(xs)))
               {
                   return xs.then { |v| v.len() };
               }
               load(n as int) as ~List<int> { return [n]; }
               main() { print("{guard(load(2)).or(0)}"); }"#,
        );
        assert!(
            said.iter().any(|d| d.code == codes::E6019),
            "{said:?}"
        );
    }

    #[test]
    fn an_optional_field_is_taken_through_a_fallback() {
        for expr in [
            r#"o?.s.or("")"#,
            r#"o?.s.or_else { "" }"#,
            r#"o?.s.or_stop("s")"#,
        ] {
            let src = format!(
                "struct Box {{ s as string; }}
                 take(x as string) as bool {{ return x.len() > 0; }}
                 f(o as ~Box) as ~int (requires(take({expr}))) {{
                     return o.then {{ |b| b.s.len() }}.or(0);
                 }}
                 main() {{
                     o as ~Box = Box {{ s = \"hi\" }};
                     print(f(o).or(0));
                 }}"
            );
            let said = diagnostics(&src);
            assert!(
                said.iter().any(|d| d.code == codes::E6019),
                "{expr}: {said:?}"
            );
        }
    }

    #[test]
    fn a_copy_of_a_literal_is_not_taken() {
        let said = diagnostics(
            r#"count(s as string) as int { return s.len(); }
               f(p as string) as ~int
                   (requires(count(p.copy()) > 0)) {
                   return 1;
               }
               main() { print("{f("a").or(0)}"); }"#,
        );
        assert!(
            !said.iter().any(|d| d.code == codes::E6019),
            "{said:?}"
        );
    }

    #[test]
    fn a_literal_takes_the_parts_it_is_made_of() {
        let said = diagnostics(
            r#"eat(xs as List<string>) as bool {
                   return xs.len() > 0;
               }
               f(s as string) as ~int (requires(eat([s]))) {
                   return 1;
               }
               main() { print("{f("a").or(0)}"); }"#,
        );
        assert!(
            said.iter().any(|d| d.code == codes::E6019),
            "{said:?}"
        );
    }

    #[test]
    fn the_advice_is_executable() {
        let said = diagnostics(
            r#"count(s as string) as int { return s.len(); }
               f(s as string) as ~int (requires(count(s) > 0)) {
                   return 1;
               }
               main() { print("{f("a").or(0)}"); }"#,
        );
        let advice: Vec<&String> = said
            .iter()
            .filter(|d| d.code == codes::E6019)
            .flat_map(|d| d.help.iter())
            .collect();
        assert!(!advice.is_empty(), "{said:?}");
        assert!(
            advice.iter().all(|h| !h.contains(".ref()")),
            "{advice:?}"
        );
        assert!(
            advice.iter().any(|h| h.contains(".when")),
            "{advice:?}"
        );
    }

    #[test]
    fn a_value_and_a_step_take_their_parts() {
        for src in [
            r#"struct Box { value as string; }
               wrap(b as Box) as bool { return b.value.len() > 0; }
               f(s as string) as ~int
                   (requires(wrap(Box { value = s }))) {
                   return 1;
               }
               main() { print("{f("a").or(0)}"); }"#,
            r#"count(s as string) as int { return s.len(); }
               f(s as ~string) as ~int
                   (requires(s.then { |v| count(v) > 0 }.or(false))) {
                   return 1;
               }
               main() { print("{f("a").or(0)}"); }"#,
        ] {
            let said = diagnostics(src);
            assert!(
                said.iter().any(|d| d.code == codes::E6019),
                "{said:?}"
            );
        }
    }

    #[test]
    fn reading_a_field_passes() {
        ok(r#"struct Person { name as string; }
              greet(p as Person) as ~string
                  (requires(p.name.len() > 0)) {
                  return p.name;
              }
              main() {
                  p as Person = Person { name = "Анна" };
                  print("{greet(p).or("нет")}");
              }"#);
    }
}

fn check_reach(f: &Function, g: &Graph, sink: &mut Sink) {
    let name = f.name.as_str();
    check_module_contracts(f, g, sink);
    check_var_reach(f, g, sink);
    let (Some(trace), Some(own)) =
        (g.trace.get(name), g.own.get(name))
    else {
        return;
    };
    let mine: Vec<&str> = own.iter().filter(|(_, _, c)| c.is_none())
        .map(|(e, _, _)| *e).collect();
    let borrowed: Vec<&str> = trace
        .iter()
        .filter(|e| !mine.contains(*e))
        .copied()
        .collect();

    let contracts = contract_words_of(f);
    for fact in &borrowed {
        let Some(contract_word) = blamed(&contracts, fact) else {
            continue;
        };
        let Some((path, at)) = path_to(name, fact, g) else {
            continue;
        };
        let (shown, source) =
            path_notes(g, f.name_span.file, fact, &path);
        sink.push(
            Diagnostic::error(codes::E6002, broken(contract_word), at)
                .with_note(shown)
                .with_note(source),
        );
    }

    let declared: Vec<&str> = declared_effects(f)
        .iter()
        .map(|(name, _)| name.as_str())
        .filter(|name| OBSERVABLE.contains(name))
        .collect();
    let spec = g.decl_spec.get(name).cloned().unwrap_or_default();
    for fact in &borrowed {
        if !OBSERVABLE.contains(fact)
            || spec.trace.is_none()
            || allowed(&spec, &declared, fact)
        {
            continue;
        }
        let Some((path, at)) = path_to(name, fact, g) else {
            continue;
        };
        let (shown, _) = path_notes(g, f.name_span.file, fact, &path);
        let said = Diagnostic::error(
            codes::E6001,
            format!("effect `{fact}` is not declared"),
            at,
        )
        .with_note(format!(
            "declared: {}",
            shown_declared(f, &declared)
        ))
        .with_note(shown);
        sink.push(said);
    }

    for contract_word in &contracts {
        if !CARRIED.contains(contract_word) {
            continue;
        }
        for (callee, at, _) in
            g.calls.get(name).into_iter().flatten()
        {
            if !g.foreign(f.name_span.file, callee)
                && !g.carries(callee, contract_word)
            {
                sink.push(lacks_contract(callee, contract_word, *at));
            }
        }
    }
}

fn lacks_contract(callee: &str, word: &str, at: Span) -> Diagnostic {
    Diagnostic::error(
        codes::E6005,
        format!("callee lacks contract `{word}`"),
        at,
    )
    .with_note(format!(
        "`{}` must declare the contract in its signature",
        vertex_shown(callee)
    ))
}

fn check_module_contracts(f: &Function, g: &Graph, sink: &mut Sink) {
    let words = contract_words_of(f);
    let effects = observable(declared_effects(f));
    let bounded = g.declares(&f.name);
    if words.is_empty() && !bounded {
        return;
    }
    let calls = g.calls.get(&f.name).into_iter().flatten()
        .map(|(callee, at, subst)| {
            (callee.as_str(), *at, subst.clone())
        });
    for (callee, at, _) in g.boundaries(f.name_span.file, calls) {
        let declared = &g.declared[callee];
        if declared.iter().any(|fact| {
            blamed(&words, fact).is_some()
                || bounded
                    && !effects.iter().any(|e| covers(e, fact))
        }) {
            continue;
        }
        for (word, _) in declared_effects(f) {
            if words.contains(&word.as_str())
                && !g.carries(callee, word)
                && !g.boundary_proves(callee, word)
            {
                sink.push(lacks_contract(callee, word, at));
            }
        }
        if bounded
            && !g.declares(callee)
            && !g.carries(callee, "pure")
        {
            sink.push(
                Diagnostic::error(
                    codes::E6005,
                    "callee lacks an effect \
                                   declaration",
                    at,
                )
                .with_note(format!(
                    "`{callee}` must declare `pure` or \
                                    its effects in its signature"
                )),
            );
        }
    }
}

fn check_write_reach(
    f: &Function,
    writes: &write_analysis::WriteAnalysis,
    sink: &mut Sink,
) {
    let contracts = contract_words_of(f);
    if let Some(contract_word) = blamed(&contracts, WRITE)
        && let Some((path, at)) = writes.callee_write(&f.name)
    {
        let born = path.last().cloned().unwrap_or_default();
        sink.push(
            Diagnostic::error(codes::E6002, broken(contract_word), at)
                .with_note(format!("path: {}", shown_path(&path)))
                .with_note(format!(
                    "`{WRITE}` comes from `{}`",
                    vertex_shown(&born)
                )),
        );
    }
}

#[cfg(test)]
mod reach_tests {
    use super::tests::{errors, ok};

    #[test]
    fn a_call_brings_its_effect_along() {
        assert_eq!(
            errors(
                "inner() as List<int> { return [1]; }
                    outer() (no_alloc) { inner()~; }
                    main() { outer(); }"
            ),
            vec!["contract `no_alloc`: body allocates memory"]
        );
    }

    #[test]
    fn the_chain_can_be_any_length() {
        assert_eq!(
            errors(
                "deep() as List<int> { return [1]; }
                    mid() as List<int> { return deep(); }
                    top() (no_alloc) { mid()~; }
                    main() { top(); }"
            )
            .len(),
            1
        );
    }

    #[test]
    fn a_field_default_acts_where_the_value_is_built() {
        let errs = errors(
            "loud() as List<int> { print(\"loud\"); return [1]; }
             struct S { xs as List<int> = loud(); }
             f() as int (pure) { s as S = S {}; return 1; }
             main() { print(f()); }",
        );
        assert!(
            errs.iter().any(|e| e.contains("touches the outside")),
            "{errs:?}"
        );
        assert_eq!(
            errors(
                "struct S { x as int = 1 / 0; }
                 f() as int (alloc) { s as S = S {}; return s.x; }
                 main() { print(f()); }"
            ),
            ["effect `panic` is not declared"]
        );
        ok("loud() as int { print(\"loud\"); return 1; }
            struct S { n as int = loud(); m as int = 4; }
            f() as int (pure) {
                s as S = S { n = 3 };
                return s.m;
            }
            main() { print(f()); }");
    }

    #[test]
    fn create_runs_make_and_brings_its_trace() {
        let errs = errors(
            "cell C { x as mut int = 0;
                      make(n as int) as State {
                          print(\"made\");
                          State { x = n }
                      } }
             f(n as int) as int (alloc, conc, wait, panic) {
                 c as Cell<C> = create C(n);
                 return 1;
             }
             main() { print(f(7)); }",
        );
        assert_eq!(errs, ["effect `io` is not declared"]);
        ok("cell C { make() as ~State { e_from as List<int> = []; e as
            ~int = e_from.first();
                              e.or_return()~; State { } } }
            f() as ~int {
                c as Cell<C> = (create C()).or_return();
                return 1;
            }
            main() { print(f().or(2)); }");
    }

    #[test]
    fn a_call_in_the_index_on_the_left_is_a_call() {
        let errs = errors(
            "probe() as int { print(\"index\"); return 0; }
             grow() as int (alloc, panic) {
                 xs as mut List<int> = [1, 2];
                 xs[probe()] = 9;
                 return xs[0];
             }
             main() { print(grow()); }",
        );
        assert_eq!(errs, ["effect `io` is not declared"]);
        ok("boom() as ~int { nothing as List<int> = []; return
            nothing.first(); }
            g() as ~int {
                xs as mut List<int> = [1];
                xs[boom().or_return()] = 9;
                return xs[0];
            }
            main() { print(g().or(2)); }");
    }

    #[test]
    fn a_method_and_make_carry_their_contract() {
        ok("entity E {
                make() as State (idempotent) { State { } }
                inner() as int (idempotent) { return 1; }
            }
            f() as int (alloc, idempotent) {
                e as E = E();
                return e.inner();
            }
            main() { print(f()); }");
        assert_eq!(
            errors(
                "entity E { n as mut int = 0;
                            bump() mut (pure) {
                                state.n = state.n + 1;
                            } }
                 main() { e as mut E = E {}; e.bump(); }"
            ),
            ["contract `pure`: body touches the outside world"]
        );
    }

    #[test]
    fn a_ring_of_calls_settles() {
        ok("ping(n as int) as int (no_alloc) {
                if n <= 0 { return 0; }
                return pong(n - 1);
            }
            pong(n as int) as int (no_alloc) {
                if n <= 0 { return 1; }
                return ping(n - 1);
            }
            main() { print(\"{ping(4)}\"); }");
    }

    #[test]
    fn a_ring_that_spends_is_caught_everywhere() {
        assert_eq!(
            errors(
                "ping(n as int) as int (no_alloc) {
                        if n <= 0 { return 0; }
                        return pong(n - 1);
                    }
                    pong(n as int) as int (no_alloc) {
                        list as List<int> = [n];
                        return ping(list.len());
                    }
                    main() { print(\"{ping(4)}\"); }"
            )
            .len(),
            2
        );
    }

    #[test]
    fn a_silent_callee_breaks_the_word() {
        assert_eq!(
            errors(
                "plain(v as int) as int { return v + 1; }
                    steady(v as int) as int (stateless) {
                        return plain(v);
                    }
                    main() { print(\"{steady(1)}\"); }"
            ),
            vec!["callee lacks contract `stateless`"]
        );
    }

    #[test]
    fn carrying_the_word_is_enough() {
        ok("plain(v as int) as int (stateless) { return v + 1; }
            steady(v as int) as int (stateless) {
                return plain(v);
            }
            main() { print(\"{steady(1)}\"); }");
    }

    #[test]
    fn a_builtin_is_judged_by_its_effect() {
        ok("loud(v as int) as int (stateless) {
                print(\"шум\");
                return v;
            }
            main() { print(\"{loud(1)}\"); }");
    }

    #[test]
    fn a_method_is_a_body_too() {
        assert_eq!(
            errors(
                "entity Thing {
                        n as int;
                        items() as List<int> { return [1]; }
                    }
                    outer(t as Thing) as int (no_alloc) {
                        return t.items().len();
                    }
                    main() { t as Thing = Thing { n = 1 };
                             print(\"{outer(t)}\"); }"
            )
            .len(),
            1
        );
    }

    #[test]
    fn a_constructor_is_a_body_too() {
        assert_eq!(
            errors(
                "entity Bag {
                        xs as List<int>;
                        make() as State { State { xs = [1] } }
                    }
                    build() as Bag (no_alloc) { return Bag(); }
                    main() { b as Bag = build();
                    print(\"{b.xs.len()}\"); }"
            )
            .len(),
            1
        );
    }

    #[test]
    fn a_builtin_method_is_not_a_user_body() {
        ok("count(xs as List<int>) as int (no_alloc) {
                return xs.len();
            }
            main() { print(\"{count([1, 2])}\"); }");
    }

    #[test]
    fn a_word_not_on_the_list_needs_no_carrier() {
        ok("quiet(v as int) as int { return v + 1; }
            outer(v as int) as int (no_alloc) { return quiet(v); }
            main() { print(\"{outer(1)}\"); }");
    }

    #[test]
    fn parallel_and_panic_are_compatible() {
        ok("step(n as int) as int (parallel, panic) { return n + 1; }
            main() { print(step(4)); }");
    }

    #[test]
    fn requires_forbids_exits_blocks_and_leaks_panic_to_caller() {
        for bad in [
            "f(x as ~int) as ~int (requires(x.or_return() > 0)) { return 1; }
             main() {}",
            "f(x as ~int) as ~int (requires(x.or_stop(\"no\") > 0)) { return 1; }
             main() {}",
            "f(n as int) as ~int (requires(arena(bytes(8), \"s\") {
             |a| true })) {
                 return 1;
             }
             main() {}",
            "f(x as ~int) as ~int (requires(x.then { |v| v > 0 }.or(false))) {
                 return 1;
             }
             main() {}",
        ] {
            let said = super::tests::diagnostics(bad);
            assert!(
                said.iter().any(|d| d.code == lang_diagnostics::codes::E6020),
                "{said:?}"
            );
        }
        let caller = super::tests::diagnostics(
            "accept(d as int) as ~int (requires(3 / d > 0)) { return
             d; }
             call(d as int) as int (io) { return accept(d).or(-1); }
             main() { print(call(1)); }",
        );
        assert!(
            caller.iter().any(|d| {
                d.code == lang_diagnostics::codes::E6001
                    && d.message.contains("panic")
            }),
            "{caller:?}"
        );
        ok("accept(d as int) as ~int (requires(3 / d > 0)) { return d;
            }
            call(d as int) as int (io, panic) { return
            accept(d).or(-1); }
            main() { print(call(1)); }");
    }

    #[test]
    fn cell_messages_and_drain_require_panic() {
        for bad in [
            "cell C {
                 tick() {}
             }
             go(c as Addr<C>) (conc, alloc) { c.post().tick(); }
             main() { c as Cell<C> = create C(); go(&c); }",
            "cell C {
                 val() as int { return 1; }
             }
             go(c as Addr<C>) as int (conc, wait, alloc) { return
             c.ask().val(); }
             main() { c as Cell<C> = create C(); print(go(&c)); }",
            "cell C {
                 tick() {}
             }
             go() (conc, wait, alloc) {
                 c as Cell<C> = create C();
                 c.drain();
             }
             main() { go(); }",
        ] {
            let said = super::tests::diagnostics(bad);
            assert!(
                said.iter().any(|d| {
                    d.code == lang_diagnostics::codes::E6001
                        && d.message.contains("panic")
                }),
                "{said:?}"
            );
        }
        ok("cell C {
                tick() {}
                val() as int { return 1; }
            }
            go(c as Addr<C>) as int (conc, wait, alloc, panic) {
                c.post().tick();
                v as int = c.ask().val();
                return v;
            }
            main() {
                c as Cell<C> = create C();
                print(go(&c));
                c.drain();
            }");
    }
}

#[cfg(test)]
mod write_analysis_tests {
    use super::tests::{diagnostics, errors, ok};
    use lang_diagnostics::codes;

    #[test]
    fn r01_r02_direct_writes_fail_pure() {
        assert_eq!(
            errors(
                "entity Box { n as mut int = 0;
                              bump() mut (pure) { state.n = state.n +
                              1; } }
                 main() { }"
            ),
            vec!["contract `pure`: body touches the outside world"]
        );
        assert_eq!(
            errors(
                "entity Box { n as mut int = 0; }
                 bump(b as MutRef<Box>) (pure) { b.n = b.n + 1; }
                 main() { }"
            ),
            vec!["contract `pure`: body touches the outside world"]
        );
    }

    #[test]
    fn list_pop_on_mutref_breaks_pure() {
        assert_eq!(
            errors(
                "f(xs as MutRef<List<int>>) (pure) {
                     n as ~int = xs.pop();
                     n~;
                 }
                 main() { }"
            ),
            vec!["contract `pure`: body touches the outside world"]
        );
        ok(
            "f(xs as mut List<int>) as int (pure) {
                 n as ~int = xs.pop();
                 return n.or(0);
             }
             main() { }"
        );
    }

    #[test]
    fn r03_return_match_mutates_mutref() {
        assert_eq!(
            errors(
                "entity Box { n as mut int = 0; }
                 f(b as MutRef<Box>, flag as bool) as int (pure) {
                     return match flag {
                         true => { b.n = 1; 1 },
                         false => 0,
                     };
                 }
                 main() { }"
            ),
            vec!["contract `pure`: body touches the outside world"]
        );
    }

    #[test]
    fn r04_helper_mutating_mutref_breaks_pure() {
        assert_eq!(
            errors(
                "entity Box { n as mut int = 0; }
                 helper(b as MutRef<Box>) { b.n = b.n + 1; }
                 outer(b as MutRef<Box>) (pure) { helper(b); }
                 main() { }"
            ),
            vec!["contract `pure`: body touches the outside world"]
        );
    }

    #[test]
    fn a_nondeterministic_primitive_is_not_pure() {
        assert_eq!(
            errors(
                "f() as u64 (pure) { return pool_next_id(); }
                 main() { }"
            ),
            vec!["contract `pure`: body touches the outside world"]
        );
        assert_eq!(
            errors(
                "f() as u64 (stateless) { return pool_next_id(); }
                 main() { }"
            ),
            vec!["contract `stateless`: body reads external state"]
        );
        assert_eq!(
            errors(
                "f() as u64 (alloc) { return pool_next_id(); }
                 main() { }"
            ),
            vec!["effect `nondet` is not declared"]
        );
        ok("f() as u64 (alloc, nondet) { return pool_next_id(); }
            main() { }");
        ok("f() as u64 (thread_safe) { return pool_next_id(); }
            main() { }");
        ok("f() as u64 (reentrant) { return pool_next_id(); }
            main() { }");
        ok("entity Pool { n as mut u64 = 0;
                make() as State { State { n = pool_next_id() } }
                gen() as u64 { return pool_next_id(); } }
            main() { }");
    }

    #[test]
    fn r05_idempotent_and_parallel_catch_match_writes() {
        assert_eq!(
            errors(
                "entity Box { n as mut int = 0; }
                 f(b as MutRef<Box>, flag as bool) as int (idempotent)
                 {
                     return match flag {
                         true => { b.n = 1; 1 },
                         false => 0,
                     };
                 }
                 main() { }"
            ),
            vec!["contract `idempotent`: call leaves a trace"]
        );
        assert_eq!(
            errors(
                "entity Box { n as mut int = 0; }
                 f(b as MutRef<Box>, flag as bool) as int (parallel) {
                     return match flag {
                         true => { b.n = 1; 1 },
                         false => 0,
                     };
                 }
                 main() { }"
            ),
            vec!["contract `parallel`: call order is observable"]
        );
    }

    #[test]
    fn r06_requires_helper_mutating_mutref_is_refused() {
        assert_eq!(
            errors(
                "entity Box { n as mut int = 0; }
                 bump(b as MutRef<Box>) as bool { b.n = b.n + 1;
                 return true; }
                 f(b as MutRef<Box>) as ~int (requires(bump(b))) {
                 return 1; }
                 main() { }"
            ),
            vec!["the condition of `requires` must be pure"]
        );
    }

    #[test]
    fn r07_when_helper_mutating_mutref_is_refused() {
        assert_eq!(
            errors(
                "entity Box { n as mut int = 0; }
                 bump(b as MutRef<Box>) as bool { b.n = b.n + 1;
                 return true; }
                 f(b as MutRef<Box>, v as ~int) as ~int {
                     return v.when { |n| bump(b) };
                 }
                 main() { }"
            ),
            vec!["the condition of `.when` must be pure"]
        );
    }

    #[test]
    fn r08_requires_direct_block_keeps_e6020_without_duplicate_e6002() {
        let said = diagnostics(
            "f(x as ~int) as ~int (requires(x.then { |v| v > 0 }.or(false))) {
                 return 1;
             }
             main() {}",
        );
        assert!(said.iter().any(|d| d.code == codes::E6020), "{said:?}");
        assert!(!said.iter().any(|d| d.code == codes::E6002), "{said:?}");
    }

    #[test]
    fn r09_shadow_over_external_mutref_is_pure() {
        ok("entity Box { n as mut int = 0; }
            f(out as MutRef<Box>) as int (pure) {
                shadow out as mut int = 0;
                out = out + 1;
                return out;
            }
            main() { }");
    }

    #[test]
    fn r10_owned_entity_mut_method_stays_local() {
        ok("entity Box { n as mut int = 0;
                        bump() mut { state.n = state.n + 1; } }
            touch(b as mut Box) as int (pure) {
                b.bump();
                return b.n;
            }
            main() { }");
    }

    #[test]
    fn r11_r12_readonly_and_local_mutref_stay_pure() {
        ok("struct Box { n as mut int; }
            read_only(b as MutRef<Box>) as int (pure) { return b.n; }
            main() { }");
        ok("struct Box { n as mut int; }
            bump(b as MutRef<Box>) { b.n = b.n + 1; }
            local_only() as int (pure) {
                x as mut Box = Box { n = 0 };
                rx as MutRef<Box> = x.mut_ref();
                bump(rx);
                return x.n;
            }
            main() { }");
    }

    #[test]
    fn r13_write_keyword_and_panic_contracts_unchanged() {
        assert_eq!(
            errors("f() (write) {} main() {}"),
            vec!["the word `write` is not allowed in the list"]
        );
        ok("step(n as int) as int (pure, panic) { return n + 1; }
            par(n as int) as int (parallel, panic) { return n + 1; }
            main() { }");
    }

    #[test]
    fn all_ast_forms_report_external_writes() {
        let bx = "struct Box { n as mut int; opt as mut ~int; }
                  bump(b as MutRef<Box>) as int { b.n = b.n + 1;
                  return b.n; }";
        let cases = [
            "in_if_cond(b as MutRef<Box>) (pure) { if bump(b) > 0 { }
             }",
            "in_while_body(b as MutRef<Box>, k as int) (pure) {
                 i as mut int = 0; while i < k { b.n = i; i = i + 1; }
             }",
            "in_for_body(b as MutRef<Box>) (pure) {
                 for i in 0..2 { b.n = i; }
             }",
            "in_undo(b as MutRef<Box>) as ~int (pure) {
                 ~{ b.n = 1; } return 1;
             }",
            "in_reset(b as MutRef<Box>) (pure) { b.opt~; }",
            "in_search(b as MutRef<Box>, xs as Ref<List<int>>) as bool
             (pure) {
                 return xs.any[v](bump(b) > v);
             }",
            "in_then(b as MutRef<Box>, x as ~int) as ~int (pure) {
                 return x.then { |v| b.n = v; v };
             }",
            "in_match_alias(b as MutRef<Box>, flag as bool) (pure) {
                 l as mut Box = Box { n = 0, opt = empty };
                 lr as MutRef<Box> = l.mut_ref();
                 t as MutRef<Box> = match flag { true => b, false =>
                 lr };
                 t.n = 2;
             }",
        ];
        for c in cases {
            let said = diagnostics(&format!("{bx} {c} main() {{}}"));
            assert!(
                said.iter().any(|d| d.code == codes::E6002),
                "{c}: {said:?}"
            );
        }
    }

    #[test]
    fn param_selection_methods_and_paths_are_exact() {
        ok("struct Box { n as mut int; }
            swap_first(a as MutRef<Box>, b as MutRef<Box>) as int {
                a.n = a.n + 1;
                return b.n;
            }
            safe(ext as MutRef<Box>) as int (pure) {
                loc as mut Box = Box { n = 0 };
                lr as MutRef<Box> = loc.mut_ref();
                return swap_first(lr, ext);
            }
            main() {}");
        let said = diagnostics(
            "struct Box { n as mut int; }
             leaf(b as MutRef<Box>) { b.n = b.n + 1; }
             mid(b as MutRef<Box>) { leaf(b); }
             top(b as MutRef<Box>) (pure) { mid(b); }
             main() {}",
        );
        assert!(
            said.iter().any(|d| d.code == codes::E6002),
            "{said:?}"
        );
        let notes = format!("{said:?}");
        assert!(notes.contains("top → mid → leaf"), "{notes}");

        ok("struct Box { n as mut int; }
            p(b as MutRef<Box>, n as int) as int (pure) {
                if n <= 0 { return b.n; }
                return q(b, n - 1);
            }
            q(b as MutRef<Box>, n as int) as int (pure) {
                if n <= 0 { return 0; }
                return p(b, n - 1);
            }
            main() {}");
        assert_eq!(
            errors(
                "struct Box { n as mut int; }
                 p(b as MutRef<Box>, n as int) (pure) {
                     if n > 0 { q(b, n - 1); }
                 }
                 q(b as MutRef<Box>, n as int) (pure) {
                     if n <= 0 { b.n = 1; return; }
                     p(b, n - 1);
                 }
                 main() {}"
            ),
            vec![
                "contract `pure`: body touches the outside world",
                "contract `pure`: body touches the outside world",
            ]
        );
    }

    #[test]
    fn arena_local_span_is_pure_from_write_while_external_span_fails() {
        ok("fill_local() as int (alloc, panic, idempotent) {
                arena(bytes(64), \"s\") { |a|
                    w as MutSpan<int> = a.alloc_zeroed(4);
                    w.set(0, 42);
                };
                return 1;
            }
            main() {}");
        assert_eq!(
            errors(
                "fill_ext(w as MutSpan<int>) (idempotent) {
                     v as MutSpan<int> = w;
                     v.set(0, 7);
                 }
                 main() {}"
            ),
            vec!["contract `idempotent`: call leaves a trace"]
        );
    }

    #[test]
    fn when_allows_own_local_and_forbids_enclosing_local() {
        ok("f(v as ~int) as ~int {
                return v.when { |n|
                    t as mut int = n;
                    t = t + 1;
                    t > 0
                };
            }
            main() {}");
        assert_eq!(
            errors(
                "struct Box { n as mut int; }
                 bump(b as MutRef<Box>) as bool {
                     b.n = b.n + 1;
                     return true;
                 }
                 f(v as ~int) as ~int {
                     b as mut Box = Box { n = 0 };
                     rb as MutRef<Box> = b.mut_ref();
                     return v.when { |n| bump(rb) };
                 }
                 main() {}"
            ),
            vec!["the condition of `.when` must be pure"]
        );
    }

    #[test]
    fn mut_method_receiver_helper_undoable_push_and_empty_mut() {
        let said = diagnostics(
            "entity Box {
                 n as mut int = 0;
                 bump() mut (pure) {
                     sr as MutRef<Box> = state.mut_ref();
                     inc(sr);
                 }
             }
             inc(b as MutRef<Box>) { b.n = b.n + 1; }
             main() {}",
        );
        assert!(said.iter().any(|d| d.code == codes::E6002), "{said:?}");
        assert!(format!("{said:?}").contains("Box.bump → inc"), "{said:?}");

        assert_eq!(
            errors(
                "entity Box {
                     n as mut int = 0;
                     bump() mut { state.n = state.n + 1; }
                 }
                 via_mut_ref(b as MutRef<Box>) (pure) { b.bump(); }
                 main() {}"
            ),
            vec!["contract `pure`: body touches the outside world"]
        );

        ok("entity Box { n as mut int = 0; touch() mut (pure) { } }
            main() {}");

        for code in [
            "add(xs as MutRef<List<int>>) as ~int (alloc, idempotent) {
                 xs.push~(1);
                 return 1;
             }
             main() {}",
            "put_it(m as MutRef<Map<string, int>>) as ~int (alloc,
             idempotent) {
                 m.put~(\"a\", 1);
                 return 1;
             }
             main() {}",
        ] {
            let said = diagnostics(code);
            assert!(
                said.iter().any(|d| d.code == codes::E6002),
                "{code}: {said:?}"
            );
        }
    }

    #[test]
    fn metamorphic_direct_branch_match_and_helper_agree() {
        let base = "struct Box { n as mut int; }";
        let variants = [
            "w(b as MutRef<Box>) (pure) { b.n = 1; }",
            "w(b as MutRef<Box>) (pure) { if true { b.n = 1; } }",
            "w(b as MutRef<Box>) as int (pure) {
                 return match true { true => { b.n = 1; 1 }, false =>
                 0 };
             }",
            "h(b as MutRef<Box>) { b.n = 1; }
             w(b as MutRef<Box>) (pure) { h(b); }",
        ];
        for v in variants {
            let said = diagnostics(&format!("{base} {v} main() {{}}"));
            assert!(
                said.iter().any(|d| d.code == codes::E6002),
                "{v}: {said:?}"
            );
        }
    }

    #[test]
    fn for_over_foreign_mutref_reports_writes() {
        let base = "struct Box { n as mut int; }";
        assert_eq!(
            errors(&format!(
                "{base}
                 change(xs as MutRef<List<Box>>) (pure) {{
                     for item in xs {{
                         item.n = 9;
                     }}
                 }}
                 main() {{}}"
            )),
            vec!["contract `pure`: body touches the outside world"]
        );
        assert_eq!(
            errors(&format!(
                "{base}
                 write_item(b as MutRef<Box>) {{ b.n = 9; }}
                 change(xs as MutRef<List<Box>>) (pure) {{
                     for item in xs {{
                         write_item(item);
                     }}
                 }}
                 main() {{}}"
            )),
            vec!["contract `pure`: body touches the outside world"]
        );
    }

    #[test]
    fn for_readonly_and_owned_elements_stay_pure() {
        let base = "struct Box { n as mut int; }";
        ok(&format!(
            "{base}
             read(xs as MutRef<List<Box>>) as int (pure) {{
                 total as mut int = 0;
                 for item in xs {{
                     total = total + item.n;
                 }}
                 return total;
             }}
             count(view as Ref<List<Box>>) as int (pure) {{
                 total as mut int = 0;
                 for item in view {{
                     total = total + item.n;
                 }}
                 return total;
             }}
             sum() as int (pure) {{
                 total as mut int = 0;
                 for i in 0..10 {{
                     total = total + i;
                 }}
                 return total;
             }}
             main() {{}}"
        ));
    }

    #[test]
    fn cell_handler_writes_state_under_contracts() {
        for (contract, expected) in [
            ("pure", "contract `pure`: body touches the outside world"),
            ("idempotent", "contract `idempotent`: call leaves a trace"),
            ("parallel", "contract `parallel`: call order is observable"),
        ] {
            assert_eq!(
                errors(&format!(
                    "cell C {{
                         n as mut int = 0;
                         bump() mut ({contract}) {{ state.n += 1; }}
                     }}
                     main() {{}}"
                )),
                vec![expected],
                "state.n += 1 under {contract}"
            );
            assert_eq!(
                errors(&format!(
                    "cell C {{
                         n as mut int = 0;
                         set_it() mut ({contract}) {{ state.n = 9; }}
                     }}
                     main() {{}}"
                )),
                vec![expected],
                "state.n = 9 under {contract}"
            );
            assert_eq!(
                errors(&format!(
                    "cell C {{
                         n as mut int = 0;
                         atomic tx() mut ({contract}) {{ state.n = 9;
                         }}
                     }}
                     main() {{}}"
                )),
                vec![expected],
                "atomic under {contract}"
            );
        }

        assert_eq!(
            errors(
                "cell C {
                     xs as mut List<int> = [];
                     add() mut (alloc, idempotent) { state.xs.push(1);
                     }
                 }
                 main() {}"
            ),
            vec!["contract `idempotent`: call leaves a trace"]
        );
        assert_eq!(
            errors(
                "struct Box { n as mut int; }
                 leaf(b as MutRef<Box>) { b.n = 9; }
                 mid(b as MutRef<Box>) { leaf(b); }
                 cell C {
                     bx as mut Box = Box { n = 0 };
                     via_helper() mut (pure) {
                         r as MutRef<Box> = state.bx.mut_ref();
                         mid(r);
                     }
                 }
                 main() {}"
            ),
            vec!["contract `pure`: body touches the outside world"]
        );
        assert_eq!(
            errors(
                "cell C {
                     n as mut int = 0;
                     inc() mut { state.n = state.n + 1; }
                     via_method() mut (pure) { state.inc(); }
                 }
                 main() {}"
            ),
            vec!["contract `pure`: body touches the outside world"]
        );
    }

    #[test]
    fn cell_reads_noop_mut_make_and_owned_stay_pure() {
        ok("struct Box { n as mut int; }
            cell C {
                n as mut int = 0;
                make() as State (alloc, idempotent) { return State { n
                = 0 }; }
                get() as int (pure) { return state.n; }
                get_idem() as int (idempotent) { return state.n; }
                get_par() as int (parallel) { return state.n; }
                noop_mut() mut (pure) { }
                noop_idem() mut (idempotent) { }
                local_work() as int (pure) {
                    x as mut int = 1;
                    x = x + 2;
                    return x;
                }
                poke(b as mut Box) as int (pure) {
                    b.n = 9;
                    return b.n;
                }
            }
            main() {}");
        assert_eq!(
            errors(
                "cell C {
                     n as mut int = 0;
                     make() as State (pure) { return State { n = 0 }; }
                 }
                 main() {}"
            ),
            vec!["contract `no_alloc`: body allocates memory"]
        );
        ok("cell Bag {
                xs as List<int>;
                make() as State (alloc, idempotent) {
                    return State { xs = [1] };
                }
            }
            main() {}");
    }

    #[test]
    fn shortest_write_path_is_chosen_deterministically() {
        let said = diagnostics(
            "struct Box { n as mut int; }
             leaf(b as MutRef<Box>) { b.n = 1; }
             medium(b as MutRef<Box>) { leaf(b); }
             long_way(b as MutRef<Box>) { medium(b); }
             short_way(b as MutRef<Box>) { leaf(b); }
             top(b as MutRef<Box>) (pure) {
                 long_way(b);
                 short_way(b);
             }
             main() {}",
        );
        let e = said
            .iter()
            .find(|d| d.code == codes::E6002)
            .expect("диагностика записи");
        assert!(
            e.notes
                .iter()
                .any(|n| n.contains("top → short_way → leaf")),
            "путь: {:?}",
            e.notes
        );
    }

    #[test]
    fn self_recursion_permuting_arguments_is_caught() {
        assert_eq!(
            errors(
                "struct Box { n as mut int; }
                 rotate(a as MutRef<Box>, b as MutRef<Box>,
                        flag as bool) {
                     if flag {
                         a.n = 9;
                     } else {
                         rotate(b, a, true);
                     }
                 }
                 top(out as MutRef<Box>) (pure) {
                     local as mut Box = Box { n = 0 };
                     lv as MutRef<Box> = local.mut_ref();
                     rotate(lv, out, false);
                 }
                 main() { }"
            ),
            vec!["contract `pure`: body touches the outside world"]
        );
    }

    #[test]
    fn self_recursion_and_mutual_recursion_with_own_arguments_stay_pure() {
        ok(
            "struct Box { n as mut int; }
             swap_ok(a as MutRef<Box>, b as MutRef<Box>,
                     flag as bool) {
                 if flag {
                     a.n = 9;
                 } else {
                     swap_ok(b, a, true);
                 }
             }
             even(a as MutRef<Box>, depth as int) {
                 if depth <= 0 {
                     a.n = 9;
                 } else {
                     odd(a, depth - 1);
                 }
             }
             odd(a as MutRef<Box>, depth as int) {
                 even(a, depth - 1);
             }
             main_ok() (pure) {
                 p as mut Box = Box { n = 0 };
                 q as mut Box = Box { n = 0 };
                 pv as MutRef<Box> = p.mut_ref();
                 qv as MutRef<Box> = q.mut_ref();
                 swap_ok(pv, qv, false);
                 even(pv, 4);
             }
             main() { main_ok(); }",
        );
    }

    #[test]
    fn mutual_recursion_reaching_foreign_argument_is_caught() {
        assert_eq!(
            errors(
                "struct Box { n as mut int; }
                 even(a as MutRef<Box>, depth as int) {
                     if depth <= 0 {
                         a.n = 9;
                     } else {
                         odd(a, depth - 1);
                     }
                 }
                 odd(a as MutRef<Box>, depth as int) {
                     even(a, depth - 1);
                 }
                 top(out as MutRef<Box>) (pure) {
                     odd(out, 4);
                 }
                 main() { }"
            ),
            vec!["contract `pure`: body touches the outside world"]
        );
    }

    #[test]
    fn three_way_mutual_recursion_and_equal_length_tiebreak_hold() {
        let said = diagnostics(
            "struct Box { n as mut int; }
             f1(a as MutRef<Box>, b as MutRef<Box>,
                c as MutRef<Box>, k as int) {
                 if k > 0 { f2(b, c, a, k - 1); }
             }
             f2(a as MutRef<Box>, b as MutRef<Box>,
                c as MutRef<Box>, k as int) {
                 f3(b, c, a, k);
             }
             f3(a as MutRef<Box>, b as MutRef<Box>,
                c as MutRef<Box>, k as int) {
                 if k == 0 { c.n = 7; return; }
                 f1(a, b, c, k - 1);
             }
             caller(ext as MutRef<Box>) (pure) {
                 l1 as mut Box = Box { n = 0 };
                 l2 as mut Box = Box { n = 0 };
                 r1 as MutRef<Box> = l1.mut_ref();
                 r2 as MutRef<Box> = l2.mut_ref();
                 f1(r1, ext, r2, 3);
             }
             main() {}",
        );
        let e = said
            .iter()
            .find(|d| d.code == codes::E6002)
            .expect("диагностика записи");
        assert!(
            e.notes.iter().any(|n| n.contains("caller → f1 → f2 → \
                                               f3")),
            "путь: {:?}",
            e.notes
        );

        let tie = diagnostics(
            "struct Box { n as mut int; }
             leaf_a(b as MutRef<Box>) { b.n = 1; }
             leaf_b(b as MutRef<Box>) { b.n = 2; }
             top(b as MutRef<Box>) (pure) {
                 leaf_b(b);
                 leaf_a(b);
             }
             main() {}",
        );
        let te = tie
            .iter()
            .find(|d| d.code == codes::E6002)
            .expect("диагностика равных путей");
        assert!(
            te.notes.iter().any(|n| n.contains("top → leaf_a")),
            "путь: {:?}",
            te.notes
        );
    }
}

impl<'a> Checker<'a> {

    fn place_root(expr: &Expr) -> Option<String> {
        match &expr.kind {
            ExprKind::Name(name) => Some(name.clone()),
            ExprKind::Member { base, .. } => Self::place_root(base),
            ExprKind::Index { base, .. } => Self::place_root(base),
            _ => None,
        }
    }

    fn level_of(&self, name: &str) -> Option<usize> {
        self.scopes
            .iter()
            .rposition(|scope| scope.contains_key(name))
    }

    fn escapes_arena(
        &mut self,
        value: &Ty,
        place: &str,
        span: Span,
    ) -> bool {
        if self.in_arena == 0 {
            return false;
        }
        if carried(value, &self.tables()) != Carries::View {
            return false;
        }
        let inside = self
            .level_of(place)
            .is_some_and(|l| l >= self.arena_level);
        if inside {
            return false;
        }
        self.sink.push(
            Diagnostic::error(
                codes::E5003,
                format!(
                    "`{}` does not outlive the arena: place \
                     `{place}` is declared outside",
                    value.name()
                ),
                span,
            )
            .with_note(
                "a view can only be put where it is declared inside \
                 the arena",
            ),
        );
        true
    }

    fn return_from_arena(&mut self, value: &Ty, span: Span) {
        if self.in_arena == 0 {
            return;
        }
        if carried(value, &self.tables()) != Carries::View {
            return;
        }
        self.sink.push(
            Diagnostic::error(
                codes::E5003,
                format!(
                    "`{}` does not outlive the arena: `return` takes \
                     it outside",
                    value.name()
                ),
                span,
            )
            .with_note("a copy can be taken out: `a.copy_out(s)`"),
        );
    }

    fn block_value(
        &mut self,
        b: &Block,
        expected: Option<&Ty>,
    ) -> Option<Ty> {
        self.scopes.push(HashMap::new());
        let (rest, tail) = match b.statements.split_last() {
            Some((Stmt::Expr(e), rest)) if b.tail => (rest, Some(e)),
            _ => (&b.statements[..], None),
        };
        for st in rest {
            self.statement(st);
        }
        let value = match tail {
            Some(e) => self.expr(e, expected),
            None if always_leaves(&b.statements) => None,
            None => {
                if let Some(want) = expected {
                    if *want != Ty::Unit {
                        self.sink.push(
                            Diagnostic::error(
                                codes::E4028,
                                format!(
                                    "this arm gives no `{}`",
                                    want.name()
                                ),
                                b.span,
                            )
                            .with_note(
                                "the last line ends in `;`: remove it \
                                 to answer",
                            ),
                        );
                    }
                }
                Some(Ty::Unit)
            }
        };
        self.scopes.pop();
        value
    }

    fn arena(&mut self, a: &ArenaExpr) -> Option<Ty> {
        self.notes.sites.note(a.site.span, Reason::ArenaExhausted);
        let cap = self.expr(&a.cap, Some(&Ty::Resource));
        if let Some(t) = &cap {
            if *t != Ty::Resource {
                self.sink.push(
                    Diagnostic::error(
                        codes::E4001,
                        format!(
                            "capacity has type `Resource`, not `{}`",
                            t.name()
                        ),
                        a.cap.span,
                    )
                    .with_note(
                        "the first arena argument is capacity: \
                            `bytes(4096)`",
                    ),
                );
            }
        }
        let site = self.expr(&a.site, Some(&Ty::Str));
        if let Some(t) = &site {
            if *t != Ty::Str {
                self.sink.push(
                    Diagnostic::error(
                        codes::E4001,
                        format!(
                            "the site label is a string, but here it \
                                is `{}`",
                            t.name()
                        ),
                        a.site.span,
                    )
                    .with_note(
                        "the second arena argument is the \
                        site label",
                    ),
                );
            }
        }
        self.scopes.push(HashMap::new());
        self.bind_here(&a.binding, Ty::Arena, BindKind::Other);
        self.in_arena += 1;
        let kept_level = self.arena_level;
        self.arena_level = self.scopes.len() - 1;
        let (rest, tail) = match a.body.statements.split_last() {
            Some((Stmt::Expr(e), rest)) if a.body.tail => {
                (rest, Some(e))
            }
            _ => (&a.body.statements[..], None),
        };
        for st in rest {
            self.statement(st);
        }
        let value = match tail {
            Some(e) => self.expr(e, None).unwrap_or(Ty::Unit),
            None => Ty::Unit,
        };
        self.in_arena -= 1;
        self.arena_level = kept_level;
        self.scopes.pop();
        if carried(&value, &self.tables()) == Carries::View {
            let span = tail.map(|e| e.span).unwrap_or(a.binding_span);
            self.sink.push(
                Diagnostic::error(
                    codes::E5003,
                    format!(
                        "`{}` does not outlive the arena",
                        value.name()
                    ),
                    span,
                )
                .with_note("a copy can be taken out: `a.copy_out(s)`"),
            );
            return None;
        }
        Some(value)
    }

    fn arena_method(
        &mut self,
        owner: &Ty,
        name: &str,
        span: Span,
        args: &[Expr],
        expected: Option<&Ty>,
    ) -> Option<Ty> {
        match (owner, name) {
            (Ty::Arena, "alloc") => {
                let [value] = args else {
                    self.sink.error(
                        codes::E4009,
                        "`alloc` takes one value".to_string(),
                        span,
                    );
                    return None;
                };
                let wanted = match expected {
                    Some(Ty::Span(t)) => Some(t.as_ref()),
                    _ => None,
                };
                let t = self.expr(value, wanted)?;
                let tables = self.tables();
                if let Some(issue) =
                    capabilities::arena_issue(&t, &tables)
                {
                    self.sink.push(issue.diagnostic(&t, value.span));
                    return None;
                }
                Some(Ty::Span(Box::new(t)))
            }
            (Ty::Arena, "alloc_zeroed") => {
                let [count] = args else {
                    self.sink.error(
                        codes::E4009,
                        "`alloc_zeroed` takes a number of slots"
                            .to_string(),
                        span,
                    );
                    return None;
                };
                self.expr(
                    count,
                    Some(&Ty::Int(IntWidth::signed(64))),
                );
                match expected {
                    Some(Ty::MutSpan(item)) => {
                        if !has_zero(item) {
                            self.sink.push(
                                Diagnostic::error(
                                    codes::E4001,
                                    format!(
                                        "`{}` has no zero",
                                        item.name()
                                    ),
                                    span,
                                )
                                .with_note(
                                    "integers, floats, decimals and \
                                     bytes have a zero; put the rest \
                                     yourself",
                                ),
                            );
                            return None;
                        }
                        Some(Ty::MutSpan(item.clone()))
                    }
                    _ => {
                        self.sink.push(
                            Diagnostic::error(
                                codes::E4024,
                                "zeros have nowhere to take their \
                                    type from",
                                span,
                            )
                            .with_note(
                                "declare the view: `as mut \
                                    MutSpan<u8>`",
                            ),
                        );
                        None
                    }
                }
            }
            (Ty::Arena, "copy_out") => {
                let [view] = args else {
                    self.sink.error(
                        codes::E4009,
                        "`copy_out` takes one view".to_string(),
                        span,
                    );
                    return None;
                };
                match self.expr(view, None)? {
                    Ty::Span(item) | Ty::MutSpan(item) => {
                        Some(Ty::List(item))
                    }
                    other => {
                        self.sink.error(
                            codes::E5014,
                            format!(
                                "a view can be copied, but this is \
                                    `{}`",
                                other.name()
                            ),
                            view.span,
                        );
                        None
                    }
                }
            }
            (Ty::Span(item) | Ty::MutSpan(item), "get") => {
                let [at] = args else {
                    self.sink.error(
                        codes::E4009,
                        "`get` takes one place".to_string(),
                        span,
                    );
                    return None;
                };
                self.expr(
                    at,
                    Some(&Ty::Int(IntWidth::signed(64))),
                );
                Some(Ty::Optional(item.clone()))
            }
            (Ty::MutSpan(item), "set") => {
                let [at, value] = args else {
                    self.sink.error(
                        codes::E4009,
                        "`set` takes a place and a value".to_string(),
                        span,
                    );
                    return None;
                };
                self.expr(
                    at,
                    Some(&Ty::Int(IntWidth::signed(64))),
                );
                let want = (**item).clone();
                let got = self.expr(value, Some(&want));
                self.same_type(&Some(want), &got, value.span);
                Some(Ty::Optional(Box::new(Ty::Unit)))
            }
            (Ty::Span(_), "set") => {
                self.sink.push(
                    Diagnostic::error(
                        codes::E5012,
                        "`Span` cannot be written",
                        span,
                    )
                    .with_note("declare a `MutSpan` for writing"),
                );
                None
            }
            _ => {
                let has = match owner {
                    Ty::Arena => {
                        "there are `alloc`, `alloc_zeroed` and \
                            `copy_out`"
                    }
                    Ty::MutSpan(_) => "there are `get` and `set`",
                    _ => "there is `get`",
                };
                self.sink.push(
                    Diagnostic::error(
                        codes::E4012,
                        format!(
                            "`{}` has no method `{name}`",
                            owner.name()
                        ),
                        span,
                    )
                    .with_note(has),
                );
                None
            }
        }
    }
}

#[cfg(test)]
mod arena_tests {
    use super::tests::{fails_with, ok};

    #[test]
    fn an_arena_holds_and_reads() {
        ok("main() {
                arena(bytes(64), \"т\") { |a|
                    s as Span<int> = a.alloc(1);
                    v as ~int = s.get(0);
                    v.then { |x| print(\"{x}\"); };
                };
            }");
    }

    #[test]
    fn capacity_is_measured_in_bytes() {
        fails_with(
            "main() { arena(64, \"т\") { |a| }; }",
            "capacity has type `Resource`, not `i64`",
        );
        fails_with(
            "main() { arena(bytes(64), 1) { |a| }; }",
            "the site label is a string, but here it is `i64`",
        );
    }

    #[test]
    fn zeroed_takes_its_type_from_the_declaration() {
        ok("main() {
                arena(bytes(64), \"т\") { |a|
                    buf as MutSpan<u8> = a.alloc_zeroed(4);
                    buf.set(0, 1)~;
                };
            }");
        fails_with(
            "main() {
                 arena(bytes(64), \"т\") { |a|
                     a.alloc_zeroed(4)~;
                 };
             }",
            "zeros have nowhere to take their type from",
        );
    }

    #[test]
    fn a_read_only_view_refuses_writing() {
        fails_with(
            "main() {
                 arena(bytes(64), \"т\") { |a|
                     s as Span<int> = a.alloc(1);
                     s.set(0, 2)~;
                 };
             }",
            "`Span` cannot be written",
        );
    }

    #[test]
    fn a_view_has_no_text_form() {
        fails_with(
            "main() {
                 arena(bytes(64), \"т\") { |a|
                     s as Span<int> = a.alloc(1);
                     print(\"{s}\");
                 };
             }",
            "`Span<i64>` cannot be inserted into a string",
        );
    }

    #[test]
    fn the_arena_name_lives_only_in_its_body() {
        fails_with(
            "main() {
                 arena(bytes(64), \"т\") { |a| };
                 a.alloc(1)~;
             }",
            "is not declared",
        );
    }

    #[test]
    fn an_arena_value_frees_only_its_own_block() {
        for ty in ["List<int>", "Map<string, int>"] {
            let init =
                if ty.starts_with("Map") { "Map()" } else { "[]" };
            fails_with(
                &format!(
                    "main() {{
                         v as mut {ty} = {init};
                         arena(bytes(64), \"т\") {{ |a|
                             s as Span<{ty}> = a.alloc(v);
                         }};
                     }}"
                ),
                "an arena value holds heap memory",
            );
        }
        fails_with(
            "struct S<T> { fs as List<T>; }
             main() {
                 arena(bytes(64), \"т\") { |a|
                     s as Span<S<int>> = a.alloc(S { fs = [1] });
                 };
             }",
            "an arena value holds heap memory",
        );
        fails_with(
            "struct S { text as string; }
             main() {
                 arena(bytes(64), \"т\") { |a|
                     s as Span<S> = a.alloc(S { text = \"т\" });
                 };
             }",
            "an arena value holds heap memory",
        );
        fails_with(
            "main() {
                 n as int = 1;
                 f as (int) as int =
                     capture(n) (x as int) as int { x + n };
                 arena(bytes(64), \"т\") { |a|
                     s as Span<List<(int) as int>>
                         = a.alloc([f]);
                 };
             }",
            "an arena value holds a function that may capture",
        );
    }

    #[test]
    fn an_arena_takes_flat_values_and_strings() {
        ok("struct P { a as int; b as u8; }
            main() {
                opt as ~string = \"\";
                arena(bytes(128), \"т\") { |a|
                    n as Span<int> = a.alloc(42);
                    p as Span<P> = a.alloc(P { a = 1, b = 2 });
                    s as Span<string> = a.alloc(\"x\");
                    q as Span<~string> = a.alloc(opt);
                    g as Span<() as int (no_capture)> =
                        a.alloc(() as int { 1 });
                };
            }");
    }
}

pub fn carries_view(ty: &Ty, tables: &Tables) -> bool {
    carried(ty, tables) == Carries::View
}

#[cfg(test)]
mod escape_tests {
    use super::tests::{fails_with, ok};
    use super::{carries_view, HashMap, IntWidth, Tables, Ty};

    #[test]
    fn a_scalar_leaves_freely() {
        ok("main() {
                n as int = arena(bytes(64), \"т\") { |a|
                    b as MutSpan<int> = a.alloc_zeroed(4);
                    b.len
                };
                print(\"{n}\");
            }");
    }

    #[test]
    fn a_view_does_not() {
        fails_with(
            "main() {
                 s as Span<int> =
                     arena(bytes(64), \"т\") {
                         |a| a.alloc(1)
                     };
             }",
            "does not outlive the arena",
        );
    }

    #[test]
    fn a_view_hidden_in_a_wrapper_does_not_either() {
        let none = HashMap::new();
        let nothing = HashMap::new();
        let empty = HashMap::new();
        let tables = Tables {
            enums: &empty,
            types: &none,
            payloads: &nothing,
        };
        let view = |t: &Ty| carries_view(t, &tables);
        assert!(view(&Ty::Span(Box::new(Ty::Bool))));
        assert!(view(&Ty::Optional(Box::new(Ty::MutSpan(Box::new(
            Ty::Int(IntWidth::signed(64))
        ))))));
        assert!(view(&Ty::List(Box::new(Ty::Span(Box::new(
            Ty::Bool
        ))))));
        assert!(view(&Ty::Arena));
        assert!(!view(&Ty::Bool));
    }

    #[test]
    fn a_view_hidden_in_a_field_does_not_either() {
        fails_with(
            "struct Keeper {
                 seen as Span<int>;
             }

             main() {
                 k as Keeper =
                     arena(bytes(64), \"т\") {
                         |a| Keeper { seen = a.alloc(1) }
                     };
             }",
            "`Keeper` does not outlive the arena",
        );
    }

    #[test]
    fn a_struct_without_a_view_leaves_freely() {
        ok("struct Count {
                n as int;
            }

            main() {
                c as Count = arena(bytes(64), \"т\") {
                    |a| b as MutSpan<int> = a.alloc_zeroed(4);
                        Count { n = b.len }
                };
                print(\"{c.n}\");
            }");
    }

    #[test]
    fn a_cell_handle_is_not_a_view() {
        ok("cell Worker {
                n as mut int;

                make() as State {
                    State { n = 0 }
                }
            }

            main() {
                w as Cell<Worker> = create Worker();
                w.drain();
            }");
    }

    #[test]
    fn a_view_behind_a_type_argument_does_not_leave_either() {
        fails_with(
            "struct Box<T> { x as T; }

             main() {
                 b as Box<Span<int>> =
                     arena(bytes(64), \"т\") {
                         |a| Box { x = a.alloc(1) }
                     };
             }",
            "`Box<Span<i64>>` does not outlive the arena",
        );
    }

    #[test]
    fn a_view_in_a_variant_payload_does_not_leave_either() {
        fails_with(
            "enum E { X(s as Span<int>) }

             main() {
                 e as E = arena(bytes(64), \"т\") {
                     |a| E::X { s = a.alloc(1) }
                 };
             }",
            "`E` does not outlive the arena",
        );
    }

    #[test]
    fn a_view_written_into_a_place_from_outside_is_an_escape() {
        fails_with(
            "main() {
                 xs as mut List<Span<int>> = [];
                 arena(bytes(64), \"т\") { |a|
                     xs.push(a.alloc(1));
                 };
             }",
            "`Span<i64>` does not outlive the arena: place `xs` is \
             declared outside",
        );
        fails_with(
            "main() {
                 m as mut Map<string, Span<int>> = Map();
                 arena(bytes(64), \"т\") { |a|
                     m.put(\"x\", a.alloc(1));
                 };
             }",
            "`Span<i64>` does not outlive the arena: place `m` is \
             declared outside",
        );
    }

    #[test]
    fn a_return_inside_the_arena_returns_and_takes_no_view_out() {
        ok("first() as int {
                arena(bytes(16), \"т\") { |a|
                    s as Span<int> = a.alloc(7);
                    return s.get(0).or(0);
                };
            }
            main() { print(\"{first()}\"); }");
        fails_with(
            "take(fallback as Span<int>) as Span<int> {
                 arena(bytes(16), \"т\") { |a| return a.alloc(7); };
                 return fallback;
             }
             main() { }",
            "`Span<i64>` does not outlive the arena: `return` takes \
             it outside",
        );
    }

    #[test]
    fn a_view_written_into_a_place_from_inside_is_fine() {
        ok("main() {
                arena(bytes(64), \"т\") { |a|
                    ys as mut List<Span<int>> = [];
                    ys.push(a.alloc(1));
                    print(\"{ys.len()}\");
                };
            }");
    }

    #[test]
    fn a_ring_in_a_type_answers_instead_of_falling() {
        ok("enum E { X(n as ~E) }

            cell C {
                n as mut int = 0;

                make() as State {
                    State { n = 0 }
                }

                take(e as E) mut {
                    state.n = 1;
                }
            }

            main() {
                c as Cell<C> = create C();
                c.drain();
            }");
    }
}

impl<'a> Checker<'a> {
    fn create(
        &mut self,
        name: &str,
        args: &[Expr],
        span: Span,
    ) -> Option<Ty> {
        let Some(info) = self.types.get(name) else {
            self.sink.error(
                codes::E4002,
                format!("type `{name}` is not declared"),
                span,
            );
            return None;
        };
        if info.kind != TypeKind::Cell {
            self.sink.push(
                Diagnostic::error(
                    codes::E6013,
                    format!("`{name}` is not a `cell`"),
                    span,
                )
                .with_note(
                    "`create` builds a cell; a value and an object \
                     are built by name",
                ),
            );
            return None;
        }
        let params = info.make.clone();
        if params.is_some() {
            self.notes.sites.note(span, Reason::StackLimitExceeded);
        }
        match params {
            Some(params) => {
                if args.len() != params.len() {
                    self.sink.error(
                        codes::E4009,
                        format!(
                            "wrong number of arguments to build \
                             `{name}`: \
                            expected {}, passed {}",
                            params.len(),
                            args.len()
                        ),
                        span,
                    );
                }
                self.arguments(args, &params);
            }
            None if args.is_empty() => {}
            None => {
                self.sink.error(
                    codes::E4011,
                    format!("`{name}` has no constructor"),
                    span,
                );
            }
        }
        let made = Ty::Cell(name.to_string());
        Some(self.maybe_built(name, made))
    }
}

#[cfg(test)]
mod cell_tests {
    use super::tests::{fails_with, ok};

    const CELL: &str = "cell Counter {
                            count as mut int = 0;
                            make(start as int) as State {
                                State { count = start }
                            }
                            current() as int {
                                return state.count;
                            }
                        }
                       ";

    #[test]
    fn an_area_is_built_by_word() {
        ok(&format!(
            "{CELL}main() {{
                 c as Cell<Counter> = create Counter(5);
                 print(\"есть\");
             }}"
        ));
    }

    #[test]
    fn a_field_stays_inside() {
        fails_with(
            &format!(
                "{CELL}main() {{
                     c as Cell<Counter> = create Counter(1);
                     print(\"{{c.count}}\");
                 }}"
            ),
            "field `count` lives inside `Counter`",
        );
    }

    #[test]
    fn a_handler_is_not_called_from_outside() {
        fails_with(
            &format!(
                "{CELL}main() {{
                     c as Cell<Counter> = create Counter(1);
                     print(\"{{c.current()}}\");
                 }}"
            ),
            "`current` is a handler of `Counter`",
        );
    }

    #[test]
    fn an_object_crosses_the_border_by_move() {
        fails_with(
            "entity Shared { n as mut int; }
             cell Worker {
                 seen as mut int = 0;
                 take(s as Shared) mut { state.seen = 1; }
             }
             main() {
                 w as Cell<Worker> = create Worker();
                 s as Shared = Shared { n = 1 };
                 w.post().take(s);
                 w.post().take(s);
                 w.drain();
             }",
            "value was moved; name still needed",
        );
        ok("entity Shared { n as mut int; }
            cell Worker {
                seen as mut int = 0;
                take(s as Shared) mut { state.seen = 1; }
            }
            main() {
                w as Cell<Worker> = create Worker();
                s as Shared = Shared { n = 1 };
                w.post().take(s);
                w.drain();
            }");
        ok("struct Point { x as int; }
            cell Worker {
                seen as mut int = 0;
                take(p as Point) mut { state.seen = p.x; }
            }
            main() { w as Cell<Worker> = create Worker(); }");
    }

    #[test]
    fn a_reference_does_not_cross_into_a_cell() {
        let src = "entity Shared { n as mut int; }
             cell Worker {
                 seen as mut int = 0;
                 take(s as Ref<Shared>) mut { state.seen = s.n; }
             }
             main() { }";
        fails_with(src, "a reference does not cross into a cell");
        let notes: Vec<String> = super::tests::diagnostics(src)
            .into_iter()
            .flat_map(|d| d.notes)
            .collect();
        assert!(
            notes.iter().any(|n| n.contains("parameter `Shared`")),
            "{notes:?}"
        );
    }

    #[test]
    fn a_constructor_argument_also_crosses_by_move() {
        fails_with(
            "entity Shared { n as mut int; }
             cell Worker {
                 keep as Shared;
                 make(s as Shared) as State { State { keep = s } }
             }
             main() {
                 x as Shared = Shared { n = 1 };
                 w as Cell<Worker> = create Worker(x);
                 print(\"{x.n}\");
                 w.drain();
             }",
            "value was moved; name still needed",
        );
        ok("entity Shared { n as mut int; }
            cell Worker {
                keep as Shared;
                make(s as Shared) as State { State { keep = s } }
            }
            main() {
                x as Shared = Shared { n = 1 };
                w as Cell<Worker> = create Worker(x);
                w.drain();
            }");
    }

    #[test]
    fn create_builds_areas_only() {
        fails_with(
            "entity Box {
                 n as int;
                 make(n as int) as State { State { n = n } }
             }
             main() { b as Cell<Box> = create Box(1); }",
            "unknown type",
        );
    }

    #[test]
    fn a_leaving_make_makes_create_optional() {
        fails_with(
            "cell Account {
                 money as mut int;
                 make(start as int) as ~State {
                     s as ~int = start;
                     checked as ~int = s.when { |v| v >= 0 };
                     State { money = checked.or_return() }
                 }
             }
             main() {
                 a as Cell<Account> = create Account(-1);
                 print(\"готово\");
             }",
            "may be absent where `Cell<Account>` is required",
        );
    }
}

impl<'a> Checker<'a> {
    fn post(&mut self, e: &Expr) {
        let Some((cell, handler)) = self.message(e, "post") else {
            return;
        };
        self.notes.sites.note(e.span, Reason::CellStopped);
        self.notes.sites.note(e.span, Reason::StackLimitExceeded);
        if handler.result.is_some() {
            let name = match &e.kind {
                ExprKind::MethodCall { name, .. } => name.as_str(),
                _ => "",
            };
            self.sink.push(
                Diagnostic::error(
                    codes::E6010,
                    format!(
                        "`post` takes no answer, but handler \
                         `{cell}.{name}` gives one"
                    ),
                    e.span,
                )
                .with_note("ask for the answer: `c.ask().handler()`"),
            );
        }
    }

    fn ask(&mut self, e: &Expr, span: Span) -> Option<Ty> {
        let (cell, handler) = self.message(e, "ask")?;
        self.notes.sites.note(span, Reason::CellStopped);
        self.notes.sites.note(span, Reason::CellBusy);
        self.notes.sites.note(span, Reason::StackLimitExceeded);
        let Some(out) = handler.result.clone() else {
            let name = match &e.kind {
                ExprKind::MethodCall { name, .. } => name.as_str(),
                _ => "",
            };
            self.sink.push(
                Diagnostic::error(
                    codes::E6010,
                    format!(
                        "handler `{cell}.{name}` gives no answer, but \
                         `ask` expects one"
                    ),
                    span,
                )
                .with_note("send without an answer: \
                            `c.post().handler()`"),
            );
            return None;
        };
        Some(out)
    }

    fn message(
        &mut self,
        e: &Expr,
        word: &str,
    ) -> Option<(String, MethodSig)> {
        let ExprKind::MethodCall {
            base, name, args, ..
        } = &e.kind
        else {
            self.sink.push(
                Diagnostic::error(
                    codes::E6012,
                    format!("`{word}` is sent to a cell handler"),
                    e.span,
                )
                .with_note(
                    "one form only: cell name, dot, handler name, \
                     arguments",
                ),
            );
            return None;
        };
        let owner = self.expr(base, None)?;
        let (Ty::Cell(cell) | Ty::Addr(cell)) = owner else {
            self.sink.push(
                Diagnostic::error(
                    codes::E6013,
                    format!(
                        "`{word}` takes a cell, but this is `{}`",
                        owner.name()
                    ),
                    base.span,
                )
                .with_note("a cell is created with `create`"),
            );
            return None;
        };
        let info = self.types.get(&cell)?;
        let Some(sig) = info.methods.get(name) else {
            let mut all: Vec<&str> =
                info.methods.keys().map(|k| k.as_str()).collect();
            all.sort_unstable();
            self.sink.push(
                Diagnostic::error(
                    codes::E6012,
                    format!("`{cell}` has no handler `{name}`"),
                    e.span,
                )
                .with_note(if all.is_empty() {
                    "it has no handlers at all".to_string()
                } else {
                    format!("one of: {}", all.join(", "))
                }),
            );
            return None;
        };
        let params = sig.params.clone();
        let sig = MethodSig {
            params: sig.params.clone(),
            result: sig.result.clone(),
            writes: sig.writes,
            atomic: sig.atomic,
        };
        if args.len() != params.len() {
            self.sink.error(
                codes::E4009,
                format!(
                    "wrong number of arguments for `{name}`: \
                    expected {}, passed {}",
                    params.len(),
                    args.len()
                ),
                e.span,
            );
            return Some((cell, sig));
        }
        self.arguments(args, &params);
        Some((cell, sig))
    }
}

#[cfg(test)]
mod message_tests {
    use super::tests::{fails_with, ok};

    const COUNTER: &str = "cell Counter {
                             count as mut int = 0;
                             make(start as int) as State {
                                 State { count = start } }
                             bump(n as int) mut {
                                 state.count =
                                     state.count + n; }
                             current() as int {
                                 return state.count; } }
                          ";

    #[test]
    fn a_message_goes_and_an_answer_comes_back() {
        ok(&format!(
            "{COUNTER}main() {{
                 c as Cell<Counter> = create Counter(5);
                 c.post().bump(3);
                 n as int = c.ask().current();
                 print(\"{{n}}\");
             }}"
        ));
    }

    #[test]
    fn writing_into_a_cell_says_the_truth() {
        for handle in ["Cell<Counter>", "mut Cell<Counter>"] {
            fails_with(
                &format!(
                    "{COUNTER}main() {{
                         c as {handle} = create Counter(5);
                         c.count = 9;
                     }}"
                ),
                "is changed by its cell",
            );
        }
    }

    #[test]
    fn a_post_refuses_an_answer() {
        fails_with(
            &format!(
                "{COUNTER}main() {{
                     c as Cell<Counter> = create Counter(5);
                     c.post().current();
                 }}"
            ),
            "`post` takes no answer, but handler `Counter.current` \
             gives one",
        );
    }

    #[test]
    fn an_ask_needs_one() {
        let said = super::tests::errors(&format!(
            "{COUNTER}main() {{
                 c as Cell<Counter> = create Counter(5);
                 n as int = c.ask().bump(1);
             }}"
        ));
        assert_eq!(
            said,
            ["handler `Counter.bump` gives no answer, but `ask` \
              expects one"]
        );
    }

    #[test]
    fn a_post_refuses_an_answering_handler() {
        fails_with(
            "cell C { n as int = 0; make() as State { State { } }
                      beep() as ~int { nothing as List<int> = [];
                      return nothing.first(); } }
             main() { c as Cell<C> = create C(); c.post().beep(); }",
            "`post` takes no answer",
        );
    }

    #[test]
    fn an_ask_carries_the_absence_to_the_sender() {
        fails_with(
            "cell C { n as int = 0; make() as State { State { } }
                      get() as ~int { nothing as List<int> = [];
                      return nothing.first(); } }
             main() { c as Cell<C> = create C();
                      n as int = c.ask().get(); }",
            "may be absent where `i64` is required",
        );
    }

    #[test]
    fn a_message_needs_a_cell_and_a_handler() {
        fails_with(
            "main() { x as int = 1; x.post().bump(); }",
            "`post` takes a cell, but this is `i64`",
        );
        fails_with(
            &format!(
                "{COUNTER}main() {{
                     c as Cell<Counter> = create Counter(5);
                     c.post().nope();
                 }}"
            ),
            "`Counter` has no handler `nope`",
        );
        fails_with(
            "main() { x as int = 1; x.post(); }",
            "is sent to a cell handler",
        );
    }
}

impl<'a> Checker<'a> {
    fn drain(&mut self, e: &Expr) {
        let Some(what) = self.expr(e, None) else {
            return;
        };
        if matches!(what, Ty::Cell(_)) {
            self.notes.sites.note(e.span, Reason::CellStopped);
            self.notes.sites.note(e.span, Reason::CellBusy);
            return;
        }
        self.sink.push(
            Diagnostic::error(
                codes::E6013,
                format!(
                    "only a cell can be stopped, but this is `{}`",
                    what.name()
                ),
                e.span,
            )
            .with_note("a cell is created with `create`"),
        );
    }
}

#[cfg(test)]
mod drain_tests {
    use super::tests::{fails_with, ok};

    #[test]
    fn only_a_cell_can_be_stopped() {
        fails_with(
            "main() { x as int = 1; x.drain(); }",
            "only a cell can be stopped, but this is `i64`",
        );
        ok("cell C { n as int = 0; make() as State { State { } } }
            main() { c as Cell<C> = create C(); c.drain(); }");
    }
}

impl<'a> Checker<'a> {
    fn no_trace(&mut self, body: &[Stmt]) {
        walk_body(body, &mut |node| {
            let (span, what) = match node {
                BodyNode::Stmt(Stmt::Post(e)) => (e.span, "`post`"),
                BodyNode::Stmt(Stmt::Drain(e)) => (e.span, "`drain`"),
                BodyNode::Expr(e)
                    if matches!(e.kind, ExprKind::Ask(_)) =>
                {
                    self.sink.push(
                        Diagnostic::error(
                            codes::E6003,
                            "not allowed in a deal: `ask`",
                            e.span,
                        )
                        .with_note(
                            "the answer would come from a world that \
                             does not exist yet",
                        ),
                    );
                    return None;
                }
                BodyNode::Expr(e)
                    if matches!(
                        e.kind,
                        ExprKind::Create { .. }
                    ) =>
                {
                    (e.span, "`create`")
                }
                BodyNode::Expr(e) if printing(e).is_some() => {
                    (e.span, "print")
                }
                BodyNode::Expr(e) if nondeterministic(e).is_some() => {
                    (e.span, "a nondeterministic call")
                }
                _ => return None,
            };
            self.sink.push(
                Diagnostic::error(
                    codes::E6007,
                    format!("not allowed in a deal: {what}"),
                    span,
                )
                .with_note(
                    "there is nothing to roll this back with; a \
                     message can be deferred to the end of the deal \
                     with `emit`",
                ),
            );
            None
        });
    }

    fn emit(&mut self, e: &Expr) {
        if !self.in_atomic {
            self.sink.push(
                Diagnostic::error(
                    codes::E6009,
                    "`emit` exists only inside a deal",
                    e.span,
                )
                .with_note(
                    "outside a deal there is nothing to defer to: \
                     write `post`",
                ),
            );
            return;
        }
        let Some((cell, handler)) = self.message(e, "emit") else {
            return;
        };
        self.notes.sites.note(e.span, Reason::CellStopped);
        if handler.result.is_some() {
            let name = match &e.kind {
                ExprKind::MethodCall { name, .. } => name.as_str(),
                _ => "",
            };
            self.sink.push(
                Diagnostic::error(
                    codes::E6010,
                    format!(
                        "`emit` takes no answer, but handler \
                         `{cell}.{name}` gives one"
                    ),
                    e.span,
                )
                .with_note(
                    "no one can wait for an answer: the deal \
                    is still running",
                ),
            );
        }
    }
}

#[cfg(test)]
mod atomic_tests {
    use super::codes::{E6001, E6003, E6007};
    use super::tests::{diagnostics, fails_with, ok};

    const LOG: &str = "cell Log {
        hit(n as int) { print(n); }
        tick() {}
        ready() as bool { return true; }
    }";

    fn in_deal(body: &str) -> String {
        format!(
            "{LOG}
             cell Worker {{
                 atomic run(log as Addr<Log>) as ~int {{
                     {body}
                     return 1;
                 }}
             }}
             main() {{}}"
        )
    }

    fn in_match(body: &str) -> String {
        format!("match true {{ true => {{ {body} }}, false => {{}}
                 }};")
    }

    fn message_bodies(statement: &str) -> [String; 7] {
        [
            statement.to_string(),
            in_match(statement),
            format!("arena(bytes(8), \"s\") {{ |_a| {statement} }};"),
            format!("x as ~int = 1; x.then {{ |_v| {statement} }};"),
            format!("if true {{ {statement} }}"),
            format!("while false {{ {statement} }}"),
            format!("for _i in 0..1 {{ {statement} }}"),
        ]
    }

    #[test]
    fn immediate_messages_in_a_deal_are_rejected_at_any_depth() {
        for (statement, effect) in [
            ("log.post().tick();", "`post`"),
            ("log.drain();", "`drain`"),
            ("if log.ask().ready() {}", "`ask`"),
        ] {
            for body in message_bodies(statement)
                .into_iter()
                .chain([format!("~{{ {statement} }}")])
            {
                let said = diagnostics(&in_deal(&body));
                let code = if effect == "`ask`" { E6003 } else { E6007 };
                let message = format!("not allowed in a deal: \
                                       {effect}");
                let count = said
                    .iter()
                    .filter(|d| d.code == code && d.message == message)
                    .count();
                assert_eq!(count, 1, "{body}: {said:?}");
            }
        }
    }

    #[test]
    fn message_effects_are_required_at_any_depth() {
        for (statement, facts) in [
            ("log.post().tick();", &["conc", "panic"][..]),
            ("log.drain();", &["conc", "wait", "panic"][..]),
        ] {
            for body in message_bodies(statement)
                .into_iter()
                .chain([format!("~{{ {statement} }}")])
            {
                let said = diagnostics(&format!(
                    "{LOG}
                     run(log as Addr<Log>) as ~int () {{
                         {body}
                         return 1;
                     }}
                     main() {{}}"
                ));
                for fact in facts {
                    let message = format!("effect `{fact}` is not \
                                           declared");
                    let count = said
                        .iter()
                        .filter(|d| d.code == E6001 && d.message == message)
                        .count();
                    assert_eq!(count, 1, "{body} / {fact}: {said:?}");
                }
            }
        }
    }

    #[test]
    fn deferred_handler_effects_are_allowed_at_any_depth() {
        for body in message_bodies("emit log.hit(1);") {
            ok(&in_deal(&body));
        }
    }

    #[test]
    fn deferred_arguments_are_checked_inside_the_deal() {
        let body = in_match("emit log.hit(next());");
        let said = diagnostics(&format!(
            "{} next() as int {{ print(1); return 1; }}",
            in_deal(&body)
        ));
        assert_eq!(said.len(), 1, "{said:?}");
        assert_eq!(said[0].code, E6007);
        assert!(said[0].notes.iter().any(|n| n.contains("next")), "{said:?}");
    }

    #[test]
    fn uncalled_functions_have_their_own_message_effects() {
        let statements = "helper(log as Addr<Log>) {
                          log.post().tick(); }
             _unused as (Addr<Log>) as () =
                 (log as Addr<Log>) { log.post().tick(); };";
        for body in [statements.to_string(), in_match(statements)] {
            ok(&in_deal(&body));
            ok(&format!("{LOG} run() () {{ {body} }} main() {{}}"));
        }
    }

    #[test]
    fn a_turn_leaves_no_trace_it_cannot_undo() {
        for (body, why) in [
            ("print(\"след\"); state.n = 1;", "print"),
            ("me.post().bump(); state.n = 1;", "`post`"),
            ("me.drain(); state.n = 1;", "`drain`"),
            (
                "me.ask().count().or(0)~; state.n = 1;",
                "`ask`",
            ),
        ] {
            fails_with(
                &format!(
                    "cell C {{ n as mut int = 0;
                               make() as State {{ State {{ }} }}
                               bump() mut {{ state.n = 2; }}
                               count() as ~int {{ return state.n; }}
                               atomic go(me as Addr<C>) mut
                                   {{ {body} }} }}
                     main() {{ c as Cell<C> = create C();
                               c.post().go(&c); }}"
                ),
                &format!("not allowed in a deal: {why}"),
            );
        }
    }

    #[test]
    fn an_emit_belongs_to_a_turn() {
        fails_with(
            "cell C { n as mut int = 0;
                      make() as State { State { } }
                      bump() mut { state.n = 1; }
                      go(me as Addr<C>) mut { emit me.bump(); } }
             main() { c as Cell<C> = create C(); c.post().go(&c); }",
            "`emit` exists only inside a deal",
        );
        ok("cell C { n as mut int = 0;
                    make() as State { State { } }
                    bump() mut { state.n = 1; }
                    atomic go(me as Addr<C>) mut { emit me.bump(); } }
            main() { c as Cell<C> = create C(); c.post().go(&c); }");
    }

    #[test]
    fn only_a_cell_makes_a_deal() {
        for kind in ["entity", "struct"] {
            fails_with(
                &format!(
                    "{kind} T {{ n as mut int = 0;
                                 atomic go() mut
                                     {{ state.n = 1; }} }}
                     main() {{ }}"
                ),
                "a deal belongs to a cell, but `T` is",
            );
        }
    }

    #[test]
    fn a_turn_leaves_no_trace_through_a_call_either() {
        fails_with(
            "cell Box { make() as State { State { } }
                        atomic tick() as int { return hidden(); } }
             hidden() as int { print(\"тут\"); return 1; }
             main() { b as Cell<Box> = create Box(); }",
            "not allowed in a deal: a call leaves a trace",
        );
        ok("cell Log { make() as State { State { } } add() mut {
            print(\"запись\"); } }
            cell Box {
                log as Addr<Log>;
                make(l as Addr<Log>) as State { State { log = l } }
                atomic tick() as int { emit state.log.add();
                                       return 1; }
            }
            main() { l as Cell<Log> = create Log(); }");
    }

    #[test]
    fn a_question_in_a_header_is_named_once() {
        let said = super::tests::errors(
            "cell O { make() as State { State { } } ready() as bool {
             return true; } }
             cell B { n as mut int = 0;
                      make() as State { State { } }
                      atomic go(o as Addr<O>) mut {
                          if o.ask().ready() { state.n = 1; }
                      } }
             main() { }",
        );
        assert_eq!(said, ["not allowed in a deal: `ask`"]);
    }
}

impl<'a> Checker<'a> {
    fn proof(&mut self, e: &Expr, word: &str) {
        let Some(t) = self.expr(e, Some(&Ty::Bool)) else {
            return;
        };
        if t == Ty::Bool {
            return;
        }
        self.sink.push(
            Diagnostic::error(
                codes::E4020,
                format!(
                    "`{word}` checks a `bool`, but this is `{}`",
                    t.name()
                ),
                e.span,
            )
            .with_note("compare: `==`, `>`, `<`"),
        );
    }
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn check_proofs(
    program: &Program,
    declared: &HashMap<&str, Signature>,
    consts: &HashMap<String, Binding>,
    builtins: &HashMap<&'static str, Builtin>,
    enums: &HashMap<String, Vec<String>>,
    types: &HashMap<String, TypeInfo>,
    payloads: &HashMap<String, Vec<(String, Ty)>>,
    panics: &mut Vec<Span>,
    question_panics: &mut Vec<Span>,
    sink: &mut Sink,
    resolution: &Resolution,
    typed: &mut HashMap<(u32, u32, u32), Ty>,
    notes: &mut Notes,
) {
    proof_lifetimes::no_invariant_program(program, sink);
    let layout = Layout::new(program);
    let mut names: Vec<(&str, &str)> = Vec::new();
    for d in &program.tests {
        if let Some((_, kind)) =
            names.iter().find(|(n, _)| *n == d.name)
        {
            sink.error(
                codes::E3002,
                format!(
                    "`{}` is taken in this scope: {kind} above",
                    d.name
                ),
                d.name_span,
            );
            continue;
        }
        names.push((&d.name, d.kind.word()));

        if d.kind == TestKind::Test {
            proof_lifetimes::no_invariant(&d.body.statements, sink);
        }
        if d.kind == TestKind::Scenario {
            proof_lifetimes::short_lived(&d.body, resolution, sink);
        }

        let mut c = Checker {
            typed,
            notes,
            sink,
            consts: &consts,
            builtins,
            functions: declared,
            enums,
            types,
            payloads,
            layout: &layout,
            panics,
            question_panics,
            result: None,
            result_place: None,
            scopes: Vec::new(),
            loops: 0,
            generics: Vec::new(),
            caps: HashMap::new(),
            effect_scope: Vec::new(),
            in_check: true,
            frames: Vec::new(),
            top_undos: BTreeSet::new(),
            undoable: Vec::new(),
            mut_aliases: HashMap::new(),
            next_frame: None,
            making: None,
            answering: false,
            in_atomic: false,
            in_arena: 0,
            arena_level: 0,
                floors: Vec::new(),
        };
        c.scopes.push(HashMap::new());
        c.block(&d.body.statements);
        c.scopes.pop();
    }
}

#[cfg(test)]
mod proof_tests {
    use super::tests::{fails_with, ok};

    #[test]
    fn a_condition_is_a_bool() {
        fails_with(
            "test t { assert 1; }",
            "`assert` checks a `bool`, but this is `i64`",
        );
        fails_with(
            "scenario s { invariant \"да\"; }",
            "`invariant` checks a `bool`, but this is `string`",
        );
    }

    #[test]
    fn an_invariant_needs_steps_after_it() {
        fails_with(
            "test t { c as int = 1; invariant c == 1; }",
            "`invariant` only appears in a scenario",
        );
        ok("scenario s { c as int = 1; invariant c == 1; }");
    }

    #[test]
    fn an_invariant_is_refused_at_any_depth() {
        fails_with(
            "test t { c as int = 1;
                      if c == 1 { invariant c == 1; } }",
            "`invariant` only appears in a scenario",
        );
    }

    #[test]
    fn a_file_of_proofs_needs_no_main() {
        ok("test t { assert 2 + 2 == 4; }");
        fails_with(
            "other() { }",
            "the program has no `main` function",
        );
    }

    #[test]
    fn two_proofs_do_not_share_a_name() {
        fails_with(
            "test t { assert true; }
             test t { assert true; }",
            "is taken in this scope",
        );
    }

    #[test]
    fn a_check_gives_no_result() {
        for kind in ["test", "scenario"] {
            let src = format!("{kind} t {{ return 1; }}");
            fails_with(&src, "a check gives no result");
            let notes: Vec<String> = super::tests::diagnostics(&src)
                .into_iter()
                .flat_map(|d| d.notes)
                .collect();
            assert!(
                notes.iter().all(|n| !n.contains("`as`")),
                "{notes:?}"
            );
            ok(&format!("{kind} t {{ return; }}"));
        }
    }

    #[test]
    fn a_proof_body_is_an_ordinary_body() {
        fails_with(
            "test t { a as int = \"текст\"; }",
            "declared type `i64`, but the value has type `string`",
        );
        fails_with(
            "test t { assert nope(); }",
            "function `nope` is not declared",
        );
    }
}

#[cfg(test)]
mod constants {
    use super::tests::{errors, fails_with, ok};

    #[test]
    fn a_constant_is_a_value_like_any_other() {
        ok("const MAX as int = 3;
            main() { print(\"{MAX}\"); }");
    }

    #[test]
    fn a_constant_may_lean_on_one_declared_above_it() {
        ok("const BASE as int = 10;
            const DOUBLE as int = BASE + BASE;
            main() { print(\"{DOUBLE}\"); }");
    }

    #[test]
    fn a_constant_may_not_lean_on_one_declared_below() {
        fails_with(
            "const A as int = B;
             const B as int = 1;
             main() { }",
            "`B` is not a constant declared above",
        );
    }

    #[test]
    fn a_constant_name_shouts() {
        fails_with(
            "const small as int = 1;
             main() { }",
            "written in capitals",
        );
    }

    #[test]
    fn a_constant_is_not_written_into() {
        assert!(!errors(
            "const MAX as int = 3;
                     main() { MAX = 4; }"
        )
        .is_empty());
    }

    #[test]
    fn only_a_declared_pure_function_is_called_before_the_run() {
        fails_with(
            "double(n as int) as int { return n * 2; }
             const TWICE as int = double(2);
             main() { }",
            "`double` is not declared `pure`",
        );
        ok("double(n as int) as int (pure) { return n * 2; }
            const TWICE as int = double(2);
            main() { print(\"{TWICE}\"); }");
    }

    #[test]
    fn a_direct_call_declares_pure() {
        fails_with(
            "noisy(n as int) as int { print(\"шум\"); return n; }
             const N as int = noisy(1); main() { }",
            "`noisy` is not declared `pure`",
        );
    }

    #[test]
    fn what_needs_the_world_is_not_a_constant() {
        fails_with(
            "const PLACES as List<int> = [1, 2];
             main() { }",
            "is not computed before run",
        );
    }
}

pub fn held_places(
    program: &Program,
    typed: &Types,
) -> std::collections::HashSet<(u32, u32, u32)> {
    let mut quiet = Sink::new();
    let enums = collect_enums(program, &mut quiet);
    let types = collect_types(program, &enums, &mut quiet);
    let payloads =
        collect_payloads(program, &enums, &types, &mut quiet);
    let tables = Tables {
        enums: &enums,
        types: &types,
        payloads: &payloads,
    };
    typed
        .iter()
        .filter(|(_, ty)| carries_owned(ty, &tables))
        .map(|(key, _)| *key)
        .collect()
}

pub fn owns_memory(program: &Program, ty: &Ty) -> bool {
    let mut quiet = Sink::new();
    let enums = collect_enums(program, &mut quiet);
    let types = collect_types(program, &enums, &mut quiet);
    let payloads =
        collect_payloads(program, &enums, &types, &mut quiet);
    let tables = Tables {
        enums: &enums,
        types: &types,
        payloads: &payloads,
    };
    carries_owned(ty, &tables)
}

pub fn owns_param(
    program: &Program,
    ty_expr: &TypeExpr,
) -> bool {
    let mut quiet = Sink::new();
    let enums = collect_enums(program, &mut quiet);
    let types = collect_types(program, &enums, &mut quiet);
    let Some(ty) = resolve_ty(ty_expr, &enums, &types) else {
        return false;
    };
    owns_memory(program, &ty)
}

pub fn signatures(
    program: &Program,
) -> Vec<(String, Vec<Ty>, Option<Ty>)> {
    declared(program)
        .into_iter()
        .filter(|(_, generics, _, _)| generics.is_empty())
        .map(|(name, _, params, result)| (name, params, result))
        .collect()
}

pub fn generic_signatures(
    program: &Program,
) -> Vec<(String, Vec<String>, Vec<Ty>, Option<Ty>)> {
    declared(program)
        .into_iter()
        .filter(|(_, generics, _, _)| !generics.is_empty())
        .collect()
}

pub fn substituted(ty: &Ty, bound: &HashMap<String, Ty>) -> Ty {
    Checker::substitute(ty, bound)
}

fn declared(
    program: &Program,
) -> Vec<(String, Vec<String>, Vec<Ty>, Option<Ty>)> {
    let mut quiet = Sink::new();
    let enums = collect_enums(program, &mut quiet);
    let types = collect_types(program, &enums, &mut quiet);
    let mut out = Vec::new();
    for f in &program.functions {
        let generics: Vec<String> = type_names(&f.generics);
        let scope = effect_scope(&f.generics, f.name_span);
        let ty_of = |name: &TypeExpr| {
            resolve_in(name, &enums, &types, &generics, &scope)
        };
        let params: Option<Vec<Ty>> =
            f.params.iter().map(|p| ty_of(&p.ty)).collect();
        let result = match &f.result {
            Some(name) => match ty_of(name) {
                Some(ty) => Some(ty),
                None => continue,
            },
            None => None,
        };
        let Some(params) = params else {
            continue;
        };
        out.push((f.name.clone(), generics, params, result));
    }
    out
}

#[cfg(test)]
mod primitive_tests {
    use super::tests::{errors, fails_with, ok};

    #[test]
    fn the_table_covers_the_fifteen_primitives() {
        let names = [
            "read_line",
            "utf8_byte_len",
            "utf8_byte_at",
            "utf8_char_at",
            "utf8_from_bytes",
            "ieee_div_f64",
            "ieee_sqrt_f64",
            "parse_f64",
            "stdin_byte",
            "stdin_char",
            "write_text",
            "ewrite_text",
            "resource_bytes",
            "pool_next_id",
            "stale_handle",
        ];
        for name in names {
            assert!(super::primitive(name).is_some(), "{name}");
        }
        assert_eq!(super::builtins().len(), 17);
    }

    #[test]
    fn a_flat_literal_is_a_static_view() {
        ok("takes(s as Ref<string>) as int { return s.len(); }
            main() { print(takes(\"abc\")); }");
    }

    #[test]
    fn a_flat_literal_fits_a_primitive() {
        ok("main() {
            n as int = utf8_byte_len(\"abc\");
            b as u8 = utf8_byte_at(\"abc\", 1).or(0);
            print(n); print(b);
        }");
    }

    #[test]
    fn a_variable_is_not_a_primitive_view() {
        fails_with(
            "main() { s as string = \"abc\";
             n as int = utf8_byte_len(s); print(n); }",
            "argument of type `string`, but `Ref<string>` is needed",
        );
    }

    #[test]
    fn a_variable_is_not_a_static_view() {
        fails_with(
            "takes(s as Ref<string>) as int { return s.len(); }
             main() { a as string = \"abc\"; print(takes(a)); }",
            "argument of type `string`, parameter `Ref<string>`",
        );
    }

    #[test]
    fn an_interpolation_is_not_a_static_view() {
        fails_with(
            "takes(s as Ref<string>) as int { return s.len(); }
             main() { n as int = 7; print(takes(\"n={n}\")); }",
            "argument of type `string`, parameter `Ref<string>`",
        );
    }

    #[test]
    fn utf8_reading_is_pure_and_takes_no_memory() {
        ok("len(text as Ref<string>) as int (pure, no_alloc)
            { return utf8_byte_len(text); } main() {}");
    }

    #[test]
    fn from_bytes_allocates_and_says_so() {
        assert_eq!(
            errors(
                "make(xs as List<u8>) as ~string (no_alloc)
                 { return utf8_from_bytes(xs); } main() {}"
            ),
            vec!["contract `no_alloc`: body allocates memory"]
        );
    }

    #[test]
    fn alloc_is_the_word_for_primitive_memory() {
        ok("make(xs as List<u8>) as ~string (alloc)
            { return utf8_from_bytes(xs); } main() {}");
        ok("get(limit as Resource) as ~(~string) (io, alloc)
            { return read_line(limit); } main() {}");
    }

    #[test]
    fn reading_a_line_touches_the_world() {
        fails_with(
            "get(limit as Resource) as ~(~string) (pure)
             { return read_line(limit); } main() {}",
            "contract `pure`: body touches the outside world",
        );
    }

    #[test]
    fn from_bytes_takes_the_list() {
        fails_with(
            "main() {
                 xs as List<u8> = [65];
                 s as string = utf8_from_bytes(xs).or(\"\");
                 print(xs.len());
             }",
            "value was moved; name still needed",
        );
    }
}

#[cfg(test)]
mod capability_tests {
    use super::tests::{errors, fails_with, ok};

    #[test]
    fn a_reference_to_a_substituted_function_is_refused() {
        fails_with(
            "inc(x as int) as int (pure) { x }
             peek<T>(x as T) {
                 view as Ref<T> = x.ref();
             }
             main() { f as (int) as int = inc; peek(f); }",
            "a reference to a function value is not allowed",
        );
    }

    #[test]
    fn a_reference_to_a_substituted_scalar_is_refused() {
        fails_with(
            "peek<T>(x as T) {
                 view as Ref<T> = x.ref();
             }
             main() { peek(1); }",
            "is copied by reading",
        );
    }

    #[test]
    fn a_mutable_reference_to_a_substituted_value_is_refused() {
        fails_with(
            "inc(x as int) as int (pure) { x }
             cur<T>(x as mut T) {
                 v as MutRef<T> = x.mut_ref();
             }
             main() {
                 f as (int) as int = inc;
                 cur(f);
             }",
            "a reference to a function value is not allowed",
        );
        fails_with(
            "cur<T>(x as mut T) {
                 v as MutRef<T> = x.mut_ref();
             }
             main() {
                 n as mut int = 1;
                 cur(n);
             }",
            "is copied by reading",
        );
    }

    #[test]
    fn a_mutable_pointer_to_a_substituted_function_is_refused() {
        fails_with(
            "ptr<T>(p as *mut T) {
             }
             main() {
                 f as () as int = () as int { 1 };
                 ptr(&mut f);
             }",
            "a pointer to a function value is not allowed",
        );
    }

    #[test]
    fn a_pointer_to_a_substituted_function_is_refused() {
        fails_with(
            "peek<T>(p as *T) {
             }
             main() {
                 f as () as int = () as int { 1 };
                 peek(&f);
             }",
            "a pointer to a function value is not allowed",
        );
        ok("peek<T>(p as *T) {
            }
            main() {
                n as int = 1;
                peek(&n);
            }");
    }

    #[test]
    fn an_element_reference_to_a_function_is_refused() {
        let said = errors(
            "inc(x as int) as int (pure) { x }
             main() {
                 f as (int) as int = inc;
                 xs as List<(int) as int> = [f];
                 view as Ref<List<(int) as int>> = xs.ref();
                 r as int = view.at(0).then { |g| g(1) }.or(0);
                 print(r);
             }",
        );
        assert!(
            said.iter()
                .any(|m| m.contains(
                    "a reference to a function value is not allowed"
                )),
            "{said:?}"
        );
    }

    #[test]
    fn an_effect_is_not_a_contract_word_on_a_type() {
        let said = errors(
            "main() {
                 f as (int) as int (alloc) = (x as int) as int { x };
                 print(f(1));
             }",
        );
        assert!(
            said.iter()
                .any(|m| m.contains("`alloc` is an effect, not a")) ,
            "{said:?}"
        );
        assert!(
            said.iter().all(|m| !m.contains("unknown type")),
            "{said:?}"
        );
        fails_with(
            "main() {
                 f as (int) as int (nonsense) = (x as int) as int { x
                 };
                 print(f(1));
             }",
            "unknown contract word `nonsense`",
        );
    }

    #[test]
    fn presence_check_over_list_of_functions_is_refused() {
        fails_with(
            "inc(x as int) as int (pure) { x + 1 }
             main() {
                 f as (int) as int = inc;
                 xs as List<(int) as int> = [f];
                 view as Ref<List<(int) as int>> = xs.ref();
                 r as bool = view.at(0).then { |_g| true }.or(false);
                 print(r);
             }",
            "a reference to a function value is not allowed",
        );
        fails_with(
            "inc(x as int) as int (pure) { x + 1 }
             has_first<T>(view as Ref<List<T>>) as bool {
                 return view.at(0).then { |_g| true }.or(false);
             }
             main() {
                 f as (int) as int = inc;
                 xs as List<(int) as int> = [f];
                 view as Ref<List<(int) as int>> = xs.ref();
                 print(has_first(view));
             }",
            "a reference to a function value is not allowed",
        );
    }

    #[test]
    fn optional_function_and_scalar_refs_agree_before_and_after_substitution() {
        fails_with(
            "main() {
                 k as int = 2;
                 f as ~(() as int) = capture(k) () as int { k };
                 r as Ref<~(() as int)> = f.ref();
                 print(r.then { |_v| true }.or(false));
             }",
            "a reference to a function value is not allowed",
        );
        fails_with(
            "peek<T>(x as ~T) as bool {
                 r as Ref<~T> = x.ref();
                 return r.then { |_v| true }.or(false);
             }
             main() {
                 k as int = 2;
                 f as ~(() as int) = capture(k) () as int { k };
                 print(peek(f));
             }",
            "a reference to a function value is not allowed",
        );
        fails_with(
            "peek<T>(x as ~T) as bool {
                 r as Ref<~T> = x.ref();
                 return r.then { |_v| true }.or(false);
             }
             main() {
                 n as ~int = 5;
                 print(peek(n));
             }",
            "is copied by reading",
        );
    }

    #[test]
    fn uncalled_nested_or_anonymous_fn_in_atomic_is_allowed() {
        ok("cell C {
                n as mut int;
                make() as State { State { n = 0 } }
                atomic keep(x as int) as int {
                    helper(cb as () as int) as int { cb() }
                    _unused as ((() as int) as int) =
                        (cb as () as int) as int { cb() };
                    return state.n + x;
                }
            }
            main() {}");
    }

    #[test]
    fn contract_words_in_field_default_and_const_are_checked() {
        fails_with(
            "struct S {
                 f as () as int = () as int {
                     g as (int) as int (alloc) = (x as int) as int { x
                     };
                     g(1)
                 };
             }
             main() {}",
            "`alloc` is an effect, not a",
        );
        fails_with(
            "struct S {
                 f as () as int = () as int {
                     g as (int) as int (nonsense) = (x as int) as int
                     { x };
                     g(1)
                 };
             }
             main() {}",
            "unknown contract word `nonsense`",
        );
        fails_with(
            "const N as int = (() as int (pure) {
                 g as (int) as int (alloc) = (x as int) as int (pure)
                 { x };
                 g(1)
             })();
             main() {}",
            "`alloc` is an effect, not a",
        );
    }

    #[test]
    fn specialization_from_test_and_nested_fn_param_ref_are_checked() {
        fails_with(
            "peek<T>(x as T) {
                 v as Ref<T> = x.ref();
             }
             test from_test {
                 f as () as int = () as int { 1 };
                 peek(f);
             }",
            "a reference to a function value is not allowed",
        );
        fails_with(
            "use_cb<T>(_x as T) {
                 _cb as (Ref<T>) as int = (_r as Ref<T>) as int { 1 };
             }
             main() {
                 f as () as int = () as int { 1 };
                 use_cb(f);
             }",
            "a reference to a function value is not allowed",
        );
        fails_with(
            "use_cb<T>(_x as T) {
                 _cb as (Ref<T>) as int = (_r as Ref<T>) as int { 1 };
             }
             main() { use_cb(1); }",
            "is copied by reading",
        );
    }

    #[test]
    fn closure_env_cost_matches_packed_slot_layout() {
        use crate::Size;
        let env_size = |src: &str| -> Size {
            let file = lang_diagnostics::SourceFile::new(0, "t.lang", src);
            let mut sink = lang_diagnostics::Sink::new();
            let tokens = lang_lexer::Lexer::new(&file, &mut sink).tokenize();
            let program = lang_parser::parse(tokens, &mut sink);
            crate::check(&program, &mut sink);
            assert!(!sink.has_errors(), "{:?}", sink.diagnostics());
            let spent = crate::cost::spending(&program);
            spent
                .into_iter()
                .find(|s| s.what == "closure")
                .expect("closure spend")
                .size
        };
        assert_eq!(
            env_size(
                "struct P { text as string; a as int; }
                 main() {
                     p as P = P { text = \"hi\", a = 1 };
                     f as () as int = capture(p) () as int { p.a };
                     print(f());
                 }"
            ),
            Size::Fixed(24)
        );
        assert_eq!(
            env_size(
                "struct P { text as string; a as int; }
                 main() {
                     p as ~P = P { text = \"hi\", a = 1 };
                     f as () as bool = capture(p) () as bool { true };
                     print(f());
                 }"
            ),
            Size::Fixed(25)
        );
        assert_eq!(
            env_size(
                "make<T>(x as T) as (() as int) {
                     return capture(x) () as int { 1 };
                 }
                 main() {
                     f as () as int = make(true);
                     print(f());
                 }"
            ),
            Size::Unknown
        );
    }
}
