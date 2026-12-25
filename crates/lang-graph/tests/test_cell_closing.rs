use std::collections::{BTreeSet, HashMap};

use lang_diagnostics::{Sink, SourceFile};
use lang_lexer::Lexer;
use lang_tree::{BinOp, BindingId, Resolution};

use lang_graph::{
    BlockId, End, Graph, Instr, Op, Reg, Where, freeing, freeing_all,
    print_graph, reachable,
};

const NONE: BTreeSet<BindingId> = BTreeSet::new();

fn graph_of(src: &str, func_name: &str) -> Graph {
    let file = SourceFile::new(0, "cells", src);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = lang_parser::parse(tokens, &mut sink);
    assert!(sink.diagnostics().is_empty(), "{:?}", sink.diagnostics());
    let resolution = Resolution::resolve(&program);
    let f = program
        .functions
        .iter()
        .find(|f| f.name == func_name)
        .expect("функция должна быть");
    lang_graph::lower(f, &resolution).expect("граф должен строиться")
}

fn named(graph: &Graph, name: &str) -> BindingId {
    for block in &graph.blocks {
        for i in &block.instrs {
            if let Instr::Store {
                binding, name: n, ..
            } = i
            {
                if n == name {
                    return *binding;
                }
            }
        }
    }
    panic!("имени `{name}` в графе нет:\n{}", print_graph(graph));
}

fn drained_names_in_block(graph: &Graph, blk: BlockId) -> Vec<String> {
    let block = &graph.blocks[blk.0 as usize];
    let mut out = Vec::new();
    for instr in &block.instrs {
        if let Instr::Set {
            op: Op::Drain { cell: reg, .. },
            ..
        } = instr
        {
            for prev in &block.instrs {
                if let Instr::Set {
                    dest,
                    op: Op::Load { name, .. },
                    ..
                } = prev
                {
                    if dest == reg {
                        out.push(name.clone());
                    }
                }
            }
        }
    }
    out
}

#[test]
fn c1_o1_unused_cell_closes_at_block_boundary_not_last_use() {
    let g = graph_of(
        "cell C {
             make() as State { State { } }
         }
         main() {
             c as Cell<C> = create C();
             print(\"work\");
         }",
        "main",
    );
    let b0 = &g.blocks[0].instrs;
    let print_idx = b0
        .iter()
        .position(|i| {
            matches!(
                i,
                Instr::Set {
                    op: Op::Call { callee, .. },
                    ..
                } if callee == "print"
            )
        })
        .expect("print в блоке 0");
    let drain_idx = b0
        .iter()
        .position(|i| matches!(i, Instr::Set { op: Op::Drain { .. }, .. }))
        .expect("drain в блоке 0");
    assert!(drain_idx > print_idx, "{}", print_graph(&g));

    let c = named(&g, "c");
    let reach = reachable(&g);
    let freed = freeing(&g, &reach, c, &NONE, &BTreeSet::new());
    assert_eq!(freed.len(), 1, "{freed:?}");
    assert_eq!(freed[0].at, Where::After(BlockId(0), drain_idx));
}

#[test]
fn b2_lifo_order_at_block_exit() {
    let g = graph_of(
        "cell Peer {
             other as mut ~Addr<Peer>;
             make() as State { State { other~ } }
             meet(p as Addr<Peer>) mut { state.other = p; }
             ping() as int { return 1; }
         }
         main() {
             a as Cell<Peer> = create Peer();
             b as Cell<Peer> = create Peer();
             a.post().meet(&b);
             b.post().meet(&a);
             print(a.ask().ping());
         }",
        "main",
    );
    assert_eq!(
        drained_names_in_block(&g, BlockId(0)),
        vec!["b", "a"],
        "{}",
        print_graph(&g)
    );
    let a = named(&g, "a");
    let b = named(&g, "b");
    let reach = reachable(&g);
    let freed =
        freeing_all(&g, &reach, &[a, b], &NONE, &BTreeSet::new());
    let at_a = freed.iter().find(|f| f.binding == a).unwrap().at;
    let at_b = freed.iter().find(|f| f.binding == b).unwrap().at;
    let (Where::After(BlockId(0), ia), Where::After(BlockId(0), ib)) =
        (at_a, at_b)
    else {
        panic!("ожидались точки в блоке 0: {freed:?}");
    };
    assert!(ib < ia, "b должен закрыться раньше a: {freed:?}");
}

#[test]
fn c4_move_within_block_closes_only_final_owner() {
    let g = graph_of(
        "cell C { make() as State { State { } } }
         main() {
             first as Cell<C> = create C();
             a as Addr<C> = &first;
             owner as Cell<C> = first;
             print(\"work\");
         }",
        "main",
    );
    assert_eq!(
        drained_names_in_block(&g, BlockId(0)),
        vec!["owner"],
        "{}",
        print_graph(&g)
    );
}

#[test]
fn c12_o2_return_evaluates_value_before_closing_cells() {
    let g = graph_of(
        "cell Account {
             money as mut int = 10;
             make() as State { State { money = 10 } }
             balance() as int { return state.money; }
         }
         read_bal() as int {
             first as Cell<Account> = create Account();
             acc as Cell<Account> = create Account();
             return acc.ask().balance();
         }",
        "read_bal",
    );
    let b0 = &g.blocks[0];
    let ask_idx = b0
        .instrs
        .iter()
        .position(|i| {
            matches!(i, Instr::Set { op: Op::Message { .. }, .. })
        })
        .expect("ask в блоке 0");
    let drain_idxs: Vec<usize> = b0
        .instrs
        .iter()
        .enumerate()
        .filter_map(|(idx, i)| {
            matches!(i, Instr::Set { op: Op::Drain { .. }, .. })
                .then_some(idx)
        })
        .collect();
    assert_eq!(drain_idxs.len(), 2, "{}", print_graph(&g));
    assert!(ask_idx < drain_idxs[0], "{}", print_graph(&g));
    assert_eq!(
        drained_names_in_block(&g, BlockId(0)),
        vec!["acc", "first"]
    );
    assert!(matches!(b0.end, End::Return(Some(_))));
}

#[test]
fn c12_break_and_continue_close_only_loop_cells() {
    let g = graph_of(
        "cell C { make() as State { State { } } }
         run(n as int) {
             outer as Cell<C> = create C();
             i as mut int = 0;
             while i < n {
                 inner as Cell<C> = create C();
                 i += 1;
                 if i == 1 { continue; }
                 if i == 2 { break; }
             }
         }",
        "run",
    );
    let mut saw_inner_before_goto = 0usize;
    let mut saw_outer = 0usize;
    for no in 0..g.blocks.len() {
        let names = drained_names_in_block(&g, BlockId(no as u32));
        if names.contains(&"outer".to_string()) {
            saw_outer += 1;
            assert_eq!(g.blocks[no].end, End::Stop, "{}", print_graph(&g));
        }
        if names == vec!["inner"]
            && matches!(g.blocks[no].end, End::Goto(_))
        {
            saw_inner_before_goto += 1;
        }
    }
    assert_eq!(saw_outer, 1, "{}", print_graph(&g));
    assert_eq!(saw_inner_before_goto, 3, "{}", print_graph(&g));
}

#[test]
fn c2_c12_or_return_does_not_close_uncreated_cell() {
    let g = graph_of(
        "cell Account {
             make() as ~State { State { } }
             balance() as int { return 1; }
         }
         open() as ~int {
             first as Cell<Account> = (create Account()).or_return();
             acc as Cell<Account> = (create Account()).or_return();
             return acc.ask().balance();
         }",
        "open",
    );
    let mut exit_drains: Vec<Vec<String>> = g
        .blocks
        .iter()
        .enumerate()
        .filter(|(_, b)| matches!(b.end, End::Return(_)))
        .map(|(no, _)| drained_names_in_block(&g, BlockId(no as u32)))
        .collect();
    exit_drains.sort();
    assert_eq!(
        exit_drains,
        vec![
            Vec::<String>::new(),
            vec!["acc".to_string(), "first".to_string()],
            vec!["first".to_string()],
        ],
        "{}",
        print_graph(&g)
    );
}

#[test]
fn c14_conditional_branch_closes_only_where_created() {
    let g = graph_of(
        "cell C { make() as State { State { } } }
         pick(flag as bool) {
             if flag {
                 inner as Cell<C> = create C();
             }
             print(\"done\");
         }",
        "pick",
    );
    let drain_blocks: Vec<Vec<String>> = (0..g.blocks.len())
        .map(|no| drained_names_in_block(&g, BlockId(no as u32)))
        .filter(|names| !names.is_empty())
        .collect();
    assert_eq!(drain_blocks, vec![vec!["inner"]], "{}", print_graph(&g));
}

#[test]
fn b1_unnamed_temporary_create_gets_drained() {
    let g = graph_of(
        "cell C {
             make() as State { State { } }
             tick() { }
         }
         work() {
             (create C()).post().tick();
         }",
        "work",
    );
    let drain_blocks: Vec<Vec<String>> = (0..g.blocks.len())
        .map(|no| drained_names_in_block(&g, BlockId(no as u32)))
        .filter(|names| !names.is_empty())
        .collect();
    assert_eq!(drain_blocks, vec![vec!["$cell"]], "{}", print_graph(&g));
}

#[test]
fn m1_nested_drain_before_return_does_not_double_drain() {
    let g = graph_of(
        "cell C { make() as State { State { } } }
         work(ok as bool) {
             c as Cell<C> = create C();
             if ok {
                 c.drain();
                 return;
             }
             print(\"rest\");
         }",
        "work",
    );
    let exit_drains: Vec<usize> = g
        .blocks
        .iter()
        .enumerate()
        .filter(|(_, b)| {
            !matches!(b.end, End::Goto(_) | End::Branch { .. })
        })
        .map(|(no, _)| drained_names_in_block(&g, BlockId(no as u32)).len())
        .collect();
    assert_eq!(exit_drains, vec![1, 1], "{}", print_graph(&g));
}

#[test]
fn m4_branch_snapshots_keep_outer_optional_cell_in_else() {
    let g = graph_of(
        "cell C {
             make() as ~State { State { } }
             val() as int { return 1; }
         }
         work(ok as bool) as ~int {
             r as ~Cell<C> = create C();
             if ok {
                 c as Cell<C> = r.or_return();
                 return c.ask().val();
             }
             return 0;
         }",
        "work",
    );
    let drain_ops: usize = g
        .blocks
        .iter()
        .flat_map(|b| &b.instrs)
        .filter(|i| matches!(i, Instr::Set { op: Op::Drain { .. }, .. }))
        .count();
    assert_eq!(drain_ops, 3, "{}", print_graph(&g));
}

fn defining_op(graph: &Graph, reg: Reg) -> Option<&Op> {
    for block in &graph.blocks {
        for i in &block.instrs {
            if let Instr::Set { dest, op, .. } = i {
                if *dest == reg {
                    return Some(op);
                }
            }
        }
    }
    None
}

fn drains_here(graph: &Graph, instr: &Instr, binding: BindingId) -> bool {
    match instr {
        Instr::Set {
            op: Op::Drain { cell: reg, .. },
            ..
        } => matches!(
            defining_op(graph, *reg),
            Some(Op::Load { binding: to, .. }) if *to == binding
        ),
        _ => false,
    }
}

fn drains_in(graph: &Graph, at: BlockId, binding: BindingId) -> usize {
    graph.blocks[at.0 as usize]
        .instrs
        .iter()
        .filter(|i| drains_here(graph, i, binding))
        .count()
}

#[derive(Clone, Default)]
struct Known {
    regs: HashMap<u32, i64>,
    names: HashMap<u32, i64>,
}

impl Known {
    fn value(&self, op: &Op) -> Option<i64> {
        match op {
            Op::Const(text) => text.parse().ok(),
            Op::Load { binding, .. } => {
                self.names.get(&binding.0).copied()
            }
            Op::Binary { op, left, right } => {
                let a = self.regs.get(&left.0)?;
                let b = self.regs.get(&right.0)?;
                match op {
                    BinOp::Eq => Some(i64::from(a == b)),
                    BinOp::Ne => Some(i64::from(a != b)),
                    _ => None,
                }
            }
            _ => None,
        }
    }

    fn step(&mut self, instr: &Instr) {
        match instr {
            Instr::Set { dest, op, .. } => match self.value(op) {
                Some(v) => {
                    self.regs.insert(dest.0, v);
                }
                None => {
                    self.regs.remove(&dest.0);
                }
            },
            Instr::Store { binding, value, .. } => {
                let v = self.regs.get(&value.0).copied();
                match v {
                    Some(v) => {
                        self.names.insert(binding.0, v);
                    }
                    None => {
                        self.names.remove(&binding.0);
                    }
                }
            }
        }
    }
}

fn drains_per_path(graph: &Graph, binding: BindingId) -> Vec<usize> {
    fn walk(
        graph: &Graph,
        at: BlockId,
        binding: BindingId,
        known: &Known,
        got: usize,
        depth: usize,
        out: &mut Vec<usize>,
    ) {
        if depth > 64 {
            return;
        }
        let block = &graph.blocks[at.0 as usize];
        let mut known = known.clone();
        let mut got = got;
        for instr in &block.instrs {
            if drains_here(graph, instr, binding) {
                got += 1;
            }
            known.step(instr);
        }
        match &block.end {
            End::Return(_) | End::Stop => out.push(got),
            End::Goto(to) => {
                walk(graph, *to, binding, &known, got, depth + 1, out)
            }
            End::Branch { cond, then, other } => {
                match known.regs.get(&cond.0).copied() {
                    Some(0) => walk(
                        graph,
                        *other,
                        binding,
                        &known,
                        got,
                        depth + 1,
                        out,
                    ),
                    Some(_) => walk(
                        graph,
                        *then,
                        binding,
                        &known,
                        got,
                        depth + 1,
                        out,
                    ),
                    None => {
                        walk(
                            graph,
                            *then,
                            binding,
                            &known,
                            got,
                            depth + 1,
                            out,
                        );
                        walk(
                            graph,
                            *other,
                            binding,
                            &known,
                            got,
                            depth + 1,
                            out,
                        );
                    }
                }
            }
        }
    }
    let mut out = Vec::new();
    walk(graph, BlockId(0), binding, &Known::default(), 0, 0, &mut out);
    out
}

fn drains_total(graph: &Graph, binding: BindingId) -> usize {
    (0..graph.blocks.len())
        .map(|no| drains_in(graph, BlockId(no as u32), binding))
        .sum()
}

fn assert_one_drain_per_path(graph: &Graph, binding: BindingId) {
    let paths = drains_per_path(graph, binding);
    assert!(!paths.is_empty(), "{}", print_graph(graph));
    assert!(
        paths.iter().all(|&n| n == 1),
        "пути закрывают ячейку по-разному: {paths:?}\n{}",
        print_graph(graph)
    );
}

#[test]
fn b2_conditional_drain_guards_outer_close() {
    let g = graph_of(
        "cell C { make() as State { State { } } }
         work(ok as bool) {
             c as Cell<C> = create C();
             if ok {
                 c.drain();
             }
             print(\"rest\");
         }",
        "work",
    );
    let c = named(&g, "c");
    assert_one_drain_per_path(&g, c);
    assert_eq!(drains_total(&g, c), 2, "{}", print_graph(&g));
}

#[test]
fn b2_drain_in_all_branches_leaves_no_outer_drain() {
    let g = graph_of(
        "cell C { make() as State { State { } } }
         work(ok as bool) {
             c as Cell<C> = create C();
             if ok {
                 c.drain();
             } else {
                 c.drain();
             }
             print(\"rest\");
         }",
        "work",
    );
    let c = named(&g, "c");
    assert_one_drain_per_path(&g, c);
    assert_eq!(drains_total(&g, c), 2, "{}", print_graph(&g));
}

#[test]
fn b2_match_three_arms_partial_drain() {
    let g = graph_of(
        "cell C { make() as State { State { } } }
         work(k as int) {
             c as Cell<C> = create C();
             n as int = match k {
                 1 => { c.drain(); 1 },
                 2 => { print(\"2\"); 2 },
                 _ => { print(\"other\"); 0 },
             };
             print(\"{n}\");
         }",
        "work",
    );
    let c = named(&g, "c");
    assert_one_drain_per_path(&g, c);
    assert_eq!(drains_total(&g, c), 2, "{}", print_graph(&g));
}

#[test]
fn b2_nested_conditional_drain_closes_once() {
    let g = graph_of(
        "cell C { make() as State { State { } } }
         work(a as bool, b as bool) {
             c as Cell<C> = create C();
             if a {
                 if b {
                     c.drain();
                 }
             }
             print(\"rest\");
         }",
        "work",
    );
    let c = named(&g, "c");
    assert_one_drain_per_path(&g, c);
    assert_eq!(drains_total(&g, c), 2, "{}", print_graph(&g));
}

#[test]
fn b2_early_return_after_conditional_drain_closes_once() {
    let g = graph_of(
        "cell C { make() as State { State { } } }
         work(ok as bool) as int {
             c as Cell<C> = create C();
             if ok {
                 c.drain();
             }
             return 1;
         }",
        "work",
    );
    let c = named(&g, "c");
    assert_one_drain_per_path(&g, c);
    assert_eq!(drains_total(&g, c), 2, "{}", print_graph(&g));
}

#[test]
fn b2_loop_conditional_drain_arms_flag_once() {
    let g = graph_of(
        "cell C { make() as State { State { } } }
         work(n as int) {
             c as Cell<C> = create C();
             i as mut int = 0;
             while i < n {
                 if i == 1 {
                     c.drain();
                 }
                 i += 1;
             }
             print(\"after\");
         }",
        "work",
    );
    let c = named(&g, "c");
    let decl = g
        .blocks
        .iter()
        .position(|b| {
            b.instrs.iter().any(|i| {
                matches!(i, Instr::Store { binding, .. } if *binding == c)
            })
        })
        .expect("ячейка заводится в блоке");
    let armed: Vec<usize> = g
        .blocks
        .iter()
        .enumerate()
        .filter(|(_, b)| {
            b.instrs.iter().any(|i| {
                matches!(
                    i,
                    Instr::Store { name, value, .. }
                        if name == "alive"
                            && matches!(
                                defining_op(&g, *value),
                                Some(Op::Const(text)) if text == "1"
                            )
                )
            })
        })
        .map(|(no, _)| no)
        .collect();
    assert_eq!(armed, vec![decl], "{}", print_graph(&g));
    assert_eq!(drains_total(&g, c), 2, "{}", print_graph(&g));
}

#[test]
fn o1_all_branches_return_no_dead_drain_in_join() {
    let g = graph_of(
        "cell C { make() as State { State { } } }
         work(ok as bool) {
             c as Cell<C> = create C();
             if ok {
                 return;
             } else {
                 return;
             }
         }",
        "work",
    );
    let c = named(&g, "c");
    assert_eq!(
        drains_total(&g, c),
        2,
        "в недостижимом join-блоке лишнее закрытие\n{}",
        print_graph(&g)
    );
    assert_one_drain_per_path(&g, c);
}
