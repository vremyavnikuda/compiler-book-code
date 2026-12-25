use std::collections::BTreeSet;

use lang_diagnostics::{Sink, SourceFile};
use lang_lexer::Lexer;
use lang_tree::{BindingId, Resolution};

use lang_graph::{
    Block, BlockId, End, Graph, Instr, Op, Part, Reach, Reg,
    ends_on_edge, last_needed, lower, reachable,
};

fn program(src: &str) -> lang_tree::Program {
    let file = SourceFile::new(0, "liveness", src);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = lang_parser::parse(tokens, &mut sink);
    assert!(sink.diagnostics().is_empty(), "{:?}", sink.diagnostics());
    program
}

fn answered(src: &str) -> (Graph, Reach) {
    let p = program(src);
    let resolution = Resolution::resolve(&p);
    let graph = lower(&p.functions[0], &resolution)
        .expect("перевод этой программы есть");
    let reach = reachable(&graph);
    (graph, reach)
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
    panic!("имени `{name}` в графе нет");
}

#[test]
fn a_name_written_and_read_in_one_block_crosses_no_boundary() {
    let (graph, reach) =
        answered("main() { a as int = 1; twice(a)~; }");
    assert!(reach.into[0].is_empty());
    assert!(reach.out[0].is_empty());
    let b1 = BTreeSet::from([BindingId(1)]);
    let dies = last_needed(&graph, &reach, &b1);
    assert_eq!(dies.len(), 1);
    let (block, at) = dies[0];
    assert_eq!(block, BlockId(0));
    assert!(matches!(
        graph.blocks[0].instrs[at],
        Instr::Set {
            op: Op::Load { ref name, .. },
            ..
        } if name == "a"
    ));
}

#[test]
fn a_loop_needs_more_than_one_round() {
    let (_, reach) = answered(
        "main() { a as mut int = 0;
                  while a < 3 { a = a + 1; }
                  twice(a)~; }",
    );
    assert!(reach.rounds > 1, "проходов {}", reach.rounds);
}

#[test]
fn a_name_needed_after_the_loop_stays_alive_through_it() {
    let (graph, reach) = answered(
        "main() { a as mut int = 0;
                  b as int = 7;
                  while a < 3 { a = a + 1; }
                  twice(b)~; }",
    );
    for no in 0..graph.blocks.len() - 1 {
        assert!(
            reach.out[no].contains(&BindingId(2)),
            "block {no}: {:?}",
            reach.out[no]
        );
    }
}

#[test]
fn a_name_read_on_one_branch_only_is_alive_before_the_branch() {
    let (_, reach) = answered(
        "main() { a as int = 1;
                  b as int = 2;
                  if a < b { twice(b)~; } }",
    );
    assert!(reach.out[0].contains(&BindingId(2)));
}

#[test]
fn what_is_written_and_never_read_is_needed_nowhere() {
    let (graph, reach) = answered("main() { a as int = 1; }");
    assert!(reach.into[0].is_empty());
    let b1 = BTreeSet::from([BindingId(1)]);
    let dies = last_needed(&graph, &reach, &b1);
    assert_eq!(dies, vec![(BlockId(0), 1)]);
}

#[test]
fn a_register_never_leaves_the_block_that_made_it() {
    let (graph, _) = answered(
        "main() { a as mut int = 0;
                  while a < 3 { a = a + 1; }
                  twice(a)~; }",
    );
    for (no, block) in graph.blocks.iter().enumerate() {
        let mut born = BTreeSet::new();
        for i in &block.instrs {
            if let Instr::Set { dest, .. } = i {
                born.insert(*dest);
            }
        }
        for r in read_places(block) {
            assert!(
                born.contains(&r),
                "блок {no} читает r{} чужое",
                r.0
            );
        }
    }
}

#[test]
fn the_bound_of_a_loop_ends_on_the_edge_out_of_it() {
    let (graph, reach) = answered(
        "count_to(bound as int) as int {
             i as mut int = 0;
             while i < bound { i = i + 1; }
             return i;
         }",
    );
    let b1 = BTreeSet::from([BindingId(1)]);
    assert!(last_needed(&graph, &reach, &b1).is_empty());
    let edges = ends_on_edge(&graph, &reach, BlockId(1));
    assert_eq!(edges.len(), 1);
    assert!(edges[0].1.contains(&BindingId(1)));
}

fn read_places(block: &Block) -> Vec<Reg> {
    let mut out = Vec::new();
    for i in &block.instrs {
        match i {
            Instr::Set { op, .. } => match op {
                Op::Const(_)
                | Op::Load { .. }
                | Op::BeforeRun { .. } => {}
                Op::Arena { cap, site } => {
                    out.push(*cap);
                    out.push(*site);
                }
                Op::Unary { value, .. }
                | Op::Present(value)
                | Op::Inside(value)
                | Op::Assert(value) => out.push(*value),
                Op::Binary { left, right, .. } => {
                    out.push(*left);
                    out.push(*right);
                }
                Op::Call { args, .. } => out.extend(args),
                Op::FnValue { captured, .. } => out.extend(captured),
                Op::CallValue { callee: base, args }
                | Op::MethodCall { base, args, .. } => {
                    out.push(*base);
                    out.extend(args);
                }
                Op::Index { base, at } => {
                    out.push(*base);
                    out.push(*at);
                }
                Op::List(items) => out.extend(items),
                Op::Join(pieces) => {
                    for p in pieces {
                        if let lang_graph::Piece::Value(r) = p {
                            out.push(*r);
                        }
                    }
                }
                Op::Field { base, .. } => out.push(*base),
                Op::Is { value, .. } => out.push(*value),
                Op::Create { args, .. } => {
                    out.extend(args.iter().copied())
                }
                Op::Message { base, args, .. } => {
                    out.push(*base);
                    out.extend(args.iter().copied());
                }
                Op::Drain { cell, .. } => out.push(*cell),
                Op::Within { at, list } => {
                    out.push(*at);
                    out.push(*list);
                }
                Op::Variant { fields, .. } => {
                    out.extend(fields.iter().map(|(_, r)| *r))
                }
                Op::Range { start, end } => {
                    out.push(*start);
                    out.extend(end.iter().copied());
                }
                Op::More { source, at } | Op::Next { source, at } => {
                    out.push(*source);
                    out.push(*at);
                }
                Op::Record { fields, .. } => {
                    out.extend(fields.iter().map(|(_, r)| *r))
                }
                Op::Replace { base, path, value }
                | Op::WriteThrough {
                    ptr: base,
                    path,
                    value,
                } => {
                    out.push(*base);
                    for p in path {
                        if let Part::Index(at) = p {
                            out.push(*at);
                        }
                    }
                    out.push(*value);
                }
            },
            Instr::Store { value, .. } => out.push(*value),
        }
    }
    match &block.end {
        End::Branch { cond, .. } => out.push(*cond),
        End::Return(Some(r)) => out.push(*r),
        End::Goto(_) | End::Return(None) | End::Stop => {}
    }
    out
}

#[test]
fn a_name_needed_after_the_outer_loop_lives_through_the_inner_one() {
    let (graph, reach) = answered(
        "main() {
             keep as int = 7;
             i as mut int = 0;
             while i < 2 {
                 j as mut int = 0;
                 while j < 2 { j = j + 1; }
                 i = i + 1;
             }
             print(\"{keep}\");
         }",
    );
    let keep = named(&graph, "keep");
    for (no, block) in graph.blocks.iter().enumerate() {
        let inner = block.instrs.iter().any(
            |i| matches!(i, Instr::Store { name, .. } if name == "j"),
        );
        if inner {
            assert!(
                reach.into[no].contains(&keep),
                "во вложенном цикле имя обязано быть живым"
            );
        }
    }
    assert!(reach.rounds > 1, "двум циклам одного прохода не хватит");
}

#[test]
fn a_name_read_after_the_loop_stays_alive_on_the_break_path() {
    let (graph, reach) = answered(
        "main() {
             mark as int = 3;
             i as mut int = 0;
             while i < 10 {
                 if i == 2 { break; }
                 i = i + 1;
             }
             print(\"{mark}\");
         }",
    );
    let mark = BTreeSet::from([named(&graph, "mark")]);
    let ends = lang_graph::last_needed(&graph, &reach, &mark);
    assert_eq!(ends.len(), 1, "кончается в одном месте: {ends:?}");
    let (at, _) = ends[0];
    assert!(
        graph.after(at).is_empty(),
        "кончается имя после цикла, а не внутри"
    );
}

#[test]
fn the_fixed_point_equations_hold_for_every_block() {
    let (graph, reach) = answered(
        "main() {
             a as int = 1;
             b as mut int = 2;
             while b < a {
                 c as int = b;
                 b = b + c;
             }
             print(\"{a} {b}\");
         }",
    );
    for (no, block) in graph.blocks.iter().enumerate() {
        let mut after: BTreeSet<BindingId> = BTreeSet::new();
        for to in graph.after(BlockId(no as u32)) {
            after.extend(reach.into[to.0 as usize].iter().cloned());
        }
        assert_eq!(after, reach.out[no], "OUT блока {no}");

        let mut uses: BTreeSet<BindingId> = BTreeSet::new();
        let mut defs: BTreeSet<BindingId> = BTreeSet::new();
        for i in &block.instrs {
            match i {
                Instr::Set {
                    op: Op::Load { binding, .. },
                    ..
                } => {
                    if !defs.contains(binding) {
                        uses.insert(*binding);
                    }
                }
                Instr::Store { binding, .. } => {
                    defs.insert(*binding);
                }
                _ => {}
            }
        }
        let mut before = uses.clone();
        before.extend(
            reach.out[no]
                .iter()
                .filter(|x| !defs.contains(*x))
                .cloned(),
        );
        assert_eq!(before, reach.into[no], "IN блока {no}");
    }
}

#[test]
fn a_name_ends_where_the_register_still_carries_the_value() {
    let (graph, reach) = answered(
        "give() as int {
             value as int = 7;
             return value;
         }
         main() { print(\"{give()}\"); }",
    );
    let value = named(&graph, "value");
    let val_set = BTreeSet::from([value]);
    let ends = lang_graph::last_needed(&graph, &reach, &val_set);
    assert_eq!(ends.len(), 1, "одно место: {ends:?}");
    let (BlockId(no), at) = ends[0];
    let block = &graph.blocks[no as usize];
    let Instr::Set {
        dest,
        op: Op::Load { binding, .. },
        ..
    } = &block.instrs[at]
    else {
        panic!("кончается имя на своём чтении");
    };
    assert_eq!(*binding, value);
    let lang_graph::End::Return(Some(r)) = &block.end else {
        panic!("функция возвращает значение");
    };
    assert_eq!(r, dest, "значение уезжает тем же регистром");
}
