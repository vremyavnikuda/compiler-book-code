use lang_diagnostics::{Sink, SourceFile};
use lang_lexer::Lexer;
use lang_tree::{BindingId, Resolution};

use lang_graph::{
    BlockId, Graph, Instr, Op, Where, freeing, reachable,
};

const NONE: std::collections::BTreeSet<BindingId> =
    std::collections::BTreeSet::new();

fn graph_of(src: &str) -> Graph {
    graph_and_first_param(src).0
}

fn graph_and_first_param(src: &str) -> (Graph, Option<BindingId>) {
    let file = SourceFile::new(0, "freeing", src);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = lang_parser::parse(tokens, &mut sink);
    assert!(sink.diagnostics().is_empty(), "{:?}", sink.diagnostics());
    let resolution = Resolution::resolve(&program);
    let f = &program.functions[0];
    let param = f
        .params
        .first()
        .and_then(|p| resolution.declared_at(p.name_span, &p.name));
    let graph = lang_graph::lower(f, &resolution)
        .expect("перевод этой программы есть");
    (graph, param)
}

fn named(graph: &Graph, name: &str) -> BindingId {
    for block in &graph.blocks {
        for i in &block.instrs {
            let found = match i {
                Instr::Store {
                    binding, name: n, ..
                } if n == name => Some(*binding),
                Instr::Set {
                    op: Op::Load { binding, name: n },
                    ..
                } if n == name => Some(*binding),
                _ => None,
            };
            if let Some(id) = found {
                return id;
            }
        }
    }
    panic!("имени `{name}` в графе нет");
}

fn places(src: &str, name: &str) -> (Graph, Vec<Where>) {
    let graph = graph_of(src);
    let reach = reachable(&graph);
    let id = named(&graph, name);
    let empty = std::collections::BTreeSet::new();
    let out = freeing(&graph, &reach, id, &NONE, &empty)
        .into_iter()
        .map(|f| f.at)
        .collect();
    (graph, out)
}

#[test]
fn a_name_is_freed_after_its_value_is_used() {
    let (graph, out) = places(
        "main() {
             row as int = 7;
             twice(row)~;
             print(\"готово\");
         }",
        "row",
    );
    assert_eq!(out.len(), 1, "{out:?}");
    let Where::After(BlockId(no), at) = out[0] else {
        panic!("место внутри блока: {out:?}");
    };
    let i = &graph.blocks[no as usize].instrs[at];
    assert!(
        matches!(
            i,
            Instr::Set {
                op: Op::Call { callee, .. },
                ..
            } if callee == "twice"
        ),
        "{i:?}"
    );
}

#[test]
fn a_name_read_into_a_call_lives_through_the_call() {
    let (graph, out) = places(
        "main() {
             a as int = 1;
             take(a)~;
             print(\"готово\");
         }",
        "a",
    );
    assert_eq!(out.len(), 1, "{out:?}");
    let Where::After(BlockId(no), at) = out[0] else {
        panic!("место внутри блока: {out:?}");
    };
    let i = &graph.blocks[no as usize].instrs[at];
    assert!(
        matches!(
            i,
            Instr::Set {
                op: Op::Call { callee, .. },
                ..
            } if callee == "take"
        ),
        "{i:?}"
    );
}

#[test]
fn a_given_read_is_not_a_freeing_place() {
    let graph = graph_of(
        "main() {
             a as int = 1;
             a~;
         }",
    );
    let reach = reachable(&graph);
    let id = named(&graph, "a");
    let given = std::collections::BTreeSet::from([(BlockId(0), 2)]);
    let out = freeing(&graph, &reach, id, &NONE, &given);
    assert!(out.is_empty(), "{out:?}");
}

#[test]
fn a_reference_keeps_its_place_alive() {
    let (graph, out) = places(
        "main() {
             a as mut int = 1;
             v as Ref<int> = a.ref();
             f(v)~;
             print(\"готово\");
         }",
        "a",
    );
    assert_eq!(out.len(), 1, "{out:?}");
    let Where::After(BlockId(no), at) = out[0] else {
        panic!("место внутри блока: {out:?}");
    };
    let i = &graph.blocks[no as usize].instrs[at];
    assert!(
        matches!(
            i,
            Instr::Set {
                op: Op::Call { callee, .. },
                ..
            } if callee == "f"
        ),
        "{i:?}"
    );
}

#[test]
fn an_unread_parameter_is_freed_on_entry() {
    let (graph, param) = graph_and_first_param(
        "ignore(_xs as List<int>) {
             print(\"готово\");
         }",
    );
    let id = param.expect("parked разрешён");
    let reach = reachable(&graph);
    let empty = std::collections::BTreeSet::new();
    let out: Vec<Where> = freeing(&graph, &reach, id, &NONE, &empty)
        .into_iter()
        .map(|f| f.at)
        .collect();
    assert_eq!(out, vec![Where::Entry]);
}

#[test]
fn an_overwritten_value_is_freed_before_the_write() {
    let (graph, out) = places(
        "main() {
             a as mut List<int> = [1];
             print(\"{a.len()}\");
             a = [2];
             print(\"{a.len()}\");
         }",
        "a",
    );
    assert_eq!(out.len(), 2, "{out:?}");
    let block = &graph.blocks[0].instrs;
    let writes: Vec<usize> = block
        .iter()
        .enumerate()
        .filter(|(_, i)| matches!(i, Instr::Store { .. }))
        .map(|(at, _)| at)
        .collect();
    let Where::After(BlockId(0), first) = out[0] else {
        panic!("место внутри блока: {out:?}");
    };
    assert!(writes[0] < first && first < writes[1], "{out:?}");
    assert!(
        matches!(
            &block[first],
            Instr::Set {
                op: Op::MethodCall { name, .. },
                ..
            } if name == "len"
        ),
        "{:?}",
        block[first]
    );
    let Where::After(BlockId(0), second) = out[1] else {
        panic!("место внутри блока: {out:?}");
    };
    assert!(second > writes[1], "{out:?}");
}

#[test]
fn a_value_given_before_the_write_is_not_freed_again() {
    let graph = graph_of(
        "main() {
             a as mut List<int> = [1];
             b as List<int> = a;
             a = [2];
             print(\"{a.len()}\");
             print(\"{b.len()}\");
         }",
    );
    let reach = reachable(&graph);
    let a = named(&graph, "a");
    let given: std::collections::BTreeSet<(BlockId, usize)> = graph
        .blocks[0]
        .instrs
        .iter()
        .enumerate()
        .filter(|(_, i)| {
            matches!(i, Instr::Set { op: Op::Load { binding, .. }, .. }
                if *binding == a)
        })
        .map(|(at, _)| (BlockId(0), at))
        .take(1)
        .collect();
    let out = freeing(&graph, &reach, a, &NONE, &given);
    assert_eq!(out.len(), 1, "{out:?}");
}

#[test]
fn a_name_born_in_a_loop_is_freed_inside_it() {
    let (graph, out) = places(
        "main() {
             i as mut int = 0;
             while i < 3 {
                 row as int = i;
                 twice(row)~;
                 i = i + 1;
             }
             print(\"готово\");
         }",
        "row",
    );
    assert_eq!(out.len(), 1, "{out:?}");
    let Where::After(block, _) = out[0] else {
        panic!("место внутри блока: {out:?}");
    };
    assert!(
        graph.after(block).iter().any(|to| to.0 <= block.0),
        "освобождение в теле цикла, а не после него"
    );
}

#[test]
fn a_name_needed_on_one_path_only_is_freed_on_the_other_edge() {
    let (_, out) = places(
        "main() {
             bound as int = 3;
             i as mut int = 0;
             while i < bound { i = i + 1; }
             print(\"готово\");
         }",
        "bound",
    );
    assert_eq!(out.len(), 1, "{out:?}");
    assert!(
        matches!(out[0], Where::OnEdge(_, _)),
        "ожидалось ребро: {out:?}"
    );
}

#[test]
fn a_name_the_two_branches_end_differently_is_freed_in_both() {
    let (_, out) = places(
        "pick(flag as bool, left as int) as int {
             if flag { return left; }
             return 0;
         }
         main() { print(\"{pick(true, 1)}\"); }",
        "left",
    );
    assert_eq!(out.len(), 2, "{out:?}");
    assert!(out.iter().any(|w| matches!(w, Where::After(_, _))));
    assert!(out.iter().any(|w| matches!(w, Where::OnEdge(_, _))));
}

#[test]
fn a_name_never_read_is_freed_where_it_was_written() {
    let (graph, out) = places(
        "main() {
             spare as int = 1;
             print(\"готово\");
         }",
        "spare",
    );
    assert_eq!(out.len(), 1, "{out:?}");
    let Where::After(BlockId(no), at) = out[0] else {
        panic!("место внутри блока: {out:?}");
    };
    let i = &graph.blocks[no as usize].instrs[at];
    assert!(
        matches!(i, Instr::Store { name, .. } if name == "spare"),
        "{i:?}"
    );
}
#[test]
fn a_returned_name_is_not_freed_here() {
    let graph = graph_of(
        "give() as List<int> {
             xs as List<int> = [1, 2];
             return xs;
         }",
    );
    let xs = named(&graph, "xs");
    let reach = reachable(&graph);
    let empty = std::collections::BTreeSet::new();
    assert!(!freeing(&graph, &reach, xs, &NONE, &empty).is_empty());
    assert_eq!(
        lang_graph::freeing_all(&graph, &reach, &[xs], &NONE, &empty),
        Vec::new()
    );
    assert_eq!(lang_graph::returned_reads(&graph).len(), 1);
}

#[test]
fn a_value_overwritten_before_return_is_freed() {
    let graph = graph_of(
        "give() as List<int> {
             xs as mut List<int> = [1];
             xs = [2];
             return xs;
         }",
    );
    let xs = named(&graph, "xs");
    let reach = reachable(&graph);
    let empty = std::collections::BTreeSet::new();
    let freed =
        lang_graph::freeing_all(&graph, &reach, &[xs], &NONE, &empty);
    assert_eq!(freed.len(), 1);
}

#[test]
fn a_name_that_stays_is_still_freed() {
    let graph = graph_of(
        "hold() {
             xs as List<int> = [1, 2];
             xs~;
         }",
    );
    let xs = named(&graph, "xs");
    let reach = reachable(&graph);
    let empty = std::collections::BTreeSet::new();
    assert!(lang_graph::returned_reads(&graph).is_empty());
    assert!(
        !lang_graph::freeing_all(&graph, &reach, &[xs], &NONE, &empty)
            .is_empty()
    );
}

#[test]
fn a_nested_then_placeholder_does_not_hide_owner_skip_edge() {
    let graph = graph_of(
        "main() {
             result as ~List<u8> = give();
             result.then { |data|
                 first as ~u8 = data.at(0);
                 sub as ~int = first.then { |a| data.len() + a };
             };
         }",
    );
    let reach = reachable(&graph);
    let result = named(&graph, "result");
    let data = named(&graph, "data");
    let first = named(&graph, "first");
    let mut looking = std::collections::BTreeSet::from([data]);
    for block in &graph.blocks {
        for instr in &block.instrs {
            if let Instr::Store { binding, name, .. } = instr {
                if name == "branch" && graph.is_minted(*binding) {
                    looking.insert(*binding);
                }
            }
        }
    }
    let empty = std::collections::BTreeSet::new();
    let freed = lang_graph::freeing_all(
        &graph, &reach, &[result], &looking, &empty,
    );
    let (from, skip) = graph
        .blocks
        .iter()
        .enumerate()
        .find_map(|(no, block)| {
            let lang_graph::End::Branch { other, .. } = block.end
            else {
                return None;
            };
            let reads_first = block.instrs.iter().any(|i| {
                matches!(
                    i,
                    Instr::Set {
                        op: Op::Load { binding, .. },
                        ..
                    } if *binding == first
                )
            });
            reads_first.then_some((BlockId(no as u32), other))
        })
        .expect("развилка first.then в графе есть");
    assert!(
        freed.contains(&lang_graph::Freed {
            binding: result,
            at: Where::OnEdge(from, skip),
        }),
        "{freed:?}"
    );
}
