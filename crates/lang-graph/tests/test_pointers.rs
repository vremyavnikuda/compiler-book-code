use std::collections::BTreeSet;

use lang_diagnostics::{Sink, SourceFile};
use lang_graph::{
    BlockId, Graph, Instr, Op, Part, Where, freeing, print_graph,
    reachable,
};
use lang_lexer::Lexer;
use lang_tree::{BindingId, Resolution, UnOp};

const NONE: BTreeSet<BindingId> = BTreeSet::new();

fn graph_of(src: &str, func_name: &str) -> Graph {
    let file = SourceFile::new(0, "pointers", src);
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

#[test]
fn s4_lowers_addr_deref_and_write_through() {
    let g = graph_of(
        "struct Point { x as mut int; }
         work(p as *mut Point, xs as *mut List<int>) {
             (*p).x = 1;
             (*xs)[0] = 2;
         }
         main() {
             n as mut int = 1;
             q as *mut int = &mut n;
             *q = *q + 1;
         }",
        "work",
    );
    let has_field_wt = g.blocks.iter().any(|b| {
        b.instrs.iter().any(|i| {
            matches!(
                i,
                Instr::Set {
                    op: Op::WriteThrough { path, .. },
                    ..
                } if matches!(path.as_slice(), [Part::Field(f)] if f == "x")
            )
        })
    });
    let has_index_wt = g.blocks.iter().any(|b| {
        b.instrs.iter().any(|i| {
            matches!(
                i,
                Instr::Set {
                    op: Op::WriteThrough { path, .. },
                    ..
                } if matches!(path.as_slice(), [Part::Index(_)])
            )
        })
    });
    assert!(has_field_wt, "{}", print_graph(&g));
    assert!(has_index_wt, "{}", print_graph(&g));

    let gm = graph_of(
        "main() {
             n as mut int = 1;
             q as *mut int = &mut n;
             *q = *q + 1;
         }",
        "main",
    );
    let has_addr_mut = gm.blocks.iter().any(|b| {
        b.instrs.iter().any(|i| {
            matches!(
                i,
                Instr::Set {
                    op: Op::Unary {
                        op: UnOp::AddrMut, ..
                    },
                    ..
                }
            )
        })
    });
    let has_deref = gm.blocks.iter().any(|b| {
        b.instrs.iter().any(|i| {
            matches!(
                i,
                Instr::Set {
                    op: Op::Unary {
                        op: UnOp::Deref, ..
                    },
                    ..
                }
            )
        })
    });
    assert!(has_addr_mut, "{}", print_graph(&gm));
    assert!(has_deref, "{}", print_graph(&gm));
}

#[test]
fn o1_pointer_keeps_target_alive_until_last_pointer_use() {
    let g = graph_of(
        "main() {
             xs as List<int> = [1, 2, 3];
             p as *List<int> = &xs;
             print((*p).len());
         }",
        "main",
    );
    let xs = named(&g, "xs");
    let reach = reachable(&g);
    let freed = freeing(&g, &reach, xs, &NONE, &BTreeSet::new());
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
    assert_eq!(freed.len(), 1, "{freed:?}\n{}", print_graph(&g));
    let len_idx = b0
        .iter()
        .position(|i| {
            matches!(
                i,
                Instr::Set {
                    op: Op::MethodCall { name, .. },
                    ..
                } if name == "len"
            )
        })
        .expect("len в блоке 0");
    let Where::After(BlockId(0), at) = freed[0].at else {
        panic!("ожидалось освобождение в b0: {:?}", freed[0]);
    };
    assert!(
        at >= len_idx && at <= print_idx,
        "at={at}, len={len_idx}, print={print_idx}\n{}",
        print_graph(&g)
    );
}

#[test]
fn o1_temporary_addr_in_call_keeps_target_alive_until_call_returns() {
    let g = graph_of(
        "len_of(p as *List<int>) as int {
             return (*p).len();
         }
         main() {
             xs as List<int> = [1, 2];
             print(len_of(&xs));
         }",
        "main",
    );
    let xs = named(&g, "xs");
    let reach = reachable(&g);
    let freed = freeing(&g, &reach, xs, &NONE, &BTreeSet::new());
    let b0 = &g.blocks[0].instrs;
    let call_idx = b0
        .iter()
        .position(|i| {
            matches!(
                i,
                Instr::Set {
                    op: Op::Call { callee, .. },
                    ..
                } if callee == "len_of"
            )
        })
        .expect("len_of в блоке 0");
    assert_eq!(freed.len(), 1, "{freed:?}\n{}", print_graph(&g));
    let Where::After(BlockId(0), at) = freed[0].at else {
        panic!("ожидалось освобождение в b0: {:?}", freed[0]);
    };
    assert!(
        at >= call_idx,
        "free до вызова len_of (UAF): at={at}, call={call_idx}\n{}",
        print_graph(&g)
    );
}
