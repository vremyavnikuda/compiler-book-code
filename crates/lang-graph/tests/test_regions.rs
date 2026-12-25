use lang_diagnostics::{Sink, SourceFile};
use lang_lexer::Lexer;
use lang_tree::Resolution;

use lang_graph::{leaves, reachable, Graph, Instr, RegionId};

fn graph_of(src: &str) -> Graph {
    let file = SourceFile::new(0, "regions", src);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = lang_parser::parse(tokens, &mut sink);
    assert!(sink.diagnostics().is_empty(), "{:?}", sink.diagnostics());
    let resolution = Resolution::resolve(&program);
    lang_graph::lower(&program.functions[0], &resolution)
        .expect("перевод этой программы есть")
}

fn named(graph: &Graph, binding: lang_tree::BindingId) -> String {
    for block in &graph.blocks {
        for i in &block.instrs {
            if let Instr::Store {
                binding: id, name, ..
            } = i
            {
                if *id == binding {
                    return name.clone();
                }
            }
        }
    }
    panic!("записи с номером {} в графе нет", binding.0);
}

fn going(src: &str) -> Vec<(String, u32, u32)> {
    let graph = graph_of(src);
    let reach = reachable(&graph);
    leaves(&graph, &reach)
        .into_iter()
        .map(|l| (named(&graph, l.binding), l.from.0, l.to.0))
        .collect()
}

#[test]
fn a_scalar_read_after_the_arena_leaves_its_region() {
    let out = going(
        "main() {
             filled as int = arena(bytes(64), \"т\") { |a|
                 1 + 1
             };
             twice(filled)~;
         }",
    );
    assert_eq!(out, vec![("filled".to_string(), 1, 0)]);
}

#[test]
fn a_name_written_and_read_inside_the_arena_does_not_leave() {
    let out = going(
        "main() {
             done as int = arena(bytes(64), \"т\") { |a|
                 k as int = 2;
                 twice(k)~;
                 0
             };
             twice(done)~;
         }",
    );
    assert_eq!(
        out,
        vec![("done".to_string(), 1, 0)],
        "выйти должно только `done`"
    );
}

#[test]
fn the_arena_itself_is_written_outside_and_so_never_leaves() {
    let graph = graph_of(
        "main() {
             n as int = arena(bytes(64), \"т\") { |a|
                 2 + 2
             };
             twice(n)~;
         }",
    );
    let reach = reachable(&graph);
    let out = leaves(&graph, &reach);
    assert!(
        out.iter().all(|l| named(&graph, l.binding) != "a"),
        "{out:?}"
    );
}

#[test]
fn nested_arenas_hand_the_value_out_one_step_at_a_time() {
    let out = going(
        "main() {
             outer as int = arena(bytes(64), \"в\") { |a|
                 mid as int =
                     arena(bytes(32), \"н\") { |b|
                     1 + 1
                 };
                 mid + 1
             };
             twice(outer)~;
         }",
    );
    assert_eq!(
        out,
        vec![("outer".to_string(), 1, 0), ("mid".to_string(), 2, 1),]
    );
}

#[test]
fn two_arenas_in_a_row_are_neighbours_and_not_one_inside_the_other() {
    let out = going(
        "main() {
             first as int = arena(bytes(64), \"п\") { |a|
                 2 + 3
             };
             second as int = arena(bytes(32), \"в\") { |b|
                 first + 1
             };
             twice(second)~;
         }",
    );
    assert_eq!(
        out,
        vec![
            ("first".to_string(), 1, 0),
            ("second".to_string(), 2, 0),
        ],
        "названа нулевая область, а не соседняя"
    );
}

#[test]
fn a_program_without_regions_has_nothing_to_report() {
    let out = going("main() { a as int = 1; twice(a)~; }");
    assert!(out.is_empty(), "{out:?}");
}

#[test]
fn the_answer_names_the_place_of_the_store() {
    let graph = graph_of(
        "main() {
             filled as int = arena(bytes(64), \"т\") { |a|
                 1 + 1
             };
             twice(filled)~;
         }",
    );
    let reach = reachable(&graph);
    let out = leaves(&graph, &reach);
    assert_eq!(out.len(), 1);
    let at = out[0].at;
    let shown = &graph.blocks[2];
    assert_eq!(shown.region, RegionId(1), "запись лежит в теле арены");
    assert!(
        shown.instrs.iter().any(|i| matches!(
            i,
            Instr::Store { span, .. } if *span == at
        )),
        "место записи указывает в тело арены"
    );
}

#[test]
fn overwritten_inside_and_outside_arena_does_not_leave() {
    let out = going(
        "main() {
             x as mut int = 0;
             arena(bytes(64), \"т\") { |a|
                 x = 1;
                 x = 2;
                 twice(x)~;
                 0
             }~;
             x = 3;
             twice(x)~;
         }",
    );
    assert!(out.is_empty(), "{out:?}");
}

#[test]
fn two_sibling_arenas_that_overwrite_binding_do_not_leave() {
    let out = going(
        "main() {
             x as mut int = 0;
             arena(bytes(64), \"п\") { |a|
                 x = 1;
                 twice(x)~;
                 0
             }~;
             arena(bytes(64), \"в\") { |b|
                 x = 2;
                 twice(x)~;
                 0
             }~;
         }",
    );
    assert!(out.is_empty(), "{out:?}");
}
