use lang_diagnostics::{Sink, SourceFile};
use lang_lexer::Lexer;
use lang_tree::{BinOp, Resolution};

use lang_graph::{
    lower, lower_body_lifted, print_graph, BlockId, End, Graph, Instr, Op,
    RegionId,
};

fn tree_of(src: &str) -> lang_tree::Program {
    let file = SourceFile::new(0, "проба", src);
    let mut sink = Sink::new();
    let tokens = Lexer::new(&file, &mut sink).tokenize();
    let program = lang_parser::parse(tokens, &mut sink);
    assert!(
        sink.diagnostics().is_empty(),
        "программа не \
                                            разобралась"
    );
    program
}

fn graph_of(src: &str) -> Graph {
    let p = tree_of(src);
    lower(&p.functions[0], &Resolution::resolve(&p))
        .expect("перевод не дался")
}

#[test]
fn a_branch_becomes_four_blocks_and_a_join() {
    let g = graph_of(
        "main() { a as mut int = 0; if a < 2 { a = 1;
                      } }",
    );
    assert_eq!(
        print_graph(&g),
        concat!(
            "function main\n",
            "  block 0\n",
            "    r0 = 0\n",
            "    a#1 <- r0\n",
            "    r1 = a#1\n",
            "    r2 = 2\n",
            "    r3 = r1 < r2\n",
            "    if r3 goto block 1 else block 2\n",
            "  block 1\n",
            "    r4 = 1\n",
            "    a#1 <- r4\n",
            "    goto block 3\n",
            "  block 2\n",
            "    goto block 3\n",
            "  block 3\n",
            "    end\n",
        )
    );
    assert_eq!(g.before(BlockId(3)), vec![BlockId(1), BlockId(2)]);
}

#[test]
fn a_loop_gives_the_condition_two_before() {
    let g = graph_of(
        "main() { a as mut int = 0; while a < 3 { a =
                      a + 1; } }",
    );
    assert_eq!(g.before(BlockId(1)), vec![BlockId(0), BlockId(2)]);
    assert_eq!(g.after(BlockId(1)), vec![BlockId(2), BlockId(3)]);
    assert_eq!(g.after(BlockId(2)), vec![BlockId(1)]);
}

#[test]
fn break_and_continue_leave_through_the_loop_they_are_in() {
    let g = graph_of(
        "main() { a as mut int = 0;
                  while a < 9 {
                      if a == 3 { break; }
                      if a == 5 { continue; }
                      a = a + 1;
                  } }",
    );
    assert_eq!(g.after(BlockId(4)), vec![BlockId(3)]);
    assert_eq!(g.after(BlockId(7)), vec![BlockId(1)]);
    assert_eq!(g.after(BlockId(1)), vec![BlockId(2), BlockId(3)]);
    assert_eq!(
        g.before(BlockId(1)),
        vec![BlockId(0), BlockId(7), BlockId(9)]
    );
}

#[test]
fn nothing_follows_a_return_in_its_block() {
    let g = graph_of("main() { return; a as int = 1; }");
    assert_eq!(g.blocks[0].instrs, Vec::new());
    assert_eq!(g.blocks[0].end, End::Return(None));
}

#[test]
fn a_short_circuit_becomes_a_fork() {
    let g = graph_of("main() { a as int = 1; if a > 0 && a < 9 { } }");
    assert_eq!(g.after(BlockId(0)), vec![BlockId(4), BlockId(2)]);
    assert_eq!(g.after(BlockId(4)), vec![BlockId(1), BlockId(2)]);
}

#[test]
fn a_value_with_two_sources_meets_in_its_name() {
    let g = graph_of(
        "f(x as ~int) { n as int = x.or_else { 0 }; }",
    );
    assert_eq!(
        print_graph(&g),
        concat!(
            "function f\n",
            "  block 0\n",
            "    r0 = x#1\n",
            "    r1 = inside r0\n",
            "    n#2 <- r1\n",
            "    r2 = has r0\n",
            "    if r2 goto block 2 else block 1\n",
            "  block 1\n",
            "    r3 = 0\n",
            "    n#2 <- r3\n",
            "    goto block 2\n",
            "  block 2\n",
            "    end\n",
        )
    );
}

#[test]
fn a_step_meets_its_bypass_in_the_name() {
    let g = graph_of(
        "main() { x as ~int = 8; n as ~int = x.then { |v| v + 1 }; }",
    );
    assert_eq!(
        print_graph(&g),
        concat!(
            "function main\n",
            "  block 0\n",
            "    r0 = 8\n",
            "    x#1 <- r0\n",
            "    r1 = x#1\n",
            "    r2 = inside r1\n",
            "    v#2 <- r2\n",
            "    n#3 <- r1\n",
            "    r3 = has r1\n",
            "    if r3 goto block 1 else block 2\n",
            "  block 1\n",
            "    r4 = v#2\n",
            "    r5 = 1\n",
            "    r6 = r4 + r5\n",
            "    n#3 <- r6\n",
            "    goto block 2\n",
            "  block 2\n",
            "    end\n",
        )
    );
}

#[test]
fn every_step_translates() {
    for (body, refused) in [
        ("n = x.then { |v| v + 1 };", false),
        ("n = x.when { |v| v > 0 };", false),
        ("k = x.or_else { 0 };", false),
        ("n = xs.find[v](v > 0);", false),
        ("n = x.with(x).then { |a, b| a + b };", false),
        ("n = x.then { |v| n.or(v) };", false),
        ("x.then { |v| v }~;", false),
        ("x.then { |v| k = v; }~;", false),
        ("x.then { |v| k = v; }.or_else { k = 1; }~;", false),
        ("x.then { |v| k = v; };", false),
        ("x.then { |v| k = v; }.or_else { k = 1; };", false),
    ] {
        let f = tree_of(&format!(
            "pick(x as ~int, xs as List<int>) as ~int {{
                 n_from as List<int> = []; n as mut ~int =
                 n_from.first();
                 k as mut int = 0;
                 {body}
                 return n;
             }}"
        ));
        let got = lower(&f.functions[0], &Resolution::resolve(&f));
        assert_eq!(got.is_err(), refused, "{body}");
    }
}

#[test]
fn a_comparison_chain_breaks_at_the_first_false() {
    let g = graph_of("main() { a as int = 1; if 0 < a < 9 { } }");
    assert_eq!(
        print_graph(&g),
        concat!(
            "function main\n",
            "  block 0\n",
            "    r0 = 1\n",
            "    a#1 <- r0\n",
            "    r1 = 0\n",
            "    r2 = a#1\n",
            "    r3 = r1 < r2\n",
            "    branch#2 <- r3\n",
            "    if r3 goto block 5 else block 4\n",
            "  block 1\n",
            "    goto block 3\n",
            "  block 2\n",
            "    goto block 3\n",
            "  block 3\n",
            "    end\n",
            "  block 4\n",
            "    r7 = branch#2\n",
            "    if r7 goto block 1 else block 2\n",
            "  block 5\n",
            "    r4 = a#1\n",
            "    r5 = 9\n",
            "    r6 = r4 < r5\n",
            "    branch#2 <- r6\n",
            "    goto block 4\n",
        )
    );
}

#[test]
fn a_second_source_reading_its_own_target_reads_the_old_value() {
    for (body, refused) in [
        ("x = c.or(x);", false),
        ("x = c.or_else { x };", false),
        ("x = c.or_else { 0 };", false),
        ("t = b && t;", false),
        ("t = t && b;", false),
    ] {
        let f = tree_of(&format!(
            "pick(c as ~int, b as bool, y as int) as int {{
                 x as mut int = 0;
                 t as mut bool = false;
                 {body}
                 return x;
             }}"
        ));
        let got = lower(&f.functions[0], &Resolution::resolve(&f));
        assert_eq!(got.is_err(), refused, "{body}");
        if body.contains("{ x }") || body.contains("&& t") {
            let text = print_graph(&got.expect("переведено"));
            assert!(text.contains("branch#"), "{body}\n{text}");
        }
    }
}

#[test]
fn a_part_write_reads_replaces_and_writes_the_whole_name() {
    let g = graph_of(
        "struct P { x as mut int; }
         main() { p as mut P = P { x = 1 }; p.x = p.x + 1; }",
    );
    assert_eq!(
        print_graph(&g),
        concat!(
            "function main\n",
            "  block 0\n",
            "    r0 = 1\n",
            "    r1 = P { x = r0 }\n",
            "    p#1 <- r1\n",
            "    r2 = p#1\n",
            "    r3 = r2.x\n",
            "    r4 = 1\n",
            "    r5 = r3 + r4\n",
            "    r6 = p#1\n",
            "    r7 = replace r6.x with r5\n",
            "    p#1 <- r7\n",
            "    end\n",
        )
    );
}

#[test]
fn a_match_tests_each_arm_in_its_own_block() {
    let g = graph_of(
        "enum Answer { Yes, No }
         main() {
             a as Answer = Answer::Yes;
             n as int = match a { Answer::Yes => 1, Answer::No => 0, };
         }",
    );
    assert_eq!(
        print_graph(&g),
        concat!(
            "function main
",
            "  block 0
",
            "    r0 = Answer::Yes
",
            "    a#1 <- r0
",
            "    r1 = a#1
",
            "    r2 = r1 is Answer::Yes
",
            "    if r2 goto block 2 else block 3
",
            "  block 1
",
            "    end
",
            "  block 2
",
            "    r3 = 1
",
            "    n#2 <- r3
",
            "    goto block 1
",
            "  block 3
",
            "    goto block 4
",
            "  block 4
",
            "    r4 = 0
",
            "    n#2 <- r4
",
            "    goto block 1
",
        )
    );
}

#[test]
fn range_pattern_evaluates_its_bounds_before_branching() {
    let g = graph_of(
        "pick(n as int, d as int) as int {
             match n { start()..(end() / d) => 1, _ => 0, }
         }
         start() as int { 5 }
         end() as int { 1 }",
    );
    let ops: Vec<_> = g.blocks[0]
        .instrs
        .iter()
        .filter_map(|instr| match instr {
            Instr::Set { op, .. } => match op {
                Op::Call { callee, .. } => Some(callee.as_str()),
                Op::Binary { op: BinOp::Div, .. } => Some("/"),
                Op::Binary { op: BinOp::Ge, .. } => Some(">="),
                _ => None,
            },
            _ => None,
        })
        .collect();
    assert_eq!(ops, ["start", "end", "/", ">="]);
    assert!(matches!(g.blocks[0].end, End::Branch { .. }));
}

#[test]
fn a_loop_prepares_cuts_only_for_its_own_function() {
    let p = tree_of(
        "fill(log as MutRef<List<string>>, n as int) as ~int {
             i as mut int = 0;
             while i < n {
                 inner(xs as MutRef<List<string>>) as ~int {
                     xs.push~(\"inner\");
                     none as List<int> = [];
                     return none.first();
                 }
                 anon as (MutRef<List<string>>) as ~int =
                     (xs as MutRef<List<string>>) as ~int {
                         xs.push~(\"anon\");
                         none as List<int> = [];
                         return none.first();
                     };
                 log.push~(\"outer\");
                 i = i + 1;
             }
             none as List<int> = [];
             return none.first();
         }",
    );
    let r = Resolution::resolve(&p);
    let f = &p.functions[0];
    let (outer, lifted) =
        lower_body_lifted("function", &f.name, &f.body, &r, &|_| false, None)
            .expect("outer graph");
    assert_eq!(lifted.len(), 2);
    for (name, f, _) in lifted {
        let (inner, _) =
            lower_body_lifted("function", &name, &f.body, &r, &|_| false, None)
                .expect("lifted graph");
        let text = print_graph(&inner);
        assert_eq!(text.matches(".cut~(").count(), 1, "{text}");
    }
    let text = print_graph(&outer);
    assert_eq!(text.matches(".cut~(").count(), 1, "{text}");
}

#[test]
fn a_dotted_name_without_a_symbol_is_refused() {
    let p = tree_of("main() { a as int = cart.size; }");
    let refused = lower(&p.functions[0], &Resolution::resolve(&p));
    assert!(refused.is_err(), "{refused:?}");
}

#[test]
fn letters_to_a_cell_read_its_handle() {
    let g = graph_of(
        "cell Counter {
             count as mut int = 0;
             make() as State { State { count = 0 } }
             bump(by as int) mut {
                 state.count = state.count + by;
             }
             current() as int { return state.count; }
         }
         main() {
             c as Cell<Counter> = create Counter();
             c.post().bump(2);
             n as int = c.ask().current();
             c.drain();
         }",
    );
    assert_eq!(
        print_graph(&g),
        concat!(
            "function main\n",
            "  block 0\n",
            "    r0 = create Counter()\n",
            "    c#1 <- r0\n",
            "    r1 = c#1\n",
            "    r2 = 2\n",
            "    r3 = post r1.bump(r2)\n",
            "    r4 = c#1\n",
            "    r5 = ask r4.current()\n",
            "    n#2 <- r5\n",
            "    r6 = c#1\n",
            "    r7 = drain r6\n",
            "    end\n",
        )
    );
}

#[test]
fn a_call_puts_each_argument_in_its_own_place() {
    let g = graph_of("main() { add(1, 2)~; }");
    assert_eq!(
        print_graph(&g),
        concat!(
            "function main\n",
            "  block 0\n",
            "    r0 = 1\n",
            "    r1 = 2\n",
            "    r2 = add(r0, r1)\n",
            "    end\n",
        )
    );
}
#[test]
fn the_body_of_an_arena_gets_a_region_of_its_own() {
    let g = graph_of(
        "main() {
             n as int = arena(bytes(64), \"счёт\") { |a|
                 k as int = 4;
                 k + 1
             };
             twice(n)~;
         }",
    );
    assert_eq!(g.regions, vec![None, Some(RegionId(0))]);

    let inside: Vec<usize> = g
        .blocks
        .iter()
        .enumerate()
        .filter(|(_, b)| b.region != RegionId(0))
        .map(|(no, _)| no)
        .collect();
    assert_eq!(inside.len(), 1, "блоков тела: {inside:?}");

    let body = &g.blocks[inside[0]];
    assert!(
        body.instrs.iter().any(|i| matches!(
            i,
            Instr::Store { name, .. } if name == "n"
        )),
        "{}",
        print_graph(&g)
    );
    assert!(
        !body.instrs.iter().any(|i| matches!(
            i,
            Instr::Set {
                op: Op::Arena { .. },
                ..
            }
        )),
        "{}",
        print_graph(&g)
    );
    assert!(
        g.blocks
            .iter()
            .filter(|b| b.region == RegionId(0))
            .any(|b| b.instrs.iter().any(|i| matches!(
                i,
                Instr::Set {
                    op: Op::Arena { .. },
                    ..
                }
            ))),
        "{}",
        print_graph(&g)
    );
}
#[test]
fn a_string_with_substitutions_keeps_text_and_values_in_order() {
    let g = graph_of(concat!(
        "main() { a as int = 1; b as int = 2; ",
        "s as str = \"a = {a}, b = {b}\"; }",
    ));
    let mut pieces = None;
    for b in &g.blocks {
        for i in &b.instrs {
            if let Instr::Set { op: Op::Join(p), .. } = i {
                pieces = Some(p.clone());
            }
        }
    }
    let pieces = pieces.expect("склейка найдена");
    assert_eq!(pieces.len(), 4);
    assert_eq!(pieces[0], lang_graph::Piece::Text("a = ".to_string()));
    assert!(matches!(pieces[1], lang_graph::Piece::Value(_)));
    assert_eq!(
        pieces[2],
        lang_graph::Piece::Text(", b = ".to_string())
    );
    assert!(matches!(pieces[3], lang_graph::Piece::Value(_)));

    let g2 = graph_of(
        "main() { a as int = 1; s as str = \"{a}{a}\"; }",
    );
    let mut pieces2 = None;
    for b in &g2.blocks {
        for i in &b.instrs {
            if let Instr::Set { op: Op::Join(p), .. } = i {
                pieces2 = Some(p.clone());
            }
        }
    }
    let pieces2 = pieces2.expect("склейка найдена");
    assert_eq!(pieces2.len(), 2);
    assert!(matches!(pieces2[0], lang_graph::Piece::Value(_)));
    assert!(matches!(pieces2[1], lang_graph::Piece::Value(_)));
}

#[test]
fn for_walk_positions_before_and_shifts_inside() {
    let g = graph_of(
        "main() {
             xs as List<int> = [1, 2];
             for x in xs {
                 print(x);
             }
         }",
    );
    let printed = print_graph(&g);
    assert!(
        printed.contains("place#"),
        "place не заведена: {printed}"
    );
    assert!(
        printed.contains("more in r"),
        "нет проверки: {printed}"
    );
    assert!(
        printed.contains("next of r"),
        "нет элемента: {printed}"
    );
}
