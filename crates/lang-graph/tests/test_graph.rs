use lang_diagnostics::Span;
use lang_tree::{BinOp, BindingId, UnOp};

use lang_graph::{
    Block, BlockId, End, Graph, Instr, Op, Reg, RegionId, print_graph,
    shown_end, shown_instr, shown_op, sign,
};

fn branching() -> Graph {
    let at = Span::new(0, 0, 0);
    Graph {
        kind: "function",
        name: "main".to_string(),
        blocks: vec![
            Block {
                instrs: vec![
                    Instr::Set {
                        dest: Reg(0),
                        op: Op::Load {
                            binding: BindingId(1),
                            name: "a".to_string(),
                        },
                        span: at,
                    },
                    Instr::Set {
                        dest: Reg(1),
                        op: Op::Const("2".to_string()),
                        span: at,
                    },
                    Instr::Set {
                        dest: Reg(2),
                        op: Op::Binary {
                            op: BinOp::Lt,
                            left: Reg(0),
                            right: Reg(1),
                        },
                        span: at,
                    },
                ],
                end: End::Branch {
                    cond: Reg(2),
                    then: BlockId(1),
                    other: BlockId(2),
                },
                region: RegionId(0),
            },
            Block {
                instrs: vec![
                    Instr::Set {
                        dest: Reg(3),
                        op: Op::Const("1".to_string()),
                        span: at,
                    },
                    Instr::Store {
                        binding: BindingId(1),
                        name: "a".to_string(),
                        value: Reg(3),
                        span: at,
                    },
                ],
                end: End::Goto(BlockId(2)),
                region: RegionId(0),
            },
            Block {
                instrs: Vec::new(),
                end: End::Stop,
                region: RegionId(0),
            },
        ],
        regions: vec![None],
        stepped: Vec::new(),
        minted_from: u32::MAX,
        condition_calls: std::collections::HashMap::new(),
    }
}

#[test]
fn a_printed_graph_shows_blocks_and_their_ends() {
    assert_eq!(
        print_graph(&branching()),
        concat!(
            "function main\n",
            "  block 0\n",
            "    r0 = a#1\n",
            "    r1 = 2\n",
            "    r2 = r0 < r1\n",
            "    if r2 goto block 1 else block 2\n",
            "  block 1\n",
            "    r3 = 1\n",
            "    a#1 <- r3\n",
            "    goto block 2\n",
            "  block 2\n",
            "    end\n",
        )
    );
}

#[test]
fn a_branch_has_two_after_and_a_join_two_before() {
    let g = branching();
    assert_eq!(g.after(BlockId(0)), vec![BlockId(1), BlockId(2)]);
    assert_eq!(g.before(BlockId(2)), vec![BlockId(0), BlockId(1)]);
    assert_eq!(g.after(BlockId(2)), Vec::new());
    assert_eq!(g.before(g.entry()), Vec::new());
}

#[test]
fn every_end_prints_the_form_the_book_promises() {
    assert_eq!(shown_end(&End::Goto(BlockId(2))), "goto block 2");
    assert_eq!(
        shown_end(&End::Branch {
            cond: Reg(2),
            then: BlockId(1),
            other: BlockId(2),
        }),
        "if r2 goto block 1 else block 2"
    );
    assert_eq!(
        shown_end(&End::Return(Some(Reg(4)))),
        "return \
                                                       r4"
    );
    assert_eq!(shown_end(&End::Return(None)), "return");
    assert_eq!(shown_end(&End::Stop), "end");
}

#[test]
fn every_op_prints_the_form_the_book_promises() {
    assert_eq!(shown_op(&Op::Const("7".to_string())), "7");
    assert_eq!(
        shown_op(&Op::Load {
            binding: BindingId(1),
            name: "a".to_string()
        }),
        "a#1"
    );
    assert_eq!(
        shown_op(&Op::Unary {
            op: UnOp::Neg,
            value: Reg(0)
        }),
        "- r0"
    );
    assert_eq!(
        shown_op(&Op::Unary {
            op: UnOp::Not,
            value: Reg(0)
        }),
        "! r0"
    );
    assert_eq!(
        shown_op(&Op::Call {
            callee: "f".to_string(),
            args: vec![Reg(0), Reg(1)],
        }),
        "f(r0, r1)"
    );
    assert_eq!(
        shown_instr(&Instr::Store {
            binding: BindingId(1),
            name: "a".to_string(),
            value: Reg(3),
            span: Span::new(0, 0, 0),
        }),
        "a#1 <- r3"
    );
}

#[test]
fn indirect_call_keeps_the_callee_as_its_first_operand() {
    let call = Op::CallValue { callee: Reg(3), args: vec![Reg(1), Reg(2)] };
    assert_eq!(call.operands(), [Reg(3), Reg(1), Reg(2)]);
    assert_eq!(shown_op(&call), "r3(r1, r2)");
}

#[test]
fn no_two_operations_print_the_same_sign() {
    let table = [
        (BinOp::Add, "+"),
        (BinOp::Sub, "-"),
        (BinOp::Mul, "*"),
        (BinOp::Div, "/"),
        (BinOp::Rem, "%"),
        (BinOp::Shl, "<<"),
        (BinOp::Shr, ">>"),
        (BinOp::BitAnd, "&"),
        (BinOp::BitXor, "^"),
        (BinOp::BitOr, "|"),
        (BinOp::And, "&&"),
        (BinOp::Or, "||"),
        (BinOp::Eq, "=="),
        (BinOp::Ne, "!="),
        (BinOp::Lt, "<"),
        (BinOp::Le, "<="),
        (BinOp::Gt, ">"),
        (BinOp::Ge, ">="),
    ];
    for (op, text) in table {
        assert_eq!(sign(op), text);
    }
    let mut signs: Vec<&str> =
        table.iter().map(|(_, text)| *text).collect();
    signs.sort();
    let all = signs.len();
    signs.dedup();
    assert_eq!(signs.len(), all);
}
#[test]
fn a_region_outlives_the_one_nested_in_it_and_itself() {
    let mut graph = branching();
    graph.regions = vec![None, Some(RegionId(0)), Some(RegionId(1))];
    let (body, inner, deeper) =
        (RegionId(0), RegionId(1), RegionId(2));

    assert!(graph.outlives(body, inner));
    assert!(graph.outlives(body, deeper), "через один тоже");
    assert!(graph.outlives(inner, deeper));
    assert!(graph.outlives(inner, inner));
    assert!(!graph.outlives(inner, body));
    assert!(!graph.outlives(deeper, inner));
}
