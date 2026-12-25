use lang_codegen::{Body, Form, Held, Inner, Kind, Planned, Shape, Signature, module};
use lang_diagnostics::Span;
use lang_graph::{Block, End, Graph, Instr, Op, Part, Reg, RegionId};
use lang_trap::Reason;
use lang_tree::BindingId;

#[test]
fn pointer_writes_drop_and_replace_only_the_boxed_slot() {
    let int = Kind::Int { bits: 64, signed: true };
    let node = Kind::Record(0);
    let maybe = Kind::Maybe(Inner::Record(0));
    let node_held = Held::Record(0, vec![Held::Boxed(0), Held::Flat]);
    let shapes = [
        Shape {
            name: "Node".into(),
            fields: vec![Kind::Handle, int],
            field_names: vec!["next".into(), "adjacent".into()],
            variants: vec![],
            payload_bytes: 0,
            forms: vec![
                Form::Maybe(Box::new(Form::Record(0))),
                Form::Int { bits: 64, signed: true },
            ],
            boxed: vec![true, false],
            held: node_held.clone(),
        },
        Shape {
            name: "Wrapper".into(),
            fields: vec![node, Kind::Handle],
            field_names: vec!["node".into(), "items".into()],
            variants: vec![],
            payload_bytes: 0,
            forms: vec![Form::Record(0), Form::List(Box::new(Form::Record(0)))],
            boxed: vec![false, false],
            held: Held::Record(
                1,
                vec![node_held.clone(), Held::List(node, Box::new(node_held))],
            ),
        },
    ];
    for (root, mut path) in [
        (0, vec![]),
        (1, vec![Part::Field("node".into())]),
        (1, vec![Part::Field("items".into()), Part::Index(Reg(2))]),
    ] {
        path.push(Part::Field("next".into()));
        let span = Span::new(0, 0, 0);
        let mut instrs: Vec<_> = ["p", "value", "index"]
            .into_iter()
            .enumerate()
            .map(|(i, name)| Instr::Set {
                dest: Reg(i as u32),
                op: Op::Load { binding: BindingId(i as u32), name: name.into() },
                span,
            })
            .collect();
        instrs.push(Instr::Set {
            dest: Reg(3),
            op: Op::WriteThrough { ptr: Reg(0), path, value: Reg(1) },
            span,
        });
        let signature = Signature {
            name: "put".into(),
            params: vec![Kind::Handle, maybe, int],
            result: Kind::Unit,
        };
        let graph = Graph {
            kind: "function",
            name: signature.name.clone(),
            blocks: vec![Block { instrs, end: End::Return(None), region: RegionId(0) }],
            regions: vec![None],
            stepped: vec![],
            minted_from: 3,
            condition_calls: Default::default(),
        };
        let body = Body {
            signature: &signature,
            graph: &graph,
            places: &[(0, Kind::Handle), (1, maybe), (2, int), (3, Kind::Unit)].into(),
            names: &[(0, Kind::Handle), (1, maybe), (2, int)].into(),
            params: &[0, 1, 2],
            freeing: &[],
            injected: &Default::default(),
            stepped: &Default::default(),
            held: &Default::default(),
            held_places: &Default::default(),
            behind: &[(0, shapes[root as usize].held.clone())].into(),
            pointee_kinds: &[(0, Kind::Record(root))].into(),
            function_places: &Default::default(),
            shapes: &shapes,
            handle_shapes: &Default::default(),
            cell_states: &Default::default(),
            cell_messages: &Default::default(),
            atomic_state: None,
            const_places: &Default::default(),
            defaults: &Default::default(),
            routine_kind: "function",
            receiver_id: None,
            map_types: &Default::default(),
            list_types: &Default::default(),
            arena_costs: &Default::default(),
            given: &Default::default(),
            forms: &Default::default(),
            env: None,
        };
        let sites = [Planned {
            at: (0, 0, 0),
            reason: Reason::IndexOutOfBounds,
            said: None,
        }];
        let ir = module(
            "boxed_write", std::slice::from_ref(&signature), &[body], &[], &sites, &shapes,
        )
            .expect("boxed write generates valid LLVM IR");
        let put = ir.split_once("define void @put").unwrap().1;
        let put = put.split_once("\n}").unwrap().0;
        let slot = put.lines()
            .find(|line| {
                line.contains("getelementptr")
                    && line.contains(" <{ ptr, i64 }>, ptr %")
                    && line.ends_with("i32 0, i32 0")
            })
            .expect(put).split_once(" = ").unwrap().0.trim();
        let address = put.lines()
            .find(|line| line.ends_with(&format!("getelementptr i8, \
                                                  ptr {slot}, i64 0")))
            .expect(put).split_once(" = ").unwrap().0.trim();
        let old = put
            .lines()
            .find(|line| {
                line.ends_with(&format!(
                    "load ptr, ptr {address}, align 1"
                ))
            })
            .expect(put)
            .split_once(" = ")
            .unwrap()
            .0
            .trim();
        let drop = put
            .find(&format!("call void @lang_drop_b0(ptr {old})"))
            .expect(put);
        let tail = format!(", ptr {slot}, align 1");
        let store = put
            .lines()
            .find(|line| {
                line.contains("store ptr ") && line.ends_with(&tail)
            })
            .expect(put);
        assert!(drop < put.find(store).unwrap(), "{put}");
        assert!(ir.contains("call void @lang_free"), "{ir}");
    }
}
