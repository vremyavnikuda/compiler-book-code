use std::collections::{HashMap, HashSet};

use lang_codegen::{
    Body, ConstLit, Form, Held, Kind, Shape, Signature, module,
};
use lang_diagnostics::Span;
use lang_graph::{
    Block, End, Graph, Instr, Layer, Op, Reg, RegionId,
};
use lang_tree::{BindingId, UnOp};

fn int() -> Kind {
    Kind::Int {
        bits: 64,
        signed: true,
    }
}

#[test]
fn an_entity_field_address_geps_through_the_object() {
    let at = Span::new(0, 0, 0);
    let graph = Graph {
        kind: "function",
        name: "put".to_string(),
        blocks: vec![Block {
            instrs: vec![
                Instr::Set {
                    dest: Reg(0),
                    op: Op::Load {
                        binding: BindingId(0),
                        name: "e".to_string(),
                    },
                    span: at,
                },
                Instr::Set {
                    dest: Reg(1),
                    op: Op::Field {
                        base: Reg(0),
                        name: "n".to_string(),
                    },
                    span: at,
                },
                Instr::Set {
                    dest: Reg(2),
                    op: Op::Unary {
                        op: UnOp::AddrMut,
                        value: Reg(1),
                    },
                    span: at,
                },
            ],
            end: End::Return(None),
            region: RegionId(0),
        }],
        regions: vec![None],
        stepped: Vec::new(),
        minted_from: 1,
        condition_calls: Default::default(),
    };
    let shapes = vec![Shape {
        name: "E".to_string(),
        fields: vec![int()],
        field_names: vec!["n".to_string()],
        variants: Vec::new(),
        payload_bytes: 0,
        forms: vec![Form::Int {
            bits: 64,
            signed: true,
        }],
        boxed: vec![false],
        held: Held::Flat,
    }];
    let signature = Signature {
        name: "put".to_string(),
        params: Vec::new(),
        result: Kind::Unit,
    };
    let mut places = HashMap::new();
    places.insert(0, Kind::Handle);
    places.insert(1, int());
    places.insert(2, Kind::Handle);
    let mut names = HashMap::new();
    names.insert(0, Kind::Handle);
    let mut handle_shapes = HashMap::new();
    handle_shapes.insert(0, 0);
    let no_kinds: HashMap<u32, Kind> = HashMap::new();
    let no_stepped: HashMap<(u32, u32), (Layer, Kind)> =
        HashMap::new();
    let no_held: HashMap<u32, Held> = HashMap::new();
    let no_consts: HashMap<u32, ConstLit> = HashMap::new();
    let no_defaults: HashMap<u32, Vec<(u32, ConstLit)>> =
        HashMap::new();
    let no_maps: HashMap<u32, (Kind, Kind)> = HashMap::new();
    let no_arena: HashMap<u32, u64> = HashMap::new();
    let no_forms: HashMap<u32, Form> = HashMap::new();
    let no_shapes: HashMap<u32, u32> = HashMap::new();
    let given: HashSet<u32> = HashSet::new();
    let body = Body {
        signature: &signature,
        graph: &graph,
        places: &places,
        names: &names,
        params: &[],
        freeing: &[],
        injected: &no_kinds,
        stepped: &no_stepped,
        held: &no_held,
        held_places: &no_held,
        behind: &no_held,
        pointee_kinds: &no_kinds,
        function_places: &HashMap::new(),
        shapes: &shapes,
        handle_shapes: &handle_shapes,
        cell_states: &no_shapes,
        cell_messages: &HashMap::new(),
        atomic_state: None,
        const_places: &no_consts,
        defaults: &no_defaults,
        routine_kind: "function",
        receiver_id: None,
        map_types: &no_maps,
        list_types: &no_kinds,
        arena_costs: &no_arena,
        given: &given,
        forms: &no_forms,
        env: None,
    };

    let signatures = std::slice::from_ref(&signature);
    let text = module("entity", signatures, &[body], &[], &[], &shapes)
        .expect("модуль складывается");

    let load = text
        .lines()
        .find(|l| l.contains("load ptr, ptr %n0"))
        .unwrap_or_else(|| panic!("нет чтения ручки:\n{text}"));
    let handle = load.split('=').next().unwrap().trim();
    let gep = format!(
        "getelementptr inbounds nuw <{{ i64 }}>, ptr {handle}, \
         i32 0, i32 0"
    );
    assert!(
        text.contains(&gep),
        "поле не взято по ручке объекта:\n{text}"
    );
    assert!(
        !text.contains(
            "getelementptr inbounds nuw <{ i64 }>, ptr %n0"
        ),
        "поле взято по месту ручки в кадре:\n{text}"
    );
}
