use std::fs;
use std::path::Path;

use lang_check::{IntWidth, Layout, Ty};
use lang_codegen::{Kind, Shape, VariantCase, kind_size, offsets};
use lang_diagnostics::Sink;
use lang_tree::Program;

fn kind_of(
    layout: &Layout,
    program: &Program,
    ty: &Ty,
    shapes: &mut Vec<Shape>,
    open: &mut Vec<String>,
) -> Kind {
    match ty {
        Ty::Bool => Kind::Bool,
        Ty::Int(IntWidth { bits, signed }) => Kind::Int {
            bits: *bits,
            signed: *signed,
        },
        Ty::Char => Kind::Int {
            bits: 32,
            signed: false,
        },
        Ty::Float(bits) => Kind::Float { bits: *bits },
        Ty::Decimal => Kind::Decimal,
        Ty::Optional(inner) => {
            let k = kind_of(layout, program, inner, shapes, open);
            lang_codegen::Inner::from_kind(k)
                .map(Kind::Maybe)
                .unwrap_or(Kind::Other)
        }
        _ if layout.handle(ty) => Kind::Handle,
        Ty::Data(name, _) if !open.contains(name) => {
            let Some(fields) = layout.field_types(ty) else {
                return Kind::Other;
            };
            open.push(name.clone());
            let kinds =
                kinds_of(layout, program, &fields, shapes, open);
            open.pop();
            if kinds.contains(&Kind::Other) {
                return Kind::Other;
            }
            shapes.push(record(name, kinds));
            Kind::Record(shapes.len() as u32 - 1)
        }
        Ty::Enum(name) if !open.contains(name) => {
            let enums = &program.enums;
            let Some(decl) = enums.iter().find(|e| &e.name == name)
            else {
                return Kind::Other;
            };
            open.push(name.clone());
            let mut cases = Vec::new();
            for v in &decl.variants {
                let fields = layout.variant_types(name, &v.name);
                let fields = fields.unwrap_or_default();
                let kinds =
                    kinds_of(layout, program, &fields, shapes, open);
                let size = |k: &Kind| kind_size(*k, shapes);
                let names = fields.into_iter().map(|f| f.0);
                cases.push(VariantCase {
                    name: v.name.clone(),
                    field_names: names.collect(),
                    boxed: vec![false; kinds.len()],
                    forms: Vec::new(),
                    payload_size: kinds.iter().map(size).sum(),
                    fields: kinds,
                });
            }
            open.pop();
            if cases.iter().any(|c| c.fields.contains(&Kind::Other)) {
                return Kind::Other;
            }
            let mut shape = record(name, Vec::new());
            let widest = cases.iter().map(|c| c.payload_size).max();
            shape.payload_bytes = widest.unwrap_or(0);
            shape.variants = cases;
            shapes.push(shape);
            Kind::Variant(shapes.len() as u32 - 1)
        }
        _ => Kind::Other,
    }
}

fn kinds_of(
    layout: &Layout,
    program: &Program,
    fields: &[(String, Ty)],
    shapes: &mut Vec<Shape>,
    open: &mut Vec<String>,
) -> Vec<Kind> {
    fields
        .iter()
        .map(|(_, t)| kind_of(layout, program, t, shapes, open))
        .collect()
}

fn record(name: &str, fields: Vec<Kind>) -> Shape {
    Shape {
        name: name.to_string(),
        fields,
        field_names: Vec::new(),
        variants: Vec::new(),
        payload_bytes: 0,
        forms: Vec::new(),
        boxed: Vec::new(),
        held: lang_codegen::Held::Flat,
    }
}

#[derive(Default)]
struct Tally {
    checked: usize,
    skipped: usize,
    faults: Vec<String>,
}

fn agree(path: &Path, tally: &mut Tally) {
    let shown = path.to_string_lossy().to_string();
    let mut sink = Sink::new();
    let (_, program) = lang::load(&shown, &mut sink);
    let Ok(program) = program else {
        return;
    };
    if sink.has_errors() {
        return;
    }
    let layout = Layout::new(&program);
    let name = path.file_name().unwrap().to_string_lossy();

    for d in &program.types {
        let Some(ty) = layout.resolve(&d.name) else {
            continue;
        };
        let Some(places) = layout.offsets(&ty) else {
            continue;
        };
        let fields = layout.field_types(&ty).unwrap_or_default();
        let mut shapes = Vec::new();
        let mut open = vec![d.name.clone()];
        let mut kind = |t: &Ty| {
            kind_of(&layout, &program, t, &mut shapes, &mut open)
        };
        let kinds: Vec<Kind> = places
            .iter()
            .map(|p| {
                fields
                    .iter()
                    .find(|(f, _)| *f == p.field)
                    .map_or(Kind::Other, |(_, t)| kind(t))
            })
            .collect();
        if kinds.contains(&Kind::Other) {
            tally.skipped += 1;
            continue;
        }
        let shape = record(&d.name, kinds);
        let Ok(theirs) = offsets(&shape, &shapes) else {
            tally.faults.push(format!(
                "{name}, {}: LLVM раскладку не дал",
                d.name
            ));
            continue;
        };
        let ours: Vec<u64> = places.iter().map(|p| p.at).collect();
        if ours != theirs {
            tally.faults.push(format!(
                "{name}, {}: мерка {ours:?}, LLVM {theirs:?}",
                d.name
            ));
        }
        tally.checked += 1;
    }
}

#[test]
fn our_model_and_llvm_agree_on_every_declared_type() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..")
        .join("examples");
    let mut tally = Tally::default();
    for entry in fs::read_dir(&dir).expect("каталог с примерами")
    {
        let path = entry.expect("файл").path();
        if path.extension().and_then(|e| e.to_str()) == Some("lang") {
            agree(&path, &mut tally);
        }
    }
    assert!(tally.faults.is_empty(), "{}", tally.faults.join("
"));
    assert!(tally.checked > 0, "ни одного типа не сверено");
    println!(
        "раскладок сверено: {}, пропущено: {}",
        tally.checked, tally.skipped
    );
}

const MIXED: &str = "enum Choice {
    Nothing,
    Some(n as int)
}

enum Only {
    One(n as int, d as decimal)
}

struct Price { amount as decimal; flag as bool; }

struct Holder {
    choice as Choice;
    only as Only;
    price as Price;
    tail as bool;
}

main() {
}
";

#[test]
fn enums_and_decimals_inside_a_record_agree_too() {
    let dir = std::env::temp_dir().join("lang-layout-agrees");
    fs::create_dir_all(&dir).expect("временный каталог");
    let path = dir.join("mixed.lang");
    fs::write(&path, MIXED).expect("программа записана");
    let mut tally = Tally::default();
    agree(&path, &mut tally);
    assert!(tally.faults.is_empty(), "{}", tally.faults.join("
"));
    assert_eq!((tally.checked, tally.skipped), (2, 0));
}

#[test]
fn an_enum_of_257_variants_inside_a_record_agrees_too() {
    let names: Vec<String> =
        (0..256).map(|n| format!("V{n}")).collect();
    let source = format!(
        "enum Big {{ {}, Last(n as int) }}
struct Holder {{ big as Big; tail as bool; }}
main() {{
}}
",
        names.join(", ")
    );
    let dir = std::env::temp_dir().join("lang-layout-agrees");
    fs::create_dir_all(&dir).expect("временный каталог");
    let path = dir.join("big.lang");
    fs::write(&path, source).expect("программа записана");
    let mut tally = Tally::default();
    agree(&path, &mut tally);
    assert!(tally.faults.is_empty(), "{}", tally.faults.join("
"));
    assert_eq!((tally.checked, tally.skipped), (1, 0));
}

#[test]
fn the_model_and_the_machine_give_the_tag_one_width() {
    for count in [1, 2, 256, 257, 65_536, 65_537] {
        let mut shape = record("Many", Vec::new());
        shape.variants = (0..count)
            .map(|n| VariantCase {
                name: format!("V{n}"),
                field_names: Vec::new(),
                boxed: Vec::new(),
                forms: Vec::new(),
                payload_size: 0,
                fields: Vec::new(),
            })
            .collect();
        let machine = u64::from(lang_codegen::tag_bytes(&shape));
        assert_eq!(lang_check::tag_bytes(count), machine, "{count}");
    }
}
