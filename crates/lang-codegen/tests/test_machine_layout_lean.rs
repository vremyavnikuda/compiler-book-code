use std::io::{BufRead, BufReader, Write};
use std::path::PathBuf;
use std::process::{Command, Stdio};

use lang_codegen::{Form, Held, Inner, Kind, Shape, VariantCase, kind_size, offsets};

#[test]
fn machine_layout_geometry_matches_lean_model() {
    let int = Kind::Int { bits: 64, signed: true };
    let node_shape = Shape {
        name: "Node".into(),
        fields: vec![int, Kind::Handle, int],
        field_names: vec!["val".into(), "next".into(), "tag".into()],
        variants: vec![],
        payload_bytes: 0,
        forms: vec![
            Form::Int { bits: 64, signed: true },
            Form::Maybe(Box::new(Form::Record(0))),
            Form::Int { bits: 64, signed: true },
        ],
        boxed: vec![false, true, false],
        held: Held::Record(0, vec![Held::Flat, Held::Boxed(0), Held::Flat]),
    };
    let small_enum = Shape {
        name: "Small".into(),
        fields: vec![],
        field_names: vec![],
        variants: vec![
            VariantCase {
                name: "A".into(),
                fields: vec![],
                field_names: vec![],
                forms: vec![],
                boxed: vec![],
                payload_size: 0,
            },
            VariantCase {
                name: "B".into(),
                fields: vec![],
                field_names: vec![],
                forms: vec![],
                boxed: vec![],
                payload_size: 0,
            },
        ],
        payload_bytes: 12,
        forms: vec![],
        boxed: vec![],
        held: Held::Flat,
    };
    let wide_enum = Shape {
        name: "Wide".into(),
        fields: vec![],
        field_names: vec![],
        variants: (0..257)
            .map(|i| VariantCase {
                name: format!("V{i}"),
                fields: vec![],
                field_names: vec![],
                forms: vec![],
                boxed: vec![],
                payload_size: 0,
            })
            .collect(),
        payload_bytes: 4,
        forms: vec![],
        boxed: vec![],
        held: Held::Flat,
    };
    let shapes = [node_shape, small_enum, wide_enum];
    let shapes_wire = "R/i64,opt(rec:0),i64/0,1,0;V/2/12;V/257/4";

    let llvm_offsets = offsets(&shapes[0], &shapes)
        .expect("LLVM TargetData offsets");
    let rec_size = kind_size(Kind::Record(0), &shapes);
    assert_eq!(llvm_offsets, vec![0, 8, 16]);
    assert_eq!(rec_size, 24);

    let mut queries: Vec<(String, String)> = Vec::new();
    let nested_opt = Inner::from_kind(Kind::Maybe(Inner::Int { bits: 64, signed: true }))
        .expect("nested maybe");
    for (kind, wire) in [
        (Kind::Handle, "handle"),
        (Kind::Text, "text"),
        (Kind::Closure, "closure"),
        (Kind::Range, "range"),
        (Kind::View, "view"),
        (Kind::Decimal, "dec"),
        (Kind::Bool, "bool"),
        (Kind::Maybe(Inner::Bool), "opt(bool)"),
        (Kind::Maybe(Inner::Decimal), "opt(dec)"),
        (Kind::Maybe(nested_opt), "opt(opt(i64))"),
        (Kind::Record(0), "rec:0"),
        (Kind::Maybe(Inner::Record(0)), "opt(rec:0)"),
        (Kind::Variant(1), "var:1"),
        (Kind::Variant(2), "var:2"),
    ] {
        queries.push((
            format!("ML SIZE {shapes_wire} {wire}"),
            kind_size(kind, &shapes).to_string(),
        ));
    }
    let off_csv = llvm_offsets
        .iter()
        .map(u64::to_string)
        .collect::<Vec<_>>()
        .join(",");
    queries.push((
        format!("ML RECORD {shapes_wire} 0"),
        format!("{rec_size} {off_csv}"),
    ));

    for (field_idx, val_kind, val_wire, did_box) in [
        (1usize, Kind::Maybe(Inner::Record(0)), "opt(rec:0)", false),
        (1, Kind::Maybe(Inner::Record(0)), "opt(rec:0)", true),
        (2, int, "i64", false),
        (2, int, "i64", true),
        (5, int, "i64", false),
    ] {
        let in_bounds = field_idx < shapes[0].fields.len();
        let off = if in_bounds { llvm_offsets[field_idx] } else { 0 };
        let slot_b = if in_bounds {
            kind_size(shapes[0].fields[field_idx], &shapes)
        } else {
            0
        };
        let stored = if did_box { Kind::Handle } else { val_kind };
        let val_b = kind_size(stored, &shapes);
        let is_boxed = shapes[0].boxed.get(field_idx).copied().unwrap_or(false);
        let safe = in_bounds && (did_box == is_boxed) && val_b <= slot_b;
        queries.push((
            format!(
                "ML WRITE {shapes_wire} 0 {field_idx} {val_wire} {}",
                u8::from(did_box)
            ),
            format!("{off} {slot_b} {val_b} {}", u8::from(safe)),
        ));
    }

    let formal_dir = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../../formal");
    if !formal_dir.join("Formal/Diff.lean").is_file() {
        return;
    }
    let lake = std::env::var_os("USERPROFILE")
        .map(|h| PathBuf::from(h).join(".elan/bin/lake.exe"))
        .filter(|p| p.is_file())
        .unwrap_or_else(|| PathBuf::from("lake"));
    let Ok(mut child) = Command::new(&lake)
        .args(["--no-cache", "env", "lean", "--run", "Formal/Diff.lean"])
        .current_dir(&formal_dir)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::inherit())
        .spawn()
    else {
        return;
    };
    let mut stdin = child.stdin.take().unwrap();
    let mut stdout = BufReader::new(child.stdout.take().unwrap());
    for (query, expected) in &queries {
        writeln!(stdin, "{query}").unwrap();
        stdin.flush().unwrap();
        let mut line = String::new();
        stdout.read_line(&mut line).unwrap();
        assert_eq!(line.trim_end(), expected, "query: {query}");
    }
    drop(stdin);
    let status = child.wait().unwrap();
    assert!(status.success(), "Lean Diff.lean exited with {status}");
}
