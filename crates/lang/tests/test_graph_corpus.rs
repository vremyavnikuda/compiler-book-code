use std::collections::BTreeSet;
use std::fs;
use std::path::Path;

use lang_diagnostics::Sink;
use lang_graph::{BlockId, Instr, Op, Part, Reg};

fn read_places(instr: &Instr) -> Vec<Reg> {
    let mut out = Vec::new();
    match instr {
        Instr::Set { op, .. } => match op {
            Op::Unary { value, .. }
            | Op::Present(value)
            | Op::Inside(value)
            | Op::Assert(value) => out.push(*value),
            Op::Binary { left, right, .. } => {
                out.push(*left);
                out.push(*right);
            }
            Op::Call { args, .. } => out.extend(args.iter().cloned()),
            Op::FnValue { captured, .. } => out.extend(captured),
            Op::CallValue { callee: base, args }
            | Op::MethodCall { base, args, .. } => {
                out.push(*base);
                out.extend(args.iter().cloned());
            }
            Op::Index { base, at } => {
                out.push(*base);
                out.push(*at);
            }
            Op::List(items) => {
                out.extend(items.iter().cloned())
            }
            Op::Join(pieces) => {
                for p in pieces {
                    if let lang_graph::Piece::Value(r) = p {
                        out.push(*r);
                    }
                }
            }
            Op::Arena { cap, site } => {
                out.push(*cap);
                out.push(*site);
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
            | Op::WriteThrough { ptr: base, path, value } => {
                out.push(*base);
                for p in path {
                    if let Part::Index(at) = p {
                        out.push(*at);
                    }
                }
                out.push(*value);
            }
            Op::Const(_) | Op::Load { .. } | Op::BeforeRun { .. } => {}
        },
        Instr::Store { value, .. } => out.push(*value),
    }
    out
}

fn contracts() -> (usize, usize) {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..")
        .join("..")
        .join("spec")
        .join("translated.txt");
    let Ok(text) = fs::read_to_string(&path) else {
        return (231, 0);
    };
    let got = |key: &str| -> usize {
        text.lines()
            .find_map(|l| l.strip_prefix(key))
            .and_then(|v| v.trim().parse().ok())
            .unwrap_or_else(|| panic!("в сводке нет `{key}`"))
    };
    (got("переводится функций:"), got("отказов перевода:"))
}

#[test]
fn places_stay_in_their_block_and_regions_agree_with_the_graph() {
    let dir = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("..")
        .join("..")
        .join("examples");
    let mut lowered = 0;
    let mut refused = 0;
    let mut crossings = 0;
    let mut faults = Vec::new();

    for entry in fs::read_dir(&dir).expect("каталог с примерами")
    {
        let path = entry.expect("файл").path();
        if path.extension().and_then(|e| e.to_str()) != Some("lang") {
            continue;
        }
        let shown = path.to_string_lossy().to_string();
        let mut sink = Sink::new();
        let (_, program) = lang::load(&shown, &mut sink);
        let Ok(program) = program else {
            continue;
        };
        let Some(prepared) = lang::prepare(&program, &mut sink) else {
            continue;
        };
        if sink.has_errors() {
            continue;
        }
        let name =
            path.file_name().unwrap().to_string_lossy().to_string();

        for r in lang::routines(&program) {
            let resolution = &prepared.checked.resolution;
            let function = r.kind == "function";
            let Ok(graph) = lang_graph::lower_body(
                r.kind, &r.name, r.body, resolution,
            ) else {
                refused += usize::from(function);
                continue;
            };
            lowered += usize::from(function);
            for (no, block) in graph.blocks.iter().enumerate() {
                let mut born: BTreeSet<Reg> = BTreeSet::new();
                for i in &block.instrs {
                    for r in read_places(i) {
                        if !born.contains(&r) {
                            faults.push(format!(
                                "{name}, {} блок {no}: r{} читается \
                                 не в своём блоке или до записи",
                                graph.name, r.0
                            ));
                        }
                    }
                    if let Instr::Set { dest, .. } = i {
                        if !born.insert(*dest) {
                            faults.push(format!(
                                "{name}, {} block {no}: r{} записано \
                                 дважды",
                                graph.name, dest.0
                            ));
                        }
                    }
                }

                for to in graph.after(BlockId(no as u32)) {
                    let there = graph.blocks[to.0 as usize].region;
                    let here = block.region;
                    if !graph.outlives(here, there)
                        && !graph.outlives(there, here)
                    {
                        faults.push(format!(
                            "{name}, {}: ребро {no} -> {} ведёт \
                             в чужую область",
                            graph.name, to.0
                        ));
                    }
                    if here != there {
                        crossings += 1;
                    }
                }
            }
        }
    }

    assert!(faults.is_empty(), "{}", faults.join("\n"));
    assert!(lowered > 0, "ни одна функция корпуса не перевелась");
    let (want_lowered, want_refused) = contracts();
    assert_eq!(
        (lowered, refused),
        (want_lowered, want_refused),
        "граница перевода сдвинулась: поправьте сводку"
    );
    assert!(crossings > 0, "ни одного края региона в корпусе");
    println!("переведено функций: {lowered}, отказов: {refused}");
}
