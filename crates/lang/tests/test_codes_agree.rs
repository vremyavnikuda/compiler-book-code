#[test]
fn runtime_codes_are_the_registry_codes() {
    use lang_diagnostics::codes;
    assert_eq!(lang_trap::HALT_CODE, codes::I1003.text());
    assert_eq!(lang_trap::BAD_SITE_CODE, codes::I1002.text());
}

#[test]
fn machine_code_counts_the_same_frames() {
    assert_eq!(lang_codegen::CALL_DEPTH, lang_interp::MAX_CALL_DEPTH);
}

fn sources(dir: &std::path::Path, out: &mut Vec<String>) {
    let Ok(entries) = std::fs::read_dir(dir) else {
        return;
    };
    for entry in entries.flatten() {
        let path = entry.path();
        let name = path.file_name().and_then(|n| n.to_str());
        if path.is_dir() {
            if !matches!(name, Some("target" | "tests")) {
                sources(&path, out);
            }
        } else if path.extension().is_some_and(|e| e == "rs") {
            let shown = path.to_string_lossy().replace('\\', "/");
            if shown.contains("lang-diagnostics/src/") {
                continue;
            }
            if let Ok(text) = std::fs::read_to_string(&path) {
                out.push(text);
            }
        }
    }
}

#[test]
fn every_active_code_is_said_somewhere() {
    let crates = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("каталог крейтов")
        .to_path_buf();
    let mut texts = Vec::new();
    sources(&crates, &mut texts);
    for code in lang_diagnostics::codes::ALL {
        let named = format!("codes::{code}");
        let quoted = format!("\"{code}\"");
        let said = texts.iter().any(|text| {
            text.contains(&named) || text.contains(&quoted)
        });
        assert!(said, "код {code} заведён, но не выдаётся нигде");
    }
}
