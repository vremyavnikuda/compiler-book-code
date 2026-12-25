use std::path::{Path, PathBuf};
use std::process::Command;

#[test]
fn the_library_exports_exactly_the_promised_names() {
    let Some(library) = built_library() else {
        assert!(
            std::env::var("LANG_BOOK_GATE").is_err(),
            "библиотеки нет, а свод требует проверенных имён"
        );
        eprintln!("библиотеки нет: имена не проверены");
        return;
    };
    let Some(tool) = reader() else {
        eprintln!("llvm-nm не найден: имена не проверены");
        return;
    };
    let out = Command::new(tool)
        .arg("--defined-only")
        .arg(&library)
        .output()
        .expect("llvm-nm запускается");
    let shown = String::from_utf8_lossy(&out.stdout);
    let defined: Vec<&str> = shown
        .lines()
        .filter_map(|line| line.strip_prefix("00000000 T "))
        .collect();
    for name in [
        "lang_alloc",
        "lang_free",
        "lang_trap",
        "lang_trap_because",
        "lang_write_int",
        "lang_write_text",
        "lang_float_text",
        "lang_read_line",
        "lang_utf8_char_at",
        "lang_utf8_from_bytes",
        "lang_parse_f64",
        "lang_read_byte",
        "lang_read_char",
        "lang_write_err",
        "lang_cell_open",
        "lang_cell_get",
        "lang_cell_close",
    ] {
        let shipped = defined.contains(&name);
        assert!(shipped, "{name} не вывезен:\n{shown}");
    }
    let ours: Vec<&&str> =
        defined.iter().filter(|n| n.starts_with("lang_")).collect();
    assert_eq!(ours.len(), 17, "{ours:?}");
}

fn built_library() -> Option<PathBuf> {
    let me = std::env::current_exe().ok()?;
    me.ancestors().skip(1).find_map(|dir| {
        ["lang_runtime.lib", "liblang_runtime.a"]
            .iter()
            .map(|name| dir.join(name))
            .find(|path| path.exists())
    })
}

fn reader() -> Option<PathBuf> {
    let prefix = std::env::var("LLVM_SYS_211_PREFIX").ok()?;
    let tool = Path::new(&prefix).join("bin").join("llvm-nm.exe");
    tool.exists().then_some(tool)
}
