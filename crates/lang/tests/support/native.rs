use std::path::{Path, PathBuf};
use std::process::{Command, Stdio};
use std::sync::OnceLock;

#[allow(dead_code)]
pub fn ensure_runtime(dir: &Path, name: &str) -> PathBuf {
    let path = dir.join(name);
    if path.exists() {
        return path;
    }
    static BUILT: OnceLock<()> = OnceLock::new();
    BUILT.get_or_init(|| {
        if path.exists() {
            return;
        }
        let manifest = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../Cargo.toml");
        let mut cmd = Command::new(env!("CARGO"));
        cmd.args(["build", "-p", "lang-runtime", "--manifest-path"])
            .arg(&manifest);
        if let Some(target_dir) = dir.parent() {
            cmd.arg("--target-dir").arg(target_dir);
        }
        if dir.file_name().is_some_and(|n| n == "release") {
            cmd.arg("--release");
        }
        let built = cmd
            .stdin(Stdio::null())
            .output()
            .expect("cargo собирает lang-runtime");
        assert!(
            built.status.success(),
            "{}",
            String::from_utf8_lossy(&built.stderr)
        );
    });
    path
}

#[allow(dead_code)]
pub fn build_native(source: &Path) -> PathBuf {
    #[cfg(target_os = "linux")]
    let action = "object";
    #[cfg(not(target_os = "linux"))]
    let action = "build";

    let built = Command::new(env!("CARGO_BIN_EXE_lang"))
        .arg(action)
        .arg(source)
        .stdin(Stdio::null())
        .output()
        .unwrap();
    assert!(built.status.success(), "{action}: {built:?}");

    let exe = source.with_extension(std::env::consts::EXE_EXTENSION);
    #[cfg(target_os = "linux")]
    link_elf(&source.with_extension("o"), &exe);
    exe
}

#[cfg(target_os = "linux")]
pub fn link_elf(object: &Path, exe: &Path) {
    let dir = Path::new(env!("CARGO_BIN_EXE_lang")).parent().unwrap();
    let runtime = ensure_runtime(dir, "liblang_runtime.a");
    let linked = Command::new("cc")
        .arg("-no-pie")
        .arg(object)
        .arg(runtime)
        .args(["-lm", "-lpthread", "-ldl", "-o"])
        .arg(exe)
        .output()
        .expect("компоновщик запускается");
    assert!(
        linked.status.success(),
        "{}",
        String::from_utf8_lossy(&linked.stderr)
    );
}
