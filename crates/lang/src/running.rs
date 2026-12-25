use std::path::{Path, PathBuf};

use lang_codegen::Ungenerated;
use lang_diagnostics::SourceFile;
use lang_check::CheckArtifact;
use lang_tree::Program;

fn runtime() -> [(&'static str, usize); 17] {
    [
        ("lang_alloc", lang_runtime::lang_alloc as *const () as usize),
        ("lang_free", lang_runtime::lang_free as *const () as usize),
        ("lang_trap", lang_runtime::lang_trap as *const () as usize),
        (
            "lang_trap_because",
            lang_runtime::lang_trap_because as *const () as usize,
        ),
        (
            "lang_write_int",
            lang_runtime::lang_write_int as *const () as usize,
        ),
        (
            "lang_write_text",
            lang_runtime::lang_write_text as *const () as usize,
        ),
        (
            "lang_float_text",
            lang_runtime::lang_float_text as *const () as usize,
        ),
        (
            "lang_read_line",
            lang_runtime::lang_read_line as *const () as usize,
        ),
        (
            "lang_utf8_char_at",
            lang_runtime::lang_utf8_char_at as *const () as usize,
        ),
        (
            "lang_utf8_from_bytes",
            lang_runtime::lang_utf8_from_bytes as *const () as usize,
        ),
        (
            "lang_parse_f64",
            lang_runtime::lang_parse_f64 as *const () as usize,
        ),
        (
            "lang_read_byte",
            lang_runtime::lang_read_byte as *const () as usize,
        ),
        (
            "lang_read_char",
            lang_runtime::lang_read_char as *const () as usize,
        ),
        (
            "lang_write_err",
            lang_runtime::lang_write_err as *const () as usize,
        ),
        (
            "lang_cell_open",
            lang_runtime::lang_cell_open as *const () as usize,
        ),
        (
            "lang_cell_get",
            lang_runtime::lang_cell_get as *const () as usize,
        ),
        (
            "lang_cell_close",
            lang_runtime::lang_cell_close as *const () as usize,
        ),
    ]
}

pub fn run_native_before(
    unit: &str,
    program: &Program,
    checked: &CheckArtifact,
    files: &[SourceFile],
    before_run: impl FnOnce(),
) -> Result<(), Ungenerated> {
    let (signatures, ready, skipped, shapes) =
        crate::assembled(program, checked);
    let bodies = crate::borrowed(&ready, &shapes);
    let texts = crate::file_texts(files);
    let sites = crate::planned(checked);
    let before = lang_runtime::outstanding();
    no_stale_cells()?;
    let ran = lang_codegen::jit_before(
        unit,
        &signatures,
        &bodies,
        &runtime(),
        &texts,
        &sites,
        &shapes,
        before_run,
    )
    .map_err(|why| crate::explained(why, &skipped));
    after_run(before)?;
    ran
}

fn left_open(why: String) -> Ungenerated {
    Ungenerated {
        name: "main".to_string(),
        why,
        kind: lang_codegen::Refusal::Internal,
        at: None,
    }
}

fn no_stale_cells() -> Result<(), Ungenerated> {
    let stale = lang_runtime::live_cells();
    if stale == 0 {
        return Ok(());
    }
    lang_runtime::reset_cells();
    Err(left_open(format!(
        "machine code left {stale} cells open at exit"
    )))
}

fn after_run(before: usize) -> Result<(), Ungenerated> {
    let after = lang_runtime::outstanding();
    let live = lang_runtime::live_cells();
    lang_runtime::reset_cells();
    if after > before {
        let left = after - before;
        return Err(left_open(format!(
            "machine code left {left} blocks unfreed at exit"
        )));
    }
    if live > 0 {
        return Err(left_open(format!(
            "machine code left {live} cells open at exit"
        )));
    }
    Ok(())
}

pub fn run_native(
    unit: &str,
    program: &Program,
    checked: &CheckArtifact,
    files: &[SourceFile],
) -> Result<(), Ungenerated> {
    run_native_before(unit, program, checked, files, || {})
}

pub fn write_object(
    unit: &str,
    program: &Program,
    checked: &CheckArtifact,
    where_to: &Path,
    files: &[SourceFile],
) -> Result<(), Ungenerated> {
    let (signatures, ready, skipped, shapes) =
        crate::assembled(program, checked);
    let bodies = crate::borrowed(&ready, &shapes);
    let texts = crate::file_texts(files);
    let sites = crate::planned(checked);
    lang_codegen::object(
        unit,
        &signatures,
        &bodies,
        where_to,
        &texts,
        &sites,
        &shapes,
    )
    .map_err(|why| crate::explained(why, &skipped))
}

#[derive(Debug)]
pub enum BuildError {
    Refused(Ungenerated),
    Missing { what: String, fix: String },
    Linker(String),
}

pub fn build_executable(
    unit: &str,
    program: &Program,
    checked: &CheckArtifact,
    files: &[SourceFile],
    where_to: &Path,
) -> Result<(), BuildError> {
    let object = scratch_object(where_to);
    let linked = write_object(unit, program, checked, &object, files)
        .map_err(BuildError::Refused)
            .and_then(|()| link(&object, where_to));
    let _ = std::fs::remove_file(&object);
    linked
}

fn scratch_object(exe: &Path) -> PathBuf {
    let mut name = exe.file_stem().unwrap_or_default().to_os_string();
    name.push(format!(".{}.o", std::process::id()));
    exe.with_file_name(name)
}

#[cfg(all(windows, target_env = "msvc"))]
use msvc::link;

#[cfg(not(all(windows, target_env = "msvc")))]
fn link(_object: &Path, _exe: &Path) -> Result<(), BuildError> {
    Err(BuildError::Missing {
        what: "`lang build` links only on the Windows MSVC target"
            .to_string(),
        fix: "this compiler was built for another target".to_string(),
    })
}

#[cfg(all(windows, target_env = "msvc"))]
mod msvc {
    use std::ffi::OsString;
    use std::path::{Path, PathBuf};
    use std::process::Command;

    use super::BuildError;

    const STUDIO: &str =
        r"C:\Program Files\Microsoft Visual Studio\2022";
    const KITS: &str = r"C:\Program Files (x86)\Windows Kits\10\Lib";
    const TOOLS: &str = r"VC\Tools\MSVC";
    const LINKER: &str = r"bin\Hostx64\x64\link.exe";
    const LIBRARIES: &str = r"lib\x64";
    const RUNTIME: &str = "lang_runtime.lib";

    const SYSTEM: [&str; 9] = [
        "libcmt.lib",
        "libvcruntime.lib",
        "libucrt.lib",
        "kernel32.lib",
        "ntdll.lib",
        "ws2_32.lib",
        "userenv.lib",
        "advapi32.lib",
        "synchronization.lib",
    ];

    const STACK: &str = "/STACK:67108864";

    struct Toolchain {
        linker: PathBuf,
        libraries: [PathBuf; 3],
    }

    pub(super) fn link(
        object: &Path,
        exe: &Path,
    ) -> Result<(), BuildError> {
        let tools = toolchain(Path::new(STUDIO), Path::new(KITS))?;
        let runtime = static_library()?;
        let mut out = OsString::from("/OUT:");
        out.push(exe);
        let paths = tools.libraries.iter().map(|dir| {
            let mut path = OsString::from("/LIBPATH:");
            path.push(dir);
            path
        });
        let ran = Command::new(&tools.linker)
            .args(["/NOLOGO", "/MACHINE:X64", "/SUBSYSTEM:CONSOLE"])
            .arg(STACK)
            .arg(out)
            .arg(object)
            .arg(runtime)
            .args(SYSTEM)
            .args(paths)
            .output()
            .map_err(|why| {
                let linker = tools.linker.display();
                missing(
                    format!("`{linker}` did not start: {why}"),
                    "repair the C++ tools of Visual Studio",
                )
            })?;
        if ran.status.success() {
            return Ok(());
        }
        let said = format!(
            "{}{}",
            String::from_utf8_lossy(&ran.stdout),
            String::from_utf8_lossy(&ran.stderr)
        );
        Err(BuildError::Linker(format!(
            "the linker failed ({}):\n{}",
            ran.status,
            said.replace("\r\n", "\n").trim_end()
        )))
    }

    fn missing(what: String, fix: &str) -> BuildError {
        BuildError::Missing {
            what,
            fix: fix.to_string(),
        }
    }

    fn static_library() -> Result<PathBuf, BuildError> {
        let exe = std::env::current_exe().unwrap_or_default();
        let dir = exe.parent().unwrap_or(Path::new(""));
        dir.ancestors()
            .flat_map(|up| {
                [up.join("deps").join(RUNTIME), up.join(RUNTIME)]
            })
            .find(|path| path.is_file())
            .ok_or_else(|| {
                let dir = dir.display();
                missing(
                    format!("no `{RUNTIME}` beside `lang` in `{dir}`"),
                    "`cargo build` in its workspace puts it there",
                )
            })
    }

    fn toolchain(
        studio: &Path,
        kits: &Path,
    ) -> Result<Toolchain, BuildError> {
        let versions = inside(studio)
            .iter()
            .flat_map(|edition| inside(&edition.join(TOOLS)))
            .collect();
        let c_library = Path::new(LIBRARIES).join("libcmt.lib");
        let tools = newest(versions, &[Path::new(LINKER), &c_library])
            .ok_or_else(|| {
                missing(
                    format!("no linker under `{}`", studio.display()),
                    "install Visual Studio 2022 with the C++ tools \
                     and a Windows SDK",
                )
            })?;
        let system = Path::new(r"um\x64");
        let c_runtime = Path::new(r"ucrt\x64");
        let sdk = newest(
            inside(kits),
            &[
                &system.join("kernel32.lib"),
                &c_runtime.join("libucrt.lib"),
            ],
        )
        .ok_or_else(|| {
            missing(
                format!("no Windows SDK under `{}`", kits.display()),
                "install a Windows SDK with the C++ tools of Visual \
                 Studio",
            )
        })?;
        Ok(Toolchain {
            linker: tools.join(LINKER),
            libraries: [
                tools.join(LIBRARIES),
                sdk.join(system),
                sdk.join(c_runtime),
            ],
        })
    }

    fn inside(dir: &Path) -> Vec<PathBuf> {
        match std::fs::read_dir(dir) {
            Ok(entries) => {
                entries.flatten().map(|e| e.path()).collect()
            }
            Err(_) => Vec::new(),
        }
    }

    fn newest(
        dirs: Vec<PathBuf>,
        needed: &[&Path],
    ) -> Option<PathBuf> {
        dirs.into_iter()
            .filter(|dir| needed.iter().all(|f| dir.join(f).is_file()))
            .filter_map(|dir| Some((version(&dir)?, dir)))
            .max()
            .map(|(_, dir)| dir)
    }

    fn version(dir: &Path) -> Option<Vec<u32>> {
        let name = dir.file_name()?.to_str()?;
        name.split('.').map(|part| part.parse().ok()).collect()
    }

    #[cfg(test)]
    mod tests {
        use super::*;

        const FULL_TOOLS: [&str; 2] =
            [r"bin\Hostx64\x64\link.exe", r"lib\x64\libcmt.lib"];
        const FULL_SDK: [&str; 2] =
            [r"um\x64\kernel32.lib", r"ucrt\x64\libucrt.lib"];

        fn planted(root: &Path, files: &[&str]) {
            for file in files {
                let path = root.join(file);
                let dir = path.parent().unwrap();
                std::fs::create_dir_all(dir).unwrap();
                std::fs::write(&path, "").unwrap();
            }
        }

        fn scratch(name: &str) -> PathBuf {
            let dir = std::env::temp_dir().join(format!(
                "lang-tools-{name}-{}",
                std::process::id()
            ));
            let _ = std::fs::remove_dir_all(&dir);
            std::fs::create_dir_all(&dir).unwrap();
            dir
        }

        #[test]
        fn the_newest_version_wins_by_number_in_every_edition() {
            let root = scratch("newest");
            let studio = root.join("studio");
            let kits = root.join("kits");
            let msvc = |edition: &str, no: &str| {
                studio.join(edition).join(TOOLS).join(no)
            };
            planted(&msvc("Zeta", "14.9.1"), &FULL_TOOLS);
            planted(&msvc("Alpha", "14.44.2"), &FULL_TOOLS);
            planted(&msvc("Alpha", "14.50.1"), &FULL_TOOLS[..1]);
            planted(&kits.join("10.0.9.0"), &FULL_SDK);
            planted(&kits.join("10.0.26100.0"), &FULL_SDK);
            planted(&kits.join("wdf"), &FULL_SDK);
            let found = toolchain(&studio, &kits).ok().unwrap();
            assert_eq!(
                found.linker,
                msvc("Alpha", "14.44.2").join(LINKER)
            );
            let sdk = kits.join("10.0.26100.0");
            assert_eq!(found.libraries[1], sdk.join(r"um\x64"));
            assert_eq!(found.libraries[2], sdk.join(r"ucrt\x64"));
            std::fs::remove_dir_all(&root).ok();
        }

        #[test]
        fn what_is_missing_is_named_with_what_to_install() {
            let root = scratch("missing");
            let studio = root.join("studio");
            let kits = root.join("kits");
            let said = toolchain(&studio, &kits).err().unwrap();
            let said = format!("{said:?}");
            assert!(said.contains("no linker"), "{said}");
            assert!(said.contains("Visual Studio 2022"), "{said}");
            let tools =
                studio.join("Any").join(TOOLS).join("14.44.1");
            planted(&tools, &FULL_TOOLS);
            let said = toolchain(&studio, &kits).err().unwrap();
            let said = format!("{said:?}");
            assert!(said.contains("no Windows SDK"), "{said}");
            std::fs::remove_dir_all(&root).ok();
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_runtime_table_names_the_contract() {
        let names: Vec<&str> =
            runtime().iter().map(|(name, _)| *name).collect();
        assert_eq!(names, lang_codegen::RUNTIME);
    }

    #[test]
    fn a_stale_cell_is_named_before_the_table_is_cleared() {
        lang_runtime::reset_cells();
        let addr = lang_runtime::lang_cell_open(16 as *mut u8);
        assert!(lang_runtime::live_cells() > 0);
        let said = no_stale_cells().expect_err("ячейка осталась");
        assert_eq!(said.kind, lang_codegen::Refusal::Internal);
        assert!(said.why.contains("cells open"), "{said:?}");
        assert_eq!(lang_runtime::live_cells(), 0);
        assert!(lang_runtime::lang_cell_get(addr).is_null());
        no_stale_cells().expect("пустая таблица");
    }
}
