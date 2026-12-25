use std::io::Write;
use std::process::{Command, Stdio};

use lang_codegen::{Kind, Signature, declarations};

fn signature(name: &str, params: &[Kind], result: Kind) -> Signature {
    Signature {
        name: name.to_string(),
        params: params.to_vec(),
        result,
    }
}

#[test]
fn a_signature_becomes_a_declaration_with_the_declared_widths() {
    let text = declarations(
        "proba",
        &[
            signature(
                "twice",
                &[Kind::Int {
                    bits: 64,
                    signed: true,
                }],
                Kind::Int {
                    bits: 64,
                    signed: true,
                },
            ),
            signature(
                "fits",
                &[Kind::Int {
                    bits: 32,
                    signed: true,
                }],
                Kind::Bool,
            ),
            signature("tell", &[], Kind::Unit),
        ],
        &[],
    )
    .expect("подписи складываются");

    assert!(text.contains("declare i64 @twice(i64)"), "{text}");
    assert!(text.contains("declare i1 @fits(i32)"), "{text}");
    assert!(text.contains("declare void @tell()"), "{text}");
}

#[test]
fn a_kind_without_a_layout_refuses_instead_of_guessing() {
    let refused = declarations(
        "proba",
        &[signature(
            "take",
            &[Kind::Other],
            Kind::Int {
                bits: 64,
                signed: true,
            },
        )],
        &[],
    )
    .expect_err("довод без раскладки");
    assert_eq!(refused.name, "take");
    assert!(refused.why.contains("argument 1"), "{refused:?}");

    let refused = declarations(
        "proba",
        &[signature("give", &[], Kind::Other)],
        &[],
    )
    .expect_err("возвращаемое без раскладки");
    assert!(refused.why.contains("the result type"), "{refused:?}");
}

#[test]
fn the_module_is_valid_ir_by_llvm_s_own_judgement() {
    let text = declarations(
        "proba",
        &[signature(
            "twice",
            &[Kind::Int {
                bits: 64,
                signed: true,
            }],
            Kind::Int {
                bits: 64,
                signed: true,
            },
        )],
        &[],
    )
    .expect("подписи складываются");

    let tool = assembler()
        .expect("llvm-as не найден: правильность IR не проверена");
    let mut child = Command::new(tool)
        .args(["-disable-output", "-"])
        .stdin(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("llvm-as запускается");
    child.stdin.take().unwrap().write_all(text.as_bytes()).unwrap();
    let out = child.wait_with_output().unwrap();
    assert!(
        out.status.success(),
        "{}",
        String::from_utf8_lossy(&out.stderr)
    );
}

fn assembler() -> Option<std::path::PathBuf> {
    let prefix = std::env::var("LLVM_SYS_211_PREFIX").ok()?;
    let tool = std::path::Path::new(&prefix)
        .join("bin")
        .join(format!(
            "llvm-as{}",
            std::env::consts::EXE_SUFFIX
        ));
    tool.exists().then_some(tool)
}
