use std::fmt;
use std::path::Path;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReadProblem {
    Missing,
    Unreadable,
    NotUtf8,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct ReadError {
    pub problem: ReadProblem,
    pub message: String,
}

impl fmt::Display for ReadError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(&self.message)
    }
}

pub fn read_source(path: &Path) -> Result<String, ReadError> {
    let shown = path.display().to_string().replace('\\', "/");
    let bytes = std::fs::read(path).map_err(|why| ReadError {
        problem: if why.kind() == std::io::ErrorKind::NotFound {
            ReadProblem::Missing
        } else {
            ReadProblem::Unreadable
        },
        message: format!("cannot read {shown}: {why}"),
    })?;
    String::from_utf8(bytes).map_err(|error| {
        let byte = error.utf8_error().valid_up_to();
        ReadError {
            problem: ReadProblem::NotUtf8,
            message: format!(
                "file {shown} is not UTF-8: byte {byte}, zero-based"
            ),
        }
    })
}

const STD: &[(&str, &str)] = &[
    ("std/io.lang", include_str!("../../../std/io.lang")),
    ("std/text.lang", include_str!("../../../std/text.lang")),
    ("std/parse.lang", include_str!("../../../std/parse.lang")),
    ("std/math.lang", include_str!("../../../std/math.lang")),
    ("std/list.lang", include_str!("../../../std/list.lang")),
    ("std/pool.lang", include_str!("../../../std/pool.lang")),
];

pub fn read_module(path: &Path) -> Result<String, ReadError> {
    if !path.starts_with("std") {
        return read_source(path);
    }
    let shown = path.display().to_string().replace('\\', "/");
    match STD.iter().find(|(file, _)| *file == shown) {
        Some((_, text)) => Ok(text.to_string()),
        None => Err(ReadError {
            problem: ReadProblem::Missing,
            message: format!("`std` has no module {shown}"),
        }),
    }
}

pub fn has_standard_module(path: &[String]) -> bool {
    STD.iter().any(|(name, _)| {
        let Some(stem) = name.strip_suffix(".lang") else {
            return false;
        };
        stem.split('/').eq(path.iter().map(String::as_str))
    })
}
