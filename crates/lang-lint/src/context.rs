use lang_diagnostics::SourceFile;
use lang_tree::{Program, Resolution};

use crate::Facts;

pub struct LintContext<'a> {
    pub program: &'a Program,
    pub resolution: &'a Resolution,
    pub facts: &'a Facts<'a>,
    pub files: &'a [SourceFile],
}
