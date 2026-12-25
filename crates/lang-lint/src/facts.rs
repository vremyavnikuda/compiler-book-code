use lang_check::{CheckArtifact, Ty};
use lang_diagnostics::Span;

pub struct Facts<'a> {
    artifact: &'a CheckArtifact,
}

impl<'a> Facts<'a> {
    pub fn new(artifact: &'a CheckArtifact) -> Facts<'a> {
        Facts { artifact }
    }

    pub fn ty(&self, span: Span) -> Option<&Ty> {
        self.artifact
            .types
            .get(&(span.file, span.start, span.end))
    }

    pub fn is_absence(&self, span: Span) -> bool {
        matches!(self.ty(span), Some(Ty::Optional(_)))
    }
}
