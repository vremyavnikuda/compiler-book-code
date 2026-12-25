pub type FileId = u32;

pub struct SourceFile {
    pub id: FileId,
    pub name: String,
    pub src: String,
    line_starts: Vec<u32>,
}

impl SourceFile {
    pub fn new(
        id: FileId,
        name: impl Into<String>,
        src: impl Into<String>,
    ) -> SourceFile {
        let src: String = src.into();
        let src =
            src.strip_prefix('\u{FEFF}').unwrap_or(&src).to_string();
        let line_starts = line_starts(&src);
        SourceFile {
            id,
            name: name.into(),
            src,
            line_starts,
        }
    }

    pub fn line_text(&self, line: u32) -> Option<&str> {
        let i = line.checked_sub(1)? as usize;
        let start = *self.line_starts.get(i)? as usize;
        let end =
            self.line_starts
                .get(i + 1)
                .copied()
                .unwrap_or(self.src.len() as u32) as usize;
        let text = &self.src[start..end];
        let text = text.strip_suffix('\n').unwrap_or(text);
        Some(text.strip_suffix('\r').unwrap_or(text))
    }

    pub fn line_col(&self, offset: u32) -> (u32, u32) {
        let mut offset = offset.min(self.src.len() as u32) as usize;
        while offset > 0 && !self.src.is_char_boundary(offset) {
            offset -= 1;
        }
        let offset = offset as u32;
        let line = match self.line_starts.binary_search(&offset) {
            Ok(i) => i,
            Err(i) => i - 1,
        };
        let start = self.line_starts[line] as usize;
        let col = self.src[start..offset as usize].chars().count() + 1;
        (line as u32 + 1, col as u32)
    }
}

fn line_starts(src: &str) -> Vec<u32> {
    let mut starts = vec![0u32];
    for (i, b) in src.bytes().enumerate() {
        if b == b'\n' {
            starts.push((i + 1) as u32);
        }
    }
    starts
}

#[cfg(test)]
mod tests {
    use super::*;

    fn f(src: &str) -> SourceFile {
        SourceFile::new(0, "проба", src)
    }

    #[test]
    fn bom_stripped_only_at_start() {
        assert_eq!(f("\u{FEFF}main").src, "main");
        assert_eq!(f("a\u{FEFF}b").src, "a\u{FEFF}b");
    }

    #[test]
    fn crlf_is_one_line_break() {
        let file = f("a\r\nb");
        assert_eq!(file.line_col(3), (2, 1));
    }

    #[test]
    fn carriage_return_not_in_line_text() {
        assert_eq!(f("a\r\nb").line_text(1), Some("a"));
        assert_eq!(f("a\nb").line_text(1), Some("a"));
    }

    #[test]
    fn lone_carriage_return_is_not_a_break() {
        let file = f("a\rb");
        assert_eq!(file.line_col(2), (1, 3));
    }

    #[test]
    fn column_counted_in_chars() {
        let file = f("привет x");
        let offset = "привет ".len() as u32;
        assert_eq!(file.line_col(offset), (1, 8));
    }

    #[test]
    fn crlf_branch_would_be_dead_code() {
        fn with_crlf_branch(src: &str) -> Vec<u32> {
            let mut starts = vec![0u32];
            let b = src.as_bytes();
            let mut i = 0;
            while i < b.len() {
                if b[i] == b'\n' {
                    starts.push((i + 1) as u32);
                    i += 1;
                } else if b[i] == b'\r' && b.get(i + 1) == Some(&b'\n')
                {
                    starts.push((i + 2) as u32);
                    i += 2;
                } else {
                    i += 1;
                }
            }
            starts
        }
        for src in [
            "", "a", "a\nb", "a\r\nb", "a\rb", "a\r\r\nb", "a\n\r\nb",
            "\r\n\r\n",
        ] {
            assert_eq!(
                line_starts(src),
                with_crlf_branch(src),
                "разошлись на {src:?}"
            );
        }
    }

    #[test]
    fn offset_inside_a_letter_does_not_panic() {
        let f = SourceFile::new(0, "проба", "привет");
        assert_eq!(f.line_col(1), (1, 1));
        assert_eq!(f.line_col(3), (1, 2));
    }

    #[test]
    fn the_zeroth_line_is_nothing_in_both_builds() {
        let file = SourceFile::new(0, "a.lang", "раз\nдва\n");
        assert_eq!(file.line_text(0), None);
        assert_eq!(file.line_text(1), Some("раз"));
        assert_eq!(file.line_text(2), Some("два"));
        assert_eq!(file.line_text(3), Some(""));
        assert_eq!(file.line_text(4), None);
    }
}
