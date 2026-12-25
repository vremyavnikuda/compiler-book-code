use lang_diagnostics::{Sink, SourceFile};

fn said(src: &str) -> Vec<String> {
    let mut sink = Sink::new();
    let file = SourceFile::new(0, "проба", src);
    let tokens = lang_lexer::Lexer::new(&file, &mut sink).tokenize();
    let program = lang_parser::parse(tokens, &mut sink);
    lang_check::check(&program, &mut sink);
    assert!(!sink.has_errors(), "{:?}", sink.diagnostics());
    let mut out = Vec::new();
    lang_interp::run(&program, &mut out).expect("без аварий");
    out
}

#[test]
fn bytes_and_scalars_are_counted_on_the_text() {
    let out = said(
        "main() {
            s as string = \"AЖ💡\\0\";
            v as Ref<string> = s.ref();
            print(utf8_byte_len(v));
            print(utf8_char_at(v, 0).or('?'));
            print(utf8_char_at(v, 1).or('?'));
            print(utf8_char_at(v, 3).or('?'));
            print(utf8_char_at(v, 2).or('?'));
            print(utf8_char_at(v, 8).or('?'));
            print(utf8_char_at(v, -1).or('?'));
            print(utf8_byte_at(v, 2).or(0));
            print(utf8_byte_at(v, 7).or(1));
        }",
    );
    assert_eq!(
        out,
        ["8", "A", "Ж", "💡", "?", "?", "?", "150", "0"]
    );
}

#[test]
fn from_bytes_moves_the_list_and_rejects_bad_utf8() {
    let out = said(
        "main() {
            ok as List<u8> = [65, 208, 150];
            s as string = utf8_from_bytes(ok).or(\"bad\");
            print(s);
            empty as List<u8> = [];
            e as string = utf8_from_bytes(empty).or(\"bad\");
            print(\"[{e}]\");
            bad as List<u8> = [237, 160, 128];
            b as string = utf8_from_bytes(bad).or(\"rejected\");
            print(b);
            p as List<u8> = [65, 208, 150, 240, 159, 146, 161, 0];
            t as string = utf8_from_bytes(p).or(\"bad\");
            view as Ref<string> = t.ref();
            print(utf8_char_at(view, 7).or('?') == '\\0');
            print(t.len());
        }",
    );
    assert_eq!(out, ["AЖ", "[]", "rejected", "true", "4"]);
}
