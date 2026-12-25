#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Depth {
    Top,
    Inside,
}

pub const STRING_QUOTE: u8 = b'"';
pub const CHAR_QUOTE: u8 = b'\'';

pub const fn escape_codes(delimiter: u8) -> [u8; 256] {
    let mut codes = [0; 256];
    codes[b'"' as usize] = b'"';
    if delimiter == b'\'' {
        codes[b'\'' as usize] = b'\'';
    }
    codes[b'\\' as usize] = b'\\';
    codes[b'\n' as usize] = b'n';
    codes[b'\t' as usize] = b't';
    codes[b'\r' as usize] = b'r';
    codes[0] = b'0';
    codes[b'{' as usize] = b'{';
    codes[b'}' as usize] = b'}';
    codes
}

const STRING_CODES: [u8; 256] = escape_codes(b'"');
const CHAR_CODES: [u8; 256] = escape_codes(b'\'');

pub fn quoted(
    out: &mut String,
    chars: impl Iterator<Item = char>,
    quote: u8,
) {
    let codes = if quote == b'\'' {
        &CHAR_CODES
    } else {
        &STRING_CODES
    };
    out.push(char::from(quote));
    for c in chars {
        let code = if c.is_ascii() { codes[c as usize] } else { 0 };
        if code != 0 {
            out.push('\\');
            out.push(char::from(code));
        } else {
            out.push(c);
        }
    }
    out.push(char::from(quote));
}
