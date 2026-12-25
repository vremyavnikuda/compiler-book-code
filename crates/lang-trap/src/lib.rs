use std::mem::size_of;

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum Channel {
    Cause,
    Trap,
    Both,
}

impl Channel {
    pub fn is_cause(self) -> bool {
        matches!(self, Channel::Cause | Channel::Both)
    }

    pub fn is_trap(self) -> bool {
        matches!(self, Channel::Trap | Channel::Both)
    }
}

macro_rules! reasons {
    ($($variant:ident = (
        $id:literal, $code:literal, $channel:ident
    ),)*) => {
        #[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
        pub enum Reason {
            $($variant,)*
        }

        impl Reason {
            pub const ALL: &[Reason] = &[$(Reason::$variant,)*];

            pub const fn id(self) -> &'static str {
                match self {
                    $(Reason::$variant => $id,)*
                }
            }

            pub const fn code(self) -> u16 {
                match self {
                    $(Reason::$variant => $code,)*
                }
            }

            pub const fn name(self) -> &'static str {
                match self {
                    $(Reason::$variant => stringify!($variant),)*
                }
            }

            pub const fn channel(self) -> Channel {
                match self {
                    $(Reason::$variant => Channel::$channel,)*
                }
            }

            pub fn from_code(code: u16) -> Option<Reason> {
                Reason::ALL.iter().copied().find(|r| r.code() == code)
            }
        }
    };
}

reasons! {
    ArithmeticOverflow = ("R1001", 1001, Both),
    DivisionByZero = ("R1002", 1002, Both),
    StackLimitExceeded = ("R1003", 1003, Trap),
    IndexOutOfBounds = ("R1004", 1004, Both),
    KeyNotFound = ("R1005", 1005, Both),
    ArenaExhausted = ("R1006", 1006, Trap),
    EscapedArena = ("R1007", 1007, Trap),
    CellBusy = ("R1008", 1008, Trap),
    CellStopped = ("R1009", 1009, Trap),
    CollectionModifiedDuringIteration = ("R1010", 1010, Trap),
    ArenaSizeUnknown = ("R1011", 1011, Trap),
    Rejected = ("R1012", 1012, Cause),
    NotFound = ("R1014", 1014, Cause),
    ExpectationFailed = ("R1015", 1015, Trap),
    AssertionFailed = ("R1016", 1016, Trap),
    EndOfInput = ("R1017", 1017, Cause),
    LineTooLong = ("R1018", 1018, Cause),
    NotUtf8 = ("R1019", 1019, Cause),
    ContractUnmet = ("R1020", 1020, Cause),
    FieldUnset = ("R1021", 1021, Cause),
    LetGo = ("R1022", 1022, Cause),
    StaleHandle = ("R1023", 1023, Cause),
}

impl Reason {
    pub fn label(self) -> String {
        format!("{} {}", self.id(), self.name())
    }
}

#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct Cause {
    code: u16,
    received: u16,
    site: u32,
}

impl Cause {
    pub fn new(reason: Reason, site: u32) -> Option<Cause> {
        if !reason.channel().is_cause() {
            return None;
        }
        Some(Cause {
            code: reason.code(),
            received: 0,
            site,
        })
    }

    pub const fn received(self) -> Option<u32> {
        match self.received {
            0 => None,
            n => Some(n as u32 - 1),
        }
    }

    pub fn received_at(self, site: u32) -> Cause {
        if self.received != 0 || site >= u32::from(u16::MAX) {
            return self;
        }
        Cause {
            received: site as u16 + 1,
            ..self
        }
    }

    pub const fn code(self) -> u16 {
        self.code
    }

    pub const fn site(self) -> u32 {
        self.site
    }

    pub fn reason(self) -> Option<Reason> {
        Reason::from_code(self.code)
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Part {
    Word(String),
    Source(u32, u32, u32),
}

pub fn said_text<'s>(
    parts: &[Part],
    source: impl Fn(u32) -> Option<&'s str>,
) -> String {
    let mut out = String::new();
    for part in parts {
        match part {
            Part::Word(w) => out.push_str(w),
            Part::Source(file, start, end) => {
                let range = *start as usize..*end as usize;
                let text = source(*file).and_then(|s| s.get(range));
                out.push_str(text.unwrap_or(""));
            }
        }
    }
    out
}

pub fn cause_line(
    reason: Reason,
    subject: &str,
    file: &str,
    line: u32,
) -> String {
    format!(
        "{}: {} — {file}:{line}",
        reason.label(),
        subject
    )
}

pub fn received_line(file: &str, line: u32) -> String {
    format!("; получено: {file}:{line}")
}

pub fn trap_line(
    reason: Reason,
    subject: &str,
    file: &str,
    line: u32,
) -> String {
    format!(
        "runtime trap[{}]: {}: {subject} — {file}:{line}",
        reason.id(),
        reason.name()
    )
}

pub const HALT_CODE: &str = "I1003";

pub const BAD_SITE_CODE: &str = "I1002";

pub fn pair_detail(index: i128, length: i128) -> String {
    format!("index {index}, length {length}")
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::mem::size_of;

    #[test]
    fn every_reason_has_the_agreed_shape() {
        for reason in Reason::ALL {
            let id = reason.id();
            let bytes = id.as_bytes();
            assert_eq!(bytes.len(), 5, "{id}");
            assert_eq!(bytes[0], b'R', "{id}");
            assert!(
                bytes[1..].iter().all(u8::is_ascii_digit),
                "{id}"
            );
            let digits: u16 =
                id[1..].parse().expect("четыре цифры после R");
            assert_eq!(digits, reason.code(), "{id}");
            let name = reason.name();
            assert!(
                name.bytes().all(|b| b.is_ascii_alphanumeric()),
                "{}",
                reason.name()
            );
        }
    }

    #[test]
    fn codes_and_names_are_unique() {
        for (i, reason) in Reason::ALL.iter().enumerate() {
            for other in &Reason::ALL[i + 1..] {
                assert_ne!(reason.code(), other.code(), "{reason:?}");
                assert_ne!(reason.name(), other.name(), "{reason:?}");
            }
        }
    }

    #[test]
    fn all_is_in_code_order() {
        for pair in Reason::ALL.windows(2) {
            assert!(
                pair[0].code() < pair[1].code(),
                "{:?} после {:?}",
                pair[0],
                pair[1]
            );
        }
    }

    #[test]
    fn the_channel_table_is_the_agreed_one() {
        use Channel::{Both, Cause as C, Trap as T};
        let agreed = [
            (1001, "ArithmeticOverflow", Both),
            (1002, "DivisionByZero", Both),
            (1003, "StackLimitExceeded", T),
            (1004, "IndexOutOfBounds", Both),
            (1005, "KeyNotFound", Both),
            (1006, "ArenaExhausted", T),
            (1007, "EscapedArena", T),
            (1008, "CellBusy", T),
            (1009, "CellStopped", T),
            (1010, "CollectionModifiedDuringIteration", T),
            (1011, "ArenaSizeUnknown", T),
            (1012, "Rejected", C),

            (1014, "NotFound", C),
            (1015, "ExpectationFailed", T),
            (1016, "AssertionFailed", T),
            (1017, "EndOfInput", C),
            (1018, "LineTooLong", C),
            (1019, "NotUtf8", C),
            (1020, "ContractUnmet", C),
            (1021, "FieldUnset", C),
            (1022, "LetGo", C),
            (1023, "StaleHandle", C),
        ];
        assert_eq!(Reason::ALL.len(), agreed.len());
        for (reason, (code, name, channel)) in
            Reason::ALL.iter().zip(agreed)
        {
            assert_eq!(reason.code(), code);
            assert_eq!(reason.name(), name);
            assert_eq!(reason.channel(), channel, "{name}");
        }
    }

    #[test]
    fn from_code_answers_exactly_the_known_codes() {
        for reason in Reason::ALL {
            let code = reason.code();
            assert_eq!(Reason::from_code(code), Some(*reason));
        }
        assert_eq!(Reason::from_code(0), None);
        assert_eq!(Reason::from_code(999), None);
        assert_eq!(Reason::from_code(1013), None);
        assert_eq!(Reason::from_code(1023), Some(Reason::StaleHandle));
        assert_eq!(Reason::from_code(1024), None);
    }

    #[test]
    fn a_cause_is_eight_bytes() {
        assert_eq!(size_of::<Cause>(), 8);
        let cause = Cause::new(Reason::IndexOutOfBounds, 7)
            .expect("R1004 ходит и причиной");
        assert_eq!(cause.code(), 1004);
        assert_eq!(cause.site(), 7);
        assert_eq!(
            cause.reason(),
            Some(Reason::IndexOutOfBounds)
        );
    }

    #[test]
    fn a_trap_only_reason_is_not_a_cause() {
        use Channel::Trap as T;
        for reason in Reason::ALL {
            let cause = Cause::new(*reason, 0);
            assert_eq!(
                cause.is_some(),
                reason.channel().is_cause(),
                "{reason:?}"
            );
            assert_eq!(
                cause.is_none(),
                reason.channel() == T,
                "{reason:?}"
            );
        }
    }

    #[test]
    fn the_two_lines_have_the_agreed_shape() {
        assert_eq!(
            cause_line(
                Reason::IndexOutOfBounds,
                "xs.at(i)",
                "shop.lang",
                7
            ),
            "R1004 IndexOutOfBounds: xs.at(i) — shop.lang:7"
        );
        assert_eq!(
            trap_line(
                Reason::IndexOutOfBounds,
                &pair_detail(5, 3),
                "shop.lang",
                7
            ),
            "runtime trap[R1004]: IndexOutOfBounds: index 5, length 3 \
             — shop.lang:7"
        );
        assert_eq!(
            trap_line(
                Reason::ExpectationFailed,
                "capacity must be positive",
                "shop.lang",
                9
            ),
            "runtime trap[R1015]: ExpectationFailed: capacity must be \
             positive — shop.lang:9"
        );
    }
}

pub const MAGIC: u32 = u32::from_le_bytes(*b"LSIT");
pub const VERSION: u16 = 1;

pub mod detail {
    pub const NONE: u8 = 0;
    pub const PAIR: u8 = 1;
    pub const STATIC: u8 = 2;
    pub const DYNAMIC: u8 = 3;
}

#[repr(C)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct LangSiteEntry {
    pub code: u16,
    pub detail_kind: u8,
    pub flags: u8,
    pub file_off: u32,
    pub file_len: u32,
    pub line: u32,
    pub column: u32,
    pub op_off: u32,
    pub op_len: u32,
    pub detail_off: u32,
    pub detail_len: u32,
}

#[repr(C)]
#[derive(Debug, Clone, Copy)]
pub struct LangSiteTable {
    pub magic: u32,
    pub version: u16,
    pub entry_size: u16,
    pub count: u32,
    pub text_len: u32,
    pub entries: *const LangSiteEntry,
    pub text: *const u8,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct SiteView<'a> {
    pub code: u16,
    pub detail_kind: u8,
    pub file: &'a str,
    pub line: u32,
    pub column: u32,
    pub operation: &'a str,
    pub detail: &'a str,
}

impl LangSiteTable {
    pub unsafe fn site(&self, index: u32) -> Option<SiteView<'_>> {
        if self.magic != MAGIC
            || self.version != VERSION
            || self.entry_size as usize != size_of::<LangSiteEntry>()
            || index >= self.count
            || self.entries.is_null()
        {
            return None;
        }
        let entry = unsafe { &*self.entries.add(index as usize) };
        let text = if self.text_len == 0 {
            &[][..]
        } else if self.text.is_null() {
            return None;
        } else {
            unsafe {
                std::slice::from_raw_parts(
                    self.text,
                    self.text_len as usize,
                )
            }
        };
        let detail_kind = entry.detail_kind;
        if detail_kind > detail::DYNAMIC {
            return None;
        }
        Some(SiteView {
            code: entry.code,
            detail_kind,
            file: part(text, entry.file_off, entry.file_len)?,
            line: entry.line,
            column: entry.column,
            operation: part(text, entry.op_off, entry.op_len)?,
            detail: if detail_kind == detail::STATIC {
                part(text, entry.detail_off, entry.detail_len)?
            } else {
                ""
            },
        })
    }
}

fn part(text: &[u8], off: u32, len: u32) -> Option<&str> {
    let start = off as usize;
    let end = start.checked_add(len as usize)?;
    std::str::from_utf8(text.get(start..end)?).ok()
}

pub fn read_line_from(
    input: &mut impl std::io::BufRead,
    limit: u64,
) -> Result<String, Reason> {
    let mut line: Vec<u8> = Vec::new();
    let mut any = false;
    let mut ended = false;
    while !ended {
        let Ok(chunk) = input.fill_buf() else {
            return Err(Reason::EndOfInput);
        };
        if chunk.is_empty() {
            break;
        }
        any = true;
        let cut = chunk.iter().position(|b| *b == b'\n');
        let part = &chunk[..cut.unwrap_or(chunk.len())];
        if line.len() as u64 <= limit.saturating_add(1) {
            line.extend_from_slice(part);
        }
        ended = cut.is_some();
        let used = part.len() + usize::from(ended);
        input.consume(used);
    }
    if !any {
        return Err(Reason::EndOfInput);
    }
    if ended && line.last() == Some(&b'\r') {
        line.pop();
    }
    if line.len() as u64 > limit {
        return Err(Reason::LineTooLong);
    }
    String::from_utf8(line).map_err(|_| Reason::NotUtf8)
}

pub fn read_byte_from(
    input: &mut impl std::io::BufRead,
) -> Result<u8, Reason> {
    let Ok(chunk) = input.fill_buf() else {
        return Err(Reason::EndOfInput);
    };
    let Some(&byte) = chunk.first() else {
        return Err(Reason::EndOfInput);
    };
    input.consume(1);
    Ok(byte)
}

pub fn read_char_from(
    input: &mut impl std::io::BufRead,
) -> Result<char, Reason> {
    let first = read_byte_from(input)?;
    let len = match first {
        0x00..=0x7F => return Ok(char::from(first)),
        0xC2..=0xDF => 2,
        0xE0..=0xEF => 3,
        0xF0..=0xF4 => 4,
        _ => return Err(Reason::NotUtf8),
    };
    let mut bytes = [0u8; 4];
    bytes[0] = first;
    let mut at = 1;
    while at < len {
        let next = peek_byte(input)?;
        if next & 0xC0 != 0x80
            || (at == 1 && !second_ok(first, next))
        {
            return Err(Reason::NotUtf8);
        }
        input.consume(1);
        bytes[at] = next;
        at += 1;
    }
    let Ok(text) = std::str::from_utf8(&bytes[..len]) else {
        return Err(Reason::NotUtf8);
    };
    text.chars().next().ok_or(Reason::NotUtf8)
}

fn peek_byte(input: &mut impl std::io::BufRead) -> Result<u8, Reason> {
    let Ok(chunk) = input.fill_buf() else {
        return Err(Reason::NotUtf8);
    };
    chunk.first().copied().ok_or(Reason::NotUtf8)
}

fn second_ok(first: u8, second: u8) -> bool {
    match first {
        0xE0 => (0xA0..=0xBF).contains(&second),
        0xED => (0x80..=0x9F).contains(&second),
        0xF0 => (0x90..=0xBF).contains(&second),
        0xF4 => (0x80..=0x8F).contains(&second),
        _ => true,
    }
}

pub fn utf8_char_at(text: &str, at: i64) -> Option<char> {
    let at = usize::try_from(at).ok()?;
    if at >= text.len() || !text.is_char_boundary(at) {
        return None;
    }
    text[at..].chars().next()
}

const PARSE_DIRECT: usize = 32_768;

pub fn parse_f64_str(s: &str) -> Result<f64, Reason> {
    if s.len() <= PARSE_DIRECT {
        let plain = s.bytes().all(|b| {
            matches!(b, b'0'..=b'9' | b'+' | b'-' | b'.' | b'e' | b'E')
        });
        if !plain {
            return Err(Reason::Rejected);
        }
        let v: f64 = s.parse().map_err(|_| Reason::Rejected)?;
        return if v.is_finite() {
            Ok(v)
        } else {
            Err(Reason::ArithmeticOverflow)
        };
    }
    parse_long_f64(s)
}

fn parse_long_f64(s: &str) -> Result<f64, Reason> {
    let bytes = s.as_bytes();
    let mut at = 0;
    let negative = match bytes.first() {
        Some(b'+') => {
            at = 1;
            false
        }
        Some(b'-') => {
            at = 1;
            true
        }
        _ => false,
    };
    let start = at;
    let mut int_digits = 0usize;
    let mut total_digits = 0usize;
    let mut first_nonzero: Option<usize> = None;
    let mut dot = false;
    while at < bytes.len() {
        match bytes[at] {
            b'0'..=b'9' => {
                if !dot {
                    int_digits += 1;
                }
                if first_nonzero.is_none() && bytes[at] != b'0' {
                    first_nonzero = Some(total_digits);
                }
                total_digits += 1;
                at += 1;
            }
            b'.' if !dot => {
                dot = true;
                at += 1;
            }
            _ => break,
        }
    }
    if total_digits == 0 {
        return Err(Reason::Rejected);
    }
    let mantissa_end = at;
    let mut exp = 0i128;
    let mut exp_negative = false;
    if at < bytes.len() && (bytes[at] == b'e' || bytes[at] == b'E') {
        at += 1;
        if at < bytes.len()
            && (bytes[at] == b'+' || bytes[at] == b'-')
        {
            exp_negative = bytes[at] == b'-';
            at += 1;
        }
        let first = at;
        let cap = s.len() as i128 + 400;
        while at < bytes.len() && bytes[at].is_ascii_digit() {
            let d = i128::from(bytes[at] - b'0');
            exp = (exp * 10 + d).min(cap);
            at += 1;
        }
        if at == first {
            return Err(Reason::Rejected);
        }
    }
    if at != bytes.len() {
        return Err(Reason::Rejected);
    }
    if exp_negative {
        exp = -exp;
    }
    let zero = if negative { -0.0 } else { 0.0 };
    let Some(p) = first_nonzero else {
        return Ok(zero);
    };
    let k = exp + int_digits as i128 - p as i128 - 1;
    if k >= 309 {
        return Err(Reason::ArithmeticOverflow);
    }
    if k <= -325 {
        return Ok(zero);
    }
    let mut stack = [0u8; 800];
    let text = normalized(
        &mut stack, bytes, start, mantissa_end, p, k, negative,
    );
    let v: f64 = text.parse().map_err(|_| Reason::Rejected)?;
    if v.is_finite() {
        Ok(v)
    } else {
        Err(Reason::ArithmeticOverflow)
    }
}

#[allow(clippy::too_many_arguments)]
fn normalized<'a>(
    buf: &'a mut [u8; 800],
    bytes: &[u8],
    start: usize,
    end: usize,
    p: usize,
    k: i128,
    negative: bool,
) -> &'a str {
    let mut n = 0usize;
    macro_rules! put {
        ($b:expr) => {
            buf[n] = $b;
            n += 1;
        };
    }
    if negative {
        put!(b'-');
    }
    let mut seen = 0usize;
    let mut kept = 0usize;
    let mut sticky = false;
    for &b in &bytes[start..end] {
        if b == b'.' {
            continue;
        }
        if seen < p {
            seen += 1;
            continue;
        }
        seen += 1;
        if kept == 0 {
            put!(b);
            put!(b'.');
            kept = 1;
        } else if kept < 768 {
            put!(b);
            kept += 1;
        } else if b != b'0' {
            sticky = true;
        }
    }
    if kept == 1 {
        put!(b'0');
    }
    if sticky {
        put!(b'1');
    }
    put!(b'e');
    let mut left = k.unsigned_abs() as u32;
    if k < 0 {
        put!(b'-');
    }
    let mut digits = [0u8; 3];
    let mut count = 0;
    loop {
        digits[count] = b'0' + (left % 10) as u8;
        left /= 10;
        count += 1;
        if left == 0 {
            break;
        }
    }
    while count > 0 {
        count -= 1;
        put!(digits[count]);
    }
    unsafe { std::str::from_utf8_unchecked(&buf[..n]) }
}

#[cfg(test)]
mod read_line_tests {
    use super::*;

    fn lines(text: &[u8], limit: u64) -> Vec<Result<String, Reason>> {
        let mut input = std::io::BufReader::with_capacity(3, text);
        let mut out = Vec::new();
        loop {
            let got = read_line_from(&mut input, limit);
            let done = got == Err(Reason::EndOfInput);
            out.push(got);
            if done {
                return out;
            }
        }
    }

    #[test]
    fn the_rule_of_a_line() {
        let ok = |s: &str| Ok(s.to_string());
        let end = Err(Reason::EndOfInput);
        let long = Err(Reason::LineTooLong);
        assert_eq!(lines(b"hello\n", 64), [ok("hello"), end.clone()]);
        assert_eq!(lines(b"", 64), [end.clone()]);
        assert_eq!(lines(b"\nlast", 64), [ok(""), ok("last"), end.clone()]);
        assert_eq!(lines("Жa\n".as_bytes(), 3), [ok("Жa"), end.clone()]);
        assert_eq!(lines("Жa\n".as_bytes(), 2), [long.clone(), end.clone()]);
        assert_eq!(lines(b"line\r\n", 4), [ok("line"), end.clone()]);
        assert_eq!(lines(b"a\rb\n", 64), [ok("a\rb"), end.clone()]);
        assert_eq!(
            lines(b"too long a line\nok\n", 4),
            [long, ok("ok"), end.clone()]
        );
        assert_eq!(
            lines(b"\xff\nok\n", 64),
            [Err(Reason::NotUtf8), ok("ok"), end]
        );
    }

    #[test]
    fn the_largest_limits_do_not_overflow() {
        for limit in [i64::MAX as u64, u64::MAX] {
            let mut input = std::io::BufReader::new(&b"short\n"[..]);
            assert_eq!(
                read_line_from(&mut input, limit),
                Ok("short".to_string())
            );
        }
    }

    #[test]
    fn a_scalar_starts_only_on_its_first_byte() {
        let text = "AЖ💡\0";
        let want = [
            None,
            Some('A'),
            Some('Ж'),
            None,
            Some('💡'),
            None,
            None,
            None,
            Some('\0'),
            None,
        ];
        for (i, want) in want.iter().enumerate() {
            let at = i as i64 - 1;
            assert_eq!(utf8_char_at(text, at), *want, "смещение {at}");
        }
    }
}

#[cfg(test)]
mod io_tests {
    use super::*;

    fn reader(bytes: &[u8]) -> std::io::BufReader<&[u8]> {
        std::io::BufReader::with_capacity(1, bytes)
    }

    #[test]
    fn a_byte_is_one_and_the_end_is_the_end() {
        let mut input = reader(b"A");
        assert_eq!(read_byte_from(&mut input), Ok(b'A'));
        assert_eq!(read_byte_from(&mut input), Err(Reason::EndOfInput));
    }

    #[test]
    fn a_character_crosses_buffer_edges() {
        let mut input = reader("AЖ💡".as_bytes());
        assert_eq!(read_char_from(&mut input), Ok('A'));
        assert_eq!(read_char_from(&mut input), Ok('Ж'));
        assert_eq!(read_char_from(&mut input), Ok('💡'));
        assert_eq!(read_char_from(&mut input), Err(Reason::EndOfInput));
    }

    #[test]
    fn a_bad_continuation_stays_in_the_stream() {
        let mut input = reader(&[0xC3, b'A']);
        assert_eq!(read_char_from(&mut input), Err(Reason::NotUtf8));
        assert_eq!(read_byte_from(&mut input), Ok(b'A'));
    }

    #[test]
    fn a_lone_bad_byte_is_eaten_alone() {
        let mut input = reader(&[0x96, b'A']);
        assert_eq!(read_char_from(&mut input), Err(Reason::NotUtf8));
        assert_eq!(read_byte_from(&mut input), Ok(b'A'));
    }

    #[test]
    fn a_truncated_sequence_eats_its_prefix() {
        let mut input = reader(&[0xE2, 0x82]);
        assert_eq!(read_char_from(&mut input), Err(Reason::NotUtf8));
        assert_eq!(read_byte_from(&mut input), Err(Reason::EndOfInput));
    }

    #[test]
    fn a_forbidden_second_byte_leaves_the_tail() {
        let mut input = reader(&[0xED, 0xA0, 0x80]);
        assert_eq!(read_char_from(&mut input), Err(Reason::NotUtf8));
        assert_eq!(read_byte_from(&mut input), Ok(0xA0));
    }
}

#[cfg(test)]
mod parse_float_tests {
    use super::*;

    #[test]
    fn short_and_long_forms_give_one_answer() {
        assert_eq!(parse_f64_str("1.5"), Ok(1.5));
        assert_eq!(parse_f64_str("-0"), Ok(-0.0));
        assert_eq!(parse_f64_str("-1e-400"), Ok(-0.0));
        assert_eq!(
            parse_f64_str("1e309"),
            Err(Reason::ArithmeticOverflow)
        );
        assert_eq!(parse_f64_str(""), Err(Reason::Rejected));
        assert_eq!(parse_f64_str("1e"), Err(Reason::Rejected));
        assert_eq!(parse_f64_str("0x10"), Err(Reason::Rejected));
    }

    #[test]
    fn the_long_path_keeps_the_value() {
        let mut text = String::from("1");
        text.push_str(&"0".repeat(700_000));
        text.push_str("e-700000");
        assert_eq!(parse_f64_str(&text), Ok(1.0));
        let mut tail = String::from("0.");
        tail.push_str(&"0".repeat(40_000));
        tail.push_str("1e40000");
        assert_eq!(parse_f64_str(&tail), Ok(0.1));
        let mut huge = String::from("1");
        huge.push_str(&"0".repeat(700_000));
        huge.push_str("e700000");
        assert_eq!(
            parse_f64_str(&huge),
            Err(Reason::ArithmeticOverflow)
        );
    }

    #[test]
    fn halves_round_to_even() {
        let up = parse_f64_str("9007199254740993").unwrap();
        let down = parse_f64_str("9007199254740995").unwrap();
        assert_eq!(up.to_bits(), 9007199254740992f64.to_bits());
        assert_eq!(down.to_bits(), 9007199254740996f64.to_bits());
    }

    #[test]
    fn names_are_not_numbers() {
        for text in ["NaN", "inf", "-inf", "Infinity"] {
            assert_eq!(parse_f64_str(text), Err(Reason::Rejected));
        }
    }

    #[test]
    fn the_sticky_digit_decides_at_the_768th() {
        let mid =
            "1.00000000000000011102230246251565404236316680908203125";
        let zeros = "0".repeat(40_000);
        let exact = format!("{mid}{zeros}");
        assert_eq!(parse_f64_str(&exact).unwrap().to_bits(), 1.0f64.to_bits());
        let above = format!("{mid}{zeros}1");
        let next = 1.0f64 + 2.0f64.powi(-52);
        assert_eq!(parse_f64_str(&above).unwrap().to_bits(), next.to_bits());
    }
}
