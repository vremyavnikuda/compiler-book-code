use std::cell::RefCell;
use std::collections::HashMap;
use std::ffi::c_void;

use lang_trap::{
    BAD_SITE_CODE, HALT_CODE, LangSiteTable, Reason, detail,
    pair_detail, trap_line,
};

thread_local! {
    static LEDGER: RefCell<HashMap<usize, usize>> =
        RefCell::new(HashMap::new());
}

fn ledger_in(addr: usize, bytes: usize) {
    LEDGER.with(|l| {
        l.borrow_mut().insert(addr, bytes);
    });
}

pub fn ledger_out(addr: usize) -> Option<usize> {
    LEDGER.with(|l| l.borrow_mut().remove(&addr))
}

pub fn outstanding() -> usize {
    LEDGER.with(|l| l.borrow().len())
}

unsafe extern "C" {
    fn malloc(bytes: usize) -> *mut c_void;
    fn free(block: *mut c_void);
}

#[unsafe(no_mangle)]
pub extern "C" fn lang_alloc(bytes: u64) -> *mut c_void {
    let want = if bytes == 0 { 1 } else { bytes as usize };
    let block = unsafe { malloc(want) };
    if block.is_null() {
        halt("out of memory", want);
    }
    ledger_in(block as usize, want);
    block
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lang_free(block: *mut c_void) {
    if block.is_null() || in_image(block) {
        return;
    }
    let Some(bytes) = ledger_out(block as usize) else {
        halt("freed twice or never allocated", 0);
    };
    unsafe {
        std::ptr::write_bytes(block.cast::<u8>(), 0xDD, bytes);
        std::hint::black_box(block);
        free(block)
    }
}

fn in_image(block: *const c_void) -> bool {
    block as usize & 1 == 1
}

struct Slot {
    generation: u32,
    mailbox: *mut u8,
}

#[derive(Default)]
struct SlotTable {
    slots: Vec<Slot>,
    free: Vec<u32>,
}

thread_local! {
    static CELLS: RefCell<SlotTable> =
        RefCell::new(SlotTable::default());
}

#[unsafe(no_mangle)]
pub extern "C" fn lang_cell_open(mailbox: *mut u8) -> u64 {
    if mailbox.is_null() {
        return 0;
    }
    CELLS.with(|cells| {
        let mut cells = cells.borrow_mut();
        let (index, generation) = match cells.free.pop() {
            Some(index) => {
                let slot = &mut cells.slots[index as usize];
                slot.mailbox = mailbox;
                (index, slot.generation)
            }
            None => {
                let index = cells.slots.len() as u32;
                cells.slots.push(Slot {
                    generation: 1,
                    mailbox,
                });
                (index, 1)
            }
        };
        ((index as u64) << 32) | u64::from(generation)
    })
}

#[unsafe(no_mangle)]
pub extern "C" fn lang_cell_get(addr: u64) -> *mut u8 {
    CELLS.with(|cells| {
        let cells = cells.borrow();
        let generation = addr as u32;
        let Some(slot) = cells.slots.get((addr >> 32) as usize) else {
            return std::ptr::null_mut();
        };
        if generation == 0 || slot.generation != generation {
            return std::ptr::null_mut();
        }
        slot.mailbox
    })
}

#[unsafe(no_mangle)]
pub extern "C" fn lang_cell_close(addr: u64) -> *mut u8 {
    CELLS.with(|cells| {
        let mut cells = cells.borrow_mut();
        let generation = addr as u32;
        let Some(slot) = cells.slots.get_mut((addr >> 32) as usize)
        else {
            return std::ptr::null_mut();
        };
        if generation == 0
            || slot.generation != generation
            || slot.mailbox.is_null()
        {
            return std::ptr::null_mut();
        }
        let mailbox =
            std::mem::replace(&mut slot.mailbox, std::ptr::null_mut());
        if generation < u32::MAX {
            slot.generation = generation + 1;
            cells.free.push((addr >> 32) as u32);
        }
        mailbox
    })
}

pub fn live_cells() -> usize {
    CELLS.with(|cells| {
        cells
            .borrow()
            .slots
            .iter()
            .filter(|slot| !slot.mailbox.is_null())
            .count()
    })
}

pub fn reset_cells() {
    CELLS.with(|cells| *cells.borrow_mut() = SlotTable::default());
}

unsafe fn text_bytes<'a>(text: *const c_void) -> &'a [u8] {
    let block = (text as usize & !1) as *const u8;
    let long = unsafe { (block as *const u64).read_unaligned() };
    unsafe {
        std::slice::from_raw_parts(block.add(8), long as usize)
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lang_write_text(text: *const c_void) {
    let signs = unsafe { text_bytes(text) };
    use std::io::Write;
    let mut out = std::io::stdout().lock();
    if out.write_all(signs).is_err() {
        halt("print failed", signs.len());
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lang_write_err(text: *const c_void) {
    let signs = unsafe { text_bytes(text) };
    use std::io::Write;
    let mut out = std::io::stderr().lock();
    if out.write_all(signs).is_err() {
        halt("print failed", signs.len());
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn lang_float_text(value: f64) -> *mut c_void {
    text_block(&value.to_string())
}

fn text_block(text: &str) -> *mut c_void {
    let block = lang_alloc(8 + text.len() as u64) as *mut u8;
    unsafe {
        (block as *mut u64).write_unaligned(text.len() as u64);
        std::ptr::copy_nonoverlapping(
            text.as_ptr(),
            block.add(8),
            text.len(),
        );
    }
    block as *mut c_void
}

#[unsafe(no_mangle)]
pub extern "C" fn lang_write_int(value: i64) {
    use std::io::Write;
    let mut out = std::io::stdout().lock();
    if write!(out, "{value}").is_err() {
        halt("print failed", 0);
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn lang_trap(
    site: u32,
    table: *const LangSiteTable,
    detail0: usize,
    detail1: usize,
) -> ! {
    eprintln!("{}", trap_message(site, table, detail0, detail1));
    std::process::exit(101)
}

#[unsafe(no_mangle)]
pub extern "C" fn lang_trap_because(
    site: u32,
    table: *const LangSiteTable,
    detail0: usize,
    detail1: usize,
    cause: u64,
) -> ! {
    eprintln!("{}", trap_message(site, table, detail0, detail1));
    if let Some(said) = cause_text(table, cause) {
        eprintln!("  пусто из-за: {said}");
    }
    std::process::exit(101)
}

fn cause_text(table: *const LangSiteTable, cause: u64) -> Option<String> {
    if table.is_null() {
        return None;
    }
    let table = unsafe { &*table };
    let reason = Reason::from_code((cause & 0xFFFF) as u16)?;
    let origin = unsafe { table.site((cause >> 32) as u32) }?;
    let mut said =
        lang_trap::cause_line(reason, origin.operation, origin.file, origin.line);
    let received = ((cause >> 16) & 0xFFFF) as u32;
    if received != 0 {
        if let Some(at) = unsafe { table.site(received - 1) } {
            said.push_str(&lang_trap::received_line(at.file, at.line));
        }
    }
    Some(said)
}

fn trap_message(
    site: u32,
    table: *const LangSiteTable,
    detail0: usize,
    detail1: usize,
) -> String {
    if table.is_null() {
        return malformed();
    }
    let table = unsafe { &*table };
    let Some(view) = (unsafe { table.site(site) }) else {
        return malformed();
    };
    let Some(reason) = Reason::from_code(view.code) else {
        return malformed();
    };
    if !reason.channel().is_trap() {
        return malformed();
    }
    let subject = match view.detail_kind {
        detail::NONE => view.operation.to_string(),
        detail::PAIR => pair_detail(
            detail0 as isize as i128,
            detail1 as isize as i128,
        ),
        detail::STATIC => view.detail.to_string(),
        detail::DYNAMIC => match dynamic(detail0, detail1) {
            Some(label) if reason == Reason::ArenaExhausted => {
                format!("{} in arena {label}", view.operation)
            }
            Some(text) => text,
            None => return malformed(),
        },
        _ => return malformed(),
    };
    trap_line(reason, &subject, view.file, view.line)
}

fn malformed() -> String {
    format!(
        "error[{BAD_SITE_CODE}]: internal runtime error: \
         malformed site table"
    )
}

fn dynamic(pointer: usize, length: usize) -> Option<String> {
    if length == 0 {
        return Some(String::new());
    }
    if pointer == 0 {
        return None;
    }
    let bytes = unsafe {
        std::slice::from_raw_parts(pointer as *const u8, length)
    };
    std::str::from_utf8(bytes).ok().map(str::to_string)
}

fn halt(why: &str, bytes: usize) -> ! {
    eprintln!(
        "error[{HALT_CODE}]: internal runtime error: {why}, \
         {bytes} bytes"
    );
    std::process::exit(101)
}

#[cfg(test)]
mod tests {
    use super::*;
    use lang_trap::LangSiteEntry;

    #[test]
    fn the_ledger_counts_blocks() {
        let before = outstanding();
        let block = lang_alloc(8);
        assert_eq!(outstanding(), before + 1);
        unsafe { lang_free(block) };
        assert_eq!(outstanding(), before);
    }

    #[test]
    fn a_literal_is_not_in_the_ledger() {
        let before = outstanding();
        #[repr(C, align(8))]
        struct TextBlock([u8; 11]);
        let block = TextBlock([2, 0, 0, 0, 0, 0, 0, 0, b'h', b'i', 0]);
        let start = &block as *const TextBlock as usize;
        let handle = (start + 1) as *mut c_void;
        unsafe { lang_free(handle) };
        assert_eq!(outstanding(), before);
    }

    #[test]
    fn foreign_address_is_rejected_by_ledger() {
        assert!(ledger_out(0x1234_5678).is_none());
    }

    #[test]
    fn a_block_comes_back_and_goes_away() {
        let block = lang_alloc(64);
        assert!(!block.is_null());
        unsafe { std::ptr::write_bytes(block as *mut u8, 7, 64) };
        assert_eq!(unsafe { *(block as *const u8).add(63) }, 7);
        unsafe { lang_free(block) };
    }

    #[test]
    fn nothing_is_still_a_block() {
        let block = lang_alloc(0);
        assert!(!block.is_null());
        unsafe { lang_free(block) };
    }

    #[test]
    fn an_empty_handle_is_not_freed() {
        unsafe { lang_free(std::ptr::null_mut()) };
    }

    #[test]
    fn a_literal_in_the_image_is_not_freed() {
        #[repr(C, align(8))]
        struct TextBlock([u8; 11]);
        let block = TextBlock([2, 0, 0, 0, 0, 0, 0, 0, b'h', b'i', 0]);
        let start = &block as *const TextBlock as usize;
        let handle = (start + 1) as *mut c_void;
        assert!(in_image(handle));
        unsafe { lang_free(handle) };
        unsafe { lang_write_text(handle) };
        let heap = lang_alloc(8);
        assert!(!in_image(heap));
        unsafe { lang_free(heap) };
    }

    #[test]
    fn a_whole_number_is_written() {
        lang_write_int(0);
        lang_write_int(i64::MIN);
        lang_write_int(i64::MAX);
    }

    #[test]
    fn text_is_written() {
        #[repr(C, align(8))]
        struct TextBlock([u8; 11]);
        let block = TextBlock([2, 0, 0, 0, 0, 0, 0, 0, b'h', b'i', 0]);
        let start = &block as *const TextBlock as usize;
        let handle = (start + 1) as *mut c_void;
        unsafe { lang_write_text(handle) };

        let empty = TextBlock([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]);
        let empty_start = &empty as *const TextBlock as usize;
        let empty_handle = (empty_start + 1) as *mut c_void;
        unsafe { lang_write_text(empty_handle) };
    }

    const TEXT: &[u8] = b"shop.langxs.at(i)capacity must be positive";

    fn an_entry(code: u16) -> LangSiteEntry {
        LangSiteEntry {
            code,
            detail_kind: detail::NONE,
            flags: 0,
            file_off: 0,
            file_len: 9,
            line: 7,
            column: 3,
            op_off: 9,
            op_len: 8,
            detail_off: 0,
            detail_len: 0,
        }
    }

    #[test]
    fn a_trap_names_the_reason_the_operation_and_the_place() {
        let entries = [an_entry(1001)];
        let table = LangSiteTable {
            magic: lang_trap::MAGIC,
            version: lang_trap::VERSION,
            entry_size: std::mem::size_of::<LangSiteEntry>() as u16,
            count: 1,
            text_len: TEXT.len() as u32,
            entries: entries.as_ptr(),
            text: TEXT.as_ptr(),
        };
        assert_eq!(
            trap_message(0, &table, 0, 0),
            "runtime trap[R1001]: ArithmeticOverflow: xs.at(i) \
             — shop.lang:7"
        );
    }

    #[test]
    fn a_pair_of_numbers_replaces_the_operation() {
        let mut entry = an_entry(1004);
        entry.detail_kind = detail::PAIR;
        let entries = [entry];
        let table = LangSiteTable {
            magic: lang_trap::MAGIC,
            version: lang_trap::VERSION,
            entry_size: std::mem::size_of::<LangSiteEntry>() as u16,
            count: 1,
            text_len: TEXT.len() as u32,
            entries: entries.as_ptr(),
            text: TEXT.as_ptr(),
        };
        assert_eq!(
            trap_message(0, &table, 5, 3),
            "runtime trap[R1004]: IndexOutOfBounds: index 5, length 3 \
             — shop.lang:7"
        );
    }

    #[test]
    fn a_negative_index_is_printed_as_itself() {
        let mut entry = an_entry(1004);
        entry.detail_kind = detail::PAIR;
        let entries = [entry];
        let table = LangSiteTable {
            magic: lang_trap::MAGIC,
            version: lang_trap::VERSION,
            entry_size: std::mem::size_of::<LangSiteEntry>() as u16,
            count: 1,
            text_len: TEXT.len() as u32,
            entries: entries.as_ptr(),
            text: TEXT.as_ptr(),
        };
        assert_eq!(
            trap_message(0, &table, -1isize as usize, 3),
            "runtime trap[R1004]: IndexOutOfBounds: index -1, \
             length 3 — shop.lang:7"
        );
    }

    #[test]
    fn a_static_detail_is_read_from_the_table() {
        let mut entry = an_entry(1015);
        entry.detail_kind = detail::STATIC;
        entry.detail_off = 17;
        entry.detail_len = 25;
        let entries = [entry];
        let table = LangSiteTable {
            magic: lang_trap::MAGIC,
            version: lang_trap::VERSION,
            entry_size: std::mem::size_of::<LangSiteEntry>() as u16,
            count: 1,
            text_len: TEXT.len() as u32,
            entries: entries.as_ptr(),
            text: TEXT.as_ptr(),
        };
        assert_eq!(
            trap_message(0, &table, 0, 0),
            "runtime trap[R1015]: ExpectationFailed: capacity must be \
             positive — shop.lang:7"
        );
    }

    #[test]
    fn a_broken_table_is_named_not_guessed() {
        let malformed = malformed();
        let entries = [an_entry(1001)];
        let mut table = LangSiteTable {
            magic: lang_trap::MAGIC,
            version: lang_trap::VERSION,
            entry_size: std::mem::size_of::<LangSiteEntry>() as u16,
            count: 1,
            text_len: TEXT.len() as u32,
            entries: entries.as_ptr(),
            text: TEXT.as_ptr(),
        };
        assert_eq!(trap_message(0, &table, 0, 0).is_empty(), false);
        assert_eq!(trap_message(0, std::ptr::null(), 0, 0), malformed);
        assert_eq!(trap_message(1, &table, 0, 0), malformed);

        let saved = table.magic;
        table.magic = 0;
        assert_eq!(trap_message(0, &table, 0, 0), malformed);
        table.magic = saved;

        let cause_only = [an_entry(1012)];
        let cause = LangSiteTable {
            entries: cause_only.as_ptr(),
            ..table
        };
        assert_eq!(trap_message(0, &cause, 0, 0), malformed);

        let unknown = [an_entry(9999)];
        let unknown = LangSiteTable {
            entries: unknown.as_ptr(),
            ..table
        };
        assert_eq!(trap_message(0, &unknown, 0, 0), malformed);
    }

    #[test]
    fn no_unknown_trap() {
        for reason in Reason::ALL {
            let entries = [an_entry(reason.code())];
            let table = LangSiteTable {
                magic: lang_trap::MAGIC,
                version: lang_trap::VERSION,
                entry_size: std::mem::size_of::<LangSiteEntry>()
                    as u16,
                count: 1,
                text_len: TEXT.len() as u32,
                entries: entries.as_ptr(),
                text: TEXT.as_ptr(),
            };
            let said = trap_message(0, &table, 0, 0);
            if reason.channel().is_trap() {
                assert_eq!(
                    said,
                    trap_line(*reason, "xs.at(i)", "shop.lang", 7),
                    "{reason:?}"
                );
            } else {
                assert_eq!(
                    said,
                    malformed(),
                    "причина без канала аварии не авария"
                );
            }
        }
    }

    #[test]
    fn a_cell_takes_a_slot_and_gives_it_back() {
        reset_cells();
        let first = 16 as *mut u8;
        let addr = lang_cell_open(first);
        assert_eq!(live_cells(), 1);
        assert_eq!(addr as u32, 1, "стартовое поколение — единица");
        assert_eq!(lang_cell_get(addr), first);
        assert_eq!(lang_cell_close(addr), first);
        assert_eq!(live_cells(), 0);
        assert!(lang_cell_get(addr).is_null());
        assert!(lang_cell_close(addr).is_null());
    }

    #[test]
    fn a_closed_slot_goes_to_the_last_closed_cell() {
        reset_cells();
        let a = lang_cell_open(16 as *mut u8);
        let b = lang_cell_open(32 as *mut u8);
        lang_cell_close(a);
        lang_cell_close(b);
        let c = lang_cell_open(48 as *mut u8);
        let d = lang_cell_open(64 as *mut u8);
        assert_eq!((c >> 32, d >> 32), (1, 0));
        assert_eq!(c as u32, a as u32 + 1);
        assert_eq!(d as u32, b as u32 + 1);
        assert!(lang_cell_get(a).is_null());
        assert_eq!(lang_cell_get(c), 48 as *mut u8);
        lang_cell_close(c);
        lang_cell_close(d);
        assert_eq!(live_cells(), 0);
    }

    #[test]
    fn an_exhausted_generation_retires_the_slot() {
        reset_cells();
        let first = lang_cell_open(16 as *mut u8);
        lang_cell_close(first);
        CELLS.with(|cells| {
            cells.borrow_mut().slots[0].generation = u32::MAX;
        });
        let last = lang_cell_open(32 as *mut u8);
        assert_eq!((last >> 32, last as u32), (0, u32::MAX));
        assert_eq!(lang_cell_close(last), 32 as *mut u8);
        assert!(lang_cell_get(last).is_null());
        let fresh = lang_cell_open(48 as *mut u8);
        assert_ne!(fresh >> 32, 0);
        assert_eq!(lang_cell_get(fresh), 48 as *mut u8);
        lang_cell_close(fresh);
        assert_eq!(live_cells(), 0);
    }

    #[test]
    fn a_null_mailbox_takes_no_slot() {
        reset_cells();
        assert_eq!(lang_cell_open(std::ptr::null_mut()), 0);
        assert_eq!(live_cells(), 0);
        let addr = lang_cell_open(16 as *mut u8);
        assert_eq!(addr, 1);
        assert_eq!(lang_cell_close(addr), 16 as *mut u8);
        assert_eq!(live_cells(), 0);
    }

    #[test]
    fn an_address_outside_the_table_names_nothing() {
        reset_cells();
        assert!(lang_cell_get(7 << 32 | 1).is_null());
        assert!(lang_cell_close(7 << 32 | 1).is_null());
        assert!(lang_cell_get(0).is_null());
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lang_read_line(
    limit: i64,
    why: *mut u32,
) -> *mut c_void {
    let limit = limit.max(0) as u64;
    let mut input = std::io::stdin().lock();
    match lang_trap::read_line_from(&mut input, limit) {
        Ok(text) => text_block(&text),
        Err(reason) => {
            unsafe { why.write_unaligned(u32::from(reason.code())) };
            std::ptr::null_mut()
        }
    }
}

#[unsafe(no_mangle)]
pub extern "C" fn lang_read_byte() -> i32 {
    let mut input = std::io::stdin().lock();
    match lang_trap::read_byte_from(&mut input) {
        Ok(byte) => i32::from(byte),
        Err(_) => -1,
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lang_read_char(why: *mut u32) -> u32 {
    let mut input = std::io::stdin().lock();
    match lang_trap::read_char_from(&mut input) {
        Ok(c) => c as u32,
        Err(reason) => {
            unsafe { why.write_unaligned(u32::from(reason.code())) };
            u32::MAX
        }
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lang_utf8_char_at(
    text: *const c_void,
    at: i64,
) -> u32 {
    let signs = unsafe { text_bytes(text) };
    let Ok(text) = std::str::from_utf8(signs) else {
        return u32::MAX;
    };
    match lang_trap::utf8_char_at(text, at) {
        Some(c) => c as u32,
        None => u32::MAX,
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lang_utf8_from_bytes(
    ptr: *const u8,
    len: u64,
) -> *mut c_void {
    if len == 0 {
        return text_block("");
    }
    if ptr.is_null() {
        return std::ptr::null_mut();
    }
    let bytes = unsafe {
        std::slice::from_raw_parts(ptr, len as usize)
    };
    match std::str::from_utf8(bytes) {
        Ok(text) => text_block(text),
        Err(_) => std::ptr::null_mut(),
    }
}

#[unsafe(no_mangle)]
pub unsafe extern "C" fn lang_parse_f64(
    text: *const c_void,
    out: *mut f64,
) -> u32 {
    let signs = unsafe { text_bytes(text) };
    let Ok(s) = std::str::from_utf8(signs) else {
        return u32::from(lang_trap::Reason::Rejected.code());
    };
    match lang_trap::parse_f64_str(s) {
        Ok(v) => {
            unsafe { out.write_unaligned(v) };
            0
        }
        Err(why) => u32::from(why.code()),
    }
}
