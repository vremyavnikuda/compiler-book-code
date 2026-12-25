use std::mem::{offset_of, size_of};

use lang_trap::{
    LangSiteEntry, LangSiteTable, MAGIC, VERSION, detail,
};

#[test]
fn the_c_layout_is_fixed() {
    assert_eq!(size_of::<LangSiteEntry>(), 36);
    assert_eq!(offset_of!(LangSiteEntry, file_off), 4);
    assert_eq!(offset_of!(LangSiteEntry, line), 12);
    assert_eq!(offset_of!(LangSiteEntry, op_off), 20);
    assert_eq!(offset_of!(LangSiteEntry, detail_off), 28);
    #[cfg(target_pointer_width = "64")]
    assert_eq!(size_of::<LangSiteTable>(), 32);
}

fn sample_entries() -> [LangSiteEntry; 1] {
    [LangSiteEntry {
        code: 1015,
        detail_kind: detail::STATIC,
        flags: 0,
        file_off: 0,
        file_len: 9,
        line: 9,
        column: 5,
        op_off: 9,
        op_len: 8,
        detail_off: 17,
        detail_len: 25,
    }]
}

fn sample_table(entries: &[LangSiteEntry; 1]) -> LangSiteTable {
    let text: &[u8] =
        b"shop.langxs.at(i)capacity must be positive";
    LangSiteTable {
        magic: MAGIC,
        version: VERSION,
        entry_size: size_of::<LangSiteEntry>() as u16,
        count: 1,
        text_len: text.len() as u32,
        entries: entries.as_ptr(),
        text: text.as_ptr(),
    }
}

#[test]
fn a_site_is_read_back() {
    let entries = sample_entries();
    let table = sample_table(&entries);
    assert_eq!(table.magic, MAGIC);
    assert_eq!(table.version, VERSION);
    assert_eq!(
        table.entry_size as usize,
        size_of::<LangSiteEntry>()
    );
    assert_eq!(table.count, 1);
    assert!(!table.entries.is_null());
    assert_eq!(table.text_len, 42);
    let site = unsafe { table.site(0) }.expect("место есть");
    assert_eq!(site.code, 1015);
    assert_eq!(site.file, "shop.lang");
    assert_eq!(site.line, 9);
    assert_eq!(site.operation, "xs.at(i)");
    assert_eq!(site.detail, "capacity must be positive");
}

#[test]
fn a_broken_table_is_refused() {
    let entries = sample_entries();
    let mut table = sample_table(&entries);
    table.magic ^= 1;
    assert!(unsafe { table.site(0) }.is_none());
    table.magic = MAGIC;
    assert!(unsafe { table.site(1) }.is_none());
    table.entry_size = 1;
    assert!(unsafe { table.site(0) }.is_none());
}
