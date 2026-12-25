use super::*;
use lang_tree::text_show::escape_codes;

pub(super) fn writer<'c>(
    context: &'c Context,
    module: &Module<'c>,
) -> FunctionValue<'c> {
    const NAME: &str = "lang_put_quoted";
    if let Some(known) = module.get_function(NAME) {
        return known;
    }
    let ptr = context.ptr_type(AddressSpace::default());
    let byte = context.i8_type();
    let word = context.i64_type();
    let k = |n| word.const_int(n, false);
    let ascii = |n: u8| byte.const_int(n.into(), false);
    let signature = context
        .void_type()
        .fn_type(&[ptr.into(), ptr.into(), byte.into()], false);
    let func =
        module.add_function(NAME, signature, Some(Linkage::Private));
    let block = |name| context.append_basic_block(func, name);
    let entry = block("entry");
    let count = block("count");
    let count_byte = block("count.byte");
    let allocate = block("allocate");
    let stream = block("stream");
    let begin = block("begin");
    let scan = block("scan");
    let scan_byte = block("scan.byte");
    let flush = block("flush");
    let emit = block("emit");
    let finish = block("finish");
    let send = block("send");
    let publish = block("publish");
    let b = context.create_builder();
    let at = |p, offset| unsafe {
        b.build_gep(byte, p, &[offset], "").unwrap()
    };
    let load =
        |ty, p| b.build_load(ty, p, "").unwrap().into_int_value();
    let add = |x, y| b.build_int_add(x, y, "").unwrap();
    let cmp =
        |pred, x, y| b.build_int_compare(pred, x, y, "").unwrap();
    let widen = |x| b.build_int_z_extend(x, word, "").unwrap();
    let sink = func.get_nth_param(0).unwrap().into_pointer_value();
    let text = func.get_nth_param(1).unwrap().into_pointer_value();
    let quote = func.get_nth_param(2).unwrap().into_int_value();

    b.position_at_end(entry);
    let buffer_ty = context.struct_type(
        &[word.into(), byte.array_type(256).into()],
        false,
    );
    let buffer = b.build_alloca(buffer_ty, "chunk").unwrap();
    let direct = b.build_is_null(sink, "").unwrap();
    let clean = unmark_ptr(&b, context, text);
    let n = load(word, clean);
    let data = at(clean, k(8));
    let table = |delimiter, name| {
        let init =
            context.const_string(&escape_codes(delimiter), false);
        let g = module.add_global(init.get_type(), None, name);
        g.set_linkage(Linkage::Private);
        g.set_initializer(&init);
        g.set_constant(true);
        g.as_pointer_value()
    };
    let apostrophe = cmp(IntPredicate::EQ, quote, ascii(b'\''));
    let codes = b
        .build_select(
            apostrophe,
            table(b'\'', "char.escapes"),
            table(b'"', "string.escapes"),
            "",
        )
        .unwrap()
        .into_pointer_value();
    let get_byte = |index| {
        let c = load(byte, at(data, index));
        let code = load(byte, at(codes, widen(c)));
        (c, code, cmp(IntPredicate::NE, code, ascii(0)))
    };
    b.build_conditional_branch(direct, stream, count).unwrap();

    b.position_at_end(count);
    let index = b.build_phi(word, "index").unwrap();
    let extra = b.build_phi(word, "extra").unwrap();
    index.add_incoming(&[(&k(0), entry)]);
    extra.add_incoming(&[(&k(0), entry)]);
    let i = index.as_basic_value().into_int_value();
    b.build_conditional_branch(
        cmp(IntPredicate::EQ, i, n),
        allocate,
        count_byte,
    )
    .unwrap();
    b.position_at_end(count_byte);
    let (_, _, escaped) = get_byte(i);
    index.add_incoming(&[(&add(i, k(1)), count_byte)]);
    extra.add_incoming(&[(
        &add(extra.as_basic_value().into_int_value(), widen(escaped)),
        count_byte,
    )]);
    b.build_unconditional_branch(count).unwrap();

    b.position_at_end(allocate);
    let old =
        b.build_load(ptr, sink, "").unwrap().into_pointer_value();
    let prefix = load(word, old);
    let wide = context.i128_type();
    let extend = |v| b.build_int_z_extend(v, wide, "").unwrap();
    let total = add(
        add(extend(prefix), extend(n)),
        add(
            extend(extra.as_basic_value().into_int_value()),
            wide.const_int(10, false),
        ),
    );
    let fits = cmp(
        IntPredicate::ULE,
        total,
        wide.const_int(i64::MAX as u64, false),
    );
    let narrow = b.build_int_truncate(total, word, "").unwrap();
    let size = b
        .build_select(fits, narrow, k(u64::MAX), "")
        .unwrap()
        .into_int_value();
    let new = b
        .build_call(alloc_symbol(context, module), &[size.into()], "")
        .unwrap()
        .try_as_basic_value()
        .basic()
        .unwrap()
        .into_pointer_value();
    let len = b.build_int_sub(size, k(8), "").unwrap();
    b.build_store(new, len).unwrap();
    b.build_call(
        bytes_symbol(context, module),
        &[at(new, k(8)).into(), at(old, k(8)).into(), prefix.into()],
        "",
    )
    .unwrap();
    let tail = at(new, add(k(8), prefix));
    b.build_unconditional_branch(begin).unwrap();

    b.position_at_end(stream);
    let chunk_data = at(buffer, k(8));
    b.build_unconditional_branch(begin).unwrap();
    b.position_at_end(begin);
    let output = b.build_phi(ptr, "output").unwrap();
    output.add_incoming(&[(&tail, allocate), (&chunk_data, stream)]);
    let result = b.build_phi(ptr, "result").unwrap();
    result.add_incoming(&[
        (&new, allocate),
        (&ptr.const_null(), stream),
    ]);
    let previous = b.build_phi(ptr, "previous").unwrap();
    previous.add_incoming(&[
        (&old, allocate),
        (&ptr.const_null(), stream),
    ]);
    let dst = output.as_basic_value().into_pointer_value();
    b.build_store(dst, quote).unwrap();
    b.build_unconditional_branch(scan).unwrap();

    b.position_at_end(scan);
    let cursor = b.build_phi(word, "cursor").unwrap();
    let used = b.build_phi(word, "used").unwrap();
    cursor.add_incoming(&[(&k(0), begin)]);
    used.add_incoming(&[(&k(1), begin)]);
    let i = cursor.as_basic_value().into_int_value();
    let used_bytes = used.as_basic_value().into_int_value();
    b.build_conditional_branch(
        cmp(IntPredicate::EQ, i, n),
        finish,
        scan_byte,
    )
    .unwrap();
    b.position_at_end(scan_byte);
    let (c, code, escaped) = get_byte(i);
    let high = b.build_and(c, ascii(0xc0), "").unwrap();
    let boundary = cmp(IntPredicate::NE, high, ascii(0x80));
    let full = cmp(IntPredicate::UGE, used_bytes, k(251));
    let needs_flush = b
        .build_and(
            direct,
            b.build_and(full, boundary, "").unwrap(),
            "",
        )
        .unwrap();
    b.build_conditional_branch(needs_flush, flush, emit)
        .unwrap();
    let write = text_printer_symbol(context, module);
    b.position_at_end(flush);
    b.build_store(buffer, used_bytes).unwrap();
    b.build_call(write, &[buffer.into()], "").unwrap();
    b.build_unconditional_branch(emit).unwrap();

    b.position_at_end(emit);
    let pos = b.build_phi(word, "pos").unwrap();
    pos.add_incoming(&[(&used_bytes, scan_byte), (&k(0), flush)]);
    let start = pos.as_basic_value().into_int_value();
    let first = b.build_select(escaped, ascii(b'\\'), c, "").unwrap();
    b.build_store(at(dst, start), first).unwrap();
    let escape_tail = block("escape.tail");
    let advance = block("advance");
    b.build_conditional_branch(escaped, escape_tail, advance)
        .unwrap();
    b.position_at_end(escape_tail);
    b.build_store(at(dst, add(start, k(1))), code).unwrap();
    b.build_unconditional_branch(advance).unwrap();
    b.position_at_end(advance);
    cursor.add_incoming(&[(&add(i, k(1)), advance)]);
    used.add_incoming(&[(
        &add(add(start, k(1)), widen(escaped)),
        advance,
    )]);
    b.build_unconditional_branch(scan).unwrap();

    b.position_at_end(finish);
    b.build_store(at(dst, used_bytes), quote).unwrap();
    b.build_conditional_branch(direct, send, publish).unwrap();
    b.position_at_end(send);
    b.build_store(buffer, add(used_bytes, k(1))).unwrap();
    b.build_call(write, &[buffer.into()], "").unwrap();
    b.build_return(None).unwrap();
    b.position_at_end(publish);
    b.build_call(
        freeing_symbol(context, module),
        &[previous.as_basic_value().into()],
        "",
    )
    .unwrap();
    b.build_store(sink, result.as_basic_value()).unwrap();
    b.build_return(None).unwrap();
    func
}
