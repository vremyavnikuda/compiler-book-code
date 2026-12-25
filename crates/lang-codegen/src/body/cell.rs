use super::{
    AddressSpace, BasicValueEnum, FunctionValue, Held, IntPredicate,
    IntValue, Kind, Linkage, PointerValue, Reason, Ungenerated, Writing,
    cell_slot_symbol, closure, depth_global, freeing_symbol, shape_of,
};
use inkwell::types::FunctionType;
use lang_graph::{Letter, Reg};

pub struct CellMessage {
    pub handler: String,
    pub params: Vec<(Kind, Held)>,
}

const STATE: u64 = 0;
const HEAD: u64 = 8;
const TAIL: u64 = 16;
const BUSY: u64 = 24;
const PREV: u64 = 0;

const NEXT: u64 = 0;
const RUN: u64 = 8;
const TARGET: u64 = 16;

impl<'a, 'c> Writing<'a, 'c> {
    fn cell_global(&self, name: &str, zero: BasicValueEnum<'c>) -> PointerValue<'c> {
        self.module.get_global(name).unwrap_or_else(|| {
            let global = self.module.add_global(zero.get_type(), None, name);
            global.set_linkage(Linkage::Internal);
            global.set_initializer(&zero);
            global
        }).as_pointer_value()
    }

    fn held_top(&self) -> PointerValue<'c> {
        let ptr = self.context.ptr_type(AddressSpace::default());
        self.cell_global("lang_held_top", ptr.const_null().into())
    }

    fn cell_sites(&self) -> PointerValue<'c> {
        let ty = self.context.i32_type().array_type(2);
        self.cell_global("lang_cell_sites", ty.const_zero().into())
    }

    pub(super) fn with_cell_site<T>(
        &self,
        call: impl FnOnce() -> Result<T, Ungenerated>,
    ) -> Result<T, Ungenerated> {
        let ty = self.context.i32_type();
        let sites = self.cell_sites();
        let stopped = self.load_at(sites, 0, ty.into())?;
        let deep = self.load_at(sites, 4, ty.into())?;
        for (offset, reason) in [(0, Reason::CellStopped), (4, Reason::StackLimitExceeded)] {
            let site = self.site_index(reason)?;
            self.store_at(sites, offset, ty.const_int(u64::from(site), false).into())?;
        }
        let got = call()?;
        self.store_at(sites, 0, stopped)?;
        self.store_at(sites, 4, deep)?;
        Ok(got)
    }

    pub(super) fn atomic_wrapper(
        &self,
        wrapper: FunctionValue<'c>,
        body: FunctionValue<'c>,
        state: u32,
        writes: bool,
    ) -> Result<(), Ungenerated> {
        let b = &self.builder;
        let fail = |_| self.refuse("cell turn did not fit".into());
        b.position_at_end(self.context.append_basic_block(wrapper, "entry"));
        let ptr = self.context.ptr_type(AddressSpace::default());
        let frame = self.temp_slot(self.context.i8_type().array_type(24).into())?;
        let top = self.held_top();
        let prev = self.load_at(top, 0, ptr.into())?;
        self.store_at(frame, PREV, prev)?;
        self.store_at(frame, HEAD, ptr.const_null().into())?;
        self.store_at(frame, TAIL, ptr.const_null().into())?;
        self.store_at(top, 0, frame.into())?;

        let mut args: Vec<_> = wrapper.get_param_iter().map(Into::into).collect();
        let original = wrapper.get_first_param().unwrap().into_pointer_value();
        let optional = matches!(self.body.signature.result, Kind::Maybe(_));
        let clone = if optional && writes {
            let clone = self.clone_object(state, original)?;
            args[0] = clone.into();
            Some(clone)
        } else {
            None
        };
        let answer = b.build_call(body, &args, "").map_err(fail)?.try_as_basic_value().basic();
        let present = if optional {
            let answer = answer.ok_or_else(|| self.refuse(
                "cell deal has no answer".into()))?;
            b.build_extract_value(answer.into_struct_value(), 0, "")
                .map_err(fail)?.into_int_value()
        } else {
            self.context.bool_type().const_int(1, false)
        };
        if let Some(clone) = clone {
            let commit = self.context.append_basic_block(wrapper, "commit");
            let drop = self.context.append_basic_block(wrapper, "drop_snapshot");
            b.build_conditional_branch(present, commit, drop).map_err(fail)?;
            b.position_at_end(commit);
            self.commit_cell_state(state, original, clone)?;
            b.build_unconditional_branch(drop).map_err(fail)?;
            b.position_at_end(drop);
            let held = &self.body.shapes[state as usize].held;
            self.drop_call(clone.into(), held)?;
        }
        let prev = self.load_at(frame, PREV, ptr.into())?;
        self.store_at(top, 0, prev)?;
        if self.table.is_some() {
            let head = self.load_at(frame, HEAD, ptr.into())?.into_pointer_value();
            self.finish_letters(head, present)?;
        }
        b.build_return(answer.as_ref().map(|v| v as _)).map_err(fail)?;
        Ok(())
    }

    fn commit_cell_state(
        &self,
        state: u32,
        original: PointerValue<'c>,
        clone: PointerValue<'c>,
    ) -> Result<(), Ungenerated> {
        let size = crate::kind_size(Kind::Record(state), self.body.shapes);
        if size == 0 {
            return Ok(());
        }
        let saved = self.temp_slot(self.context.i8_type().array_type(size).into())?;
        let bytes = self.context.i64_type().const_int(u64::from(size), false);
        self.copy_bytes(saved, original, bytes)?;
        self.copy_bytes(original, clone, bytes)?;
        self.copy_bytes(clone, saved, bytes)
    }

    fn finish_letters(
        &self,
        head: PointerValue<'c>,
        deliver: IntValue<'c>,
    ) -> Result<(), Ungenerated> {
        let b = &self.builder;
        let fail = |_| self.refuse("cell held letters did not \
                                    fit".into());
        let ptr = self.context.ptr_type(AddressSpace::default());
        let word = self.context.i64_type();
        let i32_t = self.context.i32_type();
        let depth = depth_global(self.context, self.module).as_pointer_value();
        let body_depth = self.load_at(depth, 0, i32_t.into())?.into_int_value();
        let caller_depth = b.build_int_sub(body_depth, i32_t.const_int(1, false), "")
            .map_err(fail)?;
        self.shallower(caller_depth)?;

        let slot = self.temp_slot(ptr.into())?;
        self.store_at(slot, 0, head.into())?;
        let function = self.function()?;
        let block = |name| self.context.append_basic_block(function, name);
        let pick = block("held_head");
        let pop = block("held_pop");
        let send = block("held_send");
        let discard = block("held_discard");
        let done = block("held_done");
        b.build_unconditional_branch(pick).map_err(fail)?;
        b.position_at_end(pick);
        let letter = self.load_at(slot, 0, ptr.into())?.into_pointer_value();
        let empty = b.build_is_null(letter, "").map_err(fail)?;
        b.build_conditional_branch(empty, done, pop).map_err(fail)?;
        b.position_at_end(pop);
        let next = self.load_at(letter, NEXT, ptr.into())?;
        self.store_at(slot, 0, next)?;
        b.build_conditional_branch(deliver, send, discard).map_err(fail)?;

        b.position_at_end(send);
        self.store_at(letter, NEXT, ptr.const_null().into())?;
        let addr = self.load_at(letter, TARGET, word.into())?;
        let mailbox = self.cell_slot(addr, "lang_cell_get")?;
        let closed = b.build_is_null(mailbox, "").map_err(fail)?;
        let site = self.load_at(self.cell_sites(), 0, i32_t.into())?.into_int_value();
        self.guard_site(closed, site)?;
        self.enqueue_letter(mailbox, letter)?;
        b.build_unconditional_branch(pick).map_err(fail)?;

        b.position_at_end(discard);
        self.run_envelope(ptr.const_null(), letter, 1)?;
        b.build_unconditional_branch(pick).map_err(fail)?;
        b.position_at_end(done);
        self.shallower(body_depth)
    }

    pub(super) fn cell_slot(
        &self,
        addr: BasicValueEnum<'c>,
        name: &str,
    ) -> Result<PointerValue<'c>, Ungenerated> {
        let call = self
            .builder
            .build_call(
                cell_slot_symbol(self.context, self.module, name),
                &[addr.into()],
                "",
            )
            .map_err(|_| self.refuse(format!("{name} call failed")))?;
        call.try_as_basic_value()
            .basic()
            .map(BasicValueEnum::into_pointer_value)
            .ok_or_else(|| self.refuse(format!("{name} returned \
                                                void")))
    }

    pub(super) fn cell_busy(
        &self,
        mailbox: PointerValue<'c>,
    ) -> Result<IntValue<'c>, Ungenerated> {
        let byte = self.context.i8_type();
        let busy = self.load_at(mailbox, BUSY, byte.into())?.into_int_value();
        self.compare(IntPredicate::NE, busy, byte.const_zero())
    }

    fn set_cell_busy(
        &self,
        mailbox: PointerValue<'c>,
        busy: bool,
    ) -> Result<(), Ungenerated> {
        let byte = self.context.i8_type().const_int(u64::from(busy), false);
        self.store_at(mailbox, BUSY, byte.into())
    }

    fn letter_type(&self) -> FunctionType<'c> {
        let ptr = self.context.ptr_type(AddressSpace::default());
        self.context.void_type().fn_type(
            &[ptr.into(), ptr.into(), self.context.i8_type().into()],
            false,
        )
    }

    pub(super) fn work_mailbox(
        &self,
        mailbox: PointerValue<'c>,
    ) -> Result<(), Ungenerated> {
        let work = self.cell_work()?;
        self.builder
            .build_call(work, &[mailbox.into()], "")
            .map_err(|_| self.refuse("cell work call failed".into()))?;
        Ok(())
    }

    fn cell_work(&self) -> Result<FunctionValue<'c>, Ungenerated> {
        const NAME: &str = "lang_cell_work";
        if let Some(work) = self.module.get_function(NAME) {
            return Ok(work);
        }
        let b = &self.builder;
        let fail = |_| self.refuse("cell work did not fit".into());
        let back = self.here()?;
        let ptr = self.context.ptr_type(AddressSpace::default());
        let ty = self.context.void_type().fn_type(&[ptr.into()], false);
        let work = self.module.add_function(NAME, ty, Some(Linkage::Private));
        let mailbox = work.get_first_param().unwrap().into_pointer_value();
        let block = |name| self.context.append_basic_block(work, name);
        let entry = block("entry");
        let head = block("head");
        let pop = block("pop");
        let last = block("last");
        let run = block("run");
        let done = block("done");

        b.position_at_end(entry);
        b.build_unconditional_branch(head).map_err(fail)?;
        b.position_at_end(head);
        let letter = self
            .load_at(mailbox, HEAD, ptr.into())?
            .into_pointer_value();
        let empty = b.build_is_null(letter, "").map_err(fail)?;
        b.build_conditional_branch(empty, done, pop).map_err(fail)?;
        b.position_at_end(pop);
        let next = self.load_at(letter, NEXT, ptr.into())?;
        self.store_at(mailbox, HEAD, next)?;
        let empty = b
            .build_is_null(next.into_pointer_value(), "")
            .map_err(fail)?;
        b.build_conditional_branch(empty, last, run).map_err(fail)?;
        b.position_at_end(last);
        self.store_at(mailbox, TAIL, next)?;
        b.build_unconditional_branch(run).map_err(fail)?;
        b.position_at_end(run);
        self.set_cell_busy(mailbox, true)?;
        self.run_envelope(mailbox, letter, 0)?;
        self.set_cell_busy(mailbox, false)?;
        b.build_unconditional_branch(head).map_err(fail)?;
        b.position_at_end(done);
        b.build_return(None).map_err(fail)?;
        b.position_at_end(back);
        Ok(work)
    }

    fn run_envelope(
        &self,
        mailbox: PointerValue<'c>,
        letter: PointerValue<'c>,
        mode: u64,
    ) -> Result<(), Ungenerated> {
        let ptr = self.context.ptr_type(AddressSpace::default());
        let adapter = self.load_at(letter, RUN, ptr.into())?.into_pointer_value();
        let mode = self.context.i8_type().const_int(mode, false);
        let fail = |_| self.refuse("cell envelope did not fit".into());
        self.builder.build_indirect_call(
            self.letter_type(),
            adapter,
            &[mailbox.into(), letter.into(), mode.into()],
            "",
        ).map_err(fail)?;
        self.builder.build_call(
            freeing_symbol(self.context, self.module),
            &[letter.into()],
            "",
        ).map_err(fail)?;
        Ok(())
    }

    pub(super) fn cell_message(
        &self,
        dest: Reg,
        letter: Letter,
        base: Reg,
        args: &[Reg],
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let message =
            self.body.cell_messages.get(&dest.0).ok_or_else(|| {
                self.refuse("cell message has no signature".into())
            })?;
        let handler =
            self.module.get_function(&message.handler).ok_or_else(|| {
                self.unsupported(format!(
                    "handler {} is not in the module",
                    message.handler
                ))
            })?;
        let addr = self.got(base)?;
        let values = args
            .iter()
            .map(|arg| self.raw(*arg))
            .collect::<Result<Vec<_>, _>>()?;
        let zero = self.context.i64_type().const_zero();
        let ptr = self.context.ptr_type(AddressSpace::default());
        if matches!(letter, Letter::Emit) {
            let envelope = self.cell_letter(message, handler, addr, &values)?;
            let frame = self.load_at(self.held_top(), 0, ptr.into())?.into_pointer_value();
            self.append_letter(frame, envelope)?;
            return Ok(zero.into());
        }
        let mailbox = self.cell_slot(addr, "lang_cell_get")?;
        let closed = self
            .builder
            .build_is_null(mailbox, "")
            .map_err(|_| self.refuse("cell slot test failed".into()))?;
        self.guard(closed, Reason::CellStopped)?;
        self.with_cell_site(|| match letter {
            Letter::Post => {
                let envelope =
                    self.cell_letter(message, handler, addr, &values)?;
                self.enqueue_letter(mailbox, envelope)?;
                Ok(zero.into())
            }
            Letter::Ask => {
                self.guard(self.cell_busy(mailbox)?, Reason::CellBusy)?;
                self.work_mailbox(mailbox)?;
                self.set_cell_busy(mailbox, true)?;
                let state = self.load_at(mailbox, STATE, ptr.into())?;
                let given: Vec<_> = std::iter::once(state)
                    .chain(values)
                    .map(Into::into)
                    .collect();
                let answer = self.call_with(handler, &given, None)?;
                self.set_cell_busy(mailbox, false)?;
                self.work_mailbox(mailbox)?;
                Ok(answer)
            }
            Letter::Emit => unreachable!(),
        })
    }

    fn cell_letter(
        &self,
        message: &CellMessage,
        handler: FunctionValue<'c>,
        addr: BasicValueEnum<'c>,
        args: &[BasicValueEnum<'c>],
    ) -> Result<PointerValue<'c>, Ungenerated> {
        let shapes = self.body.shapes;
        if message
            .params
            .iter()
            .any(|(kind, _)| crate::kind_size(*kind, shapes) == 0)
        {
            return Err(
                self.unsupported("cell letter argument has no \
                                  layout".into())
            );
        }
        let word = Kind::Int {
            bits: 64,
            signed: false,
        };
        let kinds = [Kind::Handle, Kind::Handle, word]
            .into_iter()
            .chain(message.params.iter().map(|(kind, _)| *kind))
            .chain([Kind::Unit]);
        let mut offsets: Vec<_> =
            closure::field_offsets(kinds, shapes).skip(3).collect();
        let bytes = offsets.pop().unwrap();
        let adapter = self.cell_adapter(message, handler, &offsets)?;
        let ptr = self.context.ptr_type(AddressSpace::default());
        let letter =
            self.alloc(self.context.i64_type().const_int(bytes, false))?;
        self.store_at(letter, NEXT, ptr.const_null().into())?;
        self.store_at(
            letter,
            RUN,
            adapter.as_global_value().as_pointer_value().into(),
        )?;
        self.store_at(letter, TARGET, addr)?;
        for (&offset, &arg) in offsets.iter().zip(args) {
            self.store_at(letter, offset, arg)?;
        }
        Ok(letter)
    }

    fn cell_adapter(
        &self,
        message: &CellMessage,
        handler: FunctionValue<'c>,
        offsets: &[u64],
    ) -> Result<FunctionValue<'c>, Ungenerated> {
        let name = format!("lang_cell_run_{}", message.handler);
        if let Some(adapter) = self.module.get_function(&name) {
            return Ok(adapter);
        }
        let b = &self.builder;
        let fail = |_| self.refuse("cell adapter did not fit".into());
        let back = self.here()?;
        let adapter = self.module.add_function(
            &name,
            self.letter_type(),
            Some(Linkage::Private),
        );
        let mailbox = adapter.get_nth_param(0).unwrap().into_pointer_value();
        let letter = adapter.get_nth_param(1).unwrap().into_pointer_value();
        let mode = adapter.get_nth_param(2).unwrap().into_int_value();
        let entry = self.context.append_basic_block(adapter, "entry");
        let run = self.context.append_basic_block(adapter, "run");
        let drop = self.context.append_basic_block(adapter, "drop");
        b.position_at_end(entry);
        let mut args = Vec::new();
        for (&offset, (kind, _)) in offsets.iter().zip(&message.params) {
            let ty = shape_of(self.context, *kind, self.body.shapes)
                .ok_or_else(|| {
                    self.unsupported(
                        "cell letter argument has no type".into(),
                    )
                })?;
            args.push(self.load_at(letter, offset, ty)?);
        }
        let running = self.compare(
            IntPredicate::EQ,
            mode,
            mode.get_type().const_zero(),
        )?;
        b.build_conditional_branch(running, run, drop)
            .map_err(fail)?;

        b.position_at_end(run);
        let ptr = self.context.ptr_type(AddressSpace::default());
        let state = self.load_at(mailbox, STATE, ptr.into())?;
        let given: Vec<_> = std::iter::once(state)
            .chain(args.iter().copied())
            .map(Into::into)
            .collect();
        let depth_site = self.load_at(self.cell_sites(), 4, self.context.i32_type().into())?;
        self.call_with(handler, &given, Some(depth_site.into_int_value()))?;
        b.build_return(None).map_err(fail)?;

        b.position_at_end(drop);
        for (arg, (_, held)) in args.into_iter().zip(&message.params) {
            self.drop_held_value(arg, held)?;
        }
        b.build_return(None).map_err(fail)?;
        b.position_at_end(back);
        Ok(adapter)
    }

    fn append_letter(
        &self,
        mailbox: PointerValue<'c>,
        letter: PointerValue<'c>,
    ) -> Result<(), Ungenerated> {
        let b = &self.builder;
        let fail = |_| self.refuse("cell enqueue did not fit".into());
        let ptr = self.context.ptr_type(AddressSpace::default());
        let tail = self
            .load_at(mailbox, TAIL, ptr.into())?
            .into_pointer_value();
        let function = self.function()?;
        let first = self.context.append_basic_block(function, "first_letter");
        let append =
            self.context.append_basic_block(function, "append_letter");
        let queued = self.context.append_basic_block(function, "queued");
        let empty = b.build_is_null(tail, "").map_err(fail)?;
        b.build_conditional_branch(empty, first, append)
            .map_err(fail)?;
        b.position_at_end(first);
        self.store_at(mailbox, HEAD, letter.into())?;
        b.build_unconditional_branch(queued).map_err(fail)?;
        b.position_at_end(append);
        self.store_at(tail, NEXT, letter.into())?;
        b.build_unconditional_branch(queued).map_err(fail)?;
        b.position_at_end(queued);
        self.store_at(mailbox, TAIL, letter.into())?;
        Ok(())
    }

    fn enqueue_letter(
        &self,
        mailbox: PointerValue<'c>,
        letter: PointerValue<'c>,
    ) -> Result<(), Ungenerated> {
        self.append_letter(mailbox, letter)?;
        let b = &self.builder;
        let fail = |_| self.refuse("cell enqueue did not fit".into());
        let function = self.function()?;
        let work = self.context.append_basic_block(function, "start_work");
        let done = self.context.append_basic_block(function, "posted");
        b.build_conditional_branch(self.cell_busy(mailbox)?, done, work)
            .map_err(fail)?;
        b.position_at_end(work);
        self.work_mailbox(mailbox)?;
        b.build_unconditional_branch(done).map_err(fail)?;
        b.position_at_end(done);
        Ok(())
    }
}
