use super::{
    AddressSpace, Held, IntPredicate, IntValue, Kind, Linkage, PointerValue,
    Ungenerated, Writing, closure, copy_list_symbol,
};

impl<'a, 'c> Writing<'a, 'c> {
    pub(super) fn copy_bytes(
        &self,
        to: PointerValue<'c>,
        from: PointerValue<'c>,
        bytes: IntValue<'c>,
    ) -> Result<(), Ungenerated> {
        self.builder.build_memcpy(to, 1, from, 1, bytes)
            .map_err(|_| self.refuse("cell state bytes did not \
                                      fit".into()))?;
        Ok(())
    }

    pub(super) fn clone_object(
        &self,
        id: u32,
        original: PointerValue<'c>,
    ) -> Result<PointerValue<'c>, Ungenerated> {
        self.clone_block(id, original, false)
    }

    fn clone_block(
        &self,
        id: u32,
        original: PointerValue<'c>,
        boxed: bool,
    ) -> Result<PointerValue<'c>, Ungenerated> {
        let shape = &self.body.shapes[id as usize];
        let name = format!("lang_clone_{}{id}", if boxed { 'b' } else { 'o' });
        let ptr = self.context.ptr_type(AddressSpace::default());
        let b = &self.builder;
        let fail = |_| self.refuse("cell state clone did not \
                                    fit".into());
        let function = if let Some(function) = self.module.get_function(&name) {
            function
        } else {
            let back = self.here()?;
            let ty = ptr.fn_type(&[ptr.into()], false);
            let function = self.module.add_function(&name, ty, Some(Linkage::Private));
            let src = function.get_first_param().unwrap().into_pointer_value();
            b.position_at_end(self.context.append_basic_block(function, "entry"));
            let copy = self.context.append_basic_block(function, "copy");
            let unchanged = self.context.append_basic_block(function, "unchanged");
            let i64_t = self.context.i64_type();
            let null = b.build_is_null(src, "").map_err(fail)?;
            let skip = if boxed {
                let bits = b.build_ptr_to_int(src, i64_t, "").map_err(fail)?;
                let low = b.build_and(bits, i64_t.const_int(1, false), "").map_err(fail)?;
                let tagged = self.compare(IntPredicate::NE, low, i64_t.const_zero())?;
                b.build_or(null, tagged, "").map_err(fail)?
            } else {
                null
            };
            b.build_conditional_branch(skip, unchanged, copy).map_err(fail)?;
            b.position_at_end(unchanged);
            b.build_return(Some(&src)).map_err(fail)?;
            b.position_at_end(copy);
            let kind = if boxed && !shape.variants.is_empty() {
                Kind::Variant(id)
            } else {
                Kind::Record(id)
            };
            let size = crate::kind_size(kind, self.body.shapes) + u32::from(boxed);
            let bytes = i64_t.const_int(u64::from(size), false);
            let dst = self.alloc(bytes)?;
            self.copy_bytes(dst, src, bytes)?;
            if boxed {
                self.clone_present(dst, &shape.held)?;
            } else if let Held::Object(_, fields) = &shape.held {
                self.clone_fields(dst, &shape.fields, fields)?;
            } else {
                return Err(self.refuse("cell state has no object \
                                        layout".into()));
            }
            b.build_return(Some(&dst)).map_err(fail)?;
            b.position_at_end(back);
            function
        };
        b.build_call(function, &[original.into()], "").map_err(fail)?
            .try_as_basic_value().basic().map(|value| value.into_pointer_value())
            .ok_or_else(|| self.refuse("cell state clone returned \
                                        void".into()))
    }

    fn clone_fields(
        &self,
        dst: PointerValue<'c>,
        kinds: &[Kind],
        held: &[Held],
    ) -> Result<(), Ungenerated> {
        let offsets = closure::field_offsets(kinds.iter().copied(), self.body.shapes);
        for (offset, field) in offsets.zip(held) {
            self.clone_owned_at(dst, offset, field)?;
        }
        Ok(())
    }

    fn clone_present(&self, dst: PointerValue<'c>, inner: &Held) -> Result<(), Ungenerated> {
        if *inner == Held::Flat {
            return Ok(());
        }
        let b = &self.builder;
        let fail = |_| self.refuse("optional cell field clone did not \
                                    fit".into());
        let function = self.function()?;
        let there = self.context.append_basic_block(function, "present");
        let done = self.context.append_basic_block(function, "optional_done");
        let flag = self.load_at(dst, 0, self.context.bool_type().into())?.into_int_value();
        b.build_conditional_branch(flag, there, done).map_err(fail)?;
        b.position_at_end(there);
        self.clone_owned_at(dst, 1, inner)?;
        b.build_unconditional_branch(done).map_err(fail)?;
        b.position_at_end(done);
        Ok(())
    }

    fn clone_owned_at(
        &self,
        base: PointerValue<'c>,
        offset: u64,
        held: &Held,
    ) -> Result<(), Ungenerated> {
        if *held == Held::Flat {
            return Ok(());
        }
        let shapes = self.body.shapes;
        let ptr = self.context.ptr_type(AddressSpace::default());
        let place = self.byte_at(base, self.context.i64_type().const_int(offset, false))?;
        let handle = || self.load_at(place, 0, ptr.into()).map(|v| v.into_pointer_value());
        let copy = match held {
            Held::Text => self.copy_held(handle()?.into(), held)?.into_pointer_value(),
            Held::Object(id, _) | Held::Again(id) => self.clone_object(*id, handle()?)?,
            Held::Boxed(id) => self.clone_block(*id, handle()?, true)?,
            Held::Record(id, fields) => {
                return self.clone_fields(place, &shapes[*id as usize].fields, fields);
            }
            Held::Variant(id, cases) => return self.clone_variant(place, *id, cases),
            Held::Maybe(inner) => return self.clone_present(place, inner),
            Held::List(kind, item) => {
                self.clone_items(handle()?, &[*kind], std::slice::from_ref(item.as_ref()))?
            }
            Held::Map(k, v, kh, vh) => {
                self.clone_items(handle()?, &[*k, *v], &[(**kh).clone(), (**vh).clone()])?
            }
            Held::Closure => return Err(self.unsupported(
                "capturing closure in cell state".into())),
            Held::Flat => unreachable!(),
        };
        self.store_at(place, 0, copy.into())
    }

    fn clone_items(
        &self,
        src: PointerValue<'c>,
        kinds: &[Kind],
        fields: &[Held],
    ) -> Result<PointerValue<'c>, Ungenerated> {
        let b = &self.builder;
        let fail = |_| self.refuse("cell collection clone did not \
                                    fit".into());
        let i64_t = self.context.i64_type();
        let step: u32 = kinds.iter().map(|&kind| crate::kind_size(kind, self.body.shapes)).sum();
        let step = i64_t.const_int(u64::from(step), false);
        let copy = copy_list_symbol(self.context, self.module)
            .ok_or_else(|| self.refuse("cell collection has no byte \
                                        copy".into()))?;
        let dst = b.build_call(copy, &[src.into(), step.into()], "").map_err(fail)?
            .try_as_basic_value().basic().ok_or_else(|| self.refuse("cell collection clone returned void".into()))?
            .into_pointer_value();
        if fields.iter().any(|field| *field != Held::Flat) {
            let (len, items) = self.header(dst)?;
            self.each_index(len, &|index| {
                let off = b.build_int_mul(index, step, "").map_err(fail)?;
                self.clone_fields(self.byte_at(items, off)?, kinds, fields)
            })?;
        }
        Ok(dst)
    }

    fn clone_variant(
        &self,
        dst: PointerValue<'c>,
        id: u32,
        cases: &[Vec<Held>],
    ) -> Result<(), Ungenerated> {
        let shape = &self.body.shapes[id as usize];
        let tag_bytes = crate::tag_bytes(shape);
        if tag_bytes == 0 {
            return self.clone_fields(dst, &shape.variants[0].fields, &cases[0]);
        }
        let b = &self.builder;
        let fail = |_| self.refuse("cell variant clone did not \
                                    fit".into());
        let function = self.function()?;
        let start = self.here()?;
        let done = self.context.append_basic_block(function, "variant_done");
        let tag_ty = crate::tag_type(self.context, shape);
        let tag = self.load_at(dst, 0, tag_ty.into())?.into_int_value();
        let skip = self.context.i64_type().const_int(u64::from(tag_bytes), false);
        let data = self.byte_at(dst, skip)?;
        let mut targets = Vec::new();
        for (index, (case, fields)) in shape.variants.iter().zip(cases).enumerate() {
            if fields.iter().all(|field| *field == Held::Flat) {
                continue;
            }
            let branch = self.context.append_basic_block(function, "variant_case");
            targets.push((tag_ty.const_int(index as u64, false), branch));
            b.position_at_end(branch);
            self.clone_fields(data, &case.fields, fields)?;
            b.build_unconditional_branch(done).map_err(fail)?;
        }
        b.position_at_end(start);
        b.build_switch(tag, done, &targets).map_err(fail)?;
        b.position_at_end(done);
        Ok(())
    }
}
