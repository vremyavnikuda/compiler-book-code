use inkwell::types::{BasicMetadataTypeEnum, BasicType, FunctionType};
use inkwell::values::BasicMetadataValueEnum;
use lang_graph::Reg;

use super::*;

fn with_environment<'c>(
    context: &'c Context,
    result: Option<BasicTypeEnum<'c>>,
    params: impl IntoIterator<Item = BasicMetadataTypeEnum<'c>>,
) -> FunctionType<'c> {
    let ptr = context.ptr_type(AddressSpace::default());
    let params: Vec<_> = std::iter::once(ptr.into()).chain(params).collect();
    match result {
        Some(ty) => ty.fn_type(&params, false),
        None => context.void_type().fn_type(&params, false),
    }
}

impl<'a, 'c> Writing<'a, 'c> {
    fn callback_type(
        &self,
        reg: Reg,
    ) -> Result<FunctionType<'c>, Ungenerated> {
        let sig = self.body.function_places.get(&reg.0).ok_or_else(|| {
            self.refuse("missing function value signature".into())
        })?;
        let ty = |kind| {
            shape_of(self.context, kind, self.body.shapes).ok_or_else(|| {
                self.unsupported(
                    "function value signature is not generated".into(),
                )
            })
        };
        let params = sig
            .params
            .iter()
            .map(|kind| ty(*kind).map(Into::into))
            .collect::<Result<Vec<_>, _>>()?;
        let result = if sig.result == Kind::Unit {
            None
        } else {
            Some(ty(sig.result)?)
        };
        Ok(with_environment(self.context, result, params))
    }

    pub(super) fn function_value(
        &self,
        reg: Reg,
        name: &str,
        captured: &[Reg],
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        if !captured.is_empty() {
            return self.capturing_value(reg, name, captured);
        }
        let target = self.module.get_function(name).ok_or_else(|| {
            self.unsupported(format!("function {name} is not in the \
                                      module"))
        })?;
        let ty = target.get_type();
        let wrapped = with_environment(
            self.context,
            ty.get_return_type(),
            ty.get_param_types().into_iter().map(Into::into),
        );
        assert_eq!(self.callback_type(reg)?, wrapped);
        let mut wrapper_name = format!("lang_fnwrap_{name}");
        if self
            .module
            .get_function(&wrapper_name)
            .is_some_and(|f| f.get_linkage() != Linkage::Private)
        {
            wrapper_name.push('.');
        }
        let wrapper = match self.module.get_function(&wrapper_name) {
            Some(wrapper) => wrapper,
            None => {
                let wrapper = self.module.add_function(
                    &wrapper_name,
                    wrapped,
                    Some(Linkage::Private),
                );
                let builder = self.context.create_builder();
                builder.position_at_end(
                    self.context.append_basic_block(wrapper, "entry"),
                );
                let args: Vec<_> = wrapper
                    .get_param_iter()
                    .skip(1)
                    .map(Into::into)
                    .collect();
                let call =
                    builder.build_call(target, &args, "").map_err(|_| {
                        self.refuse(
                            "function wrapper call did not fit".into(),
                        )
                    })?;
                let result = call.try_as_basic_value().basic();
                builder
                    .build_return(
                        result.as_ref().map(|v| v as &dyn BasicValue),
                    )
                    .map_err(|_| {
                        self.refuse(
                            "function wrapper return did not \
                             fit".into(),
                        )
                    })?;
                wrapper
            }
        };
        let ptr = self.context.ptr_type(AddressSpace::default());
        let shape = shape_of(self.context, Kind::Closure, self.body.shapes)
            .expect("closure shape")
            .into_struct_type();
        Ok(shape
            .const_named_struct(&[
                wrapper.as_global_value().as_pointer_value().into(),
                ptr.const_null().into(),
            ])
            .into())
    }

    fn capturing_value(
        &self,
        reg: Reg,
        name: &str,
        captured: &[Reg],
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let target = self.module.get_function(name).ok_or_else(|| {
            self.unsupported(format!("function {name} is not in the \
                                      module"))
        })?;
        assert_eq!(self.callback_type(reg)?, target.get_type());
        let mut kinds = Vec::with_capacity(captured.len());
        let mut fields = Vec::with_capacity(captured.len());
        for r in captured {
            let kind = self.body.places.get(&r.0).copied().ok_or_else(
                || self.refuse("captured value has no kind".into()),
            )?;
            let held = self
                .body
                .held_places
                .get(&r.0)
                .cloned()
                .unwrap_or(Held::Flat);
            kinds.push(kind);
            fields.push((kind, held));
        }
        let drop_name = format!("lang_drop_env_{name}");
        let drop = match self.module.get_function(&drop_name) {
            Some(done) => done,
            None => drop_environment(
                self.context,
                self.module,
                self.body.shapes,
                &drop_name,
                &fields,
            )
            .ok_or_else(|| {
                self.unsupported("closure environment release".into())
            })?,
        };
        let offsets: Vec<u64> = field_offsets(
            std::iter::once(Kind::Handle).chain(kinds.iter().copied()),
            self.body.shapes,
        )
        .skip(1).collect();
        let size = (kinds.iter().map(|kind| {
            u64::from(crate::kind_size(*kind, self.body.shapes))
        }).sum::<u64>())
        + u64::from(crate::kind_size(Kind::Handle, self.body.shapes));
        let alloc = super::alloc_symbol(self.context, self.module);
        let size = self.context.i64_type().const_int(size, false);
        let answer = self
            .builder.build_call(alloc, &[size.into()], "")
            .map_err(|_| self.refuse("allocation did not \
                                      fit".into()))?;
        let env = answer
            .try_as_basic_value()
            .basic()
            .ok_or_else(|| self.refuse("no environment \
                                        memory".into()))?
            .into_pointer_value();
        let drop_ptr = drop.as_global_value().as_pointer_value();
        store_at(
            self.context,
            &self.builder,
            env,
            0,
            drop_ptr.into(),
        )
        .ok_or_else(|| {
            self.unsupported("closure environment write".into())
        })?;
        for (at, r) in offsets.iter().zip(captured) {
            let value = self.got(*r)?;
            store_at(
                self.context,
                &self.builder,
                env,
                *at,
                value,
            )
            .ok_or_else(|| {
                self.unsupported("closure environment write".into())
            })?;
        }
        let shape = shape_of(self.context, Kind::Closure, self.body.shapes)
            .expect("closure shape")
            .into_struct_type();
        let pair = self
            .builder
            .build_insert_value(
                shape.get_undef(),
                target.as_global_value().as_pointer_value(),
                0,
                "",
            )
            .map_err(|_| self.refuse("closure target did not \
                                      fit".into()))?;
        let pair = self
            .builder
            .build_insert_value(pair, env, 1, "")
            .map_err(|_| self.refuse("closure env did not \
                                      fit".into()))?;
        Ok(pair.into_struct_value().into())
    }

    pub(super) fn call_value(
        &self,
        callee: Reg,
        args: &[Reg],
        result: Kind,
    ) -> Result<BasicValueEnum<'c>, Ungenerated> {
        let value = self.got(callee)?.into_struct_value();
        let part = |index| {
            self.builder
                .build_extract_value(value, index, "")
                .map_err(|_| {
                    self.refuse("closure field did not fit".into())
                })
        };
        let target = part(0)?.into_pointer_value();
        let mut given: Vec<BasicMetadataValueEnum<'c>> =
            vec![part(1)?.into()];
        for arg in args {
            given.push(self.raw(*arg)?.into());
        }
        let signature = self.callback_type(callee)?;
        assert_eq!(
            signature,
            with_environment(
                self.context,
                shape_of(self.context, result, self.body.shapes),
                args.iter().map(|arg| self
                    .raw(*arg)
                    .expect("checked argument")
                    .get_type()
                    .into()),
            ),
        );
        let before = self.deeper(None)?;
        let answered = self
            .builder
            .build_indirect_call(signature, target, &given, "")
            .map_err(|_| self.refuse("indirect call did not \
                                      fit".into()))?;
        self.shallower(before)?;
        self.drop_temporary_if_needed(callee)?;
        let got = answered
            .try_as_basic_value()
            .basic()
            .unwrap_or_else(|| {
                self.context.i64_type().const_zero().into()
            });
        self.received_after(got, result)
    }
}

pub(super) fn field_offsets<'a>(
    kinds: impl Iterator<Item = Kind> + 'a,
    shapes: &'a [crate::Shape],
) -> impl Iterator<Item = u64> + 'a {
    kinds.scan(0, |offset, kind| {
        let at = *offset;
        *offset += u64::from(crate::kind_size(kind, shapes));
        Some(at)
    })
}

fn offset<'c>(
    context: &'c Context,
    builder: &Builder<'c>,
    place: PointerValue<'c>,
    at: u64,
) -> Option<PointerValue<'c>> {
    let at = context.i64_type().const_int(at, false);
    unsafe { builder.build_gep(context.i8_type(), place, &[at], "").ok() }
}

pub(super) fn load_at<'c>(
    context: &'c Context,
    builder: &Builder<'c>,
    place: PointerValue<'c>,
    at: u64,
    ty: BasicTypeEnum<'c>,
) -> Option<BasicValueEnum<'c>> {
    let value = builder
        .build_load(ty, offset(context, builder, place, at)?, "")
        .ok()?;
    value.as_instruction_value()?.set_alignment(1).ok()?;
    Some(value)
}

pub(super) fn store_at<'c>(
    context: &'c Context,
    builder: &Builder<'c>,
    place: PointerValue<'c>,
    at: u64,
    value: BasicValueEnum<'c>,
) -> Option<()> {
    let store = builder
        .build_store(offset(context, builder, place, at)?, value)
        .ok()?;
    store.set_alignment(1).ok()?;
    Some(())
}

pub(super) fn drop_environment<'c>(
    context: &'c Context,
    module: &Module<'c>,
    shapes: &[crate::Shape],
    name: &str,
    captured: &[(Kind, Held)],
) -> Option<FunctionValue<'c>> {
    let ptr = context.ptr_type(AddressSpace::default());
    let kinds = std::iter::once(Kind::Handle)
        .chain(captured.iter().map(|(kind, _)| *kind));
    let fields = kinds
        .clone()
        .map(|kind| shape_of(context, kind, shapes))
        .collect::<Option<Vec<_>>>()?;
    let layout = context.struct_type(&fields, true);
    debug_assert_eq!(layout.count_fields() as usize, 1 + captured.len());
    let drop = module.add_function(
        name,
        context.void_type().fn_type(&[ptr.into()], false),
        Some(Linkage::Private),
    );
    let builder = context.create_builder();
    builder.position_at_end(context.append_basic_block(drop, "entry"));
    let env = drop.get_first_param()?.into_pointer_value();
    for (at, (_, held)) in field_offsets(kinds, shapes)
        .skip(1)
        .zip(captured)
    {
        if *held == Held::Flat {
            continue;
        }
        let target = drop_symbol(context, module, shapes, held)?;
        let arg = if by_handle(held) {
            load_at(context, &builder, env, at, ptr.into())?
        } else {
            offset(context, &builder, env, at)?.into()
        };
        builder.build_call(target, &[arg.into()], "").ok()?;
    }
    builder
        .build_call(freeing_symbol(context, module), &[env.into()], "")
        .ok()?;
    builder.build_return(None).ok()?;
    Some(drop)
}

#[cfg(test)]
mod tests {
    use inkwell::values::AnyValue;

    use super::*;

    #[test]
    fn packed_environment_drops_from_the_first_capture_to_the_last() {
        let context = Context::create();
        let module = context.create_module("closures");
        let captured = [
            (Kind::Bool, Held::Flat),
            (Kind::Decimal, Held::Flat),
            (Kind::Closure, Held::Closure),
            (Kind::Text, Held::Text),
        ];
        let shapes = &[];
        let slots = std::iter::once(Kind::Handle)
            .chain(captured.iter().map(|(kind, _)| *kind));
        assert_eq!(
            field_offsets(slots, shapes).collect::<Vec<_>>(),
            [0, 8, 9, 29, 45],
        );
        let drop = drop_environment(
            &context, &module, shapes, "drop_env", &captured,
        )
        .unwrap();
        module.verify().unwrap();
        let body = drop.print_to_string().to_string();
        assert!(
            body.contains("i64 29") && body.contains("i64 45"),
            "{body}"
        );
        assert!(body.contains("align 1"), "{body}");
        assert_eq!(
            body.matches("call void @lang_free(").count(),
            1,
            "{body}"
        );
        let closure = module.get_function("lang_drop_c").unwrap();
        let body = closure.print_to_string().to_string();
        assert!(
            body.contains("i64 8") && body.contains("align 1"),
            "{body}"
        );
        assert!(body.contains("icmp eq ptr"), "{body}");
    }
}
