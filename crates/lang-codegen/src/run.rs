use std::path::Path;

use inkwell::OptimizationLevel;
use inkwell::context::Context;
use inkwell::module::{Linkage, Module};
use inkwell::passes::PassBuilderOptions;
use inkwell::targets::{
    CodeModel, FileType, InitializationConfig, RelocMode, Target,
    TargetMachine,
};
use inkwell::values::{CallSiteValue, FunctionValue};

use crate::{
    Body, FileText, Planned, Refusal, Signature, Ungenerated,
    declare_all,
};

pub(crate) fn target_machine(
    unit: &str,
) -> Result<TargetMachine, Ungenerated> {
    let refuse = |why: &str| Ungenerated {
        name: unit.to_string(),
        why: why.to_string(),
        kind: Refusal::Internal,
        at: None,
    };
    Target::initialize_x86(&InitializationConfig::default());
    let triple = TargetMachine::get_default_triple();
    let target = Target::from_triple(&triple)
        .map_err(|_| refuse("the machine is not named"))?;
    target
        .create_target_machine(
            &triple,
            "generic",
            "",
            OptimizationLevel::Default,
            RelocMode::Default,
            CodeModel::Default,
        )
        .ok_or_else(|| refuse("the machine was not described"))
}

pub fn passes(
    module: &Module<'_>,
    unit: &str,
) -> Result<(), Ungenerated> {
    let machine = target_machine(unit)?;
    let options = PassBuilderOptions::create();
    options.set_verify_each(true);
    module
        .run_passes("default<O2>", &machine, options)
        .map_err(|why| Ungenerated {
            name: unit.to_string(),
            why: format!(
                "LLVM passes did not fit: {}",
                why.to_string().trim()
            ),
            kind: Refusal::Internal,
            at: None,
        })
}

pub fn jit_before(
    unit: &str,
    signatures: &[Signature],
    bodies: &[Body],
    runtime: &[(&str, usize)],
    files: &[FileText],
    planned: &[Planned],
    shapes: &[crate::Shape],
    before_run: impl FnOnce(),
) -> Result<(), Ungenerated> {
    let context = Context::create();
    let module = context.create_module(unit);
    declare_all(&context, &module, signatures, shapes)?;
    crate::body::define_all(
        &context, &module, bodies, files, planned, unit,
    )?;
    let refuse = |why: &str| Ungenerated {
        name: unit.to_string(),
        why: why.to_string(),
        kind: Refusal::Internal,
        at: None,
    };
    crate::body::whole(&module, unit)?;
    let main = module
        .get_function("main")
        .ok_or(refuse("no entry point in the module"))?;
    if main.count_basic_blocks() == 0 {
        return Err(no_body("main"));
    }
    let known: Vec<&str> = runtime.iter().map(|(n, _)| *n).collect();
    if let Some(name) = bodiless_from(main, &module, bodies, &known) {
        return Err(no_body(&name));
    }
    passes(&module, unit)?;
    let engine = module
        .create_jit_execution_engine(OptimizationLevel::Default)
        .map_err(|_| refuse("the engine does not start"))?;
    for (name, address) in runtime {
        if let Some(known) = module.get_function(name) {
            engine.add_global_mapping(&known, *address);
        }
    }
    unsafe {
        let entry = engine
            .get_function::<unsafe extern "C" fn()>("main")
            .map_err(|_| refuse("the entry point was not found"))?;
        before_run();
        entry.call();
    }
    Ok(())
}

pub fn jit(
    unit: &str,
    signatures: &[Signature],
    bodies: &[Body],
    runtime: &[(&str, usize)],
    files: &[FileText],
    planned: &[Planned],
    shapes: &[crate::Shape],
) -> Result<(), Ungenerated> {
    jit_before(
        unit, signatures, bodies, runtime, files, planned, shapes, || {},
    )
}

fn no_body(name: &str) -> Ungenerated {
    Ungenerated {
        name: name.to_string(),
        why: format!("`{name}` got no body"),
        kind: Refusal::NoBody,
        at: None,
    }
}

fn bodiless_from<'c>(
    from: FunctionValue<'c>,
    module: &Module<'c>,
    bodies: &[Body<'_>],
    runtime: &[&str],
) -> Option<String> {
    let mut seen = vec![from];
    let mut todo = vec![from];
    while let Some(function) = todo.pop() {
        let direct = function.get_basic_blocks().into_iter()
            .flat_map(|b| {
                std::iter::successors(b.get_first_instruction(), |i| {
                    i.get_next_instruction()
                })
                .filter_map(|i| {
                    let call = CallSiteValue::try_from(i).ok()?;
                    call.get_called_fn_value()
                })
            });
        let values = bodies.iter()
            .filter(|b| b.signature.name.as_bytes() == function.get_name().to_bytes())
            .flat_map(|b| b.graph.blocks.iter()
                .flat_map(|block| &block.instrs)
                .map(move |i| (b, i)))
            .filter_map(|(b, i)| match i {
                lang_graph::Instr::Set { op: lang_graph::Op::FnValue { name, .. }, .. } =>
                    module.get_function(name),
                lang_graph::Instr::Set { dest, op: lang_graph::Op::Message { .. }, .. } =>
                    b.cell_messages.get(&dest.0)
                        .and_then(|message| module.get_function(&message.handler)),
                _ => None,
            });
        for callee in direct.chain(values) {
            if seen.contains(&callee) {
                continue;
            }
            seen.push(callee);
            let name = callee.get_name().to_string_lossy();
            if callee.count_basic_blocks() > 0 {
                todo.push(callee);
            } else if callee.get_intrinsic_id() == 0
                && !runtime.contains(&name.as_ref())
            {
                return Some(name.into_owned());
            }
        }
    }
    None
}

fn runtime_names(module: &Module<'_>) -> Vec<String> {
    module
        .get_functions()
        .map(|f| f.get_name().to_string_lossy().into_owned())
        .filter(|name| crate::RUNTIME.contains(&name.as_str()))
        .collect()
}

fn entry_point<'c>(
    context: &'c Context,
    module: &inkwell::module::Module<'c>,
    main: inkwell::values::FunctionValue<'c>,
) -> Option<()> {
    main.as_global_value().set_name("lang_main");
    let i32_t = context.i32_type();
    let entry =
        module.add_function("main", i32_t.fn_type(&[], false), None);
    let builder = context.create_builder();
    builder
        .position_at_end(context.append_basic_block(entry, "entry"));
    builder.build_call(main, &[], "").ok()?;
    builder.build_return(Some(&i32_t.const_zero())).ok()?;
    Some(())
}

pub fn object(
    unit: &str,
    signatures: &[Signature],
    bodies: &[Body],
    where_to: &Path,
    files: &[FileText],
    planned: &[Planned],
    shapes: &[crate::Shape],
) -> Result<(), Ungenerated> {
    let context = Context::create();
    let module = context.create_module(unit);
    declare_all(&context, &module, signatures, shapes)?;
    crate::body::define_all(
        &context, &module, bodies, files, planned, unit,
    )?;
    let refuse = |why: &str| Ungenerated {
        name: unit.to_string(),
        why: why.to_string(),
        kind: Refusal::Internal,
        at: None,
    };
    crate::body::whole(&module, unit)?;
    let main = module
        .get_function("main")
        .ok_or(refuse("no entry point in the module"))?;
    if main.count_basic_blocks() == 0 {
        return Err(no_body("main"));
    }
    let names = runtime_names(&module);
    let known: Vec<&str> = names.iter().map(String::as_str).collect();
    if let Some(name) = bodiless_from(main, &module, bodies, &known) {
        return Err(no_body(&name));
    }
    entry_point(&context, &module, main)
        .ok_or(refuse("the entry point did not fit"))?;
    let machine = target_machine(unit)?;
    passes(&module, unit)?;
    bodies_local(&module);
    machine
        .write_to_file(&module, FileType::Object, where_to)
        .map_err(|why| Ungenerated {
            name: where_to.display().to_string(),
            why: format!(
                "the object file {} was not written: {why}",
                where_to.display()
            ),
            kind: Refusal::Output,
            at: None,
        })
}

fn bodies_local(module: &Module<'_>) {
    for function in module.get_functions() {
        let name = function.get_name().to_string_lossy();
        if function.count_basic_blocks() == 0
            || name == "main"
            || name == "lang_main"
            || function.get_linkage() == Linkage::Private
        {
            continue;
        }
        function.set_linkage(Linkage::Internal);
    }
}
