// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! This file contains functions related to codegenning MIR functions into gotoc

use crate::args::ExtraChecks;
use crate::codegen_cprover_gotoc::GotocCtx;
use crate::codegen_cprover_gotoc::codegen::block::{loop_heads, reverse_postorder};
use crate::codegen_cprover_gotoc::overrides::is_loop_contract_register;
use crate::kani_middle::attributes::KaniAttributes;
use crate::kani_middle::readable_name;
use crate::kani_middle::transform::check_aliasing;
use cbmc::InternString;
use cbmc::InternedString;
use cbmc::goto_program::{Expr, Location, Stmt, Symbol};
use rustc_public::CrateDef;
use rustc_public::mir::mono::{Instance, InstanceKind};
use rustc_public::mir::{
    BasicBlockIdx, Body, Local, Place, ProjectionElem, Rvalue, StatementKind, TerminatorKind,
};
use rustc_public::ty::{RigidTy, TyKind};
use std::collections::{BTreeMap, HashSet};
use tracing::{debug, debug_span};

/// Codegen MIR functions into gotoc
impl GotocCtx<'_, '_> {
    /// The name of the goto function of `instance` (see `check_aliasing::goto_function_name`).
    pub fn goto_function_name(&self, instance: Instance) -> String {
        check_aliasing::goto_function_name(
            instance,
            self.queries.args().ub_check.contains(&ExtraChecks::Aliasing),
        )
    }

    /// The heads of the loops of `body` with a loop invariant, i.e. the targets of the calls to
    /// the functions that register loop contracts (see `LoopInvariantRegister`).
    fn loop_contract_heads(&self, body: &Body) -> Vec<BasicBlockIdx> {
        body.blocks
            .iter()
            .filter_map(|block| match &block.terminator.kind {
                TerminatorKind::Call { func, target: Some(target), .. } => {
                    let TyKind::RigidTy(RigidTy::FnDef(def, _)) =
                        func.ty(body.locals()).ok()?.kind()
                    else {
                        return None;
                    };
                    (KaniAttributes::for_def_id(self.tcx, def.def_id()).fn_marker()
                        == Some(rustc_span::Symbol::intern("kani_register_loop_contract")))
                    .then_some(*target)
                }
                _ => None,
            })
            .collect()
    }

    /// Declare variables according to their index.
    /// - Index 0 represents the return value.
    /// - Indices [1, N] represent the function parameters where N is the number of parameters.
    /// - Indices that are greater than N represent local variables.
    fn codegen_declare_variables(&mut self, body: &Body, function_name: InternedString) {
        let ldecls = body.local_decls();
        let num_args = body.arg_locals().len();
        // Nothing reads the shadow memory of the locals of a quantifier or loop invariant copy.
        let shadowed =
            if self.current_fn().is_quantifier_copy() || self.current_fn().is_invariant_copy() {
                HashSet::new()
            } else {
                self.aliasing_shadowed_locals(body)
            };
        // With the aliasing checks, CBMC gives visible variables shadow memory, which it cannot
        // initialize for some zero-sized types (`[(); usize::MAX]`); they hold no pointers.
        let aliasing_checks = self.queries.args().ub_check.contains(&ExtraChecks::Aliasing);
        // CBMC initializes the shadow memory of every visible variable when it is declared. The
        // checks never read the shadow memory of a variable whose address is not taken in a
        // function they do not instrument (the aliasing model and Kani's functions), so hide
        // those: otherwise each call to a model function initializes shadow memory for each of
        // its locals, which is most of the symbolic execution of some harnesses.
        let hide_unshadowed = aliasing_checks
            && (!check_aliasing::is_instrumented(self.current_fn().instance_stable())
                || self.current_fn().is_quantifier_copy()
                || self.current_fn().is_invariant_copy());
        for (lc, ldata) in ldecls {
            if Some(lc) == body.spread_arg() {
                // We have already added this local in the function prelude, so
                // skip adding it again here.
                continue;
            }
            let base_name = self.codegen_var_base_name(&lc);
            let name = self.codegen_var_name(&lc);
            // Unsized-by-value arguments (`unsized_fn_params`) are represented as fat pointers,
            // consistent with `fn_typ` and `codegen_local`.
            let var_type = if self.is_unsized_by_value_arg(lc) {
                self.codegen_ty_ref_stable(ldata.ty)
            } else {
                self.codegen_ty_stable(ldata.ty)
            };
            let loc = self.codegen_span_stable(ldata.span);
            // Indices [1, N] represent the function parameters where N is the number of parameters.
            // Except that ZST fields are not included as parameters.
            let sym = Symbol::variable(
                name.clone(),
                base_name,
                var_type,
                self.codegen_span_stable(ldata.span),
            )
            .with_is_hidden(
                ((!self.is_user_variable(&lc) || hide_unshadowed) && !shadowed.contains(&lc))
                    || (aliasing_checks && self.is_zst_stable(ldata.ty)),
            )
            .with_is_parameter((lc > 0 && lc <= num_args) && !self.is_zst_stable(ldata.ty));
            let sym_e = sym.to_expr();
            self.symbol_table.insert(sym);

            // Store the parameter symbols of the function, which will be used for function
            // inlining.
            if lc > 0 && lc <= num_args {
                self.symbol_table.insert_parameter(function_name, name);
            }

            // Index 0 represents the return value, which does not need to be
            // declared in the first block
            if lc < 1 || lc > body.arg_locals().len() {
                let init = self.codegen_default_initializer(&sym_e);
                self.current_fn_mut().push_onto_block(Stmt::decl(sym_e, init, loc));
            }
        }
    }

    /// The locals whose address is taken, when the aliasing checks are on: they may hold
    /// pointers whose tags are in CBMC's shadow memory, which CBMC does not give to hidden
    /// (auxiliary) variables.
    fn aliasing_shadowed_locals(&self, body: &Body) -> HashSet<Local> {
        if !self.queries.args().ub_check.contains(&ExtraChecks::Aliasing) {
            return HashSet::new();
        }
        let is_local = |place: &Place| {
            !place.projection.iter().any(|elem| matches!(elem, ProjectionElem::Deref))
        };
        // The locals of loop invariants stay hidden: CBMC would otherwise havoc them with the
        // loop's write set (see `loop_invariant_locals`).
        let invariant_closures =
            check_aliasing::loop_invariant_locals(self.tcx, &body.blocks, body.locals());
        // A drop passes the address of the dropped place to its drop glue.
        let dropped = body.blocks.iter().filter_map(|block| match &block.terminator.kind {
            TerminatorKind::Drop { place, .. } if is_local(place) => Some(place.local),
            _ => None,
        });
        body.blocks
            .iter()
            .flat_map(|block| &block.statements)
            .filter_map(|stmt| match &stmt.kind {
                StatementKind::Assign(
                    _,
                    Rvalue::Ref(_, _, place) | Rvalue::AddressOf(_, place),
                ) if is_local(place) => Some(place.local),
                _ => None,
            })
            .chain(dropped)
            .filter(|local| !invariant_closures.contains(local))
            .collect()
    }

    pub fn codegen_function(&mut self, instance: Instance) {
        let name = self.goto_function_name(instance);
        let old_sym = self.symbol_table.lookup(&name).unwrap();

        let _trace_span = debug_span!("CodegenFunction", name = instance.name()).entered();
        if old_sym.is_function_definition() {
            debug!("Double codegen of {:?}", old_sym);
        } else {
            assert!(old_sym.is_function());
            if self.is_unsupported_variadic(instance) {
                // Kani cannot model such a function (c.f. `is_unsupported_variadic`), and CBMC
                // cannot convert a body whose parameters it has no symbols for, so leave the
                // symbol a declaration. Calls to it are replaced by an unsupported-construct
                // stub, so the missing body is never reached.
                return;
            }
            let body = self.transformer.body(self.tcx, instance);
            self.set_current_fn(instance, &body);
            self.print_instance(instance, &body);
            self.codegen_function_prelude(&body);
            self.codegen_declare_variables(&body, name.clone().into());

            // Direct calls to Kani intrinsics are replaced at the call site. An indirect call
            // through a function pointer reaches the intrinsic's body instead, so intrinsics
            // that support reification must also emit their semantics in that body.
            if let Some(hook) = self.hooks.hook_applies(self.tcx, instance) {
                let parameters = self
                    .symbol_table
                    .lookup_parameters(&name)
                    .into_iter()
                    .flatten()
                    .map(|parameter| self.symbol_table.lookup(*parameter).unwrap().to_expr())
                    .collect();
                if let Some(entry) =
                    hook.codegen_function_entry(self, parameters, instance.def.span())
                {
                    self.current_fn_mut().push_onto_block(entry);
                }
            }

            // Get the order from internal body for now.
            let blocks: Vec<_> = reverse_postorder(&body).collect();
            if self.queries.args().unstable_features.iter().any(|arg| arg == "loop-contracts")
                && body.var_debug_info.iter().any(|info| info.name == "kani_loop_decreases")
            {
                // Used to attach decreases clauses to their loops. The head of a loop with a loop
                // invariant has no back edge if the body of the loop always exits.
                let mut heads = loop_heads(&body, &blocks);
                heads.extend(self.loop_contract_heads(&body));
                self.current_fn_mut().loop_decreases_mut().loop_heads = heads;
            }
            blocks.into_iter().for_each(|bb| self.codegen_block(bb, &body.blocks[bb]));
            // Report the decreases clauses that were not attached to a loop, e.g. the clause of a
            // loop without a loop invariant.
            let clauses = std::mem::take(self.current_fn_mut().loop_decreases_mut());
            for decreases in clauses.pending.into_iter().chain(clauses.by_head.into_values()) {
                self.report_ignored_loop_decreases(decreases.span);
            }

            let loc = self.codegen_span_stable(instance.def.span());
            let stmts = self.current_fn_mut().extract_block();
            let goto_body = Stmt::block(stmts, loc);
            self.symbol_table.update_fn_declaration_with_definition(&name, goto_body);
            self.reset_current_fn();
        }
    }

    /// Codegen, under another name, the goto function that quantifier predicates use for
    /// `instance`, and return that name. Kani encodes a quantifier by the value of its predicate,
    /// so the program does not run the predicate's code: the body leaves out the instrumentation of
    /// the program's executions (the aliasing checks, see `BodyTransformation::quantifier_body`),
    /// while the program's own calls of `instance` keep its instrumented function. `None` when the
    /// predicate uses the program's function: without the aliasing checks, for a function that
    /// they do not instrument, and for a body with a loop contract or a decreases clause.
    pub fn codegen_quantifier_copy(&mut self, instance: Instance) -> Option<String> {
        if !self.queries.args().ub_check.contains(&ExtraChecks::Aliasing)
            || !check_aliasing::is_instrumented(instance)
            || !instance.has_body()
            || self.is_unsupported_variadic(instance)
        {
            return None;
        }
        let original: InternedString = self.goto_function_name(instance).into();
        if let Some(copy) = self.quantifier_copies.get(&original) {
            return Some(copy.to_string());
        }
        let body = self.transformer.quantifier_body(self.tcx, instance)?;
        if body.var_debug_info.iter().any(|info| info.name == "kani_loop_decreases") {
            return None;
        }
        let name = format!("{original}::quantifier_predicate");
        let readable = format!("{} (in a quantifier's predicate)", readable_name(instance));
        self.quantifier_copies.insert(original, (&name).into());
        // The quantifier hook asks for the copy while it codegens the function with the quantifier.
        let saved_fn = self.current_fn.take();
        self.set_current_fn(instance, &body);
        self.current_fn_mut().rename_as_quantifier_copy(name.clone(), readable.clone());
        let loc = self.codegen_span_stable(instance.def.span());
        let typ = self.fn_typ(instance, &body);
        self.symbol_table.insert(Symbol::function(&name, typ, None, readable, loc));
        self.codegen_function_prelude(&body);
        self.codegen_declare_variables(&body, name.clone().into());
        let blocks: Vec<_> = reverse_postorder(&body).collect();
        blocks.into_iter().for_each(|bb| self.codegen_block(bb, &body.blocks[bb]));
        let stmts = self.current_fn_mut().extract_block();
        self.symbol_table.update_fn_declaration_with_definition(&name, Stmt::block(stmts, loc));
        self.current_fn = saved_fn;
        Some(name)
    }

    /// Declare, under other names, the goto functions that loop invariants call, and return the
    /// instances that have one: each of `registers`, functions that register loop contracts and
    /// call the invariants' closures, and the functions among `functions` that its copy reaches
    /// (`invariant_reach`). A loop invariant is a specification, which the program does not run,
    /// so its code has no Tree Borrows events: like the copies that
    /// quantifier predicates use (`codegen_quantifier_copy`), these bodies leave out the
    /// instrumentation of the program's executions (the aliasing checks, see
    /// `BodyTransformation::quantifier_body`), while the program's own calls keep the instrumented
    /// functions. They keep the clause effect check's, since an invariant is a clause
    /// (`BodyTransformation::invariant_copy_body`). The copies call each other's copies (`codegen_direct_call_target`), and no
    /// function that the program runs calls them. That also keeps CBMC's loop contract
    /// instrumentation out of them: it gives every function that the program runs a parameter for
    /// the write set it checks, which a call from an invariant, code it does not instrument, left
    /// without a value. Only with the aliasing checks, which turn calls such as `<[T]>::len` into
    /// calls of instrumented functions. An instance keeps the program's function if Kani codegens
    /// no body for it: a foreign or intrinsic function, a variadic function Kani cannot model, a
    /// function that a hook replaces (other than the register functions themselves), and a body
    /// with a loop contract or a decreases clause; so do calls through function pointers and
    /// vtables.
    pub fn declare_invariant_copies(
        &mut self,
        registers: &[Instance],
        functions: &HashSet<Instance>,
    ) -> Vec<Instance> {
        let mut copies = vec![];
        if !self.queries.args().ub_check.contains(&ExtraChecks::Aliasing) {
            return copies;
        }
        for register in registers.iter().copied() {
            for instance in self.invariant_reach(register, functions) {
                if self.declare_invariant_copy(instance) {
                    copies.push(instance);
                }
            }
        }
        copies
    }

    /// The body of the copy of `instance` that loop invariants call, if it can have one (see
    /// `declare_invariant_copies`).
    fn invariant_copy_body(&mut self, instance: Instance) -> Option<Body> {
        if instance.is_foreign_item()
            || !instance.has_body()
            || !matches!(instance.kind, InstanceKind::Item | InstanceKind::Shim)
            || self.is_unsupported_variadic(instance)
            || (!is_loop_contract_register(&instance)
                && self.hooks.hook_applies(self.tcx, instance).is_some())
        {
            return None;
        }
        let body = self.transformer.quantifier_body(self.tcx, instance)?;
        (!body.var_debug_info.iter().any(|info| info.name == "kani_loop_decreases")).then_some(body)
    }

    /// The register function `register` and the functions among `functions` that its copy for
    /// loop invariants reaches: what the bodies without the aliasing checks call directly or
    /// drop, from each function that has such a copy, as codegen calls them (no empty drop glue).
    /// Calls through function pointers and vtables, a `dyn` value's drop among them, reach the
    /// program's functions, so what they call is not followed; nor is what a function without a
    /// copy calls.
    fn invariant_reach(
        &mut self,
        register: Instance,
        functions: &HashSet<Instance>,
    ) -> Vec<Instance> {
        let mut reached = vec![register];
        let mut queue = vec![register];
        while let Some(instance) = queue.pop() {
            let Some(body) = self.invariant_copy_body(instance) else { continue };
            for block in &body.blocks {
                let callee = match &block.terminator.kind {
                    TerminatorKind::Call { func, .. } => {
                        match func.ty(body.locals()).ok().and_then(|ty| ty.kind().rigid().cloned())
                        {
                            // As `codegen_funcall`: a call of empty glue runs nothing.
                            Some(RigidTy::FnDef(def, args)) => Instance::resolve(def, &args)
                                .ok()
                                .filter(|callee| !callee.is_empty_shim()),
                            _ => None,
                        }
                    }
                    // As `codegen_drop`: empty glue runs nothing, and the glue of a `dyn` value
                    // runs through its vtable, which holds the program's functions.
                    TerminatorKind::Drop { place, .. } => {
                        place.ty(body.locals()).ok().and_then(|ty| {
                            let glue = Instance::resolve_drop_in_place(ty);
                            let dynamic =
                                matches!(ty.kind(), TyKind::RigidTy(RigidTy::Dynamic(..)));
                            (!glue.is_empty_shim() && !dynamic).then_some(glue)
                        })
                    }
                    _ => None,
                };
                if let Some(callee) = callee
                    && functions.contains(&callee)
                    && !reached.contains(&callee)
                {
                    reached.push(callee);
                    queue.push(callee);
                }
            }
        }
        reached
    }

    /// Declare the copy of `instance` that loop invariants call, unless it has one or cannot have
    /// one; whether it declared it.
    fn declare_invariant_copy(&mut self, instance: Instance) -> bool {
        let original: InternedString = self.goto_function_name(instance).into();
        if self.invariant_copies.contains_key(&original) {
            return false;
        }
        let Some(body) = self.invariant_copy_body(instance) else { return false };
        let name = format!("{original}::loop_invariant");
        let readable = format!("{} (in a loop invariant)", readable_name(instance));
        // Under the copy's name, which also names its parameters in the function's type.
        self.set_current_fn(instance, &body);
        self.current_fn_mut().rename_as_invariant_copy(name.clone(), readable.clone());
        let loc = self.codegen_span_stable(instance.def.span());
        let typ = self.fn_typ(instance, &body);
        self.reset_current_fn();
        self.symbol_table.insert(Symbol::function(&name, typ, None, readable, loc));
        self.invariant_copies.insert(original, (&name).into());
        true
    }

    /// Codegen the body of the copy that loop invariants call for `instance`, if
    /// `declare_invariant_copies` declared one.
    pub fn codegen_invariant_copy(&mut self, instance: Instance) {
        let original: InternedString = self.goto_function_name(instance).into();
        let Some(name) = self.invariant_copies.get(&original).copied() else { return };
        let body = self
            .transformer
            .invariant_copy_body(self.tcx, instance)
            .unwrap_or_else(|| panic!("expected the invariant body of `{}`", instance.name()));
        let readable = format!("{} (in a loop invariant)", readable_name(instance));
        self.set_current_fn(instance, &body);
        self.current_fn_mut().rename_as_invariant_copy(name.to_string(), readable);
        let loc = self.codegen_span_stable(instance.def.span());
        self.codegen_function_prelude(&body);
        self.codegen_declare_variables(&body, name);
        let blocks: Vec<_> = reverse_postorder(&body).collect();
        blocks.into_iter().for_each(|bb| self.codegen_block(bb, &body.blocks[bb]));
        let stmts = self.current_fn_mut().extract_block();
        self.symbol_table.update_fn_declaration_with_definition(name, Stmt::block(stmts, loc));
        self.reset_current_fn();
    }

    /// The function that a direct call of `instance` (or a drop that calls its glue) in the
    /// current function calls: in a copy that loop invariants call, the copy of `instance` if it
    /// has one, as the copies call each other (see `declare_invariant_copies`).
    pub fn codegen_direct_call_target(&mut self, instance: Instance, loc: Location) -> Expr {
        if self.current_fn().is_invariant_copy()
            && let Some(copy) = self.invariant_copy_expr(instance, loc)
        {
            return copy;
        }
        self.codegen_func_expr(instance, loc)
    }

    /// The copy that loop invariants call for `instance`, if it has one (see
    /// `declare_invariant_copies`).
    pub fn invariant_copy_expr(&self, instance: Instance, loc: Location) -> Option<Expr> {
        let original: InternedString = self.goto_function_name(instance).into();
        let name = self.invariant_copies.get(&original)?;
        let symbol = self.symbol_table.lookup(*name)?;
        Some(Expr::symbol_expression(symbol.name, symbol.typ.clone()).with_location(loc))
    }

    /// Codegen changes required due to the function ABI.
    /// We currently untuple arguments for RustCall ABI where the `spread_arg` is set.
    fn codegen_function_prelude(&mut self, body: &Body) {
        debug!(spread_arg=?body.spread_arg(), "codegen_function_prelude");
        if let Some(spread_arg) = body.spread_arg() {
            self.codegen_spread_arg(body, spread_arg);
        }
    }

    /// MIR functions have a `spread_arg` field that specifies whether the
    /// final argument to the function is "spread" at the LLVM/codegen level
    /// from a tuple into its individual components. (Used for the "rust-
    /// call" ABI, necessary because the function traits and closures cannot have an
    /// argument list in MIR that is both generic and variadic, so Rust
    /// allows a generic tuple).
    ///
    /// These tuples are used in the MIR to invoke a shim, and it's used in the shim body.
    ///
    /// The `spread_arg` represents the the local variable that is to be "spread"/untupled.
    /// However, the function body itself may refer to the members of
    /// the tuple instead of the individual spread parameters, so we need to add to the
    /// function prelude code that _retuples_, that is, writes the arguments
    /// back to a local tuple that can be used in the body.
    ///
    /// See:
    /// <https://rust-lang.zulipchat.com/#narrow/stream/182449-t-compiler.2Fhelp/topic/Determine.20untupled.20closure.20args.20from.20Instance.3F>
    fn codegen_spread_arg(&mut self, body: &Body, spread_arg: Local) {
        debug!(current=?self.current_fn().name(), "codegen_spread_arg");
        let spread_data = &body.locals()[spread_arg];
        let tup_ty = spread_data.ty;
        if self.is_zst_stable(tup_ty) {
            // No need to spread a ZST since it will be ignored.
            return;
        }

        let loc = self.codegen_span_stable(spread_data.span);

        // Get the function signature from MIR, _before_ we untuple
        let instance = self.current_fn().instance_stable();
        // Closures themselves will have their arguments already untupled,
        // see Zulip link above.
        assert!(
            !instance.ty().kind().is_closure(),
            "Unexpected spread arg `{}` set for closure `{}`",
            spread_arg,
            instance.name()
        );

        // When we codegen the function signature elsewhere, we will codegen the untupled version.
        // We then marshall the arguments into a local variable holding the expected tuple.
        // For a function with args f(a: t1, b: t2, c: t3), the tuple type will look like
        // ```
        //    struct T {
        //        0: t1,
        //        1: t2,
        //        2: t3,
        // }
        // ```
        // For e.g., in the test `tupled_closure.rs`, the tuple type looks like:
        // ```
        // struct _8098103865751214180
        // {
        //    unsigned long int 1;
        //    unsigned char 0;
        //    struct _3159196586427472662 2;
        // };
        // ```
        // Note how the compiler has reordered the fields to improve packing.
        let tup_type = self.codegen_ty_stable(tup_ty);

        // We need to marshall the arguments into the tuple
        // The arguments themselves have been tacked onto the explicit function paramaters by
        // the code in `pub fn fn_typ(&mut self) -> Type {` in `typ.rs`.
        // By convention, they are given the names `spread<i>`.
        // For e.g., in the test `tupled_closure.rs`, the actual function looks like
        // ```
        // unsigned long int _RNvYNvCscgV8bIzQQb7_14tupled_closure1hINtNtNtCsaGHNm3cehi1_4core3ops8function2FnThjINtNtBH_6option6OptionNtNtNtBH_3num7nonzero12NonZeroUsizeEEE4callB4_(
        //        unsigned long int (*var_1)(unsigned char, unsigned long int, struct _3159196586427472662),
        //        unsigned char spread_2,
        //        unsigned long int spread_3,
        //        struct _3159196586427472662 spread_4) {
        //  struct _8098103865751214180 var_2={ .1=spread_3, .0=spread_2, .2=spread_4 };
        //  unsigned long int var_0=(_RNvCscgV8bIzQQb7_14tupled_closure1h)(var_2.0, var_2.1, var_2.2);
        //  return var_0;
        // }
        // ```

        let TyKind::RigidTy(RigidTy::Tuple(args)) = tup_ty.kind() else {
            unreachable!("a function's spread argument must be a tuple")
        };
        let starting_idx = spread_arg;
        let marshalled_tuple_fields =
            BTreeMap::from_iter(args.iter().enumerate().map(|(arg_i, arg_t)| {
                // The components come at the end, so offset by the untupled length.
                // This follows the naming convention defined in `typ.rs`.
                let lc = arg_i + starting_idx;
                let (name, base_name) = self.codegen_spread_arg_name(&lc);
                let sym = Symbol::variable(name, base_name, self.codegen_ty_stable(*arg_t), loc)
                    .with_is_hidden(false)
                    .with_is_parameter(!self.is_zst_stable(*arg_t));
                // The spread arguments are additional function paramaters that are patched in
                // They are to the function signature added in the `fn_typ` function.
                // But they were never added to the symbol table, which we currently do here.
                // https://github.com/model-checking/kani/issues/686 to track a better solution.
                self.symbol_table.insert(sym.clone());
                // As discussed above, fields are named like `0: t1`.
                // Follow that pattern for the marshalled data.
                // name:value map is resilliant to rustc reordering fields (see above)
                (arg_i.to_string().intern(), sym.to_expr())
            }));
        let marshalled_tuple_value =
            Expr::struct_expr(tup_type.clone(), marshalled_tuple_fields, &self.symbol_table)
                .with_location(loc);
        self.declare_variable(
            self.codegen_var_name(&spread_arg),
            self.codegen_var_base_name(&spread_arg),
            tup_type,
            Some(marshalled_tuple_value),
            loc,
        );
    }

    pub fn declare_function(&mut self, instance: Instance) {
        debug!("declaring {}; {:?}", instance.name(), instance);
        let body = self.transformer.body(self.tcx, instance);
        self.set_current_fn(instance, &body);
        debug!(krate=?instance.def.krate(), is_std=self.current_fn().is_std(), "declare_function");
        let fname = self.goto_function_name(instance);
        let sym = Symbol::function(
            &fname,
            self.fn_typ(instance, &body),
            None,
            readable_name(instance),
            self.codegen_span_stable(instance.def.span()),
        );
        if !self.symbol_table.contains((&fname).into()) {
            self.symbol_table.insert(sym);
        } else {
            let old_sym = self.symbol_table.lookup(fname).unwrap();
            if old_sym.location.is_builtin() {
                self.symbol_table.replace(|_| true, sym);
            }
        }
        self.reset_current_fn();
    }
}

pub mod rustc_public_bridge {
    use crate::codegen_cprover_gotoc::codegen::source_region::{SourceRegion, make_source_region};
    use crate::rustc_public::CrateDef;
    use rustc_middle::mir::coverage::BasicCoverageBlock;
    use rustc_middle::mir::coverage::MappingKind::Code;
    use rustc_middle::ty::TyCtxt;
    use rustc_public::mir::mono::Instance;
    use rustc_public::rustc_internal;
    use rustc_public::{Filename, Opaque};

    type CoverageOpaque = rustc_public::Opaque;

    /// Retrieves the `SourceRegion` associated with the data in a
    /// `CoverageOpaque` object.
    pub fn region_from_coverage_opaque(
        tcx: TyCtxt,
        coverage_opaque: &CoverageOpaque,
        instance: Instance,
    ) -> Option<(SourceRegion, Filename)> {
        let bcb = parse_coverage_opaque(coverage_opaque);
        region_from_coverage(tcx, bcb, instance)
    }

    pub fn merge_source_region(source_regions: Vec<SourceRegion>) -> SourceRegion {
        let start_line = source_regions.iter().map(|sr| sr.start_line).min().unwrap();
        let start_col = source_regions
            .iter()
            .filter(|sr| sr.start_line == start_line)
            .map(|sr| sr.start_col)
            .min()
            .unwrap();
        let end_line = source_regions.iter().map(|sr| sr.end_line).max().unwrap();
        let end_col = source_regions
            .iter()
            .filter(|sr| sr.end_line == end_line)
            .map(|sr| sr.end_col)
            .max()
            .unwrap();
        SourceRegion { start_line, start_col, end_line, end_col }
    }

    /// Retrieves the `SourceRegion` associated with a `BasicCoverageBlock` object.
    ///
    /// Note: This function could be in the internal `rustc` impl for `Coverage`.
    pub fn region_from_coverage(
        tcx: TyCtxt<'_>,
        coverage: BasicCoverageBlock,
        instance: Instance,
    ) -> Option<(SourceRegion, Filename)> {
        // We need to pull the coverage info from the internal MIR instance.
        let instance_def = rustc_internal::internal(tcx, instance.def.def_id());
        let body = tcx.instance_mir(rustc_middle::ty::InstanceKind::Item(instance_def));
        let filename = rustc_internal::stable(body.span).get_filename();
        // Some functions, like `std` ones, may not have coverage info attached
        // to them because they have been compiled without coverage flags.
        if let Some(cov_info) = &body.coverage_mir_info {
            // Iterate over the coverage mappings and match with the coverage term.
            let mut source_regions: Vec<SourceRegion> = Vec::new();
            for mapping in &cov_info.mappings {
                let Code { bcb } = mapping.kind else { unreachable!() };
                let source_map = tcx.sess.source_map();
                let file = source_map.lookup_source_file(mapping.span.lo());
                if bcb == coverage
                    && let Some(source_region) = make_source_region(source_map, &file, mapping.span)
                {
                    source_regions.push(source_region);
                }
            }
            if !source_regions.is_empty() {
                return Some((merge_source_region(source_regions), filename));
            }
        }
        None
    }

    /// Parse a `CoverageOpaque` item and return the corresponding `BasicCoverageBlock`:
    fn parse_coverage_opaque(coverage_opaque: &Opaque) -> BasicCoverageBlock {
        let coverage_str = coverage_opaque.to_string();
        if let Some(rest) = coverage_str.strip_prefix("VirtualCounter(bcb") {
            let (num_str, _rest) = rest.split_once(')').unwrap();
            let num = num_str.parse::<u32>().unwrap();
            BasicCoverageBlock::from_u32(num)
        } else {
            // When the coverage statement is injected into mir_body, it always has the form CoverageKind::VirtualCounter { bcb }
            // https://github.com/rust-lang/rust/pull/136053/files#diff-c99ec9a281dce4a381fa7e11cf2d04f55dba5573d1d14389d47929fe0a154d24R209-R212
            unreachable!();
        }
    }
}
