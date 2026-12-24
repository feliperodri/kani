// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Logic used for generating the code that checks a contract.

use proc_macro2::{Ident, Span, TokenStream as TokenStream2};
use quote::{quote, quote_spanned};
use std::mem;
use syn::{Block, Expr, FnArg, Local, LocalInit, Pat, PatIdent, ReturnType, Stmt, parse_quote};

use super::{
    ContractConditionsData, ContractConditionsHandler, ContractMode, INTERNAL_RESULT_IDENT,
    footprint::{MARK_KEPT, PHASE_SIM, mark},
    helpers::*,
    shared::{build_ensures, split_for_remembers},
};
use crate::sysroot::clause_exits::{ClauseKind, clause_region_expr};
use syn::spanned::Spanned;

const WRAPPER_ARG: &str = "_wrapper_arg";

impl<'a> ContractConditionsHandler<'a> {
    /// Create the body of a check function.
    ///
    /// Wraps the conditions from this attribute around `self.body`.
    pub fn make_check_body(&self, mut body_stmts: Vec<Stmt>) -> TokenStream2 {
        if let Some(error) = duplicate_panic_clause(&self.condition_type, &body_stmts) {
            return error;
        }
        let Self { attr_copy, .. } = self;
        match &self.condition_type {
            ContractConditionsData::Requires { attr } => {
                // Evaluate the clause in its bracket, and assume its value after the bracket: an
                // assumption inside a clause evaluation is checked (see `contract_assume`). The
                // type annotation keeps the span of a non-`bool` clause on the clause.
                let attr = in_own_closure(attr);
                let guard = clause_local("__kani_clause_guard");
                let value = clause_local("__kani_clause_value");
                let requires = clause_local("__kani_requires");
                quote!({
                    {
                        let #requires: bool = {
                            let mut #guard = kani::internal::enter_contract_clause_guard();
                            let #value: bool = #attr;
                            let #value = kani::internal::clause_effects_check(#value);
                            #guard.done = true;
                            #value
                        };
                        kani::internal::contract_assume(#requires);
                    }
                    #(#body_stmts)*
                })
            }
            ContractConditionsData::PanicsOnlyIf { attr } => {
                // Record on entry, after the preconditions are assumed, whether a panic is
                // permitted, so that Kani checks every panic of the body against it. The
                // permission is restored when the function returns.
                let cond = bracket_clause_expr(in_own_closure(attr));
                let return_expr = body_stmts.pop();
                let (assumes, rest_of_body) =
                    split_for_remembers(&body_stmts[..], ContractMode::SimpleCheck);
                quote!({
                    #(#assumes)*
                    let __kani_panics_only_if_prev = kani::internal::set_panics_only_if(#cond);
                    #(#rest_of_body)*
                    kani::internal::restore_panic_permission(__kani_panics_only_if_prev);
                    #return_expr
                })
            }
            ContractConditionsData::PanicsIf { attr } => {
                // As for `panics_only_if`, and additionally check on return that the condition
                // did not hold: if it held, the function must have panicked.
                let cond = bracket_clause_expr(in_own_closure(attr));
                let return_expr = body_stmts.pop();
                let (assumes, rest_of_body) =
                    split_for_remembers(&body_stmts[..], ContractMode::SimpleCheck);
                quote!({
                    #(#assumes)*
                    let __kani_panics_if_cond: bool = #cond;
                    let __kani_panics_if_prev =
                        kani::internal::set_panics_if(__kani_panics_if_cond);
                    #(#rest_of_body)*
                    kani::assert(
                        !__kani_panics_if_cond,
                        concat!("returned although `panics_if(", stringify!(#attr_copy), ")` held"),
                    );
                    kani::internal::restore_panic_permission(__kani_panics_if_prev);
                    #return_expr
                })
            }
            ContractConditionsData::Ensures { attr } => {
                let (remembers, ensures_clause) = build_ensures(attr);

                // The code that enforces the postconditions and cleans up the shallow
                // argument copies (with `mem::forget`).
                let ensures_bracketed = bracket_clause_expr(quote!(#ensures_clause));
                let exec_postconditions = quote!(
                    kani::assert(#ensures_bracketed, stringify!(#attr_copy));
                );

                let return_expr = body_stmts.pop();

                let (assumes, rest_of_body) =
                    split_for_remembers(&body_stmts[..], ContractMode::SimpleCheck);

                quote!({
                    #(#assumes)*
                    #remembers
                    #(#rest_of_body)*
                    #exec_postconditions
                    #return_expr
                })
            }
            ContractConditionsData::Footprint { footprint } => {
                // The proof: after the preconditions, the snapshot and
                // the footprint's accesses in the simulation, which the proof assumes allowed;
                // after the body, the end check.
                //
                // The body runs in the modifies wrapper closure, which captures what it uses as
                // precisely as it can: a write `*r = 1` captures `*r` by a reborrow `&mut *r`, a
                // reference the function itself never creates, which the aliasing checks would
                // see. A raw borrow of each argument makes the closure capture the argument
                // itself, through a reference to the local that holds it.
                self.capture_whole_arguments(&mut body_stmts);
                // A compile error, emitted inside the body so that the closures keep the shape
                // that the expansion of the remaining contract attributes expects.
                let stores_error = self.check_stored_places(footprint, &body_stmts);
                let frees = self.add_frees_targets(footprint, &mut body_stmts);
                let return_expr = body_stmts.pop();
                let (assumes, rest_of_body) =
                    split_for_remembers(&body_stmts[..], ContractMode::SimpleCheck);
                let begin = mark(0);
                let statics = footprint.statics();
                let prepass = footprint.prepass();
                let sources = footprint.keep_sources();
                let sim = footprint.accesses(PHASE_SIM);
                let sim_end = mark(1);
                let kept_begin = (footprint.keeps > 0).then(|| mark(MARK_KEPT));
                let kept = footprint.kept();
                let keep_checks = (footprint.keeps > 0).then(|| mark(8));
                let check = mark(2);
                // The code that evaluates the footprint's clauses, where the aliasing checks walk
                // it for effects: from mark 0 to mark 1, before the body (the conditions, the
                // ranges, the holders of field sources, and the boxes of `frees` items), and from
                // the keeps' mark to their end checks, after it (the addresses of kept pointers).
                quote!({
                    #stores_error
                    #(#assumes)*
                    #begin
                    #statics
                    #prepass
                    #frees
                    #sources
                    #sim
                    #sim_end
                    #(#rest_of_body)*
                    #kept_begin
                    #kept
                    #keep_checks
                    #check
                    #return_expr
                })
            }
            ContractConditionsData::Modifies { attr } => {
                let wrapper_arg_ident = Ident::new(WRAPPER_ARG, Span::call_site());
                let wrapper_tuple = body_stmts.iter_mut().find_map(|stmt| {
                    if let Stmt::Local(Local {
                        pat: Pat::Ident(PatIdent { ident, .. }),
                        init: Some(LocalInit { expr, .. }),
                        ..
                    }) = stmt
                    {
                        (ident == &wrapper_arg_ident).then_some(expr.as_mut())
                    } else {
                        None
                    }
                });
                if let Some(Expr::Tuple(values)) = wrapper_tuple {
                    values.elems.extend(attr.iter().map(|attr| {
                        // The target is evaluated in this closure, so it is in a region.
                        let target = clause_region_expr(
                            ClauseKind::Modifies,
                            attr.span(),
                            quote!(#attr as *const _),
                        );
                        let bracketed = bracket_clause_expr(target);
                        let expr: Expr = parse_quote!(#bracketed);
                        expr
                    }));
                } else {
                    unreachable!("Expected tuple but found `{wrapper_tuple:?}`")
                }
                quote!({#(#body_stmts)*})
            }
        }
    }

    /// The objects the body may deallocate, for the write-set check of the proof (CBMC's
    /// `frees` clause): the pointee of each `Box` that a `frees` item of `footprint` names, added
    /// to the tuple of the modifies wrapper's argument as a `kani::internal::FootprintFrees`
    /// (see `codegen_modifies_contract`). Without it, the check rejects the deallocation of
    /// memory the body did not allocate.
    ///
    /// The targets are evaluated where the footprint's other clauses are, between the proof's
    /// marks 0 and 1, into locals that the tuple then holds: the dereference of a source that is
    /// not a `Box` runs its type's `Deref`, which the aliasing checks walk there. The returned
    /// statements bind those locals.
    fn add_frees_targets(
        &self,
        footprint: &super::footprint::Footprint,
        body_stmts: &mut [Stmt],
    ) -> TokenStream2 {
        let freed = footprint.freed_args();
        let mut bindings = TokenStream2::new();
        if freed.is_empty() {
            return bindings;
        }
        let targets: Vec<Ident> = (0..freed.len())
            .map(|index| clause_ident(&format!("__kani_fp_frees_target_{index}")))
            .collect();
        for (arg, local) in freed.iter().zip(&targets) {
            let arg = Ident::new(arg, Span::call_site());
            let target = bracket_clause_expr(quote!(kani::internal::FootprintFrees(
                ::core::ptr::from_ref(&*#arg)
            )));
            bindings.extend(quote!(let #local = #target;));
        }
        let wrapper_arg_ident = Ident::new(WRAPPER_ARG, Span::call_site());
        for stmt in body_stmts.iter_mut() {
            if let Stmt::Local(Local {
                pat: Pat::Ident(PatIdent { ident, .. }),
                init: Some(LocalInit { expr, .. }),
                ..
            }) = stmt
                && ident == &wrapper_arg_ident
                && let Expr::Tuple(values) = expr.as_mut()
            {
                for local in &targets {
                    values.elems.push(parse_quote!(#local));
                }
            }
        }
        bindings
    }

    /// A compile error if a `stores` place of `footprint` is not inside one of the function's
    /// `modifies` targets: those of the `modifies` clauses already expanded, which are in the
    /// tuple of the modifies wrapper's argument among `body_stmts`, and those still to come,
    /// which are attributes of the function. The places are compared as written, with
    /// dereferences and borrows removed (`(*out).ptr` is inside `&out.ptr` and `out`). The
    /// proof's write-set check also rejects a body that writes a place outside the targets, but
    /// the stub relies on the value havoc of the place, which only a target has.
    fn check_stored_places(
        &self,
        footprint: &super::footprint::Footprint,
        body_stmts: &[Stmt],
    ) -> Option<TokenStream2> {
        let places = footprint.stored_places();
        if places.is_empty() {
            return None;
        }
        let mut targets: Vec<Vec<String>> = vec![];
        let wrapper_arg_ident = Ident::new(WRAPPER_ARG, Span::call_site());
        for stmt in body_stmts {
            let Stmt::Local(Local {
                pat: Pat::Ident(PatIdent { ident, .. }),
                init: Some(LocalInit { expr, .. }),
                ..
            }) = stmt
            else {
                continue;
            };
            if ident != &wrapper_arg_ident {
                continue;
            }
            let Expr::Tuple(values) = expr.as_ref() else { continue };
            for value in &values.elems {
                // `bracket_clause_expr(quote!(#target as *const _))`.
                let Expr::Block(block) = value else { continue };
                for inner in &block.block.stmts {
                    if let Stmt::Local(Local { init: Some(LocalInit { expr, .. }), .. }) = inner
                        && let Some(text) = super::footprint::place_text(bracketed_clause(expr))
                    {
                        targets.push(text);
                    }
                }
            }
        }
        for attr in &self.annotated_fn.attrs {
            if attr.path().segments.last().is_some_and(|segment| segment.ident == "modifies")
                && let Ok(exprs) = attr.parse_args_with(
                    syn::punctuated::Punctuated::<Expr, syn::Token![,]>::parse_terminated,
                )
            {
                targets.extend(exprs.iter().filter_map(super::footprint::place_text));
            }
        }
        for (place, span) in places {
            if !targets.iter().any(|target| place.starts_with(target)) {
                let fields: String = place[1..].iter().map(|field| format!(".{field}")).collect();
                let message = format!(
                    "the place `(*{}){fields}` of a `stores` item must be one of the function's \
                     `modifies` targets, or inside one",
                    place[0]
                );
                // `compile_error!` through the prelude: the body is expanded in the user's crate,
                // where `::core` is not a path in edition 2015.
                return Some(quote_spanned!(span=> compile_error!(#message);));
            }
        }
        None
    }

    /// Make the modifies wrapper closure among `body_stmts` capture each argument as a whole (see
    /// the footprint case of [`Self::make_check_body`]).
    fn capture_whole_arguments(&self, body_stmts: &mut [Stmt]) {
        let receiver = self
            .annotated_fn
            .sig
            .inputs
            .iter()
            .any(|arg| matches!(arg, FnArg::Receiver(_)))
            .then(|| quote!(let _ = &raw const self;));
        let args: Vec<TokenStream2> = self
            .arg_bindings()
            .map(|(_, ident)| quote!(let _ = &raw const #ident;))
            .chain(receiver)
            .collect();
        if let Some(wrapper) = find_contract_closure(body_stmts, "wrapper") {
            let Stmt::Local(Local { init: Some(LocalInit { expr, .. }), .. }) = wrapper else {
                return;
            };
            let Expr::Call(call) = expr.as_mut() else { return };
            let Some(Expr::Closure(closure)) = call.args.first_mut() else { return };
            let Expr::Block(block) = closure.body.as_mut() else { return };
            let mut stmts: Vec<Stmt> = args.iter().map(|tokens| parse_quote!(#tokens)).collect();
            stmts.append(&mut block.block.stmts);
            block.block.stmts = stmts;
        }
    }

    /// Initialize the list of statements for the check closure body.
    fn initial_check_stmts(&self) -> Vec<syn::Stmt> {
        let modifies_ident = Ident::new(&self.modify_name, Span::call_site());
        let wrapper_arg_ident = Ident::new(WRAPPER_ARG, Span::call_site());
        let return_type = return_type_to_type(&self.annotated_fn.sig.output);
        let mut_recv = self.has_mutable_receiver().then(|| quote!(core::ptr::addr_of!(self),));
        let redefs_mut_only = self.arg_redefinitions(true);
        let modifies_closure = self.modifies_closure(
            &self.annotated_fn.sig.output,
            &self.annotated_fn.block,
            redefs_mut_only,
        );
        let result = Ident::new(INTERNAL_RESULT_IDENT, Span::call_site());
        // The other attributes add their statements around these ones: the preconditions are
        // assumed before them, so `contract_precondition_holds` is reached only if an input
        // satisfies the preconditions.
        parse_quote!(
            let #wrapper_arg_ident = (#mut_recv);
            #modifies_closure
            kani::internal::contract_precondition_holds();
            let #result : #return_type = #modifies_ident(#wrapper_arg_ident);
            #result
        )
    }

    /// Generate a token stream that represents the check closure.
    ///
    /// See [`Self::make_check_body`] for the most interesting parts of this
    /// function.
    pub fn check_closure(&self) -> TokenStream2 {
        let check_ident = Ident::new(&self.check_name, Span::call_site());
        let sig = &self.annotated_fn.sig;
        let output = &sig.output;
        let body_stmts = self.initial_check_stmts();
        let body = self.make_check_body(body_stmts);

        quote!(
            #[kanitool::is_contract_generated(check)]
            #[allow(dead_code, unused_variables, unused_mut)]
            let mut #check_ident = kani_force_fn_once(|| #output #body);
        )
    }

    /// Expand the check body.
    ///
    /// First find the modifies body and expand that. Then expand the rest of the body.
    pub fn expand_check(&self, closure: &mut Stmt) {
        let body = closure_body(closure);
        self.expand_modifies(
            find_contract_closure(&mut body.block.stmts, "wrapper")
                .expect("Internal Failure: Expected to find `wrapper` closure, but found none"),
        );
        *body = syn::parse2(self.make_check_body(mem::take(&mut body.block.stmts))).unwrap();
    }

    /// Emit a modifies wrapper. It's only argument is the list of addresses that may be modified.
    pub fn modifies_closure(
        &self,
        output: &ReturnType,
        body: &Block,
        redefs: TokenStream2,
    ) -> TokenStream2 {
        // Filter receiver
        let wrapper_ident = Ident::new(WRAPPER_ARG, Span::call_site());
        let modifies_ident = Ident::new(&self.modify_name, Span::call_site());
        let stmts = &body.stmts;
        quote!(
            #[kanitool::is_contract_generated(wrapper)]
            #[allow(dead_code, unused_variables, unused_mut)]
            let mut #modifies_ident = kani_force_fn_once_with_args(|#wrapper_ident: _| #output {
                #redefs
                #(#stmts)*
            });
        )
    }

    /// Expand the modifies closure if we are handling a modifies attribute. Otherwise, no-op.
    pub fn expand_modifies(&self, closure_stmt: &mut Stmt) {
        if matches!(&self.condition_type, ContractConditionsData::Modifies { .. }) {
            let Stmt::Local(Local { init: Some(LocalInit { expr, .. }), .. }) = closure_stmt else {
                unreachable!()
            };
            // The closure is wrapped into `kani_force_fn_once_with_args`
            let Expr::Call(call) = expr.as_ref() else { unreachable!() };
            if call.args.len() != 1 {
                unreachable!()
            }
            let expr = call.args.first().unwrap();
            let Expr::Closure(closure) = expr else { unreachable!() };
            let Expr::Block(body) = closure.body.as_ref() else { unreachable!() };
            let stream = self.modifies_closure(&closure.output, &body.block, TokenStream2::new());
            *closure_stmt = syn::parse2(stream).unwrap();
        }
    }

    /// Return whether the original function has a mutable receiver.
    fn has_mutable_receiver(&self) -> bool {
        let first_arg = self.annotated_fn.sig.inputs.first();
        first_arg
            .map(|arg| {
                matches!(
                    arg,
                    FnArg::Receiver(syn::Receiver { mutability: Some(_), reference: None, .. },)
                )
            })
            .unwrap_or(false)
    }

    /// Return whether the original function takes `self` by value (an owned
    /// receiver), e.g. `fn into_inner(self)`.
    pub fn has_owned_receiver(&self) -> bool {
        let first_arg = self.annotated_fn.sig.inputs.first();
        first_arg
            .map(|arg| matches!(arg, FnArg::Receiver(syn::Receiver { reference: None, .. },)))
            .unwrap_or(false)
    }

    /// Generate argument re-definitions for arguments.
    ///
    /// This is used so Kani doesn't think that modifying a local argument value is a side effect,
    /// and avoid may-drop checks in const generic functions.
    pub fn arg_redefinitions(&self, redefine_only_mut: bool) -> TokenStream2 {
        let mut result = TokenStream2::new();
        for (mutability, ident) in self.arg_bindings() {
            if mutability == MutBinding::Mut {
                result.extend(quote!(let mut #ident = #ident;));
            } else if !redefine_only_mut {
                result.extend(quote!(let #ident = #ident;));
            }
        }
        result
    }

    /// The names the arguments bind (not the receiver).
    pub fn arg_idents(&self) -> Vec<&Ident> {
        self.arg_bindings().map(|(_, ident)| ident).collect()
    }

    /// Extract all arguments bindings and their mutability.
    fn arg_bindings(&self) -> impl Iterator<Item = (MutBinding, &Ident)> {
        self.annotated_fn.sig.inputs.iter().flat_map(|arg| match arg {
            FnArg::Receiver(_) => vec![],
            FnArg::Typed(typed) => pat_to_bindings(typed.pat.as_ref()),
        })
    }
}

/// A compile error if `body` already records a clause of the same panic kind as `condition`.
///
/// `contract_main` rejects a second clause by its attribute name, but a renamed import (`use
/// kani::panics_if as p;`) escapes that check. The expansion of the first clause stays in the
/// check closure, so look for its call to the matching `set_*` function instead.
fn duplicate_panic_clause(
    condition: &ContractConditionsData,
    body: &[Stmt],
) -> Option<TokenStream2> {
    let (setter, clause) = match condition {
        ContractConditionsData::PanicsOnlyIf { .. } => ("set_panics_only_if", "panics_only_if"),
        ContractConditionsData::PanicsIf { .. } => ("set_panics_if", "panics_if"),
        _ => return None,
    };
    let records_clause = body
        .iter()
        .any(|stmt| quote!(#stmt).into_iter().any(|token| token_mentions(&token, setter)));
    records_clause.then(|| {
        let message = format!("a function may have at most one `#[kani::{clause}]` clause");
        let error = syn::Error::new(Span::call_site(), message).into_compile_error();
        // The result replaces the check closure's body, which must be a block.
        quote!({ #error })
    })
}

/// Whether `token`, or any token nested in it, is the identifier `name`.
fn token_mentions(token: &proc_macro2::TokenTree, name: &str) -> bool {
    match token {
        proc_macro2::TokenTree::Ident(ident) => ident == name,
        proc_macro2::TokenTree::Group(group) => {
            group.stream().into_iter().any(|token| token_mentions(&token, name))
        }
        _ => false,
    }
}
