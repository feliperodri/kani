// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! This module contains various codegen hooks for functions that require special handling.
//!
//! E.g.: Functions in the Kani library that generate assumptions or symbolic variables.
//!
//! It would be too nasty if we spread around these sort of undocumented hooks in place, so
//! this module addresses this issue.

use crate::args::ExtraChecks;
use crate::codegen_cprover_gotoc::codegen::typ::{TypeExt, VTABLE_ALIASING_CELLS_MAGIC};
use crate::codegen_cprover_gotoc::codegen::{PropertyClass, bb_label};
use crate::codegen_cprover_gotoc::{GotocCtx, utils};
use crate::kani_middle::kani_functions::{KaniFunction, KaniHook};
use crate::kani_middle::{attributes, is_panic_function};
use crate::unwrap_or_return_codegen_unimplemented_stmt;
use cbmc::goto_program::CIntType;
use cbmc::goto_program::Symbol as GotoSymbol;
use cbmc::goto_program::{BuiltinFn, Expr, Location, Stmt, StmtBody, SymbolValues, Type};
use cbmc::{InternedString, goto_program::ExprValue};
use rustc_middle::ty::TyCtxt;
use rustc_public::mir::mono::{Instance, MonoItem};
use rustc_public::mir::{BasicBlockIdx, Place};
use rustc_public::rustc_internal;
use rustc_public::ty::ClosureKind;
use rustc_public::ty::FnDef;
use rustc_public::ty::RigidTy;
use rustc_public::ty::TyKind;
use rustc_public::{CrateDef, ty::Span};
use rustc_span::def_id::DefId;
use std::collections::{BTreeSet, HashMap, HashSet};
use std::rc::Rc;
use tracing::debug;

pub trait GotocHook {
    /// if the hook applies, it means the codegen would do something special to it
    fn hook_applies(
        &self,
        _tcx: TyCtxt,
        _instance: Instance,
        _instance_name: &str,
        _kani_tool_attr: Option<&String>,
    ) -> bool;
    /// the handler for codegen
    fn handle(
        &self,
        gcx: &mut GotocCtx,
        instance: Instance,
        fargs: Vec<Expr>,
        assign_to: &Place,
        target: Option<BasicBlockIdx>,
        span: Span,
    ) -> Stmt;

    /// Generate semantics at the start of the hooked function's body.
    ///
    /// Calls whose callee is a function pointer cannot be intercepted at the call site. Hooks
    /// that can be reified as function pointers use this entry statement as a fallback.
    fn codegen_function_entry(
        &self,
        _gcx: &mut GotocCtx,
        _args: Vec<Expr>,
        _span: Span,
    ) -> Option<Stmt> {
        None
    }
}

/// A hook for Kani's `cover` function (declared in `library/kani/src/lib.rs`).
/// The function takes two arguments: a condition expression (bool) and a
/// message (&'static str).
/// The hook codegens the function as a cover property that checks whether the
/// condition is satisfiable. Unlike assertions, cover properties currently do
/// not have an impact on verification success or failure. See
/// <https://github.com/model-checking/kani/blob/main/rfc/src/rfcs/0003-cover-statement.md>
/// for more details.
struct Cover;

const UNEXPECTED_CALL: &str = "Hooks from kani library handled as a map";

/// Extracts a string message from a constant `Expr` produced by one of Kani's
/// hooks (e.g. `kani::cover`, `kani::assert`, `kani::check`, ...).
///
/// The message argument to these functions is typed as `&'static str`, but
/// nothing prevents a user from passing an expression that is not a string
/// literal (e.g. a `const` computed via some indirection). In that case,
/// `extract_const_message` cannot recover the string contents. Rather than
/// panicking (which used to cause an internal compiler error), emit a clean,
/// spanned, user-facing error and abort compilation.
///
/// `construct` should be the user-facing name of the Kani construct being
/// codegen'd (e.g. `"cover"`, `"assert"`), and is only used for the error
/// message.
fn extract_msg_or_err(gcx: &GotocCtx, msg_expr: &Expr, span: Span, construct: &str) -> String {
    gcx.extract_const_message(msg_expr).unwrap_or_else(|| {
        utils::span_err(gcx.tcx, span, format!("`{construct}` message must be a string literal"));
        gcx.tcx.dcx().abort_if_errors();
        // `span_err` above emits a hard error, which `abort_if_errors` is guaranteed to
        // observe and turn into a fatal error, unwinding before we get here.
        unreachable!(
            "rustc should have aborted after the `{construct}` message error emitted above; \
             reaching this point means that error was never counted by the diagnostic context"
        )
    })
}

impl GotocHook for Cover {
    fn hook_applies(
        &self,
        _tcx: TyCtxt,
        _instance: Instance,
        _instance_name: &str,
        _kani_tool_attr: Option<&String>,
    ) -> bool {
        unreachable!("{UNEXPECTED_CALL}")
    }

    fn handle(
        &self,
        gcx: &mut GotocCtx,
        _instance: Instance,
        mut fargs: Vec<Expr>,
        _assign_to: &Place,
        target: Option<BasicBlockIdx>,
        span: Span,
    ) -> Stmt {
        assert_eq!(fargs.len(), 2);
        let cond = fargs.remove(0).cast_to(Type::bool());
        let msg = fargs.remove(0);
        let msg = extract_msg_or_err(gcx, &msg, span, "cover");
        let target = target.unwrap();
        let caller_loc = gcx.codegen_caller_span_stable(span);

        let (msg, reach_stmt) = gcx.codegen_reachability_check(msg, span);

        Stmt::block(
            vec![
                reach_stmt,
                gcx.codegen_cover(cond, &msg, span),
                Stmt::goto(bb_label(target), caller_loc),
            ],
            caller_loc,
        )
    }
}

/// A cover of one of Kani's own vacuity checks (`kani::internal_cover`). Kani generates it like
/// a user cover, but its location has no file, unlike the location of an ordinary user cover:
/// kani-driver recognizes these covers by that (see `is_internal_cover` in kani-driver), so that
/// a user cover with the same text does not pass for one. Path remapping to an empty file can
/// still produce a cover without a file (see `kani::internal_cover`).
struct InternalCover;
impl GotocHook for InternalCover {
    fn hook_applies(
        &self,
        _tcx: TyCtxt,
        _instance: Instance,
        _instance_name: &str,
        _kani_tool_attr: Option<&String>,
    ) -> bool {
        unreachable!("{UNEXPECTED_CALL}")
    }

    fn handle(
        &self,
        gcx: &mut GotocCtx,
        _instance: Instance,
        mut fargs: Vec<Expr>,
        _assign_to: &Place,
        target: Option<BasicBlockIdx>,
        span: Span,
    ) -> Stmt {
        assert_eq!(fargs.len(), 2);
        let cond = fargs.remove(0).cast_to(Type::bool());
        let msg = fargs.remove(0);
        let msg = extract_msg_or_err(gcx, &msg, span, "internal_cover");
        let target = target.unwrap();
        let caller_loc = gcx.codegen_caller_span_stable(span);

        let (msg, reach_stmt) = gcx.codegen_reachability_check(msg, span);
        // The location of the cover keeps its function, which names the property, but has an
        // empty file name, which no source file has.
        let line = match &caller_loc {
            Location::Loc { start_line, .. } => *start_line,
            _ => 0,
        };
        let function = gcx.current_fn().readable_name().to_string();
        let cover_loc = Location::new(String::new(), Some(function), line, None, line, None, &[]);

        Stmt::block(
            vec![
                reach_stmt,
                gcx.codegen_assert(cond.not(), PropertyClass::Cover, &msg, cover_loc),
                Stmt::goto(bb_label(target), caller_loc),
            ],
            caller_loc,
        )
    }
}

struct Assume;
impl GotocHook for Assume {
    fn hook_applies(
        &self,
        _tcx: TyCtxt,
        _instance: Instance,
        _instance_name: &str,
        _kani_tool_attr: Option<&String>,
    ) -> bool {
        unreachable!("{UNEXPECTED_CALL}")
    }

    fn handle(
        &self,
        gcx: &mut GotocCtx,
        instance: Instance,
        mut fargs: Vec<Expr>,
        _assign_to: &Place,
        target: Option<BasicBlockIdx>,
        span: Span,
    ) -> Stmt {
        assert_eq!(fargs.len(), 1);
        let cond = fargs.remove(0).cast_to(Type::bool());
        let target = target.unwrap();
        let loc = gcx.codegen_span_stable(span);
        let mut stmts = vec![];
        // An assumption during a clause evaluation would remove executions of the program, in
        // particular of the caller of a contract replacement. So it must hold. Only the
        // assumptions of the `Arbitrary` implementations and value generators of the Kani library
        // are exempt: they constrain a fresh nondeterministic value with a fixed condition that
        // some value satisfies. The predicate of `kani::any_where` or of a derived `Arbitrary`
        // is user code, which may depend on the state or never hold. The contract's own
        // assumptions use `contract_assume`.
        if !fresh_value_assumption(gcx, gcx.current_fn().instance_stable(), instance)
            && let Some(depth) = gcx.clause_depth_in_clause_code()
        {
            let zero = Expr::int_constant(0, depth.typ().clone());
            stmts.push(gcx.codegen_assert(
                depth.eq(zero).or(cond.clone()),
                PropertyClass::ContractClause,
                "contract clause assumes a condition that does not always hold",
                loc,
            ));
        }
        stmts.push(gcx.codegen_assume(cond, loc));
        stmts.push(Stmt::goto(bb_label(target), loc));
        Stmt::block(stmts, loc)
    }

    fn codegen_function_entry(
        &self,
        gcx: &mut GotocCtx,
        mut args: Vec<Expr>,
        span: Span,
    ) -> Option<Stmt> {
        assert_eq!(args.len(), 1);
        let cond = args.remove(0).cast_to(Type::bool());
        let mut stmts = vec![];
        // A call through a function pointer, e.g. `kani::assume` passed as `fn(bool)`, which a
        // clause evaluation may make: check the assumption there as `handle` does. The library's
        // own assumptions call the hook directly, so they are not affected.
        if let Some(depth) = clause_depth(gcx) {
            let zero = Expr::int_constant(0, depth.typ().clone());
            stmts.push(gcx.codegen_assert(
                depth.eq(zero).or(cond.clone()),
                PropertyClass::ContractClause,
                "contract clause assumes a condition that does not always hold",
                gcx.codegen_caller_span_stable(span),
            ));
        }
        let loc = gcx.codegen_span_stable(span);
        stmts.push(gcx.codegen_assume(cond, loc));
        Some(Stmt::block(stmts, loc))
    }
}

/// Whether `function`, which calls the `kani::assume` hook `assume`, only constrains a fresh
/// nondeterministic value with a fixed condition of the Kani library: it is a method of an
/// `Arbitrary` or `BoundedArbitrary` implementation of the Kani library, or one of its value
/// generators, or it is `kani::any_where` called with a predicate that one of those defines. User
/// code cannot add functions to the Kani library, and `any_where` with a predicate of user code
/// stays checked.
fn fresh_value_assumption(gcx: &GotocCtx, function: Instance, assume: Instance) -> bool {
    if function.def.krate() != assume.def.krate() {
        return false;
    }
    let tcx = gcx.tcx;
    let kani = rustc_internal::internal(tcx, assume.def.def_id()).krate;
    let fresh_value_generator = |def_id: DefId| {
        def_id.krate == kani
            && (matches!(
                tcx.item_name(def_id).as_str(),
                "any_range"
                    | "any_slice_ref"
                    | "any_char_slice_searcher"
                    | "any_slice_ref_unbounded"
                    | "any_slice_mut_unbounded"
                    | "any_vec_unbounded"
                    | "any_vec"
                    | "any_alloc_status"
                    | "create_in_bounds_ptr"
            ) || tcx.trait_impl_of_assoc(def_id).is_some_and(|impl_id| {
                let trait_id = tcx.impl_trait_ref(impl_id).skip_binder().def_id;
                trait_id.krate == kani
                    && matches!(tcx.item_name(trait_id).as_str(), "Arbitrary" | "BoundedArbitrary")
            }))
    };
    let def_id = rustc_internal::internal(tcx, function.def.def_id());
    if fresh_value_generator(def_id) {
        return true;
    }
    // `kani::any_where::<T, F>`: the predicate `F` is a closure, which its defining function owns.
    tcx.item_name(def_id).as_str() == "any_where"
        && function.args().0.iter().any(|arg| {
            matches!(arg.ty().map(|ty| ty.kind()), Some(TyKind::RigidTy(RigidTy::Closure(closure, _)))
                if fresh_value_generator(tcx.typeck_root_def_id(rustc_internal::internal(tcx, closure.def_id()))))
        })
}

/// The depth of contract clause evaluation (`CONTRACT_CLAUSE_DEPTH` in `kani_core`), if the
/// harness evaluates clauses.
fn clause_depth(gcx: &GotocCtx) -> Option<Expr> {
    gcx.symbol_table.lookup(CLAUSE_DEPTH_SYMBOL).map(|s| s.to_expr())
}

/// The symbol of `CONTRACT_CLAUSE_DEPTH` in `kani_core`.
pub(crate) const CLAUSE_DEPTH_SYMBOL: &str = "__CPROVER_kani_contract_clause_depth";

/// A global of the state of the clause effect check (see `clause_effects_enter` in `kani_core`).
/// The `__CPROVER_` prefix keeps `--nondet-static` from havocking it. Only the hooks of
/// `__VERIFIER` functions write it, which DFCC does not instrument.
fn clause_global(gcx: &mut GotocCtx, name: &str, typ: Type, init: Expr, loc: Location) -> Expr {
    gcx.ensure_global_var_init(name, false, false, typ, loc, move |_, _| init.clone()).to_expr()
}

/// The depth of the clause evaluation that the check tracks, or 0 if it tracks none.
fn clause_tracked_depth(gcx: &mut GotocCtx, typ: Type, loc: Location) -> Expr {
    let zero = Expr::int_constant(0, typ.clone());
    clause_global(gcx, "__CPROVER_kani_clause_tracked_depth", typ, zero, loc)
}

/// The object that the tracked clause evaluation tracks, chosen on entry.
fn clause_target(gcx: &mut GotocCtx, loc: Location) -> Expr {
    let zero = Expr::int_constant(0, Type::size_t());
    clause_global(gcx, "__CPROVER_kani_clause_target", Type::size_t(), zero, loc)
}

/// Whether the tracked clause evaluation created the tracked object.
fn clause_target_owned(gcx: &mut GotocCtx, loc: Location) -> Expr {
    clause_global(gcx, "__CPROVER_kani_clause_target_owned", Type::bool(), Expr::bool_false(), loc)
}

/// Whether the tracked clause evaluation saved a byte of the tracked object.
fn clause_tracking(gcx: &mut GotocCtx, loc: Location) -> Expr {
    clause_global(gcx, "__CPROVER_kani_clause_tracking", Type::bool(), Expr::bool_false(), loc)
}

/// The address of the saved byte.
fn clause_tracked(gcx: &mut GotocCtx, loc: Location) -> Expr {
    let typ = Type::unsigned_int(8).to_pointer();
    let null = typ.null();
    clause_global(gcx, "__CPROVER_kani_clause_tracked", typ, null, loc)
}

/// The value of the saved byte at the first write to the tracked object.
fn clause_tracked_value(gcx: &mut GotocCtx, loc: Location) -> Expr {
    let typ = Type::unsigned_int(8);
    let zero = Expr::int_constant(0, typ.clone());
    clause_global(gcx, "__CPROVER_kani_clause_tracked_value", typ, zero, loc)
}

/// The hooks of the clause effect check (see `clause_effects_enter` in `kani_core`, and
/// `ClauseEffectPass`, which inserts the calls).
///
/// The check tracks one clause evaluation at a time (`tracked_depth`, its depth of evaluation).
/// When an evaluation starts and none is tracked, the check chooses nondeterministically whether
/// to track it, at any depth, so that an evaluation nested in another one is checked too. The
/// tracked evaluation chooses one object (`target`). The first write to it, if the evaluation did
/// not create it, saves one of its bytes, also chosen nondeterministically. The end of the
/// evaluation checks that the byte has its saved value. A failure on one choice is a failure of
/// the check, so over all choices this checks every byte of every object that existed when each
/// evaluation started, without per-object state. The code of the evaluations nested in the
/// tracked one is part of it: the objects that they create are its own. A write that is undone
/// before the end, such as the borrow flag of a `RefCell`, is not an effect.
///
/// The choices are demonic: the check only asserts, it never assumes anything about the program.
#[derive(Clone, Copy)]
enum ClauseHook {
    Enter,
    Exit,
    Check,
    MarkOwned,
    Write,
    Dealloc,
    Forbid,
}

impl GotocHook for ClauseHook {
    fn hook_applies(
        &self,
        _tcx: TyCtxt,
        _instance: Instance,
        _instance_name: &str,
        _kani_tool_attr: Option<&String>,
    ) -> bool {
        unreachable!("{UNEXPECTED_CALL}")
    }

    fn handle(
        &self,
        gcx: &mut GotocCtx,
        _instance: Instance,
        mut fargs: Vec<Expr>,
        assign_to: &Place,
        target: Option<BasicBlockIdx>,
        span: Span,
    ) -> Stmt {
        let loc = gcx.codegen_span_stable(span);
        let target = target.unwrap();
        // `clause_effects_check(value)` returns its argument (codegen omits an argument of a
        // zero-sized type, which needs no assignment).
        let result = if let ClauseHook::Check = self
            && !fargs.is_empty()
        {
            let value = fargs.remove(0);
            let place = unwrap_or_return_codegen_unimplemented_stmt!(
                gcx,
                gcx.codegen_place_stable(assign_to, loc)
            );
            Some(place.goto_expr.assign(value, loc))
        } else {
            None
        };
        let Some(depth) = clause_depth(gcx) else {
            // The harness never evaluates a clause.
            return Stmt::block(
                result.into_iter().chain([Stmt::goto(bb_label(target), loc)]).collect(),
                loc,
            );
        };
        let zero = Expr::int_constant(0, depth.typ().clone());
        // Whether an evaluation is tracked. The evaluation that runs is the tracked one, or one
        // nested in it.
        let tracked_depth = clause_tracked_depth(gcx, depth.typ().clone(), loc);
        let in_tracked = tracked_depth.clone().neq(zero.clone());
        let body = match self {
            // `enter_contract_clause` calls it once it raised the depth: `depth` is the depth of
            // the evaluation that starts.
            ClauseHook::Enter => {
                let obj = clause_target(gcx, loc);
                let owned = clause_target_owned(gcx, loc);
                let tracking = clause_tracking(gcx, loc);
                let choose = in_tracked.not().and(Expr::nondet(Type::bool()));
                choose.if_then_else(
                    Stmt::block(
                        vec![
                            tracked_depth.assign(depth.clone(), loc),
                            obj.assign(Expr::nondet(Type::size_t()), loc),
                            owned.assign(Expr::bool_false(), loc),
                            tracking.assign(Expr::bool_false(), loc),
                        ],
                        loc,
                    ),
                    None,
                    loc,
                )
            }
            // `exit_contract_clause` calls it before it lowers the depth: `depth` is the depth of
            // the evaluation that ends.
            ClauseHook::Exit => {
                let tracking = clause_tracking(gcx, loc);
                tracked_depth.clone().eq(depth.clone()).if_then_else(
                    Stmt::block(
                        vec![
                            tracked_depth.assign(zero.clone(), loc),
                            tracking.assign(Expr::bool_false(), loc),
                        ],
                        loc,
                    ),
                    None,
                    loc,
                )
            }
            ClauseHook::Check => {
                // The tracked pointer is valid whenever the check reads it: it points into an
                // object that existed when the tracked evaluation started, and that is still
                // alive at its end. A deallocation of it fails `Dealloc`, and the evaluation
                // starts and ends in the same function, so the frames that existed when it
                // started still exist. So CBMC's pointer checks would only add properties.
                let loc = gcx.codegen_span_stable_with_pragmas(span, &["disable:pointer-check"]);
                let tracking = clause_tracking(gcx, loc);
                let tracked = clause_tracked(gcx, loc);
                let value = clause_tracked_value(gcx, loc);
                // Only the end of the tracked evaluation, not of one nested in it.
                let ends_tracked = tracked_depth.eq(depth.clone());
                gcx.codegen_assert(
                    ends_tracked.and(tracking).not().or(tracked.dereference().eq(value)),
                    PropertyClass::ContractClause,
                    "contract clause changes memory that it did not allocate",
                    loc,
                )
            }
            ClauseHook::MarkOwned => {
                let ptr = fargs.remove(0).cast_to(Type::void_pointer());
                let obj = clause_target(gcx, loc);
                let owned = clause_target_owned(gcx, loc);
                in_tracked.and(ptr.pointer_object().eq(obj)).if_then_else(
                    owned.assign(Expr::bool_true(), loc),
                    None,
                    loc,
                )
            }
            ClauseHook::Dealloc => {
                let ptr = fargs.remove(0).cast_to(Type::void_pointer());
                let obj = clause_target(gcx, loc);
                let owned = clause_target_owned(gcx, loc);
                let loc = gcx.codegen_caller_span_stable(span);
                let ok = in_tracked
                    .not()
                    .or(ptr.clone().is_nonnull().not())
                    .or(ptr.pointer_object().neq(obj))
                    .or(owned);
                gcx.codegen_assert(
                    ok,
                    PropertyClass::ContractClause,
                    "contract clause deallocates memory that it did not allocate",
                    loc,
                )
            }
            ClauseHook::Forbid => {
                let msg = fargs.remove(0);
                let msg = extract_msg_or_err(gcx, &msg, span, "clause_forbid");
                let loc = gcx.codegen_caller_span_stable(span);
                gcx.codegen_assert(depth.eq(zero), PropertyClass::ContractClause, &msg, loc)
            }
            ClauseHook::Write => {
                let ptr = fargs.remove(0).cast_to(Type::unsigned_int(8).to_pointer());
                let void_ptr = ptr.clone().cast_to(Type::void_pointer());
                let obj = clause_target(gcx, loc);
                let owned = clause_target_owned(gcx, loc);
                let tracking = clause_tracking(gcx, loc);
                let tracked = clause_tracked(gcx, loc);
                let value = clause_tracked_value(gcx, loc);
                let first_write = in_tracked
                    .and(void_ptr.clone().pointer_object().eq(obj))
                    .and(owned.not())
                    .and(tracking.clone().not());
                let (offset, offset_decl) =
                    gcx.decl_temp_variable(Type::size_t(), Some(Expr::nondet(Type::size_t())), loc);
                let ssize = Type::ssize_t();
                let delta = offset
                    .clone()
                    .cast_to(ssize.clone())
                    .sub(void_ptr.clone().pointer_offset().cast_to(ssize));
                // The offset is a fresh value: the assumption constrains nothing else.
                first_write.if_then_else(
                    Stmt::block(
                        vec![
                            offset_decl,
                            Stmt::assume(offset.lt(void_ptr.object_size()), loc),
                            tracking.assign(Expr::bool_true(), loc),
                            tracked.clone().assign(ptr.plus(delta), loc),
                            value.assign(tracked.dereference(), loc),
                        ],
                        loc,
                    ),
                    None,
                    loc,
                )
            }
        };
        Stmt::block(
            [body].into_iter().chain(result).chain([Stmt::goto(bb_label(target), loc)]).collect(),
            loc,
        )
    }
}

/// `kani::internal::contract_assume(cond)`: an assumption of the contract itself (see
/// `contract_assume` in `kani_core`). Unlike `kani::assume`, it is not checked in clause code.
struct ContractAssume;
impl GotocHook for ContractAssume {
    fn hook_applies(
        &self,
        _tcx: TyCtxt,
        _instance: Instance,
        _instance_name: &str,
        _kani_tool_attr: Option<&String>,
    ) -> bool {
        unreachable!("{UNEXPECTED_CALL}")
    }

    fn handle(
        &self,
        gcx: &mut GotocCtx,
        _instance: Instance,
        mut fargs: Vec<Expr>,
        _assign_to: &Place,
        target: Option<BasicBlockIdx>,
        span: Span,
    ) -> Stmt {
        assert_eq!(fargs.len(), 1);
        let cond = fargs.remove(0).cast_to(Type::bool());
        let loc = gcx.codegen_span_stable(span);
        Stmt::block(
            vec![gcx.codegen_assume(cond, loc), Stmt::goto(bb_label(target.unwrap()), loc)],
            loc,
        )
    }
}

/// `kani::assert(cond, msg)`: a Kani check of class [`PropertyClass::Assertion`].
struct Assert;
impl GotocHook for Assert {
    fn hook_applies(
        &self,
        _tcx: TyCtxt,
        _instance: Instance,
        _instance_name: &str,
        _kani_tool_attr: Option<&String>,
    ) -> bool {
        unreachable!("{UNEXPECTED_CALL}")
    }

    fn handle(
        &self,
        gcx: &mut GotocCtx,
        _instance: Instance,
        fargs: Vec<Expr>,
        _assign_to: &Place,
        target: Option<BasicBlockIdx>,
        span: Span,
    ) -> Stmt {
        codegen_assert_hook(gcx, fargs, target, span, PropertyClass::Assertion)
    }

    fn codegen_function_entry(
        &self,
        gcx: &mut GotocCtx,
        mut args: Vec<Expr>,
        span: Span,
    ) -> Option<Stmt> {
        assert_eq!(args.len(), 2);
        let cond = args.remove(0).cast_to(Type::bool());
        Some(gcx.codegen_assert_assume(
            cond,
            PropertyClass::Assertion,
            "kani::assert called through a function pointer",
            gcx.codegen_caller_span_stable(span),
        ))
    }
}

/// `kani::panic_assert(cond, msg)`, which Kani's `assert!`, `assert_eq!` and `assert_ne!`
/// overrides call: a Rust assertion, so a failure is a panic ([`PropertyClass::Panic`]).
struct PanicAssert;
impl GotocHook for PanicAssert {
    fn hook_applies(
        &self,
        _tcx: TyCtxt,
        _instance: Instance,
        _instance_name: &str,
        _kani_tool_attr: Option<&String>,
    ) -> bool {
        unreachable!("{UNEXPECTED_CALL}")
    }

    fn handle(
        &self,
        gcx: &mut GotocCtx,
        _instance: Instance,
        fargs: Vec<Expr>,
        _assign_to: &Place,
        target: Option<BasicBlockIdx>,
        span: Span,
    ) -> Stmt {
        codegen_assert_hook(gcx, fargs, target, span, PropertyClass::Panic)
    }
}

/// Generate `assert(cond); assume(cond)` with a reachability check for a call to an
/// assertion hook taking `(cond: bool, msg: &'static str)`.
fn codegen_assert_hook(
    gcx: &mut GotocCtx,
    mut fargs: Vec<Expr>,
    target: Option<BasicBlockIdx>,
    span: Span,
    property_class: PropertyClass,
) -> Stmt {
    assert_eq!(fargs.len(), 2);
    let cond = fargs.remove(0).cast_to(Type::bool());
    let msg = fargs.remove(0);
    let msg = extract_msg_or_err(gcx, &msg, span, "assert");
    let target = target.unwrap();
    let caller_loc = gcx.codegen_caller_span_stable(span);

    let (msg, reach_stmt) = gcx.codegen_reachability_check(msg, span);

    Stmt::block(
        vec![
            reach_stmt,
            gcx.codegen_assert_assume(cond, property_class, &msg, caller_loc),
            Stmt::goto(bb_label(target), caller_loc),
        ],
        caller_loc,
    )
}

struct UnsupportedCheck;
impl GotocHook for UnsupportedCheck {
    fn hook_applies(
        &self,
        _tcx: TyCtxt,
        _instance: Instance,
        _instance_name: &str,
        _kani_tool_attr: Option<&String>,
    ) -> bool {
        unreachable!("{UNEXPECTED_CALL}")
    }

    fn handle(
        &self,
        gcx: &mut GotocCtx,
        _instance: Instance,
        mut fargs: Vec<Expr>,
        _assign_to: &Place,
        target: Option<BasicBlockIdx>,
        span: Span,
    ) -> Stmt {
        assert_eq!(fargs.len(), 1);
        let msg = fargs.pop().unwrap();
        let msg = extract_msg_or_err(gcx, &msg, span, "unsupported");
        let caller_loc = gcx.codegen_caller_span_stable(span);
        if let Some(target) = target {
            Stmt::block(
                vec![
                    gcx.codegen_assert_assume_false(
                        PropertyClass::UnsupportedConstruct,
                        &msg,
                        caller_loc,
                    ),
                    Stmt::goto(bb_label(target), caller_loc),
                ],
                caller_loc,
            )
        } else {
            gcx.codegen_assert_assume_false(PropertyClass::UnsupportedConstruct, &msg, caller_loc)
        }
    }
}

struct SafetyCheck;
impl GotocHook for SafetyCheck {
    fn hook_applies(
        &self,
        _tcx: TyCtxt,
        _instance: Instance,
        _instance_name: &str,
        _kani_tool_attr: Option<&String>,
    ) -> bool {
        unreachable!("{UNEXPECTED_CALL}")
    }

    fn handle(
        &self,
        gcx: &mut GotocCtx,
        _instance: Instance,
        mut fargs: Vec<Expr>,
        _assign_to: &Place,
        target: Option<BasicBlockIdx>,
        span: Span,
    ) -> Stmt {
        assert_eq!(fargs.len(), 2);
        let msg = fargs.pop().unwrap();
        let cond = fargs.pop().unwrap().cast_to(Type::bool());
        let msg = extract_msg_or_err(gcx, &msg, span, "safety_check");
        let target = target.unwrap();
        let caller_loc = gcx.codegen_caller_span_stable(span);
        Stmt::block(
            vec![
                gcx.codegen_assert_assume(cond, PropertyClass::SafetyCheck, &msg, caller_loc),
                Stmt::goto(bb_label(target), caller_loc),
            ],
            caller_loc,
        )
    }
}

struct SafetyCheckNoAssume;
impl GotocHook for SafetyCheckNoAssume {
    fn hook_applies(
        &self,
        _tcx: TyCtxt,
        _instance: Instance,
        _instance_name: &str,
        _kani_tool_attr: Option<&String>,
    ) -> bool {
        unreachable!("{UNEXPECTED_CALL}")
    }

    fn handle(
        &self,
        gcx: &mut GotocCtx,
        _instance: Instance,
        mut fargs: Vec<Expr>,
        _assign_to: &Place,
        target: Option<BasicBlockIdx>,
        span: Span,
    ) -> Stmt {
        assert_eq!(fargs.len(), 2);
        let msg = fargs.pop().unwrap();
        let cond = fargs.pop().unwrap().cast_to(Type::bool());
        let msg = extract_msg_or_err(gcx, &msg, span, "safety_check_no_assume");
        let target = target.unwrap();
        let caller_loc = gcx.codegen_caller_span_stable(span);
        Stmt::block(
            vec![
                gcx.codegen_assert(cond, PropertyClass::SafetyCheck, &msg, caller_loc),
                Stmt::goto(bb_label(target), caller_loc),
            ],
            caller_loc,
        )
    }
}

/// The check of the aliasing checks that an access is not undefined behavior
/// (`kani::internal::aliasing_ub_check`, `check_aliasing::insert_ub_check`): an assertion without an
/// assumption, as `SafetyCheckNoAssume`, for each over-approximation that the access's result may
/// be computed under. The watched-tag monitor holds the one that applies in a static
/// (`WATCHED_ALARM_LABEL`, 0 for none, `check_aliasing::ALARM_LABELS` for the others); the
/// assertion for label `k` fails only where the result is undefined behavior and the static holds
/// `k`, and its message says what the label means. The plain assertion fails where the static holds
/// any value that no labeled assertion takes, 0 and any other, so that a label without its own
/// assertion still reports. Where no over-approximation can occur (no loop head and no footprints,
/// or no such static) there is only the plain assertion. On every path
/// where the static is a constant, symbolic execution drops the assertions of the other labels,
/// whose conditions it simplifies to true: a program whose paths never change the label has the
/// formula it had without them.
struct AliasingUbCheck;
impl GotocHook for AliasingUbCheck {
    fn hook_applies(
        &self,
        _tcx: TyCtxt,
        _instance: Instance,
        _instance_name: &str,
        _kani_tool_attr: Option<&String>,
    ) -> bool {
        unreachable!("{UNEXPECTED_CALL}")
    }

    fn handle(
        &self,
        gcx: &mut GotocCtx,
        _instance: Instance,
        mut fargs: Vec<Expr>,
        _assign_to: &Place,
        target: Option<BasicBlockIdx>,
        span: Span,
    ) -> Stmt {
        assert_eq!(fargs.len(), 2);
        let msg = fargs.pop().unwrap();
        let cond = fargs.pop().unwrap().cast_to(Type::bool());
        let msg = extract_msg_or_err(gcx, &msg, span, "aliasing_ub_check");
        let target = target.unwrap();
        let caller_loc = gcx.codegen_caller_span_stable(span);
        // The labels the unit can produce, and one per footprint stub of the unit, which names
        // the stub's function.
        let mut labels: Vec<(u8, String)> =
            crate::kani_middle::transform::check_aliasing::alarm_labels(
                &gcx.queries,
                gcx.transformer.alarm_loop_head,
            )
            .into_iter()
            .map(|(value, text)| (value, text.to_string()))
            .collect();
        labels.extend(gcx.transformer.alarm_stub_labels.iter().map(|(value, name)| {
            (*value, crate::kani_middle::transform::check_aliasing::alarm_stub_label_text(name))
        }));
        let mut stmts = match gcx.alarm_label() {
            Some(label) if !labels.is_empty() => {
                let typ = label.typ().clone();
                // Not `label != 0`: a value without its own assertion must not hide a report.
                let labeled = labels
                    .iter()
                    .map(|(value, _)| label.clone().eq(Expr::int_constant(*value, typ.clone())))
                    .reduce(|any, this| any.or(this))
                    .unwrap();
                let unlabeled = cond.clone().or(labeled);
                let mut stmts = vec![gcx.codegen_assert(
                    unlabeled,
                    PropertyClass::SafetyCheck,
                    &msg,
                    caller_loc,
                )];
                for (value, text) in labels {
                    let labeled =
                        cond.clone().or(label.clone().neq(Expr::int_constant(value, typ.clone())));
                    let msg = format!("{msg}. {text}");
                    stmts.push(gcx.codegen_assert(
                        labeled,
                        PropertyClass::SafetyCheck,
                        &msg,
                        caller_loc,
                    ));
                }
                stmts
            }
            _ => vec![gcx.codegen_assert(cond, PropertyClass::SafetyCheck, &msg, caller_loc)],
        };
        stmts.push(Stmt::goto(bb_label(target), caller_loc));
        Stmt::block(stmts, caller_loc)
    }
}

/// The checks of footprint stubs (`kani::footprint_gate_check` and
/// `kani::footprint_conditional_check`): an assertion of their own property class, not followed by
/// an assumption.
struct FootprintCheck(PropertyClass);
impl GotocHook for FootprintCheck {
    fn hook_applies(
        &self,
        _tcx: TyCtxt,
        _instance: Instance,
        _instance_name: &str,
        _kani_tool_attr: Option<&String>,
    ) -> bool {
        unreachable!("{UNEXPECTED_CALL}")
    }

    fn handle(
        &self,
        gcx: &mut GotocCtx,
        _instance: Instance,
        mut fargs: Vec<Expr>,
        _assign_to: &Place,
        target: Option<BasicBlockIdx>,
        span: Span,
    ) -> Stmt {
        assert_eq!(fargs.len(), 2);
        let msg = fargs.pop().unwrap();
        let cond = fargs.pop().unwrap().cast_to(Type::bool());
        let msg = extract_msg_or_err(gcx, &msg, span, "footprint_check");
        let target = target.unwrap();
        let caller_loc = gcx.codegen_caller_span_stable(span);
        Stmt::block(
            vec![
                gcx.codegen_assert(cond, self.0.clone(), &msg, caller_loc),
                Stmt::goto(bb_label(target), caller_loc),
            ],
            caller_loc,
        )
    }
}

/// The covers of footprint contracts (`kani::internal::footprint_cover`): a cover of their own
/// property class, which `kani::cover!` cannot produce, so that kani-driver can tell them from a
/// harness's covers.
struct FootprintCover;
impl GotocHook for FootprintCover {
    fn hook_applies(
        &self,
        _tcx: TyCtxt,
        _instance: Instance,
        _instance_name: &str,
        _kani_tool_attr: Option<&String>,
    ) -> bool {
        unreachable!("{UNEXPECTED_CALL}")
    }

    fn handle(
        &self,
        gcx: &mut GotocCtx,
        _instance: Instance,
        mut fargs: Vec<Expr>,
        _assign_to: &Place,
        target: Option<BasicBlockIdx>,
        span: Span,
    ) -> Stmt {
        assert_eq!(fargs.len(), 2);
        let msg = fargs.pop().unwrap();
        let cond = fargs.pop().unwrap().cast_to(Type::bool());
        let msg = extract_msg_or_err(gcx, &msg, span, "footprint_cover");
        let target = target.unwrap();
        let caller_loc = gcx.codegen_caller_span_stable(span);
        Stmt::block(
            vec![
                // As `codegen_cover`: the cover is the assertion of its negation.
                gcx.codegen_assert(
                    cond.not(),
                    PropertyClass::AliasingFootprintCover,
                    &msg,
                    caller_loc,
                ),
                Stmt::goto(bb_label(target), caller_loc),
            ],
            caller_loc,
        )
    }
}

// TODO: Remove this and replace occurrences with `SanityCheck`.
struct Check;
impl GotocHook for Check {
    fn hook_applies(
        &self,
        _tcx: TyCtxt,
        _instance: Instance,
        _instance_name: &str,
        _kani_tool_attr: Option<&String>,
    ) -> bool {
        unreachable!("{UNEXPECTED_CALL}")
    }

    fn handle(
        &self,
        gcx: &mut GotocCtx,
        _instance: Instance,
        mut fargs: Vec<Expr>,
        _assign_to: &Place,
        target: Option<BasicBlockIdx>,
        span: Span,
    ) -> Stmt {
        assert_eq!(fargs.len(), 2);
        let cond = fargs.remove(0).cast_to(Type::bool());
        let msg = fargs.remove(0);
        let msg = extract_msg_or_err(gcx, &msg, span, "check");
        let target = target.unwrap();
        let caller_loc = gcx.codegen_caller_span_stable(span);

        let (msg, reach_stmt) = gcx.codegen_reachability_check(msg, span);

        Stmt::block(
            vec![
                reach_stmt,
                gcx.codegen_assert(cond, PropertyClass::Assertion, &msg, caller_loc),
                Stmt::goto(bb_label(target), caller_loc),
            ],
            caller_loc,
        )
    }
}

struct Nondet;

impl GotocHook for Nondet {
    fn hook_applies(
        &self,
        _tcx: TyCtxt,
        _instance: Instance,
        _instance_name: &str,
        _kani_tool_attr: Option<&String>,
    ) -> bool {
        unreachable!("{UNEXPECTED_CALL}")
    }

    fn handle(
        &self,
        gcx: &mut GotocCtx,
        _instance: Instance,
        fargs: Vec<Expr>,
        assign_to: &Place,
        target: Option<BasicBlockIdx>,
        span: Span,
    ) -> Stmt {
        assert!(fargs.is_empty());
        let loc = gcx.codegen_span_stable(span);
        let target = target.unwrap();
        let pt = gcx.place_ty_stable(assign_to);
        if pt.kind().is_unit() {
            Stmt::goto(bb_label(target), loc)
        } else {
            let pe = unwrap_or_return_codegen_unimplemented_stmt!(
                gcx,
                gcx.codegen_place_stable(assign_to, loc)
            )
            .goto_expr;
            Stmt::block(
                vec![
                    pe.assign(gcx.codegen_ty_stable(pt).nondet(), loc),
                    Stmt::goto(bb_label(target), loc),
                ],
                loc,
            )
        }
    }
}

/// Handles panic calls, including rewritten native assertions targeting `panic_stub`.
/// For those calls, operand 0 supplies the diagnostic and the remaining operands are
/// evaluated in order to preserve their safety checks.
struct Panic;

impl GotocHook for Panic {
    fn hook_applies(
        &self,
        tcx: TyCtxt,
        instance: Instance,
        instance_name: &str,
        kani_tool_attr: Option<&String>,
    ) -> bool {
        is_panic_function(tcx, instance, instance_name, kani_tool_attr)
    }

    fn handle(
        &self,
        gcx: &mut GotocCtx,
        _instance: Instance,
        fargs: Vec<Expr>,
        _assign_to: &Place,
        _target: Option<BasicBlockIdx>,
        span: Span,
    ) -> Stmt {
        gcx.codegen_panic(span, fargs)
    }
}

/// Encodes __CPROVER_r_ok(ptr, size)
struct IsAllocated;
impl GotocHook for IsAllocated {
    fn hook_applies(
        &self,
        _tcx: TyCtxt,
        _instance: Instance,
        _instance_name: &str,
        _kani_tool_attr: Option<&String>,
    ) -> bool {
        unreachable!("{UNEXPECTED_CALL}")
    }

    fn handle(
        &self,
        gcx: &mut GotocCtx,
        _instance: Instance,
        mut fargs: Vec<Expr>,
        assign_to: &Place,
        target: Option<BasicBlockIdx>,
        span: Span,
    ) -> Stmt {
        assert_eq!(fargs.len(), 2);
        let size = fargs.pop().unwrap();
        let ptr = fargs.pop().unwrap().cast_to(Type::void_pointer());
        let target = target.unwrap();
        let loc = gcx.codegen_caller_span_stable(span);
        let ret_place = unwrap_or_return_codegen_unimplemented_stmt!(
            gcx,
            gcx.codegen_place_stable(assign_to, loc)
        );
        let ret_type = ret_place.goto_expr.typ().clone();

        Stmt::block(
            vec![
                ret_place.goto_expr.assign(Expr::read_ok(ptr, size).cast_to(ret_type), loc),
                Stmt::goto(bb_label(target), loc),
            ],
            loc,
        )
    }
}

/// The goto function of `kani::mem::havoc_statics`. goto-instrument's `--dfcc` instruments no
/// function whose name starts with `__VERIFIER`, so the havoc's writes are not checked against the
/// write set of the contract under check, as those of the aliasing checks' own models are not: they
/// stand for what a caller wrote before the call.
pub const HAVOC_STATICS_FN: &str = "__VERIFIER_kani_havoc_statics";

/// The markers of the statics that hold the state of Kani's own checks, which the havoc of the
/// program's statics leaves alone (`kani::mem::havoc_statics`): the aliasing checks' (the
/// contract's `checks_state`), and the memory-initialization and validity checks' (a havoc of
/// those would make the checks fail spuriously, not hide a failure).
pub const CHECKS_STATE_MARKERS: [&str; 5] = [
    "KaniAliasingState",
    "KaniAliasingCallState",
    "KaniAliasingWatchedState",
    "KaniMemoryInitializationState",
    "KaniUntypedWriteState",
];

/// The havoc of every static the program may write (`kani::mem::havoc_statics`): a call of the
/// goto function `HAVOC_STATICS_FN`, which `GotocCtx::codegen_havoc_statics_fn` defines once the
/// whole harness is codegened, when every static has its symbol.
struct HavocStatics;
impl GotocHook for HavocStatics {
    fn hook_applies(
        &self,
        _tcx: TyCtxt,
        _instance: Instance,
        _instance_name: &str,
        _kani_tool_attr: Option<&String>,
    ) -> bool {
        unreachable!("{UNEXPECTED_CALL}")
    }

    fn handle(
        &self,
        gcx: &mut GotocCtx,
        _instance: Instance,
        fargs: Vec<Expr>,
        _assign_to: &Place,
        target: Option<BasicBlockIdx>,
        span: Span,
    ) -> Stmt {
        assert!(fargs.is_empty());
        let target = target.unwrap();
        let loc = gcx.codegen_caller_span_stable(span);
        let function = gcx.declare_havoc_statics_fn(loc);
        Stmt::block(
            vec![function.call(vec![]).as_stmt(loc), Stmt::goto(bb_label(target), loc)],
            loc,
        )
    }
}

/// The goto function that answers `kani::mem::is_global_object`.
pub const GLOBAL_OBJECT_FN: &str = "__kani_global_object";

/// Whether an object ID is that of a global of the program (`kani::mem::is_global_object`): a
/// call of the goto function `GLOBAL_OBJECT_FN`, which `GotocCtx::codegen_global_object_fn`
/// defines once the whole harness is codegened, when every global has its symbol.
struct GlobalObject;
impl GotocHook for GlobalObject {
    fn hook_applies(
        &self,
        _tcx: TyCtxt,
        _instance: Instance,
        _instance_name: &str,
        _kani_tool_attr: Option<&String>,
    ) -> bool {
        unreachable!("{UNEXPECTED_CALL}")
    }

    fn handle(
        &self,
        gcx: &mut GotocCtx,
        _instance: Instance,
        mut fargs: Vec<Expr>,
        assign_to: &Place,
        target: Option<BasicBlockIdx>,
        span: Span,
    ) -> Stmt {
        assert_eq!(fargs.len(), 1);
        let obj = fargs.pop().unwrap().cast_to(Type::size_t());
        let target = target.unwrap();
        let loc = gcx.codegen_caller_span_stable(span);
        let ret_place = unwrap_or_return_codegen_unimplemented_stmt!(
            gcx,
            gcx.codegen_place_stable(assign_to, loc)
        );
        let ret_type = ret_place.goto_expr.typ().clone();
        let function = gcx.declare_global_object_fn(loc);
        Stmt::block(
            vec![
                ret_place.goto_expr.assign(function.call(vec![obj]).cast_to(ret_type), loc),
                Stmt::goto(bb_label(target), loc),
            ],
            loc,
        )
    }
}

/// The goto function that answers `kani::mem::is_inert_object`.
pub const INERT_OBJECT_FN: &str = "__kani_inert_object";

/// Whether an object ID is that of a function or of a vtable (`kani::mem::is_inert_object`): a
/// call of the goto function `INERT_OBJECT_FN`, which `GotocCtx::codegen_inert_object_fn` defines
/// once the whole harness is codegened, when every function and vtable has its symbol.
struct InertObject;
impl GotocHook for InertObject {
    fn hook_applies(
        &self,
        _tcx: TyCtxt,
        _instance: Instance,
        _instance_name: &str,
        _kani_tool_attr: Option<&String>,
    ) -> bool {
        unreachable!("{UNEXPECTED_CALL}")
    }

    fn handle(
        &self,
        gcx: &mut GotocCtx,
        _instance: Instance,
        mut fargs: Vec<Expr>,
        assign_to: &Place,
        target: Option<BasicBlockIdx>,
        span: Span,
    ) -> Stmt {
        assert_eq!(fargs.len(), 1);
        let obj = fargs.pop().unwrap().cast_to(Type::size_t());
        let target = target.unwrap();
        let loc = gcx.codegen_caller_span_stable(span);
        let ret_place = unwrap_or_return_codegen_unimplemented_stmt!(
            gcx,
            gcx.codegen_place_stable(assign_to, loc)
        );
        let ret_type = ret_place.goto_expr.typ().clone();
        let function = gcx.declare_inert_object_fn(loc);
        Stmt::block(
            vec![
                ret_place.goto_expr.assign(function.call(vec![obj]).cast_to(ret_type), loc),
                Stmt::goto(bb_label(target), loc),
            ],
            loc,
        )
    }
}

/// The goto function that answers `kani::mem::is_read_only_object`.
pub const READ_ONLY_OBJECT_FN: &str = "__kani_read_only_object";

/// Whether an object ID is that of a global whose memory is read-only
/// (`kani::mem::is_read_only_object`): a call of the goto function `READ_ONLY_OBJECT_FN`, which
/// `GotocCtx::codegen_read_only_object_fn` defines once the whole harness is codegened, when every
/// global has its symbol.
struct ReadOnlyObject;
impl GotocHook for ReadOnlyObject {
    fn hook_applies(
        &self,
        _tcx: TyCtxt,
        _instance: Instance,
        _instance_name: &str,
        _kani_tool_attr: Option<&String>,
    ) -> bool {
        unreachable!("{UNEXPECTED_CALL}")
    }

    fn handle(
        &self,
        gcx: &mut GotocCtx,
        _instance: Instance,
        mut fargs: Vec<Expr>,
        assign_to: &Place,
        target: Option<BasicBlockIdx>,
        span: Span,
    ) -> Stmt {
        assert_eq!(fargs.len(), 1);
        let obj = fargs.pop().unwrap().cast_to(Type::size_t());
        let target = target.unwrap();
        let loc = gcx.codegen_caller_span_stable(span);
        let ret_place = unwrap_or_return_codegen_unimplemented_stmt!(
            gcx,
            gcx.codegen_place_stable(assign_to, loc)
        );
        let ret_type = ret_place.goto_expr.typ().clone();
        let function = gcx.declare_read_only_object_fn(loc);
        Stmt::block(
            vec![
                ret_place.goto_expr.assign(function.call(vec![obj]).cast_to(ret_type), loc),
                Stmt::goto(bb_label(target), loc),
            ],
            loc,
        )
    }
}

/// The goto function that answers `kani::mem::idata_points_into`.
pub const IDATA_POINTS_INTO_FN: &str = "__kani_idata_points_into";

/// Whether an object ID is that of a global whose initial data points into another object
/// (`kani::mem::idata_points_into`): a call of the goto function `IDATA_POINTS_INTO_FN`, which
/// `GotocCtx::codegen_idata_points_into_fn` defines once the whole harness is codegened, when
/// every global has its initial data.
struct IdataPointsInto;
impl GotocHook for IdataPointsInto {
    fn hook_applies(
        &self,
        _tcx: TyCtxt,
        _instance: Instance,
        _instance_name: &str,
        _kani_tool_attr: Option<&String>,
    ) -> bool {
        unreachable!("{UNEXPECTED_CALL}")
    }

    fn handle(
        &self,
        gcx: &mut GotocCtx,
        _instance: Instance,
        mut fargs: Vec<Expr>,
        assign_to: &Place,
        target: Option<BasicBlockIdx>,
        span: Span,
    ) -> Stmt {
        assert_eq!(fargs.len(), 2);
        let obj = fargs.pop().unwrap().cast_to(Type::size_t());
        let src_obj = fargs.pop().unwrap().cast_to(Type::size_t());
        let target = target.unwrap();
        let loc = gcx.codegen_caller_span_stable(span);
        let ret_place = unwrap_or_return_codegen_unimplemented_stmt!(
            gcx,
            gcx.codegen_place_stable(assign_to, loc)
        );
        let ret_type = ret_place.goto_expr.typ().clone();
        let function = gcx.declare_idata_points_into_fn(loc);
        Stmt::block(
            vec![
                ret_place
                    .goto_expr
                    .assign(function.call(vec![src_obj, obj]).cast_to(ret_type), loc),
                Stmt::goto(bb_label(target), loc),
            ],
            loc,
        )
    }
}

impl GotocCtx<'_, '_> {
    /// The goto function `INERT_OBJECT_FN`, declared without a body: the body comes once the
    /// whole harness is codegened (`codegen_inert_object_fn`).
    fn declare_inert_object_fn(&mut self, loc: Location) -> Expr {
        self.uses_inert_object = true;
        let symbol = self.ensure(INERT_OBJECT_FN, |gcx, name| {
            let ident = format!("{name}::obj");
            let param =
                GotoSymbol::variable(&ident, "obj", Type::size_t(), loc).with_is_parameter(true);
            gcx.symbol_table.insert(param);
            let typ = Type::code(
                vec![Type::size_t().as_parameter(Some(ident.into()), Some("obj".into()))],
                Type::c_bool(),
            );
            GotoSymbol::function(name, typ, None, name, loc)
        });
        Expr::symbol_expression(symbol.name, symbol.typ.clone()).with_location(loc)
    }

    /// The body of `INERT_OBJECT_FN`, if the harness calls it: whether `obj` is the object of a
    /// function with a body or of a vtable (`codegen_vtable` records them). A foreign function
    /// without one is left out: goto-instrument rejects some of their symbol expressions, and
    /// counting one as not inert only costs precision. One test per symbol, in a flat sequence of
    /// statements.
    pub fn codegen_inert_object_fn(&mut self) {
        if !self.uses_inert_object {
            return;
        }
        let symbol = self.symbol_table.lookup(INERT_OBJECT_FN).unwrap().clone();
        let loc = symbol.location;
        let obj = Expr::symbol_expression(format!("{INERT_OBJECT_FN}::obj"), Type::size_t());
        let vtables = self.vtable_objects.clone();
        let inert: Vec<(InternedString, Type)> = self
            .symbol_table
            .iter()
            .filter(|(name, sym)| {
                !sym.is_type
                    && !sym.is_macro
                    && !sym.is_parameter
                    && ((sym.typ.is_code() && !matches!(sym.value, SymbolValues::None))
                        || vtables.contains(*name))
                    && sym.name != symbol.name
            })
            .map(|(name, sym)| (*name, sym.typ.clone()))
            .collect();
        let mut stmts: Vec<Stmt> = inert
            .into_iter()
            .map(|(name, typ)| {
                // CBMC's linker needs a location on a symbol expression whose symbol the C
                // library may define too.
                let object = Expr::pointer_object(
                    Expr::symbol_expression(name, typ)
                        .with_location(loc)
                        .address_of()
                        .cast_to(Type::void_pointer()),
                )
                .cast_to(Type::size_t());
                Stmt::if_then_else(
                    obj.clone().eq(object),
                    Stmt::ret(Some(Expr::c_true()), loc),
                    None,
                    loc,
                )
            })
            .collect();
        stmts.push(Stmt::ret(Some(Expr::c_false()), loc));
        self.symbol_table
            .update_fn_declaration_with_definition(INERT_OBJECT_FN, Stmt::block(stmts, loc));
    }

    /// The goto function `READ_ONLY_OBJECT_FN`, declared without a body: the body comes once the
    /// whole harness is codegened (`codegen_read_only_object_fn`).
    fn declare_read_only_object_fn(&mut self, loc: Location) -> Expr {
        self.uses_read_only_object = true;
        let symbol = self.ensure(READ_ONLY_OBJECT_FN, |gcx, name| {
            let ident = format!("{name}::obj");
            let param =
                GotoSymbol::variable(&ident, "obj", Type::size_t(), loc).with_is_parameter(true);
            gcx.symbol_table.insert(param);
            let typ = Type::code(
                vec![Type::size_t().as_parameter(Some(ident.into()), Some("obj".into()))],
                Type::c_bool(),
            );
            GotoSymbol::function(name, typ, None, name, loc)
        });
        Expr::symbol_expression(symbol.name, symbol.typ.clone()).with_location(loc)
    }

    /// The body of `READ_ONLY_OBJECT_FN`, if the harness calls it: whether `obj` is the object of
    /// a global whose allocation rustc interned as immutable (`codegen_alloc_in_memory` records
    /// them): the memory of a constant, a promoted value or a literal, a static without interior
    /// mutability that is no thread-local, and the memory that such a global's initial data points
    /// to. Miri rejects every write to it ("writing to allocN which is read-only"), and the atomic
    /// loads that need writable memory. A thread-local is left out (`codegen_static`): Miri gives
    /// each thread a copy in writable memory, so such a load of it is no undefined behavior, and a
    /// write to one without interior mutability goes through the shared reference that names it,
    /// which the borrow rules check. One test per global, in a flat sequence of statements.
    pub fn codegen_read_only_object_fn(&mut self) {
        if !self.uses_read_only_object {
            return;
        }
        let symbol = self.symbol_table.lookup(READ_ONLY_OBJECT_FN).unwrap().clone();
        let loc = symbol.location;
        let obj = Expr::symbol_expression(format!("{READ_ONLY_OBJECT_FN}::obj"), Type::size_t());
        let globals: Vec<(InternedString, Type)> = self
            .read_only_globals
            .iter()
            .filter_map(|name| {
                let sym = self.symbol_table.lookup(*name)?;
                Some((*name, sym.typ.clone()))
            })
            .collect();
        let mut stmts: Vec<Stmt> = globals
            .into_iter()
            .map(|(name, typ)| {
                // CBMC's linker needs a location on a symbol expression whose symbol the C
                // library may define too.
                let object = Expr::pointer_object(
                    Expr::symbol_expression(name, typ)
                        .with_location(loc)
                        .address_of()
                        .cast_to(Type::void_pointer()),
                )
                .cast_to(Type::size_t());
                Stmt::if_then_else(
                    obj.clone().eq(object),
                    Stmt::ret(Some(Expr::c_true()), loc),
                    None,
                    loc,
                )
            })
            .collect();
        stmts.push(Stmt::ret(Some(Expr::c_false()), loc));
        self.symbol_table
            .update_fn_declaration_with_definition(READ_ONLY_OBJECT_FN, Stmt::block(stmts, loc));
    }

    /// The goto function `IDATA_POINTS_INTO_FN`, declared without a body: the body comes once the
    /// whole harness is codegened (`codegen_idata_points_into_fn`).
    fn declare_idata_points_into_fn(&mut self, loc: Location) -> Expr {
        self.uses_idata_points_into = true;
        let symbol = self.ensure(IDATA_POINTS_INTO_FN, |gcx, name| {
            let mut params = vec![];
            for param in ["src_obj", "obj"] {
                let ident = format!("{name}::{param}");
                let symbol = GotoSymbol::variable(&ident, param, Type::size_t(), loc)
                    .with_is_parameter(true);
                gcx.symbol_table.insert(symbol);
                params.push(Type::size_t().as_parameter(Some(ident.into()), Some(param.into())));
            }
            let typ = Type::code(params, Type::c_bool());
            GotoSymbol::function(name, typ, None, name, loc)
        });
        Expr::symbol_expression(symbol.name, symbol.typ.clone()).with_location(loc)
    }

    /// The body of `IDATA_POINTS_INTO_FN`, if the harness calls it: whether `src_obj` is the
    /// object of a global whose initial data holds a pointer into `obj`. Every global's initial
    /// data comes from `codegen_alloc_in_memory`, which records its pointers, except an `extern`
    /// static's, which counts as pointing into every object. One test per global, with one test
    /// per pointer of its initial data, in a flat sequence of statements.
    pub fn codegen_idata_points_into_fn(&mut self) {
        if !self.uses_idata_points_into {
            return;
        }
        let symbol = self.symbol_table.lookup(IDATA_POINTS_INTO_FN).unwrap().clone();
        let loc = symbol.location;
        let src_obj =
            Expr::symbol_expression(format!("{IDATA_POINTS_INTO_FN}::src_obj"), Type::size_t());
        let obj = Expr::symbol_expression(format!("{IDATA_POINTS_INTO_FN}::obj"), Type::size_t());
        let object = |ptr: Expr| {
            Expr::pointer_object(ptr.cast_to(Type::void_pointer())).cast_to(Type::size_t())
        };
        let globals: Vec<(InternedString, Type, Vec<Expr>)> = self
            .idata_pointers
            .iter()
            .filter_map(|(name, pointers)| {
                let sym = self.symbol_table.lookup(*name)?;
                Some((*name, sym.typ.clone(), pointers.clone()))
            })
            .collect();
        let mut stmts: Vec<Stmt> = globals
            .into_iter()
            .map(|(name, typ, pointers)| {
                let tests: Vec<Stmt> = pointers
                    .into_iter()
                    .map(|ptr| {
                        Stmt::if_then_else(
                            obj.clone().eq(object(ptr)),
                            Stmt::ret(Some(Expr::c_true()), loc),
                            None,
                            loc,
                        )
                    })
                    .collect();
                // CBMC's linker needs a location on a symbol expression whose symbol the C
                // library may define too.
                let global =
                    object(Expr::symbol_expression(name, typ).with_location(loc).address_of());
                Stmt::if_then_else(src_obj.clone().eq(global), Stmt::block(tests, loc), None, loc)
            })
            .collect();
        // An `extern` static has no initializer here (CBMC initializes it nondeterministically):
        // its initial data may hold a pointer into any object.
        let externs: Vec<(InternedString, Type)> = self
            .symbol_table
            .iter()
            .filter(|(_, sym)| {
                sym.is_extern
                    && sym.is_static_lifetime
                    && !sym.is_type
                    && !sym.is_macro
                    && !sym.is_parameter
                    && !sym.typ.is_code()
            })
            .map(|(name, sym)| (*name, sym.typ.clone()))
            .collect();
        for (name, typ) in externs {
            let global = object(Expr::symbol_expression(name, typ).with_location(loc).address_of());
            stmts.push(Stmt::if_then_else(
                src_obj.clone().eq(global),
                Stmt::ret(Some(Expr::c_true()), loc),
                None,
                loc,
            ));
        }
        stmts.push(Stmt::ret(Some(Expr::c_false()), loc));
        self.symbol_table
            .update_fn_declaration_with_definition(IDATA_POINTS_INTO_FN, Stmt::block(stmts, loc));
    }

    /// The goto function `HAVOC_STATICS_FN`, declared without a body: the body comes once the
    /// whole harness is codegened (`codegen_havoc_statics_fn`).
    fn declare_havoc_statics_fn(&mut self, loc: Location) -> Expr {
        self.uses_havoc_statics = true;
        let symbol = self.ensure(HAVOC_STATICS_FN, |_, name| {
            GotoSymbol::function(name, Type::code(vec![], Type::empty()), None, name, loc)
        });
        Expr::symbol_expression(symbol.name, symbol.typ.clone()).with_location(loc)
    }

    /// The body of `HAVOC_STATICS_FN`, if the harness calls it: any value for every symbol of
    /// static lifetime that is a variable of the program, from every crate, thread-locals and
    /// `extern` statics included, except the constants (`is_static_const`: an immutable static
    /// without interior mutability, a literal, a vtable), the verifier's own symbols (`__CPROVER`
    /// names, among them those of Kani's contract machinery) and `excluded`, the statics of Kani's
    /// checks (`CHECKS_STATE_MARKERS`). These are the statics that goto-instrument's `--dfcc`
    /// makes nondeterministic at a contract harness's start. A static whose type the havoc cannot
    /// write (an incomplete or empty type) fails as unsupported. Then the cover that tells the
    /// driver's record the havoc ran (`FOOTPRINT_PROOF_STATIC_HAVOC_COVER`).
    pub fn codegen_havoc_statics_fn(
        &mut self,
        excluded: &HashSet<InternedString>,
        reserved: &[InternedString],
    ) {
        if !self.uses_havoc_statics {
            return;
        }
        let symbol = self.symbol_table.lookup(HAVOC_STATICS_FN).unwrap().clone();
        let loc = symbol.location;
        let targets: Vec<(InternedString, Type)> = self
            .symbol_table
            .iter()
            .filter(|(name, sym)| {
                sym.is_static_lifetime
                    && !sym.is_type
                    && !sym.is_macro
                    && !sym.is_parameter
                    && !sym.typ.is_code()
                    && !sym.is_static_const
                    && !name.starts_with("__CPROVER")
                    && !excluded.contains(*name)
            })
            .map(|(name, sym)| (*name, sym.typ.clone()))
            .collect();
        let mut stmts: Vec<Stmt> = targets
            .into_iter()
            .map(|(name, typ)| {
                if self.havoc_writable(&typ) {
                    let var = Expr::symbol_expression(name, typ.clone()).with_location(loc);
                    var.assign(Expr::nondet(typ), loc)
                } else {
                    self.codegen_assert_assume_false(
                        PropertyClass::UnsupportedConstruct,
                        &format!(
                            "Kani's aliasing checks cannot check this proof of a footprint: they \
                             cannot give the static `{name}` the values a caller may leave in it"
                        ),
                        loc,
                    )
                }
            })
            .collect();
        // A static of the program exported under a name the verifier reserves (`__CPROVER`): the
        // filter above leaves it out with the verifier's own symbols, as DFCC's havoc at the
        // harness's start does, so no havoc gives it the values a caller may leave in it. The proof
        // fails closed.
        for name in reserved {
            stmts.push(self.codegen_assert_assume_false(
                PropertyClass::UnsupportedConstruct,
                &format!(
                    "Kani's aliasing checks cannot check this proof of a footprint: the static \
                     `{name}` is exported under a name the verifier reserves (`__CPROVER`), which \
                     no havoc of the statics gives the values a caller may leave in it"
                ),
                loc,
            ));
        }
        stmts.push(self.codegen_assert(
            Expr::bool_false(),
            PropertyClass::AliasingFootprintCover,
            kani_metadata::FOOTPRINT_PROOF_STATIC_HAVOC_COVER,
            loc,
        ));
        self.symbol_table
            .update_fn_declaration_with_definition(HAVOC_STATICS_FN, Stmt::block(stmts, loc));
    }

    /// Whether the havoc of the statics can give a variable of type `typ` any value: not where
    /// its type is empty, incomplete (an `extern type`) or a flexible array.
    fn havoc_writable(&self, typ: &Type) -> bool {
        match typ.unwrap_typedef() {
            Type::Empty
            | Type::IncompleteStruct { .. }
            | Type::IncompleteUnion { .. }
            | Type::FlexibleArray { .. } => false,
            tagged @ (Type::StructTag(_) | Type::UnionTag(_)) => tagged
                .type_name()
                .and_then(|name| self.symbol_table.lookup(name))
                .is_some_and(|def| {
                    !matches!(def.typ, Type::IncompleteStruct { .. } | Type::IncompleteUnion { .. })
                }),
            _ => true,
        }
    }

    /// The symbols of the statics among `items` that hold the state of Kani's checks: those with
    /// one of the `CHECKS_STATE_MARKERS`, by marker, never by name.
    pub fn checks_state_statics(&self, items: &[MonoItem]) -> HashSet<InternedString> {
        items
            .iter()
            .filter_map(|item| {
                let MonoItem::Static(def) = item else { return None };
                let marker = attributes::fn_marker(*def)?;
                CHECKS_STATE_MARKERS
                    .contains(&marker.as_str())
                    .then(|| Instance::from(*def).mangled_name().into())
            })
            .collect()
    }

    /// The symbols of the program's statics, local (`items`) or `extern` (those codegen made a
    /// symbol for, `static_instances`), that the program, not Kani, names with a prefix the
    /// verifier reserves (`__CPROVER`, through `#[no_mangle]`, `#[export_name]` or an `extern`
    /// block): the havoc of the statics leaves such a name out with the verifier's own symbols, as
    /// DFCC's havoc at the harness's start does, so the proof fails closed where the program has one
    /// (`codegen_havoc_statics_fn`). A static is Kani's own by where it is defined
    /// (`kani_defined`), never by its name; the verifier's own symbols are no Rust statics.
    pub fn reserved_name_statics(&self, items: &[MonoItem]) -> Vec<InternedString> {
        let local = items.iter().filter_map(|item| match item {
            MonoItem::Static(def) => Some(Instance::from(*def)),
            _ => None,
        });
        local
            .chain(self.static_instances.values().copied())
            .filter(|instance| {
                let internal = rustc_internal::internal(self.tcx, instance.def.def_id());
                instance.mangled_name().starts_with("__CPROVER")
                    && !attributes::kani_defined(self.tcx, internal)
            })
            .map(|instance| instance.mangled_name().into())
            .collect::<BTreeSet<InternedString>>()
            .into_iter()
            .collect()
    }

    /// The goto function `GLOBAL_OBJECT_FN`, declared without a body: the body comes once the
    /// whole harness is codegened (`codegen_global_object_fn`).
    fn declare_global_object_fn(&mut self, loc: Location) -> Expr {
        self.uses_global_object = true;
        let symbol = self.ensure(GLOBAL_OBJECT_FN, |gcx, name| {
            let ident = format!("{name}::obj");
            let param =
                GotoSymbol::variable(&ident, "obj", Type::size_t(), loc).with_is_parameter(true);
            gcx.symbol_table.insert(param);
            let typ = Type::code(
                vec![Type::size_t().as_parameter(Some(ident.into()), Some("obj".into()))],
                Type::c_bool(),
            );
            GotoSymbol::function(name, typ, None, name, loc)
        });
        Expr::symbol_expression(symbol.name, symbol.typ.clone()).with_location(loc)
    }

    /// The body of `GLOBAL_OBJECT_FN`, if the harness calls it: whether `obj` is the object of a
    /// symbol of static lifetime (a static, a thread-local, the allocation of a constant or a
    /// literal, a vtable) or of a function with a body. Codegen emits the symbol of every global
    /// that the program can reach, through its code or the initial data of other globals, so the
    /// answer covers every object that exists from the program's start that a place may access. A
    /// foreign function without a body is left out: no place accesses it, and goto-instrument
    /// rejects some of their symbol expressions. One test per symbol, in a flat sequence of
    /// statements.
    pub fn codegen_global_object_fn(&mut self) {
        if !self.uses_global_object {
            return;
        }
        let symbol = self.symbol_table.lookup(GLOBAL_OBJECT_FN).unwrap().clone();
        let loc = symbol.location;
        let obj = Expr::symbol_expression(format!("{GLOBAL_OBJECT_FN}::obj"), Type::size_t());
        let globals: Vec<(InternedString, Type)> = self
            .symbol_table
            .iter()
            .filter(|(_, sym)| {
                !sym.is_type
                    && !sym.is_macro
                    && !sym.is_parameter
                    && (sym.is_static_lifetime
                        || (sym.typ.is_code() && !matches!(sym.value, SymbolValues::None)))
                    && sym.name != symbol.name
            })
            .map(|(name, sym)| (*name, sym.typ.clone()))
            .collect();
        let mut stmts: Vec<Stmt> = globals
            .into_iter()
            .map(|(name, typ)| {
                // CBMC's linker needs a location on a symbol expression whose symbol the C
                // library may define too (`abort`, say).
                let object = Expr::pointer_object(
                    Expr::symbol_expression(name, typ)
                        .with_location(loc)
                        .address_of()
                        .cast_to(Type::void_pointer()),
                )
                .cast_to(Type::size_t());
                Stmt::if_then_else(
                    obj.clone().eq(object),
                    Stmt::ret(Some(Expr::c_true()), loc),
                    None,
                    loc,
                )
            })
            .collect();
        stmts.push(Stmt::ret(Some(Expr::c_false()), loc));
        self.symbol_table
            .update_fn_declaration_with_definition(GLOBAL_OBJECT_FN, Stmt::block(stmts, loc));
    }
}

/// Whether the caller is the instance of the function under contract verification whose
/// `modifies` clause the contract instrumentation enforces (see
/// `GotocCtx::enforced_contract_instance`). The contract pass inserts the call in the body of
/// every instance of that function, before Kani picks the enforced instance, so the result is
/// only known here.
struct IsEnforcedContractInstance;
impl GotocHook for IsEnforcedContractInstance {
    fn hook_applies(
        &self,
        _tcx: TyCtxt,
        _instance: Instance,
        _instance_name: &str,
        _kani_tool_attr: Option<&String>,
    ) -> bool {
        unreachable!("{UNEXPECTED_CALL}")
    }

    fn handle(
        &self,
        gcx: &mut GotocCtx,
        _instance: Instance,
        fargs: Vec<Expr>,
        assign_to: &Place,
        target: Option<BasicBlockIdx>,
        span: Span,
    ) -> Stmt {
        assert!(fargs.is_empty());
        let enforced = gcx.enforced_contract_instance == Some(gcx.current_fn().instance_stable());
        let target = target.unwrap();
        let loc = gcx.codegen_caller_span_stable(span);
        let ret_place = unwrap_or_return_codegen_unimplemented_stmt!(
            gcx,
            gcx.codegen_place_stable(assign_to, loc)
        );
        let ret_type = ret_place.goto_expr.typ().clone();
        Stmt::block(
            vec![
                ret_place.goto_expr.assign(Expr::bool_constant(enforced).cast_to(ret_type), loc),
                Stmt::goto(bb_label(target), loc),
            ],
            loc,
        )
    }
}

/// This is the hook for the `kani::float::float_to_int_in_range` intrinsic
/// TODO: This should be replaced by a Rust function instead so that it's
/// independent of the backend
struct FloatToIntInRange;
impl GotocHook for FloatToIntInRange {
    fn hook_applies(
        &self,
        _tcx: TyCtxt,
        _instance: Instance,
        _instance_name: &str,
        _kani_tool_attr: Option<&String>,
    ) -> bool {
        unreachable!("{UNEXPECTED_CALL}")
    }

    fn handle(
        &self,
        gcx: &mut GotocCtx,
        instance: Instance,
        mut fargs: Vec<Expr>,
        assign_to: &Place,
        target: Option<BasicBlockIdx>,
        span: Span,
    ) -> Stmt {
        assert_eq!(fargs.len(), 1);
        let float = fargs.remove(0);
        let target = target.unwrap();
        let loc = gcx.codegen_span_stable(span);

        let generic_args = instance.args().0;
        let RigidTy::Float(float_ty) = *generic_args[0].expect_ty().kind().rigid().unwrap() else {
            unreachable!()
        };
        let integral_ty = generic_args[1].expect_ty().kind().rigid().unwrap().clone();

        let is_in_range = utils::codegen_in_range_expr(
            &float,
            float_ty,
            integral_ty,
            gcx.symbol_table.machine_model(),
        )
        .cast_to(Type::CInteger(CIntType::Bool));

        let pe = unwrap_or_return_codegen_unimplemented_stmt!(
            gcx,
            gcx.codegen_place_stable(assign_to, loc)
        )
        .goto_expr;

        Stmt::block(vec![pe.assign(is_in_range, loc), Stmt::goto(bb_label(target), loc)], loc)
    }
}

/// Encodes __CPROVER_pointer_object(ptr)
struct PointerObject;
impl GotocHook for PointerObject {
    fn hook_applies(
        &self,
        _tcx: TyCtxt,
        _instance: Instance,
        _instance_name: &str,
        _kani_tool_attr: Option<&String>,
    ) -> bool {
        unreachable!("{UNEXPECTED_CALL}")
    }

    fn handle(
        &self,
        gcx: &mut GotocCtx,
        _instance: Instance,
        mut fargs: Vec<Expr>,
        assign_to: &Place,
        target: Option<BasicBlockIdx>,
        span: Span,
    ) -> Stmt {
        assert_eq!(fargs.len(), 1);
        let ptr = fargs.pop().unwrap().cast_to(Type::void_pointer());
        let target = target.unwrap();
        let loc = gcx.codegen_caller_span_stable(span);
        let ret_place = unwrap_or_return_codegen_unimplemented_stmt!(
            gcx,
            gcx.codegen_place_stable(assign_to, loc)
        );
        let ret_type = ret_place.goto_expr.typ().clone();

        Stmt::block(
            vec![
                ret_place.goto_expr.assign(Expr::pointer_object(ptr).cast_to(ret_type), loc),
                Stmt::goto(bb_label(target), loc),
            ],
            loc,
        )
    }
}

/// The fields of CBMC's shadow memory that the aliasing checks use for the tags of pointers stored
/// in memory, in the order of the field indices of `kani_core::kani_aliasing` (CBMC allows at most
/// 8 bits per byte). The last one is per object: it lives on the object's first word.
const ALIASING_SHADOW_FIELDS: [&str; 5] = [
    "kani_alias_tag",
    "kani_alias_tag_inv",
    "kani_alias_epoch_at",
    "kani_alias_epoch_at_inv",
    "kani_alias_epoch",
];
const ALIASING_SHADOW_OBJECT_FIELD: usize = 4;
/// The initial values of `ALIASING_SHADOW_FIELDS` for global (and heap) objects: the root tag
/// stored at epoch 0 (the tag plus one and its complement, the epoch and its complement, the
/// object's epoch; see `AliasingShadowDecl`).
const ALIASING_SHADOW_GLOBAL_INITS: [u8; 5] = [1, !1, 0, !0, 0];

/// A CBMC shadow-memory built-in, declared in the symbol table so that `goto-cc` finds it.
fn shadow_builtin(gcx: &mut GotocCtx, name: &str, ret: Type, loc: Location) -> Expr {
    let typ = Type::variadic_code_with_unnamed_parameters(vec![], ret);
    gcx.ensure(name, |_, _| {
        GotoSymbol::function(name, typ.clone(), None, name, loc).with_is_extern(true)
    });
    // CBMC's linker needs a location on symbol expressions whose symbol C code (`kani_lib.c`)
    // declares with another type.
    Expr::symbol_expression(name, typ).with_location(loc)
}

/// Declares the aliasing checks' shadow-memory fields, for every object
/// (`__CPROVER_field_decl_global` and `__CPROVER_field_decl_local`). A local's are 0: a word no
/// store wrote holds no tag. A global object's (and a heap object's: CBMC gives both the global
/// fields) hold the root tag as a store at epoch 0 records it (`watched_tag_record(0, 0)`): the
/// pointers in a global's initial value point to their targets with the targets' root tags, as
/// Miri places them (`adjust_alloc_root_pointer`), and no instrumented store wrote them. The
/// instrumentation forgets the tags of a new heap object where it is allocated, a write without
/// a tag (a C function, a loop contract's havoc) forgets them, and a load accepts a tag only at
/// the epoch it was stored at, so the root tag is only found where a global's initial pointer
/// still is.
struct AliasingShadowDecl;
impl GotocHook for AliasingShadowDecl {
    fn hook_applies(
        &self,
        _tcx: TyCtxt,
        _instance: Instance,
        _instance_name: &str,
        _kani_tool_attr: Option<&String>,
    ) -> bool {
        unreachable!("{UNEXPECTED_CALL}")
    }

    fn handle(
        &self,
        gcx: &mut GotocCtx,
        _instance: Instance,
        fargs: Vec<Expr>,
        _assign_to: &Place,
        target: Option<BasicBlockIdx>,
        span: Span,
    ) -> Stmt {
        assert!(fargs.is_empty());
        let loc = gcx.codegen_caller_span_stable(span);
        // CBMC reads the declarations from the program, without executing them; executing a
        // call to a function without a body fails an unwinding assertion. They go on a branch
        // that no execution reaches.
        let mut stmts = vec![Stmt::assume(Expr::bool_false(), loc)];
        for (scope, inits) in [
            ("__CPROVER_field_decl_global", ALIASING_SHADOW_GLOBAL_INITS),
            ("__CPROVER_field_decl_local", [0; 5]),
        ] {
            for (name, init) in ALIASING_SHADOW_FIELDS.into_iter().zip(inits) {
                let decl = shadow_builtin(gcx, scope, Type::empty(), loc);
                let args = vec![
                    Expr::string_constant(name),
                    Expr::int_constant(init, Type::unsigned_int(8)),
                ];
                stmts.push(Stmt::function_call(None, decl, args, loc));
            }
        }
        let decls = Stmt::if_then_else(Type::bool().nondet(), Stmt::block(stmts, loc), None, loc);
        Stmt::block(vec![decls, Stmt::goto(bb_label(target.unwrap()), loc)], loc)
    }
}

/// `__CPROVER_set_field(ptr, field, value)` or `__CPROVER_get_field(ptr, field)` on one of the
/// aliasing checks' shadow-memory fields, given by a constant index, for the word `ptr` points
/// to (the first word of its object for the per-object field), if that word is inside the
/// object. CBMC sets every byte of the word, or reads the maximum over them.
///
/// CBMC only finds the shadow memory of an object through a pointer whose type it considers
/// compatible with the object's: a pointer to a pointer to a non-pointer does not reach a heap
/// object (a byte array), and a pointer to a non-pointer does not reach an object of pointer
/// type; where it finds none, it uses the shadow memory of another object the pointer may point
/// to. `ptr` is a pointer to a pointer to a pointer, which reaches every object.
struct AliasingShadowField {
    is_set: bool,
}
impl GotocHook for AliasingShadowField {
    fn hook_applies(
        &self,
        _tcx: TyCtxt,
        _instance: Instance,
        _instance_name: &str,
        _kani_tool_attr: Option<&String>,
    ) -> bool {
        unreachable!("{UNEXPECTED_CALL}")
    }

    fn handle(
        &self,
        gcx: &mut GotocCtx,
        _instance: Instance,
        mut fargs: Vec<Expr>,
        assign_to: &Place,
        target: Option<BasicBlockIdx>,
        span: Span,
    ) -> Stmt {
        let loc = gcx.codegen_caller_span_stable(span);
        let field_type = Type::unsigned_int(8);
        let value = if self.is_set { fargs.pop() } else { None };
        assert_eq!(fargs.len(), 2);
        let field: usize = fargs
            .pop()
            .unwrap()
            .int_constant_value()
            .and_then(|value| value.try_into().ok())
            .expect("the shadow-memory field of the aliasing checks must be a constant");
        let name = Expr::string_constant(ALIASING_SHADOW_FIELDS[field]);
        let ptr = fargs.pop().unwrap();
        let word_type = ptr.typ().clone();
        let byte_ptr = ptr.clone().cast_to(Type::unsigned_int(8).to_pointer());
        let word_size = Expr::int_constant(8, Type::size_t());
        let mut targets = vec![];
        if field == ALIASING_SHADOW_OBJECT_FIELD {
            let offset = byte_ptr.clone().pointer_offset().cast_to(Type::ssize_t());
            let base = byte_ptr.clone().sub(offset).cast_to(word_type);
            let holds_word = byte_ptr.object_size().ge(word_size);
            targets.push((base, holds_word));
        } else {
            let offset = byte_ptr.clone().pointer_offset().cast_to(Type::size_t());
            let inside = offset.plus(word_size).le(byte_ptr.object_size());
            targets.push((ptr, inside));
        }
        let mut stmts = vec![];
        if let Some(value) = value {
            let set = shadow_builtin(gcx, "__CPROVER_set_field", Type::empty(), loc);
            for (view, guard) in targets {
                let args = vec![view, name.clone(), value.clone().cast_to(field_type.clone())];
                let call = Stmt::function_call(None, set.clone(), args, loc);
                stmts.push(Stmt::if_then_else(guard, call, None, loc));
            }
        } else {
            assert!(targets.len() <= 1);
            let ret_place = unwrap_or_return_codegen_unimplemented_stmt!(
                gcx,
                gcx.codegen_place_stable(assign_to, loc)
            );
            let ret_type = ret_place.goto_expr.typ().clone();
            // Read the field with its own type, although CBMC's C front end gives
            // `__CPROVER_get_field` the return type `int` (`kani_lib.c` may call it too; the linker
            // accepts the two declarations, which have no body). When the pointer may be null or
            // invalid, symbolic execution merges the object's value, of the field's type, with the
            // field's default value, converted to the type of the call's result; CBMC 6.11.0 aborts
            // if the two types differ.
            let get = shadow_builtin(gcx, "__CPROVER_get_field", field_type.clone(), loc);
            let (value, decl) = gcx.decl_temp_variable(
                field_type.clone(),
                Some(Expr::int_constant(0, field_type)),
                loc,
            );
            stmts.push(decl);
            if let Some((view, guard)) = targets.pop() {
                let call =
                    Stmt::function_call(Some(value.clone()), get, vec![view, name.clone()], loc);
                stmts.push(Stmt::if_then_else(guard, call, None, loc));
            }
            stmts.push(ret_place.goto_expr.assign(value.cast_to(ret_type), loc));
        }
        stmts.push(Stmt::goto(bb_label(target.unwrap()), loc));
        Stmt::block(stmts, loc)
    }
}

/// `aliasing_dyn_cells(enabled, ptr, index)`: whether byte `index` of the value that the trait object
/// `ptr` points to is inside an `UnsafeCell`, from the function that the vtables Kani builds
/// with `-Z aliasing-checks` hold (`VTABLE_ALIASING_CELLS_FIELD`): 1 if it is, 0 if it is not, 2
/// if the checks cannot tell. The two fields are the last of every such vtable, after the magic
/// number `VTABLE_ALIASING_CELLS_MAGIC`, and are read from the end of the object the vtable
/// pointer points to: after an upcast to the first supertrait, the pointer still points to the
/// subtrait's vtable (a vtable starts with its first supertrait's), whose type the pointer's does
/// not name. A vtable that Kani did not build as such a struct (one in a constant's memory, which
/// has rustc's layout and no such fields), or a pointer that is no vtable's start, answers 2: the
/// function is called only where the pointer points to the start of an object whose last two
/// words are the magic number and a function.
struct AliasingDynCells;
impl GotocHook for AliasingDynCells {
    fn hook_applies(
        &self,
        _tcx: TyCtxt,
        _instance: Instance,
        _instance_name: &str,
        _kani_tool_attr: Option<&String>,
    ) -> bool {
        unreachable!("{UNEXPECTED_CALL}")
    }

    fn handle(
        &self,
        gcx: &mut GotocCtx,
        _instance: Instance,
        mut fargs: Vec<Expr>,
        assign_to: &Place,
        target: Option<BasicBlockIdx>,
        span: Span,
    ) -> Stmt {
        assert_eq!(fargs.len(), 3);
        let loc = gcx.codegen_caller_span_stable(span);
        let index = fargs.pop().unwrap().cast_to(Type::size_t());
        let ptr = fargs.pop().unwrap();
        let enabled = fargs.pop().unwrap().cast_to(Type::bool());
        let ret_place = unwrap_or_return_codegen_unimplemented_stmt!(
            gcx,
            gcx.codegen_place_stable(assign_to, loc)
        );
        let ret_type = ret_place.goto_expr.typ().clone();
        let unknown = Expr::int_constant(2, ret_type.clone());
        let mut stmts = vec![];
        if ptr.typ().is_rust_trait_fat_ptr(&gcx.symbol_table) {
            let word = Type::unsigned_int(64);
            let word_bytes = word.sizeof(&gcx.symbol_table);
            let size_t = |value: u64| Expr::int_constant(value, Type::size_t());
            let bytes =
                ptr.member("vtable", &gcx.symbol_table).cast_to(Type::unsigned_int(8).to_pointer());
            let size = bytes.clone().object_size();
            let magic = bytes
                .clone()
                .plus(size.clone().sub(size_t(2 * word_bytes)))
                .cast_to(word.clone().to_pointer())
                .dereference()
                .eq(Expr::int_constant(VTABLE_ALIASING_CELLS_MAGIC, word));
            // `and` evaluates its operands in order: the magic number is read only from a
            // readable object that holds the three common entries and the two words, and only
            // for a pointer in its enum's active variant.
            let is_vtable = enabled
                .and(bytes.clone().r_ok(size.clone()))
                .and(bytes.clone().pointer_offset().eq(Expr::int_constant(0, Type::ssize_t())))
                .and(size.clone().ge(size_t(5 * word_bytes)))
                .and(magic);
            let cells_fn = gcx.aliasing_cells_fn_type();
            let cells = bytes
                .plus(size.sub(size_t(word_bytes)))
                .cast_to(cells_fn.to_pointer().to_pointer())
                .dereference();
            let query = gcx.aliasing_cells_query(index);
            let call = cells.dereference().call(vec![query]).cast_to(ret_type);
            stmts.push(Stmt::if_then_else(
                is_vtable,
                ret_place.goto_expr.clone().assign(call, loc),
                Some(ret_place.goto_expr.assign(unknown, loc)),
                loc,
            ));
        } else {
            stmts.push(ret_place.goto_expr.assign(unknown, loc));
        }
        stmts.push(Stmt::goto(bb_label(target.unwrap()), loc));
        Stmt::block(stmts, loc)
    }
}

/// Encodes __CPROVER_pointer_offset(ptr)
struct PointerOffset;
impl GotocHook for PointerOffset {
    fn hook_applies(
        &self,
        _tcx: TyCtxt,
        _instance: Instance,
        _instance_name: &str,
        _kani_tool_attr: Option<&String>,
    ) -> bool {
        unreachable!("{UNEXPECTED_CALL}")
    }

    fn handle(
        &self,
        gcx: &mut GotocCtx,
        _instance: Instance,
        mut fargs: Vec<Expr>,
        assign_to: &Place,
        target: Option<BasicBlockIdx>,
        span: Span,
    ) -> Stmt {
        assert_eq!(fargs.len(), 1);
        let ptr = fargs.pop().unwrap().cast_to(Type::void_pointer());
        let target = target.unwrap();
        let loc = gcx.codegen_caller_span_stable(span);
        let ret_place = unwrap_or_return_codegen_unimplemented_stmt!(
            gcx,
            gcx.codegen_place_stable(assign_to, loc)
        );
        let ret_type = ret_place.goto_expr.typ().clone();

        Stmt::block(
            vec![
                ret_place.goto_expr.assign(Expr::pointer_offset(ptr).cast_to(ret_type), loc),
                Stmt::goto(bb_label(target), loc),
            ],
            loc,
        )
    }
}

struct RustAlloc;
// Removing this hook causes regression failures.
// https://github.com/model-checking/kani/issues/1170
impl GotocHook for RustAlloc {
    fn hook_applies(
        &self,
        _tcx: TyCtxt,
        _instance: Instance,
        instance_name: &str,
        _kani_tool_attr: Option<&String>,
    ) -> bool {
        instance_name == "alloc::alloc::exchange_malloc"
    }

    fn handle(
        &self,
        gcx: &mut GotocCtx,
        instance: Instance,
        mut fargs: Vec<Expr>,
        assign_to: &Place,
        target: Option<BasicBlockIdx>,
        span: Span,
    ) -> Stmt {
        debug!(?instance, "Replace allocation");
        let loc = gcx.codegen_span_stable(span);
        let target = target.unwrap();
        let size = fargs.remove(0);
        Stmt::block(
            vec![
                unwrap_or_return_codegen_unimplemented_stmt!(
                    gcx,
                    gcx.codegen_place_stable(assign_to, loc)
                )
                .goto_expr
                .assign(
                    BuiltinFn::Malloc
                        .call(vec![size], loc)
                        .cast_to(Type::unsigned_int(8).to_pointer()),
                    loc,
                ),
                Stmt::goto(bb_label(target), loc),
            ],
            loc,
        )
    }
}

/// This hook intercepts calls to `memcmp` and skips CBMC's pointer checks if the number of bytes to be compared is zero.
/// See issue <https://github.com/model-checking/kani/issues/1489>
///
/// This compiles `memcmp(first, second, count)` to:
/// ```c
/// count_var = count;
/// first_var = first;
/// second_var = second;
/// count_var == 0 && first_var != NULL && second_var != NULL ? 0 : memcmp(first_var, second_var, count_var)
/// ```
pub struct MemCmp;

impl GotocHook for MemCmp {
    fn hook_applies(
        &self,
        _tcx: TyCtxt,
        _instance: Instance,
        instance_name: &str,
        _kani_tool_attr: Option<&String>,
    ) -> bool {
        instance_name == "core::slice::cmp::memcmp" || instance_name == "std::slice::cmp::memcmp"
    }

    fn handle(
        &self,
        gcx: &mut GotocCtx,
        instance: Instance,
        mut fargs: Vec<Expr>,
        assign_to: &Place,
        target: Option<BasicBlockIdx>,
        span: Span,
    ) -> Stmt {
        let loc = gcx.codegen_span_stable(span);
        let target = target.unwrap();
        let first = fargs.remove(0);
        let second = fargs.remove(0);
        let count = fargs.remove(0);
        let (count_var, count_decl) = gcx.decl_temp_variable(count.typ().clone(), Some(count), loc);
        let (first_var, first_decl) = gcx.decl_temp_variable(first.typ().clone(), Some(first), loc);
        let (second_var, second_decl) =
            gcx.decl_temp_variable(second.typ().clone(), Some(second), loc);
        let is_count_zero = count_var.clone().is_zero();
        // We have to ensure that the pointers are valid even if we're comparing zero bytes.
        // According to Rust's current definition (see https://github.com/model-checking/kani/issues/1489),
        // this means they have to be non-null and aligned.
        // But alignment is automatically satisfied because `memcmp` takes `*const u8` pointers.
        let is_first_ok = first_var.clone().is_nonnull();
        let is_second_ok = second_var.clone().is_nonnull();
        let should_skip_pointer_checks = is_count_zero.and(is_first_ok).and(is_second_ok);
        let place_expr = unwrap_or_return_codegen_unimplemented_stmt!(
            gcx,
            gcx.codegen_place_stable(assign_to, loc)
        )
        .goto_expr;
        let rhs = should_skip_pointer_checks.ternary(
            Expr::int_constant(0, place_expr.typ().clone()), // zero bytes are always equal (as long as pointers are nonnull and aligned)
            gcx.codegen_func_expr(instance, loc).call(vec![first_var, second_var, count_var]),
        );
        let code = place_expr.assign(rhs, loc).with_location(loc);
        Stmt::block(
            vec![count_decl, first_decl, second_decl, code, Stmt::goto(bb_label(target), loc)],
            loc,
        )
    }
}

/// A builtin that is essentially a C-style dereference operation, creating an
/// unsafe shallow copy. Importantly either this copy or the original needs to
/// be `mem::forget`en or a double-free will occur.
///
/// Takes in a `&T` reference and returns a `T` (like clone would but without
/// cloning). Breaks ownership rules and is only used in the context of function
/// contracts where we can structurally guarantee the use is safe.
struct UntrackedDeref;

impl GotocHook for UntrackedDeref {
    fn hook_applies(
        &self,
        _tcx: TyCtxt,
        _instance: Instance,
        _instance_name: &str,
        _kani_tool_attr: Option<&String>,
    ) -> bool {
        unreachable!("{UNEXPECTED_CALL}")
    }

    fn handle(
        &self,
        gcx: &mut GotocCtx,
        _instance: Instance,
        mut fargs: Vec<Expr>,
        assign_to: &Place,
        _target: Option<BasicBlockIdx>,
        span: Span,
    ) -> Stmt {
        assert_eq!(
            fargs.len(),
            1,
            "Invariant broken. `untracked_deref` should only be given one argument. \
            This function should only be called from code generated by kani macros, \
            as such this is likely a code-generation error."
        );
        let loc = gcx.codegen_span_stable(span);
        Stmt::block(
            vec![Stmt::assign(
                unwrap_or_return_codegen_unimplemented_stmt!(
                    gcx,
                    gcx.codegen_place_stable(assign_to, loc)
                )
                .goto_expr,
                fargs.pop().unwrap().dereference(),
                loc,
            )],
            loc,
        )
    }
}

struct InitContracts;

/// CBMC contracts currently has a limitation where `free` has to be in scope.
/// However, if there is no dynamic allocation in the harness, slicing removes `free` from the
/// scope.
///
/// Thus, this function will basically translate into:
/// ```c
/// // This is a no-op.
/// free(NULL);
/// ```
impl GotocHook for InitContracts {
    fn hook_applies(
        &self,
        _tcx: TyCtxt,
        _instance: Instance,
        _instance_name: &str,
        _kani_tool_attr: Option<&String>,
    ) -> bool {
        unreachable!("{UNEXPECTED_CALL}")
    }

    fn handle(
        &self,
        gcx: &mut GotocCtx,
        _instance: Instance,
        fargs: Vec<Expr>,
        _assign_to: &Place,
        target: Option<BasicBlockIdx>,
        span: Span,
    ) -> Stmt {
        assert_eq!(fargs.len(), 0,);
        let loc = gcx.codegen_span_stable(span);
        Stmt::block(
            vec![
                BuiltinFn::Free
                    .call(vec![Expr::pointer_constant(0, Type::void_pointer())], loc)
                    .as_stmt(loc),
                Stmt::goto(bb_label(target.unwrap()), loc),
            ],
            loc,
        )
    }
}

/// A loop contract register function call is assumed to be
/// 1. of form `kani_register_loop_contract(inv)` where `inv`
///    is the closure wrapping loop invariants
/// 2. is the last statement in some loop, so that its `target`` is
///    the head of the loop
///
/// Such call will be translate to
/// ```c
/// goto target
/// ```
/// with loop invariants (call to the register function) annotated as
/// a named sub of the `goto`.
pub struct LoopInvariantRegister;

impl GotocHook for LoopInvariantRegister {
    fn hook_applies(
        &self,
        _tcx: TyCtxt,
        _instance: Instance,
        _instance_name: &str,
        kani_tool_attr: Option<&String>,
    ) -> bool {
        kani_tool_attr.is_some_and(|marker| marker == "kani_register_loop_contract")
    }

    fn handle(
        &self,
        gcx: &mut GotocCtx,
        instance: Instance,
        fargs: Vec<Expr>,
        assign_to: &Place,
        target: Option<BasicBlockIdx>,
        span: Span,
    ) -> Stmt {
        let loc = gcx.codegen_span_stable(span);
        // With the aliasing checks, the invariant calls the copy of the register function that
        // calls copies of the invariant's closure and of the functions it calls (see
        // `declare_invariant_copies`).
        let func_exp = gcx
            .invariant_copy_expr(instance, loc)
            .unwrap_or_else(|| gcx.codegen_func_expr(instance, loc));

        gcx.has_loop_contracts = true;

        if gcx.queries.args().unstable_features.iter().any(|arg| arg == "loop-contracts") {
            // When loop-contracts is enabled, codegen
            // free(0)
            // goto target --- with loop contracts annotated.

            let mut stmt = Stmt::goto(bb_label(target.unwrap()), loc)
                .with_loop_contracts(func_exp.call(fargs).cast_to(Type::CInteger(CIntType::Bool)));
            let current_fn = gcx.current_fn().instance_stable();
            if let Some(mut assigns) = gcx.loop_modifies.remove(&(current_fn, instance)) {
                // The user wrote a loop modifies clause, possibly without any target. Add the
                // locals that the loop contract transformation makes live across iterations of
                // this loop, which the user cannot name (without a user clause, CBMC infers the
                // clause instead).
                let generated =
                    gcx.transformer.generated_loop_modifies(current_fn, instance).to_vec();
                assigns.extend(generated.into_iter().map(|local| gcx.codegen_local(local, loc)));
                if assigns.is_empty() {
                    // The clause has no target (e.g. `#[kani::loop_modifies()]`, or only targets
                    // of zero size). CBMC infers the write set of a loop whose assigns clause has
                    // no target, so use an object that no code writes as the only target instead.
                    let nothing = gcx.ensure_global_var(
                        "__kani_loop_assigns_nothing",
                        false,
                        Type::unsigned_int(8),
                        loc,
                    );
                    assigns.push(nothing.to_expr());
                }
                stmt = stmt.with_loop_modifies(assigns);
            }
            // The decreases clause of this loop, if any, was attached to the head of the loop,
            // which is the target of this latch (see `codegen_block`).
            if let Some(decreases) =
                gcx.current_fn_mut().loop_decreases_mut().by_head.remove(&target.unwrap())
            {
                stmt = stmt.with_loop_decreases(decreases.measure);
            }

            // Add `free(0)` to make sure the body of `free` won't be dropped to
            // satisfy the requirement of DFCC.
            Stmt::block(
                vec![
                    BuiltinFn::Free
                        .call(vec![Expr::pointer_constant(0, Type::void_pointer())], loc)
                        .as_stmt(loc),
                    stmt,
                ],
                loc,
            )
        } else {
            // When loop-contracts is not enabled, codegen
            // assign_to = true
            // goto target
            // Discard any decreases clause since it won't be checked without
            // the loop-contracts flag.
            gcx.current_fn_mut().loop_decreases_mut().pending = None;
            Stmt::block(
                vec![
                    unwrap_or_return_codegen_unimplemented_stmt!(
                        gcx,
                        gcx.codegen_place_stable(assign_to, loc)
                    )
                    .goto_expr
                    .assign(Expr::c_true(), loc),
                    Stmt::goto(bb_label(target.unwrap()), loc).with_loop_contracts(
                        func_exp.call(fargs).cast_to(Type::CInteger(CIntType::Bool)),
                    ),
                ],
                loc,
            )
        }
    }
}

/// Lower `kani::slice_validity_assume::<T>(ptr, len)` (KaniHook::SliceValidityAssume) to a
/// quantified assumption constraining every element's raw bits to `T`'s layout niche:
/// `assume(forall i. i < len ==> lo <= *(uN*)ptr + i <= hi)` (wrapping ranges use `||`).
/// A no-op for element types without a niche (every bit pattern valid).
///
/// This is lowered directly to pure goto expressions rather than through `kani::forall!`:
/// the closure-based quantifier lowering cannot substitute bodies containing checked
/// arithmetic or bounds checks (it falls back to an unconstrained predicate), whereas the
/// expressions built here are side-effect-free by construction.
struct SliceValidityAssume;
impl GotocHook for SliceValidityAssume {
    fn hook_applies(
        &self,
        _tcx: TyCtxt,
        _instance: Instance,
        _instance_name: &str,
        _kani_tool_attr: Option<&String>,
    ) -> bool {
        unreachable!("{UNEXPECTED_CALL}")
    }

    fn handle(
        &self,
        gcx: &mut GotocCtx,
        instance: Instance,
        mut fargs: Vec<Expr>,
        _assign_to: &Place,
        target: Option<BasicBlockIdx>,
        span: Span,
    ) -> Stmt {
        assert_eq!(fargs.len(), 2);
        let loc = gcx.codegen_span_stable(span);
        let target = target.unwrap();
        let goto_target = Stmt::goto(bb_label(target), loc);

        let elem_ty = instance.args().0[0].expect_ty().to_owned();
        let Some(niche) = crate::kani_middle::scalar_niche(gcx.tcx, elem_ty) else {
            // Every bit pattern is valid: nothing to assume.
            return goto_target;
        };
        let len = fargs.remove(1);
        let ptr = fargs.remove(0);

        // Fresh quantified variable of the same type as `len`.
        let base_name = "kani_slice_validity_var".to_string();
        let mut counter = 0;
        let mut unique_name = format!("{base_name}_{counter}");
        while gcx.symbol_table.lookup(&unique_name).is_some() {
            counter += 1;
            unique_name = format!("{base_name}_{counter}");
        }
        let qvar = {
            let sym =
                GotoSymbol::variable(unique_name.clone(), unique_name, len.typ().clone(), loc);
            gcx.symbol_table.insert(sym.clone());
            sym.to_expr()
        };

        // CBMC's quantifier handling binds byte-granularity dereferences reliably, but not
        // wider ones (byte_extract at a symbolic index under a forall does not propagate),
        // so the validity predicate is expressed over bytes:
        // - 8-bit niches (bool, u8-based ranged types): direct range check on the byte;
        // - NonZero-style niches (excluded zero, full top): OR over "some byte nonzero".
        // Wider general ranges are not byte-decomposable this simply; the element classifier
        // (kani_middle::slice_elem_unbounded_ok) never routes such types to this hook.
        let byte_ty = Type::unsigned_int(8u64);
        let byte_ptr = ptr.clone().cast_to(byte_ty.clone().to_pointer());
        let valid = if niche.bits == 8 {
            let elem = byte_ptr.plus(qvar.clone()).dereference();
            let lo = Expr::int_constant(niche.start, byte_ty.clone());
            let hi = Expr::int_constant(niche.end, byte_ty.clone());
            if niche.start <= niche.end {
                lo.le(elem.clone()).and(elem.le(hi))
            } else {
                lo.le(elem.clone()).or(elem.le(hi))
            }
        } else {
            unreachable!(
                "slice_validity_assume: element type with non-byte-decomposable niche                  should have been rejected by the classifier"
            )
        };
        let domain = qvar.clone().lt(len).implies(valid);
        let quantified = Expr::forall_expr(Type::Bool, qvar, domain);

        Stmt::block(vec![gcx.codegen_assume(quantified, loc), goto_target], loc)
    }
}

struct Forall;
struct Exists;

#[derive(Debug, Clone, Copy)]
enum QuantifierKind {
    ForAll,
    Exists,
}

impl GotocHook for Forall {
    fn hook_applies(
        &self,
        _tcx: TyCtxt,
        _instance: Instance,
        _instance_name: &str,
        _kani_tool_attr: Option<&String>,
    ) -> bool {
        unreachable!("{UNEXPECTED_CALL}")
    }

    fn handle(
        &self,
        gcx: &mut GotocCtx,
        instance: Instance,
        fargs: Vec<Expr>,
        assign_to: &Place,
        target: Option<BasicBlockIdx>,
        span: Span,
    ) -> Stmt {
        handle_quantifier(gcx, instance, fargs, assign_to, target, span, QuantifierKind::ForAll)
    }
}

impl GotocHook for Exists {
    fn hook_applies(
        &self,
        _tcx: TyCtxt,
        _instance: Instance,
        _instance_name: &str,
        _kani_tool_attr: Option<&String>,
    ) -> bool {
        unreachable!("{UNEXPECTED_CALL}")
    }

    fn handle(
        &self,
        gcx: &mut GotocCtx,
        instance: Instance,
        fargs: Vec<Expr>,
        assign_to: &Place,
        target: Option<BasicBlockIdx>,
        span: Span,
    ) -> Stmt {
        handle_quantifier(gcx, instance, fargs, assign_to, target, span, QuantifierKind::Exists)
    }
}

/// Whether `instance` is a function that registers a loop contract, whose calls
/// `LoopInvariantRegister` replaces by the loop's contract.
pub(crate) fn is_loop_contract_register(instance: &Instance) -> bool {
    attributes::fn_marker(instance.def).as_deref() == Some("kani_register_loop_contract")
}

/// Whether `instance` is `kani_forall` or `kani_exists`, whose calls the quantifier hooks replace.
pub(crate) fn is_quantifier_hook(instance: &Instance) -> bool {
    matches!(attributes::fn_marker(instance.def).as_deref(), Some("ForallHook" | "ExistsHook"))
}

fn handle_quantifier(
    gcx: &mut GotocCtx,
    instance: Instance,
    fargs: Vec<Expr>,
    assign_to: &Place,
    target: Option<BasicBlockIdx>,
    span: Span,
    quantifier_kind: QuantifierKind,
) -> Stmt {
    let loc = gcx.codegen_span_stable(span);
    // The predicate becomes part of a pure expression, which needs its body: `kani::forall!` and
    // `kani::exists!` always pass a closure. A function pointer could be anything at runtime.
    if find_closure_instance(&instance).is_none() {
        let predicate_ty = instance.args().0.last().and_then(|arg| arg.ty().copied());
        return gcx.codegen_unimplemented_stmt(
            &format!(
                "a quantifier whose predicate is not a closure (found `{}`)",
                predicate_ty.map_or_else(|| "?".to_string(), |ty| ty.to_string())
            ),
            loc,
            "https://github.com/model-checking/kani/issues/new/choose",
        );
    }
    let target = target.unwrap();
    let lower_bound = &fargs[0];
    let upper_bound = &fargs[1];

    // Warn when quantifier range is large or unbounded, since SAT solvers
    // (the default backend) expand quantifiers into conjunctions/disjunctions
    // over every value in the range. For unbounded quantifiers over usize,
    // this means 2^64 terms, which will exhaust memory or diverge silently.
    warn_large_quantifier_range(gcx, lower_bound, upper_bound, span, &quantifier_kind);

    // Create a fresh quantified variable.
    let base_name = "kani_quantified_var".to_string();
    let mut counter = 0;
    let mut unique_name = format!("{base_name}_{counter}");
    while gcx.symbol_table.lookup(&unique_name).is_some() {
        counter += 1;
        unique_name = format!("{base_name}_{counter}");
    }
    let new_variable_expr = {
        let new_symbol =
            GotoSymbol::variable(unique_name.clone(), unique_name, lower_bound.typ().clone(), loc);
        gcx.quantifier_spans
            .insert(new_symbol.name, rustc_internal::internal(gcx.tcx, span).source_callsite());
        gcx.symbol_table.insert(new_symbol.clone());
        new_symbol.to_expr()
    };

    // Build the predicate as a pure expression by substituting the closure
    // parameter with the quantified variable. This avoids generating function
    // calls inside the quantifier body, which CBMC rejects as side effects.
    // Falls back to a closure function call (resolved by the handle_quantifiers
    // post-pass) when the predicate contains StatementExpression nodes that
    // substitute_symbol cannot recurse into.
    let predicate_expr =
        match build_quantifier_predicate(gcx, &instance, &fargs[2], &new_variable_expr, span) {
            Some(expr) => expr,
            None => {
                // CBMC #9189 can misinterpret existential statement-expression predicates.
                if !gcx.queries.args().ub_check.is_empty()
                    && matches!(quantifier_kind, QuantifierKind::Exists)
                {
                    let message = quantifier_exists_fallback_error(&gcx.queries.args().ub_check);
                    utils::span_err(gcx.tcx, span, message);
                    gcx.tcx.dcx().abort_if_errors();
                    unreachable!("rustc should have aborted after the quantifier fallback error");
                }
                // Fallback: emit a closure function call for the post-pass to inline.
                let closure_call_expr = find_closure_call_expr(&instance, gcx, loc)
                    .unwrap_or_else(|| unreachable!("Failed to find closure call expression"));
                let predicate = if fargs[2].is_symbol() {
                    Expr::address_of(fargs[2].clone())
                } else {
                    let predicate_ty = fargs[2].typ().clone().to_pointer();
                    Expr::nondet(predicate_ty)
                };
                closure_call_expr.call(vec![predicate, new_variable_expr.clone()])
            }
        };

    let lower_bound_comparison = lower_bound.clone().le(new_variable_expr.clone());
    let upper_bound_comparison = new_variable_expr.clone().lt(upper_bound.clone());
    let range = lower_bound_comparison.and(upper_bound_comparison);
    let definedness = codegen_quantifier_definedness(gcx, &instance, &fargs, loc);

    let quantifier_expr = match quantifier_kind {
        QuantifierKind::ForAll => {
            let domain = range.implies(predicate_expr);
            Expr::forall_expr(Type::Bool, new_variable_expr, domain)
        }
        QuantifierKind::Exists => {
            let domain = range.and(predicate_expr);
            Expr::exists_expr(Type::Bool, new_variable_expr, domain)
        }
    };

    let assign =
        unwrap_or_return_codegen_unimplemented_stmt!(gcx, gcx.codegen_place_stable(assign_to, loc))
            .goto_expr
            .assign(quantifier_expr.cast_to(Type::CInteger(CIntType::Bool)), loc);
    Stmt::block(
        definedness.into_iter().chain([assign, Stmt::goto(bb_label(target), loc)]).collect(),
        loc,
    )
}

/// In code that may run in a clause evaluation, a call of the predicate of a quantifier on a
/// nondeterministic value of its range, before the quantified expression.
///
/// The code that a clause runs must be defined and must not assume a condition that may not
/// hold, which codegen checks in that code (see `codegen_panic_in_clause_code`). The quantified
/// expression keeps the value of the predicate, but not the checks of its code, such as a
/// division by zero, a failed `assert!` or a `kani::assume`. The call runs that code with its
/// checks, so a clause fails if they fail for some value of the range. The call changes no memory
/// of the program: `ClauseEffectPass` rejects an effect in the code of a quantifier predicate.
/// Without checks in the predicate (no assertion, assumption or call), there is nothing to keep.
fn codegen_quantifier_definedness(
    gcx: &mut GotocCtx,
    instance: &Instance,
    fargs: &[Expr],
    loc: Location,
) -> Option<Stmt> {
    gcx.clause_depth_in_clause_code()?;
    let closure = find_closure_instance(instance)?;
    let body = match &gcx.symbol_table.lookup(closure.mangled_name())?.value {
        SymbolValues::Stmt(stmt) => stmt.clone(),
        _ => return None,
    };
    if !scan_quantifier_statement(&body, QuantifierScan::MayDiscard) {
        return None;
    }
    let (lower_bound, upper_bound, predicate) = (&fargs[0], &fargs[1], &fargs[2]);
    let typ = lower_bound.typ().clone();
    let (value, value_decl) = gcx.decl_temp_variable(typ.clone(), Some(Expr::nondet(typ)), loc);
    let mut stmts = vec![value_decl];
    let env = if predicate.is_symbol() {
        predicate.clone().address_of()
    } else {
        let (env, env_decl) =
            gcx.decl_temp_variable(predicate.typ().clone(), Some(predicate.clone()), loc);
        stmts.push(env_decl);
        env.address_of()
    };
    let call = gcx.codegen_func_expr(closure, loc).call(vec![env, value.clone()]).as_stmt(loc);
    let in_range = lower_bound.clone().le(value.clone()).and(value.lt(upper_bound.clone()));
    stmts.push(in_range.if_then_else(call, None, loc));
    Some(Stmt::block(stmts, loc))
}

/// Build a pure expression for the quantifier predicate by looking up the
/// closure's codegen'd body and substituting its parameter with the quantified
/// variable. This produces a side-effect-free expression that CBMC can handle
/// directly, including in nested quantifier contexts.
///
/// Returns `None` if the substituted expression still contains side effects
/// (e.g., `StatementExpression` from checked arithmetic or function calls),
/// signaling the caller to fall back to the closure function call approach.
fn build_quantifier_predicate(
    gcx: &mut GotocCtx,
    instance: &Instance,
    closure_arg: &Expr,
    quantified_var: &Expr,
    span: Span,
) -> Option<Expr> {
    // Find the closure instance from the generic args.
    let closure_instance = find_closure_instance(instance)
        .unwrap_or_else(|| unreachable!("Failed to find closure instance for quantifier"));

    // Look up the closure's codegen'd function body in the symbol table. With the aliasing checks,
    // the predicate uses a copy of the closure without the instrumentation of the program's
    // executions, which the program does not run (see `codegen_quantifier_copy`).
    let closure_name = gcx
        .codegen_quantifier_copy(closure_instance)
        .unwrap_or_else(|| closure_instance.mangled_name());
    let closure_body = gcx
        .symbol_table
        .lookup(&closure_name)
        .and_then(|sym| match &sym.value {
            SymbolValues::Stmt(stmt) => Some(stmt.clone()),
            _ => None,
        })
        .or_else(|| {
            // If the closure hasn't been codegen'd yet, codegen it now.
            // SAFETY: We save and restore `current_fn` because `codegen_function`
            // sets it internally. Without this, the outer function's context would
            // be lost. This is safe because `codegen_function` only reads/writes
            // the symbol table and `current_fn` — no other GotocCtx state is
            // affected by the temporary `None` value during the inner codegen.
            let saved_fn = gcx.current_fn.take();
            gcx.codegen_function(closure_instance);
            gcx.current_fn = saved_fn;
            gcx.symbol_table.lookup(&closure_name).and_then(|sym| match &sym.value {
                SymbolValues::Stmt(stmt) => Some(stmt.clone()),
                _ => None,
            })
        })
        .unwrap_or_else(|| unreachable!("Failed to codegen closure for quantifier"));

    // Do not newly admit nested predicates by discarding checks, even without extra UB flags.
    let may_discard_checks = scan_quantifier_statement(&closure_body, QuantifierScan::MayDiscard);
    if may_discard_checks && let ExprValue::Symbol { identifier } = quantified_var.value() {
        gcx.checked_quantifiers.insert(*identifier);
    }
    if scan_quantifier_statement(
        &closure_body,
        QuantifierScan::Nested {
            checked_variables: &gcx.checked_quantifiers,
            parent_has_checks: may_discard_checks,
        },
    ) {
        utils::span_err(gcx.tcx, span, QUANTIFIER_NESTED_CHECK_ERROR.into());
        gcx.tcx.dcx().abort_if_errors();
        unreachable!("rustc should have aborted after the nested quantifier check error");
    }

    // Extra UB checks are statements; extracting only the return expression would discard them.
    if !gcx.queries.args().ub_check.is_empty() && has_quantifier_safety_check(&closure_body) {
        let message = quantifier_safety_check_error(&gcx.queries.args().ub_check);
        utils::span_err(gcx.tcx, span, message);
        gcx.tcx.dcx().abort_if_errors();
    }

    // Preserve calls even if their result is unused, so the post-pass can check their bodies.
    if !gcx.queries.args().ub_check.is_empty()
        && scan_quantifier_statement(&closure_body, QuantifierScan::CallsOrSafety)
    {
        return None;
    }

    // Get the closure's parameter symbols.
    let parameters = gcx
        .symbol_table
        .lookup_parameters(&closure_name)
        .unwrap_or_else(|| unreachable!("Failed to find closure parameters"));

    // The closure signature is (closure_env_ref, param) -> bool.
    // parameters[0] = closure environment reference (&self)
    // parameters[1] = the quantified variable parameter
    if parameters.len() != 2 {
        let msg = format!(
            "Quantifier closure has {} parameters (expected 2). \
             The quantifier predicate will evaluate to false.",
            parameters.len()
        );
        gcx.tcx.dcx().warn(msg);
        return None;
    }
    let env_param = parameters[0];
    let var_param = parameters[1];

    // Extract the return expression from the closure body.
    let return_expr = extract_return_expr(&closure_body)
        .unwrap_or_else(|| unreachable!("Failed to extract return expression from closure body"));

    debug!(?env_param, ?var_param, ?return_expr, "quantifier predicate substitution");

    // Build the closure environment expression (address of the closure arg).
    let env_expr = if closure_arg.is_symbol() {
        Expr::address_of(closure_arg.clone())
    } else {
        let predicate_ty = closure_arg.typ().clone().to_pointer();
        Expr::nondet(predicate_ty)
    };

    // Substitute: replace the var parameter with the quantified variable,
    // and the env parameter with the closure environment.
    // substitute_symbol does NOT recurse into StatementExpression nodes,
    // so if the closure body contains checked arithmetic or function calls
    // that produce StatementExpression, the result will still have side effects.
    // In that case, return None to signal the caller to use the fallback path.
    // An outer quantified variable can itself be a field of a nested closure's capture.
    let result = return_expr
        .substitute_quantifier_capture(&var_param, quantified_var, &gcx.symbol_table)
        .0
        .substitute_quantifier_capture(&env_param, &env_expr, &gcx.symbol_table)
        .0;

    if result.is_side_effect() { None } else { Some(result) }
}

const QUANTIFIER_NESTED_CHECK_ERROR: &str =
    "nested quantifier predicates containing checks or function calls are not supported";

/// The flags of the extra UB checks that are on, as the user writes them.
fn extra_check_flags(ub_check: &[ExtraChecks]) -> String {
    let flags: Vec<&str> = [
        (ExtraChecks::Aliasing, "-Z aliasing-checks"),
        (ExtraChecks::Validity, "-Z valid-value-checks"),
        (ExtraChecks::Uninit, "-Z uninit-checks"),
    ]
    .into_iter()
    .filter(|(check, _)| ub_check.contains(check))
    .map(|(_, flag)| flag)
    .collect();
    match flags.as_slice() {
        [] => "extra UB checks".to_string(),
        [flag] => flag.to_string(),
        [rest @ .., last] => format!("{} and {last}", rest.join(", ")),
    }
}

fn quantifier_exists_fallback_error(ub_check: &[ExtraChecks]) -> String {
    format!(
        "existential quantifier predicates that Kani cannot encode as a single expression (for \
         example, ones that call functions) are not supported with {}",
        extra_check_flags(ub_check)
    )
}

/// The error for a quantifier whose predicate has checks: Kani encodes a quantifier by the value of
/// its predicate, which drops the checks, so it rejects the predicate when extra UB checks are on.
/// The aliasing checks themselves are never in a predicate (see `codegen_quantifier_copy`).
pub(crate) fn quantifier_safety_check_error(ub_check: &[ExtraChecks]) -> String {
    format!(
        "quantifier predicates containing checks are not supported with {}: Kani encodes a \
         quantifier by the value of its predicate, which would drop the checks",
        extra_check_flags(ub_check)
    )
}

// Walk local syntax, including statements embedded in expressions. Callee bodies are
// checked separately when the quantifier post-pass inlines them.
pub(crate) fn has_quantifier_safety_check(stmt: &Stmt) -> bool {
    scan_quantifier_statement(stmt, QuantifierScan::Safety)
}

#[derive(Clone, Copy)]
enum QuantifierScan<'a> {
    Safety,
    CallsOrSafety,
    MayDiscard,
    Nested { checked_variables: &'a HashSet<InternedString>, parent_has_checks: bool },
}

fn scan_quantifier_statement(stmt: &Stmt, scan: QuantifierScan<'_>) -> bool {
    let has_stmt = |stmt: &Stmt| scan_quantifier_statement(stmt, scan);
    let has_expr = |expr: &Expr| scan_quantifier_expr(expr, scan);
    match stmt.body() {
        StmtBody::Assert { cond, property_class, .. } => {
            let matches_class = match scan {
                QuantifierScan::Nested { .. } => false,
                QuantifierScan::MayDiscard => {
                    *property_class != PropertyClass::ReachabilityCheck.as_str()
                        && *property_class != PropertyClass::CodeCoverage.as_str()
                }
                QuantifierScan::Safety | QuantifierScan::CallsOrSafety => [
                    PropertyClass::SafetyCheck,
                    PropertyClass::ArithmeticOverflow,
                    PropertyClass::ExactDiv,
                    PropertyClass::FiniteCheck,
                ]
                .into_iter()
                .any(|class| *property_class == class.as_str()),
            };
            matches_class || has_expr(cond)
        }
        StmtBody::Assign { lhs, rhs } => has_expr(lhs) || has_expr(rhs),
        StmtBody::Assume { cond } => matches!(scan, QuantifierScan::MayDiscard) || has_expr(cond),
        StmtBody::Block(stmts) | StmtBody::AtomicBlock(stmts) => stmts.iter().any(has_stmt),
        StmtBody::Dead(expr) | StmtBody::Expression(expr) => has_expr(expr),
        StmtBody::Decl { lhs, value } => has_expr(lhs) || value.as_ref().is_some_and(has_expr),
        StmtBody::Label { body, .. } => has_stmt(body),
        StmtBody::While { cond, body } => has_expr(cond) || has_stmt(body),
        StmtBody::Ifthenelse { i, t, e } => {
            has_expr(i) || has_stmt(t) || e.as_ref().is_some_and(has_stmt)
        }
        StmtBody::For { init, cond, update, body } => {
            has_expr(cond) || [init, update, body].into_iter().any(has_stmt)
        }
        StmtBody::FunctionCall { lhs, function, arguments } => {
            matches!(scan, QuantifierScan::CallsOrSafety | QuantifierScan::MayDiscard)
                || lhs.as_ref().is_some_and(has_expr)
                || has_expr(function)
                || arguments.iter().any(has_expr)
        }
        StmtBody::Goto { loop_invariants, loop_modifies, loop_decreases, .. } => {
            loop_invariants.as_ref().is_some_and(has_expr)
                || loop_modifies.as_ref().is_some_and(|targets| targets.iter().any(has_expr))
                || loop_decreases.as_ref().is_some_and(has_expr)
        }
        StmtBody::Return(value) => value.as_ref().is_some_and(has_expr),
        StmtBody::Switch { control, cases, default } => {
            has_expr(control)
                || cases.iter().any(|case| has_expr(case.case()) || has_stmt(case.body()))
                || default.as_ref().is_some_and(has_stmt)
        }
        StmtBody::Break | StmtBody::Continue | StmtBody::Skip => false,
    }
}

fn scan_quantifier_expr(expr: &Expr, scan: QuantifierScan<'_>) -> bool {
    use ExprValue::*;
    let has_expr = |expr: &Expr| scan_quantifier_expr(expr, scan);
    match expr.value() {
        StatementExpression { statements, .. } => {
            statements.iter().any(|stmt| scan_quantifier_statement(stmt, scan))
        }
        AddressOf(e)
        | ArrayOf { elem: e }
        | ByteExtract { e, .. }
        | Dereference(e)
        | Member { lhs: e, .. }
        | SelfOp { e, .. }
        | Typecast(e)
        | Union { value: e, .. }
        | UnOp { e, .. } => has_expr(e),
        Array { elems } | Vector { elems } | Struct { values: elems } => elems.iter().any(has_expr),
        Assign { left: lhs, right: rhs }
        | BinOp { lhs, rhs, .. }
        | Index { array: lhs, index: rhs }
        | ReadOk { ptr: lhs, size: rhs } => has_expr(lhs) || has_expr(rhs),
        Forall { variable, domain } | Exists { variable, domain } => {
            let nested_check =
                if let QuantifierScan::Nested { checked_variables, parent_has_checks } = scan {
                    parent_has_checks
                        || matches!(variable.value(), Symbol { identifier }
                        if checked_variables.contains(identifier))
                } else {
                    false
                };
            nested_check || has_expr(variable) || has_expr(domain)
        }
        If { c, t, e } => has_expr(c) || has_expr(t) || has_expr(e),
        FunctionCall { function, arguments } => {
            matches!(scan, QuantifierScan::CallsOrSafety | QuantifierScan::MayDiscard)
                || has_expr(function)
                || arguments.iter().any(has_expr)
        }
        ShuffleVector { vector1, vector2, indexes } => {
            has_expr(vector1) || has_expr(vector2) || indexes.iter().any(has_expr)
        }
        Symbol { .. }
        | IntConstant(_)
        | BoolConstant(_)
        | CBoolConstant(_)
        | DoubleConstant(_)
        | FloatConstant(_)
        | Float16Constant(_)
        | Float128Constant(_)
        | PointerConstant(_)
        | StringConstant { .. }
        | Nondet
        | EmptyUnion => false,
    }
}

/// Get the closure's function pointer expression for use in a function call.
/// This is the fallback path when direct substitution cannot produce a
/// side-effect-free predicate expression.
/// Threshold above which a quantifier range is considered too large for SAT
/// solvers. SAT-based backends expand quantifiers into one term per value in
/// the range, so anything beyond this is likely to cause memory exhaustion or
/// silent divergence. The value 1000 is chosen as a conservative default that
/// covers most practical quantifier ranges while catching accidental unbounded
/// or excessively large ranges.
const QUANTIFIER_RANGE_WARN_THRESHOLD: u64 = 1000;

/// Emit a compile-time warning when a quantifier's range is statically known
/// to be large or unbounded. This catches the common mistake of writing
/// `forall!(|i| ...)` (which expands over all 2^64 usize values) without
/// selecting an SMT solver.
///
/// Only fires when **both** bounds resolve to compile-time integer constants.
/// Bounded quantifiers (`forall!(|i in (lo, hi)| ...)`) use `let` bindings
/// for type coercion, which hides the constants from codegen — so this
/// currently only detects unbounded quantifiers in practice.
fn warn_large_quantifier_range(
    gcx: &GotocCtx,
    lower_bound: &Expr,
    upper_bound: &Expr,
    span: Span,
    quantifier_kind: &QuantifierKind,
) {
    let lo = unwrap_to_constant(gcx, lower_bound, 0);
    let hi = unwrap_to_constant(gcx, upper_bound, 0);
    if let (Some(lo), Some(hi)) = (lo, hi)
        // If hi <= lo the range is empty/inverted; no expansion happens, so no warning needed.
        && hi > lo
    {
        let range_size = &hi - &lo;
        let threshold = num::BigInt::from(QUANTIFIER_RANGE_WARN_THRESHOLD);
        if range_size > threshold {
            let kind = match quantifier_kind {
                QuantifierKind::ForAll => "forall",
                QuantifierKind::Exists => "exists",
            };
            // usize::MAX - usize::MIN = u64::MAX - 1 on 64-bit targets; treat
            // anything in this ballpark as effectively unbounded.
            let near_max = num::BigInt::from(u64::MAX) - num::BigInt::from(1u64);
            let size_str = if range_size >= near_max {
                "unbounded (~2^64)".to_string()
            } else {
                format!("{range_size}")
            };
            let internal_span = rustc_internal::internal(gcx.tcx, span);
            gcx.tcx.dcx().span_warn(
                internal_span,
                format!(
                    "`kani::{kind}` has an {size_str} range; \
                     SAT solvers (the default backend) expand quantifiers \
                     over every value and may exhaust memory or diverge. \
                     Consider adding tighter bounds or using an SMT solver \
                     (`#[kani::solver(z3)]` or `--solver z3`)."
                ),
            );
        }
    }
}

/// Maximum recursion depth for `unwrap_to_constant` to guard against cycles.
const MAX_UNWRAP_DEPTH: u8 = 5;

/// Unwrap typecasts and symbol references to extract an integer constant.
fn unwrap_to_constant(gcx: &GotocCtx, expr: &Expr, depth: u8) -> Option<num::BigInt> {
    if depth > MAX_UNWRAP_DEPTH {
        return None;
    }
    expr.int_constant_value().or_else(|| match expr.value() {
        cbmc::goto_program::ExprValue::Typecast(inner) => unwrap_to_constant(gcx, inner, depth + 1),
        cbmc::goto_program::ExprValue::Symbol { identifier } => {
            gcx.symbol_table.lookup(*identifier).and_then(|sym| match &sym.value {
                SymbolValues::Expr(init) => unwrap_to_constant(gcx, init, depth + 1),
                _ => None,
            })
        }
        _ => None,
    })
}

fn find_closure_call_expr(instance: &Instance, gcx: &mut GotocCtx, loc: Location) -> Option<Expr> {
    for arg in instance.args().0.iter() {
        let arg_ty = arg.ty()?;
        let kind = arg_ty.kind();
        let arg_kind = kind.rigid()?;

        if let RigidTy::Closure(def_id, args) = arg_kind {
            let instance_closure =
                Instance::resolve_closure(*def_id, args, ClosureKind::Fn).ok()?;
            return Some(gcx.codegen_func_expr(instance_closure, loc));
        }
    }
    None
}

/// Find the closure Instance from the quantifier function's generic args.
pub(crate) fn find_closure_instance(instance: &Instance) -> Option<Instance> {
    for arg in instance.args().0.iter() {
        let arg_ty = arg.ty()?;
        let kind = arg_ty.kind();
        let arg_kind = kind.rigid()?;
        if let RigidTy::Closure(def_id, args) = arg_kind {
            return Instance::resolve_closure(*def_id, args, ClosureKind::Fn).ok();
        }
    }
    None
}

/// Extract the return expression from a function body, fully resolving all
/// intermediate variable assignments to produce a self-contained expression
/// that only references the function parameters.
fn extract_return_expr(stmt: &Stmt) -> Option<Expr> {
    // Collect all assignments: symbol -> rhs
    let mut assignments: HashMap<InternedString, Expr> = HashMap::new();
    collect_assignments(stmt, &mut assignments);

    // Find the return expression — either a symbol (resolved via assignments)
    // or a direct expression.
    let mut expr = match find_return_expr(stmt) {
        Some(ReturnExpr::Symbol(sym)) => assignments.remove(&sym)?,
        Some(ReturnExpr::Direct(e)) => e,
        None => return None,
    };

    // Iteratively resolve intermediate variables until no more can be resolved.
    // Capped at assignments.len() + 1 passes to guard against cyclic assignments.
    for _ in 0..=assignments.len() {
        let mut changed = false;
        for (sym, rhs) in assignments.iter() {
            let (new_expr, did_change) = expr.clone().substitute_symbol(sym, rhs);
            if did_change {
                expr = new_expr;
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    Some(expr)
}

enum ReturnExpr {
    Symbol(InternedString),
    Direct(Expr),
}

/// Find the return expression from a function body.
/// Returns either a symbol identifier (to be resolved via assignments) or
/// a direct expression (for closures that return complex expressions).
fn find_return_expr(stmt: &Stmt) -> Option<ReturnExpr> {
    match stmt.body() {
        StmtBody::Return(Some(expr)) => {
            if let ExprValue::Symbol { identifier } = expr.value() {
                Some(ReturnExpr::Symbol(*identifier))
            } else {
                Some(ReturnExpr::Direct(expr.clone()))
            }
        }
        StmtBody::Block(stmts) => {
            for s in stmts {
                if let Some(r) = find_return_expr(s) {
                    return Some(r);
                }
            }
            None
        }
        StmtBody::Label { body, .. } => find_return_expr(body),
        _ => None,
    }
}

/// Collect all assignments (symbol = expr) from a statement tree.
fn collect_assignments(stmt: &Stmt, map: &mut HashMap<InternedString, Expr>) {
    match stmt.body() {
        StmtBody::Assign { lhs, rhs } => {
            if let ExprValue::Symbol { identifier } = lhs.value() {
                map.insert(*identifier, rhs.clone());
            }
        }
        StmtBody::Decl { lhs, value: Some(val) } => {
            if let ExprValue::Symbol { identifier } = lhs.value() {
                map.insert(*identifier, val.clone());
            }
        }
        StmtBody::Block(stmts) => {
            for s in stmts {
                collect_assignments(s, map);
            }
        }
        StmtBody::Label { body, .. } => collect_assignments(body, map),
        _ => {}
    }
}

/// The hooks of the code generation. `kani_functions` are the functions of the Kani library
/// (see `find_kani_functions`): a hook of the Kani library only applies to its own function.
pub fn fn_hooks(kani_functions: &HashMap<KaniFunction, FnDef>) -> GotocHooks {
    let kani_lib_hooks = [
        (KaniHook::Assert, Rc::new(Assert) as Rc<dyn GotocHook>),
        (KaniHook::Assume, Rc::new(Assume)),
        (KaniHook::SliceValidityAssume, Rc::new(SliceValidityAssume)),
        (KaniHook::Exists, Rc::new(Exists)),
        (KaniHook::Forall, Rc::new(Forall)),
        (KaniHook::Panic, Rc::new(Panic)),
        (KaniHook::PanicAssert, Rc::new(PanicAssert)),
        (KaniHook::Check, Rc::new(Check)),
        (KaniHook::Cover, Rc::new(Cover)),
        (KaniHook::InternalCover, Rc::new(InternalCover)),
        (KaniHook::AnyRaw, Rc::new(Nondet)),
        (KaniHook::SafetyCheck, Rc::new(SafetyCheck)),
        (KaniHook::SafetyCheckNoAssume, Rc::new(SafetyCheckNoAssume)),
        (KaniHook::AliasingUbCheck, Rc::new(AliasingUbCheck)),
        (
            KaniHook::FootprintGateCheck,
            Rc::new(FootprintCheck(PropertyClass::AliasingFootprintGate)),
        ),
        (KaniHook::FootprintCover, Rc::new(FootprintCover)),
        (
            KaniHook::FootprintConditionalCheck,
            Rc::new(FootprintCheck(PropertyClass::AliasingFootprintConditional)),
        ),
        (KaniHook::IsAllocated, Rc::new(IsAllocated)),
        (KaniHook::AliasingShadowDecl, Rc::new(AliasingShadowDecl)),
        (KaniHook::AliasingDynCells, Rc::new(AliasingDynCells)),
        (KaniHook::AliasingShadowGet, Rc::new(AliasingShadowField { is_set: false })),
        (KaniHook::AliasingShadowSet, Rc::new(AliasingShadowField { is_set: true })),
        (KaniHook::IsEnforcedContractInstance, Rc::new(IsEnforcedContractInstance)),
        (KaniHook::GlobalObject, Rc::new(GlobalObject)),
        (KaniHook::HavocStatics, Rc::new(HavocStatics)),
        (KaniHook::IdataPointsInto, Rc::new(IdataPointsInto)),
        (KaniHook::InertObject, Rc::new(InertObject)),
        (KaniHook::ReadOnlyObject, Rc::new(ReadOnlyObject)),
        (KaniHook::PointerObject, Rc::new(PointerObject)),
        (KaniHook::PointerOffset, Rc::new(PointerOffset)),
        (KaniHook::UnsupportedCheck, Rc::new(UnsupportedCheck)),
        (KaniHook::UntrackedDeref, Rc::new(UntrackedDeref)),
        (KaniHook::InitContracts, Rc::new(InitContracts)),
        (KaniHook::FloatToIntInRange, Rc::new(FloatToIntInRange)),
        (KaniHook::ClauseEffectsEnter, Rc::new(ClauseHook::Enter)),
        (KaniHook::ClauseEffectsExit, Rc::new(ClauseHook::Exit)),
        (KaniHook::ClauseEffectsCheck, Rc::new(ClauseHook::Check)),
        (KaniHook::ClauseMarkOwned, Rc::new(ClauseHook::MarkOwned)),
        (KaniHook::ClauseWrite, Rc::new(ClauseHook::Write)),
        (KaniHook::ClauseDealloc, Rc::new(ClauseHook::Dealloc)),
        (KaniHook::ClauseForbid, Rc::new(ClauseHook::Forbid)),
        (KaniHook::ContractAssume, Rc::new(ContractAssume)),
    ];
    let kani_lib_hook_defs = kani_functions
        .iter()
        .filter_map(|(function, def)| match function {
            KaniFunction::Hook(hook) => Some((*hook, *def)),
            _ => None,
        })
        .collect();
    GotocHooks {
        kani_lib_hooks: HashMap::from(kani_lib_hooks),
        kani_lib_hook_defs,
        other_hooks: vec![
            Rc::new(Panic),
            Rc::new(RustAlloc),
            Rc::new(MemCmp),
            Rc::new(LoopInvariantRegister),
        ],
    }
}

pub struct GotocHooks {
    /// Match functions that are unique and defined in the Kani library, which we can prefetch
    /// using `KaniFunctions`.
    kani_lib_hooks: HashMap<KaniHook, Rc<dyn GotocHook>>,
    /// The function of the Kani library that each of these hooks replaces. A hook applies only
    /// to that function: a function of another crate that carries the same `kanitool::fn_marker`
    /// is an ordinary function, so that user code cannot produce, for example, the internal
    /// covers that kani-driver relies on to detect vacuous harnesses. A second function with the
    /// marker in the crate of the Kani library, which is `core` when Kani verifies the standard
    /// library, is a compile error (see `duplicate_kani_functions`).
    kani_lib_hook_defs: HashMap<KaniHook, FnDef>,
    /// Match functions that are not defined in the Kani library, which we cannot prefetch
    /// beforehand.
    other_hooks: Vec<Rc<dyn GotocHook>>,
}

impl GotocHooks {
    pub fn hook_applies(&self, tcx: TyCtxt, instance: Instance) -> Option<Rc<dyn GotocHook>> {
        let fn_attr = attributes::fn_marker(instance.def);
        // A hook of Kani's library, recognized by its definition: a function of another crate with
        // a hook's marker is not that hook (`KaniFunction::try_from`), and neither is a second
        // function with the marker in the crate of the Kani library (`kani_lib_hook_defs`).
        if let Ok(KaniFunction::Hook(hook)) = KaniFunction::try_from(instance)
            && self.kani_lib_hook_defs.get(&hook).map(|def| def.def_id())
                == Some(instance.def.def_id())
        {
            return Some(self.kani_lib_hooks[&hook].clone());
        }

        let instance_name = instance.name();
        let kani_tool_attr = fn_attr.as_ref();

        for h in &self.other_hooks {
            if h.hook_applies(tcx, instance, &instance_name, kani_tool_attr) {
                return Some(h.clone());
            }
        }
        None
    }
}

#[cfg(test)]
mod quantifier_safety_tests {
    use super::*;

    fn checked_expression(class: PropertyClass) -> Expr {
        let loc = Location::none();
        Expr::statement_expression(
            vec![
                Stmt::assert_false(class.as_str(), "test check", loc),
                Expr::bool_true().as_stmt(loc),
            ],
            Type::bool(),
            loc,
        )
    }

    #[test]
    fn quantifier_scanner_finds_nested_statement_expressions() {
        let loc = Location::none();
        let expr = checked_expression(PropertyClass::SafetyCheck);
        let var = Expr::symbol_expression("value", Type::bool());
        for stmt in [
            expr.clone().as_stmt(loc),
            Stmt::assign(var.clone(), expr.clone(), loc),
            Stmt::decl(var, Some(expr.clone()), loc),
            Stmt::ret(Some(expr.clone()), loc),
            Stmt::if_then_else(expr.clone(), Stmt::skip(loc), None, loc),
            expr.not().and(Expr::bool_true()).as_stmt(loc),
        ] {
            assert!(has_quantifier_safety_check(&stmt), "missed nested check: {stmt:?}");
        }
    }

    #[test]
    fn quantifier_scanner_covers_safety_property_classes() {
        for class in [
            PropertyClass::SafetyCheck,
            PropertyClass::ArithmeticOverflow,
            PropertyClass::ExactDiv,
            PropertyClass::FiniteCheck,
        ] {
            assert!(has_quantifier_safety_check(&Stmt::assert_false(
                class.as_str(),
                "test check",
                Location::none()
            )));
        }
    }

    #[test]
    fn quantifier_scanner_ignores_other_assertions() {
        for class in
            [PropertyClass::Assertion, PropertyClass::Cover, PropertyClass::ReachabilityCheck]
        {
            assert!(!has_quantifier_safety_check(
                &checked_expression(class).as_stmt(Location::none())
            ));
        }
    }

    #[test]
    fn nested_quantifiers_preserve_check_dependencies() {
        let loc = Location::none();
        let variable = Expr::symbol_expression("nested", Type::size_t());
        let mut checked_variables = HashSet::new();
        for expr in [
            Expr::forall_expr(Type::bool(), variable.clone(), Expr::bool_true()),
            Expr::exists_expr(Type::bool(), variable, Expr::bool_true()),
        ] {
            for (parent_has_checks, child_has_checks) in
                [(false, false), (true, false), (false, true)]
            {
                checked_variables.clear();
                if child_has_checks {
                    checked_variables.insert("nested".into());
                }
                assert_eq!(
                    scan_quantifier_statement(
                        &expr.clone().as_stmt(loc),
                        QuantifierScan::Nested {
                            checked_variables: &checked_variables,
                            parent_has_checks,
                        },
                    ),
                    parent_has_checks || child_has_checks,
                );
            }
        }
        let assertion = checked_expression(PropertyClass::Assertion).as_stmt(loc);
        assert!(scan_quantifier_statement(&assertion, QuantifierScan::MayDiscard));
        for class in [PropertyClass::ReachabilityCheck, PropertyClass::CodeCoverage] {
            assert!(!scan_quantifier_statement(
                &checked_expression(class).as_stmt(loc),
                QuantifierScan::MayDiscard,
            ));
        }
        assert!(!scan_quantifier_statement(
            &Expr::bool_true().as_stmt(loc),
            QuantifierScan::MayDiscard,
        ));
    }
}
