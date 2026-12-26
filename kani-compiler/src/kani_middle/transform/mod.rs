// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT
//
//! This module is responsible for optimizing and instrumenting function bodies.
//!
//! We make transformations on bodies already monomorphized, which allow us to make stronger
//! decisions based on the instance types and constants.
//!
//! The main downside is that some transformation that don't depend on the specialized type may be
//! applied multiple times, one per specialization.
//!
//! Another downside is that these modifications cannot be applied to concrete playback, since they
//! are applied on the top of rustc_public body, which cannot be propagated back to rustc's backend.
//!
//! # Warn
//!
//! For all instrumentation passes, always use exhaustive matches to ensure soundness in case a new
//! case is added.
use crate::kani_middle::codegen_units::CodegenUnit;
use crate::kani_middle::reachability::CallGraph;
use crate::kani_middle::transform::body::CheckType;
use crate::kani_middle::transform::check_aliasing::AliasingPass;
use crate::kani_middle::transform::check_alignment::AlignmentPass;
use crate::kani_middle::transform::check_uninit::{DelayedUbPass, UninitPass};
use crate::kani_middle::transform::check_values::ValidValuePass;
pub use crate::kani_middle::transform::clause_effects::ClauseCode;
use crate::kani_middle::transform::clause_effects::ClauseEffectPass;
use crate::kani_middle::transform::clone::{ClonableGlobalPass, ClonableTransformPass};
use crate::kani_middle::transform::contracts::{AnyModifiesPass, FunctionWithContractPass};
use crate::kani_middle::transform::kani_intrinsics::IntrinsicGeneratorPass;
use crate::kani_middle::transform::loop_contracts::LoopContractPass;
use crate::kani_middle::transform::stubs::{ExternFnStubPass, FnStubPass};
use crate::kani_queries::QueryDb;
use automatic::{AutomaticArbitraryPass, AutomaticHarnessPass};
use dump_mir_pass::DumpMirPass;
use rustc_hir::def::DefKind;
use rustc_middle::ty::{EarlyBinder, TyCtxt, TypingEnv};
use rustc_public::mir::mono::{Instance, MonoItem};
use rustc_public::mir::{Body, Local};
use rustc_public::rustc_internal;
use rustc_span::def_id::DefId;
use std::collections::{HashMap, HashSet};
use std::fmt::Debug;

use crate::kani_middle::transform::rustc_intrinsics::RustcIntrinsicsPass;
pub use internal_mir::RustcInternalMir;

pub(super) fn is_adt_constructor(tcx: TyCtxt, def_id: DefId) -> bool {
    matches!(tcx.def_kind(def_id), DefKind::Ctor(..))
}

/// Build the `Body` for an instance whose body `rustc_public` does not surface.
///
/// This currently only handles ADT constructors: rust-lang/rust stopped encoding
/// *optimized* MIR for constructors (`instance_mir` uses `mir_for_ctfe` for them),
/// which makes `rustc_public::Instance::body()` return `None` for constructors
/// imported from other crates even though rustc can still build their (trivial)
/// shim body. We reconstruct it here the same way `rustc_public`'s `BodyBuilder`
/// would: fetch the instance MIR and monomorphize it, then convert to the stable
/// representation. Returns `None` for any other instance.
fn build_missing_body(tcx: TyCtxt, instance: Instance) -> Option<Body> {
    let internal_instance = rustc_internal::internal(tcx, instance);
    if !is_adt_constructor(tcx, internal_instance.def_id()) {
        return None;
    }
    let internal_body = tcx.instance_mir(internal_instance.def).clone();
    let mono_body = internal_instance.instantiate_mir_and_normalize_erasing_regions(
        tcx,
        TypingEnv::fully_monomorphized(),
        EarlyBinder::bind(tcx, internal_body),
    );
    Some(rustc_internal::stable(&mono_body))
}

/// The body of `instance` before any Kani transformation, or `None` if it has none.
///
/// This is the body `checked_body` returns, except for a constructor whose body
/// `rustc_public::Instance::body()` does not surface: that one is built by `build_missing_body`,
/// which instantiates and normalizes rustc's MIR for the constructor. Codegen uses the same
/// body through `BodyTransformation::body_ref`.
///
/// Use this rather than `checked_body` for any reachable instance: a constructor imported from
/// another crate is reachable whenever it is used as a function value (e.g. `.map(Some)`).
pub(crate) fn instance_body(tcx: TyCtxt, instance: Instance) -> Option<Body> {
    crate::kani_middle::checked_body(tcx, instance).or_else(|| build_missing_body(tcx, instance))
}

mod automatic;
pub(crate) mod body;
pub(crate) mod check_aliasing;
mod check_alignment;
mod check_uninit;
mod check_values;
mod clause_effects;
mod contracts;
mod dump_mir_pass;
mod internal_mir;
mod kani_intrinsics;
mod loop_contracts;
mod rustc_intrinsics;
mod stubs;

/// Object used to retrieve a transformed instance body.
/// The transformations to be applied may be controlled by user options.
///
/// The order however is always the same, we run optimizations first, and instrument the code
/// after.
#[derive(Clone, Debug)]
pub struct BodyTransformation {
    /// The labels of the footprint stubs of this unit in the aliasing checks' messages, by their
    /// value of the monitor's `WATCHED_ALARM_LABEL` (`check_aliasing::alarm_stub_labels`), for the
    /// code generation of the checks (`AliasingUbCheck`).
    pub alarm_stub_labels: Vec<(u8, String)>,
    /// Whether the instrumentation of a body of this unit runs a loop head of the aliasing checks
    /// (see [TransformPass::take_alarm_loop_head]), whose label the code generation of the checks
    /// then asserts. The bodies are all transformed (reachability and the global passes) before
    /// any is code generated.
    pub alarm_loop_head: bool,
    /// The passes that may change the function body according to harness configuration.
    /// The stubbing passes should be applied before so user stubs take precedence.
    stub_passes: Vec<Box<dyn ClonableTransformPass>>,
    /// The passes that may add safety checks to the function body.
    inst_passes: Vec<Box<dyn ClonableTransformPass>>,
    /// Cache transformation results.
    cache: HashMap<Instance, TransformationResult>,
    /// The locals to add to the loop modifies clause of a loop, by the instance of the body that
    /// contains the loop and the instance of the register function that the loop latch calls, as
    /// recorded by the passes (see [TransformPass::take_generated_loop_modifies]).
    generated_loop_modifies: HashMap<(Instance, Instance), Vec<Local>>,
    /// The instance of the register function of the loop whose loop modifies clause a
    /// `kani_loop_modifies` binding is, by the instance of the body and the binding local, as
    /// recorded by the passes (see [TransformPass::take_loop_modifies_bindings]).
    loop_modifies_bindings: HashMap<(Instance, Local), Instance>,
    /// The locals of a transformed body that codegen declares again where the body makes them
    /// live (`StorageLive`), by the instance of the body, as recorded by the passes (see
    /// [TransformPass::take_loop_scoped_locals]).
    loop_scoped_locals: HashMap<Instance, HashSet<Local>>,
    /// The locals of a transformed body that hold only the state of Kani's checks, by the
    /// instance of the body, as recorded by the passes (see
    /// [TransformPass::take_checks_state_locals]).
    checks_state_locals: HashMap<Instance, HashSet<Local>>,
    /// The bodies that quantifier predicates use (see [Self::quantifier_body]), or `None` for an
    /// instance that has no such body.
    quantifier_cache: HashMap<Instance, Option<Body>>,
    /// The code that runs while a contract clause is evaluated (see [ClauseEffectPass]).
    clause_code: ClauseCode,
    /// The clause effect check that computed `clause_code`, for the copies of bodies that codegen
    /// makes outside of the passes (see [Self::invariant_copy_body]).
    clause_pass: Option<ClauseEffectPass>,
    /// What [ClauseEffectPass] keeps for the harnesses of the codegen unit, which share this
    /// body cache.
    clause_state: clause_effects::ClauseState,
}

impl BodyTransformation {
    pub fn new(queries: &QueryDb, tcx: TyCtxt, unit: &CodegenUnit) -> Self {
        check_aliasing::note_footprints(queries);
        let mut transformer = BodyTransformation {
            stub_passes: vec![],
            inst_passes: vec![],
            cache: Default::default(),
            generated_loop_modifies: Default::default(),
            loop_modifies_bindings: Default::default(),
            loop_scoped_locals: Default::default(),
            checks_state_locals: Default::default(),
            quantifier_cache: Default::default(),
            alarm_stub_labels: vec![],
            alarm_loop_head: false,
            clause_code: Default::default(),
            clause_pass: None,
            clause_state: Default::default(),
        };
        let safety_check_type = CheckType::new_safety_check_assert_assume(queries);
        let unsupported_check_type = CheckType::new_unsupported_check_assert_assume_false(queries);
        // This has to come first, since creating harnesses affects later stubbing and contract passes.
        transformer.add_pass(queries, AutomaticHarnessPass::new(queries));
        transformer.add_pass(queries, AutomaticArbitraryPass::new(unit, queries));
        transformer.add_pass(queries, FnStubPass::new(&unit.stubs));
        transformer.add_pass(queries, ExternFnStubPass::new(&unit.stubs));
        transformer.add_pass(queries, FunctionWithContractPass::new(tcx, queries, unit));
        // This has to come after the contract pass since we want this to only replace the closure
        // body that is relevant for this harness.
        transformer.add_pass(queries, AnyModifiesPass::new(tcx, queries, unit));
        // This has to come before the other instrumentation passes, so that it checks the accesses
        // of the program and not the instrumentation's, and so that its checks come first.
        transformer.add_pass(queries, AlignmentPass::new(queries, safety_check_type.clone()));
        transformer.add_pass(
            queries,
            ValidValuePass {
                safety_check_type,
                unsupported_check_type: unsupported_check_type.clone(),
                kani_functions: queries.kani_functions().clone(),
            },
        );
        // Putting `UninitPass` after `ValidValuePass` makes sure that the code generated by
        // `UninitPass` does not get unnecessarily instrumented by valid value checks. However, it
        // would also make sense to check that the values are initialized before checking their
        // validity. In the future, it would be nice to have a mechanism to skip automatically
        // generated code for future instrumentation passes.
        transformer.add_pass(
            queries,
            UninitPass {
                // Since this uses demonic non-determinism under the hood, should not assume the assertion.
                safety_check_type: CheckType::new_safety_check_assert_no_assume(queries),
                unsupported_check_type: unsupported_check_type.clone(),
                mem_init_fn_cache: queries.kani_functions().clone(),
            },
        );
        // The aliasing checks' footprints of this unit, and the labels of its footprint stubs.
        let footprints = check_aliasing::footprint_unit(tcx, queries, unit);
        let stub_labels = check_aliasing::alarm_stub_labels(tcx, footprints.as_ref());
        transformer.alarm_stub_labels =
            stub_labels.iter().map(|(value, _, name)| (*value, name.clone())).collect();
        // After `UninitPass`, so that the aliasing instrumentation is not checked for
        // initialization. Like `UninitPass`, it tracks one non-deterministically chosen byte, so
        // its assertions must not be assumed.
        let panic_not_failure = check_aliasing::panic_not_failure(tcx, queries, unit);
        transformer.add_pass(
            queries,
            AliasingPass {
                check_type: CheckType::new_safety_check_assert_no_assume(queries),
                unsupported_check_type: unsupported_check_type.clone(),
                unknown_check_type: CheckType::new_safety_check_assert_assume(queries),
                ub_check_type: if check_aliasing::watched_monitor(queries)
                    && check_aliasing::alarm_labels_enabled()
                {
                    CheckType::new_aliasing_ub_check(queries)
                } else {
                    CheckType::new_safety_check_assert_no_assume(queries)
                },
                kani_functions: check_aliasing::select_monitor(
                    queries.kani_functions().clone(),
                    check_aliasing::watched_monitor(queries),
                ),
                alarm_loop_head: Default::default(),
                loop_ghost_locals: vec![],
                loop_scoped_locals: vec![],
                checks_state_locals: vec![],
                skip_panic_only: check_aliasing::panic_shortcut_enabled(
                    queries,
                    unit,
                    panic_not_failure,
                ),
                panic_only_cache: HashMap::new(),
                watched: check_aliasing::watched_monitor(queries),
                alarm_stub_labels: stub_labels.clone(),
                footprints,
                footprint_unchecked: check_aliasing::footprint_unchecked(tcx, queries, unit),
                footprints_ungated: check_aliasing::footprints_ungated(queries),
                panic_not_failure,
                value_checks: check_aliasing::value_checks(queries),
                footprint_gate: CheckType::new_footprint_check(queries, true),
                footprint_conditional: CheckType::new_footprint_check(queries, false),
                loop_bindings: vec![],
                loop_contracts: check_aliasing::loop_contracts_enabled(queries),
                replaces_bodies: check_aliasing::unit_replaces_bodies(unit),
                contracts_original: check_aliasing::contracts_run_original(tcx, queries, unit),
                read_only_cache: HashMap::new(),
            },
        );
        transformer.add_pass(queries, IntrinsicGeneratorPass::new(unsupported_check_type, queries));
        transformer.add_pass(queries, LoopContractPass::new(tcx, queries, unit));
        transformer.add_pass(queries, RustcIntrinsicsPass::new(queries, tcx, &unit.stubs));
        transformer
    }

    /// Equivalent to `body()`, but avoids cloning the returned `Body`.
    pub fn body_ref(&mut self, tcx: TyCtxt, instance: Instance) -> &Body {
        &self
            .cache
            .entry(instance)
            .or_insert_with(|| {
                // Transform and add to the cache if there's no existing entry.
                let mut body = instance_body(tcx, instance).unwrap_or_else(|| {
                    panic!("expected a body for instance `{}`", instance.name())
                });

                let mut modified = false;
                let mut body_source = instance;
                // The loop modifies bindings that earlier passes found in this body.
                let mut bindings: Vec<(Local, Instance)> = vec![];
                for pass in self.stub_passes.iter_mut().chain(self.inst_passes.iter_mut()) {
                    let transform_instance = pass.transform_instance(instance, body_source);
                    pass.note_loop_modifies_bindings(&bindings);
                    let result = pass.transform(tcx, body, transform_instance);
                    if let Some(source) = pass.take_body_source() {
                        body_source = source;
                    }
                    modified |= result.0;
                    body = result.1;
                    // Several passes may add locals to the same loop.
                    for (register_fn, locals) in pass.take_generated_loop_modifies() {
                        self.generated_loop_modifies
                            .entry((instance, register_fn))
                            .or_default()
                            .extend(locals);
                    }
                    self.alarm_loop_head |= pass.take_alarm_loop_head();
                    let scoped = pass.take_loop_scoped_locals();
                    if !scoped.is_empty() {
                        self.loop_scoped_locals.entry(instance).or_default().extend(scoped);
                    }
                    let state = pass.take_checks_state_locals();
                    if !state.is_empty() {
                        self.checks_state_locals.entry(instance).or_default().extend(state);
                    }
                    let taken = pass.take_loop_modifies_bindings();
                    bindings.extend(taken.iter().copied());
                    self.loop_modifies_bindings.extend(
                        taken
                            .into_iter()
                            .map(|(binding, register_fn)| ((instance, binding), register_fn)),
                    );
                }

                TransformationResult(body, modified)
            })
            .0
    }

    /// The locals of the transformed body of `instance` that codegen adds to the loop modifies
    /// clause written by the user for the loop whose latch calls the register function
    /// `register_fn`. The body of `instance` must have been transformed already.
    pub fn generated_loop_modifies(&self, instance: Instance, register_fn: Instance) -> &[Local] {
        self.generated_loop_modifies.get(&(instance, register_fn)).map_or(&[], Vec::as_slice)
    }

    /// Whether codegen declares `local` of the transformed body of `instance` again at each
    /// `StorageLive` of it (see [TransformPass::take_loop_scoped_locals]).
    pub fn is_loop_scoped_local(&self, instance: Instance, local: Local) -> bool {
        self.loop_scoped_locals.get(&instance).is_some_and(|locals| locals.contains(&local))
    }

    /// The locals of the transformed body of `instance` that hold only the state of Kani's checks
    /// (see [TransformPass::take_checks_state_locals]).
    pub fn checks_state_locals(&self, instance: Instance) -> Option<&HashSet<Local>> {
        self.checks_state_locals.get(&instance)
    }

    /// The instance of the register function of the loop whose loop modifies clause is the
    /// `kani_loop_modifies` binding `binding` of the transformed body of `instance`, if the
    /// binding belongs to a loop with a loop contract.
    pub fn loop_of_modifies_binding(&self, instance: Instance, binding: Local) -> Option<Instance> {
        self.loop_modifies_bindings.get(&(instance, binding)).copied()
    }

    /// The body of `instance` for a quantifier's predicate, which Kani encodes by its value: the
    /// program does not run it, so the passes that only instrument the program's executions (see
    /// [TransformPass::instruments_executions_only]) are left out, and the others run as for
    /// [Self::body]. They run on copies, so that their state stays the one of the program's bodies.
    /// `None` if the body has a loop contract, whose codegen reads data that the passes record for
    /// the program's body.
    pub fn quantifier_body(&mut self, tcx: TyCtxt, instance: Instance) -> Option<Body> {
        if let Some(body) = self.quantifier_cache.get(&instance) {
            return body.clone();
        }
        // The program's body records the loop contracts of `instance`, if any.
        self.body_ref(tcx, instance);
        let has_loop_contract = self.generated_loop_modifies.keys().any(|(i, _)| *i == instance)
            || self.loop_modifies_bindings.keys().any(|(i, _)| *i == instance);
        let body = (!has_loop_contract).then(|| {
            let mut body = instance_body(tcx, instance)
                .unwrap_or_else(|| panic!("expected a body for instance `{}`", instance.name()));
            let mut body_source = instance;
            let passes = self.stub_passes.iter().chain(self.inst_passes.iter());
            for mut pass in passes.filter(|pass| !pass.instruments_executions_only()).cloned() {
                let transform_instance = pass.transform_instance(instance, body_source);
                body = pass.transform(tcx, body, transform_instance).1;
                if let Some(source) = pass.take_body_source() {
                    body_source = source;
                }
            }
            body
        });
        self.quantifier_cache.insert(instance, body.clone());
        body
    }

    /// The code that runs while a contract clause is evaluated, once the global passes ran.
    pub fn clause_code(&self) -> &ClauseCode {
        &self.clause_code
    }

    /// The body of `instance` for the copy that loop invariants call (`declare_invariant_copies`
    /// in codegen): its body for quantifier predicates ([Self::quantifier_body]), without the
    /// instrumentation of the program's executions, and with that of the clause effect check if
    /// the function's own body has it for the whole function (clause code, see
    /// [clause_effects::ClauseState::instruments_copy]), since an invariant is a clause.
    pub fn invariant_copy_body(&mut self, tcx: TyCtxt, instance: Instance) -> Option<Body> {
        let body = self.quantifier_body(tcx, instance)?;
        match &self.clause_pass {
            Some(pass) if self.clause_state.instruments_copy(instance) => {
                Some(pass.instrument_copy(tcx, body))
            }
            _ => Some(body),
        }
    }

    /// Retrieve the body of an instance. This does not apply global passes, but will retrieve the
    /// body after global passes running if they were previously applied.
    ///
    /// Note that this assumes that the instance does have a body since existing consumers already
    /// assume that. Use `instance.has_body()` to check if an instance has a body.
    pub fn body(&mut self, tcx: TyCtxt, instance: Instance) -> Body {
        self.body_ref(tcx, instance).clone()
    }

    fn add_pass<P: ClonableTransformPass + 'static>(&mut self, query_db: &QueryDb, pass: P) {
        if pass.is_enabled(query_db) {
            match P::transformation_type() {
                TransformationType::Instrumentation => self.inst_passes.push(Box::new(pass)),
                TransformationType::Stubbing => self.stub_passes.push(Box::new(pass)),
            }
        }
    }
}

/// The type of transformation that a pass may perform.
#[derive(Copy, Clone, Debug, Eq, PartialEq, Hash)]
pub(crate) enum TransformationType {
    /// Should only add assertion checks to ensure the program is correct.
    Instrumentation,
    /// Apply some sort of stubbing.
    Stubbing,
}

/// A trait to represent transformation passes that can be used to modify the body of a function.
pub(crate) trait TransformPass: Debug {
    /// The type of transformation that this pass implements.
    fn transformation_type() -> TransformationType
    where
        Self: Sized;

    fn is_enabled(&self, query_db: &QueryDb) -> bool
    where
        Self: Sized;

    /// Run a transformation pass in the function body.
    fn transform(&mut self, tcx: TyCtxt, body: Body, instance: Instance) -> (bool, Body);

    /// Select the instance whose attributes apply to this pass. `body_source` identifies the
    /// resolved ordinary stub supplying the body when a replacement has been applied.
    fn transform_instance(&self, instance: Instance, _body_source: Instance) -> Instance {
        instance
    }

    /// Take the source instance of a successfully replaced body.
    fn take_body_source(&mut self) -> Option<Instance> {
        None
    }

    /// Take the locals that codegen must add to the loop modifies clause of the loops of the body
    /// that this pass last transformed, by the instance of the register function that each
    /// loop latch calls. See `LoopContractPass::add_generated_loop_modifies`.
    fn take_generated_loop_modifies(&mut self) -> Vec<(Instance, Vec<Local>)> {
        Vec::new()
    }

    /// Take whether the bodies this pass transformed since the last call run a loop head of the
    /// aliasing checks (see `AliasingPass::alarm_loop_head`).
    fn take_alarm_loop_head(&mut self) -> bool {
        false
    }

    /// Take the `kani_loop_modifies` bindings of the loops of the body that this pass last
    /// transformed, with the instance of the register function of their loop. See
    /// `LoopContractPass::find_loop_modifies_bindings`.
    fn take_loop_modifies_bindings(&mut self) -> Vec<(Local, Instance)> {
        Vec::new()
    }

    /// Before this pass transforms a body: the `kani_loop_modifies` bindings that earlier passes
    /// found in it (`take_loop_modifies_bindings`), with the register function of their loop.
    fn note_loop_modifies_bindings(&mut self, _bindings: &[(Local, Instance)]) {}

    /// Take the locals of the body that this pass last transformed that codegen must declare
    /// again at each `StorageLive` of them, instead of only once at the function's entry: the
    /// aliasing checks' locals that a loop with a contract writes, made live at the loop's head,
    /// so that the loop's contract instrumentation sees them as the loop's own (see
    /// `AliasingPass::scope_loop_ghost_locals`).
    fn take_loop_scoped_locals(&mut self) -> Vec<Local> {
        Vec::new()
    }

    /// Take the locals that this pass added to the body that it last transformed and that hold
    /// only the state of its checks, never a value of the program: the clause effect check
    /// (`ClauseEffectPass`) takes a write to one of them in a clause for no effect of the clause
    /// on the program (e.g. the aliasing checks' tags of a reference that a clause creates).
    fn take_checks_state_locals(&mut self) -> Vec<Local> {
        Vec::new()
    }

    /// Whether this pass only instruments the executions of the program, so that it must not
    /// transform code that the program does not run, such as the bodies that encode a quantifier's
    /// predicate (see [BodyTransformation::quantifier_body]).
    fn instruments_executions_only(&self) -> bool {
        false
    }
}

/// A trait to represent transformation passes that operate on the whole codegen unit.
pub(crate) trait GlobalPass: Debug {
    fn is_enabled(&self, query_db: &QueryDb) -> bool
    where
        Self: Sized;

    /// Run a transformation pass on the whole codegen unit, returning a bool
    /// for whether modifications were made to the MIR that could affect reachability.
    fn transform(
        &mut self,
        tcx: TyCtxt,
        call_graph: &CallGraph,
        starting_items: &[MonoItem],
        instances: Vec<Instance>,
        transformer: &mut BodyTransformation,
    ) -> bool;
}

#[derive(Clone, Debug)]
/// The [Body] resulting from applying all transformations, and a bool marking
/// whether any of the transformations modified the body.
struct TransformationResult(Body, bool);

#[allow(dead_code)]
impl TransformationResult {
    pub fn has_been_modified(&self) -> bool {
        self.1
    }
}

#[derive(Clone)]
pub struct GlobalPasses {
    /// The passes that operate on the whole codegen unit, they run after all previous passes are
    /// done.
    global_passes: Vec<Box<dyn ClonableGlobalPass>>,
}

impl GlobalPasses {
    pub fn new(queries: &QueryDb, tcx: TyCtxt) -> Self {
        let mut global_passes = GlobalPasses { global_passes: vec![] };
        global_passes.add_global_pass(
            queries,
            DelayedUbPass::new(
                CheckType::new_safety_check_assert_assume(queries),
                CheckType::new_unsupported_check_assert_assume_false(queries),
                queries,
            ),
        );
        global_passes.add_global_pass(
            queries,
            check_aliasing::WatchedUnitPass { kani_functions: queries.kani_functions().clone() },
        );
        // After the passes that add instrumentation, so that it checks their code too.
        global_passes.add_global_pass(queries, ClauseEffectPass::new(queries));
        global_passes.add_global_pass(queries, DumpMirPass::new(tcx));
        global_passes
    }

    fn add_global_pass<P: ClonableGlobalPass + 'static>(&mut self, query_db: &QueryDb, pass: P) {
        if pass.is_enabled(query_db) {
            self.global_passes.push(Box::new(pass))
        }
    }

    /// Run all global passes and store the results in a cache that can later be queried by `body`.
    /// Returns a boolean for if a pass has modified the MIR bodies.
    pub fn run_global_passes(
        &mut self,
        transformer: &mut BodyTransformation,
        tcx: TyCtxt,
        starting_items: &[MonoItem],
        instances: Vec<Instance>,
        call_graph: CallGraph,
    ) -> bool {
        let mut modified = false;
        for global_pass in &mut self.global_passes {
            modified |= global_pass.transform(
                tcx,
                &call_graph,
                starting_items,
                instances.clone(),
                transformer,
            );
        }
        modified
    }
}

mod clone {
    //! This is all just machinery to implement `Clone` for a `Box<dyn TransformPass + Clone>`.
    //!
    //! To avoid circular reasoning, we use two traits that can each clone into a dyn of the other, and since
    //! we set both up to have blanket implementations for all `T: TransformPass + Clone`, the compiler pieces them together properly
    //! and we can implement `Clone` directly using the pair!

    /// Builds a new dyn compatible wrapper trait that's essentially equivalent to extending
    /// `$extends` with `Clone`. Requires an ident for an intermediate trait for avoiding cycles
    /// in the implementation.
    macro_rules! implement_clone {
        ($new_trait_name: ident, $intermediate_trait_name: ident, $extends: path) => {
            #[allow(private_interfaces)]
            pub(crate) trait $new_trait_name: $extends {
                fn clone_there(&self) -> Box<dyn $intermediate_trait_name>;
            }

            impl Clone for Box<dyn $new_trait_name> {
                fn clone(&self) -> Self {
                    self.clone_there().clone_back()
                }
            }

            #[allow(private_interfaces)]
            impl<T: $extends + Clone + 'static> $new_trait_name for T {
                fn clone_there(&self) -> Box<dyn $intermediate_trait_name> {
                    Box::new(self.clone())
                }
            }

            trait $intermediate_trait_name {
                fn clone_back(&self) -> Box<dyn $new_trait_name>;
            }

            impl<T: $extends + Clone + 'static> $intermediate_trait_name for T {
                fn clone_back(&self) -> Box<dyn $new_trait_name> {
                    Box::new(self.clone())
                }
            }
        };
    }

    implement_clone!(
        ClonableTransformPass,
        ClonableTransformPassMid,
        crate::kani_middle::transform::TransformPass
    );
    implement_clone!(
        ClonableGlobalPass,
        ClonableGlobalPassMid,
        crate::kani_middle::transform::GlobalPass
    );
}
