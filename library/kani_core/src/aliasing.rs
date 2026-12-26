// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Runtime model of the aliasing checks (`-Z aliasing-checks`).
//!
//! The rules are Tree Borrows' rules at one memory location, restricted to what the
//! documentation lists; their transition core is `kani_aliasing_monitor!`
//! (`aliasing_monitor.rs`), which is verified with Verus. This module holds the global state,
//! turns pointers into the facts the monitor needs (does an access cover the tracked byte, is
//! that byte inside an `UnsafeCell`), passes tags across calls, and reports what the checks
//! cannot decide as unsupported.
//!
//! Like the memory-initialization checks, the state is tracked for a single byte of memory,
//! chosen non-deterministically for each harness: if some byte is accessed in a way the rules
//! reject, there is a choice that tracks that byte. The compiler inserts calls to the functions
//! below; see `kani_middle::transform::check_aliasing`. It does not instrument any function of
//! this module.

// Definitions in this module are not meant to be visible to the end user, only the compiler.
#![allow(dead_code)]

#[macro_export]
#[allow(clippy::crate_in_macro_def)]
macro_rules! kani_aliasing {
    ($core:tt) => {
        use $core::marker::MetaSized;

        kani_core::kani_aliasing_monitor!();

        /// Number of pointers in the arguments, and in the returned value, of a direct call
        /// whose tags are passed between caller and callee.
        const MAX_ARG_TAGS: usize = 8;
        const MAX_RET_TAGS: usize = 8;
        // The array fields of `CallState` spell these lengths as literals: with
        // `generic_const_exprs`, which the `kani` crate enables, a named constant there makes
        // rustc ICE when another crate computes the layout of `CALL_STATE`
        // (tests/script-based-pre/kani_lib_dep).
        const _: () = assert!(MAX_ARG_TAGS == 8 && MAX_RET_TAGS == 8);

        // The failure of an access to, or a reference to, an unsized place whose size the checks
        // cannot compute: its metadata is invalid (the size exceeds `isize::MAX`, which Miri
        // reports as undefined behavior) or its type ends in an `extern type` (Miri then uses the
        // size of the known prefix). Taking the size as 0 would skip the event. A literal at each
        // use: the `unsupported` hook needs a constant message.
        macro_rules! unknown_size {
            () => {
                super::unsupported(
                    "Kani's aliasing checks do not support an access to, or a reference to, an \
                     unsized place whose size they cannot compute (invalid metadata or an \
                     `extern type`)",
                )
            };
        }

        /// What `aliasing_new_borrow_bytes` returns for a protected reference it cannot create
        /// at the tracked byte (see there). The compiler fails at it as unsupported, so it never
        /// becomes the value of a tag; like the unknown tag, it is no tag the monitor knows.
        const UNMODELED_TAG: u8 = u8::MAX - 2;
        const _: () = assert!(UNMODELED_TAG >= MAX_TAGS && UNMODELED_TAG < EXPOSED_TAG);

        // The functions below that are not generic are exported as `__VERIFIER_kani_aliasing_*`,
        // like the monitor's (see `kani_aliasing_monitor!`): CBMC's contract instrumentation does
        // not instrument them, so a function contract's `modifies` check is not threaded through
        // the instrumentation of every access. They only write the two statics below.

        /// The monitor's state for the tracked byte.
        // Contracts' `modifies` checks must let the instrumentation write this state; the
        // compiler finds it by this marker.
        #[kanitool::fn_marker = "KaniAliasingState"]
        static mut ALIASING_STATE: MonitorState = monitor_new();

        /// Tags passed across calls. A caller records the tags of the pointers in the arguments
        /// of a call, keyed by the callee (for a direct call), the trait method (for a call
        /// through `dyn`) or the address of the function called (for a call through a function
        /// pointer); the callee records the tags in the value it returns, keyed by itself.
        struct CallState {
            call_callee: u64,
            /// For a call through a function pointer, the key of the signature of the pointer's
            /// type (never 0), and `call_callee` is the address called; 0 for other calls.
            call_sig: u64,
            call_tags: [u8; 8],
            ret_callee: u64,
            /// The trait method the function that returned implements, for calls through `dyn`.
            ret_method: u64,
            /// The address of the function that returned, for calls through function pointers
            /// (0 if the checks cannot name it).
            ret_addr: u64,
            /// The key of that function's signature (0 if the checks cannot name it).
            ret_sig: u64,
            ret_tags: [u8; 8],
            /// Incremented when memory may have been written without instrumentation: it is
            /// part of every object's epoch.
            generation: u8,
            /// How many specifications (loop invariants, contract clauses) are being evaluated:
            /// they are not part of the program's execution, so they neither change the state
            /// nor are checked. A depth, since a clause may call a function with contracts.
            spec: u8,
            /// The tags of the loop whose head is being entered that every access of the loop
            /// goes through a descendant of (see `aliasing_loop_roots`).
            loop_common: u64,
            /// The tags exposed through a pointer into the tracked object since they were created:
            /// the only exposed tags that the rules for the tracked byte see (see
            /// `aliasing_expose`).
            tracked_exposed: u64,
            /// The tags of that loop that every write of the loop goes through a descendant of.
            loop_writers: u64,
            /// The tags of that loop that a write of the loop may be local to: the ancestors and
            /// the descendants of the roots it may write through.
            loop_actives: u64,
            /// The tags of that loop that an access of the loop at the tracked byte may be local
            /// to: the ancestors of the roots that reach the tracked byte. Only a local access
            /// initializes a tag, so a protected tag outside them stays as it was there.
            loop_inits: u64,
            /// The objects that start with a large union, which the compiler marks
            /// (`aliasing_union_object`): the first `union_count` of these four. A count above
            /// four means that more were marked than they hold.
            union_object0: usize,
            union_object1: usize,
            union_object2: usize,
            union_object3: usize,
            union_count: u8,
        }

        #[kanitool::fn_marker = "KaniAliasingCallState"]
        static mut CALL_STATE: CallState = CallState {
            call_callee: 0,
            call_sig: 0,
            call_tags: [UNKNOWN_TAG; MAX_ARG_TAGS],
            ret_callee: 0,
            ret_method: 0,
            ret_addr: 0,
            ret_sig: 0,
            ret_tags: [UNKNOWN_TAG; MAX_RET_TAGS],
            generation: 0,
            spec: 0,
            loop_common: 0,
            tracked_exposed: 0,
            loop_writers: 0,
            loop_actives: 0,
            loop_inits: 0,
            union_object0: 0,
            union_object1: 0,
            union_object2: 0,
            union_object3: 0,
            union_count: 0,
        };

        /// Whether a harness's start ran in this execution (`aliasing_run_start`). Excluded from
        /// `--nondet-static` and from a contract's write set with the checks' other statics.
        #[kanitool::fn_marker = "KaniAliasingCallState"]
        static mut RUN_STARTED: bool = false;

        /// The result of a write to read-only memory that no borrow rule forbids (see
        /// `read_only_write`), after the monitors' results and the footprints' (10 to 12).
        const ACCESS_READ_ONLY: u8 = 13;

        /// Whether the tracked byte is in read-only memory (`mem::is_read_only_object` of the
        /// tracked object, which the initialization of either monitor sets): a write to it is
        /// undefined behavior whatever the tag (see `read_only_write`).
        #[kanitool::fn_marker = "KaniAliasingCallState"]
        static mut TRACKED_READ_ONLY: bool = false;

        /// The result of a write to the tracked byte, or of a deallocation of it, whose result by
        /// the borrow rules is `code`: `ACCESS_READ_ONLY` if the tracked byte is in read-only
        /// memory and the rules allow the write (deallocating read-only memory is undefined
        /// behavior too). Miri rejects any write to such memory before its borrow tracker sees it
        /// ("writing to allocN which is read-only"): through a pointer with the root tag of its
        /// target, such as one that a constant or a global's initial data holds, or one derived
        /// from it by a copy or a reborrow, the rules alone allow it. A result that breaks a rule
        /// or that the rules cannot decide stays.
        fn read_only_write(code: u8, is_write: bool) -> u8 {
            let read_only = unsafe { *(&raw const TRACKED_READ_ONLY) };
            if is_write & (code == ACCESS_OK) & read_only { ACCESS_READ_ONLY } else { code }
        }

        /// The start of a harness: the checks' state is initialized once per execution, at the
        /// harness that the run verifies. A harness that the run calls as a function would
        /// initialize it again (a new tracked byte, empty slots, the footprint state's flags
        /// cleared) while memory keeps what ran before it: it fails as unsupported instead. The
        /// compiler emits it at the entry of every harness, before the initialization.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "AliasingRunStartModel"]
        #[unsafe(export_name = "__VERIFIER_kani_aliasing_run_start")]
        fn aliasing_run_start() {
            if unsafe { RUN_STARTED } {
                super::unsupported(
                    "Kani's aliasing checks cannot check a call of a harness from a running \
                     harness: its start would start the checks over",
                );
            }
            unsafe { RUN_STARTED = true };
        }

        // Macros rather than functions: they are used in every entry point, and each call to a
        // function costs CBMC a few steps of symbolic execution.
        macro_rules! state {
            () => {
                unsafe { &mut *(&raw mut ALIASING_STATE) }
            };
        }

        // The call buffer, read and written in place: `calls!(field)` is a copy of a field and
        // `calls!(field = value)` (or `|=`, `&=`) an assignment to it. A reference to the static
        // would come with a check that its address is aligned at every use, which symbolic
        // execution cannot decide, since it does not know the static's address.
        macro_rules! calls {
            ($field:ident) => {
                (unsafe { CALL_STATE.$field })
            };
            ($field:ident $op:tt $value:expr) => {
                unsafe { CALL_STATE.$field $op $value }
            };
        }

        /// Choose the tracked byte.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "AliasingInitializeModel"]
        #[unsafe(export_name = "__VERIFIER_kani_aliasing_aliasing_initialize")]
        fn aliasing_initialize() {
            shadow_decl();
            // `any_raw` is a hook, which the checks do not instrument; `any` is not, and its
            // instrumentation would run the monitor before its state is initialized.
            let obj: usize = super::any_raw();
            monitor_initialize(state!(), obj, super::any_raw());
            unsafe { *(&raw mut TRACKED_READ_ONLY) = super::mem::is_read_only_object(obj) };
            calls!(call_callee = 0);
            calls!(call_sig = 0);
            calls!(ret_callee = 0);
            calls!(ret_addr = 0);
            calls!(ret_sig = 0);
            calls!(generation = 0);
            calls!(spec = 0);
            calls!(tracked_exposed = 0);
            calls!(union_count = 0);
        }

        /// Record in `snapshot` the state where a loop with a contract starts, for
        /// `aliasing_loop_head`.
        #[kanitool::fn_marker = "AliasingLoopEntryModel"]
        #[unsafe(export_name = "__VERIFIER_kani_aliasing_aliasing_loop_entry")]
        fn aliasing_loop_entry(snapshot: *mut MonitorState) {
            if calls!(spec) != 0 {
                return;
            }
            let s = state!();
            // SAFETY: the compiler passes a ghost local of the instrumented function.
            let e = unsafe { &mut *snapshot };
            e.tracked_object_id = s.tracked_object_id;
            e.tracked_offset = s.tracked_offset;
            e.count = s.count;
            e.ancestors = s.ancestors;
            e.main = s.main;
            e.valid = s.valid;
            e.active = s.active;
            e.frozen = s.frozen;
            e.conflicted = s.conflicted;
            e.interior = s.interior;
            e.protected = s.protected;
            e.strong = s.strong;
            e.initialized = s.initialized;
            e.cell = s.cell;
            e.alias = s.alias;
            // The state the rules for the tracked byte see (see `aliasing_expose`), so that
            // `aliasing_loop_head` starts from it.
            let tracked = calls!(tracked_exposed);
            e.exposed = s.exposed & tracked;
            e.unknown_exposed = s.unknown_exposed;
            e.stored = s.stored | (s.exposed & !tracked & !1);
            e.wildcard = s.wildcard;
            e.exposed_values = s.exposed_values;
        }

        /// Start computing, where an iteration of a loop starts, the tags that see only local
        /// accesses in the loop (`aliasing_loop_head`): the common ancestors of the tags that the
        /// loop accesses memory through (its roots, added by `aliasing_loop_root_tag` and
        /// `aliasing_loop_root_object`), the tags that see only local writes: the common
        /// ancestors of the roots it may write through, and the tags a write may be local to:
        /// their ancestors and descendants. `all` if the compiler cannot tell the loop's roots.
        #[kanitool::fn_marker = "AliasingLoopRootsModel"]
        #[unsafe(export_name = "__VERIFIER_kani_aliasing_aliasing_loop_roots")]
        fn aliasing_loop_roots(all: bool) {
            calls!(loop_common = if all { 0 } else { u64::MAX });
            calls!(loop_writers = if all { 0 } else { u64::MAX });
            calls!(loop_actives = if all { u64::MAX } else { 0 });
            calls!(loop_inits = if all { u64::MAX } else { 0 });
        }

        /// The loop accesses memory through descendants of the pointer tagged `tag`, which it does
        /// not change, and may write through them if `is_write`. An access through the unknown
        /// tag stops the execution, so it adds no root; an access through a pointer created
        /// from an integer may be foreign to any tag. Whether every use of the root is exact
        /// (`_exact`) narrows only the watched-tag monitor's roots (`watched_aliasing_loop_root_tag`).
        #[kanitool::fn_marker = "AliasingLoopRootTagModel"]
        #[unsafe(export_name = "__VERIFIER_kani_aliasing_aliasing_loop_root_tag")]
        fn aliasing_loop_root_tag(tag: u8, is_write: bool, _exact: bool) {
            let s = state!();
            if tag == UNKNOWN_TAG {
                return;
            }
            if tag >= s.count {
                calls!(loop_common = 0);
                calls!(loop_writers = 0);
                calls!(loop_actives = u64::MAX);
                calls!(loop_inits = u64::MAX);
                return;
            }
            // Accesses through `tag` act through `monitor_eff(tag)`, the tag itself unless it is a
            // shared reference to a cell's bytes, which no access changes.
            let eff = monitor_eff(s, tag);
            let ancestors = s.ancestors[eff as usize];
            calls!(loop_common &= ancestors);
            // An access through a descendant of `eff` is local to the ancestors of `eff`, and to
            // tags the loop creates, which are dropped at the next head.
            calls!(loop_inits |= ancestors);
            if is_write {
                calls!(loop_writers &= ancestors);
                // A write through a descendant of `eff` is local to the tags on its path from the
                // root: ancestors of `eff`, or descendants, which are created after it.
                calls!(loop_actives |= ancestors | (u64::MAX << eff));
            }
        }

        /// `aliasing_loop_root_tag` for the tag `tag` of the pointer `ptr`, where the head
        /// evaluates the roots: a tag belongs to one allocation, so if `ptr` does not point into
        /// the tracked object, no access through the tag or its descendants reaches the tracked
        /// byte, and the root adds nothing.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "AliasingLoopRootPtrModel"]
        fn aliasing_loop_root_ptr<T: MetaSized>(tag: u8, ptr: *const T, is_write: bool, exact: bool) {
            if super::mem::pointer_object(ptr as *const u8) == state!().tracked_object_id {
                aliasing_loop_root_tag(tag, is_write, exact);
            }
        }

        /// `aliasing_loop_root_ptr` for the tag `tag` of the reference `ptr`, or of a raw pointer
        /// whose uses in the loop all access its pointee: the root counts only if the tracked byte
        /// is one of its pointee's. Tree Borrows lets pointers derived from the reference reach
        /// bytes outside its pointee, but an iteration that changes a slot this way fails the check
        /// where it ends (`aliasing_loop_latch`), which checks what the head assumed from the
        /// roots: two disjoint halves of one array, written in one loop, then keep each other's
        /// slots.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "AliasingLoopRootRangeModel"]
        fn aliasing_loop_root_range<T: MetaSized>(
            tag: u8,
            ptr: *const T,
            is_write: bool,
            exact: bool,
        ) {
            let thin = ptr as *const u8;
            let obj = super::mem::pointer_object(thin);
            let covers = match super::mem::checked_size_of_raw(ptr) {
                Some(size) => monitor_covers(state!(), obj, super::mem::pointer_offset(thin), size),
                None => obj == state!().tracked_object_id,
            };
            if covers {
                aliasing_loop_root_tag(tag, is_write, exact);
            }
        }

        /// The loop accesses the `size` bytes at `ptr` directly (through the root tag of their
        /// allocation), and may write them if `is_write`: if they contain the tracked byte, only
        /// the root sees local accesses (and, for a write, local writes, which may be local to
        /// any tag: every tag descends from the root).
        #[kanitool::fn_marker = "AliasingLoopRootObjectModel"]
        #[unsafe(export_name = "__VERIFIER_kani_aliasing_aliasing_loop_root_object")]
        fn aliasing_loop_root_object(ptr: *const u8, size: usize, is_write: bool) {
            let obj = super::mem::pointer_object(ptr);
            let offset = super::mem::pointer_offset(ptr);
            if monitor_covers(state!(), obj, offset, size) {
                calls!(loop_common &= 1);
                if is_write {
                    calls!(loop_writers &= 1);
                    calls!(loop_actives = u64::MAX);
                }
            }
        }

        /// Where an iteration of a loop with a contract starts, after CBMC havocked the loop's
        /// write set: let the state be any state that some number of iterations can reach from
        /// `snapshot`, the state where the loop started. Tree Borrows only moves a tag's
        /// permission down (Reserved, Active, Frozen, Disabled), never changes its parent or its
        /// protector while its protector's function runs, and the tags that an iteration
        /// creates are unreachable at the next one (the compiler resets the tags of the pointers
        /// the loop writes, and the tags stored in memory are forgotten). So the state keeps the
        /// tags of `snapshot` with their tree, cells and protectors, and each tag's permission is
        /// any one at or below its permission in `snapshot`.
        /// The tags that only see local writes (`aliasing_loop_roots`) stay valid if they were:
        /// only a foreign write disables a tag. The tags that no write is local to stay Reserved
        /// if they were, or become Disabled: only a local write makes a Reserved tag Active, and
        /// only an Active one becomes Frozen.
        /// The protected tags no access of the loop at the tracked byte is local to (outside
        /// `loop_inits`) keep their initialization: only a local access initializes a tag.
        /// Returns the roots, the writers' ancestors, the tags writes may be local to and the
        /// tags accesses may be local to that it used, which `aliasing_loop_latch` checks where
        /// the iteration ends.
        /// `outer_inits` is the `inits` of the innermost loop with a contract around this one in
        /// the same function (every tag if none), and bounds this loop's: any mask is sound, as
        /// the latch checks the one the head used, and only the protected tags that were not
        /// initialized where this loop started depend on it, which were protected and not
        /// initialized where the outer loop started too (both in the frame of this function).
        /// Without the bound, the head would let such a tag outside the outer loop's mask become
        /// initialized (an inner root that covers the whole object, such as a raw pointer the
        /// loop offsets), and the outer loop's latch would fail although no access initialized
        /// it; with it, this loop's latch checks the accesses that would.
        #[kanitool::fn_marker = "AliasingLoopHeadModel"]
        #[unsafe(export_name = "__VERIFIER_kani_aliasing_aliasing_loop_head")]
        fn aliasing_loop_head(
            snapshot: *const MonitorState,
            outer_inits: u64,
        ) -> (u64, u64, u64, u64) {
            if calls!(spec) != 0 {
                return (0, 0, 0, 0);
            }
            // SAFETY: the compiler passes the ghost local that `aliasing_loop_entry` wrote.
            let e = unsafe { &*snapshot };
            // Any state in the relation with the one where the loop started (see
            // `monitor_loop_head` and its proof in `verus/aliasing_monitor.rs`), in which the
            // writers that were valid are, and only tags writes may be local to became Active
            // (`lemma_loop_head_sound_reserved`).
            let writers = calls!(loop_writers);
            let actives = calls!(loop_actives);
            let inits = calls!(loop_inits) & outer_inits;
            // Only the protected tags of `inits` may become initialized
            // (`lemma_loop_head_sound_inits`).
            let v = LoopHavoc {
                valid: super::any_raw::<u64>() | writers,
                active: super::any_raw::<u64>() & actives,
                frozen: super::any_raw(),
                conflicted: super::any_raw(),
                initialized: super::any_raw::<u64>() & (inits | !e.protected),
                exposed: super::any_raw(),
                stored: super::any_raw(),
                unknown_exposed: super::any_raw::<u8>() & 1 == 1,
                exposed_values: super::any_raw::<u8>() & 1 == 1,
            };
            let common = calls!(loop_common);
            let ok = monitor_loop_head(state!(), e, common, v);
            // `e` holds the state the rules for the tracked byte see: every exposed tag in it
            // was exposed through the tracked object (see `aliasing_loop_entry`).
            let exposed = state!().exposed;
            calls!(tracked_exposed = exposed);
            super::assume(ok);
            (common, writers, actives, inits)
        }

        /// Where an iteration of a loop with a contract ends, before it jumps back to the head:
        /// whether the roots `common` that `aliasing_loop_head` returned kept their permissions
        /// in `snapshot`, the state where the loop started, the tags of `writers` that were
        /// valid there still are, the tags outside `actives` that were Reserved there are
        /// Reserved or Disabled, and the protected tags outside `inits` that were not
        /// initialized there are not (`monitor_loop_init`). The head's state is complete only for
        /// such iterations (`monitor_loop_latch`, `lemma_loop_latch`, `monitor_loop_valid`,
        /// `monitor_loop_reserved` and `lemma_loop_head_sound_reserved` in
        /// `verus/aliasing_monitor.rs`): the compiler's account of what the loop accesses and
        /// writes, directly or through the functions it calls, decides the roots, the writers and
        /// `actives`, and this checks it. The caller fails as undecided when it is false.
        #[kanitool::fn_marker = "AliasingLoopLatchModel"]
        #[unsafe(export_name = "__VERIFIER_kani_aliasing_aliasing_loop_latch")]
        fn aliasing_loop_latch(
            snapshot: *const MonitorState,
            common: u64,
            writers: u64,
            actives: u64,
            inits: u64,
        ) -> bool {
            if calls!(spec) != 0 {
                return true;
            }
            // SAFETY: the compiler passes the ghost local that `aliasing_loop_entry` wrote.
            let e = unsafe { &*snapshot };
            monitor_loop_latch(state!(), e, common)
                && monitor_loop_valid(state!(), e, writers)
                && monitor_loop_reserved(state!(), e, actives)
                && monitor_loop_init(state!(), e, inits)
        }

        /// Start (`true`) or end (`false`) the evaluation of a specification, such as a loop
        /// invariant, which CBMC evaluates where the loop starts, after it havocs the loop's
        /// write set, and where an iteration ends. Specifications are not part of the program's
        /// execution: while one is evaluated, every function below leaves the state unchanged
        /// and reports nothing.
        #[kanitool::fn_marker = "AliasingSpecModel"]
        #[unsafe(export_name = "__VERIFIER_kani_aliasing_aliasing_spec")]
        pub(crate) fn aliasing_spec(enter: bool) {
            let spec = calls!(spec);
            // Saturating, with intrinsics only (see `aliasing_clear_tags`).
            calls!(
                spec = if enter {
                    if spec == u8::MAX { spec } else { core::intrinsics::wrapping_add(spec, 1) }
                } else if spec == 0 {
                    spec
                } else {
                    core::intrinsics::wrapping_sub(spec, 1)
                }
            );
        }

        /// A function contract replaces a call: whether the checks may skip what the function's
        /// body would have done. Never: a contract describes the values the function reads and
        /// writes, not its Tree Borrows events (its reads, retags, protectors and the accesses
        /// through pointers it does not receive), so the state after the replacement can miss
        /// invalidations that the body performs; and while a specification is evaluated, where
        /// the events are ignored anyway (see `aliasing_spec`), the replacement's assumption of
        /// its postcondition still cuts the executions of the program that runs the
        /// specification. The compiler reports the call as unsupported.
        #[kanitool::fn_marker = "AliasingReplacedCallModel"]
        #[unsafe(export_name = "__VERIFIER_kani_aliasing_aliasing_replaced_call")]
        fn aliasing_replaced_call() -> bool {
            false
        }

        /// The depth of specification mode (`aliasing_spec`), which the clause brackets of the
        /// contract macros must leave as they found it (`Action::SpecBalance`).
        #[kanitool::fn_marker = "AliasingSpecDepthModel"]
        #[unsafe(export_name = "__VERIFIER_kani_aliasing_aliasing_spec_depth")]
        fn aliasing_spec_depth() -> u8 {
            calls!(spec)
        }

        /// Access `size` bytes at offset `offset` of object `obj` through `tag`. Return
        /// `ACCESS_OK` or the rule the access breaks.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "AliasingAccessBytesModel"]
        #[unsafe(export_name = "__VERIFIER_kani_aliasing_aliasing_access_bytes")]
        fn aliasing_access_bytes(
            tag: u8,
            obj: usize,
            offset: usize,
            size: usize,
            is_write: bool,
        ) -> u8 {
            // Specifications (loop invariants) do not change the state: see `aliasing_spec`.
            if calls!(spec) != 0 {
                return ACCESS_OK;
            }
            let s = state!();
            if !monitor_covers(s, obj, offset, size) {
                return ACCESS_OK;
            }
            if !s.exposed_values {
                let code = if tag < s.count {
                    monitor_access(s, tag, is_write)
                } else {
                    ACCESS_UNKNOWN_TAG
                };
                return read_only_write(code, is_write);
            }
            // Pointers created from integers may exist: the access may choose among, or be
            // foreign to, the exposed tags, which must be those of the tracked object only
            // (see `aliasing_expose`).
            let all = s.exposed;
            s.exposed = all & calls!(tracked_exposed);
            let code = if tag == EXPOSED_TAG {
                monitor_wildcard_access(s, is_write)
            } else if tag < s.count {
                monitor_access(s, tag, is_write)
            } else {
                ACCESS_UNKNOWN_TAG
            };
            s.exposed = all;
            read_only_write(code, is_write)
        }

        // Tags of pointers stored in memory live in CBMC's shadow memory, through the hooks
        // below, which the compiler lowers to `__CPROVER_field_decl_*`, `__CPROVER_set_field`
        // (on every byte of a word) and `__CPROVER_get_field` (the maximum over its bytes).
        // Fields are 8 bits per byte. A store records, on every byte of the pointer's first word,
        // its tag plus one and the epoch of the object that holds it, each with its complement,
        // so that a load sees whether all bytes hold the same ones (the maximum of a value and
        // the maximum of its complement only agree then). Every other write to memory sets the
        // tag's complement to all ones on the words it overlaps, which no load accepts. Copy
        // intrinsics, and writes of large values, bump the epoch of the object they write, kept
        // on its first word, or the generation if that object starts with a large union (see
        // `aliasing_union_object`). A load accepts the tag only if all of this checks out;
        // otherwise the tag is unknown. The words of a global object start with the root tag
        // recorded at epoch 0 (the compiler declares the fields so, `AliasingShadowDecl`): the
        // pointers of a global's initial value point to their targets with their roots. A heap
        // object starts the same way, and its allocation forgets it (the compiler bumps its epoch
        // after the call); a local starts with no tag.
        //
        // This relies on every write to memory being instrumented. Loop contracts (whose
        // assigns CBMC havocs) and C functions write memory without instrumentation: the
        // compiler calls `aliasing_forget_all` where they may, which increments a generation
        // that is part of every object's epoch, or, at a loop whose roots name every object it
        // may write, `aliasing_forget_tags` on each of them (and `aliasing_loop_kept` for the
        // roots whose tags are stored in memory).
        //
        // The models have `__VERIFIER` names so that CBMC's contract instrumentation leaves the
        // shadow-memory built-ins in them alone.

        const FIELD_TAG: u8 = 0;
        const FIELD_TAG_INV: u8 = 1;
        const FIELD_EPOCH_AT: u8 = 2;
        const FIELD_EPOCH_AT_INV: u8 = 3;
        const FIELD_EPOCH: u8 = 4;

        /// Words of memory: the shadow memory of a pointer is that of its first word.
        type Word = *const *const u8;
        const WORD: usize = size_of::<Word>();

        /// Writes of values larger than this many words bump the epoch of the object instead
        /// (`aliasing_clear_tags` clears at most this many words plus one).
        const MAX_CLEARED_WORDS: usize = 8;

        #[kanitool::fn_marker = "AliasingShadowDeclHook"]
        #[inline(never)]
        fn shadow_decl() {}

        /// Set shadow-memory field `field` (a constant) of every byte of the word at `ptr` to
        /// `value`, if the word is inside its object (of the first word of the object for
        /// `FIELD_EPOCH`).
        #[kanitool::fn_marker = "AliasingShadowSetHook"]
        #[inline(never)]
        fn shadow_set(_ptr: *const Word, _field: u8, _value: u8) {}

        /// The maximum of shadow-memory field `field` (a constant) over the bytes of the word at
        /// `ptr`, or 0 if the word is not inside its object.
        #[kanitool::fn_marker = "AliasingShadowGetHook"]
        #[inline(never)]
        fn shadow_get(_ptr: *const Word, _field: u8) -> u8 {
            0
        }

        // The arithmetic of the epochs and of the stored fields is in the watched monitor's file,
        // where Verus checks it (`watched_m::watched_epoch_sum`, `watched_epoch_next`,
        // `watched_tag_record`, `watched_tag_accept`): the forgetting the proof of a footprint
        // relies on at its call's entry and return (`theorem_forget`). Its unknown tag is this one.
        const _: () = assert!(UNKNOWN_TAG == watched_m::WATCHED_UNKNOWN_TAG);

        /// The epoch of the object that holds `slot`: its own epoch plus the generation. Both
        /// only increase, so the sum changes whenever either does, until it saturates.
        #[unsafe(export_name = "__VERIFIER_kani_aliasing_epoch_of")]
        fn epoch_of(slot: *const Word) -> u8 {
            watched_m::watched_epoch_sum(shadow_get(slot, FIELD_EPOCH), calls!(generation))
        }

        /// Memory may have been written without instrumentation: forget every stored tag.
        #[kanitool::fn_marker = "AliasingForgetAllModel"]
        #[unsafe(export_name = "__VERIFIER_kani_aliasing_aliasing_forget_all")]
        fn aliasing_forget_all() {
            // Specifications (loop invariants) do not change the state: see `aliasing_spec`.
            if calls!(spec) != 0 {
                return;
            }
            calls!(generation = watched_m::watched_epoch_next(calls!(generation)));
        }

        /// Forget the tags stored in the words that the `size` bytes at `slot`, just written,
        /// overlap.
        #[kanitool::fn_marker = "AliasingClearTagsModel"]
        #[unsafe(export_name = "__VERIFIER_kani_aliasing_aliasing_clear_tags")]
        fn aliasing_clear_tags(slot: *const u8, size: usize) {
            // Specifications (loop invariants) do not change the state: see `aliasing_spec`.
            if calls!(spec) != 0 {
                return;
            }
            if size == 0 {
                return;
            }
            if size > MAX_CLEARED_WORDS * WORD {
                aliasing_forget_tags(slot);
                return;
            }
            // Written out rather than a loop: the offset may be symbolic, and a loop here would
            // be subject to the harness's unwinding bound.
            let in_word = super::mem::pointer_offset(slot) % WORD;
            // SAFETY: `arith_offset` is the wrapping offset of `<*const u8>::wrapping_sub`, which
            // any offset allows; written with the intrinsic so that the model calls no function
            // that CBMC's contract instrumentation instruments.
            let first = unsafe {
                core::intrinsics::arith_offset(slot, core::intrinsics::wrapping_sub(0, in_word as isize))
            };
            let end = core::intrinsics::wrapping_add(in_word, size);
            clear_word(first, 0, end);
            clear_word(first, 1, end);
            clear_word(first, 2, end);
            clear_word(first, 3, end);
            clear_word(first, 4, end);
            clear_word(first, 5, end);
            clear_word(first, 6, end);
            clear_word(first, 7, end);
            clear_word(first, 8, end);
        }

        /// Forget the tag in word `index` from `first`, if it starts before `end` bytes from
        /// `first`.
        #[unsafe(export_name = "__VERIFIER_kani_aliasing_clear_word")]
        fn clear_word(first: *const u8, index: usize, end: usize) {
            if index * WORD < end {
                // SAFETY: as for `first` (`<*const u8>::wrapping_add`).
                let word = unsafe { core::intrinsics::arith_offset(first, (index * WORD) as isize) };
                shadow_set(word as *const Word, FIELD_TAG_INV, u8::MAX);
            }
        }

        /// The words whose tags a copy keeps (`aliasing_write_tags`): past them, the copy forgets
        /// every tag stored in the object it writes, as a write of a large value does.
        const MAX_COPIED_WORDS: usize = 8;

        /// The number of bytes of `count` values of `size` bytes each, or `usize::MAX` where the
        /// product overflows.
        #[unsafe(export_name = "__VERIFIER_kani_aliasing_copy_bytes")]
        fn copy_bytes(count: usize, size: usize) -> usize {
            let (bytes, overflows) = core::intrinsics::mul_with_overflow(count, size);
            if overflows { usize::MAX } else { bytes }
        }

        /// The tags stored in the first `MAX_COPIED_WORDS` words of the `count` values of type
        /// `T` at `src`, one per byte of the result from the lowest (the unknown tag for a word
        /// past the values), read before a copy of the values or a `realloc` of their block
        /// overwrites them (`aliasing_write_tags`).
        #[kanitool::fn_marker = "AliasingReadTagsModel"]
        fn aliasing_read_tags<T>(src: *const T, count: usize) -> u64 {
            read_tags_bytes(src as *const u8, copy_bytes(count, const { size_of::<T>() }))
        }

        /// `aliasing_read_tags` for `bytes` bytes at `src`.
        #[kanitool::disable_checks(pointer)]
        #[unsafe(export_name = "__VERIFIER_kani_aliasing_read_tags_bytes")]
        fn read_tags_bytes(src: *const u8, bytes: usize) -> u64 {
            // Written out rather than a loop: a loop here would be subject to the harness's
            // unwinding bound.
            read_word_tag(src, 0, bytes)
                | (read_word_tag(src, 1, bytes) << 8)
                | (read_word_tag(src, 2, bytes) << 16)
                | (read_word_tag(src, 3, bytes) << 24)
                | (read_word_tag(src, 4, bytes) << 32)
                | (read_word_tag(src, 5, bytes) << 40)
                | (read_word_tag(src, 6, bytes) << 48)
                | (read_word_tag(src, 7, bytes) << 56)
        }

        /// The tag stored in word `index` from `src` if the `bytes` bytes there hold the whole
        /// word, the unknown tag otherwise.
        #[kanitool::disable_checks(pointer)]
        #[unsafe(export_name = "__VERIFIER_kani_aliasing_read_word_tag")]
        fn read_word_tag(src: *const u8, index: usize, bytes: usize) -> u64 {
            if (index + 1) * WORD <= bytes {
                // SAFETY: as for `clear_word` (`<*const u8>::wrapping_add`).
                let word = unsafe { core::intrinsics::arith_offset(src, (index * WORD) as isize) };
                aliasing_load_tag(word) as u64
            } else {
                UNKNOWN_TAG as u64
            }
        }

        /// The `count` values of type `T` at `src` were copied to `dst` (`from_copy`), or a
        /// `realloc` moved the first `count` bytes of a block to `dst` (`!from_copy`, `T` is
        /// `u8`, `src` unused): store `tags` (`aliasing_read_tags` of the source, before) in the
        /// words they were read from, as copying bytes keeps the provenance of the pointers in
        /// them. A copy of a range onto itself changes no byte and no tag. Where the source and
        /// the destination are not both at the start of a word, the copied words forget their
        /// tags, as a write of other bytes does; so does the last word if the copy ends inside
        /// it, and the whole object past `MAX_COPIED_WORDS` words (before the first words get
        /// their tags).
        #[kanitool::fn_marker = "AliasingWriteTagsModel"]
        fn aliasing_write_tags<T>(
            src: *const T,
            dst: *const T,
            count: usize,
            tags: u64,
            from_copy: bool,
        ) {
            let bytes = copy_bytes(count, const { size_of::<T>() });
            write_tags_bytes(src as *const u8, dst as *const u8, bytes, tags, from_copy, false);
        }

        /// `aliasing_write_tags` for `bytes` bytes, with the watched-tag monitor's store if
        /// `watched`.
        #[kanitool::disable_checks(pointer)]
        #[unsafe(export_name = "__VERIFIER_kani_aliasing_write_tags_bytes")]
        fn write_tags_bytes(
            src: *const u8,
            dst: *const u8,
            bytes: usize,
            tags: u64,
            from_copy: bool,
            watched: bool,
        ) {
            // Specifications (loop invariants) do not change the state: see `aliasing_spec`.
            if calls!(spec) != 0 {
                return;
            }
            if bytes == 0 || (from_copy && src == dst) {
                return;
            }
            let src_in_word = if from_copy { super::mem::pointer_offset(src) % WORD } else { 0 };
            if src_in_word != 0 || super::mem::pointer_offset(dst) % WORD != 0 {
                aliasing_clear_tags(dst, bytes);
                return;
            }
            let tail = bytes % WORD;
            if bytes > MAX_COPIED_WORDS * WORD {
                aliasing_forget_tags(dst);
            } else if tail != 0 {
                // SAFETY: as for `clear_word` (`<*const u8>::wrapping_add`).
                let last = unsafe {
                    core::intrinsics::arith_offset(
                        dst,
                        core::intrinsics::wrapping_sub(bytes, tail) as isize,
                    )
                };
                aliasing_clear_tags(last, tail);
            }
            write_word_tag(dst, 0, bytes, tags, watched);
            write_word_tag(dst, 1, bytes, tags, watched);
            write_word_tag(dst, 2, bytes, tags, watched);
            write_word_tag(dst, 3, bytes, tags, watched);
            write_word_tag(dst, 4, bytes, tags, watched);
            write_word_tag(dst, 5, bytes, tags, watched);
            write_word_tag(dst, 6, bytes, tags, watched);
            write_word_tag(dst, 7, bytes, tags, watched);
        }

        /// Store byte `index` of `tags` as the tag of word `index` from `dst`, if the `bytes`
        /// bytes there hold the whole word: as a store of a pointer through a dereference, whose
        /// tag may outlive the function.
        #[kanitool::disable_checks(pointer)]
        #[unsafe(export_name = "__VERIFIER_kani_aliasing_write_word_tag")]
        fn write_word_tag(dst: *const u8, index: usize, bytes: usize, tags: u64, watched: bool) {
            if (index + 1) * WORD <= bytes {
                // SAFETY: as for `clear_word` (`<*const u8>::wrapping_add`).
                let word = unsafe { core::intrinsics::arith_offset(dst, (index * WORD) as isize) };
                let tag = (tags >> (8 * index)) as u8;
                if watched {
                    watched_aliasing_store_tag(true, word, tag, true);
                } else {
                    aliasing_store_tag(true, word, tag, true);
                }
            }
        }

        /// Record `tag` as the tag of the pointer just stored at `slot`, if `enabled` (the
        /// pointer is in the active variant of its enums). If the memory may outlive the current
        /// function (`outlives_frame`), the tag outlives it too; a local of the function dies
        /// with it, and every load from it before then happens while its tags are alive.
        #[kanitool::fn_marker = "AliasingStoreTagModel"]
        #[unsafe(export_name = "__VERIFIER_kani_aliasing_aliasing_store_tag")]
        fn aliasing_store_tag(enabled: bool, slot: *const u8, tag: u8, outlives_frame: bool) {
            // Specifications (loop invariants) do not change the state: see `aliasing_spec`.
            if calls!(spec) != 0 {
                return;
            }
            if !enabled {
                return;
            }
            let slot = slot as *const Word;
            let epoch = epoch_of(slot);
            let (keep, stored) = watched_m::watched_tag_record(tag, epoch);
            if !keep {
                shadow_set(slot, FIELD_TAG_INV, u8::MAX);
                return;
            }
            shadow_set(slot, FIELD_TAG, stored);
            shadow_set(slot, FIELD_TAG_INV, !stored);
            shadow_set(slot, FIELD_EPOCH_AT, epoch);
            shadow_set(slot, FIELD_EPOCH_AT_INV, !epoch);
            // The root tag is no frame's to drop (`monitor_return` reads the stored bits of the
            // tags of the returning frame only, which start at 1), so recording it would only
            // make the stored bits differ between program paths that store the root's pointer
            // and those that do not.
            if outlives_frame && tag != ROOT_TAG {
                monitor_store(state!(), tag);
            }
        }

        /// The tag of the pointer stored at `slot`.
        #[kanitool::fn_marker = "AliasingLoadTagModel"]
        #[unsafe(export_name = "__VERIFIER_kani_aliasing_aliasing_load_tag")]
        fn aliasing_load_tag(slot: *const u8) -> u8 {
            let slot = slot as *const Word;
            watched_m::watched_tag_accept(
                shadow_get(slot, FIELD_TAG),
                shadow_get(slot, FIELD_TAG_INV),
                shadow_get(slot, FIELD_EPOCH_AT),
                shadow_get(slot, FIELD_EPOCH_AT_INV),
                epoch_of(slot),
            )
        }

        /// The bytes of the object `ptr` points into were written without their tags (by a copy
        /// intrinsic, or a write of a large value), or the head of a loop with a contract forgets
        /// what the loop may write: forget the tags stored in it. The object may be a local whose
        /// storage ended (a head forgets the locals in memory that its loop changes directly,
        /// storage markers included), which keeps its object and shadow memory: the model adds no
        /// pointer check of its own.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "AliasingForgetTagsModel"]
        #[unsafe(export_name = "__VERIFIER_kani_aliasing_aliasing_forget_tags")]
        fn aliasing_forget_tags(ptr: *const u8) {
            // Specifications (loop invariants) do not change the state: see `aliasing_spec`.
            if calls!(spec) != 0 {
                return;
            }
            // An object that starts with a large union forgets every stored tag instead (see
            // `aliasing_union_object`): more tags become unknown, never fewer.
            if is_union_object(super::mem::pointer_object(ptr)) {
                aliasing_forget_all();
                return;
            }
            let epoch = shadow_get(ptr as *const Word, FIELD_EPOCH);
            let next = watched_m::watched_epoch_next(epoch);
            if next != epoch {
                shadow_set(ptr as *const Word, FIELD_EPOCH, next);
            }
        }

        /// The epoch of the object that holds `slot` (`epoch_of`), where the head of a loop with
        /// a contract starts forgetting the objects the loop may write (see
        /// `aliasing_loop_kept`).
        #[kanitool::fn_marker = "AliasingLoopEpochModel"]
        #[unsafe(export_name = "__VERIFIER_kani_aliasing_aliasing_loop_epoch")]
        fn aliasing_loop_epoch(slot: *const u8) -> u8 {
            epoch_of(slot as *const Word)
        }

        /// The tag stored at `slot`, in a local's memory, is a written root of a loop with a
        /// contract, and its pointer where the loop starts names the object the head forgets for
        /// it. If the head just forgot the object that holds `slot` (whose epoch was `epoch`), or
        /// that object keeps no tags, the loop may store another pointer at `slot`, into an object
        /// the head does not forget: forget every stored tag.
        #[kanitool::fn_marker = "AliasingLoopKeptModel"]
        #[unsafe(export_name = "__VERIFIER_kani_aliasing_aliasing_loop_kept")]
        fn aliasing_loop_kept(slot: *const u8, epoch: u8) {
            // A saturated epoch (`u8::MAX`, see `watched_m::watched_epoch_sum`) keeps no tags.
            if epoch_of(slot as *const Word) != epoch || epoch == u8::MAX {
                aliasing_forget_all();
            }
        }

        /// The object `ptr` points into, a local whose storage just started, starts with a union
        /// larger than 1 KiB (the compiler's `starts_with_large_union`). CBMC keeps the shadow
        /// memory of an object as a value of the object's type, and setting a field in a union
        /// rewrites the whole union: two `aliasing_forget_tags` take minutes on a 1 KiB union and
        /// more than 15 minutes on a 4 KiB one. So such an object bumps the generation instead of
        /// its epoch. The first four objects are remembered; after more, every object counts as
        /// one.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "AliasingUnionObjectModel"]
        #[unsafe(export_name = "__VERIFIER_kani_aliasing_aliasing_union_object")]
        fn aliasing_union_object(ptr: *const u8) {
            // Specifications (loop invariants) do not change the state: see `aliasing_spec`.
            if calls!(spec) != 0 {
                return;
            }
            let obj = super::mem::pointer_object(ptr);
            if is_union_object(obj) {
                return;
            }
            let count = calls!(union_count);
            if count == 0 {
                calls!(union_object0 = obj);
            } else if count == 1 {
                calls!(union_object1 = obj);
            } else if count == 2 {
                calls!(union_object2 = obj);
            } else if count == 3 {
                calls!(union_object3 = obj);
            }
            if count <= 4 {
                calls!(union_count = core::intrinsics::wrapping_add(count, 1));
            }
        }

        /// Whether object `obj` is one that `aliasing_union_object` marked, or every object
        /// counts as one.
        #[kanitool::disable_checks(pointer)]
        #[unsafe(export_name = "__VERIFIER_kani_aliasing_is_union_object")]
        fn is_union_object(obj: usize) -> bool {
            let count = calls!(union_count);
            count > 4
                || (count > 0 && calls!(union_object0) == obj)
                || (count > 1 && calls!(union_object1) == obj)
                || (count > 2 && calls!(union_object2) == obj)
                || (count > 3 && calls!(union_object3) == obj)
        }

        /// Access the `size_of::<T>()` bytes at `ptr` through `tag`.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "AliasingAccessModel"]
        fn aliasing_access<T>(enabled: bool, tag: u8, ptr: *const T, is_write: bool) -> u8 {
            if !enabled {
                return ACCESS_OK;
            }
            let obj = super::mem::pointer_object(ptr);
            let offset = super::mem::pointer_offset(ptr);
            aliasing_access_bytes(tag, obj, offset, const { size_of::<T>() }, is_write)
        }

        /// Read the `size_of::<T>()` bytes at `ptr` through `tag`, except the bytes in
        /// `cell_mask` (bit `i` is byte `i`): the read that creating a shared reference to a type
        /// with an `UnsafeCell` performs, which does not touch the cell's bytes.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "AliasingReadOutsideCellsModel"]
        fn aliasing_read_outside_cells<T>(
            enabled: bool,
            tag: u8,
            ptr: *const T,
            cell_mask: u64,
        ) -> u8 {
            if !enabled {
                return ACCESS_OK;
            }
            let obj = super::mem::pointer_object(ptr);
            let offset = super::mem::pointer_offset(ptr);
            if in_cell(state!(), obj, offset, const { size_of::<T>() }, cell_mask) {
                return ACCESS_OK;
            }
            aliasing_access_bytes(tag, obj, offset, const { size_of::<T>() }, false)
        }

        /// Access the `size_of_val(ptr)` bytes at `ptr` through `tag`, for an unsized `T`.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "AliasingAccessUnsizedModel"]
        fn aliasing_access_unsized<T: MetaSized>(
            enabled: bool,
            tag: u8,
            ptr: *const T,
            is_write: bool,
        ) -> u8 {
            if !enabled {
                return ACCESS_OK;
            }
            let size = match super::mem::checked_size_of_raw(ptr) {
                Some(size) => size,
                // Specifications (loop invariants) do not access memory: see `aliasing_spec`.
                None if calls!(spec) != 0 => return ACCESS_OK,
                None => unknown_size!(),
            };
            let thin = ptr as *const u8;
            let obj = super::mem::pointer_object(thin);
            let offset = super::mem::pointer_offset(thin);
            aliasing_access_bytes(tag, obj, offset, size, is_write)
        }

        /// The read-only check of an atomic load of a `T` at `ptr` that needs writable memory: one
        /// whose ordering is not `Relaxed`, or that is wider than a pointer (the compiler calls this
        /// for those only, `atomic_load_writable`). Miri rejects such a load on read-only memory
        /// before its borrow tracker sees it ("non-relaxed atomic load operations cannot be
        /// performed on read-only memory", "large atomic load operations ..."), whatever the tag;
        /// its Tree Borrows access stays a read. `ACCESS_READ_ONLY` if `ptr` points into read-only
        /// memory (`mem::is_read_only_object`): the object's answer, which does not depend on the
        /// tracked byte or on the monitor's state.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "AliasingAtomicLoadWritableModel"]
        fn aliasing_atomic_load_writable<T>(ptr: *const T) -> u8 {
            // Specifications (loop invariants, contract clauses) are not checked.
            if calls!(spec) != 0 {
                return ACCESS_OK;
            }
            let obj = super::mem::pointer_object(ptr);
            if super::mem::is_read_only_object(obj) { ACCESS_READ_ONLY } else { ACCESS_OK }
        }

        /// Access `count` values of type `T` at `ptr` through `tag`, as memory intrinsics such as
        /// `copy_nonoverlapping` do.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "AliasingAccessCountModel"]
        fn aliasing_access_count<T>(tag: u8, ptr: *const T, count: usize, is_write: bool) -> u8 {
            let obj = super::mem::pointer_object(ptr);
            let offset = super::mem::pointer_offset(ptr);
            let (size, overflow) = core::intrinsics::mul_with_overflow(count, const { size_of::<T>() });
            let size = if overflow { usize::MAX } else { size };
            aliasing_access_bytes(tag, obj, offset, size, is_write)
        }

        /// Whether the tracked byte is in the `size` bytes at `offset` of `obj` and inside an
        /// `UnsafeCell` of the referent: bit `i` of `cell_mask` is byte `i` of the referent.
        #[unsafe(export_name = "__VERIFIER_kani_aliasing_in_cell")]
        fn in_cell(
            s: &MonitorState,
            obj: usize,
            offset: usize,
            size: usize,
            cell_mask: u64,
        ) -> bool {
            // `cell_mask` is a constant: without cells the answer does not depend on the tracked
            // byte, which keeps the monitor's cell bits concrete for symbolic execution.
            cell_mask != 0 && monitor_covers(s, obj, offset, size) && {
                let index = s.tracked_offset - offset;
                index < 64 && (cell_mask >> index) & 1 != 0
            }
        }

        /// Create a reference to `size` bytes at offset `offset` of object `obj` from a pointer
        /// tagged `parent`, and return its tag. A protected reference is the retag of a reference
        /// argument when a function starts; it stays protected until the function returns. The
        /// tracked byte is inside an `UnsafeCell` of the referent if `cell_mask` says so (bit `i` is
        /// byte `i`) or if `cell_here` is set and the reference covers it.
        ///
        /// The read access that creating a reference performs is checked separately, before.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "AliasingNewBorrowBytesModel"]
        #[allow(clippy::too_many_arguments)]
        #[unsafe(export_name = "__VERIFIER_kani_aliasing_aliasing_new_borrow_bytes")]
        fn aliasing_new_borrow_bytes(
            parent: u8,
            obj: usize,
            offset: usize,
            size: usize,
            cell_mask: u64,
            cell_here: bool,
            freeze: bool,
            is_shared: bool,
            is_protected: bool,
            is_strong: bool,
        ) -> u8 {
            // Specifications (loop invariants) do not change the state: see `aliasing_spec`.
            if calls!(spec) != 0 {
                return UNKNOWN_TAG;
            }
            let s = state!();
            let covers = monitor_covers(s, obj, offset, size);
            // The tracked byte is in a cell if the mask says so, or if the compiler found it in one
            // (`cell_here`, from `aliasing_cell_index`; see `aliasing_new_borrow_cell`).
            let cell = in_cell(s, obj, offset, size, cell_mask) | (cell_here & covers);
            // Out of tags, the monitor gives the new reference the unknown tag, which makes every
            // access through it fail as unsupported. A protector also restricts the accesses
            // through other pointers, though, and the monitor could not check those: when the
            // protector applies at the tracked byte (the reference covers it, outside a shared
            // reference's cells), creating the reference is unsupported.
            if s.count == MAX_TAGS && is_protected && covers && !(is_shared && cell) {
                return UNMODELED_TAG;
            }
            let tag = monitor_new_borrow(
                s,
                parent,
                covers,
                cell,
                freeze,
                is_shared,
                is_protected,
                is_strong,
            );
            // The tag's number may be that of a dropped tag: it was not exposed yet.
            if tag < MAX_TAGS {
                calls!(tracked_exposed &= !(1u64 << tag));
            }
            tag
        }

        /// `aliasing_new_borrow_bytes` for a reference to the `size_of::<T>()` bytes at `ptr`.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "AliasingNewBorrowModel"]
        #[allow(clippy::too_many_arguments)]
        fn aliasing_new_borrow<T>(
            enabled: bool,
            parent: u8,
            ptr: *const T,
            cell_mask: u64,
            freeze: bool,
            is_shared: bool,
            is_protected: bool,
            is_strong: bool,
        ) -> u8 {
            // The pointer is in an enum variant that is not the active one.
            if !enabled {
                return UNKNOWN_TAG;
            }
            let obj = super::mem::pointer_object(ptr);
            let offset = super::mem::pointer_offset(ptr);
            let size = const { size_of::<T>() };
            aliasing_new_borrow_bytes(
                parent,
                obj,
                offset,
                size,
                cell_mask,
                false,
                freeze,
                is_shared,
                is_protected,
                is_strong,
            )
        }

        /// `aliasing_new_borrow_bytes` for a reference to the `size_of_val(ptr)` bytes at `ptr`,
        /// for an unsized `T`.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "AliasingNewBorrowUnsizedModel"]
        fn aliasing_new_borrow_unsized<T: MetaSized>(
            enabled: bool,
            parent: u8,
            ptr: *const T,
            freeze: bool,
            is_shared: bool,
            is_protected: bool,
            is_strong: bool,
        ) -> u8 {
            // The pointer is in an enum variant that is not the active one.
            if !enabled {
                return UNKNOWN_TAG;
            }
            let size = match super::mem::checked_size_of_raw(ptr) {
                Some(size) => size,
                None if calls!(spec) != 0 => return UNKNOWN_TAG,
                None => unknown_size!(),
            };
            let thin = ptr as *const u8;
            let obj = super::mem::pointer_object(thin);
            let offset = super::mem::pointer_offset(thin);
            aliasing_new_borrow_bytes(
                parent,
                obj,
                offset,
                size,
                0,
                false,
                freeze,
                is_shared,
                is_protected,
                is_strong,
            )
        }

        // The `UnsafeCell` bytes of a referent that a 64-byte mask cannot describe: past its first
        // 64 bytes, in a slice, or in the value behind a trait object, whose type only its vtable
        // names. The compiler reads the tracked byte's index in the referent
        // (`aliasing_cell_index`), computes from the referent's type (or, for a trait object, from
        // its vtable: `aliasing_dyn_cells`) whether that byte is inside an `UnsafeCell`, and passes
        // the answer (`cell_here`) to the retag and to its read, which use it only where the
        // reference covers the tracked byte.

        /// The index of the tracked byte in the memory that starts at `ptr`, or `usize::MAX` if the
        /// tracked byte is not in `ptr`'s object or lies before `ptr`.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "AliasingCellIndexModel"]
        fn aliasing_cell_index<T: MetaSized>(ptr: *const T) -> usize {
            let thin = ptr as *const u8;
            let obj = super::mem::pointer_object(thin);
            let offset = super::mem::pointer_offset(thin);
            let s = state!();
            if s.tracked_object_id == obj && s.tracked_offset >= offset {
                core::intrinsics::wrapping_sub(s.tracked_offset, offset)
            } else {
                usize::MAX
            }
        }

        /// `aliasing_new_borrow_bytes` for a reference to the `size_of_val(ptr)` bytes at `ptr`,
        /// whose `UnsafeCell` bytes the compiler located: `cell_here` is whether the tracked byte
        /// is inside one, if the reference covers it.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "AliasingNewBorrowCellModel"]
        #[allow(clippy::too_many_arguments)]
        fn aliasing_new_borrow_cell<T: MetaSized>(
            enabled: bool,
            parent: u8,
            ptr: *const T,
            cell_here: bool,
            freeze: bool,
            is_shared: bool,
            is_protected: bool,
            is_strong: bool,
        ) -> u8 {
            // The pointer is in an enum variant that is not the active one, or the referent's
            // `UnsafeCell` bytes are unknown (a vtable the checks cannot read).
            if !enabled {
                return UNKNOWN_TAG;
            }
            let size = match super::mem::checked_size_of_raw(ptr) {
                Some(size) => size,
                None if calls!(spec) != 0 => return UNKNOWN_TAG,
                None => unknown_size!(),
            };
            let thin = ptr as *const u8;
            let obj = super::mem::pointer_object(thin);
            let offset = super::mem::pointer_offset(thin);
            aliasing_new_borrow_bytes(
                parent,
                obj,
                offset,
                size,
                0,
                cell_here,
                freeze,
                is_shared,
                is_protected,
                is_strong,
            )
        }

        /// Read the `size_of_val(ptr)` bytes at `ptr` through `tag`, except the tracked byte if
        /// it is inside an `UnsafeCell` (`cell_here`, as for `aliasing_new_borrow_cell`): the
        /// read that creating a shared reference performs.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "AliasingReadOutsideCellModel"]
        fn aliasing_read_outside_cell<T: MetaSized>(
            enabled: bool,
            tag: u8,
            ptr: *const T,
            cell_here: bool,
        ) -> u8 {
            if !enabled {
                return ACCESS_OK;
            }
            let size = match super::mem::checked_size_of_raw(ptr) {
                Some(size) => size,
                None if calls!(spec) != 0 => return ACCESS_OK,
                None => unknown_size!(),
            };
            let thin = ptr as *const u8;
            let obj = super::mem::pointer_object(thin);
            let offset = super::mem::pointer_offset(thin);
            if cell_here & monitor_covers(state!(), obj, offset, size) {
                return ACCESS_OK;
            }
            aliasing_access_bytes(tag, obj, offset, size, false)
        }

        /// Whether byte `index` of the value that the trait object `ptr` points to is inside an
        /// `UnsafeCell` of the value's type, which its vtable names: 1 if it is, 0 if it is not,
        /// 2 if the checks cannot tell (not `enabled`: the pointer is in an enum variant that is
        /// not the active one; a vtable they did not build; or a type whose cells they cannot
        /// describe). The compiler replaces calls to it with a call of the function it stores in
        /// each vtable it builds (`AliasingDynCellsHook`); this body is never used.
        #[kanitool::fn_marker = "AliasingDynCellsHook"]
        #[inline(never)]
        fn aliasing_dyn_cells<T: ?Sized>(_enabled: bool, _ptr: *const T, _index: usize) -> u8 {
            2
        }

        /// Deallocate `size` bytes at `ptr`, tagged `tag`.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "AliasingDeallocModel"]
        #[unsafe(export_name = "__VERIFIER_kani_aliasing_aliasing_dealloc")]
        fn aliasing_dealloc(tag: u8, ptr: *const u8, size: usize) -> u8 {
            // Specifications (loop invariants) do not change the state: see `aliasing_spec`.
            if calls!(spec) != 0 {
                return ACCESS_OK;
            }
            let s = state!();
            let obj = super::mem::pointer_object(ptr);
            let offset = super::mem::pointer_offset(ptr);
            if !monitor_covers(s, obj, offset, size) {
                return ACCESS_OK;
            }
            // A deallocation writes through the pointer: of read-only memory, it is undefined
            // behavior whatever the tag (`read_only_write`).
            if !s.exposed_values {
                return read_only_write(monitor_dealloc(s, tag), true);
            }
            // As in `aliasing_access_bytes`: only the tracked object's exposed tags count.
            let all = s.exposed;
            s.exposed = all & calls!(tracked_exposed);
            let code = monitor_dealloc(s, tag);
            s.exposed = all;
            read_only_write(code, true)
        }

        /// Record that the pointer `ptr`, tagged `tag`, was exposed.
        ///
        /// Miri exposes a tag in the tree of the pointer's allocation only (`tb_expose_tag`),
        /// and a pointer created from an integer may only act through the exposed tags of the
        /// allocation it points to. The tags of all allocations share one numbering here, and
        /// tag 0 is the root of every allocation, so the exposure only counts for the tracked
        /// byte (`tracked_exposed`) if `ptr` belongs to the tracked object: CBMC's object of a
        /// pointer is the allocation it was derived from, whatever its offset. A tag other than
        /// the root belongs to one object, since every pointer with it derives from the
        /// reference that created it.
        ///
        /// The monitor still records every exposure of a known tag, so that which tags a
        /// returning function drops (`monitor_return`) does not depend on which object is
        /// tracked, and the number of tags stays concrete for symbolic execution. The rules for
        /// the tracked byte see the monitor's state with `exposed` restricted to
        /// `tracked_exposed`, and the other exposed tags but the root counted as stored: the
        /// accesses, deallocations and protector ends run on that state (the stored tags do not
        /// change them), returns make the same decision on it, and the exposure of a tag of
        /// another object is a store of that tag there, which only keeps it alive. An exposed
        /// pointer with an unknown tag only matters for its own object. The instrumentation also
        /// passes the unknown tag where the storage of a local ends in a loop (see
        /// `Action::StorageEnd` in `check_aliasing.rs`).
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "AliasingExposeModel"]
        #[unsafe(export_name = "__VERIFIER_kani_aliasing_aliasing_expose")]
        fn aliasing_expose(tag: u8, ptr: *const u8) {
            // Specifications (loop invariants) do not change the state: see `aliasing_spec`.
            if calls!(spec) != 0 {
                return;
            }
            let s = state!();
            let tracked = super::mem::pointer_object(ptr) == s.tracked_object_id;
            if tag < s.count {
                // `monitor_expose` marks the tag itself, a `Cell`'s too.
                monitor_expose(s, tag);
                if tracked {
                    calls!(tracked_exposed |= 1u64 << tag);
                }
            } else if tracked {
                monitor_expose(s, tag);
            }
        }

        /// Record the tags of the pointers in the arguments of a call to `callee` (see
        /// `CallState`), in the order the compiler lists them. `sig` is the key of the signature
        /// of a call through a function pointer, whose `callee` is the address called, and 0 for
        /// any other call.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "AliasingPushCallModel"]
        #[allow(clippy::too_many_arguments)]
        #[unsafe(export_name = "__VERIFIER_kani_aliasing_aliasing_push_call")]
        fn aliasing_push_call(
            callee: u64,
            sig: u64,
            tag0: u8,
            tag1: u8,
            tag2: u8,
            tag3: u8,
            tag4: u8,
            tag5: u8,
            tag6: u8,
            tag7: u8,
        ) {
            // Specifications (loop invariants) do not change the state: see `aliasing_spec`.
            if calls!(spec) != 0 {
                return;
            }
            calls!(call_callee = callee);
            calls!(call_sig = sig);
            calls!(call_tags = [tag0, tag1, tag2, tag3, tag4, tag5, tag6, tag7]);
        }

        /// The tag of the `index`-th pointer in the arguments of `callee`, if the pending call is
        /// a direct call to `callee`, a call through `dyn` to the trait method `method` that
        /// `callee` implements (0 if none), or a call through a function pointer to `addr`, the
        /// address of `callee`, at a type with the signature key `sig` of `callee` (both 0 if
        /// the checks cannot name it); the unknown tag otherwise.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "AliasingArgTagModel"]
        #[unsafe(export_name = "__VERIFIER_kani_aliasing_aliasing_arg_tag")]
        fn aliasing_arg_tag(callee: u64, method: u64, addr: u64, sig: u64, index: usize) -> u8 {
            // Specifications (loop invariants) do not change the state: see `aliasing_spec`.
            if calls!(spec) != 0 {
                return UNKNOWN_TAG;
            }
            let pending = calls!(call_callee);
            // The keys of the signatures are constants: symbolic execution decides which kind of
            // call is pending, and compares an address only with an address, of the same
            // function if the call reached it.
            let matched = if calls!(call_sig) != 0 {
                calls!(call_sig) == sig && pending == addr
            } else {
                pending != 0 && (pending == callee || pending == method)
            };
            if matched && index < MAX_ARG_TAGS { calls!(call_tags)[index] } else { UNKNOWN_TAG }
        }

        /// Called once a function has read its argument tags.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "AliasingEndArgsModel"]
        #[unsafe(export_name = "__VERIFIER_kani_aliasing_aliasing_end_args")]
        fn aliasing_end_args() {
            // Specifications (loop invariants) do not change the state: see `aliasing_spec`.
            if calls!(spec) != 0 {
                return;
            }
            calls!(call_callee = 0);
            calls!(call_sig = 0);
        }

        /// The number of tags in use when a function starts, for `aliasing_return`.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "AliasingFrameEnterModel"]
        #[unsafe(export_name = "__VERIFIER_kani_aliasing_aliasing_frame_enter")]
        fn aliasing_frame_enter() -> u8 {
            // Specifications (loop invariants) do not change the state: see `aliasing_spec`.
            if calls!(spec) != 0 {
                return state!().count;
            }
            state!().count
        }

        /// Record the tags of the pointers in the value `callee` returns, and drop the tags
        /// `callee` created that nothing can reach anymore.
        ///
        /// Tags flow through locals, call arguments, returned values, and shadow memory, where
        /// `monitor_store` records the ones that may outlive the function. So once a function
        /// returns, the tags it created (`frame_count..count`) are unreachable, except the ones it
        /// returns or stored, which may need the tags created before them as ancestors.
        ///
        /// `fresh_i` is false only if `tag_i` is not one the function created (below
        /// `frame_count`, or not a tag), which the compiler computes on each program path before
        /// the paths meet at the return (and this function checks): a tag that differs between
        /// paths but is created by none of them then leaves the number of tags kept a constant.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "AliasingReturnModel"]
        #[allow(clippy::too_many_arguments)]
        #[unsafe(export_name = "__VERIFIER_kani_aliasing_aliasing_return")]
        fn aliasing_return(
            callee: u64,
            method: u64,
            addr: u64,
            sig: u64,
            frame_count: u8,
            tag0: u8,
            tag1: u8,
            tag2: u8,
            tag3: u8,
            tag4: u8,
            tag5: u8,
            tag6: u8,
            tag7: u8,
            fresh0: bool,
            fresh1: bool,
            fresh2: bool,
            fresh3: bool,
            fresh4: bool,
            fresh5: bool,
            fresh6: bool,
            fresh7: bool,
        ) {
            // Specifications (loop invariants) do not change the state: see `aliasing_spec`.
            if calls!(spec) != 0 {
                return;
            }
            calls!(ret_callee = callee);
            calls!(ret_method = method);
            calls!(ret_addr = addr);
            calls!(ret_sig = sig);
            calls!(ret_tags = [tag0, tag1, tag2, tag3, tag4, tag5, tag6, tag7]);
            // A function that creates no tags passes `UNKNOWN_TAG` as its frame count: it drops
            // nothing (`monitor_return` keeps every tag then).
            if frame_count > MAX_TAGS {
                return;
            }
            let s = state!();
            // Most returns keep no tag the function created: then every condition checked below
            // holds (no tag lies in `frame_count..count`), and `monitor_return_frame` only writes
            // `count` back (`lemma_return_nothing`). Done here at the cost of one comparison, and
            // still assigning `count`, so that merged paths keep a constant count.
            if s.count == frame_count && frame_count >= 1 {
                s.count = frame_count;
                return;
            }
            // `monitor_return_frame` requires that no tag of the function's frame was dropped
            // before it returns, which the instrumentation maintains (tags are only dropped by
            // the functions that created them, and by the caller of a call for the reference it
            // created for the call). Checked rather than assumed: if it did not hold, the
            // checks could not tell which tags the function created. So is each `fresh_i`.
            // Fails as unsupported, never passes: the return is then not checked.
            // A tag past `MAX_TAGS` is no tag (`count` never exceeds it): tested first, the
            // test is concrete for the unknown tag that a missing pointer passes.
            if !(frame_count >= 1
                && frame_count <= s.count
                && (fresh0 || tag0 >= MAX_TAGS || !(frame_count <= tag0 && tag0 < s.count))
                && (fresh1 || tag1 >= MAX_TAGS || !(frame_count <= tag1 && tag1 < s.count))
                && (fresh2 || tag2 >= MAX_TAGS || !(frame_count <= tag2 && tag2 < s.count))
                && (fresh3 || tag3 >= MAX_TAGS || !(frame_count <= tag3 && tag3 < s.count))
                && (fresh4 || tag4 >= MAX_TAGS || !(frame_count <= tag4 && tag4 < s.count))
                && (fresh5 || tag5 >= MAX_TAGS || !(frame_count <= tag5 && tag5 < s.count))
                && (fresh6 || tag6 >= MAX_TAGS || !(frame_count <= tag6 && tag6 < s.count))
                && (fresh7 || tag7 >= MAX_TAGS || !(frame_count <= tag7 && tag7 < s.count)))
            {
                super::unsupported(
                    "Kani's aliasing checks do not support this return, so they cannot check \
                     it: they lost track of the tags the returning function created",
                );
            }
            // A tag the function did not create is kept whatever it is: `monitor_return_frame`
            // keeps the same tags for it as for the unknown tag (`lemma_return_not_fresh`).
            let kept = [
                if fresh0 { tag0 } else { UNKNOWN_TAG },
                if fresh1 { tag1 } else { UNKNOWN_TAG },
                if fresh2 { tag2 } else { UNKNOWN_TAG },
                if fresh3 { tag3 } else { UNKNOWN_TAG },
                if fresh4 { tag4 } else { UNKNOWN_TAG },
                if fresh5 { tag5 } else { UNKNOWN_TAG },
                if fresh6 { tag6 } else { UNKNOWN_TAG },
                if fresh7 { tag7 } else { UNKNOWN_TAG },
            ];
            monitor_return_frame(s, frame_count, kept);
        }

        /// A reference tagged `tag`, created only to be passed to a call that just returned, is
        /// unreachable unless the callee returned, stored or exposed it. If it is the last tag,
        /// drop it as a returning function drops its own: `monitor_return` keeps it if it is
        /// stored, exposed, or among the tags just returned.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "AliasingDropTagModel"]
        #[unsafe(export_name = "__VERIFIER_kani_aliasing_aliasing_drop_tag")]
        // Plain comparisons: `Range::contains` is instrumented, and calls this function.
        #[allow(clippy::manual_range_contains)]
        fn aliasing_drop_tag(tag: u8) {
            // Specifications (loop invariants) do not change the state: see `aliasing_spec`.
            if calls!(spec) != 0 {
                return;
            }
            let s = state!();
            if tag >= 1 && tag < MAX_TAGS && tag + 1 == s.count {
                monitor_return(s, tag, calls!(ret_tags));
            }
        }

        /// A pointer created from an integer, tagged `EXPOSED_TAG`, now exists.
        #[kanitool::fn_marker = "AliasingNoteExposedModel"]
        #[unsafe(export_name = "__VERIFIER_kani_aliasing_aliasing_note_exposed")]
        fn aliasing_note_exposed() {
            // Specifications (loop invariants) do not change the state: see `aliasing_spec`.
            if calls!(spec) != 0 {
                return;
            }
            monitor_note_exposed(state!());
        }

        /// The protector of the argument tagged `tag` ends, before the function returns.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "AliasingEndProtectorModel"]
        #[unsafe(export_name = "__VERIFIER_kani_aliasing_aliasing_end_protector")]
        fn aliasing_end_protector(tag: u8) -> u8 {
            // Specifications (loop invariants) do not change the state: see `aliasing_spec`.
            if calls!(spec) != 0 {
                return ACCESS_OK;
            }
            let s = state!();
            if !s.exposed_values {
                // No wildcard tree: the exposed tags do not change the access.
                return monitor_end_protector(s, tag);
            }
            // As in `aliasing_access_bytes`: only the tracked object's exposed tags count.
            let all = s.exposed;
            s.exposed = all & calls!(tracked_exposed);
            let code = monitor_end_protector(s, tag);
            s.exposed = all;
            code
        }

        /// The protector of a place passed in place to a callee ends where the call returns:
        /// the end access of `aliasing_end_protector`, and then the tag stops being protected.
        /// Miri protects such a place while the callee's frame runs (see `in_place_protections`
        /// in the compiler). The tag is created in the caller's frame, before the call, so the
        /// callee's `aliasing_return`, which unprotects the tags its own frame created, does not
        /// unprotect it.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "AliasingEndInPlaceProtectorModel"]
        #[unsafe(export_name = "__VERIFIER_kani_aliasing_aliasing_end_in_place_protector")]
        fn aliasing_end_in_place_protector(tag: u8) -> u8 {
            let code = aliasing_end_protector(tag);
            if calls!(spec) != 0 {
                return code;
            }
            let s = state!();
            if tag < s.count {
                let keep = !(1u64 << tag);
                s.protected = s.protected & keep;
                s.strong = s.strong & keep;
                s.conflicted = s.conflicted & keep;
            }
            code
        }

        /// The tag of the `index`-th pointer in the value the call to `callee` (a function, a
        /// trait method called through `dyn`, or, if `sig` is not 0, the address of a function
        /// called through a function pointer at a type with the signature key `sig`) that just
        /// returned produced, if the function that returned recorded it; the unknown tag
        /// otherwise.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "AliasingRetTagModel"]
        #[unsafe(export_name = "__VERIFIER_kani_aliasing_aliasing_ret_tag")]
        fn aliasing_ret_tag(callee: u64, sig: u64, index: usize) -> u8 {
            // Specifications (loop invariants) do not change the state: see `aliasing_spec`.
            if calls!(spec) != 0 {
                return UNKNOWN_TAG;
            }
            // As in `aliasing_arg_tag`: `sig` is a constant.
            let matched = if sig != 0 {
                calls!(ret_sig) == sig && calls!(ret_addr) == callee
            } else {
                callee != 0 && (calls!(ret_callee) == callee || calls!(ret_method) == callee)
            };
            if matched && index < MAX_RET_TAGS { calls!(ret_tags)[index] } else { UNKNOWN_TAG }
        }

        /// Called once a caller has read the tags of a returned value.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "AliasingEndRetModel"]
        #[unsafe(export_name = "__VERIFIER_kani_aliasing_aliasing_end_ret")]
        fn aliasing_end_ret() {
            // Specifications (loop invariants) do not change the state: see `aliasing_spec`.
            if calls!(spec) != 0 {
                return;
            }
            calls!(ret_callee = 0);
            calls!(ret_method = 0);
            calls!(ret_addr = 0);
            calls!(ret_sig = 0);
        }
    };
}
