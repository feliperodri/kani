// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Runtime model of footprint contracts (`#[kani::footprint]`, `-Z aliasing-footprints`) on the
//! watched-tag monitor (`kani_aliasing_watched!`, mask version).
//!
//! A footprint lists a function's accesses through its pointer arguments, in order. It is used on
//! two sides, which the compiler instruments (`kani_middle::transform::check_aliasing`):
//!
//! - **The proof** (`proof_for_contract`). At the top-level call of the target (contract depth 0
//!   to 1), the monitor's state becomes the state of the most general caller (`watched_fp_enter`),
//!   every bit stored in memory is forgotten, and each pointer argument gets any consistent tag
//!   (`watched_fp_havoc_tag`). The function's entry retags and protector ends run in assume
//!   mode: a violation there is a state the footprint excludes, not a failure of the body. At the
//!   start of the check closure, the state is snapshot and the footprint's accesses are applied to
//!   a copy (`watched_fp_sim`); the proof assumes they are allowed (`watched_fp_sim_end`). The
//!   body then runs with every check, and at its end the footprint's state must be at or below the
//!   body's on every slot filled at the snapshot (`watched_fp_check`). After the return, the
//!   rest of the harness is checked (`watched_fp_leave`): where the call left the tracked byte
//!   alone, from the harness's own state, which is restored; elsewhere the state after the call
//!   is not known, and every later event that may access the byte fails as undecided (post
//!   mode). The bits the call stored in memory are forgotten.
//! - **The stub** (`stub_verified`). The function's real entry retags and protector ends run
//!   around the replacement, which replays the footprint's accesses against the caller's state
//!   (`watched_fp_event`), after a placement check (`watched_fp_place`), and ends with a
//!   failing check of its own class: footprint stubs are not proved sound yet (the gate).
//!
//! Everything that cannot be checked this way fails as undecided: calls through function pointers
//! and `dyn` in the proof (the harness chose the callee); accesses through pointers created from
//! integers in the proof and after a stub, and exposures in the proof (footprints describe no
//! exposure); deallocating memory that existed when the target was called (unless a `frees` item
//! lists it); and accesses through pointers whose bits are unknown (any slot may be above them).
//!
//! The macro is expanded in the same module as `kani_aliasing!` and `kani_aliasing_watched!`,
//! after them, and uses their items.

#[macro_export]
#[allow(clippy::crate_in_macro_def)]
macro_rules! kani_aliasing_footprint {
    ($core:tt) => {
        /// The state of footprint contracts.
        pub struct FootprintState {
            /// How many calls of the proof's target are running: 1 inside its top-level call.
            depth: u8,
            /// The monitor's state when the top-level call of the target started, before the
            /// havoc: the harness's own state, restored at the return where the call left the
            /// tracked byte alone (`watched_fp_leave`).
            pre: watched_m::WatchedState,
            /// The proof's harness after the call (`watched_m::FpAfterCall`): whether the top-level
            /// call touched the tracked byte or allocated its object, and whether the harness is
            /// in post mode. Only `FpAfterCall`'s functions read or change it.
            after_call: watched_m::FpAfterCall,
            /// The havoc of the current top-level call chose the harness's own state at `W` and
            /// `T` (`pre`), and each argument's tag the harness's own (`watched_fp_havoc_tag`):
            /// that execution is the harness's, and its assumptions are checked instead
            /// (`fp_real_choice`).
            real_wt: bool,
            real_args: bool,
            /// The harness's state at the tracked byte is not one the havoc of this top-level call
            /// can choose: an earlier call touched the byte (`post` when this call started), or
            /// the state has a wildcard tree, a pointer created from an integer or a lost
            /// protected reference. The call's events there fail as undecided.
            pre_unknown: bool,
            /// Assume mode: an access or protector end that would be undefined behavior is
            /// assumed not to happen instead.
            assume: bool,
            /// A stub has run: wildcard accesses fail as undecided; exposures do not stop the run.
            stubbed: bool,
            /// A stub's checks run: from its start (mark 3) to its gate. Another stub that starts
            /// meanwhile outside specification mode would change their state (the placement
            /// check's, `covered`), and fails closed instead.
            stub_checks: bool,
            /// A stub's keeps run: from the start of its keeps (mark 7) to their end (mark 13).
            /// Another stub that starts meanwhile outside specification mode would change the
            /// kept tags (`sk_tag`, `sk_seen`), and fails closed instead.
            stub_keeps: bool,
            /// The ungated mode (`-Z aliasing-footprints-ungated`).
            ungated: bool,
            /// A pointer into the tracked allocation was exposed before any footprint stub began
            /// (the ungated mode's gate then fails).
            exposed_before_stub: bool,
            /// The slots that the havoc of the top-level call filled: tags of the caller.
            havoc_chosen: u8,
            /// The snapshot of the proof was taken in the current top-level call.
            begun: bool,
            /// The snapshot, at the start of the check closure.
            m1: watched_m::WatchedState,
            /// The snapshot with the footprint's accesses applied.
            sim: watched_m::WatchedState,
            /// An access of the footprint was undefined behavior in `sim`.
            sim_ub: bool,
            /// An access of the footprint could not be decided in `sim`.
            sim_unknown: bool,
            /// The placement check of a stub (`watched_fp_place`): a write of the footprint covers
            /// the tracked byte; an unprotected source covers it (source `p_src` of the footprint);
            /// a second, different source does; the bytes the footprint's sources and ranges span
            /// in the tracked object (`p_min` to `p_max`), the largest alignment among them, and
            /// whether every source pointer in the tracked object is aligned for its pointee.
            p_write: bool,
            p_has: bool,
            p_src: u8,
            p_two: bool,
            p_any: bool,
            p_min: usize,
            p_max: usize,
            p_align: usize,
            p_aligned: bool,
            /// The placement check of the ungated mode, over the pointers of the arguments of a
            /// call that a footprint stub replaces: how many point into the tracked object; whether
            /// all of those are pointers the generated pointer harness generates, with tags of
            /// the allocation's own tree; their span in the object, the largest alignment, whether
            /// each is aligned; whether one could not be found or sized.
            a_count: u8,
            a_generated: bool,
            a_known: bool,
            a_unknown: bool,
            a_min: usize,
            a_max: usize,
            a_align: usize,
            a_aligned: bool,
            /// The verdict of that check for the current call: its placement is one the proof of
            /// the footprint covered (each argument in the tracked object alone in it, or every
            /// one within the window of a generated pointer harness that proves the call's
            /// instantiation).
            covered: bool,
            /// Whether, at the current call, a pointer of its arguments points into the tracked
            /// object and that object is a global of the program (`kani::mem::is_global_object`):
            /// the body can name a global, so its pointers into it need not come from the
            /// arguments, and no proof of the footprint ran such a placement (its pointers are
            /// never into a global). The gate fails closed then (`watched_fp_gate_global_ok`).
            global_hit: bool,
            /// The proof's check that the top-level call of its target has each pointer argument
            /// alone in its allocation, and that allocation no larger than its pointee and the
            /// footprint's ranges through it (the cover of `watched_fp_sep_end`): the objects of
            /// the pointers seen so far, how many, and whether they all pass so far.
            sep_objs: [usize; FP_MAX_SEP],
            sep_n: u8,
            sep_ok: bool,
            /// Those pointers and their pointees' sizes, and whether, at the end of the snapshot of
            /// the top-level call, each allocation started at its pointer and ended where the
            /// pointee or the footprint's last range in it ends (`fp_sep_tight`).
            sep_ptrs: [*const u8; FP_MAX_SEP],
            sep_size: [usize; FP_MAX_SEP],
            sep_tight: bool,
            /// The ends of the footprint's ranges in the proof's top-level call, at the snapshot
            /// (`watched_fp_sim`): for each object (`x_obj`), the largest end in it (`x_end`), how
            /// many objects, and whether there were more than these hold (`x_over`).
            x_obj: [usize; FP_MAX_SEP],
            x_end: [usize; FP_MAX_SEP],
            x_n: u8,
            x_over: bool,
            /// The placement of the pointers that the generated pointer harness made for the call
            /// of the proof's target (`watched_fp_gen_note`): which of them are in its buffer (bit
            /// `i` for the `i`-th), and their offsets there.
            g_in: u8,
            g_off: [usize; FP_MAX_SEP],
            /// The generated pointer harness's buffer (its object) and window, once it made its
            /// pointers for a call of the proof's target (`g_active`), for the extent queries of
            /// Kani's memory predicates (`watched_fp_gen_extent`).
            g_buf: usize,
            g_window: usize,
            g_active: bool,
            /// Where the window starts in the buffer: at its start, or `len - window` bytes in, so
            /// that the window ends where the buffer does (`footprint_gen_buffer`).
            g_lo: usize,
            /// The extent check of a call that a footprint stub replaces (the ungated mode): in
            /// the tracked object, the pointers of the call's arguments (`e_count`, whether the
            /// generated pointer harness makes each and each is aligned, the first `FP_MAX_SEP` of
            /// them in `e_ptrs`) and the bytes that they and the footprint's ranges cover
            /// (`e_min..e_max`, the largest alignment `e_align`), with a pointer to the object's
            /// start (`e_obj`); `e_hidden` if a range there goes through a pointer that is not one
            /// of those. `e_ok` is the result (`watched_fp_extent_end`), which the gate requires.
            e_begun: bool,
            e_ok: bool,
            e_count: u8,
            e_generated: bool,
            e_aligned: bool,
            e_any: bool,
            e_min: usize,
            e_max: usize,
            e_align: usize,
            e_obj: *const u8,
            e_ptrs: [*const u8; FP_MAX_SEP],
            e_hidden: bool,
            /// The objects of all the call's argument pointers, in any allocation (`e_objs`, the
            /// first `FP_MAX_SEP`; `e_all` of them), for the check that at most one allocation
            /// holds two or more of them.
            e_objs: [usize; FP_MAX_SEP],
            e_all: u8,
            /// An unprotected source of the stub's footprint that is not a raw pointer argument of
            /// its own covers the tracked byte: a field of an argument, a static, or an argument of
            /// another type. The placement check's exception for the generated pointer harness does
            /// not apply: that harness places the raw pointer arguments only, and keeps every other
            /// pointer the harness made.
            p_ungenerated: bool,
            /// A `frees` item of the proof's footprint covers the tracked byte: the body may
            /// deallocate it even if it existed when the target was called (`fp_free_undecided`).
            freed: bool,
            /// The keeps of the proof's footprint (`returns` and `stores` items), by number: the
            /// tag of the keep's source at the snapshot, the permission of its first `where`
            /// clause that covers the tracked byte (`WATCHED_FP_PERM_LAZY` if none), and, at the
            /// end of the body, the kept pointer's tag, the keep's kind, the keep that a
            /// `same(ret...)` names, and the declared node at the tracked byte; masks of the keeps
            /// whose pointer the end check recorded, of those that are a `Cell` there, and the
            /// result of the keeps' checks so far.
            pk_src: [u8; FP_MAX_KEEPS],
            pk_where: [u8; FP_MAX_KEEPS],
            pk_tag: [u8; FP_MAX_KEEPS],
            pk_kind: [u8; FP_MAX_KEEPS],
            pk_other: [u8; FP_MAX_KEEPS],
            pk_node: [u8; FP_MAX_KEEPS],
            pk_seen: u8,
            pk_cell: u8,
            pk_in_object: u8,
            pk_ok: bool,
            /// How many keeps (`keep_mut`, `keep_shr`) have `W`'s bit when the body filled `W`
            /// (two or more below a Reserved `W` with interior mutability are undecided).
            pk_below_w: u8,
            /// The keeps of the running stub: the permission of the first `where` clause that
            /// covers the tracked byte, the kept tag, and the keeps made so far.
            sk_where: [u8; FP_MAX_KEEPS],
            sk_tag: [u8; FP_MAX_KEEPS],
            sk_seen: u8,
            /// Loops with a contract that carry pointers (`watched_fp_loop_begin`): the head of the
            /// current loop fills `W`, free where the loop started, with a node that an earlier
            /// iteration created (or the checks would miss undefined behavior at its tag), whose
            /// ancestors among the slots are `lc_anc` (`W` included).
            lc_fill: bool,
            lc_anc: u8,
            /// A loop head havocked the tags of the pointers its loop carries: from then on, every
            /// wildcard access at the tracked byte fails as undecided, and an exposure that the
            /// run's slots cannot follow marks the run instead of stopping it, as after a footprint
            /// stub; in the ungated mode, no later stub passes its gate (`watched_fp_gate_ok`).
            loop_havocked: bool,
            /// The predicates of `kani::alias` evaluate the state (in loop invariants): footprints
            /// are on, so the mask monitor runs; without them every predicate fails as unsupported
            /// (`fp_alias`).
            alias_on: bool,
            /// How the predicates of `kani::alias` evaluate (`ALIAS_CTX_*`): outside a
            /// loop invariant they fail as unsupported; in the loop contract's own evaluations of
            /// one they are true; in the checks' evaluations they are checked or assumed.
            alias_ctx: u8,
            /// In an evaluation that checks them: a predicate that the instance decides is false.
            alias_fail: bool,
            /// In an evaluation that checks them: a predicate that no instance decides.
            alias_undecided: bool,
            /// No code has reached this state through `wfp!()` (`fp_idle`), so it still holds its
            /// initial value: no footprint proof, stub, loop or predicate has run, and no exposure
            /// into the tracked allocation was recorded.
            idle: bool,
            /// One of the checks' own evaluations of a loop invariant runs: from
            /// `watched_fp_inv_begin` to `watched_fp_inv_entry` or `watched_fp_inv_latch`, and
            /// from `watched_fp_inv_head` to `watched_fp_inv_assume`. An invariant whose evaluation
            /// runs a loop with predicates of its own would begin that loop's evaluation inside,
            /// which would replace the flags above: it fails as unsupported instead.
            alias_busy: bool,
        }

        // Contracts' `modifies` checks must let the instrumentation write this state, and
        // contract harnesses must not havoc it: the compiler finds it by this marker.
        /// The ungated mode's escape bit: whether a pointer into the tracked object was stored in
        /// memory, or converted into a union value, since the harness started
        /// (`watched_fp_escape`). A function's body can then load a pointer into the tracked
        /// object that no argument of its call carries, and no proof of its footprint ran such a
        /// placement (the harness stores no pointer into the caller's objects): the gate fails
        /// closed where a pointer of the call points into that object
        /// (`watched_fp_gate_escape_ok`). A static of its own, so that its writes leave the
        /// footprint state idle (`fp_idle`).
        #[kanitool::fn_marker = "KaniAliasingWatchedState"]
        static mut WATCHED_FP_ESCAPED: bool = false;

        /// The escape bit at the call of a function that a footprint stub replaces, before the
        /// function's own stores (`watched_fp_escape_at_call`): the function's entry stores its
        /// arguments whose address is taken, and its contract's closures capture them, which are
        /// the call's own pointers, not ones stored before the call.
        #[kanitool::fn_marker = "KaniAliasingWatchedState"]
        static mut WATCHED_FP_ESCAPED_AT_CALL: bool = false;

        /// Whether a pointer into the tracked object was stored in memory other than a local of
        /// the storing function, converted into a union value, kept by a stub, or copied without
        /// its type once one was stored anywhere: what the escape bit keeps at the return of a
        /// footprint stub (`watched_fp_escape_restore`), where it forgets what the stub's own
        /// frames stored in their locals.
        #[kanitool::fn_marker = "KaniAliasingWatchedState"]
        static mut WATCHED_FP_ESCAPED_KEPT: bool = false;

        /// Whether the tracked object is a function or a vtable (`kani::mem::is_inert_object`),
        /// which no place of the program accesses: no stored pointer into it, and no pointer of a
        /// call into it, can matter to the gate. Set in the ungated mode when the harness starts.
        /// Function pointers and the metadata of `dyn` pointers point into such objects when they
        /// are real, so the escape bit and the placement check of their words skip them.
        #[kanitool::fn_marker = "KaniAliasingWatchedState"]
        static mut WATCHED_FP_X_INERT: bool = false;

        /// Whether the tracked object is a global (`kani::mem::is_global_object`), which any
        /// function may name: set in the ungated mode when the harness starts.
        #[kanitool::fn_marker = "KaniAliasingWatchedState"]
        static mut WATCHED_FP_X_GLOBAL: bool = false;

        /// The bytes that footprint stubs havocked (the `modifies` targets that `write_any`
        /// writes) where the function could hold a pointer into the tracked object: a pointer of
        /// its call points into it, or it is a global that the function may name. The havoc writes
        /// values without provenance, and stands for whatever the function stored there, a pointer
        /// into the tracked object among them, whose bytes keep their provenance whatever the
        /// target's type. Once these bytes can hold a pointer, a stub's return keeps the escape bit
        /// set (`watched_fp_escape_restore`). Summed over the stubs: their bodies may each store a
        /// part of one pointer.
        #[kanitool::fn_marker = "KaniAliasingWatchedState"]
        static mut WATCHED_FP_HAVOC_BYTES: usize = 0;

        #[kanitool::fn_marker = "KaniAliasingWatchedState"]
        static mut WATCHED_FP: FootprintState = FootprintState {
            depth: 0,
            pre: watched_m::watched_new(),
            after_call: watched_m::FpAfterCall { touched: false, post: false, saved_post: false, allocated: false },
            real_wt: false,
            real_args: false,
            pre_unknown: false,
            assume: false,
            stubbed: false,
            stub_checks: false,
            stub_keeps: false,
            ungated: false,
            exposed_before_stub: false,
            havoc_chosen: 0,
            begun: false,
            m1: watched_m::watched_new(),
            sim: watched_m::watched_new(),
            sim_ub: false,
            sim_unknown: false,
            p_write: false,
            p_has: false,
            p_src: 0,
            p_two: false,
            p_any: false,
            p_min: 0,
            p_max: 0,
            p_align: 1,
            p_aligned: true,
            a_count: 0,
            a_generated: true,
            a_known: true,
            a_unknown: false,
            a_min: 0,
            a_max: 0,
            a_align: 1,
            a_aligned: true,
            covered: false,
            global_hit: false,
            sep_objs: [0; FP_MAX_SEP],
            sep_n: 0,
            sep_ok: true,
            sep_ptrs: [core::ptr::null(); FP_MAX_SEP],
            sep_size: [0; FP_MAX_SEP],
            sep_tight: false,
            x_obj: [0; FP_MAX_SEP],
            x_end: [0; FP_MAX_SEP],
            x_n: 0,
            x_over: false,
            g_in: 0,
            g_off: [0; FP_MAX_SEP],
            g_buf: 0,
            g_window: 0,
            g_active: false,
            g_lo: 0,
            e_begun: false,
            e_ok: false,
            e_count: 0,
            e_generated: true,
            e_aligned: true,
            e_any: false,
            e_min: 0,
            e_max: 0,
            e_align: 1,
            e_obj: core::ptr::null(),
            e_ptrs: [core::ptr::null(); FP_MAX_SEP],
            e_hidden: false,
            e_objs: [0; FP_MAX_SEP],
            e_all: 0,
            p_ungenerated: false,
            freed: false,
            pk_src: [0; FP_MAX_KEEPS],
            pk_where: [0; FP_MAX_KEEPS],
            pk_tag: [0; FP_MAX_KEEPS],
            pk_kind: [0; FP_MAX_KEEPS],
            pk_other: [0; FP_MAX_KEEPS],
            pk_node: [0; FP_MAX_KEEPS],
            pk_seen: 0,
            pk_cell: 0,
            pk_in_object: 0,
            pk_ok: true,
            pk_below_w: 0,
            sk_where: [0; FP_MAX_KEEPS],
            sk_tag: [0; FP_MAX_KEEPS],
            sk_seen: 0,
            lc_fill: false,
            lc_anc: 0,
            loop_havocked: false,
            alias_on: false,
            alias_ctx: ALIAS_CTX_OUTSIDE,
            alias_fail: false,
            alias_undecided: false,
            alias_busy: false,
            idle: true,
        };

        // Every access to the state but the in-place reads of `fp_idle` and `fp_expose_stop` goes
        // through `wfp!()`, which ends the idle state first (`fp_end_idle`).
        macro_rules! wfp {
            () => {{
                fp_end_idle();
                unsafe { &mut *(&raw mut WATCHED_FP) }
            }};
        }
        macro_rules! wfp_m {
            () => {
                unsafe { &mut *(&raw mut WATCHED_M) }
            };
        }
        // The call buffer, read and written in place, as `calls!` does in `kani_aliasing!`:
        // `wfp_calls!(field)` is a copy of a field and `wfp_calls!(field = value)` an assignment to
        // it. A reference to the static would come with a check that its address is aligned at
        // every use, which symbolic execution cannot decide.
        macro_rules! wfp_calls {
            ($field:ident) => {
                (unsafe { CALL_STATE.$field })
            };
            ($field:ident $op:tt $value:expr) => {
                unsafe { CALL_STATE.$field $op $value }
            };
        }

        /// The results of an access, as `kani_aliasing_watched_monitor_m!` gives them, and the
        /// two that only footprints give: a wildcard access in the proof of a footprint or after
        /// a stub (`fp_wild_undecided`), and a deallocation of memory that existed when the target
        /// was called (`fp_free_undecided`).
        const FP_OK: u8 = 0;
        const FP_UNKNOWN_WILD: u8 = 10;
        const FP_UNKNOWN_FREE: u8 = 11;
        /// An access at the tracked byte in a proof's harness after the top-level call of the
        /// target touched that byte (post mode, `fp_after_call_event`).
        const FP_UNKNOWN_POST: u8 = 12;
        /// The proof's top-level call reaches the tracked byte after an earlier one changed the
        /// harness's state there (`FootprintState::pre_unknown`).
        /// A footprint stub that starts, outside specification mode, while another stub's checks
        /// or keeps run (`stub_checks`, `stub_keeps`).
        const MSG_FP_STUB_IN_CHECKS: &str = "Kani's aliasing checks cannot check this footprint \
            stub: it runs while the checks of another footprint stub run, whose state it would \
            change";
        const MSG_FP_PRE_UNKNOWN: &str = "Kani's aliasing checks cannot check the call of the \
            function whose footprint the harness proves against the harness's own state: an \
            earlier call of the function changed this memory's borrow state, which the proof \
            does not follow past it";

        /// At most this many pointer arguments for the proof's check that they are alone in their
        /// allocations; with more, the check fails, which keeps the proof out of the ungated
        /// mode's record.
        const FP_MAX_SEP: usize = 8;

        /// The units of a footprint item (`kani::internal::footprint_item`): the whole pointee,
        /// elements, bytes, the whole allocation of the source (for the placement check of a
        /// stub, where a source with a keep is present: every pointer kept from it points there),
        /// and the deallocation of the pointee (`frees`).
        const FP_UNIT_WHOLE: u8 = 0;
        const FP_UNIT_BYTES: u8 = 2;
        const FP_UNIT_ALLOCATION: u8 = 3;
        const FP_UNIT_FREE: u8 = 4;

        /// At most this many keeps (`returns`, `stores` items) per footprint (the macro checks).
        const FP_MAX_KEEPS: usize = 8;

        /// The kinds of keep: a new mutable or shared borrow from the source, the source's own
        /// pointer (`same(src)`), and the tag of another keep of the result (`same(ret...)`).
        const FP_KEEP_MUT: u8 = 0;
        const FP_KEEP_SHR: u8 = 1;
        const FP_SAME_SRC: u8 = 2;
        const FP_SAME_RET: u8 = 3;

        /// Whether the access result `code` is undefined behavior (rather than allowed or
        /// undecided).
        fn fp_is_ub(code: u8) -> bool {
            (code == 1) | (code == 2) | (code == 3) | (code == 4) | (code == 8)
        }

        /// Whether the access result `code` is undecided.
        fn fp_is_unknown(code: u8) -> bool {
            (code != FP_OK) & !fp_is_ub(code)
        }

        /// The byte range of a footprint item through the pointer `ptr`: its whole pointee
        /// (`unit` 0), elements `lo..hi` of size `elem` (`unit` 1), or bytes `lo..hi` (`unit`
        /// 2), relative to `ptr`. Returns the object, the start offset and the size.
        fn fp_range<T: MetaSized>(
            ptr: *const T,
            lo: usize,
            hi: usize,
            elem: usize,
            unit: u8,
        ) -> (usize, usize, usize) {
            let thin = ptr as *const u8;
            let obj = super::mem::pointer_object(thin);
            let offset = super::mem::pointer_offset(thin);
            if (unit == FP_UNIT_WHOLE) | (unit == FP_UNIT_FREE) {
                let size = match super::mem::checked_size_of_raw(ptr) {
                    Some(size) => size,
                    None => super::unsupported(
                        "Kani's aliasing checks cannot check this footprint access: they cannot \
                         compute the size of its source's pointee",
                    ),
                };
                (obj, offset, size)
            } else if unit == FP_UNIT_ALLOCATION {
                // The whole allocation: from its start, as far as any offset goes.
                (obj, 0, usize::MAX)
            } else {
                let unit_size = if unit == FP_UNIT_BYTES { 1 } else { elem };
                let count = if hi > lo { hi - lo } else { 0 };
                let scaled = core::intrinsics::wrapping_mul(lo, unit_size);
                let start = core::intrinsics::wrapping_add(offset, scaled);
                (obj, start, core::intrinsics::wrapping_mul(count, unit_size))
            }
        }

        /// Whether the bytes of a footprint item through `ptr` (those `fp_range` counts) lie inside
        /// the live allocation that `ptr` points into, as an access of the function to them must.
        /// An item over its source's whole allocation (a keep's presence) and an empty range do.
        fn fp_range_in<T: MetaSized>(ptr: *const T, lo: usize, hi: usize, elem: usize, unit: u8) -> bool {
            if unit == FP_UNIT_ALLOCATION {
                return true;
            }
            let thin = ptr as *const u8;
            let (rel, size) = if (unit == FP_UNIT_WHOLE) | (unit == FP_UNIT_FREE) {
                match super::mem::checked_size_of_raw(ptr) {
                    Some(size) => (0, size),
                    None => return false,
                }
            } else {
                let unit_size = if unit == FP_UNIT_BYTES { 1 } else { elem };
                let count = if hi > lo { hi - lo } else { 0 };
                let (rel, rel_overflow) = core::intrinsics::mul_with_overflow(lo, unit_size);
                let (size, size_overflow) = core::intrinsics::mul_with_overflow(count, unit_size);
                if rel_overflow | size_overflow {
                    return false;
                }
                (rel, size)
            };
            if size == 0 {
                return true;
            }
            if rel > isize::MAX as usize {
                return false;
            }
            // SAFETY: `arith_offset` only computes the address of the range's first byte, which
            // `is_allocated` then asks about, as `<*const u8>::wrapping_add` would.
            let first = unsafe { core::intrinsics::arith_offset(thin, rel as isize) };
            unsafe { super::mem::is_allocated(first as *const (), size) }
        }

        /// The start of a harness: no footprint state. Footprints need the mask monitor.
        #[kanitool::fn_marker = "WatchedFpInitModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_init")]
        fn watched_fp_init(ungated: bool) {
            if unsafe { *(&raw const WATCHED_VERSION) } != WATCHED_VERSION_M {
                super::unsupported(
                    "Kani's aliasing footprints need the default watched-tag monitor \
                     (KANI_ALIASING_MONITOR=watched)",
                );
            }
            unsafe { WATCHED_FP_ESCAPED = false };
            unsafe { WATCHED_FP_ESCAPED_AT_CALL = false };
            unsafe { WATCHED_FP_ESCAPED_KEPT = false };
            unsafe {
                WATCHED_FP_X_INERT =
                    ungated && super::mem::is_inert_object(wfp_m!().tracked_object_id)
            };
            unsafe {
                WATCHED_FP_X_GLOBAL =
                    ungated && super::mem::is_global_object(wfp_m!().tracked_object_id)
            };
            unsafe { WATCHED_FP_HAVOC_BYTES = 0 };
            let f = wfp!();
            f.ungated = ungated;
            f.alias_on = true;
            f.exposed_before_stub = false;
            f.depth = 0;
            f.after_call = watched_m::watched_fp_after_call_new();
            f.real_wt = false;
            f.real_args = false;
            f.pre_unknown = false;
            f.assume = false;
            f.stubbed = false;
            f.havoc_chosen = 0;
            f.begun = false;
            f.sim_ub = false;
            f.sim_unknown = false;
            f.freed = false;
            f.pk_seen = 0;
            f.sk_seen = 0;
            f.lc_fill = false;
            f.lc_anc = 0;
            f.loop_havocked = false;
            f.e_begun = false;
            f.e_ok = false;
            fp_alarm_label(f.depth, f.stubbed);
        }

        /// The entry of a call of the proof's target, once its argument tags are read. Returns 1
        /// for the top-level call, whose state becomes the most general caller's; 2 for an inner
        /// call; 0 for a call during a specification (a contract clause), which the proof does
        /// not count.
        #[kanitool::fn_marker = "WatchedFpEnterModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_enter")]
        fn watched_fp_enter() -> u8 {
            let f = wfp!();
            if wfp_calls!(spec) != 0 {
                return 0;
            }
            if f.depth != 0 {
                f.depth = core::intrinsics::wrapping_add(f.depth, 1);
                return 2;
            }
            // In the ungated mode, every static the program may write gets any value, whatever
            // the harness left there: the values a caller can have at its call. Before the bits
            // stored in memory are forgotten, so that the pointers it leaves have no known tag.
            if f.ungated {
                super::mem::havoc_statics();
            }
            // Every bit stored in memory before this call is forgotten: it was computed for the
            // harness's own choice of slots (`aliasing_forget_all`).
            aliasing_forget_all();
            let s = wfp_m!();
            // The harness's state, for the return (`watched_fp_leave`).
            f.pre = watched_m::watched_copy(s);
            // The havoc admits no state with a wildcard tree, a pointer created from an integer or
            // a lost protected reference (no slot watches it): with one of them, the harness's own
            // state is none of its choices, and the call's events cannot be checked against it. (An
            // exposure alone only changes wildcard accesses, which fail as undecided in the proof.)
            // The earlier calls' post mode is saved, and this call starts with nothing touched
            // or allocated (`watched_fp_after_call_enter`).
            let earlier_post = watched_m::watched_fp_after_call_enter(&mut f.after_call);
            // A call after an earlier one that touched the tracked byte fails as undecided: the
            // harness's state there is no longer one the checks follow, and the stub soundness
            // proof covers the harness's calls only up to the first one that touches the byte
            // (its post-mode rule, `rule_cut`; a later call could initialize a protected slot of
            // the harness that the checks do not know, whose protector end then goes unchecked).
            if earlier_post {
                super::unsupported(MSG_FP_PRE_UNKNOWN);
            }
            f.pre_unknown = earlier_post | s.lost | s.exposed_values | (s.tree_count != 0);
            let ok = watched_m::watched_fp_havoc(
                s,
                super::any_raw(),
                super::any_raw(),
                super::any_raw(),
                super::any_raw(),
                super::any_raw(),
                super::any_raw(),
                super::any_raw(),
                super::any_raw(),
                super::any_raw(),
                super::any_raw(),
            );
            super::assume(ok);
            // At a byte of read-only memory (a constant, a promoted value or a literal, an
            // immutable static: `mem::is_read_only_object`), every write and every deallocation is
            // undefined behavior whatever the pointer (`read_only_write`), and every read is allowed
            // through any pointer: no caller can have written there, and no access there can make
            // a pointer unusable for reads. So the references a caller holds there cannot change any check's
            // result, and the most general caller holds none that the slots follow there.
            // Otherwise a body that only reads such a global, which no footprint item can name (a
            // literal, for one), would fail the proof for references that make no difference.
            let read_only = unsafe { *(&raw const TRACKED_READ_ONLY) };
            super::assume(!read_only | (s.chosen == 0));
            // One choice of the havoc is the harness's own state at the slots `W` and `T`, the
            // execution that the program runs. Its assumptions are the harness's undefined
            // behavior at the call, which it checks instead (`fp_real_choice`).
            f.real_wt = fp_same_wt(s, &f.pre);
            f.real_args = true;
            f.depth = 1;
            f.havoc_chosen = s.chosen;
            f.begun = false;
            // From here on the results are computed from the most general caller's state.
            fp_alarm_label(f.depth, f.stubbed);
            1
        }

        const MSG_FP_TREE_ARG: &str = "Kani's aliasing checks cannot check the footprint of a \
            function called with a pointer of a wildcard tree (derived from a pointer created \
            from an integer): the proof's most general caller has no such tree";

        /// The tag of a pointer that the generated pointer harness made (`footprint_gen`): the
        /// tag of the argument it kept (`arg_tag`), or of the buffer it points into (`buf_tag`).
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedFpGenTagModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_gen_tag")]
        fn watched_fp_gen_tag(result: *const u8, buf: *const u8, arg_tag: u8, buf_tag: u8) -> u8 {
            if super::mem::pointer_object(result) == super::mem::pointer_object(buf) {
                buf_tag
            } else {
                arg_tag
            }
        }

        /// Whether `a` and `b` agree on the slots `W` and `T`: which are filled, their nodes
        /// (`watched_same_slots`), and how they are related.
        fn fp_same_wt(a: &watched_m::WatchedState, b: &watched_m::WatchedState) -> bool {
            watched_m::watched_fp_same_wt(a, b)
        }

        /// Whether the current execution of the top-level call of the proof's target is the
        /// harness's own: the havoc chose the harness's state at `W` and `T` and each argument's
        /// own tag. There, what the proof assumes for the most general caller (that the entry
        /// retags, the footprint's accesses and the protector ends are not undefined behavior)
        /// is checked against the harness's state instead.
        fn fp_real_choice() -> bool {
            let f = wfp!();
            (f.depth == 1) & f.real_wt & f.real_args
        }

        /// The tag of a pointer argument of the proof's target at its top-level call (`status`
        /// 1): any consistent tag of the allocation's own tree. Other calls, and tags outside that
        /// tree (another allocation's, a pointer created from an integer, a wildcard tree's, or
        /// unknown: the proof's accesses through such a pointer at the byte fail as undecided, so
        /// the harness's own tag is not lost), keep `tag`.
        #[kanitool::fn_marker = "WatchedFpHavocTagModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_havoc_tag")]
        fn watched_fp_havoc_tag(status: u8, tag: u8) -> u8 {
            // A wildcard tree's tag at the top-level call: the havoc's state has no wildcard
            // tree, so the proof would check the accesses through it as through a pointer below
            // no slot, one placement of the argument, not all (the proof must cover all of them):
            // the call cannot be checked.
            if (status == 1) & (tag > watched_m::WATCHED_TREE_TAG) & (tag <= 0xE0) {
                super::unsupported(MSG_FP_TREE_ARG);
            }
            if (status != 1) | (tag > watched_m::WATCHED_TREE_TAG) {
                return tag;
            }
            let (below, ok) = watched_m::watched_fp_havoc_tag(wfp_m!(), super::any_raw());
            super::assume(ok);
            // The harness's own tag, as the havoc's state sees it: the slots `W` and `T` above
            // it (`fp_real_choice`).
            let f = wfp!();
            let own = watched_m::watched_fp_tag_wt(tag);
            f.real_args = f.real_args & (below == own);
            below
        }

        /// Turn assume mode on or off around the entry retags and the protector ends of the
        /// proof's target at its top-level call (`status` 1).
        #[kanitool::fn_marker = "WatchedFpAssumeModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_assume")]
        fn watched_fp_assume(status: u8, on: bool) {
            if status == 1 {
                wfp!().assume = on;
            }
        }

        /// The return of a call of the proof's target. After the top-level one, the rest of the
        /// harness is checked, from the harness's own state where the call left the tracked byte
        /// alone.
        #[kanitool::fn_marker = "WatchedFpLeaveModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_leave")]
        fn watched_fp_leave(status: u8) {
            let f = wfp!();
            if status == 1 {
                f.depth = 0;
                f.begun = false;
                f.assume = false;
                // The rest of the harness is checked. Where no event of the call reached the
                // tracked byte, and the call did not allocate the tracked object, the call left
                // the harness's state there as it was: it is restored, and the harness goes on
                // from it. Elsewhere the state after the call is not known (the proof ran from a
                // havoc): every later event at the tracked byte that may access it fails as
                // undecided (`post`).
                if watched_m::watched_fp_after_call_leave(&mut f.after_call) {
                    *wfp_m!() = watched_m::watched_copy(&f.pre);
                }
                // The bits that the call stored in memory, and those of the pointers it returns,
                // were computed for the havoc's slots: they are forgotten.
                aliasing_forget_all();
                wfp_calls!(ret_tags = [UNKNOWN_TAG; MAX_RET_TAGS]);
                fp_alarm_label(f.depth, f.stubbed);
            } else if status == 2 {
                f.depth = core::intrinsics::wrapping_sub(f.depth, 1);
            }
        }

        /// An event that may change a permission at the tracked byte (an access, a retag's read,
        /// a deallocation, a wildcard access, a footprint stub's access or deallocation), before
        /// it reaches the monitor: it touches the byte inside the top-level call, and returns
        /// whether it fails as undecided (`FP_UNKNOWN_POST`, post mode). Every function that
        /// applies such an event to the monitor's state calls it first (`watched_fp_after_call_event`).
        fn fp_after_call_event() -> bool {
            // Idle: depth 0 touches nothing, and there is no post mode.
            if fp_idle() {
                return false;
            }
            let f = wfp!();
            watched_m::watched_fp_after_call_event(&mut f.after_call, f.depth)
        }

        /// A loop with a contract touches the tracked byte inside the top-level call.
        fn fp_after_call_touch() {
            // Idle: depth 0 touches nothing.
            if fp_idle() {
                return;
            }
            let f = wfp!();
            watched_m::watched_fp_after_call_touch(&mut f.after_call, f.depth);
        }

        /// Whether the end of the protector of `tag` fails as undecided (post mode, a tag of the
        /// tracked allocation).
        fn fp_after_call_end(tag: u8) -> bool {
            // Idle: no post mode.
            if fp_idle() {
                return false;
            }
            watched_m::watched_fp_after_call_end(&wfp!().after_call, tag)
        }

        /// Whether a new reference into the tracked object (`in_object`) gets an unknown tag
        /// (post mode).
        fn fp_after_call_borrow(in_object: bool) -> bool {
            // Idle: no post mode.
            if fp_idle() {
                return false;
            }
            watched_m::watched_fp_after_call_borrow(&wfp!().after_call, in_object)
        }

        /// An object of `size` bytes at `ptr` is allocated (a heap allocation, or the storage of a
        /// local whose address is taken). If it holds the tracked byte inside the proof's top-level
        /// call, no tag of the caller can be above it: the slots the havoc filled are not tags of
        /// this new allocation. Memory allocated there may be deallocated without a `frees` item.
        #[kanitool::fn_marker = "WatchedFpAllocModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_alloc")]
        fn watched_fp_alloc(ptr: *const u8, size: usize) {
            let f = wfp!();
            // A zero-sized object holds no byte (and its pointer may be any address).
            if (wfp_calls!(spec) != 0) | (f.depth == 0) | (size == 0) {
                return;
            }
            if super::mem::pointer_object(ptr) == wfp_m!().tracked_object_id {
                super::assume(f.havoc_chosen == 0);
                watched_m::watched_fp_after_call_alloc(&mut f.after_call);
            }
        }

        /// Whether a call through a function pointer or `dyn` can be checked: not inside a call
        /// of the proof's target, whose callee would be the harness's choice, not a caller's.
        #[kanitool::fn_marker = "WatchedFpIndirectModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_indirect")]
        fn watched_fp_indirect() -> bool {
            (wfp_calls!(spec) != 0) | (wfp!().depth == 0)
        }

        /// The start of the proof's check closure: the snapshot, and its copy for the
        /// footprint's accesses. Only in the top-level call.
        #[kanitool::fn_marker = "WatchedFpBeginModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_begin")]
        fn watched_fp_begin() {
            let f = wfp!();
            if wfp_calls!(spec) != 0 {
                return;
            }
            // Recursion: the check closure runs only at the top-level call of the target, where
            // Kani's contract instrumentation starts the check (`contract_check_mode`); elsewhere
            // it would check a call from a state that is not the havoc's.
            if f.depth != 1 {
                super::unsupported(MSG_FP_CHECK_DEPTH);
            }
            let s = wfp_m!();
            f.m1 = watched_m::watched_copy(s);
            f.sim = watched_m::watched_copy(s);
            f.sim_ub = false;
            f.sim_unknown = false;
            f.freed = false;
            f.pk_where = [watched_m::WATCHED_FP_PERM_LAZY; FP_MAX_KEEPS];
            f.pk_seen = 0;
            f.pk_cell = 0;
            f.pk_ok = true;
            f.pk_below_w = 0;
            f.x_n = 0;
            f.x_over = false;
            f.sep_tight = false;
            f.begun = true;
        }

        /// The end `end` of a range of the footprint in the object `obj`, in the proof's top-level
        /// call: the largest per object, for the separate cover's extents (`fp_sep_tight`).
        fn fp_x_note(f: &mut FootprintState, obj: usize, end: usize) {
            let n = f.x_n as usize;
            // Unrolled over the `FP_MAX_SEP` objects: a loop here would take the harness's
            // unwinding bound.
            let hit = fp_x_slot(f, obj);
            if hit < n {
                if end > f.x_end[hit] {
                    f.x_end[hit] = end;
                }
            } else if n < FP_MAX_SEP {
                f.x_obj[n] = obj;
                f.x_end[n] = end;
                f.x_n = f.x_n + 1;
            } else {
                f.x_over = true;
            }
        }

        /// The index of the object `obj` among the first `x_n` of `x_obj`, `FP_MAX_SEP` if none.
        fn fp_x_slot(f: &FootprintState, obj: usize) -> usize {
            let n = f.x_n as usize;
            if (n > 0) && (f.x_obj[0] == obj) {
                0
            } else if (n > 1) && (f.x_obj[1] == obj) {
                1
            } else if (n > 2) && (f.x_obj[2] == obj) {
                2
            } else if (n > 3) && (f.x_obj[3] == obj) {
                3
            } else if (n > 4) && (f.x_obj[4] == obj) {
                4
            } else if (n > 5) && (f.x_obj[5] == obj) {
                5
            } else if (n > 6) && (f.x_obj[6] == obj) {
                6
            } else if (n > 7) && (f.x_obj[7] == obj) {
                7
            } else {
                FP_MAX_SEP
            }
        }

        /// One access of the footprint, applied to the copy of the snapshot (the proof).
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedFpSimModel"]
        #[allow(clippy::too_many_arguments)]
        fn watched_fp_sim<T: MetaSized>(
            tag: u8,
            ptr: *const T,
            lo: usize,
            hi: usize,
            elem: usize,
            unit: u8,
            is_write: bool,
            may_wild: bool,
        ) {
            let f = wfp!();
            if (wfp_calls!(spec) != 0) | (f.depth != 1) | !f.begun {
                return;
            }
            // The footprint's ranges lie inside the allocations of their sources: a precondition
            // of the footprint, which each stub checks (`watched_fp_extent_item`). It holds in
            // every caller that relies on the stub, so the proof checks the body under it.
            super::assume(fp_range_in(ptr, lo, hi, elem, unit));
            let (obj, start, size) = fp_range(ptr, lo, hi, elem, unit);
            if (unit != FP_UNIT_ALLOCATION) & (size != 0) {
                fp_x_note(f, obj, core::intrinsics::saturating_add(start, size));
            }
            if !watched_m::watched_covers(&f.sim, obj, start, size) {
                return;
            }
            // The harness's state at the byte, which this access of the call reaches, is not
            // known after an earlier call that touched it: the call cannot be checked against it.
            if f.pre_unknown {
                super::unsupported(MSG_FP_PRE_UNKNOWN);
            }
            // A violation for any watched slot excludes the state, not only one of `W`
            // (`watched_fp_violation`).
            let free = unit == FP_UNIT_FREE;
            let violation = watched_m::watched_fp_violation(&f.sim, tag, is_write | free);
            let code = if watched_m::watched_fp_wild(&f.sim, tag, may_wild) {
                FP_UNKNOWN_WILD
            } else if free {
                watched_m::watched_dealloc_hint(&mut f.sim, tag, may_wild)
            } else {
                watched_m::watched_access_hint(&mut f.sim, tag, is_write, may_wild)
            };
            // A deallocation is also undefined behavior for any slot that is strongly protected
            // and initialized after its write (as `watched_dealloc` checks for `W`). The body may
            // deallocate the tracked byte's object (`freed`, see `fp_free_undecided`).
            let protected = f.sim.protected & f.sim.strong & f.sim.initialized & f.sim.chosen;
            let dealloc_violation = free & (protected != 0);
            f.freed = f.freed | free;
            f.sim_ub = f.sim_ub | fp_is_ub(code) | violation | dealloc_violation;
            f.sim_unknown = f.sim_unknown | fp_is_unknown(code);
        }

        /// After the footprint's accesses in the proof: the proof assumes they were allowed; it
        /// cannot check the footprint if one of them was undecided.
        #[kanitool::fn_marker = "WatchedFpSimEndModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_sim_end")]
        fn watched_fp_sim_end() {
            let f = wfp!();
            if (wfp_calls!(spec) != 0) | (f.depth != 1) | !f.begun {
                return;
            }
            // The extents of the separate cover: the pointer arguments (`watched_fp_sep`, at the
            // target's entry, before this snapshot) and the footprint's ranges are known here,
            // before the body runs.
            f.sep_tight = fp_sep_tight_all(f);
            if f.sim_unknown {
                super::unsupported(
                    "Kani's aliasing checks cannot check this footprint: one of its accesses goes \
                     through a pointer whose provenance they do not know",
                );
            }
            // In the harness's own execution, the footprint's accesses are checked against its
            // state, as a stub checks them against its caller's.
            // Not after an earlier report of the run (`watched_after_report`).
            if fp_real_choice() {
                super::assert(
                    !f.sim_ub | watched_after_report(),
                    "undefined behavior at the call of the function whose footprint the harness \
                     proves: the footprint's accesses violate the borrow state of the harness's \
                     own pointers. This report may be a false alarm: the footprint's accesses can \
                     be more than the function's own",
                );
            } else {
                super::assume(!f.sim_ub);
            }
        }

        /// The end of the proof's check closure: whether the footprint's state is at or below the
        /// body's on every slot filled at the snapshot (`watched_dom_slots`). The proof cannot
        /// check a body that changed what is exposed (footprints describe no exposure). A cover
        /// property reports whether the footprint is coarser than the body in some state.
        #[kanitool::fn_marker = "WatchedFpCheckModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_check")]
        fn watched_fp_check() -> bool {
            let f = wfp!();
            if (wfp_calls!(spec) != 0) | (f.depth != 1) {
                return true;
            }
            // The end check of the top-level call compares with the snapshot: without one, it
            // would hold vacuously.
            if !f.begun {
                super::unsupported(
                    "Kani's aliasing checks cannot check this footprint: its end check ran without \
                     the snapshot taken when the function started",
                );
            }
            let s = wfp_m!();
            let m = f.m1.chosen;
            let exposed_same = (((s.exposed ^ f.m1.exposed) & m) == 0)
                & (s.root_exposed == f.m1.root_exposed)
                & (s.unknown_exposed == f.m1.unknown_exposed)
                & (s.many_exposed == f.m1.many_exposed);
            if !exposed_same {
                super::unsupported(
                    "Kani's aliasing checks cannot check this footprint: the function changed \
                     which pointers are exposed",
                );
            }
            super::cover(
                !watched_m::watched_same_slots(&f.sim, s, m),
                "the aliasing footprint is coarser than the body: in some state its accesses \
                 leave a reference or pointer below where the body leaves it",
            );
            watched_m::watched_dom_slots(&f.sim, s, m)
        }

        /// Whether the proof's end check runs here, as `watched_fp_check` does: at a top-level
        /// call of the target, outside specification mode. The condition of the cover that
        /// kani-driver requires some execution of a footprint proof's harness to satisfy
        /// (`kani_metadata::FOOTPRINT_PROOF_CHECK_COVER`): a harness whose only call is inside a
        /// contract clause, which runs the original body in specification mode, checks no
        /// footprint.
        #[kanitool::fn_marker = "WatchedFpCheckRunsModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_check_runs")]
        fn watched_fp_check_runs() -> bool {
            (wfp_calls!(spec) == 0) & (wfp!().depth == 1)
        }

        /// The start of a footprint stub: wildcard accesses fail as undecided from here on (the
        /// stub's exposure state is not the body's), and the placement check starts. The reports
        /// of undefined behavior after it carry the stub's label (`watched_fp_alarm_stub`).
        #[kanitool::fn_marker = "WatchedFpStubBeginModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_stub_begin")]
        fn watched_fp_stub_begin() {
            if wfp_calls!(spec) != 0 {
                return;
            }
            let f = wfp!();
            if f.stub_checks | f.stub_keeps {
                super::unsupported(MSG_FP_STUB_IN_CHECKS);
            }
            f.stub_checks = true;
            f.stubbed = true;
            f.p_write = false;
            f.p_has = false;
            f.p_src = 0;
            f.p_two = false;
            f.p_any = false;
            f.p_min = 0;
            f.p_max = 0;
            f.p_align = 1;
            f.p_aligned = true;
            f.p_ungenerated = false;
            // From here on the results are computed after the stub's replay of the footprint
            // (the label `watched_fp_alarm_stub` recorded just before).
            fp_alarm_label(f.depth, f.stubbed);
        }

        /// The label of the footprint stub whose start comes next (`WATCHED_ALARM_STUB`), which
        /// the start records (`watched_fp_stub_begin`): the compiler calls it just before the
        /// start (`Action::FpStubStart`), with the number of the stub's function.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedFpAlarmStubModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_alarm_stub")]
        fn watched_fp_alarm_stub(label: u8) {
            if wfp_calls!(spec) != 0 {
                return;
            }
            fp_alarm_stub(label);
        }

        /// One item of a footprint stub, for the placement check: whether it writes the tracked
        /// byte, and, if its source is unprotected there, which source it is (`source`). `prot` is
        /// 0 for an unprotected source (a raw pointer, a `&mut T` or `Box<T>` with `T: !Unpin`, or
        /// any source that is not an argument's own value: a field of an argument, a static), 1
        /// for a protected one (an entry retag), and 2 for a shared reference, which is
        /// unprotected at its `UnsafeCell` bytes (`cell_mask`, `freeze`, as for retags). `psize` is
        /// the size of the source's pointee, `align` its alignment.
        ///
        /// Sources count, not tags: two arguments with one tag are still two sources, since the
        /// body may reborrow from one and access through the other, which is undefined behavior
        /// only where they meet.
        ///
        /// A source with a keep is present at the tracked byte if it points into the tracked
        /// object (`unit` `FP_UNIT_ALLOCATION`): every pointer kept from it points there. An
        /// unprotected source that the generated pointer harness does not place (`generated`
        /// false: anything but a raw pointer argument of the function's own) voids that harness's
        /// exception where it is present.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedFpPlaceModel"]
        #[allow(clippy::too_many_arguments)]
        fn watched_fp_place<T: MetaSized>(
            tag: u8,
            ptr: *const T,
            lo: usize,
            hi: usize,
            elem: usize,
            unit: u8,
            is_write: bool,
            prot: u8,
            cell_mask: u64,
            freeze: bool,
            psize: usize,
            align: usize,
            source: u8,
            generated: bool,
        ) {
            let _ = tag;
            if wfp_calls!(spec) != 0 {
                return;
            }
            let f = wfp!();
            let s = wfp_m!();
            let (obj, range_start, range_size) = fp_range(ptr, lo, hi, elem, unit);
            if obj != s.tracked_object_id {
                return;
            }
            let covers = watched_m::watched_covers(s, obj, range_start, range_size);
            let offset = super::mem::pointer_offset(ptr as *const u8);
            // A keep's presence spans the allocation, but the window concerns where the
            // sources are: it counts the source's pointee only.
            let presence = unit == FP_UNIT_ALLOCATION;
            let start = if presence { offset } else { range_start };
            let size = if presence { psize } else { range_size };
            let in_pointee = watched_m::watched_covers(s, obj, offset, psize);
            let in_cell = cell_mask != 0 && in_pointee && {
                let index = s.tracked_offset - offset;
                index < 64 && (cell_mask >> index) & 1 != 0
            };
            let cellish = if in_pointee { in_cell } else { !freeze };
            let unprotected = (prot == 0) | ((prot == 2) & cellish);
            f.p_write = f.p_write | (covers & is_write);
            f.p_ungenerated = f.p_ungenerated | (covers & unprotected & !generated);
            if covers & unprotected {
                if !f.p_has {
                    f.p_has = true;
                    f.p_src = source;
                } else if f.p_src != source {
                    f.p_two = true;
                }
            }
            // The span of the footprint in the tracked object: its ranges and its sources'
            // pointees.
            let first = if start < offset { start } else { offset };
            let end_range = core::intrinsics::wrapping_add(start, size);
            let end_pointee = core::intrinsics::wrapping_add(offset, psize);
            let last = if end_range > end_pointee { end_range } else { end_pointee };
            if !f.p_any {
                f.p_any = true;
                f.p_min = first;
                f.p_max = last;
            } else {
                if first < f.p_min {
                    f.p_min = first;
                }
                if last > f.p_max {
                    f.p_max = last;
                }
            }
            if align > f.p_align {
                f.p_align = align;
            }
            // Aligned as an address, as the generated pointer harness's pointers are.
            if (align != 0) && ((ptr as *const u8 as usize) % align != 0) {
                f.p_aligned = false;
            }
        }

        /// Whether the placement check of a footprint stub passes: no write of the footprint covers
        /// the tracked byte while two different unprotected sources do (a placement the proof may
        /// not have run), unless the function's footprint was proved with the generated pointer
        /// harness of `window` bytes (0 if not) and the footprint's sources and ranges fit in such
        /// a window, with every source aligned, and every unprotected source at the byte is one
        /// that harness places (a raw pointer argument).
        #[kanitool::fn_marker = "WatchedFpPlaceEndModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_place_end")]
        fn watched_fp_place_end(window: usize) -> bool {
            if wfp_calls!(spec) != 0 {
                return true;
            }
            let f = wfp!();
            if !(f.p_write & f.p_two) {
                return true;
            }
            // Every relative placement within `window` bytes with each pointer aligned: the
            // footprint's span, shifted to an aligned start, fits in the window.
            let span = core::intrinsics::wrapping_sub(f.p_max, f.p_min);
            let align_less = core::intrinsics::saturating_sub(f.p_align, 1);
            let needed = core::intrinsics::saturating_add(span, align_less);
            (window != 0)
                & !f.p_ungenerated
                & f.p_aligned
                & (f.p_align <= 16)
                & (needed <= window)
        }

        /// The start of the placement check of a call that a footprint stub replaces (the
        /// ungated mode), in the replaced function's body after its entry retags.
        #[kanitool::fn_marker = "WatchedFpArgsBeginModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_args_begin")]
        fn watched_fp_args_begin() {
            if wfp_calls!(spec) != 0 {
                return;
            }
            let f = wfp!();
            if f.stub_checks {
                super::unsupported(MSG_FP_STUB_IN_CHECKS);
            }
            f.a_count = 0;
            f.a_generated = true;
            f.a_known = true;
            f.a_unknown = false;
            f.a_min = usize::MAX;
            f.a_max = 0;
            f.a_align = 1;
            f.a_aligned = true;
            f.covered = false;
            f.global_hit = false;
        }

        /// One pointer of the arguments of that call, through `tag`: if it points into the
        /// tracked object, it counts, with its pointee's bytes and alignment, and `generated` says
        /// whether the generated pointer harness generates it (a raw pointer argument).
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedFpArgModel"]
        fn watched_fp_arg<T: MetaSized>(tag: u8, ptr: *const T, generated: bool, align: usize) {
            if wfp_calls!(spec) != 0 {
                return;
            }
            let f = wfp!();
            let s = wfp_m!();
            let thin = ptr as *const u8;
            // A null pointer is a pointer of no allocation: the body cannot access memory through
            // it without a failure of Kani's pointer checks, so the placement does not depend on
            // it, also where the tracked object is the null object.
            if thin.is_null() || super::mem::pointer_object(thin) != s.tracked_object_id {
                return;
            }
            let size = match super::mem::checked_size_of_raw(ptr) {
                Some(size) => size,
                None => {
                    f.a_unknown = true;
                    return;
                }
            };
            let offset = super::mem::pointer_offset(thin);
            f.a_count = core::intrinsics::saturating_add(f.a_count, 1);
            f.a_generated = f.a_generated & generated;
            // A tag the checks know (not unknown, made from an integer, or of another
            // allocation). With no pointer created from an integer at the gate
            // (`watched_fp_gate_ok`), there is no wildcard tree, so these are the tags of the
            // allocation's own tree.
            f.a_known = f.a_known & (tag <= 0xE0);
            if offset < f.a_min {
                f.a_min = offset;
            }
            let end = core::intrinsics::wrapping_add(offset, size);
            if end > f.a_max {
                f.a_max = end;
            }
            if align > f.a_align {
                f.a_align = align;
            }
            if (align != 0) && ((thin as usize) % align != 0) {
                f.a_aligned = false;
            }
        }

        /// A pointer of that call whose pointee the footprint's proof covered with values of its
        /// type only (`Action::FpArgValid`): the placement is one the proof covered only where the
        /// pointee holds a value of its type. A caller may leave other bytes there, which the body
        /// can read through a cast pointer and branch on, where the proof's harness never did. The
        /// check reads the pointee in specification mode: it is no access of the program.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedFpArgValidModel"]
        fn watched_fp_arg_valid<T>(ptr: *const T) {
            if wfp_calls!(spec) != 0 {
                return;
            }
            // A pointee the call cannot read (a null or dangling raw pointer) holds no value the
            // check can read: the placement is unknown, without a read that would fail.
            // SAFETY: `is_allocated` only asks CBMC whether the bytes can be read.
            if !unsafe { super::mem::is_allocated(ptr as *const (), core::mem::size_of::<T>()) } {
                wfp!().a_unknown = true;
                return;
            }
            aliasing_spec(true);
            // SAFETY: the bytes are allocated (above).
            let valid = unsafe { super::mem::has_valid_value(ptr) };
            aliasing_spec(false);
            if !valid {
                wfp!().a_unknown = true;
            }
        }

        /// The length of a slice reference of that call (`Action::FpArgLenValid`), whose elements
        /// have `elem` bytes: a reference's pointee fits in `isize::MAX` bytes, which the proof's
        /// harness never exceeds; a longer one makes the placement unknown.
        #[kanitool::fn_marker = "WatchedFpLenValidModel"]
        fn watched_fp_len_valid(len: usize, elem: usize) {
            if wfp_calls!(spec) != 0 {
                return;
            }
            let (bytes, overflow) = core::intrinsics::mul_with_overflow(len, elem);
            if overflow | (bytes > isize::MAX as usize) {
                wfp!().a_unknown = true;
            }
        }

        /// A range of an item of that call's footprint, of elements `lo..hi` (`unit` 1) or bytes
        /// `lo..hi` (`unit` 2) from `base`, whose elements the footprint's proof covered with
        /// values of their type only (`Action::FpRangeValid`): the placement is covered only where
        /// every element the range touches holds a value of its type. A caller may leave other
        /// bytes there, which the body can read through a cast pointer and branch on. One element,
        /// at an index left open, is read in specification mode: each one in some execution, so
        /// an invalid one leaves the placement uncovered in that execution.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedFpRangeValidModel"]
        fn watched_fp_range_valid<E>(base: *const E, lo: usize, hi: usize, unit: u8) {
            if wfp_calls!(spec) != 0 {
                return;
            }
            let size = core::mem::size_of::<E>();
            if (size == 0) | (hi <= lo) {
                return;
            }
            // The elements the range touches, `first..end`.
            let (first, end) = if unit == FP_UNIT_BYTES { (lo / size, (hi - 1) / size + 1) } else { (lo, hi) };
            let index: usize = super::any_raw();
            if (index < first) | (index >= end) {
                return;
            }
            let element = base.wrapping_add(index);
            // An element the call cannot read holds no value the check can read: not covered.
            // SAFETY: `is_allocated` only asks CBMC whether the bytes can be read.
            if !unsafe { super::mem::is_allocated(element as *const (), size) } {
                wfp!().covered = false;
                return;
            }
            aliasing_spec(true);
            // SAFETY: the element's bytes are allocated (above).
            let valid = unsafe { super::mem::has_valid_value(element) };
            aliasing_spec(false);
            if !valid {
                wfp!().covered = false;
            }
        }

        /// A range of that call's footprint whose elements' values the checks cannot tell
        /// (`Action::FpRangeUnknown`): the placement is not covered.
        #[kanitool::fn_marker = "WatchedFpRangeUnknownModel"]
        fn watched_fp_range_unknown() {
            if wfp_calls!(spec) != 0 {
                return;
            }
            wfp!().covered = false;
        }

        /// The result of the function whose footprint the unit proves, at its return
        /// (`Action::FpResultValid`): a value of its type, which its stubs' havoc stands for. A
        /// body that returns another (from a typed copy of invalid bytes) fails its proof.
        #[kanitool::fn_marker = "WatchedFpResultValidModel"]
        fn watched_fp_result_valid<T>(ptr: *const T) {
            if wfp_calls!(spec) != 0 {
                return;
            }
            aliasing_spec(true);
            // SAFETY: the pointer is the address of the function's return place.
            let valid = unsafe { super::mem::has_valid_value(ptr) };
            aliasing_spec(false);
            super::safety_check_no_assume(valid, MSG_FP_RESULT_INVALID);
        }

        /// A pointer of the arguments of that call that the check could not find: the placement
        /// is not one it can say the proof covered.
        #[kanitool::fn_marker = "WatchedFpArgUnknownModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_arg_unknown")]
        fn watched_fp_arg_unknown() {
            if wfp_calls!(spec) != 0 {
                return;
            }
            wfp!().a_unknown = true;
        }

        /// The end of the placement check: the call's placement is one the footprint's proof
        /// covered if at most one pointer argument points into the tracked object (a harness that
        /// gives each argument its own allocation covers it, Kani's harness hypothesis), or if
        /// the proof of this instantiation used a generated pointer harness of `window` bytes (0
        /// if not), every pointer argument in the object is one it generates, aligned, and their
        /// span, shifted to an aligned start, fits in the window. Every such pointer must have a
        /// tag of the allocation's own tree.
        #[kanitool::fn_marker = "WatchedFpArgsEndModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_args_end")]
        fn watched_fp_args_end(window: usize) -> bool {
            if wfp_calls!(spec) != 0 {
                return false;
            }
            let f = wfp!();
            let span = core::intrinsics::wrapping_sub(f.a_max, f.a_min);
            let align_less = core::intrinsics::saturating_sub(f.a_align, 1);
            let needed = core::intrinsics::saturating_add(span, align_less);
            let generated = (window != 0)
                & f.a_generated
                & f.a_aligned
                & (f.a_align <= 16)
                & (needed <= window);
            let known = !f.a_unknown & f.a_known;
            f.covered = known & ((f.a_count <= 1) | generated);
            // The tracked object is chosen once, at the harness's start, so this is whether the
            // object chosen there is a global (asked only where a pointer of the call counts).
            f.global_hit =
                (f.a_count > 0) && super::mem::is_global_object(wfp_m!().tracked_object_id);
            // Whether only the generated proof covers this placement (two or more pointers in the
            // object, all generated and within `window`): the compiler covers it, and the record
            // asks for that proof (`kani_metadata::FOOTPRINT_STUB_GENERATED_COVER_PREFIX`).
            known & (f.a_count > 1) & generated
        }

        /// The start of the extent check of a call that a footprint stub replaces (the ungated
        /// mode), with the placement check (`watched_fp_args_begin`).
        #[kanitool::fn_marker = "WatchedFpExtentBeginModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_extent_begin")]
        fn watched_fp_extent_begin() {
            if wfp_calls!(spec) != 0 {
                return;
            }
            let f = wfp!();
            f.e_begun = true;
            f.e_ok = false;
            f.e_count = 0;
            f.e_generated = true;
            f.e_aligned = true;
            f.e_any = false;
            f.e_min = usize::MAX;
            f.e_max = 0;
            f.e_align = 1;
            f.e_obj = core::ptr::null();
            f.e_hidden = false;
            f.e_all = 0;
        }

        /// Bytes `start..end` of the tracked object, which `thin` (at `offset`) points into, with
        /// alignment `align`: the extent check counts them.
        fn fp_extent_add(
            f: &mut FootprintState,
            thin: *const u8,
            offset: usize,
            start: usize,
            end: usize,
            align: usize,
        ) {
            f.e_any = true;
            if start < f.e_min {
                f.e_min = start;
            }
            if end > f.e_max {
                f.e_max = end;
            }
            if align > f.e_align {
                f.e_align = align;
            }
            // SAFETY: `arith_offset` only computes the address of the object's first byte.
            f.e_obj = unsafe {
                core::intrinsics::arith_offset(thin, core::intrinsics::wrapping_sub(0, offset as isize))
            };
        }

        /// One pointer of the arguments of that call, as the placement check gets it
        /// (`watched_fp_arg`): if it points into the tracked object, the extent check counts it,
        /// with its pointee's bytes and alignment, whether the generated pointer harness makes it
        /// (`generated`), and whether it is aligned as that harness's pointers are. A null
        /// pointer, which points into no allocation, it skips, as the placement check does.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedFpExtentArgModel"]
        fn watched_fp_extent_arg<T: MetaSized>(ptr: *const T, generated: bool, align: usize) {
            if wfp_calls!(spec) != 0 {
                return;
            }
            let f = wfp!();
            if !f.e_begun {
                return;
            }
            let thin = ptr as *const u8;
            if thin.is_null() {
                return;
            }
            let obj = super::mem::pointer_object(thin);
            let k = f.e_all as usize;
            if k < FP_MAX_SEP {
                f.e_objs[k] = obj;
            } else {
                f.e_hidden = true;
            }
            f.e_all = core::intrinsics::saturating_add(f.e_all, 1);
            if obj != wfp_m!().tracked_object_id {
                return;
            }
            let offset = super::mem::pointer_offset(thin);
            let size = match super::mem::checked_size_of_raw(ptr) {
                Some(size) => size,
                None => {
                    f.e_generated = false;
                    f.e_any = true;
                    return;
                }
            };
            let k = f.e_count as usize;
            if k < FP_MAX_SEP {
                f.e_ptrs[k] = thin;
            } else {
                f.e_hidden = true;
            }
            f.e_count = core::intrinsics::saturating_add(f.e_count, 1);
            f.e_generated = f.e_generated & generated;
            if (align != 0) && ((thin as usize) % align != 0) {
                f.e_aligned = false;
            }
            let end = core::intrinsics::saturating_add(offset, size);
            fp_extent_add(f, thin, offset, offset, end, align);
        }

        /// Whether `thin` is one of the call's argument pointers into the tracked object that
        /// the extent check counted (`e_ptrs`).
        fn fp_extent_counted(f: &FootprintState, thin: *const u8) -> bool {
            let n = f.e_count as usize;
            ((n > 0) && (f.e_ptrs[0] == thin))
                | ((n > 1) && (f.e_ptrs[1] == thin))
                | ((n > 2) && (f.e_ptrs[2] == thin))
                | ((n > 3) && (f.e_ptrs[3] == thin))
                | ((n > 4) && (f.e_ptrs[4] == thin))
                | ((n > 5) && (f.e_ptrs[5] == thin))
                | ((n > 6) && (f.e_ptrs[6] == thin))
                | ((n > 7) && (f.e_ptrs[7] == thin))
        }

        /// How many of the first `e_all` argument pointers before the `k`-th point into its
        /// object (`e_objs`), at most 2.
        fn fp_extent_seen_before(f: &FootprintState, k: usize) -> u8 {
            let n = f.e_all as usize;
            if k >= n {
                return 0;
            }
            let obj = f.e_objs[k];
            let mut c = 0u8;
            // Unrolled over the `FP_MAX_SEP` pointers: a loop here would take the harness's
            // unwinding bound.
            if (0 < k) && (f.e_objs[0] == obj) {
                c = c + 1;
            }
            if (1 < k) && (f.e_objs[1] == obj) {
                c = c + 1;
            }
            if (2 < k) && (f.e_objs[2] == obj) {
                c = c + 1;
            }
            if (3 < k) && (f.e_objs[3] == obj) {
                c = c + 1;
            }
            if (4 < k) && (f.e_objs[4] == obj) {
                c = c + 1;
            }
            if (5 < k) && (f.e_objs[5] == obj) {
                c = c + 1;
            }
            if (6 < k) && (f.e_objs[6] == obj) {
                c = c + 1;
            }
            if c > 2 { 2 } else { c }
        }

        /// Whether two or more allocations each hold two or more of the call's argument pointers:
        /// the generated pointer harness has one buffer, and its own pointers are each alone, so
        /// no execution of a proof has both pairs in two allocations, and the body can tell
        /// (`offset_from`, in-bounds offsets, `same_allocation`).
        fn fp_extent_two_groups(f: &FootprintState) -> bool {
            // The `k`-th pointer is the second of its object's: count the objects that have one.
            let groups = fp_extent_second(f, 1)
                + fp_extent_second(f, 2)
                + fp_extent_second(f, 3)
                + fp_extent_second(f, 4)
                + fp_extent_second(f, 5)
                + fp_extent_second(f, 6)
                + fp_extent_second(f, 7);
            groups >= 2
        }

        /// 1 if the `k`-th argument pointer is the second of its object's (`e_objs`), else 0.
        fn fp_extent_second(f: &FootprintState, k: usize) -> u8 {
            if fp_extent_seen_before(f, k) == 1 { 1 } else { 0 }
        }

        const MSG_FP_RESULT_INVALID: &str = "Undefined Behavior: the function whose footprint this \
            harness proves returns a value that is no value of its type, which its footprint's \
            stubs cannot stand for";

        const MSG_FP_RANGE_OUTSIDE: &str = "Footprint check failed: a range of the footprint of the \
            function that this call's stub replaces is not inside the allocation its source points \
            into, so the function may access memory out of bounds";

        /// One item of the footprint of a call that a footprint stub replaces, through its source
        /// `ptr`, whose pointee has `psize` bytes and alignment `align`. Its range must lie inside
        /// the allocation that `ptr` points into, as the function's own access must (a failed
        /// safety check if not: the footprint's precondition, which its proof assumes). In the
        /// extent check, the range and the source's pointee count where they are in the tracked
        /// object, unless the source is a static (`counted` false): the extent check is about the
        /// allocations the proof's harness places the call's arguments in, and the proof runs on
        /// the caller's own static, the same allocation in both.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedFpExtentItemModel"]
        #[allow(clippy::too_many_arguments)]
        fn watched_fp_extent_item<T: MetaSized>(
            ptr: *const T,
            lo: usize,
            hi: usize,
            elem: usize,
            unit: u8,
            psize: usize,
            align: usize,
            counted: bool,
        ) {
            if wfp_calls!(spec) != 0 {
                return;
            }
            super::safety_check_no_assume(fp_range_in(ptr, lo, hi, elem, unit), MSG_FP_RANGE_OUTSIDE);
            if !counted {
                return;
            }
            let f = wfp!();
            if !f.e_begun {
                return;
            }
            let thin = ptr as *const u8;
            if super::mem::pointer_object(thin) != wfp_m!().tracked_object_id {
                return;
            }
            // A range through a pointer that is not one of the call's argument pointers into the
            // object (a pointer the body loads): the proof's harness placed it as it chose.
            if !fp_extent_counted(f, thin) {
                f.e_hidden = true;
            }
            let offset = super::mem::pointer_offset(thin);
            let pointee_end = core::intrinsics::saturating_add(offset, psize);
            // A keep's presence spans the allocation; the extent is its source's pointee.
            let (start, end) = if unit == FP_UNIT_ALLOCATION {
                (offset, pointee_end)
            } else {
                let (_, range_start, range_size) = fp_range(ptr, lo, hi, elem, unit);
                if range_size == 0 {
                    (offset, pointee_end)
                } else {
                    let range_end = core::intrinsics::saturating_add(range_start, range_size);
                    (fp_min(range_start, offset), if range_end > pointee_end { range_end } else { pointee_end })
                }
            };
            fp_extent_add(f, thin, offset, start, end, align);
        }

        /// The end of the extent check, after the footprint's items: `window` is the window of
        /// the generated pointer harnesses that prove the footprint (0 if none). Where pointers
        /// of the call point into the tracked object, each aligned, the bytes that they and the
        /// footprint's ranges cover must lie inside the object, every range there must go
        /// through one of them, and the proof must have run an allocation that starts where the
        /// caller's may and one that ends where it may, so that an access or a pointer offset of
        /// the function outside the caller's allocation is outside one of those:
        /// - one pointer: the record of the ungated mode asks for a call of the proof
        ///   with each pointer argument alone in an allocation that starts at it and ends where
        ///   its pointee or its last range ends (`fp_sep_tight`);
        /// - several, each one the generated pointer harness makes: that harness runs its window
        ///   at either end of its buffer (`footprint_gen_buffer`), and those bytes, widened at
        ///   both ends to the pointers' largest alignment, must fit in the window.
        /// The count must be the placement check's (`watched_fp_arg`), which counts the same
        /// pointers. Over all the call's argument pointers, at most one allocation may hold two
        /// or more of them (`fp_extent_two_groups`).
        #[kanitool::fn_marker = "WatchedFpExtentEndModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_extent_end")]
        fn watched_fp_extent_end(window: usize) {
            if wfp_calls!(spec) != 0 {
                return;
            }
            let f = wfp!();
            if !f.e_begun {
                f.e_ok = false;
                return;
            }
            f.e_begun = false;
            if !f.e_any {
                f.e_ok = (f.a_count == 0) & !f.e_hidden & !fp_extent_two_groups(f);
                return;
            }
            let a = f.e_align;
            let span = core::intrinsics::wrapping_sub(f.e_max, f.e_min);
            // SAFETY: `arith_offset` only computes addresses, which `is_allocated` asks about.
            let start = unsafe { core::intrinsics::arith_offset(f.e_obj, f.e_min as isize) };
            let addr = start as usize;
            let before = if a == 0 { 0 } else { addr % a };
            let end_rem = if a == 0 { 0 } else { core::intrinsics::wrapping_add(addr, span) % a };
            let after = if end_rem == 0 { 0 } else { a - end_rem };
            let widened = core::intrinsics::saturating_add(
                core::intrinsics::saturating_add(before, span),
                after,
            );
            let first = unsafe {
                core::intrinsics::arith_offset(start, core::intrinsics::wrapping_sub(0, before as isize))
            };
            let inside = unsafe { super::mem::is_allocated(start as *const (), span) };
            let widened_inside = unsafe { super::mem::is_allocated(first as *const (), widened) };
            let alone = f.e_count == 1;
            let placed = (f.e_count > 1)
                & (window != 0)
                & f.e_generated
                & (a <= 16)
                & (widened <= window)
                & widened_inside;
            f.e_ok = (f.e_count != 0)
                & (f.e_count == f.a_count)
                & !f.e_hidden
                & !fp_extent_two_groups(f)
                & f.e_aligned
                & inside
                & (alone | placed);
        }

        /// The pointer just stored at `slot` (in memory, or in a union value), if `enabled` (its
        /// variant is the active one): the escape bit is set if it points into the tracked
        /// object. The compiler emits it, in the ungated mode, wherever a pointer is stored in
        /// memory or converted into a union value (`Action::FpEscape`), in specification mode
        /// too. `frame`: `slot` is a local of the storing function (see
        /// `watched_fp_escaped_set`).
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedFpEscapeModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_escape")]
        fn watched_fp_escape(enabled: bool, slot: *const u8, frame: bool, meta: bool) {
            if !enabled || unsafe { WATCHED_FP_X_INERT } {
                return;
            }
            let ptr = unsafe { *(slot as *const *const u8) };
            // A null pointer, at any offset, is in the null object (0), which is no allocation: no
            // place of the program accesses it, so where it is the tracked object (an instance
            // of the choice), the store of such a pointer is no escape.
            let obj = super::mem::pointer_object(ptr);
            if (obj == wfp_m!().tracked_object_id) & (obj != 0) {
                watched_fp_escaped_set(frame);
            }
            // The metadata of a `dyn` pointer, which is a vtable's address when it is a real one.
            if meta {
                let meta = unsafe { *(slot as *const *const u8).wrapping_add(1) };
                if super::mem::pointer_object(meta) == wfp_m!().tracked_object_id {
                    watched_fp_escaped_set(frame);
                }
            }
        }

        /// A word of an argument of a call that a footprint stub replaces, which may carry a
        /// pointer's provenance that the placement check does not count (a function pointer, the
        /// metadata of a `dyn` pointer: `word` 0 or 1 at `slot`), if `enabled` (its variant is
        /// the active one): where it points into the tracked object, the call's placement is
        /// unknown (`Action::FpArgWord`). A real one points into a function or a vtable, never
        /// into an object the program accesses (`WATCHED_FP_X_INERT`).
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedFpArgWordModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_arg_word")]
        fn watched_fp_arg_word(enabled: bool, slot: *const u8, word: usize) {
            if !enabled || (wfp_calls!(spec) != 0) || unsafe { WATCHED_FP_X_INERT } {
                return;
            }
            let ptr = unsafe { *(slot as *const *const u8).wrapping_add(word) };
            if super::mem::pointer_object(ptr) == wfp_m!().tracked_object_id {
                wfp!().a_unknown = true;
            }
        }

        /// A value whose pointers the paths cannot list was stored in memory: the escape bit is
        /// set (`Action::FpEscapeUnknown`; `frame` as for `watched_fp_escape`).
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedFpEscapeUnknownModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_escape_unknown")]
        fn watched_fp_escape_unknown(frame: bool) {
            watched_fp_escaped_set(frame);
        }

        /// Set the escape bit. Unless `frame` (the pointer is stored in a local of the storing
        /// function, which dies with its frame), the store outlives a footprint stub that runs
        /// it (`WATCHED_FP_ESCAPED_KEPT`): a stub runs only frames newer than its call.
        fn watched_fp_escaped_set(frame: bool) {
            unsafe { WATCHED_FP_ESCAPED = true };
            if !frame {
                unsafe { WATCHED_FP_ESCAPED_KEPT = true };
            }
        }

        /// A footprint stub's keep stores the kept pointer at `slot`: where it points into the
        /// tracked object, the escape bit is set, and kept at the stub's return
        /// (`Action::FpEscapeKeep`).
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedFpEscapeKeepModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_escape_keep")]
        fn watched_fp_escape_keep(slot: *const u8) {
            let ptr = unsafe { *(slot as *const *const u8) };
            if super::mem::pointer_object(ptr) == wfp_m!().tracked_object_id {
                unsafe { WATCHED_FP_ESCAPED = true };
                unsafe { WATCHED_FP_ESCAPED_KEPT = true };
            }
        }

        /// A copy of bytes from `src`, or a read through a pointer of a value that holds a union:
        /// where `src` is in a global whose initial data holds a pointer into the tracked
        /// object, the copy may move that pointer into memory that is not initial data, and the
        /// escape bit is set (`Action::FpEscapeIdata`). Typed copies of pointers need no such
        /// site: their stores check the pointer itself (`watched_fp_escape`).
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedFpEscapeIdataModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_escape_idata")]
        fn watched_fp_escape_idata(src: *const u8) {
            if super::mem::idata_points_into(
                super::mem::pointer_object(src),
                wfp_m!().tracked_object_id,
            ) {
                watched_fp_escaped_set(false);
            }
            // A copy without the type may move a pointer that a function stored in its own
            // local, which the bit does not keep past a stub, to memory that outlives it.
            if unsafe { WATCHED_FP_ESCAPED } {
                unsafe { WATCHED_FP_ESCAPED_KEPT = true };
            }
        }

        /// The call of a function that a footprint stub replaces: the escape bit as the caller
        /// left it (`WATCHED_FP_ESCAPED_AT_CALL`). The compiler emits it first at the function's
        /// entry (`Action::FpEscapeAtCall`).
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedFpEscapeAtCallModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_escape_at_call")]
        fn watched_fp_escape_at_call() {
            unsafe { WATCHED_FP_ESCAPED_AT_CALL = WATCHED_FP_ESCAPED };
        }

        /// A footprint stub's return (`Action::FpEscapeRestore`): the escape bit as it was at the
        /// call, or set if a specification or a keep stored a pointer into the tracked object
        /// (`WATCHED_FP_ESCAPED_KEPT`). Everything else that ran since the call is the frames of
        /// the replaced function and of its contract's closures and helpers, which store the
        /// call's own arguments in their own locals, and which end with the call.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedFpEscapeRestoreModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_escape_restore")]
        fn watched_fp_escape_restore() {
            if unsafe { WATCHED_FP_HAVOC_BYTES } >= core::mem::size_of::<*const u8>() {
                unsafe { WATCHED_FP_ESCAPED_KEPT = true };
            }
            unsafe {
                WATCHED_FP_ESCAPED = WATCHED_FP_ESCAPED_AT_CALL || WATCHED_FP_ESCAPED_KEPT;
            }
        }

        /// A footprint stub havocs the `modifies` target at `ptr` (`Action::FpHavoc`, before
        /// `write_any`): where the function could hold a pointer into the tracked object (a pointer
        /// of its call points into it, or it is a global), the target's bytes count toward
        /// `WATCHED_FP_HAVOC_BYTES`. A target of unknown size counts as large.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedFpHavocModel"]
        fn watched_fp_havoc<T: MetaSized>(ptr: *const T) {
            if (wfp_calls!(spec) != 0) || unsafe { WATCHED_FP_X_INERT } {
                return;
            }
            if (wfp!().a_count > 0) || unsafe { WATCHED_FP_X_GLOBAL } {
                // A match, not `Option::unwrap_or`: CBMC's contract instrumentation would
                // instrument that function of `core`, which then gets no write set here.
                let size = match super::mem::checked_size_of_raw(ptr) {
                    Some(size) => size,
                    None => usize::MAX,
                };
                unsafe {
                    WATCHED_FP_HAVOC_BYTES =
                        core::intrinsics::saturating_add(WATCHED_FP_HAVOC_BYTES, size)
                };
            }
        }

        /// Whether the gate's check of the escape bit passes at a footprint stub's call: no
        /// pointer into the tracked object was stored in memory before the call
        /// (`WATCHED_FP_ESCAPED_AT_CALL`), whether or not a pointer of the call points into it:
        /// the function may load a stored pointer through memory that its arguments reach, under
        /// a type that holds no pointer, and access the tracked object through it, which no
        /// proof's run with the harness's own stored values covers. Emitted next to the check of
        /// globals.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedFpGateEscapeOkModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_gate_escape_ok")]
        fn watched_fp_gate_escape_ok() -> bool {
            (wfp_calls!(spec) != 0) || !unsafe { WATCHED_FP_ESCAPED_AT_CALL }
        }

        /// Whether the gate's check of globals passes at a footprint stub's call: no pointer of the
        /// call points into the tracked object, or that object is not a global
        /// (`FootprintState::global_hit`). The compiler emits it next to the gate's check, in the
        /// ungated mode where the gate may pass; outside specification mode only, where the
        /// gate's check fails anyway.
        #[kanitool::fn_marker = "WatchedFpGateGlobalOkModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_gate_global_ok")]
        fn watched_fp_gate_global_ok() -> bool {
            (wfp_calls!(spec) != 0) || !wfp!().global_hit
        }

        /// Whether a footprint stub's gate check passes: in the ungated mode (`ungated`), where the
        /// call's placement is one the footprint's proof covered (`watched_fp_args_end`), outside
        /// the proof of another footprint, and not while a specification is evaluated: a stub in
        /// a contract clause skips its events, but its postcondition's assumption still cuts the
        /// executions of the program that runs the clause.
        #[kanitool::fn_marker = "WatchedFpGateOkModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_gate_ok")]
        fn watched_fp_gate_ok(ungated: bool) -> bool {
            let f = wfp!();
            // The fragment the stub soundness proof covers: no pointer created from an integer
            // exists, and no pointer into the tracked allocation was exposed before the first
            // stub.
            let fragment = !f.exposed_before_stub & !wfp_m!().exposed_values;
            // Nor any loop head that havocked carried tags: the theorem's events are a program's,
            // and such a head is an abstraction of many.
            let fragment = fragment & !f.loop_havocked;
            // Nor the head of any loop with a contract, whether or not it carries tags
            // (`WATCHED_PAST_LOOP_HEAD`): on the path that reaches the code after the loop from
            // the head's havoc, the stores and the exposures of the iterations after the first
            // never ran, so neither the escape bit nor the mark of an exposure before the first
            // stub (`exposed_before_stub`) sees them.
            let fragment = fragment & !fp_past_loop_head();
            // A stub inside a call of the target of a footprint proof runs from the proof's
            // havoc, and the proof's end check relies on what it does: the theorem behind the
            // ungated mode starts from the monitor's initial state and does not cover that.
            let outside_proof = f.depth == 0;
            // The stub's checks end here.
            if wfp_calls!(spec) == 0 {
                f.stub_checks = false;
            }
            (wfp_calls!(spec) == 0) & ungated & f.covered & f.e_ok & fragment & outside_proof
        }

        /// The generated pointer harness made `ptr` for the `i`-th of the pointers it generates
        /// for a call of the proof's target, in its buffer `buf` of `window` bytes or not: whether
        /// it is in the buffer, and where (for `watched_fp_gen_placement`).
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedFpGenNoteModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_gen_note")]
        fn watched_fp_gen_note(ptr: *const u8, buf: *const u8, i: u8, window: usize) {
            let f = wfp!();
            f.g_buf = super::mem::pointer_object(buf);
            f.g_lo = super::mem::pointer_offset(buf);
            f.g_window = window;
            f.g_active = true;
            let k = i as usize;
            if k >= FP_MAX_SEP {
                return;
            }
            let bit = 1u8 << i;
            if super::mem::pointer_object(ptr) == super::mem::pointer_object(buf) {
                f.g_in = f.g_in | bit;
                f.g_off[k] = super::mem::pointer_offset(ptr);
            } else {
                f.g_in = f.g_in & !bit;
            }
        }

        /// Whether one of Kani's memory predicates (`kani::mem`, through `is_allocated`) asks
        /// about `size` bytes at `ptr` that reach past the window of the generated pointer
        /// harness's buffer, after the harness made its pointers. The compiler covers the answer
        /// before each such query in a unit with a generated pointer harness, and the record does
        /// not count a generated proof that reaches the cover: the buffer's extent is not a
        /// caller's, and a clause that sees it can cut executions that a caller's state runs.
        /// Also in specification mode: preconditions are where it matters.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedFpGenExtentModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_gen_extent")]
        fn watched_fp_gen_extent(ptr: *const (), size: usize) -> bool {
            let f = wfp!();
            if !f.g_active || super::mem::pointer_object(ptr) != f.g_buf {
                return false;
            }
            // The window starts `g_lo` bytes into the buffer: a byte before it is past it too.
            let offset = super::mem::pointer_offset(ptr);
            if offset < f.g_lo {
                return true;
            }
            let offset = offset - f.g_lo;
            (offset > f.g_window) || (size > f.g_window - offset)
        }

        /// Whether that query asks about bytes outside the live allocation that `ptr` points
        /// into. The compiler covers the answer next to `watched_fp_gen_extent`'s, and the record
        /// counts a generated proof that reaches it for no instantiation, for the
        /// separate-allocations case too: the separate cover's allocations end where their
        /// pointees or ranges do (`fp_sep_tight`), and a caller's need not.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedFpGenOutsideModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_gen_outside")]
        fn watched_fp_gen_outside(ptr: *const (), size: usize) -> bool {
            let offset = super::mem::pointer_offset(ptr);
            // SAFETY: `arith_offset` only computes the address of the object's first byte.
            let base = unsafe {
                core::intrinsics::arith_offset(
                    ptr as *const u8,
                    core::intrinsics::wrapping_sub(0, offset as isize),
                )
            };
            let live = unsafe { super::mem::is_allocated(base as *const (), 0) };
            live & !unsafe { super::mem::is_allocated(ptr, size) }
        }

        /// The placement of the `count` pointers that the generated pointer harness made for a
        /// call of the proof's target, after the call returned, as a number for the record's
        /// placement covers: with `w` the window's size plus one, the sum over the pointers in
        /// the buffer of `(1 + offset - min) * w^i`, where `min` is the least of their offsets;
        /// `usize::MAX` where fewer than two are in the buffer (a placement the generated harness
        /// does not stand for). The compiler covers each placement that the window admits
        /// (`generate_pointers`).
        #[kanitool::fn_marker = "WatchedFpGenPlacementModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_gen_placement")]
        fn watched_fp_gen_placement(count: u8, window: usize) -> usize {
            let f = wfp!();
            // Unrolled over the `FP_MAX_SEP` pointers: a loop here would take the harness's
            // unwinding bound.
            let min = fp_min(fp_gen_offset(f, count, 0), fp_gen_offset(f, count, 1));
            let min = fp_min(min, fp_min(fp_gen_offset(f, count, 2), fp_gen_offset(f, count, 3)));
            let min = fp_min(min, fp_min(fp_gen_offset(f, count, 4), fp_gen_offset(f, count, 5)));
            let min = fp_min(min, fp_min(fp_gen_offset(f, count, 6), fp_gen_offset(f, count, 7)));
            let inside = fp_gen_used(f, count, 0) as u8
                + fp_gen_used(f, count, 1) as u8
                + fp_gen_used(f, count, 2) as u8
                + fp_gen_used(f, count, 3) as u8
                + fp_gen_used(f, count, 4) as u8
                + fp_gen_used(f, count, 5) as u8
                + fp_gen_used(f, count, 6) as u8
                + fp_gen_used(f, count, 7) as u8;
            if inside < 2 {
                return usize::MAX;
            }
            let w = core::intrinsics::wrapping_add(window, 1);
            // `digit(i) * w^i`, summed, by Horner's rule from the last pointer.
            let index = fp_gen_digit(f, count, 7, min);
            let index = fp_horner_step(index, w, fp_gen_digit(f, count, 6, min));
            let index = fp_horner_step(index, w, fp_gen_digit(f, count, 5, min));
            let index = fp_horner_step(index, w, fp_gen_digit(f, count, 4, min));
            let index = fp_horner_step(index, w, fp_gen_digit(f, count, 3, min));
            let index = fp_horner_step(index, w, fp_gen_digit(f, count, 2, min));
            let index = fp_horner_step(index, w, fp_gen_digit(f, count, 1, min));
            fp_horner_step(index, w, fp_gen_digit(f, count, 0, min))
        }

        /// One step of Horner's rule for the placement's number, `index * w + digit`, wrapping.
        fn fp_horner_step(index: usize, w: usize, digit: usize) -> usize {
            core::intrinsics::wrapping_add(core::intrinsics::wrapping_mul(index, w), digit)
        }

        /// The lesser of `a` and `b`. These helpers are functions of the model, not closures or
        /// methods of `core` such as `Ord::min`: the aliasing checks instrument those, and the
        /// references they take would run the monitor on the model's own computations; and CBMC's
        /// contract instrumentation instruments every function of `core` the model calls, which
        /// then gets no write set there (the model's arithmetic uses intrinsics).
        fn fp_min(a: usize, b: usize) -> usize {
            if a < b { a } else { b }
        }

        /// Whether the `i`-th of the `count` pointers that the generated pointer harness made is
        /// in its buffer (`watched_fp_gen_note`).
        fn fp_gen_used(f: &FootprintState, count: u8, i: u8) -> bool {
            (i < count) & (f.g_in & (1u8 << i) != 0)
        }

        /// The offset in the buffer of the `i`-th pointer if it is there, `usize::MAX` if not.
        fn fp_gen_offset(f: &FootprintState, count: u8, i: u8) -> usize {
            if fp_gen_used(f, count, i) { f.g_off[i as usize] } else { usize::MAX }
        }

        /// The `i`-th pointer's digit in the placement's number: one more than its offset from
        /// `min`, the least of them, if it is in the buffer, and 0 if not.
        fn fp_gen_digit(f: &FootprintState, count: u8, i: u8, min: usize) -> usize {
            if fp_gen_used(f, count, i) { 1 + (f.g_off[i as usize] - min) } else { 0 }
        }

        /// The start of the proof's check that the top-level call of its target has each pointer
        /// argument alone in its allocation.
        #[kanitool::fn_marker = "WatchedFpSepBeginModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_sep_begin")]
        fn watched_fp_sep_begin() {
            let f = wfp!();
            f.sep_n = 0;
            f.sep_ok = true;
        }

        /// Whether the object `obj` is among the first `n` of `objs`.
        fn fp_sep_seen(objs: &[usize; FP_MAX_SEP], n: u8, obj: usize) -> bool {
            ((n > 0) && (objs[0] == obj))
                | ((n > 1) && (objs[1] == obj))
                | ((n > 2) && (objs[2] == obj))
                | ((n > 3) && (objs[3] == obj))
                | ((n > 4) && (objs[4] == obj))
                | ((n > 5) && (objs[5] == obj))
                | ((n > 6) && (objs[6] == obj))
                | ((n > 7) && (objs[7] == obj))
        }

        /// One pointer of the target's arguments, at `ptr`: alone in its allocation; its pointee's
        /// size, for the extents of that allocation at the end of the snapshot (`fp_sep_tight`).
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedFpSepModel"]
        fn watched_fp_sep<T: MetaSized>(ptr: *const T) {
            let f = wfp!();
            // A null pointer points into no allocation, so no other pointer shares one with it,
            // and the placement check of the stubs does not count it (`watched_fp_arg`).
            if (ptr as *const u8).is_null() {
                return;
            }
            if f.sep_n as usize >= FP_MAX_SEP {
                f.sep_ok = false;
                return;
            }
            let obj = super::mem::pointer_object(ptr as *const u8);
            if fp_sep_seen(&f.sep_objs, f.sep_n, obj) {
                f.sep_ok = false;
            }
            // A pointer into a global: the function's body can name the global, so the proof's
            // executions with it do not stand for a caller's executions with a pointer into one
            // of its own allocations.
            if super::mem::is_global_object(obj) {
                f.sep_ok = false;
            }
            let k = f.sep_n as usize;
            f.sep_objs[k] = obj;
            f.sep_ptrs[k] = ptr as *const u8;
            match super::mem::checked_size_of_raw(ptr) {
                Some(size) => f.sep_size[k] = size,
                None => f.sep_ok = false,
            }
            f.sep_n = f.sep_n + 1;
        }

        /// Whether the allocation of the `k`-th pointer argument of the top-level call
        /// (`watched_fp_sep`) starts at it and ends where its pointee or the last range of the
        /// footprint in it ends, as the snapshot of that call saw them (`fp_x_note`). A caller's
        /// allocation holds those bytes (the stub's range check, and the pointee's in its extent
        /// check), so it starts no later and ends no earlier: an access or a pointer offset out of
        /// the caller's allocation is out of this one, and a query of Kani's memory predicates
        /// inside this one is inside the caller's (one outside an allocation voids the proof,
        /// `watched_fp_gen_outside`). The ungated mode's separate-allocations case relies on it
        /// (`watched_fp_extent_end`).
        fn fp_sep_tight(f: &FootprintState, k: usize) -> bool {
            if k >= f.sep_n as usize {
                return true;
            }
            let obj = f.sep_objs[k];
            let size = f.sep_size[k];
            let slot = fp_x_slot(f, obj);
            let end = if (slot < FP_MAX_SEP) && (f.x_end[slot] > size) { f.x_end[slot] } else { size };
            // An empty pointee, without a range of the footprint in its object, is never tight:
            // no memory predicate tells an empty allocation at the pointer from a larger one that
            // the pointer sits inside, and a pointer offset is checked against the whole
            // allocation.
            if end == 0 {
                return false;
            }
            let thin = f.sep_ptrs[k] as *const ();
            (super::mem::pointer_offset(f.sep_ptrs[k]) == 0)
                & unsafe { super::mem::is_allocated(thin, end) }
                & !unsafe { super::mem::is_allocated(thin, core::intrinsics::saturating_add(end, 1)) }
        }

        /// The extents of the separate cover, at the end of the snapshot of the top-level call
        /// (`watched_fp_sim_end`): every pointer argument's allocation tight (`fp_sep_tight`),
        /// and no range of the footprint in more objects than the notes hold.
        fn fp_sep_tight_all(f: &FootprintState) -> bool {
            // Unrolled over the `FP_MAX_SEP` pointers: a loop here would take the harness's
            // unwinding bound.
            !f.x_over
                & fp_sep_tight(f, 0)
                & fp_sep_tight(f, 1)
                & fp_sep_tight(f, 2)
                & fp_sep_tight(f, 3)
                & fp_sep_tight(f, 4)
                & fp_sep_tight(f, 5)
                & fp_sep_tight(f, 6)
                & fp_sep_tight(f, 7)
        }

        /// Whether the top-level call's pointer arguments each had an allocation that started at
        /// it and ended where its pointee or the footprint's last range in it ended
        /// (`fp_sep_tight_all`, at the end of its snapshot): the compiler adds it to the separate
        /// cover at the call's return (`kani_metadata::FOOTPRINT_PROOF_SEPARATE_COVER`).
        #[kanitool::fn_marker = "WatchedFpSepTightModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_sep_tight")]
        fn watched_fp_sep_tight() -> bool {
            wfp!().sep_tight
        }

        /// Whether the generated pointer harness put none of the pointers it makes for this call
        /// of the proof's target in its buffer (`watched_fp_gen_note`): all of them are the
        /// harness's own. The compiler takes it at the call's entry, with the separate check
        /// (`Action::FpSepEnd`), for the cover of its return that the separate case must not
        /// satisfy (`kani_metadata::FOOTPRINT_PROOF_NOT_SEPARATE_COVER_PREFIX`).
        #[kanitool::fn_marker = "WatchedFpSepOwnModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_sep_own")]
        fn watched_fp_sep_own() -> bool {
            wfp!().g_in == 0
        }

        /// A pointer of the target's arguments that the instrumentation cannot find: the check
        /// fails.
        #[kanitool::fn_marker = "WatchedFpSepUnknownModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_sep_unknown")]
        fn watched_fp_sep_unknown() {
            wfp!().sep_ok = false;
        }

        /// The end of that check: whether this is the top-level call of the proof's target
        /// (`status` 1) and every pointer argument is alone in its allocation. The compiler
        /// covers it (`kani_metadata::FOOTPRINT_PROOF_SEPARATE_COVER_PREFIX`).
        #[kanitool::fn_marker = "WatchedFpSepEndModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_sep_end")]
        fn watched_fp_sep_end(status: u8) -> bool {
            (status == 1) & (wfp_calls!(spec) == 0) & wfp!().sep_ok
        }

        /// One access of a footprint stub, against the caller's state.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedFpEventModel"]
        #[allow(clippy::too_many_arguments)]
        fn watched_fp_event<T: MetaSized>(
            tag: u8,
            ptr: *const T,
            lo: usize,
            hi: usize,
            elem: usize,
            unit: u8,
            is_write: bool,
            may_wild: bool,
        ) -> u8 {
            if wfp_calls!(spec) != 0 {
                return FP_OK;
            }
            let s = wfp_m!();
            let (obj, start, size) = fp_range(ptr, lo, hi, elem, unit);
            if !watched_m::watched_covers(s, obj, start, size) {
                return FP_OK;
            }
            // The proof's harness after the call, as for every access and deallocation at the byte
            // (`kani_aliasing_watched!`): an event of a stub inside a call of a proof's target
            // touches the tracked byte, so the harness's state there is not restored after the
            // call; after a call that touched the byte, an event in the proof's harness fails as
            // undecided. Without this, a later read would be checked against a stale state.
            if fp_after_call_event() {
                return FP_UNKNOWN_POST;
            }
            if watched_m::watched_fp_wild(s, tag, may_wild) {
                return FP_UNKNOWN_WILD;
            }
            // The instrumentation checks a `frees` item as a deallocation (`Action::FpItem`).
            let free = unit == FP_UNIT_FREE;
            let code = if free {
                watched_m::watched_dealloc_hint(s, tag, may_wild)
            } else {
                watched_m::watched_access_hint(s, tag, is_write, may_wild)
            };
            watched_poison(code, is_write | free, free)
        }

        /// The source of keep `keep` of the proof's footprint (a `returns` or `stores` item), at
        /// the snapshot: its tag as the body receives it, which the end check compares with the
        /// kept pointer's.
        #[kanitool::fn_marker = "WatchedFpKeepSrcModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_keep_src")]
        fn watched_fp_keep_src(tag: u8, keep: u8) {
            let f = wfp!();
            if (wfp_calls!(spec) != 0) | (f.depth != 1) | !f.begun {
                return;
            }
            f.pk_src[keep as usize] = tag;
        }

        /// A `where` clause of keep `keep`: the kept pointer has the permission `perm` at the
        /// bytes `lo..hi` (in the `unit`s of `fp_range`) relative to the source pointer `ptr`,
        /// where its own pointee does not cover them. For the proof at the snapshot (`stub`
        /// false), or for a stub before its keeps. The first clause that covers the tracked byte
        /// counts.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedFpKeepWhereModel"]
        #[allow(clippy::too_many_arguments)]
        fn watched_fp_keep_where<T: MetaSized>(
            ptr: *const T,
            lo: usize,
            hi: usize,
            elem: usize,
            unit: u8,
            perm: u8,
            keep: u8,
            stub: bool,
        ) {
            let f = wfp!();
            if (wfp_calls!(spec) != 0) | (!stub & ((f.depth != 1) | !f.begun)) {
                return;
            }
            let (obj, start, size) = fp_range(ptr, lo, hi, elem, unit);
            let covers = watched_m::watched_covers(wfp_m!(), obj, start, size);
            let k = keep as usize;
            let lazy = watched_m::WATCHED_FP_PERM_LAZY;
            if stub {
                if covers & (f.sk_where[k] == lazy) {
                    f.sk_where[k] = perm;
                }
            } else if covers & (f.pk_where[k] == lazy) {
                f.pk_where[k] = perm;
            }
        }

        /// The declared node of a pointer `ptr` that a keep of kind `kind` keeps, at the tracked
        /// byte: the keep's `as` permission `perm` where its own pointee covers the byte, else
        /// `where_perm` (a `where` clause), else the permission of a new borrow of its type; and
        /// whether the keep is a `Cell` there, which has no node (`watched_is_cell`, the decision
        /// `watched_new_borrow` makes). Also whether `ptr` is in the tracked object, whether its
        /// pointee covers the byte, and whether the byte is in an `UnsafeCell` of it (bit `i` of
        /// `cell_mask` is byte `i` of the pointee).
        fn fp_keep_node<T>(
            ptr: *const T,
            kind: u8,
            perm: u8,
            where_perm: u8,
            cell_mask: u64,
            freeze: bool,
        ) -> (u8, bool, bool, bool, bool) {
            let s = wfp_m!();
            let thin = ptr as *const u8;
            let obj = super::mem::pointer_object(thin);
            let offset = super::mem::pointer_offset(thin);
            let covers = watched_m::watched_covers(s, obj, offset, const { size_of::<T>() });
            let in_cell = cell_mask != 0 && covers && {
                let index = s.tracked_offset - offset;
                index < 64 && (cell_mask >> index) & 1 != 0
            };
            let is_shared = kind == FP_KEEP_SHR;
            let is_cell = watched_m::watched_is_cell(covers, in_cell, freeze, is_shared);
            let retag = watched_m::watched_fp_retag_perm(covers, in_cell, freeze, is_shared);
            let lazy = watched_m::WATCHED_FP_PERM_LAZY;
            let node = if covers {
                if perm == lazy { retag } else { perm }
            } else if where_perm != lazy {
                where_perm
            } else {
                retag
            };
            (node, is_cell, obj == s.tracked_object_id, covers, in_cell)
        }

        /// The pointer `ptr`, tagged `tag`, that keep `keep` of the proof's footprint keeps, at
        /// the end of the body: its kind `kind`, its `as` permission `perm`, and for
        /// `same(ret...)` the keep `other` whose tag it has. Recorded for the end check
        /// (`watched_fp_keep_check`).
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedFpKeptModel"]
        #[allow(clippy::too_many_arguments)]
        fn watched_fp_kept<T>(
            tag: u8,
            ptr: *const T,
            keep: u8,
            kind: u8,
            perm: u8,
            cell_mask: u64,
            freeze: bool,
            other: u8,
        ) {
            let f = wfp!();
            if (wfp_calls!(spec) != 0) | (f.depth != 1) | !f.begun {
                return;
            }
            let k = keep as usize;
            let (node, is_cell, in_object, _, _) =
                fp_keep_node(ptr, kind, perm, f.pk_where[k], cell_mask, freeze);
            f.pk_tag[k] = tag;
            f.pk_kind[k] = kind;
            f.pk_other[k] = other;
            f.pk_node[k] = node;
            let bit = 1u8 << keep;
            f.pk_seen = f.pk_seen | bit;
            let keeps = (kind == FP_KEEP_MUT) | (kind == FP_KEEP_SHR);
            f.pk_cell = if is_cell & keeps { f.pk_cell | bit } else { f.pk_cell & !bit };
            f.pk_in_object =
                if in_object { f.pk_in_object | bit } else { f.pk_in_object & !bit };
        }

        /// The end check of keep `keep` of the proof's footprint, if the body kept its pointer into
        /// the tracked object: a pointer into another object never accesses the tracked byte, and
        /// its tag says nothing about it (its source's tag, which the havoc chose, may still have
        /// bits). Undecided if the kept tag is unknown, created from an integer or of a wildcard
        /// tree. For every slot filled at the snapshot, a new borrow (`keep_mut`, `keep_shr`) has
        /// its source's bit, as the stub's keep will; `same(src)` is the source's tag,
        /// `same(ret...)` the other keep's. If the body filled `W` and a new borrow is below it,
        /// the declared node must be at or below `W`'s, and a `Cell` keep is undecided: no run of
        /// the stub watches the tag the body created above it. The result accumulates in `pk_ok`
        /// (`watched_fp_keeps_end`).
        #[kanitool::fn_marker = "WatchedFpKeepCheckModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_keep_check")]
        fn watched_fp_keep_check(keep: u8) {
            let f = wfp!();
            if (wfp_calls!(spec) != 0) | (f.depth != 1) | !f.begun {
                return;
            }
            let bit = 1u8 << keep;
            if f.pk_seen & f.pk_in_object & bit == 0 {
                return;
            }
            // A kept pointer into the tracked object, which the call allocated: no keep of a source
            // describes it (keeps of fresh memory are not supported yet). In this instance no slot
            // is filled at the snapshot (the memory is new), so the bits' comparison below would
            // hold for any tag: the check fails as undecided.
            if watched_m::watched_fp_after_call_allocated(&f.after_call) {
                super::unsupported(
                    "Kani's aliasing checks cannot check this footprint: a pointer it keeps \
                     (`returns`, `stores`) points into memory the function allocated, which \
                     footprints do not describe yet",
                );
            }
            let k = keep as usize;
            let s = wfp_m!();
            let tag = f.pk_tag[k];
            let kind = f.pk_kind[k];
            let wild = (tag <= 0xE0) & (s.tree_count != 0) && (watched_m::watched_tree_of(s, tag) != 0);
            if (tag == watched_m::WATCHED_UNKNOWN_TAG) | (tag == watched_m::WATCHED_EXPOSED_TAG) | wild {
                super::unsupported(
                    "Kani's aliasing checks cannot check this footprint: a pointer it keeps \
                     (`returns`, `stores`) has, when the function returns, a tag they do not know \
                     or the tag of a pointer created from an integer",
                );
            }
            let m = f.m1.chosen;
            let src = f.pk_src[k];
            let keeps = (kind == FP_KEEP_MUT) | (kind == FP_KEEP_SHR);
            let other = f.pk_other[k];
            let ok = if keeps {
                // A new borrow: `watched_fp_keep_verdict` has the check.
                let (passes, cell_below_w, below_w) = watched_m::watched_fp_keep_verdict(
                    s,
                    m,
                    tag,
                    src,
                    f.pk_cell & bit != 0,
                    f.pk_node[k],
                );
                if cell_below_w {
                    super::unsupported(
                        "Kani's aliasing checks cannot check this footprint: a pointer it keeps as \
                         a `Cell` (a shared reference at `UnsafeCell` bytes) is below a reference \
                         the function created, which footprints do not describe yet",
                    );
                }
                if below_w {
                    f.pk_below_w = core::intrinsics::saturating_add(f.pk_below_w, 1);
                }
                passes
            } else {
                let below = watched_m::watched_below(tag);
                let same_ok = if kind == FP_SAME_SRC {
                    tag == src
                } else if kind == FP_SAME_RET {
                    (f.pk_seen & (1u8 << other) != 0) && (tag == f.pk_tag[other as usize])
                } else {
                    // A kind the macros do not make: the check fails.
                    false
                };
                // Where the body filled `W` and the kept pointer is below it: `same(src)` has the
                // source's tag, which no tag the body created is above.
                let w_body = (s.chosen & 1 != 0) & (m & 1 == 0) & (below & 1 != 0);
                same_ok & (!w_body | (kind != FP_SAME_SRC))
            };
            f.pk_ok = f.pk_ok & ok;
        }

        /// The end of the keeps' checks of the proof: whether every keep's check passed. Two
        /// kept pointers below one Reserved tag with interior mutability that the body created
        /// are undecided: the stub's two keeps are siblings, and a foreign write leaves such a
        /// node higher than the local write the body's tag sees.
        #[kanitool::fn_marker = "WatchedFpKeepsEndModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_keeps_end")]
        fn watched_fp_keeps_end() -> bool {
            let f = wfp!();
            if (wfp_calls!(spec) != 0) | (f.depth != 1) | !f.begun {
                return true;
            }
            if (f.pk_below_w >= 2) & watched_m::watched_fp_w_reserved_im(wfp_m!()) {
                super::unsupported(
                    "Kani's aliasing checks cannot check this footprint: two pointers it keeps are \
                     below one interior-mutable reference the function created, which footprints \
                     do not describe yet",
                );
            }
            f.pk_ok
        }

        /// Whether the proof's keeps' check counted two or more kept new borrows below a `W` the
        /// body filled (`pk_below_w`, from `watched_fp_keep_verdict`'s third result): the stub
        /// theorem covers at most one per instance. The compiler covers it at the return of the
        /// proof's top-level call (`FOOTPRINT_PROOF_KEPT_BELOW_ONE_COVER_PREFIX`), whatever `W`'s
        /// permission; the record can lift the keeps' bound only where no execution satisfies it.
        #[kanitool::fn_marker = "WatchedFpKeptBelowOneModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_kept_below_one")]
        fn watched_fp_kept_below_one() -> bool {
            wfp!().pk_below_w >= 2
        }

        /// The start of a footprint stub's keeps (mark 7). A stub in specification mode keeps
        /// nothing (its keeps give unknown tags), and must not clear the keeps of the stub that
        /// runs it.
        #[kanitool::fn_marker = "WatchedFpKeepsBeginModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_keeps_begin")]
        fn watched_fp_keeps_begin() {
            if wfp_calls!(spec) != 0 {
                return;
            }
            let f = wfp!();
            if f.stub_checks | f.stub_keeps {
                super::unsupported(MSG_FP_STUB_IN_CHECKS);
            }
            f.stub_keeps = true;
            f.sk_where = [watched_m::WATCHED_FP_PERM_LAZY; FP_MAX_KEEPS];
            f.sk_seen = 0;
        }

        /// The end of a footprint stub's keeps (mark 13).
        #[kanitool::fn_marker = "WatchedFpKeepsDoneModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_keeps_done")]
        fn watched_fp_keeps_done() {
            if wfp_calls!(spec) != 0 {
                return;
            }
            wfp!().stub_keeps = false;
        }

        /// Keep `keep` of a footprint stub (a `returns` or `stores` item), after the
        /// postconditions: the tag of the kept pointer `ptr`, from its source's tag `src`.
        /// `same(src)` gives `src`, `same(ret...)` the tag of keep `other`. A new borrow
        /// (`keep_mut`, `keep_shr`) is unknown from an unknown source, one created from an
        /// integer or of a wildcard tree, and another allocation's from another allocation's;
        /// otherwise it is `watched_new_borrow` from the source, without its read (the footprint
        /// lists it), unprotected, which may fill `W` only (not `T`: it is unprotected; not the
        /// exposure slots: wildcard accesses fail as undecided after a stub). If it fills `W`,
        /// `W`'s node becomes the declared one (`watched_lower`).
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedFpKeepModel"]
        #[allow(clippy::too_many_arguments)]
        fn watched_fp_keep<T>(
            src: u8,
            ptr: *const T,
            keep: u8,
            kind: u8,
            perm: u8,
            cell_mask: u64,
            freeze: bool,
            other: u8,
        ) -> u8 {
            if wfp_calls!(spec) != 0 {
                return watched_m::WATCHED_UNKNOWN_TAG;
            }
            let f = wfp!();
            let k = keep as usize;
            let tag = if kind == FP_SAME_SRC {
                src
            } else if kind == FP_SAME_RET {
                if f.sk_seen & (1u8 << other) != 0 {
                    f.sk_tag[other as usize]
                } else {
                    watched_m::WATCHED_UNKNOWN_TAG
                }
            } else if (kind == FP_KEEP_MUT) | (kind == FP_KEEP_SHR) {
                fp_keep_new(src, ptr, kind, perm, f.sk_where[k], cell_mask, freeze)
            } else {
                // A kind the macros do not make: a tag the checks do not know.
                watched_m::WATCHED_UNKNOWN_TAG
            };
            f.sk_tag[k] = tag;
            f.sk_seen = f.sk_seen | (1u8 << keep);
            tag
        }

        /// The new borrow of a keep (`watched_fp_keep`): the kept pointer's place and kind at the
        /// tracked byte (`fp_keep_node`), and a pick, for `watched_fp_keep_new`, which has the
        /// keep's logic.
        fn fp_keep_new<T>(
            src: u8,
            ptr: *const T,
            kind: u8,
            perm: u8,
            where_perm: u8,
            cell_mask: u64,
            freeze: bool,
        ) -> u8 {
            let (node, _, in_object, covers, in_cell) =
                fp_keep_node(ptr, kind, perm, where_perm, cell_mask, freeze);
            // `any_raw` is a hook, which the checks do not instrument.
            let pick: u8 = super::any_raw();
            watched_m::watched_fp_keep_new(
                wfp_m!(),
                src,
                in_object,
                covers,
                in_cell,
                freeze,
                kind == FP_KEEP_SHR,
                node,
                pick,
            )
        }

        /// The check of an access's result in the wrappers of `kani_aliasing_watched!`: whether
        /// the access through `tag` at the tracked byte is a wildcard access that fails as
        /// undecided in the proof of a footprint or after a stub (footprints describe no exposure).
        fn fp_wild_undecided(tag: u8, may_wild: bool) -> bool {
            // Idle: depth 0, no stub and no havocked loop.
            if fp_idle() {
                return false;
            }
            let f = wfp!();
            ((f.depth != 0) | f.stubbed | f.loop_havocked)
                && watched_m::watched_fp_wild(wfp_m!(), tag, may_wild)
        }

        /// In assume mode, assume that the access result `code` is not undefined behavior; in the
        /// harness's own execution (`fp_real_choice`), check it.
        fn fp_assume_result(code: u8) {
            // Idle: no assume mode.
            if fp_idle() {
                return;
            }
            if wfp!().assume {
                if wfp!().pre_unknown {
                    super::unsupported(MSG_FP_PRE_UNKNOWN);
                }
                // Not after an earlier report of the run (`watched_after_report`). The result then
                // reaches the instrumentation's checks, which report it too, with their own label.
                if fp_real_choice() {
                    super::assert(
                        !fp_is_ub(code) | watched_after_report(),
                        "undefined behavior at the call of the function whose footprint the \
                         harness proves: its entry retags or protector ends violate the borrow \
                         state of the harness's own pointers. This report may be a false alarm: \
                         Kani computed it in the proof of a footprint, from the state of a caller \
                         that agrees with the harness only at the references its checks watch",
                    );
                } else {
                    super::assume(!fp_is_ub(code));
                }
            }
        }

        const MSG_FP_UNKNOWN_ENTRY: &str = "Kani's aliasing checks cannot check the call of the \
            function whose footprint the harness proves: it passes a reference into this memory's \
            allocation whose provenance they do not know";

        /// A protected retag in assume mode (the entry retags of the proof's top-level call) of a
        /// pointer into the tracked object, through a tag above `0xE0`, one the havoc keeps
        /// (`watched_fp_havoc_tag`: unknown, created from an integer, or another allocation's):
        /// undecided. The instances Kani runs keep the argument's tag unknown, and do not show the
        /// footprint for a caller where it is known: there the retag can fill `W` at the byte
        /// with a protected node, which a later foreign read makes conflicted, and the end check
        /// fails where every instance Kani runs passes (the stub soundness proof's
        /// `theorem_unknown_ref_counterexample`; with this rule, `theorem_unknown_ref_ruled`).
        /// A retag that reads the byte is undecided already, through its read.
        fn fp_unknown_entry_retag(parent: u8, in_object: bool, is_protected: bool) {
            // Idle: no assume mode.
            if fp_idle() {
                return;
            }
            if wfp!().assume & is_protected & in_object & (parent > 0xE0) {
                super::unsupported(MSG_FP_UNKNOWN_ENTRY);
            }
        }

        /// Whether a deallocation at the tracked byte fails as undecided: inside a call of the
        /// proof's target, of memory that existed when the target was called, unless a `frees` item
        /// of the footprint covers the tracked byte (the stub frees no other memory).
        fn fp_free_undecided() -> bool {
            // Idle: depth 0.
            if fp_idle() {
                return false;
            }
            let f = wfp!();
            (f.depth != 0) & !watched_m::watched_fp_after_call_allocated(&f.after_call) & !f.freed
        }

        /// An exposure of a pointer into the tracked allocation (`tracked`) inside a call of the
        /// proof's target fails as undecided: footprints do not describe exposure.
        fn fp_expose_check(tracked: bool) {
            // Only an exposure into the tracked allocation reaches the state (and ends its idle
            // state): it is recorded for later stubs.
            if !tracked {
                return;
            }
            if !wfp!().stubbed {
                wfp!().exposed_before_stub = true;
            }
            if wfp!().depth != 0 {
                super::unsupported(
                    "Kani's aliasing checks cannot check this exposure in the proof of a \
                     footprint: footprints do not describe which pointers a function exposes",
                );
            }
        }

        /// A pointer created from an integer: in the ungated mode, after a footprint stub began,
        /// undecided (the stub soundness proof covers no pointer created from an integer after a
        /// stub).
        fn fp_note_int_pointer() {
            // Idle: no stub, and the gate is not lifted.
            if fp_idle() {
                return;
            }
            let f = wfp!();
            if f.ungated & f.stubbed {
                super::unsupported(
                    "Kani's aliasing checks cannot check a pointer created from an integer after a \
                     footprint stub, in the ungated mode of footprints",
                );
            }
        }

        const MSG_FP_CHECK_DEPTH: &str = "Kani's aliasing checks cannot check this proof of a \
            footprint: the function's check closure runs at a call other than the harness's call of \
            the function";

        /// How many calls of the proof's target are running (`FootprintState::depth`).
        #[kanitool::fn_marker = "WatchedFpDepthModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_depth")]
        fn watched_fp_depth() -> u8 {
            wfp!().depth
        }

        /// Whether a call of the proof's target is running (contract depth 1 or more).
        fn fp_in_proof() -> bool {
            // Idle: depth 0.
            if fp_idle() {
                return false;
            }
            wfp!().depth != 0
        }

        // Loops with a contract that carry pointers (`-Z aliasing-footprints`; the compiler's
        // `Action::FpLoop`). A carried pointer is a pointer local that the loop assigns and that is
        // live at its head; without footprints, the head of a loop with a contract gives it the
        // unknown tag. With them it gets any tag consistent with the head instead: after the head's
        // `ForgetAll`, the choice of a `W` that an earlier iteration filled
        // (`watched_fp_loop_begin`) and the tag of each carried pointer (`watched_fp_loop_tag`);
        // then the head's roots and `LoopHead`; then that `W`'s node (`watched_fp_loop_fill`), and
        // the clauses below, assumed. Where the loop starts and where each iteration ends, the
        // clauses are checked, failing as undecided: each carried pointer has a tag the havoc can
        // choose (`known`) and every filled slot `W` or `T` above it allows the strongest access
        // the program may make through it (`usable`, `watched_fp_loop_clause`); and the relations
        // between the slots `W` and `T` above the loop's pointers that held where the loop started
        // still hold (`watched_fp_loop_rel_clause`): each tag is havocked on its own, and without
        // them a carried pointer could lose a slot that another pointer, carried or not, keeps,
        // which would make their accesses foreign to each other. The clauses read only `W` and
        // `T`, not the exposure slots (`watched_m::watched_fp_usable`).

        const MSG_FP_LOOP_UNGATED: &str = "Kani's aliasing checks cannot check this loop in the \
            ungated mode of footprints: the stub soundness proof covers no loop that carries \
            pointers from one iteration to the next after a footprint stub";

        /// The head of a loop that carries pointers starts, after CBMC havocked the loop's write
        /// set: whether `W`, free where the loop started (`snapshot`), holds a node that an earlier
        /// iteration created, and which slots filled where the loop started are its ancestors; and
        /// the mark that a loop head havocked carried tags (`loop_havocked`).
        #[kanitool::fn_marker = "WatchedFpLoopBeginModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_loop_begin")]
        fn watched_fp_loop_begin(snapshot: *const WatchedStates) {
            if wfp_calls!(spec) != 0 {
                return;
            }
            let f = wfp!();
            // Not in the ungated mode after a stub: the theorem of the ungated mode is about a
            // program's events, which a loop head's abstraction is not. Inside the proof of a
            // footprint, before any stub, the head is the loop theorems' (the latch's checks
            // transfer from the head's view to every real iteration, and the end check after the
            // loop to the real body's), so the proof's end check covers the real body.
            if f.ungated & f.stubbed {
                super::unsupported(MSG_FP_LOOP_UNGATED);
            }
            // SAFETY: the compiler passes the ghost local that `watched_aliasing_loop_entry`
            // wrote.
            let e = unsafe { &(*snapshot).m };
            let (fill, anc, ok) = watched_m::watched_fp_loop_w(
                e,
                super::any_raw::<u8>() & 1 == 1,
                super::any_raw(),
            );
            super::assume(ok);
            f.lc_fill = fill;
            f.lc_anc = anc;
            f.loop_havocked = true;
        }

        /// The tag of the carried pointer `ptr` at the head: if it points into the
        /// tracked object (CBMC havocked it), any tag of the allocation's own tree consistent
        /// with the slots of the head, those filled where the loop started (`snapshot`) and the
        /// `W` of `watched_fp_loop_begin`; otherwise `WATCHED_OTHER_TAG`.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedFpLoopTagModel"]
        fn watched_fp_loop_tag<T: MetaSized>(snapshot: *const WatchedStates, ptr: *const T) -> u8 {
            if wfp_calls!(spec) != 0 {
                return watched_m::WATCHED_UNKNOWN_TAG;
            }
            let obj = super::mem::pointer_object(ptr as *const u8);
            if (obj == 0) | (obj != wfp_m!().tracked_object_id) {
                return watched_m::WATCHED_OTHER_TAG;
            }
            let f = wfp!();
            // SAFETY: as for `watched_fp_loop_begin`.
            let e = unsafe { &(*snapshot).m };
            let (tag, ok) =
                watched_m::watched_fp_loop_tag(e, f.lc_fill, f.lc_anc, super::any_raw());
            super::assume(ok);
            tag
        }

        /// After the head's `LoopHead`, which reset the slots to those filled where the loop
        /// started: `W`'s node, if `watched_fp_loop_begin` chose that an earlier iteration
        /// filled it.
        #[kanitool::fn_marker = "WatchedFpLoopFillModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_loop_fill")]
        fn watched_fp_loop_fill() {
            if wfp_calls!(spec) != 0 {
                return;
            }
            let f = wfp!();
            if f.lc_fill {
                let ok = watched_m::watched_fp_loop_fill(
                    wfp_m!(),
                    f.lc_anc,
                    super::any_raw(),
                    super::any_raw(),
                    super::any_raw(),
                    super::any_raw(),
                    super::any_raw(),
                );
                super::assume(ok);
            }
        }

        /// The clauses of the carried pointer `ptr`, tagged `tag`: `known`, its tag is one
        /// the head's havoc can choose (of the allocation's own tree if it points into the
        /// tracked object), and `usable`, every filled slot `W` or `T` above it allows a local
        /// access of the strongest kind the program may make through it or a pointer derived
        /// from it (a write if `is_write`). Where the loop starts and where an iteration ends
        /// (`check`), returns 0 if both hold, 1 if `known` fails and 2 if `usable` does; at the
        /// head, assumes both and returns 0.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedFpLoopClauseModel"]
        fn watched_fp_loop_clause<T: MetaSized>(
            tag: u8,
            ptr: *const T,
            is_write: bool,
            check: bool,
        ) -> u8 {
            if wfp_calls!(spec) != 0 {
                return 0;
            }
            let s = wfp_m!();
            let obj = super::mem::pointer_object(ptr as *const u8);
            let in_tracked = (obj != 0) & (obj == s.tracked_object_id);
            let known = !in_tracked | watched_m::watched_fp_own_tag(s, tag);
            let usable = watched_m::watched_fp_usable(s, tag, is_write);
            if check {
                if !known {
                    1
                } else if !usable {
                    2
                } else {
                    0
                }
            } else {
                super::assume(known & usable);
                0
            }
        }

        /// The key of the pointer `ptr`, tagged `tag`, in the relations of a loop
        /// (`watched_m::watched_fp_loop_key`).
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedFpLoopKeyModel"]
        fn watched_fp_loop_key<T: MetaSized>(tag: u8, ptr: *const T) -> u8 {
            let s = wfp_m!();
            let obj = super::mem::pointer_object(ptr as *const u8);
            let in_tracked = (obj != 0) & (obj == s.tracked_object_id);
            watched_m::watched_fp_loop_key(s, tag, in_tracked)
        }

        /// The key of a pointer that the compiler cannot give, from its tag alone (as if it
        /// pointed into the tracked object).
        #[kanitool::fn_marker = "WatchedFpLoopKeyTagModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_loop_key_tag")]
        fn watched_fp_loop_key_tag(tag: u8) -> u8 {
            watched_m::watched_fp_loop_key(wfp_m!(), tag, true)
        }

        /// Where a loop that carries pointers starts, after the compiler evaluated the loop's roots
        /// with the tags its pointers have there (once: each head's havocked tags would give other
        /// roots): those roots, as `watched_aliasing_loop_head` returns them, which every head of
        /// the loop uses (`watched_fp_loop_set_masks`).
        #[kanitool::fn_marker = "WatchedFpLoopMasksModel"]
        fn watched_fp_loop_masks() -> (u64, u64, u64, u64) {
            (
                wfp_calls!(loop_common),
                wfp_calls!(loop_writers),
                wfp_calls!(loop_actives),
                wfp_calls!(loop_inits),
            )
        }

        // A loop invariant that uses `kani::alias`. CBMC's loop contracts run a loop's
        // first iteration from the state where the loop starts, then check the invariant
        // evaluated there, havoc the loop's write set, assume the invariant, and run an
        // arbitrary iteration from the head, after which they check the invariant again. The
        // checks' own state is not in the write set: the checks havoc it at the head, after that
        // assumption. So the loop contract's own evaluations see every predicate as true
        // (`ALIAS_CTX_IGNORE`), and prove the invariant with the predicates replaced by true.
        // The checks evaluate the invariant themselves where the loop starts, at the head after
        // their havoc, and where each iteration ends: each predicate it evaluates is a clause of
        // its own, checked there in the instance that decides it (`ALIAS_CTX_CHECK`) and assumed
        // at the head (`ALIAS_CTX_ASSUME`), then true. Both are inductions on their own, so the
        // invariant holds whatever its form; for one whose predicates are conjuncts the clauses
        // are the invariant's. The clauses are checked where every iteration ends, the first
        // included, so that each head's assumption is justified by a check on the same path also
        // where CBMC unwinds the loop instead (a function it does not instrument); with the loop
        // contract, the first iteration starts from a head that assumed them where they held at
        // the entry, an instance of the arbitrary one, so this costs no precision. The state of
        // each such loop (`INV_*`): the invariant and its clauses held where the loop started, an
        // iteration ended, and the clauses failed or were undecided where the loop started.
        const INV_ENTRY_OK: u8 = 1;
        const INV_ITERATED: u8 = 2;
        const INV_ENTRY_FAIL: u8 = 4;
        const INV_ENTRY_UNDECIDED: u8 = 8;
        // The failures `watched_fp_inv_latch` reports.
        const INV_CODE_ENTRY: u8 = 1;
        const INV_CODE_STEP: u8 = 2;
        const INV_CODE_UNDECIDED: u8 = 4;

        /// Before the checks evaluate the invariant of a loop where it starts or where an
        /// iteration ends: they check its clauses.
        #[kanitool::fn_marker = "WatchedFpInvBeginModel"]
        fn watched_fp_inv_begin() {
            let f = wfp!();
            if f.alias_busy {
                super::unsupported(MSG_ALIAS_NESTED);
            }
            f.alias_busy = true;
            f.alias_ctx = ALIAS_CTX_CHECK;
            f.alias_fail = false;
            f.alias_undecided = false;
        }

        /// Where a loop whose invariant uses `kani::alias` starts, after the checks evaluated
        /// the invariant (`holds`): the loop's state.
        #[kanitool::fn_marker = "WatchedFpInvEntryModel"]
        fn watched_fp_inv_entry(holds: bool) -> u8 {
            let f = wfp!();
            f.alias_busy = false;
            f.alias_ctx = ALIAS_CTX_IGNORE;
            let ok = holds & !f.alias_fail & !f.alias_undecided;
            (ok as u8) * INV_ENTRY_OK
                | (f.alias_fail as u8) * INV_ENTRY_FAIL
                | (f.alias_undecided as u8) * INV_ENTRY_UNDECIDED
        }

        /// At the head of a loop whose invariant uses `kani::alias`, after the checks' havoc:
        /// whether the head assumes the invariant's clauses: after an iteration ended (where they
        /// were checked), and in the first one if they held where the loop started (the head's
        /// state is then a havoc of that state).
        #[kanitool::fn_marker = "WatchedFpInvHeadModel"]
        fn watched_fp_inv_head(state: u8) -> bool {
            let f = wfp!();
            if f.alias_busy {
                super::unsupported(MSG_ALIAS_NESTED);
            }
            f.alias_busy = true;
            let assume = state & (INV_ENTRY_OK | INV_ITERATED) != 0;
            f.alias_ctx = if assume { ALIAS_CTX_ASSUME } else { ALIAS_CTX_IGNORE };
            assume
        }

        /// After the head's evaluation of the invariant (`holds`): the head assumes it too, if
        /// it assumes its clauses (`assume`).
        #[kanitool::fn_marker = "WatchedFpInvAssumeModel"]
        fn watched_fp_inv_assume(assume: bool, holds: bool) {
            let f = wfp!();
            f.alias_busy = false;
            f.alias_ctx = ALIAS_CTX_OUTSIDE;
            super::assume(!assume | holds);
        }

        /// Where an iteration of a loop whose invariant uses `kani::alias` ends, after the
        /// checks' evaluation of the invariant: the failures (`INV_CODE_*`) to report, those of
        /// the clauses there and, where the first one ends, those where the loop started, which
        /// the loop contract checks there (a loop that never runs needs no invariant).
        #[kanitool::fn_marker = "WatchedFpInvLatchModel"]
        fn watched_fp_inv_latch(state: *mut u8) -> u8 {
            let f = wfp!();
            f.alias_busy = false;
            f.alias_ctx = ALIAS_CTX_IGNORE;
            // SAFETY: the compiler passes the address of the loop's state.
            let s = unsafe { *state };
            let here =
                (f.alias_fail as u8) * INV_CODE_STEP | (f.alias_undecided as u8) * INV_CODE_UNDECIDED;
            if s & INV_ITERATED == 0 {
                unsafe { *state = s | INV_ITERATED };
                here | ((s & INV_ENTRY_FAIL != 0) as u8) * INV_CODE_ENTRY
                    | ((s & INV_ENTRY_UNDECIDED != 0) as u8) * INV_CODE_UNDECIDED
            } else {
                here
            }
        }

        /// At the head of a loop that carries pointers, instead of evaluating its roots: the
        /// roots recorded where the loop started (`watched_fp_loop_masks`), for
        /// `watched_aliasing_loop_head`.
        #[kanitool::fn_marker = "WatchedFpLoopSetMasksModel"]
        fn watched_fp_loop_set_masks(common: u64, writers: u64, actives: u64, inits: u64) {
            wfp_calls!(loop_common = common);
            wfp_calls!(loop_writers = writers);
            wfp_calls!(loop_actives = actives);
            wfp_calls!(loop_inits = inits);
        }

        /// The clause of `watched_m::fp_loop_consistent` for the carried root tagged `tag` that
        /// `ptr` points with, with the state `snapshot` where the loop started and the root's
        /// `exact`, the flag the roots got: at the head (`check` false) assumed, where an
        /// iteration ends returned. A pointer outside the tracked object never reaches the
        /// tracked byte.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedFpLoopConsistentModel"]
        #[allow(clippy::too_many_arguments)]
        fn watched_fp_loop_consistent<T: MetaSized>(
            snapshot: *const WatchedStates,
            common: u64,
            writers: u64,
            actives: u64,
            tag: u8,
            ptr: *const T,
            is_write: bool,
            check: bool,
            exact: bool,
        ) -> bool {
            if wfp_calls!(spec) != 0 {
                return true;
            }
            let obj = super::mem::pointer_object(ptr as *const u8);
            let in_tracked = (obj != 0) & (obj == wfp_m!().tracked_object_id);
            // SAFETY: as for `watched_fp_loop_begin`.
            let e = unsafe { &(*snapshot).m };
            let ok = !in_tracked
                | watched_m::fp_loop_consistent(
                    wfp_m!(),
                    e,
                    common,
                    writers,
                    actives,
                    tag,
                    is_write,
                    exact,
                );
            if !check {
                super::assume(ok);
            }
            ok
        }

        /// `watched_fp_loop_consistent` for a carried root whose pointer the compiler cannot
        /// name: as if it pointed into the tracked object.
        #[kanitool::fn_marker = "WatchedFpLoopConsistentTagModel"]
        #[allow(clippy::too_many_arguments)]
        fn watched_fp_loop_consistent_tag(
            snapshot: *const WatchedStates,
            common: u64,
            writers: u64,
            actives: u64,
            tag: u8,
            is_write: bool,
            check: bool,
            exact: bool,
        ) -> bool {
            if wfp_calls!(spec) != 0 {
                return true;
            }
            // SAFETY: as for `watched_fp_loop_begin`.
            let e = unsafe { &(*snapshot).m };
            let ok = watched_m::fp_loop_consistent(
                wfp_m!(),
                e,
                common,
                writers,
                actives,
                tag,
                is_write,
                exact,
            );
            if !check {
                super::assume(ok);
            }
            ok
        }

        /// Where a loop that carries pointers starts, with its state there (`snapshot`): whether
        /// the relation between two of its pointers, with keys `a` and `b`, holds there
        /// (`watched_m::fp_loop_rel`).
        #[kanitool::fn_marker = "WatchedFpLoopRelModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_loop_rel")]
        fn watched_fp_loop_rel(snapshot: *const WatchedStates, a: u8, b: u8, with_w: bool) -> bool {
            // SAFETY: as for `watched_fp_loop_begin`.
            let e = unsafe { &(*snapshot).m };
            watched_m::fp_loop_rel(e, a, b, with_w)
        }

        /// Where an iteration ends (`check`): whether a relation that held where the loop started
        /// (`held`, with the state `snapshot` there) still holds for the keys `a` and `b`; at the
        /// head, assume that it does.
        #[kanitool::fn_marker = "WatchedFpLoopRelClauseModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_loop_rel_clause")]
        fn watched_fp_loop_rel_clause(
            snapshot: *const WatchedStates,
            held: bool,
            a: u8,
            b: u8,
            with_w: bool,
            check: bool,
        ) -> bool {
            if wfp_calls!(spec) != 0 {
                return true;
            }
            // SAFETY: as for `watched_fp_loop_begin`.
            let e = unsafe { &(*snapshot).m };
            let ok = !held | watched_m::fp_loop_rel(e, a, b, with_w);
            if !check {
                super::assume(ok);
            }
            ok
        }

        // The predicates of `kani::alias`, which describe the aliasing checks' state for
        // the pointer stored at the address they get (a reference to the pointer variable), at
        // the tracked byte, with the tag stored for that variable: for a pointer whose address
        // the program takes, the tag the checks store at each assignment; for one that a loop
        // invariant captures, the tag the checks store where the loop starts, at its head and
        // where each iteration ends. Each instance decides the predicates of the pointers into
        // its tracked object; a tag that is unknown, of a pointer created from an integer or of
        // a wildcard tree leaves one undecided everywhere. They are only evaluated in a loop
        // invariant (see `watched_fp_inv_begin`): elsewhere a fixed value for the instances that
        // do not decide one would be wrong under a negation or an assumption.
        const ALIAS_USABLE_RD: u8 = 0;
        const ALIAS_USABLE_WR: u8 = 1;
        const ALIAS_ON_PATH: u8 = 2;
        const ALIAS_ABOVE: u8 = 3;
        const ALIAS_KNOWN: u8 = 4;
        // How they evaluate (`FootprintState::alias_ctx`).
        const ALIAS_CTX_OUTSIDE: u8 = 0;
        const ALIAS_CTX_IGNORE: u8 = 1;
        const ALIAS_CTX_CHECK: u8 = 2;
        const ALIAS_CTX_ASSUME: u8 = 3;
        // What an instance decides (`fp_alias_value`), besides true (1).
        const ALIAS_FALSE: u8 = 0;
        const ALIAS_OTHER: u8 = 2;
        const ALIAS_UNDECIDED: u8 = 3;
        const MSG_ALIAS_NESTED: &str = "Kani's aliasing checks cannot check this loop invariant: \
            its evaluation runs a loop whose invariant uses `kani::alias`";
        const MSG_ALIAS_OUTSIDE: &str = "Kani's aliasing checks cannot check this `kani::alias` \
            predicate: they evaluate the predicates only in a loop invariant, with \
            `-Z aliasing-footprints` and `-Z loop-contracts`";
        const MSG_ALIAS_CONTEXT: &str = "Kani's aliasing checks cannot evaluate this `kani::alias` \
            predicate: its evaluation is neither a check nor the head's assumption";

        /// The supertrait that seals `AliasPointer`: only Kani's library implements it, so a user
        /// type cannot give a predicate a range that describes no byte, which would turn it into a
        /// check of nothing.
        pub mod sealed {
            pub trait Sealed {}
        }

        /// The pointers whose variables the predicates of `kani::alias` describe. A reference or
        /// a `Box` (`RANGED`) accesses only its pointee's bytes: the predicates describe it there,
        /// and an instance that tracks another byte does not decide them. A raw pointer may access
        /// any byte of its allocation. The trait has only constants: the predicates compute the
        /// pointee's size without calls, since a call of a function outside the aliasing model
        /// from a loop invariant gets CBMC's contract instrumentation with an arbitrary write set,
        /// which makes the formula explode.
        pub trait AliasPointer: sealed::Sealed {
            /// Whether accesses through the pointer stay within its pointee.
            const RANGED: bool;
            /// The size of the pointee, or of an element of a slice pointee.
            const ELEM: usize;
            /// Whether the pointee is a slice (or a `str`), whose length the pointer carries.
            const SLICE: bool;
        }

        impl<T> sealed::Sealed for &T {}

        impl<T> AliasPointer for &T {
            const RANGED: bool = true;
            const ELEM: usize = core::mem::size_of::<T>();
            const SLICE: bool = false;
        }

        impl<T> sealed::Sealed for &mut T {}

        impl<T> AliasPointer for &mut T {
            const RANGED: bool = true;
            const ELEM: usize = core::mem::size_of::<T>();
            const SLICE: bool = false;
        }

        impl<T> sealed::Sealed for &[T] {}

        impl<T> AliasPointer for &[T] {
            const RANGED: bool = true;
            const ELEM: usize = core::mem::size_of::<T>();
            const SLICE: bool = true;
        }

        impl<T> sealed::Sealed for &mut [T] {}

        impl<T> AliasPointer for &mut [T] {
            const RANGED: bool = true;
            const ELEM: usize = core::mem::size_of::<T>();
            const SLICE: bool = true;
        }

        impl sealed::Sealed for &str {}

        impl AliasPointer for &str {
            const RANGED: bool = true;
            const ELEM: usize = 1;
            const SLICE: bool = true;
        }

        impl sealed::Sealed for &mut str {}

        impl AliasPointer for &mut str {
            const RANGED: bool = true;
            const ELEM: usize = 1;
            const SLICE: bool = true;
        }

        impl<T: ?Sized> sealed::Sealed for *const T {}

        impl<T: ?Sized> AliasPointer for *const T {
            const RANGED: bool = false;
            const ELEM: usize = 0;
            const SLICE: bool = false;
        }

        impl<T: ?Sized> sealed::Sealed for *mut T {}

        impl<T: ?Sized> AliasPointer for *mut T {
            const RANGED: bool = false;
            const ELEM: usize = 0;
            const SLICE: bool = false;
        }

        impl<T: ?Sized> sealed::Sealed for core::ptr::NonNull<T> {}

        impl<T: ?Sized> AliasPointer for core::ptr::NonNull<T> {
            const RANGED: bool = false;
            const ELEM: usize = 0;
            const SLICE: bool = false;
        }

        /// The number of bytes from where the pointer in the variable `*p` points at which the
        /// predicates describe it (`AliasPointer`): its pointee's, or `usize::MAX` for all.
        #[kanitool::disable_checks(pointer)]
        fn fp_alias_range<P: AliasPointer>(p: &P) -> usize {
            if !P::RANGED {
                return usize::MAX;
            }
            if !P::SLICE {
                return P::ELEM;
            }
            if P::ELEM == 0 {
                return 0;
            }
            // SAFETY: a reference or a `Box` to a slice is laid out as its data pointer and its
            // length.
            let len = unsafe { (*(p as *const P as *const [usize; 2]))[1] };
            if len > usize::MAX / P::ELEM { usize::MAX } else { len * P::ELEM }
        }

        /// The tag stored for the pointer at `slot` and whether the tracked byte is one of the
        /// `range` bytes from where the pointer points (`AliasPointer`).
        #[kanitool::disable_checks(pointer)]
        fn fp_alias_tag(slot: *const u8, range: usize) -> (u8, bool) {
            let tag = aliasing_load_tag(slot);
            // SAFETY: the predicates get a reference to the pointer variable.
            let ptr = unsafe { *(slot as *const *const u8) };
            let obj = super::mem::pointer_object(ptr);
            let start = super::mem::pointer_offset(ptr);
            let s = wfp_m!();
            let in_range = (range == usize::MAX)
                || ((s.tracked_offset >= start) && (s.tracked_offset - start < range));
            (tag, (obj != 0) & (obj == s.tracked_object_id) & in_range)
        }

        /// The predicate `kind` of `kani::alias` for the pointers stored at `p` (described at
        /// `range` bytes) and `q`, as the instance that runs decides it: true (1) or
        /// `ALIAS_FALSE`; `ALIAS_OTHER` if another instance decides it (the tracked byte is not one
        /// at which `*p` is described); or `ALIAS_UNDECIDED`.
        fn fp_alias_value(kind: u8, p: *const u8, range: usize, q: *const u8) -> u8 {
            let (tag, in_tracked) = fp_alias_tag(p, range);
            if !in_tracked {
                return ALIAS_OTHER;
            }
            let s = wfp_m!();
            let own = watched_m::watched_fp_own_tag(s, tag);
            if kind == ALIAS_KNOWN {
                return ((tag == watched_m::WATCHED_OTHER_TAG) | own) as u8;
            }
            if !own {
                return ALIAS_UNDECIDED;
            }
            // The slots are read by the monitor's functions alone, which read only `W` and `T`.
            let value = match kind {
                ALIAS_USABLE_RD => watched_m::watched_fp_usable(s, tag, false),
                ALIAS_USABLE_WR => watched_m::watched_fp_usable(s, tag, true),
                ALIAS_ON_PATH => watched_m::watched_fp_on_path(s, tag),
                _ => {
                    // The relation is the tree's, the same at every byte of the object.
                    let (tag_q, in_q) = fp_alias_tag(q, usize::MAX);
                    if in_q & !watched_m::watched_fp_own_tag(s, tag_q) {
                        return ALIAS_UNDECIDED;
                    }
                    // A pointer into another object is above no tag of this one's tree.
                    in_q & watched_m::watched_fp_above(s, tag, tag_q)
                }
            };
            value as u8
        }

        /// The predicate `kind` of `kani::alias` for the pointers stored at `p` and `q`: a
        /// clause checked or assumed as the evaluation does (`alias_ctx`), then true. `known` is
        /// never assumed: the head of a loop may make a tag unknown that is not.
        fn fp_alias(kind: u8, p: *const u8, range: usize, q: *const u8) -> bool {
            let ctx = if wfp!().alias_on { wfp!().alias_ctx } else { ALIAS_CTX_OUTSIDE };
            if ctx == ALIAS_CTX_OUTSIDE {
                super::unsupported(MSG_ALIAS_OUTSIDE);
            }
            if ctx == ALIAS_CTX_IGNORE {
                return true;
            }
            let value = fp_alias_value(kind, p, range, q);
            if ctx == ALIAS_CTX_CHECK {
                let f = wfp!();
                f.alias_fail |= value == ALIAS_FALSE;
                f.alias_undecided |= value == ALIAS_UNDECIDED;
            } else if ctx == ALIAS_CTX_ASSUME {
                if kind != ALIAS_KNOWN {
                    super::assume(value != ALIAS_FALSE);
                }
            } else {
                // No other context assumes a clause.
                super::unsupported(MSG_ALIAS_CONTEXT);
            }
            true
        }

        /// `kani::alias::usable_rd`: every filled slot `W` or `T` above the pointer `*p` is not
        /// Disabled (`watched_fp_usable`).
        #[kanitool::fn_marker = "AliasUsableRdModel"]
        pub fn alias_usable_rd<P: AliasPointer>(p: &P) -> bool {
            let p_ptr = p as *const P as *const u8;
            fp_alias(ALIAS_USABLE_RD, p_ptr, fp_alias_range(p), p_ptr)
        }

        /// `kani::alias::usable_wr`: every filled slot `W` or `T` above the pointer `*p` is not
        /// Disabled, not Frozen, and not protected and conflicted (`watched_fp_usable`).
        #[kanitool::fn_marker = "AliasUsableWrModel"]
        pub fn alias_usable_wr<P: AliasPointer>(p: &P) -> bool {
            let p_ptr = p as *const P as *const u8;
            fp_alias(ALIAS_USABLE_WR, p_ptr, fp_alias_range(p), p_ptr)
        }

        /// `kani::alias::on_path`: every filled slot `W` or `T` that is not Disabled is above the
        /// pointer `*p` (`watched_fp_on_path`).
        #[kanitool::fn_marker = "AliasOnPathModel"]
        pub fn alias_on_path<P: AliasPointer>(p: &P) -> bool {
            let p_ptr = p as *const P as *const u8;
            fp_alias(ALIAS_ON_PATH, p_ptr, fp_alias_range(p), p_ptr)
        }

        /// `kani::alias::above`: the filled slots `W` and `T` above the pointer `*p` are above `*q`
        /// (`watched_fp_above`).
        #[kanitool::fn_marker = "AliasAboveModel"]
        pub fn alias_above<P: AliasPointer, Q: AliasPointer>(p: &P, q: &Q) -> bool {
            fp_alias(ALIAS_ABOVE, p as *const P as *const u8, fp_alias_range(p), q as *const Q as *const u8)
        }

        /// `kani::alias::known`: the checks know the tag of the pointer `*p`: one of the
        /// allocation's own tree, or another allocation's, or `*p` points outside the tracked
        /// object.
        #[kanitool::fn_marker = "AliasKnownModel"]
        pub fn alias_known<P: AliasPointer>(p: &P) -> bool {
            let p_ptr = p as *const P as *const u8;
            fp_alias(ALIAS_KNOWN, p_ptr, fp_alias_range(p), p_ptr)
        }

        /// Whether an exposure that the run's exposure slots cannot follow, which stops the run,
        /// marks it instead (`watched_aliasing_expose` sets `many_exposed`, which makes every
        /// later wildcard access undecided). After a footprint stub, the stub's run does not
        /// hold the exposure slots the body's would, so stopping could lose every later check.
        /// After a loop head that havocked carried tags, the head freed the slots that
        /// earlier iterations filled, which the run would need to follow the exposures. And after
        /// the head of any loop with a contract (`WATCHED_PAST_LOOP_HEAD`): the head resets the
        /// slots to the snapshot's, so those that CBMC's run of the first iteration filled are
        /// free again.
        ///
        /// It reads the flags directly, with the pointer checks off, as the wrappers access the
        /// model's statics elsewhere: it runs at every exposure that the slots cannot follow, with
        /// or without footprints, and adds no check to the program.
        #[kanitool::disable_checks(pointer)]
        fn fp_expose_stop() -> bool {
            unsafe { WATCHED_FP.stubbed | WATCHED_FP.loop_havocked | WATCHED_PAST_LOOP_HEAD }
        }

        /// Whether the head of a loop with a contract ran (`WATCHED_PAST_LOOP_HEAD`), for the
        /// gate's fragment (`watched_fp_gate_ok`). It reads the flag directly, with the pointer
        /// checks off, as `fp_expose_stop` does.
        #[kanitool::disable_checks(pointer)]
        fn fp_past_loop_head() -> bool {
            unsafe { WATCHED_PAST_LOOP_HEAD }
        }

        /// The label of the stub that begins (`WATCHED_ALARM_STUB`), written in place.
        #[kanitool::disable_checks(pointer)]
        fn fp_alarm_stub(label: u8) {
            unsafe { WATCHED_ALARM_STUB = label };
        }

        /// Record the over-approximation the run's results are computed under
        /// (`WATCHED_ALARM_LABEL`), after the footprints' flags of it changed: `depth`, the calls
        /// of the proof's target that run (label 3, the strongest), and `stubbed`, a stub began
        /// (the last one's, `WATCHED_ALARM_STUB`); else the loop head's (1,
        /// `WATCHED_PAST_LOOP_HEAD`). The flags come as values, so
        /// that only the state's accessors name it; the statics are read and written in place,
        /// with the pointer checks off, as `fp_expose_stop` reads them.
        #[kanitool::disable_checks(pointer)]
        fn fp_alarm_label(depth: u8, stubbed: bool) {
            let label = if depth != 0 {
                3
            } else if stubbed {
                unsafe { WATCHED_ALARM_STUB }
            } else if unsafe { WATCHED_PAST_LOOP_HEAD } {
                1
            } else {
                0
            };
            unsafe { WATCHED_ALARM_LABEL = label };
        }

        /// Whether the state is still idle (`FootprintState::idle`): its fields hold their initial
        /// values, among them `depth` 0, no post mode, no assume mode, no stub and no havocked
        /// loop, where each footprint check of the wrappers' events (`fp_after_call_event` and the
        /// others that start with this test) passes and changes nothing. Those checks then return
        /// at once. Without footprints the state stays idle, and the checks cost nothing: a
        /// reference to the static (`wfp!()`) comes with a check that its address is aligned,
        /// which symbolic execution cannot decide, and CBMC converts each assertion with the
        /// conjunction of every assumption before it. Read in place, as `fp_expose_stop` does.
        #[kanitool::disable_checks(pointer)]
        fn fp_idle() -> bool {
            unsafe { WATCHED_FP.idle }
        }

        /// The state is reached through `wfp!()`: it is no longer idle. Written in place with the
        /// pointer checks off, as `fp_idle` reads it, so that `wfp!()` adds no check.
        #[kanitool::disable_checks(pointer)]
        fn fp_end_idle() {
            unsafe { WATCHED_FP.idle = false };
        }
    };
}
