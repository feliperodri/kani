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
            /// Lifting the gate, which this version does not do (set by `watched_fp_init`).
            lift_gate: bool,
            /// A pointer into the tracked allocation was exposed before any footprint stub began
            /// (the gate is then never lifted).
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
            /// The placement check for lifting the gate (not in this version), over the pointers of
            /// the arguments of a call that a footprint stub replaces: how many point into the
            /// tracked object; whether all of those are pointers the generated pointer harness
            /// generates, with tags of the allocation's own tree; their span in the object, the
            /// largest alignment, whether each is aligned; whether one could not be found or sized.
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
            /// The proof's check that the top-level call of its target has each pointer argument
            /// alone in its allocation (the cover of `watched_fp_sep_end`): the objects of the
            /// pointers seen so far, how many, and whether they are all different so far.
            sep_objs: [usize; FP_MAX_SEP],
            sep_n: u8,
            sep_ok: bool,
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
        }

        // Contracts' `modifies` checks must let the instrumentation write this state, and
        // contract harnesses must not havoc it: the compiler finds it by this marker.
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
            lift_gate: false,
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
            sep_objs: [0; FP_MAX_SEP],
            sep_n: 0,
            sep_ok: true,
            g_in: 0,
            g_off: [0; FP_MAX_SEP],
            g_buf: 0,
            g_window: 0,
            g_active: false,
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
        };

        macro_rules! wfp {
            () => {
                unsafe { &mut *(&raw mut WATCHED_FP) }
            };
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
        /// allocations; with more, the check fails, which keeps the proof out of the proof record
        /// (for lifting the gate, which this version does not do).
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

        /// The start of a harness: no footprint state. Footprints need the mask monitor.
        #[kanitool::fn_marker = "WatchedFpInitModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_init")]
        fn watched_fp_init(lift_gate: bool) {
            if unsafe { *(&raw const WATCHED_VERSION) } != WATCHED_VERSION_M {
                super::unsupported(
                    "Kani's aliasing footprints need the default watched-tag monitor \
                     (KANI_ALIASING_MONITOR=watched)",
                );
            }
            let f = wfp!();
            f.lift_gate = lift_gate;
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
            // One choice of the havoc is the harness's own state at the slots `W` and `T`, the
            // execution that the program runs. Its assumptions are the harness's undefined
            // behavior at the call, which it checks instead (`fp_real_choice`).
            f.real_wt = fp_same_wt(s, &f.pre);
            f.real_args = true;
            f.depth = 1;
            f.havoc_chosen = s.chosen;
            f.begun = false;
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
            let f = wfp!();
            watched_m::watched_fp_after_call_event(&mut f.after_call, f.depth)
        }

        /// A loop with a contract touches the tracked byte inside the top-level call.
        fn fp_after_call_touch() {
            let f = wfp!();
            watched_m::watched_fp_after_call_touch(&mut f.after_call, f.depth);
        }

        /// Whether the end of the protector of `tag` fails as undecided (post mode, a tag of the
        /// tracked allocation).
        fn fp_after_call_end(tag: u8) -> bool {
            watched_m::watched_fp_after_call_end(&wfp!().after_call, tag)
        }

        /// Whether a new reference into the tracked object (`in_object`) gets an unknown tag
        /// (post mode).
        fn fp_after_call_borrow(in_object: bool) -> bool {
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

        const MSG_FP_CHECK_DEPTH: &str = "Kani's aliasing checks cannot check this proof of a \
            footprint: the function's check closure runs at a call other than the harness's \
            call of the function";

        /// The start of the proof's check closure: the snapshot, and its copy for the
        /// footprint's accesses. Only in the top-level call.
        #[kanitool::fn_marker = "WatchedFpBeginModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_begin")]
        fn watched_fp_begin() {
            let f = wfp!();
            if wfp_calls!(spec) != 0 {
                return;
            }
            // The check closure runs only at the top-level call of the target, in a footprint
            // proof. Elsewhere, as in an automatic harness, it would check a call from a state
            // that is not the havoc's: it fails closed.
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
            f.begun = true;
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
            let (obj, start, size) = fp_range(ptr, lo, hi, elem, unit);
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
            if f.sim_unknown {
                super::unsupported(
                    "Kani's aliasing checks cannot check this footprint: one of its accesses goes \
                     through a pointer whose provenance they do not know",
                );
            }
            // In the harness's own execution, the footprint's accesses are checked against its
            // state, as a stub checks them against its caller's.
            if fp_real_choice() {
                super::assert(
                    !f.sim_ub,
                    "undefined behavior at the call of the function whose footprint the harness \
                     proves: the footprint's accesses violate the borrow state of the harness's \
                     own pointers",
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

        /// The start of a footprint stub: wildcard accesses fail as undecided from here on (the
        /// stub's exposure state is not the body's), and the placement check starts.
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

        /// The start of the placement check for lifting the gate (not in this version), in the
        /// body of a function that a footprint stub replaces, after its entry retags.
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
            if super::mem::pointer_object(thin) != s.tracked_object_id {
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
            // Whether only the generated proof covers this placement (two or more pointers in the
            // object, all generated and within `window`): the compiler covers it, and the record
            // asks for that proof (`kani_metadata::FOOTPRINT_STUB_GENERATED_COVER_PREFIX`).
            known & (f.a_count > 1) & generated
        }

        /// Whether a stub's gate check passes: if the gate is lifted (not in this version), where
        /// the call's placement is one the footprint's proof covered (`watched_fp_args_end`),
        /// outside the proof of another footprint, and not while a specification is evaluated: a
        /// stub in a contract clause skips its events, but its postcondition's assumption still
        /// cuts the executions of the program that runs the clause.
        #[kanitool::fn_marker = "WatchedFpGateOkModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watchedfp_gate_ok")]
        fn watched_fp_gate_ok(lift_gate: bool) -> bool {
            let f = wfp!();
            // The fragment the stub soundness proof covers: no pointer created from an integer
            // exists, and no pointer into the tracked allocation was exposed before the first
            // stub.
            let fragment = !f.exposed_before_stub & !wfp_m!().exposed_values;
            // A stub inside a call of the target of a footprint proof runs from the proof's
            // havoc, and the proof's end check relies on what it does: the theorem behind
            // lifting the gate starts from the monitor's initial state and does not cover that.
            let outside_proof = f.depth == 0;
            // The stub's checks end here.
            if wfp_calls!(spec) == 0 {
                f.stub_checks = false;
            }
            (wfp_calls!(spec) == 0) & lift_gate & f.covered & fragment & outside_proof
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
            let offset = super::mem::pointer_offset(ptr);
            (offset > f.g_window) || (size > f.g_window - offset)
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

        /// One pointer of the target's arguments, at `ptr`.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedFpSepModel"]
        fn watched_fp_sep<T: MetaSized>(ptr: *const T) {
            let f = wfp!();
            if f.sep_n as usize >= FP_MAX_SEP {
                f.sep_ok = false;
                return;
            }
            let obj = super::mem::pointer_object(ptr as *const u8);
            if fp_sep_seen(&f.sep_objs, f.sep_n, obj) {
                f.sep_ok = false;
            }
            f.sep_objs[f.sep_n as usize] = obj;
            f.sep_n = f.sep_n + 1;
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
            if unit == FP_UNIT_FREE {
                return watched_m::watched_dealloc_hint(s, tag, may_wild);
            }
            watched_m::watched_access_hint(s, tag, is_write, may_wild)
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
                    (below ^ watched_m::watched_below(src)) & m == 0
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
            } else {
                fp_keep_new(src, ptr, kind, perm, f.sk_where[k], cell_mask, freeze)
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
            let f = wfp!();
            ((f.depth != 0) | f.stubbed) && watched_m::watched_fp_wild(wfp_m!(), tag, may_wild)
        }

        /// In assume mode, assume that the access result `code` is not undefined behavior; in the
        /// harness's own execution (`fp_real_choice`), check it.
        fn fp_assume_result(code: u8) {
            if wfp!().assume {
                if wfp!().pre_unknown {
                    super::unsupported(MSG_FP_PRE_UNKNOWN);
                }
                if fp_real_choice() {
                    super::assert(
                        !fp_is_ub(code),
                        "undefined behavior at the call of the function whose footprint the \
                         harness proves: its entry retags or protector ends violate the borrow \
                         state of the harness's own pointers",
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
            if wfp!().assume & is_protected & in_object & (parent > 0xE0) {
                super::unsupported(MSG_FP_UNKNOWN_ENTRY);
            }
        }

        /// Whether a deallocation at the tracked byte fails as undecided: inside a call of the
        /// proof's target, of memory that existed when the target was called, unless a `frees` item
        /// of the footprint covers the tracked byte (the stub frees no other memory).
        fn fp_free_undecided() -> bool {
            let f = wfp!();
            (f.depth != 0) & !watched_m::watched_fp_after_call_allocated(&f.after_call) & !f.freed
        }

        /// An exposure of a pointer into the tracked allocation (`tracked`) inside a call of the
        /// proof's target fails as undecided: footprints do not describe exposure.
        fn fp_expose_check(tracked: bool) {
            if tracked & !wfp!().stubbed {
                wfp!().exposed_before_stub = true;
            }
            if (wfp!().depth != 0) & tracked {
                super::unsupported(
                    "Kani's aliasing checks cannot check this exposure in the proof of a \
                     footprint: footprints do not describe which pointers a function exposes",
                );
            }
        }

        /// A pointer created from an integer: where the gate is lifted (not in this version),
        /// undecided after a footprint stub began (the stub soundness proof covers no pointer
        /// created from an integer after a stub).
        fn fp_note_int_pointer() {
            let f = wfp!();
            if f.lift_gate & f.stubbed {
                super::unsupported(
                    "Kani's aliasing checks cannot check a pointer created from an integer after a \
                     footprint stub, where the gate of footprint stubs is lifted",
                );
            }
        }

        /// Whether an exposure that the run's exposure slots cannot follow, which stops the run,
        /// marks it instead (`watched_aliasing_expose` sets `many_exposed`, which makes every
        /// later wildcard access undecided). After a footprint stub, the stub's run does not
        /// hold the exposure slots the body's would, so stopping could lose every later check. And
        /// after the head of any loop with a contract (`WATCHED_PAST_LOOP_HEAD`): the head resets
        /// the slots to the snapshot's, so those that CBMC's run of the first iteration filled are
        /// free again.
        ///
        /// It reads the flags directly, with the pointer checks off, as the wrappers access the
        /// model's statics elsewhere: it runs at every exposure that the slots cannot follow, with
        /// or without footprints, and adds no check to the program.
        #[kanitool::disable_checks(pointer)]
        fn fp_expose_stop() -> bool {
            unsafe { WATCHED_FP.stubbed | WATCHED_PAST_LOOP_HEAD }
        }
    };
}
