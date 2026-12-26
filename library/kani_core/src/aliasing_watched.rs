// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Runtime model of the aliasing checks with the watched-tag monitor, the monitor that
//! `-Z aliasing-checks` runs (see `kani_aliasing_watched_monitor!`).
//!
//! The compiler calls these functions instead of their counterparts in `kani_aliasing!` unless
//! `KANI_ALIASING_MONITOR=table` asks for the tag-table monitor (`select_monitor` in
//! `kani_middle/transform/check_aliasing.rs`): the instrumentation is the same, but the tag a
//! pointer carries, in its tag local and in shadow memory, is the watched-tag monitor's (the slots
//! above it) instead of a tag number. The functions that only pass tags along (calls, shadow
//! memory loads, specifications) are shared.
//!
//! Three versions of the monitor are compiled, each in its own module, and the harness chooses one
//! when it starts (`watched_aliasing_initialize`, from the compiler's `watched_config`):
//!
//! - `watched_m` (the default, also `KANI_ALIASING_MONITOR=watched`): `k` exposure slots, at
//!   most four (`KANI_ALIASING_EXPOSE_SLOTS`, default 3), the slots' fields as masks,
//!   `kani_aliasing_watched_monitor_m!`;
//! - `watched_k` (`KANI_ALIASING_MONITOR=watched-bool`): the same monitor with a boolean per slot
//!   and field, `kani_aliasing_watched_monitor_k!`;
//! - `watched_v1` (`KANI_ALIASING_MONITOR=watched-v1`): two exposure slots and the tag layout the
//!   Verus proof covers (`kani_aliasing_watched_monitor!`, `verus/watched_*.rs`).
//!
//! The version is a constant of the run, so symbolic execution keeps only one of them. Only the
//! mask monitor is compiled by default: the code of the others would be in every goto model, which
//! costs CBMC about a second of start-up and 20 MB on a small program. A library built with
//! `KANI_WATCHED_ALL=1` (`cfg(kani_watched_all)`) has the three; without it, asking for another
//! version fails at the harness's start.
//!
//! The accesses, retags and deallocations get one more argument than the tag-table monitor's,
//! `may_wild`: whether the tag may be `EXPOSED_TAG`, the tag of a pointer created from an
//! integer, as far as the compiler can tell (`Instrumenter::may_wild`). The mask monitor tests the
//! tag for it only then; the two others ignore the hint.
//!
//! The macro is expanded in the same module as `kani_aliasing!`, after it, and uses its items.

#[macro_export]
#[allow(clippy::crate_in_macro_def)]
macro_rules! kani_aliasing_watched {
    ($core:tt) => {
        /// The watched-tag monitor that the Verus proof covers: two exposure slots.
        // A Verus proof input: it writes ranges as comparisons, since `contains` is instrumented.
        #[cfg(kani_watched_all)]
        #[allow(clippy::manual_range_contains)]
        pub mod watched_v1 {
            kani_core::kani_aliasing_watched_monitor!();
        }

        /// The watched-tag monitor with `k` exposure slots.
        // A Verus proof input: it writes ranges as comparisons, since `contains` is instrumented.
        #[cfg(kani_watched_all)]
        #[allow(clippy::manual_range_contains)]
        pub mod watched_k {
            kani_core::kani_aliasing_watched_monitor_k!();
        }

        /// The watched-tag monitor with `k` exposure slots, the slots' fields as masks.
        // A Verus proof input: it writes ranges as comparisons, since `contains` is instrumented.
        #[allow(clippy::manual_range_contains)]
        pub mod watched_m {
            kani_core::kani_aliasing_watched_monitor_m!();
            // What footprint contracts need from the monitor (`kani_aliasing_footprint!`).
            kani_core::kani_aliasing_footprint_monitor!();
        }

        /// `WATCHED_VERSION`: which monitor runs.
        const WATCHED_VERSION_V1: u8 = 1;
        const WATCHED_VERSION_M: u8 = 3;

        /// The state of each monitor for the tracked byte; only the one `WATCHED_VERSION` names is
        /// used. A snapshot (loops with a contract) holds the three.
        pub struct WatchedStates {
            #[cfg(kani_watched_all)]
            pub v1: watched_v1::WatchedState,
            #[cfg(kani_watched_all)]
            pub k: watched_k::WatchedState,
            pub m: watched_m::WatchedState,
            /// `WATCHED_POISON` where the loop started (`WATCHED_OPT_POISON`).
            pub poison: bool,
            /// `WATCHED_V1_LOST` where the loop started.
            #[cfg(kani_watched_all)]
            pub v1_lost: bool,
        }

        // The monitors' states, one static each: symbolic execution handles a static of one
        // monitor's state about twice as fast per step as one static holding the three.
        // Contracts' `modifies` checks must let the instrumentation write them, and contract
        // harnesses must not havoc them; the compiler finds them by this marker.
        #[cfg(kani_watched_all)]
        #[kanitool::fn_marker = "KaniAliasingWatchedState"]
        static mut WATCHED_V1: watched_v1::WatchedState = watched_v1::watched_new();
        #[cfg(kani_watched_all)]
        #[kanitool::fn_marker = "KaniAliasingWatchedState"]
        static mut WATCHED_K: watched_k::WatchedState = watched_k::watched_new();
        #[kanitool::fn_marker = "KaniAliasingWatchedState"]
        static mut WATCHED_M: watched_m::WatchedState = watched_m::watched_new();
        #[kanitool::fn_marker = "KaniAliasingWatchedState"]
        static mut WATCHED_VERSION: u8 = 0;
        /// The cost options of the run (`KANI_ALIASING_COST_OPTS`, see `WATCHED_DEFAULT_COST_OPTS`
        /// in the compiler), from the compiler, a constant of the run: symbolic execution keeps
        /// only the code of the options that are on. They live in the wrappers, so the monitor's
        /// functions, which the Verus proof covers, are unchanged.
        #[kanitool::fn_marker = "KaniAliasingWatchedState"]
        static mut WATCHED_OPTS: u32 = 0;
        /// `T` only at protected retags of mutable references and `Box`es (`tmut`; the compiler
        /// turns it on only when no pointer is created from an integer, `WatchedUnitPass`).
        const WATCHED_OPT_TMUT: u32 = 2;
        /// A "cannot check" result makes the monitor answer `OK` to everything after it in the
        /// run, instead of the instrumentation assuming that no access is undecided (`poison`).
        const WATCHED_OPT_POISON: u32 = 8;
        /// Every result that the instrumentation reports does what a "cannot check" result does
        /// with `WATCHED_OPT_POISON`: the run gives no undefined behavior after its first report
        /// (`prune`, see `watched_poison`). The proof's no-false-alarm theorem covers a report only
        /// when every earlier result of the run was `OK`, so a later one is never a report it
        /// covers. Without `WATCHED_OPT_POISON`, where a "cannot check" result stops the execution,
        /// only the undefined behavior results after a report become `OK`, so that every execution
        /// stops where it stopped without this option.
        const WATCHED_OPT_PRUNE: u32 = 16;
        /// With `WATCHED_OPT_POISON`: whether this run had a "cannot check" result. With
        /// `WATCHED_OPT_PRUNE`: whether it had a result that the instrumentation reports.
        #[kanitool::fn_marker = "KaniAliasingWatchedState"]
        static mut WATCHED_POISON: bool = false;
        /// What `wpoison!` does with the results, from `WATCHED_OPT_POISON` and
        /// `WATCHED_OPT_PRUNE`, a constant of the run set where the harness starts: one test of it
        /// per result, which symbolic execution decides.
        #[kanitool::fn_marker = "KaniAliasingWatchedState"]
        static mut WATCHED_RESULT_MODE: u8 = WATCHED_MODE_PLAIN;
        /// Neither option.
        const WATCHED_MODE_PLAIN: u8 = 0;
        /// `WATCHED_OPT_POISON` alone.
        const WATCHED_MODE_POISON: u8 = 1;
        /// Both.
        const WATCHED_MODE_PRUNE_POISON: u8 = 2;
        /// `WATCHED_OPT_PRUNE` alone.
        const WATCHED_MODE_PRUNE: u8 = 3;
        /// The over-approximation that the results of this run are computed under, which the
        /// instrumentation's checks of undefined behavior name in their messages (the compiler's
        /// `ALARM_LABELS`, read in their conditions): 0 none, 1 the head of a loop with a contract
        /// passed (`WATCHED_PAST_LOOP_HEAD`), a footprint stub began (the last one's
        /// `WATCHED_ALARM_STUB`), 3 a call of the function whose footprint the harness proves runs
        /// (from the most general caller's state). The
        /// highest that applies: set at the loop head (`watched_alarm_loop_label`), and by
        /// `fp_alarm_label` wherever the footprints' two change. It holds a constant on every path
        /// where none of them changes, so that symbolic execution drops the checks of the other
        /// labels there.
        ///
        /// The checks name it in the program's functions, and the head of a loop with a contract
        /// writes it. CBMC infers the write set of a loop without a `loop_modifies` clause from the
        /// targets its function names, except `__CPROVER_` symbols: under another name the label
        /// would join that write set, which then fails the inclusion check of an enclosing loop's
        /// clause, and the loop's havoc would make it arbitrary at the head. The prefix also keeps
        /// `--nondet-static` from havocking it, as for `__CPROVER_kani_panic_permitted`.
        #[kanitool::fn_marker = "KaniAliasingAlarmLabel"]
        #[unsafe(export_name = "__CPROVER_kani_aliasing_alarm_label")]
        static mut WATCHED_ALARM_LABEL: u8 = 0;
        /// The label of the last footprint stub that began (`watched_fp_alarm_stub`): the
        /// compiler's number for its function (`alarm_stub_labels`, from 16 on), or 2 for a stub it
        /// gave none.
        #[kanitool::fn_marker = "KaniAliasingWatchedState"]
        static mut WATCHED_ALARM_STUB: u8 = 2;
        /// Whether this run passed the head of a loop with a contract. CBMC checks such a loop by
        /// running its first iteration from the state where the loop starts, then the checked
        /// iteration from the havocked state, both with the slot choices made before the loop;
        /// the head resets the slots to the snapshot's, so the exposure slots that the first
        /// iteration filled or exposed are free or unexposed again. After a head, an exposure
        /// that the run's slots cannot follow marks the run instead of stopping it (see
        /// `watched_aliasing_expose`): stopping there could stop every run that reaches a later
        /// violation.
        ///
        /// The head also copies from the snapshot what the iterations it stands for did to the
        /// exposed tags and to the wildcard trees, which pointers created from integers read.
        /// After a head an access through such a pointer, or through a tag of a wildcard tree, is
        /// undecided on the runs where the head chose `unknown_exposed`, and the wrappers fail
        /// closed on the rest: a protector end runs with `many_exposed` set
        /// (`watched_aliasing_end_protector`), so it is undecided while a slot holds a tag of a
        /// wildcard tree; and a retag into the tracked allocation through such a pointer or
        /// such a tag, or through the unknown tag while the allocation has a wildcard tree,
        /// sets `lost` (`watched_lose_past_loop_head`), so every later access and protector end
        /// is undecided. Without pointers created from integers neither rule changes a verdict.
        #[kanitool::fn_marker = "KaniAliasingWatchedState"]
        static mut WATCHED_PAST_LOOP_HEAD: bool = false;
        /// Whether `watched_v1` lost a protected reference: one created from a pointer made from
        /// an integer as the root of a wildcard tree past the last one the monitor has room for.
        /// It gets the unknown tag, so no slot can watch it, and a write that its protector makes
        /// undefined behavior would go unreported. `watched_m` and `watched_k` keep this flag in
        /// their state (`lost`); `watched_v1`, whose code its Verus proof covers as it is, does
        /// not, so the wrappers keep it for it: once it is set, the accesses, deallocations and
        /// protector ends of that monitor answer `WATCHED_UNKNOWN`, as the other two do.
        #[cfg(kani_watched_all)]
        #[kanitool::fn_marker = "KaniAliasingWatchedState"]
        static mut WATCHED_V1_LOST: bool = false;
        macro_rules! wopts {
            () => {
                unsafe { *(&raw const WATCHED_OPTS) }
            };
        }


        macro_rules! wversion {
            () => {
                unsafe { *(&raw const WATCHED_VERSION) }
            };
        }
        /// The result `$code` of an event as the instrumentation sees it (`WATCHED_RESULT_MODE`).
        /// With `WATCHED_OPT_POISON` alone, `OK` once the run had a "cannot check" result
        /// (`ACCESS_UNKNOWN_TAG`, `_EXPOSED`, `_WILDCARD`, `_MANY_EXPOSED`), and `$code` otherwise:
        /// the instrumentation then asserts the "cannot check" results without assuming them. The
        /// same checks fail as with the assumptions: in a run, the first such result fails its
        /// check either way, and everything after it is cut off by the assumption or answered `OK`
        /// here, so no later aliasing check of that run fails. Checks that are not the aliasing
        /// checks' are reached by the same program paths: the monitor never changes the program's
        /// values, and the run that tracks a byte no access touches has no undecided result on
        /// any path.
        ///
        /// With `WATCHED_OPT_PRUNE`, every result that the instrumentation reports after the event
        /// poisons the run, undefined behavior too: a run then has at most one report, its first,
        /// which is the report the no-false-alarm theorem covers. With `WATCHED_OPT_POISON` too,
        /// everything after it is `OK`. Without it, "cannot check" results keep their value, so
        /// that the instrumentation's assumption of them stops every execution where it stopped
        /// before, and only the undefined behavior results after the first report become `OK`.
        /// Either way the result of each run is unchanged up to its first report, and so is every
        /// execution, since the instrumentation never assumes a result of undefined behavior:
        /// every harness fails where it failed, with the same first report on each run.
        ///
        /// `$is_write` and `$is_dealloc` say which results the instrumentation reports after the
        /// event (`insert_access_checks`): `ACCESS_WRITE_FROZEN` only after a write, and
        /// `ACCESS_PROTECTED_DEALLOC` only after a deallocation. A result it does not report does
        /// not poison the run, so that it hides nothing that it hid before. One site checks fewer
        /// results than that: the creation of a shared reference whose `UnsafeCell` bytes the
        /// checks do not know (`Action::UnmodeledRetag`) asserts `ACCESS_UNKNOWN_TAG` only, and in
        /// a footprint proof's harness, after the call touched the tracked byte, it gets
        /// `ACCESS_UNKNOWN_FOOTPRINT_POST`, which poisons the run with no failed check there. Every
        /// later event at that byte gets the same result and fails closed, so nothing is hidden. A
        /// macro, so that the
        /// wrappers of the accesses, which every access runs, need no call: it reads and writes the
        /// statics in place, inside functions with the pointer checks off.
        macro_rules! wpoison {
            ($code:expr, $is_write:expr, $is_dealloc:expr) => {{
                let code: u8 = $code;
                // The mode and the event's kind are constants at each use: symbolic execution keeps
                // one branch of each test of them (`||` included).
                match unsafe { WATCHED_RESULT_MODE } {
                    WATCHED_MODE_PLAIN => code,
                    WATCHED_MODE_POISON => {
                        let poisoned = unsafe { WATCHED_POISON };
                        let out = if poisoned { WATCHED_RESULT_OK } else { code };
                        let unknown = (out == 5) | (out == 6) | (out == 7) | (out == 9);
                        unsafe { WATCHED_POISON = poisoned | unknown };
                        out
                    }
                    mode => {
                        let poisoned = unsafe { WATCHED_POISON };
                        let masked = if mode == WATCHED_MODE_PRUNE_POISON {
                            poisoned
                        } else {
                            poisoned & watched_is_ub(code)
                        };
                        let out = if masked { WATCHED_RESULT_OK } else { code };
                        // What the instrumentation reports after the event
                        // (`insert_access_checks`): every result but `OK`, except
                        // `ACCESS_WRITE_FROZEN` after a read and `ACCESS_PROTECTED_DEALLOC`
                        // outside a deallocation, which it does not check.
                        let reported = (out != WATCHED_RESULT_OK)
                            & ($is_write || (out != 2))
                            & ($is_dealloc || (out != 8));
                        unsafe { WATCHED_POISON = poisoned | reported };
                        out
                    }
                }
            }};
        }

        #[cfg(kani_watched_all)]
        macro_rules! wv1 {
            () => {
                unsafe { &mut *(&raw mut WATCHED_V1) }
            };
        }
        #[cfg(kani_watched_all)]
        macro_rules! wk {
            () => {
                unsafe { &mut *(&raw mut WATCHED_K) }
            };
        }
        macro_rules! wm {
            () => {
                unsafe { &mut *(&raw mut WATCHED_M) }
            };
        }

        /// `$body` with `$m` the module of the monitor that runs and `$s` its state.
        #[cfg(kani_watched_all)]
        macro_rules! wrun {
            ($m:ident, $s:ident, $body:block) => {
                if wversion!() == WATCHED_VERSION_V1 {
                    #[allow(unused_imports)]
                    use watched_v1 as $m;
                    let $s = wv1!();
                    $body
                } else if wversion!() == WATCHED_VERSION_M {
                    #[allow(unused_imports)]
                    use watched_m as $m;
                    let $s = wm!();
                    $body
                } else {
                    #[allow(unused_imports)]
                    use watched_k as $m;
                    let $s = wk!();
                    $body
                }
            };
        }
        #[cfg(not(kani_watched_all))]
        macro_rules! wrun {
            ($m:ident, $s:ident, $body:block) => {{
                #[allow(unused_imports)]
                use watched_m as $m;
                let $s = wm!();
                $body
            }};
        }
        /// `$m` for the version that runs, in the loop functions, which name the snapshot's field.
        #[cfg(kani_watched_all)]
        macro_rules! wselect {
            ($v1:expr, $k:expr, $mm:expr) => {
                if wversion!() == WATCHED_VERSION_V1 {
                    $v1
                } else if wversion!() == WATCHED_VERSION_M {
                    $mm
                } else {
                    $k
                }
            };
        }
        #[cfg(not(kani_watched_all))]
        macro_rules! wselect {
            ($v1:expr, $k:expr, $mm:expr) => {
                $mm
            };
        }

        /// Whether the tracked byte is in the `size` bytes at `offset` of `obj` and inside an
        /// `UnsafeCell` of the referent: bit `i` of `cell_mask` is byte `i` of the referent.
        macro_rules! win_cell {
            ($m:ident, $s:ident, $obj:expr, $offset:expr, $size:expr, $cell_mask:expr) => {
                $cell_mask != 0 && $m::watched_covers($s, $obj, $offset, $size) && {
                    let index = $s.tracked_offset - $offset;
                    index < 64 && ($cell_mask >> index) & 1 != 0
                }
            };
        }

        // The call buffer, read and written in place: `wcalls!(field)` is a copy of a field and
        // `wcalls!(field = value)` (or `|=`, `&=`) an assignment to it. A reference to the static
        // would come with a check that its address is aligned at every use, which symbolic
        // execution cannot decide, since it does not know the static's address.
        macro_rules! wcalls {
            ($field:ident) => {
                (unsafe { CALL_STATE.$field })
            };
            ($field:ident $op:tt $value:expr) => {
                unsafe { CALL_STATE.$field $op $value }
            };
        }

        macro_rules! wunknown_size {
            () => {
                super::unsupported(
                    "Kani's aliasing checks do not support an access to, or a reference to, an \
                     unsized place whose size they cannot compute (invalid metadata or an \
                     `extern type`)",
                )
            };
        }

        /// The tags every version shares.
        const WATCHED_UNKNOWN: u8 = u8::MAX;
        const WATCHED_RESULT_OK: u8 = 0;

        /// Choose the tracked byte and the monitor: `config` is `16 * version + k`, with
        /// `version` 1 for `watched_v1`, 2 for `watched_k` and 3 for `watched_m`, with `k` exposure
        /// slots.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedInitializeModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watched_aliasing_initialize")]
        fn watched_aliasing_initialize(config: u8, opts: u32) {
            shadow_decl();
            let obj = super::any_raw();
            let offset = super::any_raw();
            let version = config >> 4;
            unsafe { *(&raw mut WATCHED_VERSION) = version };
            #[cfg(not(kani_watched_all))]
            if version != WATCHED_VERSION_M {
                super::unsupported(
                    "this Kani library has only the default watched-tag monitor: \
                     KANI_ALIASING_MONITOR=watched-v1 and watched-bool need one built with \
                     KANI_WATCHED_ALL=1",
                );
            }
            wselect!(
                watched_v1::watched_initialize(wv1!(), obj, offset),
                watched_k::watched_initialize(wk!(), obj, offset, config & 15),
                watched_m::watched_initialize(wm!(), obj, offset, config & 15)
            );
            // Whether the tracked byte is in read-only memory (see `read_only_write`).
            unsafe { *(&raw mut TRACKED_READ_ONLY) = super::mem::is_read_only_object(obj) };
            // The cost options, constants of the run.
            unsafe { *(&raw mut WATCHED_OPTS) = opts };
            let mode = match (opts & WATCHED_OPT_POISON != 0, opts & WATCHED_OPT_PRUNE != 0) {
                (false, false) => WATCHED_MODE_PLAIN,
                (true, false) => WATCHED_MODE_POISON,
                (true, true) => WATCHED_MODE_PRUNE_POISON,
                (false, true) => WATCHED_MODE_PRUNE,
            };
            unsafe { WATCHED_RESULT_MODE = mode };
            unsafe { *(&raw mut WATCHED_POISON) = false };
            unsafe { WATCHED_PAST_LOOP_HEAD = false };
            unsafe { WATCHED_ALARM_LABEL = 0 };
            unsafe { WATCHED_ALARM_STUB = 2 };
            #[cfg(kani_watched_all)]
            unsafe {
                *(&raw mut WATCHED_V1_LOST) = false
            };
            wcalls!(call_callee = 0);
            wcalls!(call_sig = 0);
            wcalls!(ret_callee = 0);
            wcalls!(ret_addr = 0);
            wcalls!(ret_sig = 0);
            wcalls!(generation = 0);
            wcalls!(spec = 0);
            wcalls!(tracked_exposed = 0);
            wcalls!(union_count = 0);
        }

        /// Access `size` bytes at offset `offset` of object `obj` through `tag`.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedAccessBytesModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watched_aliasing_access_bytes")]
        fn watched_aliasing_access_bytes(
            tag: u8,
            obj: usize,
            offset: usize,
            size: usize,
            is_write: bool,
            may_wild: bool,
        ) -> u8 {
            // Specifications (loop invariants) do not change the state: see `aliasing_spec`.
            if wcalls!(spec) != 0 {
                return WATCHED_RESULT_OK;
            }
            // Footprints: while no footprint code has run (`fp_idle`), the hooks below pass and
            // change nothing; one test skips them all.
            let fp = !fp_idle();
            let code = wrun!(m, s, {
                if !m::watched_covers(s, obj, offset, size) {
                    return WATCHED_RESULT_OK;
                }
                // Footprints: no wildcard access in a proof or after a stub (footprints do not
                // describe exposures), none in a proof's harness where the call of the target
                // touched the byte, and assume mode (`kani_aliasing_footprint!`).
                if fp && fp_after_call_event() {
                    return FP_UNKNOWN_POST;
                }
                if fp && fp_wild_undecided(tag, may_wild) {
                    return FP_UNKNOWN_WILD;
                }
                let code = m::watched_access_hint(s, tag, is_write, may_wild);
                if fp {
                    fp_assume_result(code);
                }
                code
            });
            #[cfg(kani_watched_all)]
            let code = watched_v1_lost(code);
            // A write to read-only memory, which the rules allow (`read_only_write`).
            let code = read_only_write(code, is_write);
            // `UNMODELED_TAG` (0xFD, never produced by this monitor, an unknown tag to it): the
            // check of a shared reference whose `UnsafeCell` bytes are unknown, whose "cannot
            // check" result does not stop the execution (`Action::UnmodeledRetag`), so it does not
            // poison the run either. With `WATCHED_OPT_PRUNE` it is a report, the only result the
            // instrumentation checks there (`ACCESS_UNKNOWN_TAG`), after which the run gives no
            // undefined behavior: the monitor's state misses the retag's read.
            // The mode first: with `WATCHED_OPT_PRUNE` the test of the tag, which symbolic
            // execution cannot decide for most accesses, is not made. There the result is `OK` or
            // `ACCESS_UNKNOWN_TAG`, which `wpoison!` treats as the instrumentation does; with
            // footprints, where only undefined behavior is answered `OK` after a report, also
            // `FP_UNKNOWN_POST`, after which every event at the byte stops the execution.
            let mode = unsafe { WATCHED_RESULT_MODE };
            if (mode <= WATCHED_MODE_POISON) && tag == 0xFD {
                let poisoned = (mode == WATCHED_MODE_POISON) & unsafe { WATCHED_POISON };
                return if poisoned { WATCHED_RESULT_OK } else { code };
            }
            wpoison!(code, is_write, false)
        }

        /// `code`, or `WATCHED_UNKNOWN` if `watched_v1` runs and lost a protected reference
        /// (`WATCHED_V1_LOST`).
        #[cfg(kani_watched_all)]
        fn watched_v1_lost(code: u8) -> u8 {
            if (wversion!() == WATCHED_VERSION_V1) & unsafe { *(&raw const WATCHED_V1_LOST) } {
                watched_v1::WATCHED_UNKNOWN
            } else {
                code
            }
        }

        /// `wpoison!`, for the footprints' replay of a stub's accesses.
        #[kanitool::disable_checks(pointer)]
        fn watched_poison(code: u8, is_write: bool, is_dealloc: bool) -> u8 {
            wpoison!(code, is_write, is_dealloc)
        }

        /// Whether the run had a result that the instrumentation reports, with `WATCHED_OPT_PRUNE`
        /// (`watched_poison`): a report of undefined behavior after it is not one the
        /// no-false-alarm theorem covers, and the footprints' own checks of undefined behavior
        /// pass there, as the instrumentation's do.
        fn watched_after_report() -> bool {
            (wopts!() & WATCHED_OPT_PRUNE != 0) & unsafe { *(&raw const WATCHED_POISON) }
        }

        /// Whether `code` is undefined behavior (`fp_is_ub`, for any run), the write to read-only
        /// memory that the rules allow (`ACCESS_READ_ONLY`, 13, `read_only_write`) included.
        fn watched_is_ub(code: u8) -> bool {
            (code == 1) | (code == 2) | (code == 3) | (code == 4) | (code == 8) | (code == 13)
        }

        /// Access the `size_of::<T>()` bytes at `ptr` through `tag`.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedAccessModel"]
        fn watched_aliasing_access<T>(
            enabled: bool,
            tag: u8,
            ptr: *const T,
            is_write: bool,
            may_wild: bool,
        ) -> u8 {
            if !enabled {
                return WATCHED_RESULT_OK;
            }
            let obj = super::mem::pointer_object(ptr);
            let offset = super::mem::pointer_offset(ptr);
            watched_aliasing_access_bytes(tag, obj, offset, const { size_of::<T>() }, is_write, may_wild)
        }

        /// Read the `size_of::<T>()` bytes at `ptr` through `tag`, except the bytes in
        /// `cell_mask`.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedReadOutsideCellsModel"]
        fn watched_aliasing_read_outside_cells<T>(
            enabled: bool,
            tag: u8,
            ptr: *const T,
            cell_mask: u64,
            may_wild: bool,
        ) -> u8 {
            if !enabled {
                return WATCHED_RESULT_OK;
            }
            let obj = super::mem::pointer_object(ptr);
            let offset = super::mem::pointer_offset(ptr);
            let size = const { size_of::<T>() };
            let in_cell = wrun!(m, s, { win_cell!(m, s, obj, offset, size, cell_mask) });
            if in_cell {
                return WATCHED_RESULT_OK;
            }
            watched_aliasing_access_bytes(tag, obj, offset, size, false, may_wild)
        }

        /// Access the `size_of_val(ptr)` bytes at `ptr` through `tag`, for an unsized `T`.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedAccessUnsizedModel"]
        fn watched_aliasing_access_unsized<T: MetaSized>(
            enabled: bool,
            tag: u8,
            ptr: *const T,
            is_write: bool,
            may_wild: bool,
        ) -> u8 {
            if !enabled {
                return WATCHED_RESULT_OK;
            }
            let size = match super::mem::checked_size_of_raw(ptr) {
                Some(size) => size,
                None if wcalls!(spec) != 0 => return WATCHED_RESULT_OK,
                None => wunknown_size!(),
            };
            let thin = ptr as *const u8;
            let obj = super::mem::pointer_object(thin);
            let offset = super::mem::pointer_offset(thin);
            watched_aliasing_access_bytes(tag, obj, offset, size, is_write, may_wild)
        }

        /// Access `count` values of type `T` at `ptr` through `tag`.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedAccessCountModel"]
        fn watched_aliasing_access_count<T>(
            tag: u8,
            ptr: *const T,
            count: usize,
            is_write: bool,
            may_wild: bool,
        ) -> u8 {
            let obj = super::mem::pointer_object(ptr);
            let offset = super::mem::pointer_offset(ptr);
            let (size, overflow) = core::intrinsics::mul_with_overflow(count, const { size_of::<T>() });
            let size = if overflow { usize::MAX } else { size };
            watched_aliasing_access_bytes(tag, obj, offset, size, is_write, may_wild)
        }

        /// Create a reference to `size` bytes at offset `offset` of object `obj` from a pointer
        /// tagged `parent`, and return its tag. The slot the new tag fills, if any, is chosen
        /// here. The tracked byte is inside an `UnsafeCell` of the referent if `cell_mask` says
        /// so (bit `i` is byte `i`) or if `cell_here` is set and the reference covers it (see
        /// `watched_aliasing_new_borrow_cell`).
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedNewBorrowBytesModel"]
        #[allow(clippy::too_many_arguments)]
        #[unsafe(export_name = "__VERIFIER_kani_watched_aliasing_new_borrow_bytes")]
        fn watched_aliasing_new_borrow_bytes(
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
            may_wild: bool,
        ) -> u8 {
            // Specifications (loop invariants) do not change the state: see `aliasing_spec`.
            if wcalls!(spec) != 0 {
                return WATCHED_UNKNOWN;
            }
            let opts = wopts!();
            // `watched_v1` loses a protected reference that is not a `Cell` and would start a
            // wildcard tree past the last one (see `WATCHED_V1_LOST`); tested before the retag,
            // which may start the last tree.
            #[cfg(kani_watched_all)]
            if wversion!() == WATCHED_VERSION_V1 {
                let s = wv1!();
                let covers = watched_v1::watched_covers(s, obj, offset, size);
                let in_cell =
                    win_cell!(watched_v1, s, obj, offset, size, cell_mask) | (cell_here & covers);
                let is_cell = is_shared & (if covers { in_cell } else { !freeze });
                let tree_full = s.exposed_values
                    & (parent == watched_v1::WATCHED_EXPOSED_TAG)
                    & (s.tree_count >= watched_v1::WATCHED_MAX_TREES);
                let lost = tree_full & is_protected & !is_cell;
                let was = unsafe { *(&raw const WATCHED_V1_LOST) };
                unsafe { *(&raw mut WATCHED_V1_LOST) = was | lost };
            }
            let past_head = unsafe { WATCHED_PAST_LOOP_HEAD };
            // Footprints: while no footprint code has run (`fp_idle`), the hooks below pass and
            // change nothing; one test skips them all.
            let fp = !fp_idle();
            let (tag, wild) = wrun!(m, s, {
                let covers = m::watched_covers(s, obj, offset, size);
                let cell = win_cell!(m, s, obj, offset, size, cell_mask) | (cell_here & covers);
                let in_object = s.tracked_object_id == obj;
                // Footprints: after a proof's call that touched the tracked byte, the bits of a new
                // reference into the tracked object are not known. (A retag changes no
                // permission there but by its read, an access of its own.)
                if fp && fp_after_call_borrow(in_object) {
                    return WATCHED_UNKNOWN;
                }
                // Footprints: in the proof's top-level call, a protected entry retag into the
                // tracked object through a tag the havoc kept unknown is undecided.
                if fp {
                    fp_unknown_entry_retag(parent, in_object, is_protected);
                }
                // Into the tracked allocation, through a pointer created from an integer or a tag
                // of a wildcard tree, or through the unknown tag while the allocation has a
                // wildcard tree: a tag the head forgot may be one of that tree (in the state
                // before the retag, which may start a tree).
                let wild = in_object
                    & ((may_wild & (parent == m::WATCHED_EXPOSED_TAG))
                        | ((parent < m::WATCHED_OTHER_TAG)
                            & (s.tree_count != 0)
                            & (m::watched_tree_of(s, parent) != 0))
                        | ((parent == m::WATCHED_UNKNOWN_TAG) & (s.tree_count != 0)));
                // `any_raw` is a hook, which the checks do not instrument.
                let choice: u8 = super::any_raw();
                // `tmut`: a shared reference never fills `T` (slot 1). Its protector end is a
                // read, which changes no other slot in a run without an earlier violation when
                // no pointer is created from an integer, so no instance needs it there.
                let choice = if (opts & WATCHED_OPT_TMUT != 0) & is_shared & (choice == 1) {
                    6
                } else {
                    choice
                };
                let tag = m::watched_new_borrow_hint(
                    s,
                    parent,
                    in_object,
                    covers,
                    cell,
                    freeze,
                    is_shared,
                    is_protected,
                    is_strong,
                    choice,
                    may_wild,
                );
                (tag, wild)
            });
            if past_head & wild {
                watched_lose_past_loop_head();
            }
            tag
        }

        /// `watched_aliasing_new_borrow_bytes` for a reference to the `size_of::<T>()` bytes at
        /// `ptr`.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedNewBorrowModel"]
        #[allow(clippy::too_many_arguments)]
        fn watched_aliasing_new_borrow<T>(
            enabled: bool,
            parent: u8,
            ptr: *const T,
            cell_mask: u64,
            freeze: bool,
            is_shared: bool,
            is_protected: bool,
            is_strong: bool,
            may_wild: bool,
        ) -> u8 {
            // The pointer is in an enum variant that is not the active one.
            if !enabled {
                return WATCHED_UNKNOWN;
            }
            let obj = super::mem::pointer_object(ptr);
            let offset = super::mem::pointer_offset(ptr);
            watched_aliasing_new_borrow_bytes(
                parent,
                obj,
                offset,
                const { size_of::<T>() },
                cell_mask,
                false,
                freeze,
                is_shared,
                is_protected,
                is_strong,
                may_wild,
            )
        }

        /// `watched_aliasing_new_borrow_bytes` for a reference to the `size_of_val(ptr)` bytes at
        /// `ptr`, for an unsized `T`.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedNewBorrowUnsizedModel"]
        // The instrumentation passes each property of the new reference as its own argument.
        #[allow(clippy::too_many_arguments)]
        fn watched_aliasing_new_borrow_unsized<T: MetaSized>(
            enabled: bool,
            parent: u8,
            ptr: *const T,
            freeze: bool,
            is_shared: bool,
            is_protected: bool,
            is_strong: bool,
            may_wild: bool,
        ) -> u8 {
            if !enabled {
                return WATCHED_UNKNOWN;
            }
            let size = match super::mem::checked_size_of_raw(ptr) {
                Some(size) => size,
                None if wcalls!(spec) != 0 => return WATCHED_UNKNOWN,
                None => wunknown_size!(),
            };
            let thin = ptr as *const u8;
            let obj = super::mem::pointer_object(thin);
            let offset = super::mem::pointer_offset(thin);
            watched_aliasing_new_borrow_bytes(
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
                may_wild,
            )
        }

        /// The index of the tracked byte in the memory that starts at `ptr`, or `usize::MAX` if the
        /// tracked byte is not in `ptr`'s object or lies before `ptr` (`aliasing_cell_index`).
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedCellIndexModel"]
        fn watched_aliasing_cell_index<T: MetaSized>(ptr: *const T) -> usize {
            let thin = ptr as *const u8;
            let obj = super::mem::pointer_object(thin);
            let offset = super::mem::pointer_offset(thin);
            wrun!(m, s, {
                if s.tracked_object_id == obj && s.tracked_offset >= offset {
                    core::intrinsics::wrapping_sub(s.tracked_offset, offset)
                } else {
                    usize::MAX
                }
            })
        }

        /// `watched_aliasing_new_borrow_bytes` for a reference to the `size_of_val(ptr)` bytes at
        /// `ptr`, whose `UnsafeCell` bytes the compiler located: `cell_here` is whether the
        /// tracked byte is inside one, if the reference covers it (`aliasing_new_borrow_cell`).
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedNewBorrowCellModel"]
        #[allow(clippy::too_many_arguments)]
        fn watched_aliasing_new_borrow_cell<T: MetaSized>(
            enabled: bool,
            parent: u8,
            ptr: *const T,
            cell_here: bool,
            freeze: bool,
            is_shared: bool,
            is_protected: bool,
            is_strong: bool,
            may_wild: bool,
        ) -> u8 {
            // The pointer is in an enum variant that is not the active one, or the referent's
            // `UnsafeCell` bytes are unknown (a vtable the checks cannot read).
            if !enabled {
                return WATCHED_UNKNOWN;
            }
            let size = match super::mem::checked_size_of_raw(ptr) {
                Some(size) => size,
                None if wcalls!(spec) != 0 => return WATCHED_UNKNOWN,
                None => wunknown_size!(),
            };
            let thin = ptr as *const u8;
            let obj = super::mem::pointer_object(thin);
            let offset = super::mem::pointer_offset(thin);
            watched_aliasing_new_borrow_bytes(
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
                may_wild,
            )
        }

        /// Read the `size_of_val(ptr)` bytes at `ptr` through `tag`, except the tracked byte if it
        /// is inside an `UnsafeCell` (`cell_here`, as for `watched_aliasing_new_borrow_cell`).
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedReadOutsideCellModel"]
        fn watched_aliasing_read_outside_cell<T: MetaSized>(
            enabled: bool,
            tag: u8,
            ptr: *const T,
            cell_here: bool,
            may_wild: bool,
        ) -> u8 {
            if !enabled {
                return WATCHED_RESULT_OK;
            }
            let size = match super::mem::checked_size_of_raw(ptr) {
                Some(size) => size,
                None if wcalls!(spec) != 0 => return WATCHED_RESULT_OK,
                None => wunknown_size!(),
            };
            let thin = ptr as *const u8;
            let obj = super::mem::pointer_object(thin);
            let offset = super::mem::pointer_offset(thin);
            let in_cell = wrun!(m, s, { cell_here & m::watched_covers(s, obj, offset, size) });
            if in_cell {
                return WATCHED_RESULT_OK;
            }
            watched_aliasing_access_bytes(tag, obj, offset, size, false, may_wild)
        }

        /// Deallocate `size` bytes at `ptr`, tagged `tag`.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedDeallocModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watched_aliasing_dealloc")]
        fn watched_aliasing_dealloc(tag: u8, ptr: *const u8, size: usize, may_wild: bool) -> u8 {
            if wcalls!(spec) != 0 {
                return WATCHED_RESULT_OK;
            }
            let obj = super::mem::pointer_object(ptr);
            let offset = super::mem::pointer_offset(ptr);
            // Footprints: while no footprint code has run (`fp_idle`), the hooks below pass and
            // change nothing; one test skips them all.
            let fp = !fp_idle();
            let code = wrun!(m, s, {
                if !m::watched_covers(s, obj, offset, size) {
                    return WATCHED_RESULT_OK;
                }
                // Footprints: after a proof's call that touched the tracked byte, a deallocation
                // there fails as undecided, like an access: it writes through the pointer.
                if fp && fp_after_call_event() {
                    return FP_UNKNOWN_POST;
                }
                // Footprints: no wildcard access in a proof or after a stub (footprints do not
                // describe exposures), and no deallocation in a proof of memory that existed when
                // the target was called, unless a `frees` item covers it.
                if fp && fp_wild_undecided(tag, may_wild) {
                    return FP_UNKNOWN_WILD;
                }
                if fp && fp_free_undecided() {
                    return FP_UNKNOWN_FREE;
                }
                m::watched_dealloc_hint(s, tag, may_wild)
            });
            #[cfg(kani_watched_all)]
            let code = watched_v1_lost(code);
            // A deallocation of read-only memory, which the rules allow (`read_only_write`).
            let code = read_only_write(code, true);
            // Deallocating writes through the pointer.
            wpoison!(code, true, true)
        }

        /// Record that the pointer `ptr`, tagged `tag`, was exposed. Only the exposures of
        /// pointers into the tracked allocation count: Miri exposes a tag in the tree of its
        /// allocation. A run whose slots cannot follow every exposed tag while another run's
        /// can stops here (see `watched_expose`), unless it passed a footprint stub, a loop head
        /// that havocked carried tags or the head of any loop with a contract
        /// (`WATCHED_PAST_LOOP_HEAD`; see `fp_expose_stop`): then it sets `many_exposed`, so that
        /// every later wildcard access is undecided, and goes on. The exposure changes nothing
        /// else in the state, and only wildcard accesses and the protector ends of runs with a
        /// wildcard tree read `many_exposed`, so the other verdicts are those of the run without
        /// the exposure.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedExposeModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watched_aliasing_expose")]
        fn watched_aliasing_expose(tag: u8, ptr: *const u8) {
            if wcalls!(spec) != 0 {
                return;
            }
            let object = super::mem::pointer_object(ptr);
            let go = wrun!(m, s, {
                let tracked = object == s.tracked_object_id;
                // Footprints: no exposure in a proof (footprints do not describe exposures).
                fp_expose_check(tracked);
                m::watched_expose(s, tag, tracked)
            });
            if !go {
                // After a footprint stub, after a loop head that havocked carried tags, and after
                // the head of any loop with a contract (`fp_expose_stop`), a run is not stopped by
                // an exposure it cannot follow: it fails as undecided at its next wildcard access
                // instead.
                if fp_expose_stop() {
                    wrun!(m, s, {
                        s.many_exposed = true;
                    });
                } else {
                    super::assume(false);
                }
            }
        }

        /// A pointer created from an integer now exists.
        #[kanitool::fn_marker = "WatchedNoteExposedModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watched_aliasing_note_exposed")]
        fn watched_aliasing_note_exposed() {
            if wcalls!(spec) != 0 {
                return;
            }
            // Footprints: in the ungated mode, undecided after a stub (`kani_aliasing_footprint!`).
            fp_note_int_pointer();
            wrun!(m, s, { m::watched_note_exposed(s) })
        }

        /// The protector of the argument tagged `tag` ends, before the function returns.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedEndProtectorModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watched_aliasing_end_protector")]
        fn watched_aliasing_end_protector(tag: u8) -> u8 {
            if wcalls!(spec) != 0 {
                return WATCHED_RESULT_OK;
            }
            // Footprints: after a proof's call that touched the tracked byte, the end of a
            // protector of a tag of the tracked allocation fails as undecided, like an access: it
            // may access the byte. Such a protector belongs to a frame that was running at the call
            // (a frame's later retag there gets an unknown tag, `watched_aliasing_new_borrow`).
            // Footprints: while no footprint code has run (`fp_idle`), the hooks of this end pass
            // and change nothing; one test skips them both.
            let fp = !fp_idle();
            if fp && fp_after_call_end(tag) {
                return FP_UNKNOWN_POST;
            }
            // After a loop head, the iterations the head stands for may have exposed more tags
            // than the slots hold (see `WATCHED_PAST_LOOP_HEAD`): the end runs as with
            // `many_exposed`, which it reads and does not change, and which stays as it was for
            // the accesses after it.
            let past_head = unsafe { WATCHED_PAST_LOOP_HEAD };
            let code = wrun!(m, s, {
                let many = s.many_exposed;
                s.many_exposed = many | past_head;
                let code = m::watched_end_protector(s, tag);
                s.many_exposed = many;
                code
            });
            // Footprints: assume mode (`kani_aliasing_footprint!`).
            if fp {
                fp_assume_result(code);
            }
            #[cfg(kani_watched_all)]
            let code = watched_v1_lost(code);
            // The instrumentation checks a protector end as a write (`Action::EndProtector`).
            wpoison!(code, true, false)
        }

        /// Record `tag` as the tag of the pointer just stored at `slot`, if `enabled`: as
        /// `aliasing_store_tag`, without the tag-table monitor's record of stored tags (the
        /// watched-tag monitor drops no tag).
        #[kanitool::fn_marker = "WatchedStoreTagModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watched_aliasing_store_tag")]
        fn watched_aliasing_store_tag(enabled: bool, slot: *const u8, tag: u8, _outlives: bool) {
            if wcalls!(spec) != 0 {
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
        }

        /// `aliasing_write_tags` with the watched-tag monitor's store
        /// (`watched_aliasing_store_tag`).
        #[kanitool::fn_marker = "WatchedWriteTagsModel"]
        fn watched_aliasing_write_tags<T>(
            src: *const T,
            dst: *const T,
            count: usize,
            tags: u64,
            from_copy: bool,
        ) {
            let bytes = copy_bytes(count, const { size_of::<T>() });
            write_tags_bytes(src as *const u8, dst as *const u8, bytes, tags, from_copy, true);
        }

        /// The watched-tag monitor keeps no count of tags: the frame count is not used.
        #[kanitool::fn_marker = "WatchedFrameEnterModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watched_aliasing_frame_enter")]
        fn watched_aliasing_frame_enter() -> u8 {
            0
        }

        /// Record the tags of the pointers in the value `callee` returns, with the names of
        /// `callee` that its callers use (see `aliasing_return`): the trait method it implements,
        /// and its address and the key of its signature, for calls through function pointers. The
        /// watched-tag monitor drops no tag: a tag that no pointer can reach is never accessed
        /// through, and its protector ended with `watched_aliasing_end_protector`.
        #[kanitool::fn_marker = "WatchedReturnModel"]
        #[allow(clippy::too_many_arguments)]
        #[unsafe(export_name = "__VERIFIER_kani_watched_aliasing_return")]
        fn watched_aliasing_return(
            callee: u64,
            method: u64,
            addr: u64,
            sig: u64,
            _frame_count: u8,
            tag0: u8,
            tag1: u8,
            tag2: u8,
            tag3: u8,
            tag4: u8,
            tag5: u8,
            tag6: u8,
            tag7: u8,
            _fresh0: bool,
            _fresh1: bool,
            _fresh2: bool,
            _fresh3: bool,
            _fresh4: bool,
            _fresh5: bool,
            _fresh6: bool,
            _fresh7: bool,
        ) {
            if wcalls!(spec) != 0 {
                return;
            }
            wcalls!(ret_callee = callee);
            wcalls!(ret_method = method);
            wcalls!(ret_addr = addr);
            wcalls!(ret_sig = sig);
            wcalls!(ret_tags = [tag0, tag1, tag2, tag3, tag4, tag5, tag6, tag7]);
        }

        /// The watched-tag monitor drops no tag.
        #[kanitool::fn_marker = "WatchedDropTagModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watched_aliasing_drop_tag")]
        fn watched_aliasing_drop_tag(_tag: u8) {}

        // Loops with a contract. The instrumentation is the tag-table monitor's
        // (`aliasing_loop_entry` and the functions after it): the blocks that enter the loop
        // record the state in a snapshot; at the head, after CBMC havocked the loop's write set,
        // the compiler's account of what the loop accesses (its roots) gives the slots that only
        // see local accesses (`loop_common`), the slots that only see local writes
        // (`loop_writers`), the slots a write may be local to (`loop_actives`), and the slots
        // an access at the tracked byte may be local to (`loop_inits`: a protected slot outside
        // them does not become initialized), as masks of slots in `CALL_STATE`; the state
        // becomes any one that iterations can reach from the snapshot (`watched_loop_head`); and
        // where each iteration ends, the check that the roots kept what the head assumed
        // (`watched_loop_latch`) fails as undecided when they did not. The tags of the pointers
        // the loop writes are unknown at the head, and the tags stored in memory are forgotten
        // there (the compiler's `SetTags` and `ForgetAll`).

        /// Record in `snapshot` the state where a loop with a contract starts.
        #[kanitool::fn_marker = "WatchedLoopEntryModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watched_aliasing_loop_entry")]
        fn watched_aliasing_loop_entry(snapshot: *mut WatchedStates) {
            if wcalls!(spec) != 0 {
                return;
            }
            // Footprints: a loop with a contract changes the state at the tracked byte.
            fp_after_call_touch();
            // SAFETY: the compiler passes a ghost local of the instrumented function.
            let e = unsafe { &mut *snapshot };
            wselect!(
                e.v1 = watched_v1::watched_copy(wv1!()),
                e.k = watched_k::watched_copy(wk!()),
                e.m = watched_m::watched_copy(wm!())
            );
            e.poison = unsafe { *(&raw const WATCHED_POISON) };
            #[cfg(kani_watched_all)]
            {
                e.v1_lost = unsafe { *(&raw const WATCHED_V1_LOST) };
            }
        }

        /// Start computing the roots of a loop (see `aliasing_loop_roots`): `all` if the
        /// compiler cannot tell them, so that no slot keeps its permission.
        #[kanitool::fn_marker = "WatchedLoopRootsModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watched_aliasing_loop_roots")]
        fn watched_aliasing_loop_roots(all: bool) {
            let every = wrun!(m, _s, { m::WATCHED_ALL_SLOTS }) as u64;
            wcalls!(loop_common = if all { 0 } else { every });
            wcalls!(loop_writers = if all { 0 } else { every });
            wcalls!(loop_actives = if all { every } else { 0 });
            wcalls!(loop_inits = if all { every } else { 0 });
        }

        /// The loop accesses memory through descendants of the pointer tagged `tag`, which it
        /// does not change, and may write through them if `is_write` (see
        /// `aliasing_loop_root_tag`). Its accesses are local to the slots of its `below`, and
        /// foreign to the others; a write through a descendant may be local to the descendants
        /// of those slots, but only to the slots of `below` if every use of the root is exact
        /// (`exact`: an access inside the pointee through the pointer itself or through reborrows
        /// of such places, which the compiler's `loop_roots` computes). An access through the
        /// unknown tag stops the execution, and one through a reference into another allocation
        /// never reaches the tracked byte, so they add nothing; one through a pointer created
        /// from an integer, or a reference of a wildcard tree, may be foreign to any slot.
        #[kanitool::fn_marker = "WatchedLoopRootTagModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watched_aliasing_loop_root_tag")]
        fn watched_aliasing_loop_root_tag(tag: u8, is_write: bool, exact: bool) {
            let (below, every, actives) = wrun!(m, s, {
                if tag == m::WATCHED_UNKNOWN_TAG || tag == m::WATCHED_OTHER_TAG {
                    return;
                }
                let below = m::watched_loop_root_below(s, tag);
                // A write through the root's pointer, or through a tag the loop creates from it,
                // is a local access exactly for the slots above it (`below`) and for the tags
                // created from it, which the next head drops; a slot filled before the loop and
                // below the root is written locally only through a pointer of its own, which is
                // then a root of its own. So an exact root may activate only `below` (nothing for
                // the root tag). Otherwise a write through the root tag (direct accesses, and the
                // statics a callee may access) may be local to any tag in the tag-table monitor,
                // which this follows; so may one through a `Cell` of the root
                // (`WATCHED_ROOT_CELL_TAG`), whose alias there is the root.
                let actives = if exact {
                    below
                } else if tag == m::WATCHED_ROOT_TAG || tag == m::WATCHED_ROOT_CELL_TAG {
                    m::WATCHED_ALL_SLOTS
                } else {
                    m::watched_holders(s, below)
                };
                (below, m::WATCHED_ALL_SLOTS, actives)
            });
            if below > every {
                wcalls!(loop_common = 0);
                wcalls!(loop_writers = 0);
                wcalls!(loop_actives = every as u64);
                wcalls!(loop_inits = every as u64);
                return;
            }
            wcalls!(loop_common &= below as u64);
            // Only an access local to a slot initializes it: the slots of `below`, and the tags
            // the loop creates, which are dropped at the next head.
            wcalls!(loop_inits |= below as u64);
            if is_write {
                wcalls!(loop_writers &= below as u64);
                wcalls!(loop_actives |= actives as u64);
            }
        }

        /// `watched_aliasing_loop_root_tag` for the tag `tag` of the pointer `ptr`, where the head
        /// evaluates the roots: a tag belongs to one allocation, so if `ptr` does not point into
        /// the tracked object, no access through the tag or its descendants reaches the tracked
        /// byte, and the root adds nothing.
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedLoopRootPtrModel"]
        fn watched_aliasing_loop_root_ptr<T: MetaSized>(
            tag: u8,
            ptr: *const T,
            is_write: bool,
            exact: bool,
        ) {
            let obj = super::mem::pointer_object(ptr as *const u8);
            let tracked = wrun!(m, s, { s.tracked_object_id });
            if obj == tracked {
                watched_aliasing_loop_root_tag(tag, is_write, exact);
            }
        }

        /// `watched_aliasing_loop_root_ptr` for the tag `tag` of the reference `ptr`, or of a raw
        /// pointer whose uses in the loop all access its pointee: the root counts only if the
        /// tracked byte is one of its pointee's (see `aliasing_loop_root_range`; the check where an
        /// iteration ends covers the rest).
        #[kanitool::disable_checks(pointer)]
        #[kanitool::fn_marker = "WatchedLoopRootRangeModel"]
        fn watched_aliasing_loop_root_range<T: MetaSized>(
            tag: u8,
            ptr: *const T,
            is_write: bool,
            exact: bool,
        ) {
            let thin = ptr as *const u8;
            let obj = super::mem::pointer_object(thin);
            let covers = match super::mem::checked_size_of_raw(ptr) {
                Some(size) => {
                    let offset = super::mem::pointer_offset(thin);
                    wrun!(m, s, { m::watched_covers(s, obj, offset, size) })
                }
                None => obj == wrun!(m, s, { s.tracked_object_id }),
            };
            if covers {
                watched_aliasing_loop_root_tag(tag, is_write, exact);
            }
        }

        /// The loop accesses the `size` bytes at `ptr` directly, through the root tag, and may
        /// write them if `is_write` (see `aliasing_loop_root_object`): if they contain the
        /// tracked byte, every slot sees a foreign access, and, for a write, may be written
        /// locally in the tag-table monitor, which this follows.
        #[kanitool::fn_marker = "WatchedLoopRootObjectModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watched_aliasing_loop_root_object")]
        fn watched_aliasing_loop_root_object(ptr: *const u8, size: usize, is_write: bool) {
            let obj = super::mem::pointer_object(ptr);
            let offset = super::mem::pointer_offset(ptr);
            let (covers, every) =
                wrun!(m, s, { (m::watched_covers(s, obj, offset, size), m::WATCHED_ALL_SLOTS) });
            if covers {
                wcalls!(loop_common = 0);
                if is_write {
                    wcalls!(loop_writers = 0);
                    wcalls!(loop_actives = every as u64);
                }
            }
        }

        /// Set `WATCHED_PAST_LOOP_HEAD`, with a direct write and the pointer checks off, as the
        /// wrappers access the model's statics elsewhere: the model adds no check to the program.
        #[kanitool::disable_checks(pointer)]
        fn watched_mark_past_loop_head() {
            unsafe { WATCHED_PAST_LOOP_HEAD = true };
        }

        /// After the head of a loop with a contract, an over-approximation, the results name it
        /// (`WATCHED_ALARM_LABEL`): the loop's label is the weakest, so it replaces none. Written
        /// in place with the pointer checks off, as `watched_mark_past_loop_head` writes its flag.
        #[kanitool::disable_checks(pointer)]
        fn watched_alarm_loop_label() {
            if unsafe { WATCHED_ALARM_LABEL } == 0 {
                unsafe { WATCHED_ALARM_LABEL = 1 };
            }
        }

        /// Set `lost` after a retag into the tracked allocation through a pointer created from
        /// an integer, or through a tag of a wildcard tree, past a loop head (see
        /// `WATCHED_PAST_LOOP_HEAD`): the head copied the snapshot's wildcard trees, so the
        /// trees and their capacity are not those of the iterations it stands for. The same
        /// after a retag through the unknown tag while the allocation has a wildcard tree: the
        /// head forgets the tags stored in memory the loop may write, and such a tag may be one
        /// of a wildcard tree, whose new reference no slot of the check could then watch. As in
        /// `watched_mark_past_loop_head`, every monitor's flag is set (`WATCHED_V1_LOST` for
        /// `watched_v1`): only the state of the monitor that runs is read.
        #[kanitool::disable_checks(pointer)]
        fn watched_lose_past_loop_head() {
            unsafe { WATCHED_M.lost = true };
            #[cfg(kani_watched_all)]
            unsafe {
                WATCHED_K.lost = true;
                WATCHED_V1_LOST = true;
            }
        }

        /// Where an iteration of a loop with a contract starts, after CBMC havocked the loop's
        /// write set: let the state be any state that some number of iterations can reach from
        /// `snapshot`, the state where the loop started (`watched_loop_head`). Returns the roots
        /// it used, which `watched_aliasing_loop_latch` checks where the iteration ends.
        /// `outer_inits` is the `inits` of the innermost loop with a contract around this one in
        /// the same function (every slot if none): see `aliasing_loop_head`.
        #[kanitool::fn_marker = "WatchedLoopHeadModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watched_aliasing_loop_head")]
        fn watched_aliasing_loop_head(
            snapshot: *const WatchedStates,
            outer_inits: u64,
        ) -> (u64, u64, u64, u64) {
            if wcalls!(spec) != 0 {
                return (0, 0, 0, 0);
            }
            // SAFETY: the compiler passes the ghost local that `watched_aliasing_loop_entry`
            // wrote.
            let e = unsafe { &*snapshot };
            let (common, writers, actives, inits) = (
                wcalls!(loop_common),
                wcalls!(loop_writers),
                wcalls!(loop_actives),
                wcalls!(loop_inits) & outer_inits,
            );
            let (v_valid, v_active, v_frozen, v_conflicted, v_initialized): (u8, u8, u8, u8, u8) = (
                super::any_raw(),
                super::any_raw(),
                super::any_raw(),
                super::any_raw(),
                super::any_raw(),
            );
            // In the proof of a footprint, an exposure fails as undecided (footprints do not
            // describe exposures), so no iteration of an execution that passes exposes anything:
            // the head keeps the exposure fields, which the proof's end check requires unchanged.
            let v_unknown_exposed = (super::any_raw::<u8>() & 1 == 1) & !fp_in_proof();
            let ok = wselect!(
                watched_v1::watched_loop_head(
                    wv1!(),
                    &e.v1,
                    common as u8,
                    writers as u8,
                    actives as u8,
                    inits as u8,
                    v_valid,
                    v_active,
                    v_frozen,
                    v_conflicted,
                    v_initialized,
                    v_unknown_exposed,
                ),
                watched_k::watched_loop_head(
                    wk!(),
                    &e.k,
                    common as u8,
                    writers as u8,
                    actives as u8,
                    inits as u8,
                    v_valid,
                    v_active,
                    v_frozen,
                    v_conflicted,
                    v_initialized,
                    v_unknown_exposed,
                ),
                watched_m::watched_loop_head(
                    wm!(),
                    &e.m,
                    common as u8,
                    writers as u8,
                    actives as u8,
                    inits as u8,
                    v_valid,
                    v_active,
                    v_frozen,
                    v_conflicted,
                    v_initialized,
                    v_unknown_exposed,
                )
            );
            super::assume(ok);
            // The exposure slots are the snapshot's from here on (see `WATCHED_PAST_LOOP_HEAD`).
            watched_mark_past_loop_head();
            watched_alarm_loop_label();
            // `WATCHED_OPT_POISON`: at the head the flag is what it was where the loop started.
            // CBMC's havoc leaves the checks' state as the iteration before left it (their
            // statics are written only in functions CBMC does not instrument, and a loop's write
            // set holds only what the loop's function names), so the step pass would start
            // poisoned by its base pass. An iteration with a "cannot check" result ends at its
            // latch (or leaves the loop) poisoned; without `poison` its execution would have
            // stopped there, so no iteration reaching the head again had one.
            unsafe { *(&raw mut WATCHED_POISON) = e.poison };
            // `WATCHED_V1_LOST` too; an iteration that sets it fails its latch.
            #[cfg(kani_watched_all)]
            unsafe {
                *(&raw mut WATCHED_V1_LOST) = e.v1_lost
            };
            (common, writers, actives, inits)
        }

        /// The `usable` clause of a loop with a contract for the pointer tagged `tag`, which the
        /// loop does not reassign and which code after the loop accesses (a write if
        /// `is_write`): at the head (`check` false), assume that the access is allowed if it was
        /// where the loop started (`snapshot`); where an iteration ends (`check` true), return
        /// the result the access would have if it was allowed where the loop started and is not
        /// anymore (`watched_loop_usable`).
        #[kanitool::fn_marker = "WatchedLoopUsableModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watched_aliasing_loop_usable")]
        fn watched_aliasing_loop_usable(
            snapshot: *const WatchedStates,
            tag: u8,
            is_write: bool,
            check: bool,
        ) -> u8 {
            if wcalls!(spec) != 0 {
                return WATCHED_RESULT_OK;
            }
            // SAFETY: the compiler passes the ghost local that `watched_aliasing_loop_entry`
            // wrote.
            let e = unsafe { &*snapshot };
            let code = wselect!(
                watched_v1::watched_loop_usable(wv1!(), &e.v1, tag, is_write),
                watched_k::watched_loop_usable(wk!(), &e.k, tag, is_write),
                watched_m::watched_loop_usable(wm!(), &e.m, tag, is_write)
            );
            if check {
                let opts = wopts!();
                let poisoned = unsafe { *(&raw const WATCHED_POISON) };
                if opts & WATCHED_OPT_PRUNE != 0 {
                    // `WATCHED_OPT_PRUNE`: no result after a report (`watched_poison`); the
                    // instrumentation reports `ACCESS_INVALIDATED`, `ACCESS_PROTECTOR`, and
                    // `ACCESS_WRITE_FROZEN` for a write (`Action::LoopUsable`).
                    let poison = opts & WATCHED_OPT_POISON != 0;
                    let masked = poisoned & (poison || watched_is_ub(code));
                    let out = if masked { WATCHED_RESULT_OK } else { code };
                    let reported = (out == 1) | (out == 3) | (is_write & (out == 2));
                    unsafe { *(&raw mut WATCHED_POISON) = poisoned | reported };
                    out
                } else if (opts & WATCHED_OPT_POISON != 0) & poisoned {
                    // `WATCHED_OPT_POISON`: no result after a "cannot check" one.
                    WATCHED_RESULT_OK
                } else {
                    code
                }
            } else {
                super::assume(code == WATCHED_RESULT_OK);
                WATCHED_RESULT_OK
            }
        }

        /// Where an iteration of a loop with a contract ends, before it jumps back to the head:
        /// whether the slots kept what the head assumed of them, given the roots it used
        /// (`watched_loop_latch`). The caller fails as undecided when they did not.
        #[kanitool::fn_marker = "WatchedLoopLatchModel"]
        #[unsafe(export_name = "__VERIFIER_kani_watched_aliasing_loop_latch")]
        fn watched_aliasing_loop_latch(
            snapshot: *const WatchedStates,
            common: u64,
            writers: u64,
            actives: u64,
            inits: u64,
        ) -> bool {
            if wcalls!(spec) != 0 {
                return true;
            }
            // SAFETY: the compiler passes the ghost local that `watched_aliasing_loop_entry`
            // wrote.
            let e = unsafe { &*snapshot };
            let ok = wselect!(
                watched_v1::watched_loop_latch(
                    wv1!(),
                    &e.v1,
                    common as u8,
                    writers as u8,
                    actives as u8,
                    inits as u8,
                ) & (e.v1_lost | !unsafe { *(&raw const WATCHED_V1_LOST) }),
                watched_k::watched_loop_latch(
                    wk!(),
                    &e.k,
                    common as u8,
                    writers as u8,
                    actives as u8,
                    inits as u8,
                ),
                watched_m::watched_loop_latch(
                    wm!(),
                    &e.m,
                    common as u8,
                    writers as u8,
                    actives as u8,
                    inits as u8,
                )
            );
            // `WATCHED_OPT_POISON`: a failed latch check is a "cannot check" result.
            if wopts!() & WATCHED_OPT_POISON != 0 {
                let poisoned = unsafe { *(&raw const WATCHED_POISON) };
                unsafe { *(&raw mut WATCHED_POISON) = poisoned | !ok };
                ok | poisoned
            } else {
                ok
            }
        }
    };
}
