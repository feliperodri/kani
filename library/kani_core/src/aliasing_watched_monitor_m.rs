// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

// The watched-tag monitor with `k` exposure slots (`kani_aliasing_watched_monitor_k!`), with the
// slots' fields stored as masks: bit `j` of `valid`, `active`, .. is slot `j`'s field (bit 0 `W`,
// 1 `T`, 2 `E1`, 3 `E2`, 4 `E3`, 5 `E4`), as the tag-table monitor stores its tags' fields. The
// transitions are those of `kani_aliasing_watched_monitor_k!`, slot by slot: each operation on a
// mask is the same operation on every slot's field at once. Symbolic execution then runs one
// operation per field and event instead of one per slot, field and event, and its time is most
// of the monitor's cost on small programs.
//
// The tag layout, the invariants and the exported names' scheme are those of
// `kani_aliasing_watched_monitor_k!` (exported as `__VERIFIER_kani_watchedm_*`). A slot that is
// not filled has every bit 0 and `anc` and `tree` 0; the bits of the slots above `expose_slots`
// stay 0.
//
// A `Cell` (a shared reference to the bytes of an `UnsafeCell`, Miri's `Cell` permission) is a
// tag of its own, as in Miri: an exposure slot may hold one (`cell`), which no access changes and
// which allows any access when exposed, and exposing a `Cell` exposes the `Cell`, not the slot or
// root it was reborrowed from. Its age decides which wildcard trees a protector end skips and
// whether an access from a wildcard tree can come from it, and it is younger than its parent. A
// `Cell` that no slot holds has the `Cell` mark of its parent's slot (kind 2), or
// `WATCHED_ROOT_CELL_TAG` (kind 2 with no slot below) for a `Cell` of the root. Its age only matters
// against the roots of wildcard trees: if no wildcard tree was created after its parent, it is
// older than every tree exactly when its parent is, and exposing it records its parent's slot in
// `cexposed` (for the root, `root_exposed`: the root is a candidate that is always valid and older
// than every tree). Otherwise exposing it follows the `k + 1` rule of a tag no slot holds: the
// runs that follow it hold it in an exposure slot.

#[macro_export]
macro_rules! kani_aliasing_watched_monitor_m {
    () => {
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_W: u8 = 0;
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_T: u8 = 1;
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_E1: u8 = 2;
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_E2: u8 = 3;
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_E3: u8 = 4;
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_E4: u8 = 5;
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_MAX_EXPOSE: u8 = 4;
        /// Every slot, as a mask.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_ALL_SLOTS: u8 = 63;
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_MAX_TREES: u8 = 13;

        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_ROOT_TAG: u8 = 0;
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_UNKNOWN_TAG: u8 = u8::MAX;
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_EXPOSED_TAG: u8 = u8::MAX - 1;
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_OTHER_TAG: u8 = 0xF0;
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_OWN_TAG: u8 = 0x40;
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_CELL_TAG: u8 = 0x80;
        /// A `Cell` reborrowed from the root that no slot holds (kind 2, no slot below).
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_ROOT_CELL_TAG: u8 = WATCHED_CELL_TAG;
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_TREE_TAG: u8 = 0xC0;
        /// The largest tag the monitor produces for a pointer of the tracked allocation
        /// (`WATCHED_TREE_TAG + WATCHED_MAX_TREES`, the root of the last wildcard tree); a larger
        /// one other than the special tags is treated as unknown, so the checks fail closed on it.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_LAST_TAG: u8 = 0xCD;

        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_OK: u8 = 0;
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_INVALIDATED: u8 = 1;
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_WRITE_FROZEN: u8 = 2;
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_PROTECTOR: u8 = 3;
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_NOT_EXPOSED: u8 = 4;
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_UNKNOWN: u8 = 5;
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_UNKNOWN_EXPOSED: u8 = 6;
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_UNKNOWN_WILDCARD: u8 = 7;
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_PROTECTED_DEALLOC: u8 = 8;
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_UNKNOWN_MANY_EXPOSED: u8 = 9;

        /// The state of the slots at the tracked byte: `kani_aliasing_watched_monitor_k!`'s
        /// `WatchedState`, with each boolean field of the slots as a mask of slots.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub struct WatchedState {
            pub tracked_object_id: usize,
            pub tracked_offset: usize,
            pub expose_slots: u8,
            pub chosen: u8,
            pub valid: u8,
            pub active: u8,
            pub frozen: u8,
            pub conflicted: u8,
            pub interior: u8,
            pub protected: u8,
            pub strong: u8,
            pub initialized: u8,
            pub exposed: u8,
            /// The slots that hold a `Cell`: no access changes them, and an exposed one allows any
            /// access through a pointer created from an integer.
            pub cell: u8,
            /// The slots with an exposed `Cell` reborrowed from them that no slot holds, and no
            /// wildcard tree created after them: a candidate that allows any access, of the slot's
            /// age and with the slot's ancestors (see `watched_expose`).
            pub cexposed: u8,
            pub maybe_disabled: u8,
            pub since_write: u8,
            pub after_write: u8,
            /// Each slot's ancestors among the slots, itself included, and its tree.
            pub anc_w: u8,
            pub anc_t: u8,
            pub anc_e1: u8,
            pub anc_e2: u8,
            pub anc_e3: u8,
            pub anc_e4: u8,
            pub tree_w: u8,
            pub tree_t: u8,
            pub tree_e1: u8,
            pub tree_e2: u8,
            pub tree_e3: u8,
            pub tree_e4: u8,
            pub any_write: bool,
            pub root_exposed: bool,
            pub unknown_exposed: bool,
            pub exposed_values: bool,
            pub many_exposed: bool,
            /// A protected reference that no slot can watch was created: nothing after it is
            /// decided.
            pub lost: bool,
            pub tree_count: u8,
            pub tree_older: [u8; 14],
        }

        /// The state before the harness chooses the tracked byte.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures mzero(r),))]
        pub const fn watched_new() -> WatchedState {
            WatchedState {
                tracked_object_id: 0,
                tracked_offset: 0,
                expose_slots: 0,
                chosen: 0,
                valid: 0,
                active: 0,
                frozen: 0,
                conflicted: 0,
                interior: 0,
                protected: 0,
                strong: 0,
                initialized: 0,
                exposed: 0,
                cell: 0,
                cexposed: 0,
                maybe_disabled: 0,
                since_write: 0,
                after_write: 0,
                anc_w: 0,
                anc_t: 0,
                anc_e1: 0,
                anc_e2: 0,
                anc_e3: 0,
                anc_e4: 0,
                tree_w: 0,
                tree_t: 0,
                tree_e1: 0,
                tree_e2: 0,
                tree_e3: 0,
                tree_e4: 0,
                any_write: false,
                root_exposed: false,
                unknown_exposed: false,
                exposed_values: false,
                many_exposed: false,
                lost: false,
                tree_count: 0,
                tree_older: [0; 14],
            }
        }

        /// Track the byte at `offset` of object `obj`, with no slot filled, and `k` exposure
        /// slots (at most `WATCHED_MAX_EXPOSE`).
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watchedm_initialize")
        )]
        #[cfg_attr(verus_keep_ghost, verus_spec(ensures minit(*final(s), obj, offset, k),))]
        pub fn watched_initialize(s: &mut WatchedState, obj: usize, offset: usize, k: u8) {
            *s = watched_new();
            s.tracked_object_id = obj;
            s.tracked_offset = offset;
            s.expose_slots = if k > WATCHED_MAX_EXPOSE { WATCHED_MAX_EXPOSE } else { k };
        }

        /// Whether the `size` bytes at `offset` of object `obj` contain the tracked byte.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedm_covers"))]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == mcovers_fn(*s, obj, offset, size),))]
        pub fn watched_covers(s: &WatchedState, obj: usize, offset: usize, size: usize) -> bool {
            s.tracked_object_id == obj
                && s.tracked_offset >= offset
                && s.tracked_offset - offset < size
        }

        /// The slots above the pointer tagged `tag`, or the pointer itself.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedm_below"))]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == kbelow(tag),))]
        pub fn watched_below(tag: u8) -> u8 {
            if tag < WATCHED_TREE_TAG { tag & WATCHED_ALL_SLOTS } else { 0 }
        }

        /// The slots in tree `i`.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watchedm_tree_slots")
        )]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == mtree_slots_fn(*s, i),))]
        pub fn watched_tree_slots(s: &WatchedState, i: u8) -> u8 {
            s.chosen
                & (((s.tree_w == i) as u8)
                    | (((s.tree_t == i) as u8) << 1)
                    | (((s.tree_e1 == i) as u8) << 2)
                    | (((s.tree_e2 == i) as u8) << 3)
                    | (((s.tree_e3 == i) as u8) << 4)
                    | (((s.tree_e4 == i) as u8) << 5))
        }

        /// The slots of the wildcard trees.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watchedm_wild_slots")
        )]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == mwild_slots_fn(*s),))]
        pub fn watched_wild_slots(s: &WatchedState) -> u8 {
            // Concrete while no wildcard tree exists.
            if s.tree_count == 0 { 0 } else { s.chosen & !watched_tree_slots(s, 0) }
        }

        /// The slots whose ancestors meet `b`: with `b` a slot, its descendants and itself.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedm_holders"))]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == mholders_fn(*s, b),))]
        pub fn watched_holders(s: &WatchedState, b: u8) -> u8 {
            s.chosen
                & (((s.anc_w & b != 0) as u8)
                    | (((s.anc_t & b != 0) as u8) << 1)
                    | (((s.anc_e1 & b != 0) as u8) << 2)
                    | (((s.anc_e2 & b != 0) as u8) << 3)
                    | (((s.anc_e3 & b != 0) as u8) << 4)
                    | (((s.anc_e4 & b != 0) as u8) << 5))
        }

        /// The intersection of the ancestors of the slots in `c` (all slots if `c` is empty).
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watchedm_paths_all")
        )]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == mpaths_all_fn(*s, c),))]
        pub fn watched_paths_all(s: &WatchedState, c: u8) -> u8 {
            (if c & 1 != 0 { s.anc_w } else { WATCHED_ALL_SLOTS })
                & (if c & 2 != 0 { s.anc_t } else { WATCHED_ALL_SLOTS })
                & (if c & 4 != 0 { s.anc_e1 } else { WATCHED_ALL_SLOTS })
                & (if c & 8 != 0 { s.anc_e2 } else { WATCHED_ALL_SLOTS })
                & (if c & 16 != 0 { s.anc_e3 } else { WATCHED_ALL_SLOTS })
                & (if c & 32 != 0 { s.anc_e4 } else { WATCHED_ALL_SLOTS })
        }

        /// The union of the ancestors of the slots in `c`.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watchedm_paths_any")
        )]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == mpaths_any_fn(*s, c),))]
        pub fn watched_paths_any(s: &WatchedState, c: u8) -> u8 {
            (if c & 1 != 0 { s.anc_w } else { 0u8 })
                | (if c & 2 != 0 { s.anc_t } else { 0u8 })
                | (if c & 4 != 0 { s.anc_e1 } else { 0u8 })
                | (if c & 8 != 0 { s.anc_e2 } else { 0u8 })
                | (if c & 16 != 0 { s.anc_e3 } else { 0u8 })
                | (if c & 32 != 0 { s.anc_e4 } else { 0u8 })
        }

        /// The tree of the slots in `below` (not empty): they are all in one tree.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watchedm_slot_tree")
        )]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == mslot_tree_fn(*s, below),))]
        pub fn watched_slot_tree(s: &WatchedState, below: u8) -> u8 {
            if below & 1 != 0 {
                s.tree_w
            } else if below & 2 != 0 {
                s.tree_t
            } else if below & 4 != 0 {
                s.tree_e1
            } else if below & 8 != 0 {
                s.tree_e2
            } else if below & 16 != 0 {
                s.tree_e3
            } else {
                s.tree_e4
            }
        }

        /// The tree of the pointer tagged `tag` (a tag of the tracked allocation, at most
        /// `WATCHED_LAST_TAG`).
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedm_tree_of"))]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == mtree_of_fn(*s, tag),))]
        pub fn watched_tree_of(s: &WatchedState, tag: u8) -> u8 {
            if tag >= WATCHED_TREE_TAG {
                tag - WATCHED_TREE_TAG
            } else if tag & WATCHED_ALL_SLOTS != 0 {
                watched_slot_tree(s, tag & WATCHED_ALL_SLOTS)
            } else {
                0
            }
        }

        /// One access to the tracked byte: the slots in `local` see a local access, those in
        /// `foreign` a foreign one, the others none (`kani_aliasing_watched_monitor_k!`'s
        /// `watched_apply`, with its `watched_slot_check` for `W` and `watched_slot_step` for
        /// every slot computed on the masks). Only `W`'s violations are reported; a failing
        /// access changes nothing.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedm_apply"))]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures (r, *final(s)) == mapply_fn(*old(s), local, foreign, is_write), is_write || r != WATCHED_WRITE_FROZEN,))]
        pub fn watched_apply(s: &mut WatchedState, local: u8, foreign: u8, is_write: bool) -> u8 {
            // A `Cell` slot sees no access (Miri's `Cell` ignores every access).
            let local = local & s.chosen & !s.cell;
            let foreign = foreign & s.chosen & s.valid & !s.cell;
            // `W`'s check (bit 0), in the order of `monitor_apply`.
            let invalidated = local & !s.valid & 1 != 0;
            let write_frozen = is_write & (local & s.frozen & 1 != 0);
            let protector = (is_write & (local & s.protected & s.conflicted & 1 != 0))
                | (is_write
                    & (foreign & !(s.interior & !s.active) & s.protected & s.initialized & 1 != 0))
                | (!is_write & (foreign & s.protected & s.active & !s.frozen & 1 != 0));
            let code = if invalidated {
                WATCHED_INVALIDATED
            } else if write_frozen {
                WATCHED_WRITE_FROZEN
            } else if protector {
                WATCHED_PROTECTOR
            } else {
                WATCHED_OK
            };
            let ok = code == WATCHED_OK;
            // Written without a branch on the state: a failing access changes nothing.
            let okm: u8 = if ok { 0xFF } else { 0 };
            let wm: u8 = if is_write { 0xFF } else { 0 };
            let l = local & okm;
            let f = foreign & okm;
            // A foreign write disables everything but an interior-mutable Reserved; a foreign
            // read makes a protected Reserved conflicted and an Active Frozen.
            let disabled = wm & f & !(s.interior & !s.active);
            let conflicted = !wm & f & s.protected & !s.active & !s.frozen;
            let frozen = !wm & f & s.active;
            s.valid = s.valid & !disabled;
            s.active = s.active | (wm & l);
            s.conflicted = s.conflicted | conflicted;
            s.frozen = s.frozen | frozen;
            s.initialized = s.initialized | l;
            s.maybe_disabled = s.maybe_disabled & !disabled & !l;
            s.any_write = s.any_write | (is_write & ok);
            code
        }

        /// The candidate slots of an access through a pointer created from an integer (Miri's
        /// `strongest_allowed_local_access`): an exposed `Cell` allows any access.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watchedm_candidates")
        )]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == mcands_fn(*s, is_write),))]
        pub fn watched_candidates(s: &WatchedState, is_write: bool) -> u8 {
            let wm: u8 = if is_write { 0xFF } else { 0 };
            s.chosen
                & ((s.exposed
                    & (s.cell | (s.valid & !(wm & (s.frozen | (s.protected & s.conflicted))))))
                    | s.cexposed)
        }

        /// A wildcard access to every tree but `own` (see `kani_aliasing_watched_monitor!`).
        /// Written without the early returns of the boolean code: its decisions before the access
        /// give `pre`, and the access itself runs with no slot local or foreign when `pre` is not
        /// `WATCHED_OK`, which changes nothing; so symbolic execution does not merge the state
        /// after the access with the states of the early exits.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[allow(clippy::too_many_arguments)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedm_wildcard"))]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures (r, *final(s)) == mwild_fn(*old(s), is_write, own, older, has_older, local0, foreign0), is_write || r != WATCHED_WRITE_FROZEN,))]
        pub fn watched_wildcard(
            s: &mut WatchedState,
            is_write: bool,
            own: u8,
            older: u8,
            has_older: bool,
            local0: u8,
            foreign0: u8,
        ) -> u8 {
            let chosen = s.chosen;
            let before_read = watched_candidates(s, false);
            let before_write = watched_candidates(s, true);
            let cands = (if is_write { before_write } else { before_read }) & !own;
            // Concrete while no wildcard tree exists, and then every slot is in tree 0.
            let main = if s.tree_count == 0 { chosen } else { watched_tree_slots(s, 0) };
            let main_cands = cands & main;
            let root = s.root_exposed;
            let main_all = watched_paths_all(s, main_cands);
            let any = watched_paths_any(s, cands);
            let main_local = if root { 0 } else { main_all & main & !own };
            let above = if has_older { !older & WATCHED_ALL_SLOTS } else { 0 };
            // The boolean code's early returns, in their order.
            let pre = if s.many_exposed {
                WATCHED_UNKNOWN_MANY_EXPOSED
            } else if s.maybe_disabled & s.exposed & !own != 0 {
                // An exposed slot may have been disabled by a protector end this run does not
                // follow: whether it is a candidate is unknown.
                WATCHED_UNKNOWN_WILDCARD
            } else if (main_cands == 0) & !root {
                WATCHED_NOT_EXPOSED
            } else if has_older & !root & (main_cands & older == 0) {
                // From a wildcard tree, the access must be able to come from a candidate of the
                // allocation's tree older than the tree's root.
                WATCHED_NOT_EXPOSED
            } else if main_local & above != 0 {
                WATCHED_NOT_EXPOSED
            } else {
                WATCHED_OK
            };
            let go = pre == WATCHED_OK;
            let gom: u8 = if go { 0xFF } else { 0 };
            let wild_foreign = chosen & !own & !main_local & (!any | above);
            // A read through a wildcard tree keeps `maybe_disabled` on the tree's slots that are
            // Active or protected: a protector end this run skips may have made them Frozen or
            // conflicted, which the read does not show.
            let rm: u8 = if is_write { 0 } else { 0xFF };
            let keep = s.maybe_disabled & (s.active | s.protected) & local0 & rm;
            let code = watched_apply(
                s,
                (local0 | main_local) & gom,
                (foreign0 | wild_foreign) & gom,
                is_write & go,
            );
            s.maybe_disabled = s.maybe_disabled | keep;
            // Give up when the candidates outside the source tree changed (see
            // `monitor_wildcard_settle`).
            let changed = ((watched_candidates(s, false) ^ before_read)
                | (watched_candidates(s, true) ^ before_write))
                & !own
                != 0;
            if !go {
                pre
            } else if (code == WATCHED_OK) & changed {
                WATCHED_UNKNOWN_WILDCARD
            } else {
                code
            }
        }

        /// An access to the tracked byte through the pointer tagged `tag`.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedm_access"))]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures (r, *final(s)) == maccess_fn(*old(s), tag, is_write, true), is_write || r != WATCHED_WRITE_FROZEN,))]
        pub fn watched_access(s: &mut WatchedState, tag: u8, is_write: bool) -> u8 {
            watched_access_hint(s, tag, is_write, true)
        }

        /// `watched_access`, testing the tag for `WATCHED_EXPOSED_TAG` only if `may_wild`, the
        /// compiler's hint that it may be one (a constant of each access). Without it,
        /// `WATCHED_EXPOSED_TAG` is a tag the monitor does not know (`WATCHED_UNKNOWN`), so a
        /// wrong hint makes the access fail closed. The test is symbolic for every symbolic tag
        /// once a pointer created from an integer exists, and symbolic execution then runs the
        /// wildcard access for every access.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedm_access_hint"))]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures (r, *final(s)) == maccess_fn(*old(s), tag, is_write, may_wild), is_write || r != WATCHED_WRITE_FROZEN,))]
        pub fn watched_access_hint(s: &mut WatchedState, tag: u8, is_write: bool, may_wild: bool) -> u8 {
            // Nothing is decided after a protected reference that no slot can watch.
            if s.lost {
                return WATCHED_UNKNOWN;
            }
            // `may_wild` and `exposed_values` first: concrete for symbolic execution.
            if may_wild & s.exposed_values & (tag == WATCHED_EXPOSED_TAG) {
                if s.unknown_exposed {
                    return WATCHED_UNKNOWN_EXPOSED;
                }
                return watched_wildcard(s, is_write, 0, 0, false, 0, 0);
            }
            let known = tag <= WATCHED_LAST_TAG;
            let mask = if known { WATCHED_ALL_SLOTS } else { 0u8 };
            let below = if tag < WATCHED_TREE_TAG { tag & WATCHED_ALL_SLOTS } else { 0u8 };
            if s.tree_count == 0 || !known || watched_tree_of(s, tag) == 0 {
                let code = watched_apply(s, below, !below & mask, is_write);
                // The write disabled every slot off its path (but interior-mutable Reserved
                // ones): the end of a protector cannot disable them anymore.
                let wrote = known & (code == WATCHED_OK) & is_write;
                s.since_write = s.since_write & (if wrote { 0u8 } else { 0xFFu8 });
                return if known { code } else { WATCHED_UNKNOWN };
            }
            if s.unknown_exposed {
                return WATCHED_UNKNOWN_EXPOSED;
            }
            let tree = watched_tree_of(s, tag);
            let own = watched_tree_slots(s, tree);
            let older = if tree < 14 { s.tree_older[tree as usize] } else { 0 };
            watched_wildcard(s, is_write, own, older, true, below, own & !below)
        }

        /// The tag of a shared reference to the bytes of an `UnsafeCell` reborrowed from the
        /// pointer tagged `parent`, when no slot holds it: the `Cell` mark of the parent's slot,
        /// `WATCHED_ROOT_CELL_TAG` for a `Cell` of the root (a tag of its own, so that exposing it
        /// does not expose the root), the parent's tag otherwise.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedm_cell_tag"))]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == kcell_tag(parent),))]
        pub fn watched_cell_tag(parent: u8) -> u8 {
            if parent >= WATCHED_OWN_TAG && parent < WATCHED_CELL_TAG {
                parent + WATCHED_OWN_TAG
            } else if parent == WATCHED_ROOT_TAG {
                WATCHED_ROOT_CELL_TAG
            } else {
                parent
            }
        }

        /// If `grow`, a new wildcard tree, whose root is younger than the slots filled so far.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedm_new_tree"))]
        #[cfg_attr(verus_keep_ghost, verus_spec(requires !grow || old(s).tree_count < WATCHED_MAX_TREES, ensures mnew_tree_rel(*old(s), *final(s), grow),))]
        pub fn watched_new_tree(s: &mut WatchedState, grow: bool) {
            if grow {
                s.tree_count = s.tree_count + 1;
                let older = s.chosen;
                s.tree_older[(s.tree_count % 14) as usize] = older;
            }
        }

        /// Whether the tracked byte is interior-mutable for a new borrow: inside an `UnsafeCell`
        /// of its referent (`in_cell`) where the borrow covers it, and anywhere else if the
        /// referent's type is not `Freeze`, as Miri decides it for the bytes outside the range.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedm_cellish"))]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == (if covers { in_cell } else { !freeze }),))]
        pub fn watched_cellish(covers: bool, in_cell: bool, freeze: bool) -> bool {
            if covers { in_cell } else { !freeze }
        }

        /// Whether a new borrow is a `Cell` at the tracked byte: a shared reference where the
        /// byte is interior-mutable (`watched_cellish`). It creates no tag and fills no slot: it
        /// acts through its parent. Footprint contracts make the same decision for the pointers
        /// they keep (`watched_fp_kept`).
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedm_is_cell"))]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == (is_shared && (if covers { in_cell } else { !freeze })),))]
        pub fn watched_is_cell(covers: bool, in_cell: bool, freeze: bool, is_shared: bool) -> bool {
            is_shared & watched_cellish(covers, in_cell, freeze)
        }

        /// Create a reference from a pointer tagged `parent` and return its tag (see
        /// `kani_aliasing_watched_monitor_k!`): the slot the choice names, if it may be filled,
        /// gets the retag's permission (`watched_slot_fill`, on the masks).
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[allow(clippy::too_many_arguments)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watchedm_new_borrow")
        )]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures mnb_rel(*old(s), *final(s), parent, in_object, covers, in_cell, freeze, is_shared, is_protected, is_strong, choice, true, r),))]
        pub fn watched_new_borrow(
            s: &mut WatchedState,
            parent: u8,
            in_object: bool,
            covers: bool,
            in_cell: bool,
            freeze: bool,
            is_shared: bool,
            is_protected: bool,
            is_strong: bool,
            choice: u8,
        ) -> u8 {
            watched_new_borrow_hint(
                s,
                parent,
                in_object,
                covers,
                in_cell,
                freeze,
                is_shared,
                is_protected,
                is_strong,
                choice,
                true,
            )
        }

        /// `watched_new_borrow`, testing the parent's tag for `WATCHED_EXPOSED_TAG` only if
        /// `may_wild` (see `watched_access_hint`): without it, such a parent is an unknown tag.
        /// Otherwise a symbolic parent makes the number of wildcard trees symbolic, and with it
        /// every later access and retag.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[allow(clippy::too_many_arguments)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watchedm_new_borrow_hint")
        )]
        #[cfg_attr(verus_keep_ghost, verifier::rlimit(60))]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures mnb_counts(*old(s), *final(s), mnb_plan(*old(s), parent, in_object, covers, in_cell, freeze, is_shared, is_protected, choice, may_wild)), mnb_masks1(*old(s), *final(s), mnb_plan(*old(s), parent, in_object, covers, in_cell, freeze, is_shared, is_protected, choice, may_wild), is_shared), mnb_masks2(*old(s), *final(s), mnb_plan(*old(s), parent, in_object, covers, in_cell, freeze, is_shared, is_protected, choice, may_wild), covers, is_protected, is_strong), mnb_slots(*old(s), *final(s), mnb_plan(*old(s), parent, in_object, covers, in_cell, freeze, is_shared, is_protected, choice, may_wild)), mnb_rest(*old(s), *final(s)), mnb_lost(*old(s), *final(s), mnb_plan(*old(s), parent, in_object, covers, in_cell, freeze, is_shared, is_protected, choice, may_wild), is_protected), r == mnb_tag(*old(s), parent, mnb_plan(*old(s), parent, in_object, covers, in_cell, freeze, is_shared, is_protected, choice, may_wild)),))]
        pub fn watched_new_borrow_hint(
            s: &mut WatchedState,
            parent: u8,
            in_object: bool,
            covers: bool,
            in_cell: bool,
            freeze: bool,
            is_shared: bool,
            is_protected: bool,
            is_strong: bool,
            choice: u8,
            may_wild: bool,
        ) -> u8 {
            let wild = may_wild & (parent == WATCHED_EXPOSED_TAG);
            let other = (parent == WATCHED_OTHER_TAG) | !in_object;
            let unknown = ((parent > WATCHED_LAST_TAG) & !wild) | (wild & !s.exposed_values);
            let cellish = watched_cellish(covers, in_cell, freeze);
            let is_cell = watched_is_cell(covers, in_cell, freeze, is_shared);
            let new_tree = s.exposed_values & wild;
            let tree_full = new_tree & (s.tree_count >= WATCHED_MAX_TREES);
            // A `Cell` may fill an exposure slot, never `W` or `T`: it is never the tag of a
            // violation, and its protector end performs no access. A `Cell` created from a
            // pointer created from an integer gets the unknown tag, and starts no tree.
            let fresh = !other & !unknown & !(is_cell & wild) & !tree_full;
            let fresh_ref = fresh & !is_cell;
            // A protected reference that would start a wildcard tree past the last one gets the
            // unknown tag, so no slot can watch it, and a write that its protector makes undefined
            // behavior would go unreported: nothing after it is decided.
            s.lost = s.lost | (tree_full & is_protected & !is_cell);
            watched_new_tree(s, new_tree & fresh_ref);
            let below = if new_tree | (parent >= WATCHED_TREE_TAG) { 0 } else { parent & WATCHED_ALL_SLOTS };
            let tree = if s.tree_count == 0 {
                0
            } else if new_tree {
                s.tree_count
            } else {
                watched_tree_of(s, parent)
            };
            let k = s.expose_slots;
            let free = !s.chosen;
            // A retag fills the slot its choice names if that slot is free and its condition
            // holds: `T` only for a protected retag, `Ej` only if `j <= k` and `Ej-1` is filled.
            let pick_w = fresh_ref & (choice == WATCHED_W) & (free & 1 != 0);
            let pick_t = fresh_ref & (choice == WATCHED_T) & (free & 2 != 0) & is_protected;
            let pick_e1 = fresh & (choice == WATCHED_E1) & (free & 4 != 0) & (k >= 1);
            let pick_e2 = fresh & (choice == WATCHED_E2) & (free & 8 != 0) & (k >= 2) & (s.chosen & 4 != 0);
            let pick_e3 = fresh & (choice == WATCHED_E3) & (free & 16 != 0) & (k >= 3) & (s.chosen & 8 != 0);
            let pick_e4 = fresh & (choice == WATCHED_E4) & (free & 32 != 0) & (k >= 4) & (s.chosen & 16 != 0);
            let picked = (pick_w as u8)
                | ((pick_t as u8) << 1)
                | ((pick_e1 as u8) << 2)
                | ((pick_e2 as u8) << 3)
                | ((pick_e3 as u8) << 4)
                | ((pick_e4 as u8) << 5);
            let anc = below | picked;
            // Miri gives a protected mutable reference the Reserved of a type without interior
            // mutability, so that `noalias` holds.
            let interior = !is_shared & cellish & !is_protected;
            // The fill of `watched_slot_fill`, for the slot in `picked` (at most one).
            let keep = !picked;
            // A `Cell` slot: valid, Reserved-like bits that no access changes, not protected (its
            // protector does nothing) and not initialized (Miri's `Cell` performs no access).
            let cell_m: u8 = if is_cell { 0xFF } else { 0 };
            let shared_m: u8 = if is_shared & !is_cell { 0xFF } else { 0 };
            let interior_m: u8 = if interior { 0xFF } else { 0 };
            let protected_m: u8 = if is_protected & !is_cell { 0xFF } else { 0 };
            let strong_m: u8 = if is_protected & is_strong & !is_cell { 0xFF } else { 0 };
            let covers_m: u8 = if covers & !is_cell { 0xFF } else { 0 };
            let after_m: u8 = if s.any_write { 0xFF } else { 0 };
            s.chosen = s.chosen | picked;
            s.valid = s.valid | picked;
            s.active = s.active & keep;
            s.frozen = (picked & shared_m) | (keep & s.frozen);
            s.conflicted = s.conflicted & keep;
            s.interior = (picked & interior_m) | (keep & s.interior);
            s.protected = (picked & protected_m) | (keep & s.protected);
            s.strong = (picked & strong_m) | (keep & s.strong);
            s.initialized = (picked & covers_m) | (keep & s.initialized);
            s.exposed = s.exposed & keep;
            s.cell = (picked & cell_m) | (keep & s.cell);
            s.cexposed = s.cexposed & keep;
            s.maybe_disabled = s.maybe_disabled & keep;
            s.since_write = s.since_write | picked;
            s.after_write = (picked & after_m) | (keep & s.after_write);
            if pick_w {
                s.anc_w = anc;
                s.tree_w = tree;
            }
            if pick_t {
                s.anc_t = anc;
                s.tree_t = tree;
            }
            if pick_e1 {
                s.anc_e1 = anc;
                s.tree_e1 = tree;
            }
            if pick_e2 {
                s.anc_e2 = anc;
                s.tree_e2 = tree;
            }
            if pick_e3 {
                s.anc_e3 = anc;
                s.tree_e3 = tree;
            }
            if pick_e4 {
                s.anc_e4 = anc;
                s.tree_e4 = tree;
            }
            if other {
                WATCHED_OTHER_TAG
            } else if unknown | (is_cell & wild) | tree_full {
                WATCHED_UNKNOWN_TAG
            } else if picked != 0 {
                WATCHED_OWN_TAG | anc
            } else if is_cell {
                watched_cell_tag(parent)
            } else if below != 0 {
                below
            } else {
                WATCHED_TREE_TAG + (tree % 14)
            }
        }

        /// Deallocating memory that contains the tracked byte through `tag`: a write access,
        /// then undefined behavior if `W` is strongly protected and initialized there.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedm_dealloc"))]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures (r, *final(s)) == mdealloc_fn(*old(s), tag, true),))]
        pub fn watched_dealloc(s: &mut WatchedState, tag: u8) -> u8 {
            watched_dealloc_hint(s, tag, true)
        }

        /// `watched_dealloc` with the hint of `watched_access_hint`.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedm_dealloc_hint"))]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures (r, *final(s)) == mdealloc_fn(*old(s), tag, may_wild),))]
        pub fn watched_dealloc_hint(s: &mut WatchedState, tag: u8, may_wild: bool) -> u8 {
            let code = watched_access_hint(s, tag, true, may_wild);
            if code != WATCHED_OK {
                return code;
            }
            if s.protected & s.strong & s.initialized & 1 != 0 {
                return WATCHED_PROTECTED_DEALLOC;
            }
            WATCHED_OK
        }

        /// A pointer created from an integer now exists.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watchedm_note_exposed")
        )]
        #[cfg_attr(verus_keep_ghost, verus_spec(ensures *final(s) == (WatchedState { exposed_values: true, ..*old(s) }),))]
        pub fn watched_note_exposed(s: &mut WatchedState) {
            s.exposed_values = true;
        }

        /// The slot whose ancestors are `below`, as a mask (empty if none): the slot of an own
        /// reference, or of a `Cell` mark, whose tag has this `below`.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedm_slot_of"))]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == mslot_of_fn(*s, below),))]
        pub fn watched_slot_of(s: &WatchedState, below: u8) -> u8 {
            s.chosen
                & (((s.anc_w == below) as u8)
                    | (((s.anc_t == below) as u8) << 1)
                    | (((s.anc_e1 == below) as u8) << 2)
                    | (((s.anc_e2 == below) as u8) << 3)
                    | (((s.anc_e3 == below) as u8) << 4)
                    | (((s.anc_e4 == below) as u8) << 5))
        }

        /// Record that the pointer tagged `tag` was exposed (see
        /// `kani_aliasing_watched_monitor_k!`): returns false if this run's choices cannot follow
        /// every exposed tag although another run's can; the `k + 1`-th exposed tag sets
        /// `many_exposed`.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedm_expose"))]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures (r, *final(s)) == mexpose_fn(*old(s), tag, in_tracked),))]
        pub fn watched_expose(s: &mut WatchedState, tag: u8, in_tracked: bool) -> bool {
            if tag == WATCHED_EXPOSED_TAG || tag == WATCHED_OTHER_TAG {
                true
            } else if tag > WATCHED_LAST_TAG {
                if in_tracked {
                    s.unknown_exposed = true;
                }
                true
            } else if tag == WATCHED_ROOT_TAG {
                if in_tracked {
                    s.root_exposed = true;
                }
                true
            } else if tag >= WATCHED_OWN_TAG && tag < WATCHED_CELL_TAG {
                // A slot's own reference (a `Cell` slot's too): that slot is exposed. A tag of
                // that kind names a filled slot in every reachable state; if none, the exposed tag
                // is unknown (fail closed rather than record nothing).
                let which = watched_slot_of(s, tag & WATCHED_ALL_SLOTS);
                s.exposed = s.exposed | which;
                if in_tracked & (which == 0) {
                    s.unknown_exposed = true;
                }
                true
            } else if (tag >> 6 == WATCHED_CELL_TAG >> 6)
                & ((s.tree_count == 0)
                    | (watched_slot_of(s, tag & WATCHED_ALL_SLOTS)
                        & !s.tree_older[(s.tree_count % 14) as usize]
                        != 0))
            {
                // A `Cell` that no slot holds (kind 2, `WATCHED_CELL_TAG` to `WATCHED_TREE_TAG`),
                // reborrowed from the slot whose ancestors are its `below` (from the root if
                // empty), with no wildcard tree created after that slot:
                // it is older than a tree exactly when the slot is, and its exposure is the
                // slot's `Cell` exposure (`cexposed`). A `Cell` of the root exposed before any tree
                // exists is as the root, which is always valid and older than every tree.
                let below = tag & WATCHED_ALL_SLOTS;
                if below == 0 {
                    if in_tracked {
                        s.root_exposed = true;
                    }
                } else {
                    let which = watched_slot_of(s, below);
                    s.cexposed = s.cexposed | which;
                    if in_tracked & (which == 0) {
                        s.unknown_exposed = true;
                    }
                }
                true
            } else if !in_tracked {
                true
            } else {
                // `E1` .. `Ek` all hold exposed tags (the bits above `k` are not used).
                let k = s.expose_slots;
                let held = s.chosen & s.exposed;
                let full = ((k < 1) | (held & 4 != 0))
                    & ((k < 2) | (held & 8 != 0))
                    & ((k < 3) | (held & 16 != 0))
                    & ((k < 4) | (held & 32 != 0));
                if full {
                    s.many_exposed = true;
                }
                full
            }
        }

        /// The wildcard-tree slots that the end of a protector whose subtree has the exposed
        /// slots `mine` skips (Miri's `min_exposed_child`).
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedm_skipped"))]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == mskipped_fn(*s, mine),))]
        pub fn watched_skipped(s: &WatchedState, mine: u8) -> u8 {
            let w = s.tree_w != 0 && s.tree_older[(s.tree_w % 14) as usize] & mine != 0;
            let t = s.tree_t != 0 && s.tree_older[(s.tree_t % 14) as usize] & mine != 0;
            let e1 = s.tree_e1 != 0 && s.tree_older[(s.tree_e1 % 14) as usize] & mine != 0;
            let e2 = s.tree_e2 != 0 && s.tree_older[(s.tree_e2 % 14) as usize] & mine != 0;
            let e3 = s.tree_e3 != 0 && s.tree_older[(s.tree_e3 % 14) as usize] & mine != 0;
            let e4 = s.tree_e4 != 0 && s.tree_older[(s.tree_e4 % 14) as usize] & mine != 0;
            s.chosen
                & ((w as u8)
                    | ((t as u8) << 1)
                    | ((e1 as u8) << 2)
                    | ((e2 as u8) << 3)
                    | ((e3 as u8) << 4)
                    | ((e4 as u8) << 5))
        }

        /// The protector of the argument tagged `tag` ends (see `kani_aliasing_watched_monitor_k!`).
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watchedm_end_protector")
        )]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures (r, *final(s)) == mend_fn(*old(s), tag),))]
        pub fn watched_end_protector(s: &mut WatchedState, tag: u8) -> u8 {
            // Nothing is decided after a protected reference that no slot can watch.
            if s.lost {
                return WATCHED_UNKNOWN;
            }
            let known = tag <= WATCHED_LAST_TAG;
            let below = if tag < WATCHED_TREE_TAG { tag & WATCHED_ALL_SLOTS } else { 0 };
            let kind = if known { tag >> 6 } else { 0 };
            let is_own = (below != 0) & (kind == 1);
            // The slot whose own reference the argument is, if any.
            let ends = if is_own { watched_slot_of(s, below) } else { 0 };
            // An own reference names a filled slot in every reachable state; if none, the end is
            // undecided (fail closed).
            let orphan = is_own & (ends == 0);
            let is_w = ends & 1 != 0;
            let is_t = ends & 2 != 0;
            // No slot, or an exposure slot: the end is skipped (the root and `Cell`s are not
            // protected); record the slots it may have disabled (`watched_slot_skip_end` on the
            // masks).
            let skipped =
                ((below != 0) & (kind == 0)) | (known & (kind == 3)) | (ends & !3 & !s.cell != 0);
            let skipped_m: u8 = if skipped { 0xFF } else { 0 };
            let wild_slots = watched_wild_slots(s);
            let changeable = s.chosen & s.valid & !(s.interior & !s.active) & !s.cell;
            s.maybe_disabled = s.maybe_disabled
                | (skipped_m
                    & changeable
                    & s.since_write
                    & s.after_write
                    & !s.initialized
                    & !below)
                | (skipped_m & changeable & wild_slots);
            let bit = ends & 3;
            let applies = (is_w & (s.protected & s.initialized & s.valid & 1 != 0))
                | (is_t & (s.protected & s.initialized & s.valid & 2 != 0));
            let is_write = (is_w & (s.active & !s.frozen & 1 != 0))
                | (is_t & (s.active & !s.frozen & 2 != 0));
            let anc = if is_w {
                s.anc_w
            } else if is_t {
                s.anc_t
            } else {
                0
            };
            let chosen = s.chosen;
            let in_wild_tree = applies & (bit & wild_slots != 0);
            let many = applies & !in_wild_tree & s.many_exposed & (wild_slots != 0);
            let descendants = watched_holders(s, bit) & !bit;
            let mine = (descendants | bit) & (s.exposed | s.cexposed);
            let skip = if (wild_slots != 0) & (mine != 0) { watched_skipped(s, mine) } else { 0 };
            let go = applies & !in_wild_tree & !many;
            let local = if go { anc } else { 0 };
            let foreign = if go { chosen & !anc & !descendants & !skip } else { 0 };
            let code = watched_apply(s, local, foreign, go & is_write);
            // The function returns: the argument stops being protected (and so conflicted).
            let keep = !ends;
            s.protected = s.protected & keep;
            s.strong = s.strong & keep;
            s.conflicted = s.conflicted & keep;
            if orphan {
                WATCHED_UNKNOWN
            } else if in_wild_tree {
                WATCHED_UNKNOWN_WILDCARD
            } else if many {
                WATCHED_UNKNOWN_MANY_EXPOSED
            } else {
                code
            }
        }

        // Loops with a contract (see `kani_aliasing_watched_monitor!`).

        /// A copy of the state `s`.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedm_copy"))]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == *s,))]
        pub fn watched_copy(s: &WatchedState) -> WatchedState {
            WatchedState {
                tracked_object_id: s.tracked_object_id,
                tracked_offset: s.tracked_offset,
                expose_slots: s.expose_slots,
                chosen: s.chosen,
                valid: s.valid,
                active: s.active,
                frozen: s.frozen,
                conflicted: s.conflicted,
                interior: s.interior,
                protected: s.protected,
                strong: s.strong,
                initialized: s.initialized,
                exposed: s.exposed,
                cell: s.cell,
                cexposed: s.cexposed,
                maybe_disabled: s.maybe_disabled,
                since_write: s.since_write,
                after_write: s.after_write,
                anc_w: s.anc_w,
                anc_t: s.anc_t,
                anc_e1: s.anc_e1,
                anc_e2: s.anc_e2,
                anc_e3: s.anc_e3,
                anc_e4: s.anc_e4,
                tree_w: s.tree_w,
                tree_t: s.tree_t,
                tree_e1: s.tree_e1,
                tree_e2: s.tree_e2,
                tree_e3: s.tree_e3,
                tree_e4: s.tree_e4,
                any_write: s.any_write,
                root_exposed: s.root_exposed,
                unknown_exposed: s.unknown_exposed,
                exposed_values: s.exposed_values,
                many_exposed: s.many_exposed,
                lost: s.lost,
                tree_count: s.tree_count,
                tree_older: s.tree_older,
            }
        }

        /// The state at the head of a loop with a contract, from `e`, the state where the loop
        /// started (`watched_slot_loop_head` of `kani_aliasing_watched_monitor!` for every slot, on
        /// the masks; bit `j` of every mask is slot `j`). Returns whether the choices are
        /// consistent, which the caller assumes.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[allow(clippy::too_many_arguments)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedm_loop_head"))]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures (r, *final(s)) == mhead_fn(*e, common, writers, may_activate, inits, v_valid, v_active, v_frozen, v_conflicted, v_initialized, v_unknown_exposed),))]
        pub fn watched_loop_head(
            s: &mut WatchedState,
            e: &WatchedState,
            common: u8,
            writers: u8,
            may_activate: u8,
            inits: u8,
            v_valid: u8,
            v_active: u8,
            v_frozen: u8,
            v_conflicted: u8,
            v_initialized: u8,
            v_unknown_exposed: bool,
        ) -> bool {
            let keep = e.chosen;
            // A Reserved slot with interior mutability that no write of the loop is local to
            // (`rim_kept`, read from `e` only) stays valid, as in `watched_slot_loop_head`.
            let rim_kept = e.interior & !e.active & !e.frozen & !may_activate;
            let valid = keep & e.valid & (v_valid | writers | common | rim_kept);
            let active = keep & (e.active | (v_active & may_activate));
            let frozen = keep & (e.frozen | (v_frozen & !common));
            let conflicted = keep & (e.conflicted | (v_conflicted & e.protected & !common));
            let initialized = keep & (e.initialized | (v_initialized & (inits | !e.protected)));
            *s = watched_copy(e);
            s.valid = valid;
            s.active = active;
            s.frozen = frozen;
            s.conflicted = conflicted;
            s.initialized = initialized;
            s.unknown_exposed = e.unknown_exposed | v_unknown_exposed;
            // A tag becomes Frozen only from Active, an interior-mutable Reserved never does, a
            // conflicted tag is Reserved, and an Active one is initialized.
            (frozen & !e.frozen & !active)
                | (frozen & e.interior & !active)
                | (conflicted & (active | frozen))
                | (active & !initialized)
                == 0
        }

        /// Where an iteration of a loop with a contract ends: whether every slot kept what
        /// `watched_loop_head` assumed of it (`watched_slot_loop_latch` of
        /// `kani_aliasing_watched_monitor!` for every slot, on the masks).
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedm_loop_latch"))]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == mlatch_fn(*s, *e, common, writers, may_activate, inits),))]
        pub fn watched_loop_latch(
            s: &WatchedState,
            e: &WatchedState,
            common: u8,
            writers: u8,
            may_activate: u8,
            inits: u8,
        ) -> bool {
            let x_active = s.valid & !s.frozen & s.active;
            let x_same_reserved = s.valid
                & !s.frozen
                & !s.active
                & !(s.conflicted ^ e.conflicted)
                & !(s.interior ^ e.interior);
            let keep = (!e.valid & !s.valid)
                | (e.valid & e.frozen & s.valid & s.frozen)
                | (e.valid & !e.frozen & e.active & x_active)
                | (e.valid & !e.frozen & !e.active & (x_same_reserved | (!e.conflicted & x_active)));
            // The head kept valid the writers and `rim_kept` (`watched_loop_head`).
            let rim_kept = e.interior & !e.active & !e.frozen & !may_activate;
            let lost = (writers | rim_kept) & e.valid & !s.valid;
            let activated =
                !may_activate & e.valid & !e.frozen & !e.active & s.valid & (s.frozen | s.active);
            // A protected slot no access of the loop at the tracked byte is local to does not
            // become initialized (`watched_loop_head`).
            let inited = !inits & e.protected & !e.initialized & s.initialized;
            // An iteration that loses a protected reference fails the latch.
            (e.chosen & ((common & !keep) | lost | activated | inited) == 0) & (e.lost | !s.lost)
        }

        /// The slots the loop's accesses through the pointer tagged `tag` are local to: more
        /// than `WATCHED_ALL_SLOTS` if the tag is no tag of the allocation's own tree.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watchedm_loop_root_below")
        )]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == mroot_below_fn(*s, tag),))]
        pub fn watched_loop_root_below(s: &WatchedState, tag: u8) -> u8 {
            if tag > WATCHED_LAST_TAG {
                64
            } else if s.tree_count != 0 && watched_tree_of(s, tag) != 0 {
                64
            } else {
                watched_below(tag)
            }
        }

        /// The `usable` clause of a loop with a contract for the pointer tagged `tag` (see
        /// `kani_aliasing_watched_monitor!`): `W`'s check of a local access in `s` if it passed in
        /// `e` and fails in `s`.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedm_loop_usable"))]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == musable_fn(*s, *e, tag, is_write), is_write || r != WATCHED_WRITE_FROZEN,))]
        pub fn watched_loop_usable(s: &WatchedState, e: &WatchedState, tag: u8, is_write: bool) -> u8 {
            let main = if s.tree_count == 0 {
                tag <= WATCHED_LAST_TAG
            } else {
                tag <= WATCHED_LAST_TAG && watched_tree_of(s, tag) == 0
            };
            let in_w = main & (watched_below(tag) & 1 != 0) & (e.chosen & 1 != 0);
            // A local access through `W`: invalidated if Disabled, a write to a Frozen or to a
            // protected conflicted Reserved.
            let was_ok = (e.valid & 1 != 0)
                & !(is_write & (e.frozen & 1 != 0))
                & !(is_write & (e.protected & e.conflicted & 1 != 0));
            let now = if s.valid & 1 == 0 {
                WATCHED_INVALIDATED
            } else if is_write & (s.frozen & 1 != 0) {
                WATCHED_WRITE_FROZEN
            } else if is_write & (s.protected & s.conflicted & 1 != 0) {
                WATCHED_PROTECTOR
            } else {
                WATCHED_OK
            };
            if in_w & was_ok { now } else { WATCHED_OK }
        }
    };
}
