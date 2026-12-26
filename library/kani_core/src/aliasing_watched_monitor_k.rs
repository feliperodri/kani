// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

// The transition core of the watched-tag monitor of the aliasing checks, with `k` exposure slots
// (`-Z aliasing-checks` with `KANI_ALIASING_MONITOR=watched`, `k` from
// `KANI_ALIASING_EXPOSE_SLOTS`, at most `WATCHED_MAX_EXPOSE`).
//
// This is `kani_aliasing_watched_monitor!` (see there for the design) with up to four exposure
// slots instead of two: the slots are `W`, `T`, `E1`, .., `E4`, and `expose_slots` (`k`, set at
// `watched_initialize`) says how many exposure slots a retag may fill. The slots above `k` are
// never filled, so they stay empty and constant. Every slot follows the same transitions
// (`watched_slot_*`), and every function treats the exposure slots alike, so that the same
// argument holds for every `k`: an instance whose exposure slots hold every exposed tag but the
// root is exact, and an exposure of a tag no slot holds while `E1` .. `Ek` all hold exposed tags
// makes the accesses through pointers created from integers fail closed (`many_exposed`).
//
// Tags (`u8`), for pointers into the tracked allocation, with six slots instead of four:
//
// - below `0xC0`: bits 0-5 are `below`, the slots that are ancestors of the pointer or the pointer
//   itself (bit 0 `W`, 1 `T`, 2 `E1`, 3 `E2`, 4 `E3`, 5 `E4`), and bits 6-7 its *kind*: 0 the
//   pointer is no slot (a descendant of the slots in `below`), 1 it is the own reference of the
//   slot whose ancestors are exactly `below`, 2 it is a shared reference to the bytes of an
//   `UnsafeCell` reborrowed from that slot's own reference through such references only (Miri's
//   `Cell` permission). Two slots never have the same ancestors (each is in its own ancestors and
//   not in the other's), so `below` names the slot. With `below` empty, only `0` (the root of
//   the allocation) and `WATCHED_ROOT_CELL_TAG` (`0x80`, a `Cell` reborrowed from the root) are
//   used.
// - A `Cell` is a tag of its own, as in Miri: an exposure slot may hold one (its `cell`), which no
//   access changes and which allows any access when exposed, so that exposing it exposes the
//   `Cell` with its own age, not the slot or root it was reborrowed from. A `Cell` that no slot
//   holds has the `Cell` mark of its parent's slot (kind 2), `WATCHED_ROOT_CELL_TAG` for a `Cell`
//   of the root, or its parent's tag. Its age only matters against the roots of wildcard trees:
//   exposed when no wildcard tree was created after its parent's slot, it is that slot's `Cell`
//   exposure (`cexposed`: a candidate that allows any access, of the slot's age), and a `Cell` of
//   the root exposed before any tree exists is as the root; otherwise exposing it follows the
//   `k + 1` rule of a tag no slot holds.
// - `0xC0 + i`, `i` from 0 to 13: a pointer of tree `i` that is no slot and has no slot above it
//   (tree 0 is the allocation's own tree, the others the wildcard trees).
// - `WATCHED_OTHER_TAG` (`0xF0`), `WATCHED_EXPOSED_TAG` (`0xFE`), `WATCHED_UNKNOWN_TAG` (`0xFF`) as
//   in `kani_aliasing_watched_monitor!`. No other tag is above `0xCD` (`WATCHED_LAST_TAG`); a larger
//   one is unknown.
//
// Invariants the functions rely on (they hold from `watched_initialize` on):
//
// - those of `kani_aliasing_watched_monitor!`, for six slots: a slot that is not `chosen` has
//   every field false or 0, and no tag has its bit; `tree_count <= WATCHED_MAX_TREES` and every
//   slot's `tree <= tree_count`; slot `k`'s `anc` contains `k`, only chosen slots, and only slots
//   of its own tree; the slots in the `below` of any tag are chosen, closed under their slots'
//   ancestors, and in one tree;
// - the ancestors are acyclic: a slot's `anc` holds, besides the slot itself, only slots filled
//   before it (it is its parent's `below` plus itself). So no two slots have the same `anc`, and a
//   tag of kind 1 or 2 names at most one slot, the one whose `anc` is its `below`;
// - a tag of kind 1 or 2 has `below == anc` of a chosen slot; a tag with empty `below` is the root
//   (tree 0) or `WATCHED_TREE_TAG + i` (tree `i`, at most 13, so below `0xF0`);
// - a slot above `expose_slots` is never filled.
//
// Every function is exported as `__VERIFIER_kani_watchedk_*` (see `kani_aliasing_monitor!`).

#[macro_export]
macro_rules! kani_aliasing_watched_monitor_k {
    () => {
        /// The slots.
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
        /// The most exposure slots.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_MAX_EXPOSE: u8 = 4;
        /// Every slot, as a mask.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_ALL: u8 = 63;
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_ALL_SLOTS: u8 = WATCHED_ALL;
        /// The number of wildcard trees the monitor tells apart.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_MAX_TREES: u8 = 13;

        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_ROOT_TAG: u8 = 0;
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_UNKNOWN_TAG: u8 = u8::MAX;
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_EXPOSED_TAG: u8 = u8::MAX - 1;
        /// The tag of a reference into an allocation other than the tracked one.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_OTHER_TAG: u8 = 0xF0;
        /// The kinds of the tags below `WATCHED_TREE_TAG`, as their bits 6-7.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_OWN_TAG: u8 = 0x40;
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_CELL_TAG: u8 = 0x80;
        /// A `Cell` reborrowed from the root that no slot holds (kind 2, no slot below).
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_ROOT_CELL_TAG: u8 = WATCHED_CELL_TAG;
        /// `WATCHED_TREE_TAG + i`: a pointer of tree `i` with no slot above it.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_TREE_TAG: u8 = 0xC0;
        /// The largest tag the monitor produces for a pointer of the tracked allocation (the root
        /// of the last wildcard tree); a larger one other than the special tags is treated as
        /// unknown, so the checks fail closed on it, as in the mask code.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_LAST_TAG: u8 = 0xCD;

        /// Results of an access: the tag-table monitor's `ACCESS_*` codes, and one more.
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
        /// More tags of the tracked allocation were exposed than the slots follow: accesses
        /// through pointers created from integers cannot be decided.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const WATCHED_UNKNOWN_MANY_EXPOSED: u8 = 9;

        /// The state of one watched tag at the tracked byte: the tag-table monitor's fields for
        /// one tag, as booleans (see `kani_aliasing_watched_monitor!`).
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub struct WatchedSlot {
            pub chosen: bool,
            pub anc: u8,
            pub tree: u8,
            pub valid: bool,
            pub active: bool,
            pub frozen: bool,
            pub conflicted: bool,
            pub interior: bool,
            pub protected: bool,
            pub strong: bool,
            pub initialized: bool,
            pub exposed: bool,
            /// The slot holds a `Cell`: no access changes it, and exposed it allows any access.
            pub cell: bool,
            /// A `Cell` reborrowed from the slot, that no slot holds, was exposed while no
            /// wildcard tree was created after the slot (see `watched_expose`).
            pub cexposed: bool,
            pub maybe_disabled: bool,
            pub since_write: bool,
            pub after_write: bool,
        }

        /// The state of the slots at the tracked byte.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub struct WatchedState {
            pub tracked_object_id: usize,
            pub tracked_offset: usize,
            pub w: WatchedSlot,
            pub t: WatchedSlot,
            pub e1: WatchedSlot,
            pub e2: WatchedSlot,
            pub e3: WatchedSlot,
            pub e4: WatchedSlot,
            /// How many exposure slots a retag may fill (`k`): `E1` to `Ek`.
            pub expose_slots: u8,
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

        /// A slot that is not filled.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures kconv(r) == slot_empty_fn(),))]
        pub const fn watched_slot_empty() -> WatchedSlot {
            WatchedSlot {
                chosen: false,
                anc: 0,
                tree: 0,
                valid: false,
                active: false,
                frozen: false,
                conflicted: false,
                interior: false,
                protected: false,
                strong: false,
                initialized: false,
                exposed: false,
                cell: false,
                cexposed: false,
                maybe_disabled: false,
                since_write: false,
                after_write: false,
            }
        }

        /// The state before the harness chooses the tracked byte.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        pub const fn watched_new() -> WatchedState {
            WatchedState {
                tracked_object_id: 0,
                tracked_offset: 0,
                w: watched_slot_empty(),
                t: watched_slot_empty(),
                e1: watched_slot_empty(),
                e2: watched_slot_empty(),
                e3: watched_slot_empty(),
                e4: watched_slot_empty(),
                expose_slots: 0,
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
            unsafe(export_name = "__VERIFIER_kani_watchedk_initialize")
        )]
        pub fn watched_initialize(s: &mut WatchedState, obj: usize, offset: usize, k: u8) {
            s.tracked_object_id = obj;
            s.tracked_offset = offset;
            s.w = watched_slot_empty();
            s.t = watched_slot_empty();
            s.e1 = watched_slot_empty();
            s.e2 = watched_slot_empty();
            s.e3 = watched_slot_empty();
            s.e4 = watched_slot_empty();
            s.expose_slots = if k > WATCHED_MAX_EXPOSE { WATCHED_MAX_EXPOSE } else { k };
            s.any_write = false;
            s.root_exposed = false;
            s.unknown_exposed = false;
            s.exposed_values = false;
            s.many_exposed = false;
            s.lost = false;
            s.tree_count = 0;
            s.tree_older = [0; 14];
        }

        /// Whether the `size` bytes at `offset` of object `obj` contain the tracked byte.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedk_covers"))]
        pub fn watched_covers(s: &WatchedState, obj: usize, offset: usize, size: usize) -> bool {
            s.tracked_object_id == obj
                && s.tracked_offset >= offset
                && s.tracked_offset - offset < size
        }

        /// The mask of the slots for which `w`, `t`, `e1` .. `e4` hold.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedk_mask"))]
        pub fn watched_mask(w: bool, t: bool, e1: bool, e2: bool, e3: bool, e4: bool) -> u8 {
            (w as u8)
                | ((t as u8) << 1)
                | ((e1 as u8) << 2)
                | ((e2 as u8) << 3)
                | ((e3 as u8) << 4)
                | ((e4 as u8) << 5)
        }

        /// The slots above the pointer tagged `tag`, or the pointer itself: empty for the root,
        /// for the pointers no slot is above, and for the tags above `0xE0`.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedk_below"))]
        pub fn watched_below(tag: u8) -> u8 {
            if tag < WATCHED_TREE_TAG { tag & WATCHED_ALL } else { 0 }
        }

        /// The filled slots.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedk_chosen"))]
        pub fn watched_chosen(s: &WatchedState) -> u8 {
            // The masks are written out: a call per slot costs symbolic execution steps.
            (s.w.chosen as u8)
                | ((s.t.chosen as u8) << 1)
                | ((s.e1.chosen as u8) << 2)
                | ((s.e2.chosen as u8) << 3)
                | ((s.e3.chosen as u8) << 4)
                | ((s.e4.chosen as u8) << 5)
        }

        /// The exposed slots.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedk_exposed"))]
        pub fn watched_exposed(s: &WatchedState) -> u8 {
            (s.w.exposed as u8)
                | ((s.t.exposed as u8) << 1)
                | ((s.e1.exposed as u8) << 2)
                | ((s.e2.exposed as u8) << 3)
                | ((s.e3.exposed as u8) << 4)
                | ((s.e4.exposed as u8) << 5)
        }

        /// The slot whose ancestors are `below`, as a mask (empty if none).
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedk_cell_slot"))]
        pub fn watched_cell_slot(s: &WatchedState, below: u8) -> u8 {
            ((s.w.chosen & (s.w.anc == below)) as u8)
                | (((s.t.chosen & (s.t.anc == below)) as u8) << 1)
                | (((s.e1.chosen & (s.e1.anc == below)) as u8) << 2)
                | (((s.e2.chosen & (s.e2.anc == below)) as u8) << 3)
                | (((s.e3.chosen & (s.e3.anc == below)) as u8) << 4)
                | (((s.e4.chosen & (s.e4.anc == below)) as u8) << 5)
        }

        /// The slots with an exposed `Cell` that `cexposed` records.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedk_cexposed"))]
        pub fn watched_cexposed(s: &WatchedState) -> u8 {
            (s.w.cexposed as u8)
                | ((s.t.cexposed as u8) << 1)
                | ((s.e1.cexposed as u8) << 2)
                | ((s.e2.cexposed as u8) << 3)
                | ((s.e3.cexposed as u8) << 4)
                | ((s.e4.cexposed as u8) << 5)
        }

        /// The slots a skipped protector end may have disabled.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watchedk_maybe_disabled")
        )]
        pub fn watched_maybe_disabled(s: &WatchedState) -> u8 {
            (s.w.maybe_disabled as u8)
                | ((s.t.maybe_disabled as u8) << 1)
                | ((s.e1.maybe_disabled as u8) << 2)
                | ((s.e2.maybe_disabled as u8) << 3)
                | ((s.e3.maybe_disabled as u8) << 4)
                | ((s.e4.maybe_disabled as u8) << 5)
        }


        /// The slots in tree `i`.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watchedk_tree_slots")
        )]
        pub fn watched_tree_slots(s: &WatchedState, i: u8) -> u8 {
            ((s.w.chosen & (s.w.tree == i)) as u8)
                | (((s.t.chosen & (s.t.tree == i)) as u8) << 1)
                | (((s.e1.chosen & (s.e1.tree == i)) as u8) << 2)
                | (((s.e2.chosen & (s.e2.tree == i)) as u8) << 3)
                | (((s.e3.chosen & (s.e3.tree == i)) as u8) << 4)
                | (((s.e4.chosen & (s.e4.tree == i)) as u8) << 5)
        }


        /// The slots whose ancestors meet `b`: with `b` a slot, its descendants and itself.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedk_holders"))]
        pub fn watched_holders(s: &WatchedState, b: u8) -> u8 {
            ((s.w.chosen & (s.w.anc & b != 0)) as u8)
                | (((s.t.chosen & (s.t.anc & b != 0)) as u8) << 1)
                | (((s.e1.chosen & (s.e1.anc & b != 0)) as u8) << 2)
                | (((s.e2.chosen & (s.e2.anc & b != 0)) as u8) << 3)
                | (((s.e3.chosen & (s.e3.anc & b != 0)) as u8) << 4)
                | (((s.e4.chosen & (s.e4.anc & b != 0)) as u8) << 5)
        }

        /// The intersection of the ancestors of the slots in `c` (all slots if `c` is empty).
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watchedk_paths_all")
        )]
        pub fn watched_paths_all(s: &WatchedState, c: u8) -> u8 {
            (if c & 1 != 0 { s.w.anc } else { WATCHED_ALL })
                & (if c & 2 != 0 { s.t.anc } else { WATCHED_ALL })
                & (if c & 4 != 0 { s.e1.anc } else { WATCHED_ALL })
                & (if c & 8 != 0 { s.e2.anc } else { WATCHED_ALL })
                & (if c & 16 != 0 { s.e3.anc } else { WATCHED_ALL })
                & (if c & 32 != 0 { s.e4.anc } else { WATCHED_ALL })
        }

        /// The union of the ancestors of the slots in `c`.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watchedk_paths_any")
        )]
        pub fn watched_paths_any(s: &WatchedState, c: u8) -> u8 {
            (if c & 1 != 0 { s.w.anc } else { 0u8 })
                | (if c & 2 != 0 { s.t.anc } else { 0u8 })
                | (if c & 4 != 0 { s.e1.anc } else { 0u8 })
                | (if c & 8 != 0 { s.e2.anc } else { 0u8 })
                | (if c & 16 != 0 { s.e3.anc } else { 0u8 })
                | (if c & 32 != 0 { s.e4.anc } else { 0u8 })
        }

        /// The tree of the slots in `below` (not empty): they are all in one tree.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watchedk_slot_tree")
        )]
        pub fn watched_slot_tree(s: &WatchedState, below: u8) -> u8 {
            if below & 1 != 0 {
                s.w.tree
            } else if below & 2 != 0 {
                s.t.tree
            } else if below & 4 != 0 {
                s.e1.tree
            } else if below & 8 != 0 {
                s.e2.tree
            } else if below & 16 != 0 {
                s.e3.tree
            } else {
                s.e4.tree
            }
        }

        /// The tree of the pointer tagged `tag` (a tag of the tracked allocation, at most
        /// `WATCHED_LAST_TAG`).
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedk_tree_of"))]
        pub fn watched_tree_of(s: &WatchedState, tag: u8) -> u8 {
            if tag >= WATCHED_TREE_TAG {
                tag - WATCHED_TREE_TAG
            } else if tag & WATCHED_ALL != 0 {
                watched_slot_tree(s, tag & WATCHED_ALL)
            } else {
                0
            }
        }

        /// Whether the access breaks a rule for the slot `x`, which sees a local access if
        /// `local`, a foreign one if `foreign` (see `kani_aliasing_watched_monitor!`).
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watchedk_slot_check")
        )]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == check_fn(kconv(*x), local, foreign, is_write), is_write || r != WATCHED_WRITE_FROZEN,))]
        pub fn watched_slot_check(
            x: &WatchedSlot,
            local: bool,
            foreign: bool,
            is_write: bool,
        ) -> u8 {
            let foreign = foreign & x.valid;
            let invalidated = local & !x.valid;
            let write_frozen = is_write & local & x.frozen;
            let protector = (is_write & local & x.protected & x.conflicted)
                | (is_write & foreign & !(x.interior & !x.active) & x.protected & x.initialized)
                | (!is_write & foreign & x.protected & x.active & !x.frozen);
            if invalidated {
                WATCHED_INVALIDATED
            } else if write_frozen {
                WATCHED_WRITE_FROZEN
            } else if protector {
                WATCHED_PROTECTOR
            } else {
                WATCHED_OK
            }
        }

        /// The transition of the slot `x` for an access that is local to it if `local`, foreign
        /// if `foreign` (see `kani_aliasing_watched_monitor!`).
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watchedk_slot_step")
        )]
        #[cfg_attr(verus_keep_ghost, verifier::spinoff_prover)]
        #[cfg_attr(verus_keep_ghost, verifier::rlimit(60))]
        #[cfg_attr(verus_keep_ghost, verus_spec(ensures kconv(*final(x)) == step_fn(kconv(*old(x)), local && !old(x).cell, foreign && !old(x).cell, is_write), final(x).cell == old(x).cell, final(x).cexposed == old(x).cexposed,))]
        pub fn watched_slot_step(x: &mut WatchedSlot, local: bool, foreign: bool, is_write: bool) {
            // A `Cell` sees no access (Miri's `Cell` ignores every access).
            let local = local & !x.cell;
            let foreign = foreign & x.valid & !x.cell;
            let disabled = is_write & foreign & !(x.interior & !x.active);
            let conflicted = !is_write & foreign & x.protected & !x.active & !x.frozen;
            let frozen = !is_write & foreign & x.active;
            x.valid = x.valid & !disabled;
            x.active = x.active | (is_write & local);
            x.conflicted = x.conflicted | conflicted;
            x.frozen = x.frozen | frozen;
            x.initialized = x.initialized | local;
            x.maybe_disabled = x.maybe_disabled & !disabled & !local;
        }

        /// One access to the tracked byte: the slots in `local` see a local access, those in
        /// `foreign` a foreign one, the others none. Only `W`'s violations are reported; a failing
        /// access changes nothing.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedk_apply"))]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures is_write || r != WATCHED_WRITE_FROZEN,))]
        pub fn watched_apply(s: &mut WatchedState, local: u8, foreign: u8, is_write: bool) -> u8 {
            let local_w = s.w.chosen & (local & 1 != 0);
            let foreign_w = s.w.chosen & (foreign & 1 != 0);
            let local_t = s.t.chosen & (local & 2 != 0);
            let foreign_t = s.t.chosen & (foreign & 2 != 0);
            let local_e1 = s.e1.chosen & (local & 4 != 0);
            let foreign_e1 = s.e1.chosen & (foreign & 4 != 0);
            let local_e2 = s.e2.chosen & (local & 8 != 0);
            let foreign_e2 = s.e2.chosen & (foreign & 8 != 0);
            let local_e3 = s.e3.chosen & (local & 16 != 0);
            let foreign_e3 = s.e3.chosen & (foreign & 16 != 0);
            let local_e4 = s.e4.chosen & (local & 32 != 0);
            let foreign_e4 = s.e4.chosen & (foreign & 32 != 0);
            let code = watched_slot_check(&s.w, local_w, foreign_w, is_write);
            // Written without a branch, so that symbolic execution does not merge the state:
            // a failing access changes nothing.
            let ok = code == WATCHED_OK;
            watched_slot_step(&mut s.w, local_w & ok, foreign_w & ok, is_write);
            watched_slot_step(&mut s.t, local_t & ok, foreign_t & ok, is_write);
            // An exposure slot above `k` is never filled, and a step changes no slot that is not:
            // the tests on `k`, a constant of the run, keep symbolic execution from running them.
            if s.expose_slots >= 1 {
                watched_slot_step(&mut s.e1, local_e1 & ok, foreign_e1 & ok, is_write);
            }
            if s.expose_slots >= 2 {
                watched_slot_step(&mut s.e2, local_e2 & ok, foreign_e2 & ok, is_write);
            }
            if s.expose_slots >= 3 {
                watched_slot_step(&mut s.e3, local_e3 & ok, foreign_e3 & ok, is_write);
            }
            if s.expose_slots >= 4 {
                watched_slot_step(&mut s.e4, local_e4 & ok, foreign_e4 & ok, is_write);
            }
            s.any_write = s.any_write | (is_write & ok);
            code
        }

        /// Whether the exposed slot `x` allows an access through a pointer created from an
        /// integer (Miri's `strongest_allowed_local_access`): an exposed `Cell` allows any.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watchedk_slot_candidate")
        )]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == kcand(kconv(*x), x.cell, x.cexposed, is_write),))]
        pub fn watched_slot_candidate(x: &WatchedSlot, is_write: bool) -> bool {
            x.chosen
                & ((x.exposed
                    & (x.cell | (x.valid & !(is_write & (x.frozen | (x.protected & x.conflicted))))))
                    | x.cexposed)
        }

        /// The candidate slots of an access through a pointer created from an integer.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watchedk_candidates")
        )]
        pub fn watched_candidates(s: &WatchedState, is_write: bool) -> u8 {
            (watched_slot_candidate(&s.w, is_write) as u8)
                | ((watched_slot_candidate(&s.t, is_write) as u8) << 1)
                | ((watched_slot_candidate(&s.e1, is_write) as u8) << 2)
                | ((watched_slot_candidate(&s.e2, is_write) as u8) << 3)
                | ((watched_slot_candidate(&s.e3, is_write) as u8) << 4)
                | ((watched_slot_candidate(&s.e4, is_write) as u8) << 5)
        }

        /// A wildcard access to every tree but `own` (see `kani_aliasing_watched_monitor!`).
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[allow(clippy::too_many_arguments)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedk_wildcard"))]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures is_write || r != WATCHED_WRITE_FROZEN,))]
        pub fn watched_wildcard(
            s: &mut WatchedState,
            is_write: bool,
            own: u8,
            older: u8,
            has_older: bool,
            local0: u8,
            foreign0: u8,
        ) -> u8 {
            if s.many_exposed {
                return WATCHED_UNKNOWN_MANY_EXPOSED;
            }
            if watched_maybe_disabled(s) & watched_exposed(s) & !own != 0 {
                return WATCHED_UNKNOWN_WILDCARD;
            }
            let chosen = watched_chosen(s);
            let cands = watched_candidates(s, is_write) & !own;
            let main = watched_tree_slots(s, 0);
            let main_cands = cands & main;
            let root = s.root_exposed;
            if main_cands == 0 && !root {
                return WATCHED_NOT_EXPOSED;
            }
            if has_older && !root && main_cands & older == 0 {
                return WATCHED_NOT_EXPOSED;
            }
            let main_all = watched_paths_all(s, main_cands);
            let any = watched_paths_any(s, cands);
            let main_local = if root { 0 } else { main_all & main & !own };
            let above = if has_older { !older & WATCHED_ALL } else { 0 };
            if main_local & above != 0 {
                return WATCHED_NOT_EXPOSED;
            }
            let wild_local = main_local;
            let wild_foreign = chosen & !own & !main_local & (!any | above);
            let before_read = watched_candidates(s, false);
            let before_write = watched_candidates(s, true);
            // A read through a wildcard tree keeps `maybe_disabled` on the tree's slots that are
            // Active or protected: a protector end this run skips may have made them Frozen or
            // conflicted, which the read does not show.
            let keep = if is_write { 0 } else { watched_maybe_disabled(s) & local0 };
            let code = watched_apply(s, local0 | wild_local, foreign0 | wild_foreign, is_write);
            s.w.maybe_disabled = s.w.maybe_disabled
                | (keep & 1 != 0 && (s.w.active || s.w.protected));
            s.t.maybe_disabled = s.t.maybe_disabled
                | (keep & 2 != 0 && (s.t.active || s.t.protected));
            s.e1.maybe_disabled = s.e1.maybe_disabled
                | (keep & 4 != 0 && (s.e1.active || s.e1.protected));
            s.e2.maybe_disabled = s.e2.maybe_disabled
                | (keep & 8 != 0 && (s.e2.active || s.e2.protected));
            s.e3.maybe_disabled = s.e3.maybe_disabled
                | (keep & 16 != 0 && (s.e3.active || s.e3.protected));
            s.e4.maybe_disabled = s.e4.maybe_disabled
                | (keep & 32 != 0 && (s.e4.active || s.e4.protected));
            if code == WATCHED_OK
                && ((watched_candidates(s, false) ^ before_read)
                    | (watched_candidates(s, true) ^ before_write))
                    & !own
                    != 0
            {
                return WATCHED_UNKNOWN_WILDCARD;
            }
            code
        }

        /// `watched_wrote` for one slot.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watchedk_slot_wrote")
        )]
        #[cfg_attr(verus_keep_ghost, verus_spec(ensures kconv(*final(x)) == kwrote_slot(kconv(*old(x)), wrote),))]
        pub fn watched_slot_wrote(x: &mut WatchedSlot, wrote: bool) {
            x.since_write = x.since_write & !wrote;
        }

        /// If `wrote`, a write disabled every slot off its path: no protector end can disable
        /// the slots filled before it anymore.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedk_wrote"))]
        pub fn watched_wrote(s: &mut WatchedState, wrote: bool) {
            watched_slot_wrote(&mut s.w, wrote);
            watched_slot_wrote(&mut s.t, wrote);
            if s.expose_slots >= 1 {
                watched_slot_wrote(&mut s.e1, wrote);
            }
            if s.expose_slots >= 2 {
                watched_slot_wrote(&mut s.e2, wrote);
            }
            if s.expose_slots >= 3 {
                watched_slot_wrote(&mut s.e3, wrote);
            }
            if s.expose_slots >= 4 {
                watched_slot_wrote(&mut s.e4, wrote);
            }
        }

        /// An access to the tracked byte through the pointer tagged `tag`.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedk_access"))]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures is_write || r != WATCHED_WRITE_FROZEN,))]
        pub fn watched_access(s: &mut WatchedState, tag: u8, is_write: bool) -> u8 {
            // Nothing is decided after a protected reference that no slot can watch.
            if s.lost {
                return WATCHED_UNKNOWN;
            }
            // `exposed_values` first: concrete for symbolic execution.
            if s.exposed_values & (tag == WATCHED_EXPOSED_TAG) {
                if s.unknown_exposed {
                    return WATCHED_UNKNOWN_EXPOSED;
                }
                return watched_wildcard(s, is_write, 0, 0, false, 0, 0);
            }
            let known = tag <= WATCHED_LAST_TAG;
            let mask = if known { WATCHED_ALL } else { 0u8 };
            // The tags from `WATCHED_TREE_TAG` on have no slot above them.
            let below = if tag < WATCHED_TREE_TAG { tag & WATCHED_ALL } else { 0u8 };
            if s.tree_count == 0 || !known || watched_tree_of(s, tag) == 0 {
                let code = watched_apply(s, below, watched_chosen(s) & !below & mask, is_write);
                watched_wrote(s, known & (code == WATCHED_OK) & is_write);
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
        /// pointer tagged `parent`, when no slot holds it: the slot identity of an own reference
        /// becomes a `Cell` mark, the root's becomes `WATCHED_ROOT_CELL_TAG` (so that exposing it
        /// does not expose the root).
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedk_cell_tag"))]
        pub fn watched_cell_tag(parent: u8) -> u8 {
            if parent >= WATCHED_OWN_TAG && parent < WATCHED_CELL_TAG {
                parent + WATCHED_OWN_TAG
            } else if parent == WATCHED_ROOT_TAG {
                WATCHED_ROOT_CELL_TAG
            } else {
                parent
            }
        }

        /// Fill the slot `x` with a new tag if `pick` (see `kani_aliasing_watched_monitor!`); a
        /// `Cell` (`cell`) is valid, neither Frozen nor protected nor initialized, and no access
        /// changes it.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[allow(clippy::too_many_arguments)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watchedk_slot_fill")
        )]
        #[cfg_attr(verus_keep_ghost, verus_spec(ensures kconv(*final(x)) == kfill_open(kconv(*old(x)), pick, anc, tree, covers && !cell, interior, is_shared && !cell, is_protected && !cell, is_strong, after_write), final(x).cell == ((pick && cell) || (!pick && old(x).cell)), final(x).cexposed == (old(x).cexposed && !pick),))]
        pub fn watched_slot_fill(
            x: &mut WatchedSlot,
            pick: bool,
            anc: u8,
            tree: u8,
            covers: bool,
            interior: bool,
            is_shared: bool,
            is_protected: bool,
            is_strong: bool,
            after_write: bool,
            cell: bool,
        ) {
            *x = WatchedSlot {
                chosen: x.chosen | pick,
                anc: if pick { anc } else { x.anc },
                tree: if pick { tree } else { x.tree },
                valid: x.valid | pick,
                active: x.active & !pick,
                frozen: (pick & is_shared & !cell) | (!pick & x.frozen),
                conflicted: x.conflicted & !pick,
                interior: (pick & interior) | (!pick & x.interior),
                protected: (pick & is_protected & !cell) | (!pick & x.protected),
                strong: (pick & is_protected & is_strong & !cell) | (!pick & x.strong),
                initialized: (pick & covers & !cell) | (!pick & x.initialized),
                exposed: x.exposed & !pick,
                cell: (pick & cell) | (!pick & x.cell),
                cexposed: x.cexposed & !pick,
                maybe_disabled: x.maybe_disabled & !pick,
                since_write: x.since_write | pick,
                after_write: (pick & after_write) | (!pick & x.after_write),
            };
        }

        /// If `grow`, a new wildcard tree, whose root is younger than the slots filled so far.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedk_new_tree"))]
        #[cfg_attr(verus_keep_ghost, verus_spec(requires !grow || old(s).tree_count < WATCHED_MAX_TREES,))]
        pub fn watched_new_tree(s: &mut WatchedState, grow: bool) {
            if grow {
                s.tree_count = s.tree_count + 1;
                let older = watched_chosen(s);
                s.tree_older[(s.tree_count % 14) as usize] = older;
            }
        }


        /// Create a reference from a pointer tagged `parent` and return its tag (see
        /// `kani_aliasing_watched_monitor!`). An exposure slot `Ej` may be filled only if `j` is at
        /// most `expose_slots` and `Ej-1` is filled.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[allow(clippy::too_many_arguments)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watchedk_new_borrow")
        )]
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
            let wild = parent == WATCHED_EXPOSED_TAG;
            let other = (parent == WATCHED_OTHER_TAG) | !in_object;
            let unknown = ((parent > WATCHED_LAST_TAG) & !wild) | (wild & !s.exposed_values);
            let cellish = if covers { in_cell } else { !freeze };
            let is_cell = is_shared & cellish;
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
            let below = if new_tree | (parent >= WATCHED_TREE_TAG) { 0 } else { parent & WATCHED_ALL };
            let tree = if s.tree_count == 0 {
                0
            } else if new_tree {
                s.tree_count
            } else {
                watched_tree_of(s, parent)
            };
            let k = s.expose_slots;
            // A retag fills the slot its choice names if that slot is free and its condition holds.
            let pick_w = fresh_ref & (choice == WATCHED_W) & !s.w.chosen;
            let pick_t = fresh_ref & (choice == WATCHED_T) & !s.t.chosen & is_protected;
            let pick_e1 = fresh & (choice == WATCHED_E1) & !s.e1.chosen & (k >= 1);
            let pick_e2 = fresh & (choice == WATCHED_E2) & !s.e2.chosen & (k >= 2) & s.e1.chosen;
            let pick_e3 = fresh & (choice == WATCHED_E3) & !s.e3.chosen & (k >= 3) & s.e2.chosen;
            let pick_e4 = fresh & (choice == WATCHED_E4) & !s.e4.chosen & (k >= 4) & s.e3.chosen;
            let picked = (pick_w as u8)
                | ((pick_t as u8) << 1)
                | ((pick_e1 as u8) << 2)
                | ((pick_e2 as u8) << 3)
                | ((pick_e3 as u8) << 4)
                | ((pick_e4 as u8) << 5);
            let anc = below | picked;
            let interior = !is_shared & cellish & !is_protected;
            let after = s.any_write;
            watched_slot_fill(
                &mut s.w,
                pick_w,
                anc,
                tree,
                covers,
                interior,
                is_shared,
                is_protected,
                is_strong,
                after,
                is_cell,
            );
            watched_slot_fill(
                &mut s.t,
                pick_t,
                anc,
                tree,
                covers,
                interior,
                is_shared,
                is_protected,
                is_strong,
                after,
                is_cell,
            );
            if k >= 1 {
                watched_slot_fill(
                    &mut s.e1,
                    pick_e1,
                    anc,
                    tree,
                    covers,
                    interior,
                    is_shared,
                    is_protected,
                    is_strong,
                    after,
                    is_cell,
                );
            }
            if k >= 2 {
                watched_slot_fill(
                    &mut s.e2,
                    pick_e2,
                    anc,
                    tree,
                    covers,
                    interior,
                    is_shared,
                    is_protected,
                    is_strong,
                    after,
                    is_cell,
                );
            }
            if k >= 3 {
                watched_slot_fill(
                    &mut s.e3,
                    pick_e3,
                    anc,
                    tree,
                    covers,
                    interior,
                    is_shared,
                    is_protected,
                    is_strong,
                    after,
                    is_cell,
                );
            }
            if k >= 4 {
                watched_slot_fill(
                    &mut s.e4,
                    pick_e4,
                    anc,
                    tree,
                    covers,
                    interior,
                    is_shared,
                    is_protected,
                    is_strong,
                    after,
                    is_cell,
                );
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
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedk_dealloc"))]
        pub fn watched_dealloc(s: &mut WatchedState, tag: u8) -> u8 {
            let code = watched_access(s, tag, true);
            if code != WATCHED_OK {
                return code;
            }
            if s.w.protected && s.w.strong && s.w.initialized {
                return WATCHED_PROTECTED_DEALLOC;
            }
            WATCHED_OK
        }

        /// A pointer created from an integer now exists.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watchedk_note_exposed")
        )]
        pub fn watched_note_exposed(s: &mut WatchedState) {
            s.exposed_values = true;
        }

        /// Slot `x` is exposed if `yes`.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watchedk_slot_expose")
        )]
        #[cfg_attr(verus_keep_ghost, verus_spec(ensures kconv(*final(x)) == kexp_open(kconv(*old(x)), yes),))]
        pub fn watched_slot_expose(x: &mut WatchedSlot, yes: bool) {
            x.exposed = x.exposed | yes;
        }

        /// A `Cell` reborrowed from slot `x` is exposed if `yes` (see `watched_expose`).
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watchedk_slot_cexpose")
        )]
        pub fn watched_slot_cexpose(x: &mut WatchedSlot, yes: bool) {
            x.cexposed = x.cexposed | yes;
        }



        /// Record that the pointer tagged `tag` was exposed (see `kani_aliasing_watched_monitor!`):
        /// returns false if this run's choices cannot follow every exposed tag although another
        /// run's can (the tag is no slot while one of `E1` .. `Ek` is free or holds a tag not
        /// exposed yet). With `E1` .. `Ek` all holding exposed tags, a tag no slot holds sets
        /// `many_exposed`: the `k + 1`-th exposed tag.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedk_expose"))]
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
                // A slot's own reference (a `Cell` slot's too): that slot is exposed.
                let below = tag & WATCHED_ALL;
                let yes_w = s.w.chosen & (s.w.anc == below);
                let yes_t = s.t.chosen & (s.t.anc == below);
                let yes_e1 = s.e1.chosen & (s.e1.anc == below);
                let yes_e2 = s.e2.chosen & (s.e2.anc == below);
                let yes_e3 = s.e3.chosen & (s.e3.anc == below);
                let yes_e4 = s.e4.chosen & (s.e4.anc == below);
                watched_slot_expose(&mut s.w, yes_w);
                watched_slot_expose(&mut s.t, yes_t);
                let k = s.expose_slots;
                if k >= 1 {
                    watched_slot_expose(&mut s.e1, yes_e1);
                }
                if k >= 2 {
                    watched_slot_expose(&mut s.e2, yes_e2);
                }
                if k >= 3 {
                    watched_slot_expose(&mut s.e3, yes_e3);
                }
                if k >= 4 {
                    watched_slot_expose(&mut s.e4, yes_e4);
                }
                // A tag of that kind names a filled slot in every reachable state; if none, the
                // exposed tag is unknown (fail closed), as in the mask code.
                let none = !(yes_w | yes_t | yes_e1 | yes_e2 | yes_e3 | yes_e4);
                if in_tracked & none {
                    s.unknown_exposed = true;
                }
                true
            } else if (tag >> 6 == WATCHED_CELL_TAG >> 6)
                & ((s.tree_count == 0)
                    | (watched_cell_slot(s, tag & WATCHED_ALL)
                        & !s.tree_older[(s.tree_count % 14) as usize]
                        != 0))
            {
                // A `Cell` that no slot holds (kind 2, `WATCHED_CELL_TAG` to `WATCHED_TREE_TAG`),
                // reborrowed from the slot whose ancestors are its `below` (from the root if
                // empty), with no wildcard tree created after that slot:
                // it is older than a tree exactly when the slot is, and its exposure is the
                // slot's `Cell` exposure (`cexposed`). A `Cell` of the root exposed before any tree
                // exists is as the root, which is always valid and older than every tree.
                let below = tag & WATCHED_ALL;
                if below == 0 {
                    if in_tracked {
                        s.root_exposed = true;
                    }
                } else {
                    let yes_w = s.w.chosen & (s.w.anc == below);
                    let yes_t = s.t.chosen & (s.t.anc == below);
                    let yes_e1 = s.e1.chosen & (s.e1.anc == below);
                    let yes_e2 = s.e2.chosen & (s.e2.anc == below);
                    let yes_e3 = s.e3.chosen & (s.e3.anc == below);
                    let yes_e4 = s.e4.chosen & (s.e4.anc == below);
                    watched_slot_cexpose(&mut s.w, yes_w);
                    watched_slot_cexpose(&mut s.t, yes_t);
                    let k = s.expose_slots;
                    if k >= 1 {
                        watched_slot_cexpose(&mut s.e1, yes_e1);
                    }
                    if k >= 2 {
                        watched_slot_cexpose(&mut s.e2, yes_e2);
                    }
                    if k >= 3 {
                        watched_slot_cexpose(&mut s.e3, yes_e3);
                    }
                    if k >= 4 {
                        watched_slot_cexpose(&mut s.e4, yes_e4);
                    }
                    let none = !(yes_w | yes_t | yes_e1 | yes_e2 | yes_e3 | yes_e4);
                    if in_tracked & none {
                        s.unknown_exposed = true;
                    }
                }
                true
            } else if !in_tracked {
                true
            } else {
                // A tag no slot holds, a `Cell` mark of a slot with a wildcard tree created after
                // it among them.
                let k = s.expose_slots;
                // `E1` .. `Ek` all hold exposed tags (the slots above `k` are not used).
                let full = ((k < 1) | (s.e1.chosen & s.e1.exposed))
                    & ((k < 2) | (s.e2.chosen & s.e2.exposed))
                    & ((k < 3) | (s.e3.chosen & s.e3.exposed))
                    & ((k < 4) | (s.e4.chosen & s.e4.exposed));
                if full {
                    s.many_exposed = true;
                }
                full
            }
        }

        /// If `skipped`, a protector end that this run does not follow may be a write, foreign
        /// to the slots that are not above the protected pointer (`above`): record the slot `x`
        /// as maybe disabled if such a write would disable it and no earlier write did. A slot of
        /// a wildcard tree is recorded whenever the end may change it (valid, not an
        /// interior-mutable Reserved): the facts that bound the change hold in the allocation's
        /// tree only.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watchedk_slot_skip_end")
        )]
        #[cfg_attr(verus_keep_ghost, verus_spec(ensures kconv(*final(x)) == skip_end_fn(kconv(*old(x)), skipped && !old(x).cell, above), final(x).cell == old(x).cell, final(x).cexposed == old(x).cexposed,))]
        pub fn watched_slot_skip_end(x: &mut WatchedSlot, skipped: bool, above: bool) {
            let skipped = skipped & !x.cell;
            x.maybe_disabled = x.maybe_disabled
                | (skipped
                    & x.chosen
                    & x.since_write
                    & x.after_write
                    & x.valid
                    & !x.initialized
                    & !(x.interior & !x.active)
                    & !above)
                | (skipped & x.chosen & (x.tree != 0) & x.valid & !(x.interior & !x.active));
        }

        /// The end of the slot `x`'s protector if `end`: it stops being protected (and so
        /// conflicted).
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watchedk_slot_unprotect")
        )]
        #[cfg_attr(verus_keep_ghost, verus_spec(ensures kconv(*final(x)) == unprotect_fn(kconv(*old(x)), end),))]
        pub fn watched_slot_unprotect(x: &mut WatchedSlot, end: bool) {
            x.protected = x.protected & !end;
            x.strong = x.strong & !end;
            x.conflicted = x.conflicted & !end;
        }

        /// Whether the slot `x`, of a wildcard tree, is in a tree whose root is younger than the
        /// oldest exposed slot of `mine` (see `watched_skipped`).
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watchedk_slot_skipped")
        )]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == (x.chosen && x.tree != 0 && s.tree_older[(x.tree % 14) as int] & mine != 0),))]
        pub fn watched_slot_skipped(s: &WatchedState, x: &WatchedSlot, mine: u8) -> bool {
            x.chosen && x.tree != 0 && s.tree_older[(x.tree % 14) as usize] & mine != 0
        }

        /// The wildcard-tree slots that the end of a protector whose subtree has the exposed
        /// slots `mine` skips (Miri's `min_exposed_child`).
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedk_skipped"))]
        pub fn watched_skipped(s: &WatchedState, mine: u8) -> u8 {
            (watched_slot_skipped(s, &s.w, mine) as u8)
                | ((watched_slot_skipped(s, &s.t, mine) as u8) << 1)
                | ((watched_slot_skipped(s, &s.e1, mine) as u8) << 2)
                | ((watched_slot_skipped(s, &s.e2, mine) as u8) << 3)
                | ((watched_slot_skipped(s, &s.e3, mine) as u8) << 4)
                | ((watched_slot_skipped(s, &s.e4, mine) as u8) << 5)
        }

        /// The protector of the argument tagged `tag` ends (see `kani_aliasing_watched_monitor!`).
        /// The argument is the own reference of the slot whose ancestors are its `below` if its
        /// kind is 1; only `W`'s and `T`'s ends are applied, the others skipped.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watchedk_end_protector")
        )]
        pub fn watched_end_protector(s: &mut WatchedState, tag: u8) -> u8 {
            // Nothing is decided after a protected reference that no slot can watch.
            if s.lost {
                return WATCHED_UNKNOWN;
            }
            // The unknown tag, a pointer created from an integer, or a reference into another
            // allocation: nothing (without a branch on the tag, which is symbolic).
            let known = tag <= WATCHED_LAST_TAG;
            let below = if tag < WATCHED_TREE_TAG { tag & WATCHED_ALL } else { 0 };
            let kind = if known { tag >> 6 } else { 0 };
            let is_own = (below != 0) & (kind == 1);
            let is_w = is_own & s.w.chosen & (s.w.anc == below);
            let is_t = is_own & s.t.chosen & (s.t.anc == below);
            let is_e1 = is_own & s.e1.chosen & (s.e1.anc == below);
            let is_e2 = is_own & s.e2.chosen & (s.e2.anc == below);
            let is_e3 = is_own & s.e3.chosen & (s.e3.anc == below);
            let is_e4 = is_own & s.e4.chosen & (s.e4.anc == below);
            // An own reference names a filled slot in every reachable state; if none, the end is
            // undecided (fail closed), as in the mask code.
            let orphan = is_own & !(is_w | is_t | is_e1 | is_e2 | is_e3 | is_e4);
            // No slot, or an exposure slot: the end is skipped (the root and `Cell`s are not
            // protected; a `Cell` slot's end performs no access).
            let skipped = ((below != 0) & (kind == 0))
                | (known & (kind == 3))
                | (is_e1 & !s.e1.cell)
                | (is_e2 & !s.e2.cell)
                | (is_e3 & !s.e3.cell)
                | (is_e4 & !s.e4.cell);
            watched_slot_skip_end(&mut s.w, skipped, below & 1 != 0);
            watched_slot_skip_end(&mut s.t, skipped, below & 2 != 0);
            let k = s.expose_slots;
            if k >= 1 {
                watched_slot_skip_end(&mut s.e1, skipped, below & 4 != 0);
            }
            if k >= 2 {
                watched_slot_skip_end(&mut s.e2, skipped, below & 8 != 0);
            }
            if k >= 3 {
                watched_slot_skip_end(&mut s.e3, skipped, below & 16 != 0);
            }
            if k >= 4 {
                watched_slot_skip_end(&mut s.e4, skipped, below & 32 != 0);
            }
            let bit = (is_w as u8) | ((is_t as u8) << 1);
            let applies = (is_w & s.w.protected & s.w.initialized & s.w.valid)
                | (is_t & s.t.protected & s.t.initialized & s.t.valid);
            let is_write = (is_w & s.w.active & !s.w.frozen) | (is_t & s.t.active & !s.t.frozen);
            let anc = if is_w {
                s.w.anc
            } else if is_t {
                s.t.anc
            } else {
                0
            };
            let chosen = watched_chosen(s);
            let wild_slots = if s.tree_count == 0 { 0 } else { chosen & !watched_tree_slots(s, 0) };
            let in_wild_tree = applies & (bit & wild_slots != 0);
            let many = applies & !in_wild_tree & s.many_exposed & (wild_slots != 0);
            let descendants = watched_holders(s, bit) & !bit;
            let mine = (descendants | bit) & (watched_exposed(s) | watched_cexposed(s));
            let skip = if (wild_slots != 0) & (mine != 0) { watched_skipped(s, mine) } else { 0 };
            let go = applies & !in_wild_tree & !many;
            let local = if go { anc } else { 0 };
            let foreign = if go { chosen & !anc & !descendants & !skip } else { 0 };
            let code = watched_apply(s, local, foreign, go & is_write);
            watched_slot_unprotect(&mut s.w, is_w);
            watched_slot_unprotect(&mut s.t, is_t);
            if k >= 1 {
                watched_slot_unprotect(&mut s.e1, is_e1);
            }
            if k >= 2 {
                watched_slot_unprotect(&mut s.e2, is_e2);
            }
            if k >= 3 {
                watched_slot_unprotect(&mut s.e3, is_e3);
            }
            if k >= 4 {
                watched_slot_unprotect(&mut s.e4, is_e4);
            }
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

        /// `watched_access`, `watched_new_borrow` and `watched_dealloc` with the compiler's hint
        /// that the tag may be `EXPOSED_TAG` (see `kani_aliasing_watched!`), which this version
        /// does not use.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedk_access_hint"))]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures is_write || r != WATCHED_WRITE_FROZEN,))]
        pub fn watched_access_hint(s: &mut WatchedState, tag: u8, is_write: bool, _may_wild: bool) -> u8 {
            watched_access(s, tag, is_write)
        }

        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[allow(clippy::too_many_arguments)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watchedk_new_borrow_hint")
        )]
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
            _may_wild: bool,
        ) -> u8 {
            watched_new_borrow(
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
            )
        }

        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedk_dealloc_hint"))]
        pub fn watched_dealloc_hint(s: &mut WatchedState, tag: u8, _may_wild: bool) -> u8 {
            watched_dealloc(s, tag)
        }

        // Loops with a contract (see `kani_aliasing_watched_monitor!`).

        /// A copy of the slot `x`.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedk_slot_copy"))]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == *x,))]
        pub fn watched_slot_copy(x: &WatchedSlot) -> WatchedSlot {
            WatchedSlot {
                chosen: x.chosen,
                anc: x.anc,
                tree: x.tree,
                valid: x.valid,
                active: x.active,
                frozen: x.frozen,
                conflicted: x.conflicted,
                interior: x.interior,
                protected: x.protected,
                strong: x.strong,
                initialized: x.initialized,
                exposed: x.exposed,
                cell: x.cell,
                cexposed: x.cexposed,
                maybe_disabled: x.maybe_disabled,
                since_write: x.since_write,
                after_write: x.after_write,
            }
        }

        /// A copy of the state `s`.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedk_copy"))]
        pub fn watched_copy(s: &WatchedState) -> WatchedState {
            WatchedState {
                tracked_object_id: s.tracked_object_id,
                tracked_offset: s.tracked_offset,
                w: watched_slot_copy(&s.w),
                t: watched_slot_copy(&s.t),
                e1: watched_slot_copy(&s.e1),
                e2: watched_slot_copy(&s.e2),
                e3: watched_slot_copy(&s.e3),
                e4: watched_slot_copy(&s.e4),
                expose_slots: s.expose_slots,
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

        /// The slot `x` at the head of a loop with a contract (see
        /// `kani_aliasing_watched_monitor!`).
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[allow(clippy::too_many_arguments)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watchedk_slot_loop_head")
        )]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures kconv(*final(x)) == khead_slot(kconv(*e), local, writer, may_activate, init_ok, v_valid, v_active, v_frozen, v_conflicted, v_initialized), r == khead_ok(kconv(*e), kconv(*final(x))),))]
        pub fn watched_slot_loop_head(
            x: &mut WatchedSlot,
            e: &WatchedSlot,
            local: bool,
            writer: bool,
            may_activate: bool,
            init_ok: bool,
            v_valid: bool,
            v_active: bool,
            v_frozen: bool,
            v_conflicted: bool,
            v_initialized: bool,
        ) -> bool {
            let keep = e.chosen;
            // A Reserved slot with interior mutability that no write of the loop is local to
            // (`rim`, read from `e` only) stays valid: a foreign write leaves it as it is, and only
            // a local write, which makes it Active, lets a later foreign write disable it.
            // `watched_slot_loop_latch` fails an iteration that disables it.
            let rim = e.interior & !e.active & !e.frozen & !may_activate;
            let valid = keep & e.valid & (v_valid | writer | local | rim);
            let active = keep & (e.active | (v_active & may_activate));
            let frozen = keep & (e.frozen | (v_frozen & !local));
            let conflicted = keep & (e.conflicted | (v_conflicted & e.protected & !local));
            let initialized = keep & (e.initialized | (v_initialized & (init_ok | !e.protected)));
            *x = WatchedSlot {
                chosen: e.chosen,
                anc: e.anc,
                tree: e.tree,
                valid,
                active,
                frozen,
                conflicted,
                interior: e.interior,
                protected: e.protected,
                strong: e.strong,
                initialized,
                exposed: e.exposed,
                cell: e.cell,
                cexposed: e.cexposed,
                maybe_disabled: e.maybe_disabled,
                since_write: e.since_write,
                after_write: e.after_write,
            };
            !(frozen & !e.frozen & !active)
                & !(frozen & e.interior & !active)
                & !(conflicted & (active | frozen))
                & !(active & !initialized)
        }

        /// The state at the head of a loop with a contract, from `e`, the state where the loop
        /// started (see `kani_aliasing_watched_monitor!`); bit `k` of the masks is slot `k`.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[allow(clippy::too_many_arguments)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedk_loop_head"))]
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
            let ok_w = watched_slot_loop_head(
                &mut s.w,
                &e.w,
                common & 1 != 0,
                writers & 1 != 0,
                may_activate & 1 != 0,
                inits & 1 != 0,
                v_valid & 1 != 0,
                v_active & 1 != 0,
                v_frozen & 1 != 0,
                v_conflicted & 1 != 0,
                v_initialized & 1 != 0,
            );
            let ok_t = watched_slot_loop_head(
                &mut s.t,
                &e.t,
                common & 2 != 0,
                writers & 2 != 0,
                may_activate & 2 != 0,
                inits & 2 != 0,
                v_valid & 2 != 0,
                v_active & 2 != 0,
                v_frozen & 2 != 0,
                v_conflicted & 2 != 0,
                v_initialized & 2 != 0,
            );
            let ok_e1 = e.expose_slots < 1
                || watched_slot_loop_head(
                    &mut s.e1,
                    &e.e1,
                    common & 4 != 0,
                    writers & 4 != 0,
                    may_activate & 4 != 0,
                    inits & 4 != 0,
                    v_valid & 4 != 0,
                    v_active & 4 != 0,
                    v_frozen & 4 != 0,
                    v_conflicted & 4 != 0,
                    v_initialized & 4 != 0,
                );
            let ok_e2 = e.expose_slots < 2
                || watched_slot_loop_head(
                    &mut s.e2,
                    &e.e2,
                    common & 8 != 0,
                    writers & 8 != 0,
                    may_activate & 8 != 0,
                    inits & 8 != 0,
                    v_valid & 8 != 0,
                    v_active & 8 != 0,
                    v_frozen & 8 != 0,
                    v_conflicted & 8 != 0,
                    v_initialized & 8 != 0,
                );
            let ok_e3 = e.expose_slots < 3
                || watched_slot_loop_head(
                    &mut s.e3,
                    &e.e3,
                    common & 16 != 0,
                    writers & 16 != 0,
                    may_activate & 16 != 0,
                    inits & 16 != 0,
                    v_valid & 16 != 0,
                    v_active & 16 != 0,
                    v_frozen & 16 != 0,
                    v_conflicted & 16 != 0,
                    v_initialized & 16 != 0,
                );
            let ok_e4 = e.expose_slots < 4
                || watched_slot_loop_head(
                    &mut s.e4,
                    &e.e4,
                    common & 32 != 0,
                    writers & 32 != 0,
                    may_activate & 32 != 0,
                    inits & 32 != 0,
                    v_valid & 32 != 0,
                    v_active & 32 != 0,
                    v_frozen & 32 != 0,
                    v_conflicted & 32 != 0,
                    v_initialized & 32 != 0,
                );
            // The slots above `k` are not filled in `e`: copy them, so that they stay empty
            // (the state before the head is havocked).
            if e.expose_slots < 1 {
                s.e1 = watched_slot_copy(&e.e1);
            }
            if e.expose_slots < 2 {
                s.e2 = watched_slot_copy(&e.e2);
            }
            if e.expose_slots < 3 {
                s.e3 = watched_slot_copy(&e.e3);
            }
            if e.expose_slots < 4 {
                s.e4 = watched_slot_copy(&e.e4);
            }
            s.tracked_object_id = e.tracked_object_id;
            s.tracked_offset = e.tracked_offset;
            s.expose_slots = e.expose_slots;
            s.any_write = e.any_write;
            s.root_exposed = e.root_exposed;
            s.unknown_exposed = e.unknown_exposed | v_unknown_exposed;
            s.exposed_values = e.exposed_values;
            s.many_exposed = e.many_exposed;
            s.lost = e.lost;
            s.tree_count = e.tree_count;
            s.tree_older = e.tree_older;
            ok_w & ok_t & ok_e1 & ok_e2 & ok_e3 & ok_e4
        }

        /// Where an iteration of a loop with a contract ends: whether the slot `x`, which was `e`
        /// where the loop started, kept what `watched_slot_loop_head` assumed of it.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watchedk_slot_loop_latch")
        )]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures r == klatch_slot(kconv(*x), kconv(*e), local, writer, may_activate, init_ok),))]
        pub fn watched_slot_loop_latch(
            x: &WatchedSlot,
            e: &WatchedSlot,
            local: bool,
            writer: bool,
            may_activate: bool,
            init_ok: bool,
        ) -> bool {
            let x_active = x.valid & !x.frozen & x.active;
            let x_same_reserved = x.valid
                & !x.frozen
                & !x.active
                & (x.conflicted == e.conflicted)
                & (x.interior == e.interior);
            let keep = (!e.valid & !x.valid)
                | (e.valid & e.frozen & x.valid & x.frozen)
                | (e.valid & !e.frozen & e.active & x_active)
                | (e.valid & !e.frozen & !e.active & (x_same_reserved | (!e.conflicted & x_active)));
            // The head kept valid the writers and the Reserved slots with interior mutability that no
            // write of the loop is local to (`rim`, from `e` only, as `watched_slot_loop_head`).
            let rim = e.interior & !e.active & !e.frozen & !may_activate;
            let lost = (writer | rim) & e.valid & !x.valid;
            let activated =
                !may_activate & e.valid & !e.frozen & !e.active & x.valid & (x.frozen | x.active);
            // A protected slot no access of the loop at the tracked byte is local to does not
            // become initialized (`watched_slot_loop_head`).
            let inited = !init_ok & e.protected & !e.initialized & x.initialized;
            !e.chosen | ((!local | keep) & !lost & !activated & !inited)
        }

        /// Where an iteration of a loop with a contract ends: whether every slot kept what
        /// `watched_loop_head` assumed of it.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedk_loop_latch"))]
        pub fn watched_loop_latch(
            s: &WatchedState,
            e: &WatchedState,
            common: u8,
            writers: u8,
            may_activate: u8,
            inits: u8,
        ) -> bool {
            let k = e.expose_slots;
            // An iteration that loses a protected reference fails the latch.
            (e.lost | !s.lost)
                & watched_slot_loop_latch(
                    &s.w,
                    &e.w,
                    common & 1 != 0,
                    writers & 1 != 0,
                    may_activate & 1 != 0,
                    inits & 1 != 0,
                )
                & watched_slot_loop_latch(
                    &s.t,
                    &e.t,
                    common & 2 != 0,
                    writers & 2 != 0,
                    may_activate & 2 != 0,
                    inits & 2 != 0,
                )
                & ((k < 1)
                    || watched_slot_loop_latch(
                        &s.e1,
                        &e.e1,
                        common & 4 != 0,
                        writers & 4 != 0,
                        may_activate & 4 != 0,
                        inits & 4 != 0,
                    ))
                & ((k < 2)
                    || watched_slot_loop_latch(
                        &s.e2,
                        &e.e2,
                        common & 8 != 0,
                        writers & 8 != 0,
                        may_activate & 8 != 0,
                        inits & 8 != 0,
                    ))
                & ((k < 3)
                    || watched_slot_loop_latch(
                        &s.e3,
                        &e.e3,
                        common & 16 != 0,
                        writers & 16 != 0,
                        may_activate & 16 != 0,
                        inits & 16 != 0,
                    ))
                & ((k < 4)
                    || watched_slot_loop_latch(
                        &s.e4,
                        &e.e4,
                        common & 32 != 0,
                        writers & 32 != 0,
                        may_activate & 32 != 0,
                        inits & 32 != 0,
                    ))
        }

        /// The slots the loop's accesses through the pointer tagged `tag` are local to (see
        /// `kani_aliasing_watched_monitor!`): more than `WATCHED_ALL` if the tag is no tag of the
        /// allocation's own tree.
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(
            not(verus_keep_ghost),
            unsafe(export_name = "__VERIFIER_kani_watchedk_loop_root_below")
        )]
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
        /// `kani_aliasing_watched_monitor!`).
        #[cfg_attr(verus_keep_ghost, verus_verify)]
        #[cfg_attr(not(verus_keep_ghost), unsafe(export_name = "__VERIFIER_kani_watchedk_loop_usable"))]
        #[cfg_attr(verus_keep_ghost, verus_spec(r => ensures is_write || r != WATCHED_WRITE_FROZEN,))]
        pub fn watched_loop_usable(s: &WatchedState, e: &WatchedState, tag: u8, is_write: bool) -> u8 {
            let main = if s.tree_count == 0 {
                tag <= WATCHED_LAST_TAG
            } else {
                tag <= WATCHED_LAST_TAG && watched_tree_of(s, tag) == 0
            };
            let in_w = main & (watched_below(tag) & 1 != 0) & e.w.chosen;
            let was = watched_slot_check(&e.w, true, false, is_write);
            let now = watched_slot_check(&s.w, true, false, is_write);
            if in_w & (was == WATCHED_OK) { now } else { WATCHED_OK }
        }
    };
}
