// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Part A for the mask code (`kani_aliasing_watched_monitor_m!`,
//! `../src/aliasing_watched_monitor_m.rs`, Kani's default watched-tag monitor): every transition
//! function computes the function of `watched_kspec.rs` on the view `mview`, which reads bit `j`
//! of every mask as slot `j`'s field. The `verus_spec` attributes and `proof!` blocks of that file
//! refer to the functions here.

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_impl::{
    WatchedSlot, check_fn, step_fn, fill_fn, cand_fn, unprotect_fn, slot_empty_fn,
};
use crate::watched_kspec::*;
use crate::watched_kcompose::*;
use crate::watched_compose::{no_int, no_int_ev, same_dout, code_ub, code_unsup};

include!("../src/aliasing_watched_monitor_m.rs");
kani_aliasing_watched_monitor_m!();

verus! {

// =============================================================================================
// The view
// =============================================================================================

/// Slot `b` (a bit) of the mask state, with its `anc` and `tree`.
pub open spec fn mslot(s: WatchedState, b: u8, anc: u8, tree: u8) -> WatchedSlot {
    WatchedSlot {
        chosen: s.chosen & b != 0,
        anc,
        tree,
        valid: s.valid & b != 0,
        active: s.active & b != 0,
        frozen: s.frozen & b != 0,
        conflicted: s.conflicted & b != 0,
        interior: s.interior & b != 0,
        protected: s.protected & b != 0,
        strong: s.strong & b != 0,
        initialized: s.initialized & b != 0,
        exposed: s.exposed & b != 0,
        maybe_disabled: s.maybe_disabled & b != 0,
        since_write: s.since_write & b != 0,
        after_write: s.after_write & b != 0,
    }
}

/// The mask state as the `k`-slot state: bit `j` of every mask is slot `j`'s field.
pub open spec fn mview(s: WatchedState) -> KState {
    KState {
        tracked_object_id: s.tracked_object_id,
        tracked_offset: s.tracked_offset,
        expose_slots: s.expose_slots,
        w: mslot(s, 1u8, s.anc_w, s.tree_w),
        t: mslot(s, 2u8, s.anc_t, s.tree_t),
        e1: mslot(s, 4u8, s.anc_e1, s.tree_e1),
        e2: mslot(s, 8u8, s.anc_e2, s.tree_e2),
        e3: mslot(s, 16u8, s.anc_e3, s.tree_e3),
        e4: mslot(s, 32u8, s.anc_e4, s.tree_e4),
        cell: s.cell,
        cexposed: s.cexposed,
        any_write: s.any_write,
        root_exposed: s.root_exposed,
        unknown_exposed: s.unknown_exposed,
        exposed_values: s.exposed_values,
        many_exposed: s.many_exposed,
        lost: s.lost,
        tree_count: s.tree_count,
        tree_older: s.tree_older@,
    }
}

/// The bits above the six slots are 0 in `chosen` and `maybe_disabled` (the code tests whole
/// masks against 0 only after masking them with one of these).
pub open spec fn minv(s: WatchedState) -> bool {
    s.chosen < 64 && s.maybe_disabled < 64
}

// =============================================================================================
// Part A: the functions, as spec functions on the masks
// =============================================================================================

pub open spec fn mapply_code(s: WatchedState, local: u8, foreign: u8, is_write: bool) -> u8 {
    let local = local & s.chosen & !s.cell;
    let foreign = foreign & s.chosen & s.valid & !s.cell;
    let invalidated = local & !s.valid & 1 != 0;
    let write_frozen = is_write && (local & s.frozen & 1 != 0);
    let protector = (is_write && (local & s.protected & s.conflicted & 1 != 0)) || (is_write && (
    foreign & !(s.interior & !s.active) & s.protected & s.initialized & 1 != 0)) || (!is_write && (
    foreign & s.protected & s.active & !s.frozen & 1 != 0));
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

/// `watched_apply`.
pub open spec fn mapply_fn(s: WatchedState, local: u8, foreign: u8, is_write: bool) -> (u8,
    WatchedState) {
    let code = mapply_code(s, local, foreign, is_write);
    let ok = code == WATCHED_OK;
    let okm: u8 = if ok { 0xFFu8 } else { 0u8 };
    let wm: u8 = if is_write { 0xFFu8 } else { 0u8 };
    let l = local & s.chosen & !s.cell & okm;
    let f = foreign & s.chosen & s.valid & !s.cell & okm;
    let disabled = wm & f & !(s.interior & !s.active);
    let conflicted = !wm & f & s.protected & !s.active & !s.frozen;
    let frozen = !wm & f & s.active;
    (code, WatchedState {
        valid: s.valid & !disabled,
        active: s.active | (wm & l),
        conflicted: s.conflicted | conflicted,
        frozen: s.frozen | frozen,
        initialized: s.initialized | l,
        maybe_disabled: s.maybe_disabled & !disabled & !l,
        any_write: s.any_write || (is_write && ok),
        ..s
    })
}

/// `watched_new`'s state: every field 0 or false.
pub open spec fn mzero(s: WatchedState) -> bool {
    &&& s.tracked_object_id == 0 && s.tracked_offset == 0 && s.expose_slots == 0
    &&& s.chosen == 0 && s.valid == 0 && s.active == 0 && s.frozen == 0 && s.conflicted == 0
    &&& s.interior == 0 && s.protected == 0 && s.strong == 0 && s.initialized == 0
    &&& s.exposed == 0 && s.maybe_disabled == 0 && s.since_write == 0 && s.after_write == 0
    &&& s.cell == 0 && s.cexposed == 0
    &&& s.anc_w == 0 && s.anc_t == 0 && s.anc_e1 == 0 && s.anc_e2 == 0 && s.anc_e3 == 0
        && s.anc_e4 == 0
    &&& s.tree_w == 0 && s.tree_t == 0 && s.tree_e1 == 0 && s.tree_e2 == 0 && s.tree_e3 == 0
        && s.tree_e4 == 0
    &&& !s.any_write && !s.root_exposed && !s.unknown_exposed && !s.exposed_values
        && !s.many_exposed && !s.lost
    &&& s.tree_count == 0
    &&& forall|i: int| 0 <= i < 14 ==> s.tree_older[i] == 0
}

/// `watched_initialize`'s state.
pub open spec fn minit(s: WatchedState, obj: usize, offset: usize, k: u8) -> bool {
    &&& mzero(WatchedState { tracked_object_id: 0, tracked_offset: 0, expose_slots: 0, ..s })
    &&& s.tracked_object_id == obj && s.tracked_offset == offset
    &&& s.expose_slots == (if k > 4 { 4u8 } else { k })
}

/// `watched_covers`.
pub open spec fn mcovers_fn(s: WatchedState, obj: usize, offset: usize, size: usize) -> bool {
    s.tracked_object_id == obj && s.tracked_offset >= offset && s.tracked_offset - offset < size
}

/// `watched_paths_all`.
pub open spec fn mpaths_all_fn(s: WatchedState, c: u8) -> u8 {
    (if c & 1 != 0 { s.anc_w } else { 63u8 }) & (if c & 2 != 0 { s.anc_t } else { 63u8 }) & (if c
        & 4 != 0 { s.anc_e1 } else { 63u8 }) & (if c & 8 != 0 { s.anc_e2 } else { 63u8 }) & (if c
        & 16 != 0 { s.anc_e3 } else { 63u8 }) & (if c & 32 != 0 { s.anc_e4 } else { 63u8 })
}

/// `watched_paths_any`.
pub open spec fn mpaths_any_fn(s: WatchedState, c: u8) -> u8 {
    (if c & 1 != 0 { s.anc_w } else { 0u8 }) | (if c & 2 != 0 { s.anc_t } else { 0u8 }) | (if c & 4
        != 0 { s.anc_e1 } else { 0u8 }) | (if c & 8 != 0 { s.anc_e2 } else { 0u8 }) | (if c & 16
        != 0 { s.anc_e3 } else { 0u8 }) | (if c & 32 != 0 { s.anc_e4 } else { 0u8 })
}

/// `watched_slot_tree`.
pub open spec fn mslot_tree_fn(s: WatchedState, below: u8) -> u8 {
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

/// `watched_tree_of`.
pub open spec fn mtree_of_fn(s: WatchedState, tag: u8) -> u8 {
    if tag >= 0xC0u8 {
        (tag - 0xC0u8) as u8
    } else if tag & 63 != 0 {
        mslot_tree_fn(s, tag & 63)
    } else {
        0u8
    }
}

/// `watched_loop_root_below`.
pub open spec fn mroot_below_fn(s: WatchedState, tag: u8) -> u8 {
    if tag > 0xCD {
        64u8
    } else if s.tree_count != 0 && mtree_of_fn(s, tag) != 0 {
        64u8
    } else {
        kbelow(tag)
    }
}

/// `watched_tree_slots`.
pub open spec fn mtree_slots_fn(s: WatchedState, i: u8) -> u8 {
    s.chosen & (((s.tree_w == i) as u8) | (((s.tree_t == i) as u8) << 1u8) | (((s.tree_e1 == i)
        as u8) << 2u8) | (((s.tree_e2 == i) as u8) << 3u8) | (((s.tree_e3 == i) as u8) << 4u8) | (((
    s.tree_e4 == i) as u8) << 5u8))
}

/// `watched_wild_slots`.
pub open spec fn mwild_slots_fn(s: WatchedState) -> u8 {
    if s.tree_count == 0 {
        0u8
    } else {
        s.chosen & !mtree_slots_fn(s, 0)
    }
}

/// `watched_holders`.
pub open spec fn mholders_fn(s: WatchedState, b: u8) -> u8 {
    s.chosen & (((s.anc_w & b != 0) as u8) | (((s.anc_t & b != 0) as u8) << 1u8) | (((s.anc_e1 & b
        != 0) as u8) << 2u8) | (((s.anc_e2 & b != 0) as u8) << 3u8) | (((s.anc_e3 & b != 0) as u8)
        << 4u8) | (((s.anc_e4 & b != 0) as u8) << 5u8))
}

/// `watched_candidates`.
pub open spec fn mcands_fn(s: WatchedState, is_write: bool) -> u8 {
    let wm: u8 = if is_write { 0xFFu8 } else { 0u8 };
    s.chosen & ((s.exposed & (s.cell | (s.valid & !(wm & (s.frozen | (s.protected
        & s.conflicted)))))) | s.cexposed)
}

/// The decision of `watched_wildcard` before its access, and the access's masks.
pub struct MWild {
    pub pre: u8,
    pub main_local: u8,
    pub wild_foreign: u8,
}

pub open spec fn mwild_plan(s: WatchedState, is_write: bool, own: u8, older: u8, has_older: bool)
    -> MWild {
    let chosen = s.chosen;
    let before_read = mcands_fn(s, false);
    let before_write = mcands_fn(s, true);
    let cands = (if is_write { before_write } else { before_read }) & !own;
    let main = if s.tree_count == 0 { chosen } else { mtree_slots_fn(s, 0) };
    let main_cands = cands & main;
    let root = s.root_exposed;
    let main_all = mpaths_all_fn(s, main_cands);
    let any = mpaths_any_fn(s, cands);
    let main_local = if root { 0u8 } else { main_all & main & !own };
    let above = if has_older { !older & 63u8 } else { 0u8 };
    let pre = if s.many_exposed {
        WATCHED_UNKNOWN_MANY_EXPOSED
    } else if s.maybe_disabled & s.exposed & !own != 0 {
        WATCHED_UNKNOWN_WILDCARD
    } else if main_cands == 0 && !root {
        WATCHED_NOT_EXPOSED
    } else if has_older && !root && main_cands & older == 0 {
        WATCHED_NOT_EXPOSED
    } else if main_local & above != 0 {
        WATCHED_NOT_EXPOSED
    } else {
        WATCHED_OK
    };
    MWild { pre, main_local, wild_foreign: chosen & !own & !main_local & (!any | above) }
}

/// `watched_wildcard`.
pub open spec fn mwild_fn(s: WatchedState, is_write: bool, own: u8, older: u8, has_older: bool,
    local0: u8, foreign0: u8) -> (u8, WatchedState) {
    let p = mwild_plan(s, is_write, own, older, has_older);
    let go = p.pre == WATCHED_OK;
    let gom: u8 = if go { 0xFFu8 } else { 0u8 };
    let rm: u8 = if is_write { 0u8 } else { 0xFFu8 };
    let keep = s.maybe_disabled & (s.active | s.protected) & local0 & rm;
    let r = mapply_fn(s, (local0 | p.main_local) & gom, (foreign0 | p.wild_foreign) & gom, is_write
        && go);
    let s1 = mkeep_fn(r.1, keep);
    let changed = ((mcands_fn(s1, false) ^ mcands_fn(s, false)) | (mcands_fn(s1, true)
        ^ mcands_fn(s, true))) & !own != 0;
    (if !go {
        p.pre
    } else if r.0 == WATCHED_OK && changed {
        WATCHED_UNKNOWN_WILDCARD
    } else {
        r.0
    }, s1)
}

/// The wildcard-read rule in `watched_wildcard`: `maybe_disabled` set again on `keep`.
pub open spec fn mkeep_fn(s: WatchedState, keep: u8) -> WatchedState {
    WatchedState { maybe_disabled: s.maybe_disabled | keep, ..s }
}

/// `watched_access_hint`.
pub open spec fn maccess_fn(s: WatchedState, tag: u8, is_write: bool, may_wild: bool) -> (u8,
    WatchedState) {
    if s.lost {
        (WATCHED_UNKNOWN, s)
    } else if may_wild && s.exposed_values && tag == WATCHED_EXPOSED_TAG {
        if s.unknown_exposed {
            (WATCHED_UNKNOWN_EXPOSED, s)
        } else {
            mwild_fn(s, is_write, 0, 0, false, 0, 0)
        }
    } else {
        let known = tag <= 0xCD;
        let mask = if known { 63u8 } else { 0u8 };
        let below = if tag < 0xC0u8 { tag & 63u8 } else { 0u8 };
        if s.tree_count == 0 || !known || mtree_of_fn(s, tag) == 0 {
            let r = mapply_fn(s, below, !below & mask, is_write);
            let wrote = known && r.0 == WATCHED_OK && is_write;
            (if known { r.0 } else { WATCHED_UNKNOWN }, WatchedState {
                since_write: r.1.since_write & (if wrote { 0u8 } else { 0xFFu8 }),
                ..r.1
            })
        } else if s.unknown_exposed {
            (WATCHED_UNKNOWN_EXPOSED, s)
        } else {
            let tree = mtree_of_fn(s, tag);
            let own = mtree_slots_fn(s, tree);
            let older = if tree < 14 { s.tree_older[tree as int] } else { 0u8 };
            mwild_fn(s, is_write, own, older, true, below, own & !below)
        }
    }
}

/// `watched_new_tree`.
pub open spec fn mnew_tree_rel(s0: WatchedState, s: WatchedState, grow: bool) -> bool {
    &&& s.tree_count == (if grow { (s0.tree_count + 1) as u8 } else { s0.tree_count })
    &&& s.tree_older@ == (if grow { s0.tree_older@.update(((s0.tree_count + 1) % 14) as int,
        s0.chosen) } else { s0.tree_older@ })
    &&& s == WatchedState { tree_count: s.tree_count, tree_older: s.tree_older, ..s0 }
}

/// The retag's choices, as `watched_new_borrow_hint` computes them.
pub struct MNbPlan {
    pub wild: bool,
    pub other: bool,
    pub unknown: bool,
    pub is_cell: bool,
    pub new_tree: bool,
    pub tree_full: bool,
    pub fresh: bool,
    pub fresh_ref: bool,
    pub grow: bool,
    pub below: u8,
    pub tree: u8,
    pub pick_w: bool,
    pub pick_t: bool,
    pub pick_e1: bool,
    pub pick_e2: bool,
    pub pick_e3: bool,
    pub pick_e4: bool,
    pub picked: u8,
    pub anc: u8,
    pub interior: bool,
}

pub open spec fn mnb_plan(s: WatchedState, parent: u8, in_object: bool, covers: bool,
    in_cell: bool, freeze: bool, is_shared: bool, is_protected: bool, choice: u8, may_wild: bool)
    -> MNbPlan {
    let wild = may_wild && parent == WATCHED_EXPOSED_TAG;
    let other = parent == WATCHED_OTHER_TAG || !in_object;
    let unknown = (parent > 0xCD && !wild) || (wild && !s.exposed_values);
    let cellish = if covers { in_cell } else { !freeze };
    let is_cell = is_shared && cellish;
    let new_tree = s.exposed_values && wild;
    let tree_full = new_tree && s.tree_count >= WATCHED_MAX_TREES;
    let fresh = !other && !unknown && !(is_cell && wild) && !tree_full;
    let fresh_ref = fresh && !is_cell;
    let grow = new_tree && fresh_ref;
    let tc = if grow { (s.tree_count + 1) as u8 } else { s.tree_count };
    let below = if new_tree || parent >= 0xC0u8 { 0u8 } else { parent & 63u8 };
    let tree = if tc == 0 { 0u8 } else if new_tree { tc } else { mtree_of_fn(s, parent) };
    let k = s.expose_slots;
    let free = !s.chosen;
    let pick_w = fresh_ref && choice == WATCHED_W && free & 1 != 0;
    let pick_t = fresh_ref && choice == WATCHED_T && free & 2 != 0 && is_protected;
    let pick_e1 = fresh && choice == WATCHED_E1 && free & 4 != 0 && k >= 1;
    let pick_e2 = fresh && choice == WATCHED_E2 && free & 8 != 0 && k >= 2 && s.chosen & 4 != 0;
    let pick_e3 = fresh && choice == WATCHED_E3 && free & 16 != 0 && k >= 3 && s.chosen & 8 != 0;
    let pick_e4 = fresh && choice == WATCHED_E4 && free & 32 != 0 && k >= 4 && s.chosen & 16 != 0;
    let picked = (pick_w as u8) | ((pick_t as u8) << 1u8) | ((pick_e1 as u8) << 2u8) | ((pick_e2
        as u8) << 3u8) | ((pick_e3 as u8) << 4u8) | ((pick_e4 as u8) << 5u8);
    MNbPlan {
        wild,
        other,
        unknown,
        is_cell,
        new_tree,
        tree_full,
        fresh,
        fresh_ref,
        grow,
        below,
        tree,
        pick_w,
        pick_t,
        pick_e1,
        pick_e2,
        pick_e3,
        pick_e4,
        picked,
        anc: below | picked,
        interior: !is_shared && cellish && !is_protected,
    }
}

/// `watched_new_borrow_hint`'s state and result, in parts.
pub open spec fn mnb_counts(s0: WatchedState, s: WatchedState, p: MNbPlan) -> bool {
    &&& s.tree_count == (if p.grow { (s0.tree_count + 1) as u8 } else { s0.tree_count })
    &&& s.tree_older@ == (if p.grow { s0.tree_older@.update(((s0.tree_count + 1) % 14) as int,
        s0.chosen) } else { s0.tree_older@ })
}

pub open spec fn mnb_masks1(s0: WatchedState, s: WatchedState, p: MNbPlan, is_shared: bool)
    -> bool {
    let keep = !p.picked;
    let shared_m: u8 = if is_shared && !p.is_cell { 0xFFu8 } else { 0u8 };
    let interior_m: u8 = if p.interior { 0xFFu8 } else { 0u8 };
    &&& s.chosen == s0.chosen | p.picked
    &&& s.valid == s0.valid | p.picked
    &&& s.active == s0.active & keep
    &&& s.frozen == (p.picked & shared_m) | (keep & s0.frozen)
    &&& s.conflicted == s0.conflicted & keep
    &&& s.interior == (p.picked & interior_m) | (keep & s0.interior)
}

pub open spec fn mnb_masks2(s0: WatchedState, s: WatchedState, p: MNbPlan, covers: bool,
    is_protected: bool, is_strong: bool) -> bool {
    let keep = !p.picked;
    let cell_m: u8 = if p.is_cell { 0xFFu8 } else { 0u8 };
    let protected_m: u8 = if is_protected && !p.is_cell { 0xFFu8 } else { 0u8 };
    let strong_m: u8 = if is_protected && is_strong && !p.is_cell { 0xFFu8 } else { 0u8 };
    let covers_m: u8 = if covers && !p.is_cell { 0xFFu8 } else { 0u8 };
    let after_m: u8 = if s0.any_write { 0xFFu8 } else { 0u8 };
    &&& s.protected == (p.picked & protected_m) | (keep & s0.protected)
    &&& s.strong == (p.picked & strong_m) | (keep & s0.strong)
    &&& s.initialized == (p.picked & covers_m) | (keep & s0.initialized)
    &&& s.exposed == s0.exposed & keep
    &&& s.cell == (p.picked & cell_m) | (keep & s0.cell)
    &&& s.cexposed == s0.cexposed & keep
    &&& s.maybe_disabled == s0.maybe_disabled & keep
    &&& s.since_write == s0.since_write | p.picked
    &&& s.after_write == (p.picked & after_m) | (keep & s0.after_write)
}

pub open spec fn mnb_slots(s0: WatchedState, s: WatchedState, p: MNbPlan) -> bool {
    &&& s.anc_w == (if p.pick_w { p.anc } else { s0.anc_w })
    &&& s.tree_w == (if p.pick_w { p.tree } else { s0.tree_w })
    &&& s.anc_t == (if p.pick_t { p.anc } else { s0.anc_t })
    &&& s.tree_t == (if p.pick_t { p.tree } else { s0.tree_t })
    &&& s.anc_e1 == (if p.pick_e1 { p.anc } else { s0.anc_e1 })
    &&& s.tree_e1 == (if p.pick_e1 { p.tree } else { s0.tree_e1 })
    &&& s.anc_e2 == (if p.pick_e2 { p.anc } else { s0.anc_e2 })
    &&& s.tree_e2 == (if p.pick_e2 { p.tree } else { s0.tree_e2 })
    &&& s.anc_e3 == (if p.pick_e3 { p.anc } else { s0.anc_e3 })
    &&& s.tree_e3 == (if p.pick_e3 { p.tree } else { s0.tree_e3 })
    &&& s.anc_e4 == (if p.pick_e4 { p.anc } else { s0.anc_e4 })
    &&& s.tree_e4 == (if p.pick_e4 { p.tree } else { s0.tree_e4 })
}

pub open spec fn mnb_rest(s0: WatchedState, s: WatchedState) -> bool {
    &&& s.tracked_object_id == s0.tracked_object_id && s.tracked_offset == s0.tracked_offset
    &&& s.expose_slots == s0.expose_slots && s.any_write == s0.any_write
    &&& s.root_exposed == s0.root_exposed && s.unknown_exposed == s0.unknown_exposed
    &&& s.exposed_values == s0.exposed_values && s.many_exposed == s0.many_exposed
}

/// The `lost` flag: a protected reference that would start a wildcard tree past the last one
/// gets the unknown tag, and nothing after it is decided.
pub open spec fn mnb_lost(s0: WatchedState, s: WatchedState, p: MNbPlan, is_protected: bool)
    -> bool {
    s.lost == (s0.lost || (p.tree_full && is_protected && !p.is_cell))
}

pub open spec fn mnb_tag(s0: WatchedState, parent: u8, p: MNbPlan) -> u8 {
    if p.other {
        WATCHED_OTHER_TAG
    } else if p.unknown || (p.is_cell && p.wild) || p.tree_full {
        WATCHED_UNKNOWN_TAG
    } else if p.picked != 0 {
        WATCHED_OWN_TAG | p.anc
    } else if p.is_cell {
        kcell_tag(parent)
    } else if p.below != 0 {
        p.below
    } else {
        (WATCHED_TREE_TAG + (p.tree % 14)) as u8
    }
}

/// `watched_new_borrow_hint`'s state and result.
pub open spec fn mnb_rel(s0: WatchedState, s: WatchedState, parent: u8, in_object: bool,
    covers: bool, in_cell: bool, freeze: bool, is_shared: bool, is_protected: bool,
    is_strong: bool, choice: u8, may_wild: bool, r: u8) -> bool {
    let p = mnb_plan(s0, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
        choice, may_wild);
    &&& mnb_counts(s0, s, p)
    &&& mnb_masks1(s0, s, p, is_shared)
    &&& mnb_masks2(s0, s, p, covers, is_protected, is_strong)
    &&& mnb_slots(s0, s, p)
    &&& mnb_rest(s0, s)
    &&& mnb_lost(s0, s, p, is_protected)
    &&& r == mnb_tag(s0, parent, p)
}

/// `watched_dealloc_hint`.
pub open spec fn mdealloc_fn(s: WatchedState, tag: u8, may_wild: bool) -> (u8, WatchedState) {
    let r = maccess_fn(s, tag, true, may_wild);
    if r.0 != WATCHED_OK {
        r
    } else if r.1.protected & r.1.strong & r.1.initialized & 1 != 0 {
        (WATCHED_PROTECTED_DEALLOC, r.1)
    } else {
        (WATCHED_OK, r.1)
    }
}

/// `watched_slot_of`.
pub open spec fn mslot_of_fn(s: WatchedState, below: u8) -> u8 {
    s.chosen & (((s.anc_w == below) as u8) | (((s.anc_t == below) as u8) << 1u8) | (((s.anc_e1
        == below) as u8) << 2u8) | (((s.anc_e2 == below) as u8) << 3u8) | (((s.anc_e3 == below)
        as u8) << 4u8) | (((s.anc_e4 == below) as u8) << 5u8))
}

/// `watched_expose`.
pub open spec fn mexpose_fn(s: WatchedState, tag: u8, trk: bool) -> (bool, WatchedState) {
    if tag == WATCHED_EXPOSED_TAG || tag == WATCHED_OTHER_TAG {
        (true, s)
    } else if tag > 0xCD {
        (true, if trk { WatchedState { unknown_exposed: true, ..s } } else { s })
    } else if tag == WATCHED_ROOT_TAG {
        (true, if trk { WatchedState { root_exposed: true, ..s } } else { s })
    } else if tag >= WATCHED_OWN_TAG && tag < WATCHED_CELL_TAG {
        let which = mslot_of_fn(s, tag & 63u8);
        (true, WatchedState {
            exposed: s.exposed | which,
            unknown_exposed: s.unknown_exposed || (trk && which == 0u8),
            ..s
        })
    } else if tag >> 6u8 == WATCHED_CELL_TAG >> 6u8 && (s.tree_count == 0 || mslot_of_fn(s, tag
        & 63u8) & !s.tree_older[(s.tree_count % 14) as int] != 0) {
        let below = tag & 63u8;
        if below == 0 {
            (true, if trk { WatchedState { root_exposed: true, ..s } } else { s })
        } else {
            let which = mslot_of_fn(s, below);
            (true, WatchedState {
                cexposed: s.cexposed | which,
                unknown_exposed: s.unknown_exposed || (trk && which == 0u8),
                ..s
            })
        }
    } else if !trk {
        (true, s)
    } else {
        let k = s.expose_slots;
        let held = s.chosen & s.exposed;
        let full = (k < 1 || held & 4 != 0) && (k < 2 || held & 8 != 0) && (k < 3 || held & 16
            != 0) && (k < 4 || held & 32 != 0);
        (full, if full { WatchedState { many_exposed: true, ..s } } else { s })
    }
}

/// `watched_skipped`.
pub open spec fn mskipped_fn(s: WatchedState, mine: u8) -> u8 {
    let w = s.tree_w != 0 && s.tree_older[(s.tree_w % 14) as int] & mine != 0;
    let t = s.tree_t != 0 && s.tree_older[(s.tree_t % 14) as int] & mine != 0;
    let e1 = s.tree_e1 != 0 && s.tree_older[(s.tree_e1 % 14) as int] & mine != 0;
    let e2 = s.tree_e2 != 0 && s.tree_older[(s.tree_e2 % 14) as int] & mine != 0;
    let e3 = s.tree_e3 != 0 && s.tree_older[(s.tree_e3 % 14) as int] & mine != 0;
    let e4 = s.tree_e4 != 0 && s.tree_older[(s.tree_e4 % 14) as int] & mine != 0;
    s.chosen & ((w as u8) | ((t as u8) << 1u8) | ((e1 as u8) << 2u8) | ((e2 as u8) << 3u8) | ((e3
        as u8) << 4u8) | ((e4 as u8) << 5u8))
}

/// The parts of `watched_end_protector`'s computation.
pub struct MEnd {
    pub known: bool,
    pub below: u8,
    pub kind: u8,
    pub ends: u8,
    pub is_w: bool,
    pub is_t: bool,
    pub skipped: bool,
    pub wild_slots: u8,
}

pub open spec fn mend_plan(s: WatchedState, tag: u8) -> MEnd {
    let known = tag <= 0xCD;
    let below = if tag < WATCHED_TREE_TAG { tag & WATCHED_ALL_SLOTS } else { 0u8 };
    let kind = if known { tag >> 6u8 } else { 0u8 };
    let is_own = below != 0 && kind == 1;
    let ends = if is_own { mslot_of_fn(s, below) } else { 0u8 };
    MEnd {
        known,
        below,
        kind,
        ends,
        is_w: ends & 1 != 0,
        is_t: ends & 2 != 0,
        skipped: (below != 0 && kind == 0) || (known && kind == 3) || (ends & !3u8 & !s.cell != 0),
        wild_slots: mwild_slots_fn(s),
    }
}

/// The state after the skipped-end bookkeeping.
pub open spec fn mend_skip(s: WatchedState, tag: u8) -> WatchedState {
    let p = mend_plan(s, tag);
    let skipped_m: u8 = if p.skipped { 0xFFu8 } else { 0u8 };
    let changeable = s.chosen & s.valid & !(s.interior & !s.active) & !s.cell;
    WatchedState {
        maybe_disabled: s.maybe_disabled | (skipped_m & changeable & s.since_write & s.after_write
            & !s.initialized & !p.below) | (skipped_m & changeable & p.wild_slots),
        ..s
    }
}

/// The protector end access.
pub struct MEndAcc {
    pub applies: bool,
    pub is_write: bool,
    pub anc: u8,
    pub in_wild_tree: bool,
    pub many: bool,
    pub descendants: u8,
    pub skip: u8,
    pub go: bool,
    pub local: u8,
    pub foreign: u8,
}

pub open spec fn mend_acc(s: WatchedState, s1: WatchedState, tag: u8) -> MEndAcc {
    let p = mend_plan(s, tag);
    let bit = p.ends & 3u8;
    let applies = (p.is_w && (s1.protected & s1.initialized & s1.valid & 1 != 0)) || (p.is_t && (
    s1.protected & s1.initialized & s1.valid & 2 != 0));
    let is_write = (p.is_w && (s1.active & !s1.frozen & 1 != 0)) || (p.is_t && (s1.active
        & !s1.frozen & 2 != 0));
    let anc = if p.is_w { s1.anc_w } else if p.is_t { s1.anc_t } else { 0u8 };
    let chosen = s1.chosen;
    let in_wild_tree = applies && (bit & p.wild_slots != 0);
    let many = applies && !in_wild_tree && s1.many_exposed && (p.wild_slots != 0);
    let descendants = mholders_fn(s1, bit) & !bit;
    let mine = (descendants | bit) & (s1.exposed | s1.cexposed);
    let skip = if (p.wild_slots != 0) && (mine != 0) { mskipped_fn(s1, mine) } else { 0u8 };
    let go = applies && !in_wild_tree && !many;
    MEndAcc {
        applies,
        is_write,
        anc,
        in_wild_tree,
        many,
        descendants,
        skip,
        go,
        local: if go { anc } else { 0u8 },
        foreign: if go { chosen & !anc & !descendants & !skip } else { 0u8 },
    }
}

/// `watched_end_protector`.
pub open spec fn mend_fn(s: WatchedState, tag: u8) -> (u8, WatchedState) {
    if s.lost {
        (WATCHED_UNKNOWN, s)
    } else {
        let p = mend_plan(s, tag);
        let s1 = mend_skip(s, tag);
        let a = mend_acc(s, s1, tag);
        let r = mapply_fn(s1, a.local, a.foreign, a.go && a.is_write);
        let keep = !p.ends;
        let orphan = p.below != 0 && p.kind == 1 && p.ends == 0;
        (if orphan {
            WATCHED_UNKNOWN
        } else if a.in_wild_tree {
            WATCHED_UNKNOWN_WILDCARD
        } else if a.many {
            WATCHED_UNKNOWN_MANY_EXPOSED
        } else {
            r.0
        }, WatchedState {
            protected: r.1.protected & keep,
            strong: r.1.strong & keep,
            conflicted: r.1.conflicted & keep,
            ..r.1
        })
    }
}

/// `watched_loop_head`.
pub open spec fn mhead_fn(e: WatchedState, common: u8, writers: u8, may_activate: u8, inits: u8,
    v_valid: u8, v_active: u8, v_frozen: u8, v_conflicted: u8, v_initialized: u8,
    v_unknown_exposed: bool) -> (bool, WatchedState) {
    let keep = e.chosen;
    let rim = e.interior & !e.active & !e.frozen & !may_activate;
    let valid = keep & e.valid & (v_valid | writers | common | rim);
    let active = keep & (e.active | (v_active & may_activate));
    let frozen = keep & (e.frozen | (v_frozen & !common));
    let conflicted = keep & (e.conflicted | (v_conflicted & e.protected & !common));
    let initialized = keep & (e.initialized | (v_initialized & (inits | !e.protected)));
    ((frozen & !e.frozen & !active) | (frozen & e.interior & !active) | (conflicted & (active
        | frozen)) | (active & !initialized) == 0, WatchedState {
        valid,
        active,
        frozen,
        conflicted,
        initialized,
        unknown_exposed: e.unknown_exposed || v_unknown_exposed,
        ..e
    })
}

/// `watched_loop_latch`.
pub open spec fn mlatch_fn(s: WatchedState, e: WatchedState, common: u8, writers: u8,
    may_activate: u8, inits: u8) -> bool {
    let x_active = s.valid & !s.frozen & s.active;
    let x_same_reserved = s.valid & !s.frozen & !s.active & !(s.conflicted ^ e.conflicted) & !(
    s.interior ^ e.interior);
    let keep = (!e.valid & !s.valid) | (e.valid & e.frozen & s.valid & s.frozen) | (e.valid
        & !e.frozen & e.active & x_active) | (e.valid & !e.frozen & !e.active & (x_same_reserved
        | (!e.conflicted & x_active)));
    let rim = e.interior & !e.active & !e.frozen & !may_activate;
    let lost = (writers | rim) & e.valid & !s.valid;
    let activated = !may_activate & e.valid & !e.frozen & !e.active & s.valid & (s.frozen
        | s.active);
    let inited = !inits & e.protected & !e.initialized & s.initialized;
    (e.chosen & ((common & !keep) | lost | activated | inited) == 0) && (e.lost || !s.lost)
}

/// `watched_loop_usable`.
pub open spec fn musable_fn(s: WatchedState, e: WatchedState, tag: u8, is_write: bool) -> u8 {
    let main = if s.tree_count == 0 {
        tag <= 0xCD
    } else {
        tag <= 0xCD && mtree_of_fn(s, tag) == 0
    };
    let in_w = main && (kbelow(tag) & 1 != 0) && (e.chosen & 1 != 0);
    let was_ok = (e.valid & 1 != 0) && !(is_write && (e.frozen & 1 != 0)) && !(is_write && (
    e.protected & e.conflicted & 1 != 0));
    let now = if s.valid & 1 == 0 {
        WATCHED_INVALIDATED
    } else if is_write && (s.frozen & 1 != 0) {
        WATCHED_WRITE_FROZEN
    } else if is_write && (s.protected & s.conflicted & 1 != 0) {
        WATCHED_PROTECTOR
    } else {
        WATCHED_OK
    };
    if in_w && was_ok {
        now
    } else {
        WATCHED_OK
    }
}

// =============================================================================================
// The masks are the slots
// =============================================================================================

/// The fields `watched_apply` changes, bit `b`.
pub proof fn lemma_apply_bits(chosen: u8, valid: u8, active: u8, frozen: u8, conflicted: u8,
    interior: u8, protected: u8, initialized: u8, md: u8, local: u8, foreign: u8, okm: u8, wm: u8,
    b: u8)
    requires
        is_bit(b),
        okm == 0 || okm == 0xFF,
        wm == 0 || wm == 0xFF,
    ensures
        ({
            let l = local & chosen & okm;
            let f = foreign & chosen & valid & okm;
            let disabled = wm & f & !(interior & !active);
            let cf = !wm & f & protected & !active & !frozen;
            let fz = !wm & f & active;
            let lb = chosen & b != 0 && local & b != 0 && okm != 0;
            let fb = chosen & b != 0 && foreign & b != 0 && okm != 0;
            let x_valid = valid & b != 0;
            let x_active = active & b != 0;
            let x_frozen = frozen & b != 0;
            let x_interior = interior & b != 0;
            let x_protected = protected & b != 0;
            let wr = wm != 0;
            let fv = fb && x_valid;
            let dis = wr && fv && !(x_interior && !x_active);
            &&& ((valid & !disabled) & b != 0) == (x_valid && !dis)
            &&& ((active | (wm & l)) & b != 0) == (x_active || (wr && lb))
            &&& ((conflicted | cf) & b != 0) == ((conflicted & b != 0) || (!wr && fv && x_protected
                && !x_active && !x_frozen))
            &&& ((frozen | fz) & b != 0) == (x_frozen || (!wr && fv && x_active))
            &&& ((initialized | l) & b != 0) == ((initialized & b != 0) || lb)
            &&& ((md & !disabled & !l) & b != 0) == ((md & b != 0) && !dis && !lb)
        }),
{
    assert({
        let l = local & chosen & okm;
        let f = foreign & chosen & valid & okm;
        let disabled = wm & f & !(interior & !active);
        let cf = !wm & f & protected & !active & !frozen;
        let fz = !wm & f & active;
        let lb = chosen & b != 0 && local & b != 0 && okm != 0;
        let fb = chosen & b != 0 && foreign & b != 0 && okm != 0;
        let x_valid = valid & b != 0;
        let x_active = active & b != 0;
        let x_frozen = frozen & b != 0;
        let x_interior = interior & b != 0;
        let x_protected = protected & b != 0;
        let wr = wm != 0;
        let fv = fb && x_valid;
        let dis = wr && fv && !(x_interior && !x_active);
        &&& ((valid & !disabled) & b != 0) == (x_valid && !dis)
        &&& ((active | (wm & l)) & b != 0) == (x_active || (wr && lb))
        &&& ((conflicted | cf) & b != 0) == ((conflicted & b != 0) || (!wr && fv && x_protected
            && !x_active && !x_frozen))
        &&& ((frozen | fz) & b != 0) == (x_frozen || (!wr && fv && x_active))
        &&& ((initialized | l) & b != 0) == ((initialized & b != 0) || lb)
        &&& ((md & !disabled & !l) & b != 0) == ((md & b != 0) && !dis && !lb)
    }) by (bit_vector)
        requires
            b == 1 || b == 2 || b == 4 || b == 8 || b == 16 || b == 32,
            okm == 0 || okm == 0xFF,
            wm == 0 || wm == 0xFF,
    ;
}

/// `W`'s check on the masks is `check_fn` on bit 0.
pub proof fn lemma_apply_code_bits(chosen: u8, valid: u8, active: u8, frozen: u8, conflicted: u8,
    interior: u8, protected: u8, initialized: u8, local: u8, foreign: u8)
    ensures
        ({
            let l = local & chosen;
            let f = foreign & chosen & valid;
            &&& (l & !valid & 1 != 0) == (chosen & 1 != 0 && local & 1 != 0 && !(valid & 1 != 0))
            &&& (l & frozen & 1 != 0) == (chosen & 1 != 0 && local & 1 != 0 && frozen & 1 != 0)
            &&& (l & protected & conflicted & 1 != 0) == (chosen & 1 != 0 && local & 1 != 0
                && protected & 1 != 0 && conflicted & 1 != 0)
            &&& (f & !(interior & !active) & protected & initialized & 1 != 0) == (chosen & 1 != 0
                && foreign & 1 != 0 && valid & 1 != 0 && !(interior & 1 != 0 && !(active & 1
                != 0)) && protected & 1 != 0 && initialized & 1 != 0)
            &&& (f & protected & active & !frozen & 1 != 0) == (chosen & 1 != 0 && foreign & 1 != 0
                && valid & 1 != 0 && protected & 1 != 0 && active & 1 != 0 && !(frozen & 1 != 0))
        }),
{
    assert({
        let l = local & chosen;
        let f = foreign & chosen & valid;
        &&& (l & !valid & 1 != 0) == (chosen & 1 != 0 && local & 1 != 0 && !(valid & 1 != 0))
        &&& (l & frozen & 1 != 0) == (chosen & 1 != 0 && local & 1 != 0 && frozen & 1 != 0)
        &&& (l & protected & conflicted & 1 != 0) == (chosen & 1 != 0 && local & 1 != 0
            && protected & 1 != 0 && conflicted & 1 != 0)
        &&& (f & !(interior & !active) & protected & initialized & 1 != 0) == (chosen & 1 != 0
            && foreign & 1 != 0 && valid & 1 != 0 && !(interior & 1 != 0 && !(active & 1 != 0))
            && protected & 1 != 0 && initialized & 1 != 0)
        &&& (f & protected & active & !frozen & 1 != 0) == (chosen & 1 != 0 && foreign & 1 != 0
            && valid & 1 != 0 && protected & 1 != 0 && active & 1 != 0 && !(frozen & 1 != 0))
    }) by (bit_vector);
}

/// One slot of `watched_apply`'s state is `step_fn` of that slot.
pub proof fn lemma_apply_slot(s: WatchedState, local: u8, foreign: u8, is_write: bool, b: u8,
    anc: u8, tree: u8, code: u8, s2: WatchedState)
    requires
        is_bit(b),
        (code, s2) == mapply_fn(s, local, foreign, is_write),
    ensures
        ({
            let x = mslot(s, b, anc, tree);
            let ok = code == WATCHED_OK;
            mslot(s2, b, anc, tree) == step_fn(x, x.chosen && (local & !s.cell) & b != 0 && ok,
                x.chosen && (foreign & !s.cell) & b != 0 && ok, is_write)
        }),
{
    let ok = code == WATCHED_OK;
    let okm: u8 = if ok { 0xFFu8 } else { 0u8 };
    let wm: u8 = if is_write { 0xFFu8 } else { 0u8 };
    let lc = local & !s.cell;
    let fc = foreign & !s.cell;
    let (ch, va, ce) = (s.chosen, s.valid, s.cell);
    assert(local & ch & !ce & okm == lc & ch & okm && foreign & ch & va & !ce & okm == fc & ch & va
        & okm) by (bit_vector)
        requires
            lc == local & !ce,
            fc == foreign & !ce,
    ;
    lemma_apply_bits(s.chosen, s.valid, s.active, s.frozen, s.conflicted, s.interior, s.protected,
        s.initialized, s.maybe_disabled, lc, fc, okm, wm, b);
}

/// `W`'s check on the masks.
pub proof fn lemma_mapply_code(s: WatchedState, local: u8, foreign: u8, is_write: bool)
    ensures
        mapply_code(s, local, foreign, is_write) == check_fn(mview(s).w, mview(s).w.chosen && (local
            & !s.cell) & 1 != 0, mview(s).w.chosen && (foreign & !s.cell) & 1 != 0, is_write),
{
    let lc = local & !s.cell;
    let fc = foreign & !s.cell;
    let (ch, va, ce) = (s.chosen, s.valid, s.cell);
    assert(local & ch & !ce == lc & ch && foreign & ch & va & !ce == fc & ch & va) by (bit_vector)
        requires
            lc == local & !ce,
            fc == foreign & !ce,
    ;
    lemma_apply_code_bits(s.chosen, s.valid, s.active, s.frozen, s.conflicted, s.interior,
        s.protected, s.initialized, lc, fc);
}

/// The other fields of `watched_apply`'s state.
pub proof fn lemma_apply_rest(s: WatchedState, local: u8, foreign: u8, is_write: bool, code: u8,
    s2: WatchedState)
    requires
        (code, s2) == mapply_fn(s, local, foreign, is_write),
    ensures
        code == mapply_code(s, local, foreign, is_write),
        s2.any_write == (s.any_write || (is_write && code == WATCHED_OK)),
        s2.tracked_object_id == s.tracked_object_id && s2.tracked_offset == s.tracked_offset,
        s2.expose_slots == s.expose_slots && s2.root_exposed == s.root_exposed,
        s2.unknown_exposed == s.unknown_exposed && s2.exposed_values == s.exposed_values,
        s2.many_exposed == s.many_exposed && s2.tree_count == s.tree_count,
        s2.tree_older == s.tree_older && s2.lost == s.lost,
        s2.anc_w == s.anc_w && s2.anc_t == s.anc_t && s2.anc_e1 == s.anc_e1,
        s2.anc_e2 == s.anc_e2 && s2.anc_e3 == s.anc_e3 && s2.anc_e4 == s.anc_e4,
        s2.tree_w == s.tree_w && s2.tree_t == s.tree_t && s2.tree_e1 == s.tree_e1,
        s2.tree_e2 == s.tree_e2 && s2.tree_e3 == s.tree_e3 && s2.tree_e4 == s.tree_e4,
        s2.cell == s.cell && s2.cexposed == s.cexposed,
{
}

/// `kapply`, slot by slot.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_kapply_parts(s: KState, local: u8, foreign: u8, is_write: bool, code: u8,
    s2: KState)
    requires
        (code, s2) == kapply(s, local, foreign, is_write),
    ensures
        ({
            let local = local & !s.cell;
            let foreign = foreign & !s.cell;
            &&& code == check_fn(s.w, s.w.chosen && local & 1 != 0, s.w.chosen && foreign & 1 != 0,
                is_write)
            &&& s2.w == step_fn(s.w, s.w.chosen && local & 1 != 0 && code == WATCHED_OK, s.w.chosen
                && foreign & 1 != 0 && code == WATCHED_OK, is_write)
            &&& s2.t == step_fn(s.t, s.t.chosen && local & 2 != 0 && code == WATCHED_OK, s.t.chosen
                && foreign & 2 != 0 && code == WATCHED_OK, is_write)
            &&& s2.e1 == step_fn(s.e1, s.e1.chosen && local & 4 != 0 && code == WATCHED_OK,
                s.e1.chosen && foreign & 4 != 0 && code == WATCHED_OK, is_write)
            &&& s2.e2 == step_fn(s.e2, s.e2.chosen && local & 8 != 0 && code == WATCHED_OK,
                s.e2.chosen && foreign & 8 != 0 && code == WATCHED_OK, is_write)
            &&& s2.e3 == step_fn(s.e3, s.e3.chosen && local & 16 != 0 && code == WATCHED_OK,
                s.e3.chosen && foreign & 16 != 0 && code == WATCHED_OK, is_write)
            &&& s2.e4 == step_fn(s.e4, s.e4.chosen && local & 32 != 0 && code == WATCHED_OK,
                s.e4.chosen && foreign & 32 != 0 && code == WATCHED_OK, is_write)
        }),
        s2 == (KState { w: s2.w, t: s2.t, e1: s2.e1, e2: s2.e2, e3: s2.e3, e4: s2.e4, any_write:
            s.any_write || (is_write && code == WATCHED_OK), ..s }),
{
}

/// `watched_apply` on the masks is `kapply` on the view.
#[verifier::spinoff_prover]
pub proof fn lemma_mapply(s: WatchedState, local: u8, foreign: u8, is_write: bool)
    ensures
        mapply_fn(s, local, foreign, is_write).0 == kapply(mview(s), local, foreign, is_write).0,
        mview(mapply_fn(s, local, foreign, is_write).1) == kapply(mview(s), local, foreign,
            is_write).1,
{
    hide(mapply_fn);
    hide(kapply);
    hide(mapply_code);
    hide(check_fn);
    hide(step_fn);
    hide(mslot);
    let (code, s2) = mapply_fn(s, local, foreign, is_write);
    let (kc, k2) = kapply(mview(s), local, foreign, is_write);
    lemma_apply_rest(s, local, foreign, is_write, code, s2);
    lemma_kapply_parts(mview(s), local, foreign, is_write, kc, k2);
    lemma_mapply_code(s, local, foreign, is_write);
    assert(code == kc);
    lemma_apply_slot(s, local, foreign, is_write, 1, s.anc_w, s.tree_w, code, s2);
    lemma_apply_slot(s, local, foreign, is_write, 2, s.anc_t, s.tree_t, code, s2);
    lemma_apply_slot(s, local, foreign, is_write, 4, s.anc_e1, s.tree_e1, code, s2);
    lemma_apply_slot(s, local, foreign, is_write, 8, s.anc_e2, s.tree_e2, code, s2);
    lemma_apply_slot(s, local, foreign, is_write, 16, s.anc_e3, s.tree_e3, code, s2);
    lemma_apply_slot(s, local, foreign, is_write, 32, s.anc_e4, s.tree_e4, code, s2);
    assert(mview(s2) == k2);
}

// =============================================================================================
// The helpers on the view
// =============================================================================================

/// A mask below 64 is the `m6` of its bits.
pub proof fn lemma_m6_bits(x: u8)
    requires
        x < 64,
    ensures
        x == m6(x & 1 != 0, x & 2 != 0, x & 4 != 0, x & 8 != 0, x & 16 != 0, x & 32 != 0),
{
    assert(x == (if x & 1 != 0 { 1u8 } else { 0u8 }) | (if x & 2 != 0 { 2u8 } else { 0u8 }) | (if x
        & 4 != 0 { 4u8 } else { 0u8 }) | (if x & 8 != 0 { 8u8 } else { 0u8 }) | (if x & 16 != 0 {
        16u8
    } else {
        0u8
    }) | (if x & 32 != 0 { 32u8 } else { 0u8 })) by (bit_vector)
        requires
            x < 64,
    ;
}

/// The casts of the mask code's helpers, under `c`, compute `m6`.
pub proof fn lemma_m6_casts(c: u8, a: bool, b: bool, d: bool, e: bool, f: bool, g: bool)
    ensures
        c & ((a as u8) | ((b as u8) << 1u8) | ((d as u8) << 2u8) | ((e as u8) << 3u8) | ((f as u8)
            << 4u8) | ((g as u8) << 5u8)) == m6(c & 1 != 0 && a, c & 2 != 0 && b, c & 4 != 0 && d, c
            & 8 != 0 && e, c & 16 != 0 && f, c & 32 != 0 && g),
{
    let a1 = a as u8;
    let b1 = b as u8;
    let d1 = d as u8;
    let e1 = e as u8;
    let f1 = f as u8;
    let g1 = g as u8;
    assert(c & (a1 | (b1 << 1u8) | (d1 << 2u8) | (e1 << 3u8) | (f1 << 4u8) | (g1 << 5u8)) == (if c
        & 1 != 0 && a1 == 1 { 1u8 } else { 0u8 }) | (if c & 2 != 0 && b1 == 1 { 2u8 } else { 0u8 })
        | (if c & 4 != 0 && d1 == 1 { 4u8 } else { 0u8 }) | (if c & 8 != 0 && e1 == 1 { 8u8 } else {
        0u8
    }) | (if c & 16 != 0 && f1 == 1 { 16u8 } else { 0u8 }) | (if c & 32 != 0 && g1 == 1 {
        32u8
    } else {
        0u8
    })) by (bit_vector)
        requires
            a1 == 0 || a1 == 1,
            b1 == 0 || b1 == 1,
            d1 == 0 || d1 == 1,
            e1 == 0 || e1 == 1,
            f1 == 0 || f1 == 1,
            g1 == 0 || g1 == 1,
    ;
}

/// The masks of the view.
pub proof fn lemma_mview_masks(s: WatchedState)
    requires
        minv(s),
    ensures
        kchosen(mview(s)) == s.chosen,
        kmaybe_disabled(mview(s)) == s.maybe_disabled,
        kexposed(mview(s)) == s.exposed & 63,
{
    lemma_m6_bits(s.chosen);
    lemma_m6_bits(s.maybe_disabled);
    let x = s.exposed;
    assert(x & 63 < 64) by (bit_vector);
    lemma_m6_bits(x & 63);
    assert((x & 63) & 1 == x & 1 && (x & 63) & 2 == x & 2 && (x & 63) & 4 == x & 4 && (x & 63) & 8
        == x & 8 && (x & 63) & 16 == x & 16 && (x & 63) & 32 == x & 32) by (bit_vector);
}

pub proof fn lemma_mtree_slots(s: WatchedState, i: u8)
    ensures
        mtree_slots_fn(s, i) == ktree_slots(mview(s), i),
{
    lemma_m6_casts(s.chosen, s.tree_w == i, s.tree_t == i, s.tree_e1 == i, s.tree_e2 == i,
        s.tree_e3 == i, s.tree_e4 == i);
}

pub proof fn lemma_mwild_slots(s: WatchedState)
    requires
        minv(s),
    ensures
        mwild_slots_fn(s) == kwild_slots(mview(s)),
{
    lemma_mtree_slots(s, 0);
    lemma_mview_masks(s);
}

pub proof fn lemma_mholders(s: WatchedState, b: u8)
    ensures
        mholders_fn(s, b) == kholders(mview(s), b),
{
    lemma_m6_casts(s.chosen, s.anc_w & b != 0, s.anc_t & b != 0, s.anc_e1 & b != 0, s.anc_e2 & b
        != 0, s.anc_e3 & b != 0, s.anc_e4 & b != 0);
}

pub proof fn lemma_mslot_of(s: WatchedState, below: u8)
    ensures
        mslot_of_fn(s, below) == kslot_of(mview(s), below),
{
    lemma_m6_casts(s.chosen, s.anc_w == below, s.anc_t == below, s.anc_e1 == below, s.anc_e2
        == below, s.anc_e3 == below, s.anc_e4 == below);
}

pub proof fn lemma_mskipped(s: WatchedState, mine: u8)
    ensures
        mskipped_fn(s, mine) == kskipped(mview(s), mine),
{
    let o = s.tree_older;
    lemma_m6_casts(s.chosen, s.tree_w != 0 && o[(s.tree_w % 14) as int] & mine != 0, s.tree_t != 0
        && o[(s.tree_t % 14) as int] & mine != 0, s.tree_e1 != 0 && o[(s.tree_e1 % 14) as int]
        & mine != 0, s.tree_e2 != 0 && o[(s.tree_e2 % 14) as int] & mine != 0, s.tree_e3 != 0
        && o[(s.tree_e3 % 14) as int] & mine != 0, s.tree_e4 != 0 && o[(s.tree_e4 % 14) as int]
        & mine != 0);
}

/// The candidates, bit by bit.
pub proof fn lemma_cands_bits(chosen: u8, exposed: u8, valid: u8, frozen: u8, protected: u8,
    conflicted: u8, wm: u8)
    requires
        chosen < 64,
        wm == 0 || wm == 0xFF,
    ensures
        chosen & exposed & valid & !(wm & (frozen | (protected & conflicted))) == m6(chosen & 1
            != 0 && exposed & 1 != 0 && valid & 1 != 0 && !(wm != 0 && (frozen & 1 != 0 || (
        protected & 1 != 0 && conflicted & 1 != 0))), chosen & 2 != 0 && exposed & 2 != 0 && valid
            & 2 != 0 && !(wm != 0 && (frozen & 2 != 0 || (protected & 2 != 0 && conflicted & 2
            != 0))), chosen & 4 != 0 && exposed & 4 != 0 && valid & 4 != 0 && !(wm != 0 && (frozen
            & 4 != 0 || (protected & 4 != 0 && conflicted & 4 != 0))), chosen & 8 != 0 && exposed & 8
            != 0 && valid & 8 != 0 && !(wm != 0 && (frozen & 8 != 0 || (protected & 8 != 0
            && conflicted & 8 != 0))), chosen & 16 != 0 && exposed & 16 != 0 && valid & 16 != 0
            && !(wm != 0 && (frozen & 16 != 0 || (protected & 16 != 0 && conflicted & 16 != 0))),
            chosen & 32 != 0 && exposed & 32 != 0 && valid & 32 != 0 && !(wm != 0 && (frozen & 32
            != 0 || (protected & 32 != 0 && conflicted & 32 != 0)))),
{
    assert(chosen & exposed & valid & !(wm & (frozen | (protected & conflicted))) == (if chosen & 1
        != 0 && exposed & 1 != 0 && valid & 1 != 0 && !(wm != 0 && (frozen & 1 != 0 || (protected
        & 1 != 0 && conflicted & 1 != 0))) { 1u8 } else { 0u8 }) | (if chosen & 2 != 0 && exposed
        & 2 != 0 && valid & 2 != 0 && !(wm != 0 && (frozen & 2 != 0 || (protected & 2 != 0
        && conflicted & 2 != 0))) { 2u8 } else { 0u8 }) | (if chosen & 4 != 0 && exposed & 4 != 0
        && valid & 4 != 0 && !(wm != 0 && (frozen & 4 != 0 || (protected & 4 != 0 && conflicted & 4
        != 0))) { 4u8 } else { 0u8 }) | (if chosen & 8 != 0 && exposed & 8 != 0 && valid & 8 != 0
        && !(wm != 0 && (frozen & 8 != 0 || (protected & 8 != 0 && conflicted & 8 != 0))) {
        8u8
    } else {
        0u8
    }) | (if chosen & 16 != 0 && exposed & 16 != 0 && valid & 16 != 0 && !(wm != 0 && (frozen & 16
        != 0 || (protected & 16 != 0 && conflicted & 16 != 0))) { 16u8 } else { 0u8 }) | (if chosen
        & 32 != 0 && exposed & 32 != 0 && valid & 32 != 0 && !(wm != 0 && (frozen & 32 != 0 || (
    protected & 32 != 0 && conflicted & 32 != 0))) { 32u8 } else { 0u8 })) by (bit_vector)
        requires
            chosen < 64,
            wm == 0 || wm == 0xFF,
    ;
}

/// One bit of `watched_candidates`.
pub proof fn lemma_cands_bit(chosen: u8, exposed: u8, valid: u8, frozen: u8, protected: u8,
    conflicted: u8, cell: u8, cexposed: u8, wm: u8, b: u8)
    requires
        is_bit(b),
        wm == 0 || wm == 0xFF,
    ensures
        ((chosen & ((exposed & (cell | (valid & !(wm & (frozen | (protected & conflicted))))))
            | cexposed)) & b != 0) == ((chosen & b != 0 && exposed & b != 0 && valid & b != 0
            && !(wm != 0 && (frozen & b != 0 || (protected & b != 0 && conflicted & b != 0))))
            || (chosen & b != 0 && ((exposed & b != 0 && cell & b != 0) || cexposed & b != 0))),
{
    assert(((chosen & ((exposed & (cell | (valid & !(wm & (frozen | (protected & conflicted))))))
        | cexposed)) & b != 0) == ((chosen & b != 0 && exposed & b != 0 && valid & b != 0 && !(wm
        != 0 && (frozen & b != 0 || (protected & b != 0 && conflicted & b != 0)))) || (chosen & b
        != 0 && ((exposed & b != 0 && cell & b != 0) || cexposed & b != 0)))) by (bit_vector)
        requires
            b == 1 || b == 2 || b == 4 || b == 8 || b == 16 || b == 32,
            wm == 0 || wm == 0xFF,
    ;
}

pub proof fn lemma_mcands(s: WatchedState, is_write: bool)
    requires
        minv(s),
    ensures
        mcands_fn(s, is_write) == kcands(mview(s), is_write),
{
    let wm: u8 = if is_write { 0xFFu8 } else { 0u8 };
    let m = mcands_fn(s, is_write);
    let c2 = (s.exposed & (s.cell | (s.valid & !(wm & (s.frozen | (s.protected & s.conflicted))))))
        | s.cexposed;
    assert(m == s.chosen & c2);
    lemma_and_lt(s.chosen, c2);
    lemma_m6_bits(m);
    lemma_cands_bit(s.chosen, s.exposed, s.valid, s.frozen, s.protected, s.conflicted, s.cell,
        s.cexposed, wm, 1);
    lemma_cands_bit(s.chosen, s.exposed, s.valid, s.frozen, s.protected, s.conflicted, s.cell,
        s.cexposed, wm, 2);
    lemma_cands_bit(s.chosen, s.exposed, s.valid, s.frozen, s.protected, s.conflicted, s.cell,
        s.cexposed, wm, 4);
    lemma_cands_bit(s.chosen, s.exposed, s.valid, s.frozen, s.protected, s.conflicted, s.cell,
        s.cexposed, wm, 8);
    lemma_cands_bit(s.chosen, s.exposed, s.valid, s.frozen, s.protected, s.conflicted, s.cell,
        s.cexposed, wm, 16);
    lemma_cands_bit(s.chosen, s.exposed, s.valid, s.frozen, s.protected, s.conflicted, s.cell,
        s.cexposed, wm, 32);
}

// =============================================================================================
// Bit facts for the transitions
// =============================================================================================

/// `m6`'s bits.
pub proof fn lemma_m6_bit(a: bool, b: bool, c: bool, d: bool, e: bool, f: bool)
    ensures
        (m6(a, b, c, d, e, f) & 1 != 0) == a,
        (m6(a, b, c, d, e, f) & 2 != 0) == b,
        (m6(a, b, c, d, e, f) & 4 != 0) == c,
        (m6(a, b, c, d, e, f) & 8 != 0) == d,
        (m6(a, b, c, d, e, f) & 16 != 0) == e,
        (m6(a, b, c, d, e, f) & 32 != 0) == f,
        m6(a, b, c, d, e, f) < 64,
        (m6(a, b, c, d, e, f) == 0) == (!a && !b && !c && !d && !e && !f),
{
    let a1: u8 = if a { 1u8 } else { 0u8 };
    let b1: u8 = if b { 2u8 } else { 0u8 };
    let c1: u8 = if c { 4u8 } else { 0u8 };
    let d1: u8 = if d { 8u8 } else { 0u8 };
    let e1: u8 = if e { 16u8 } else { 0u8 };
    let f1: u8 = if f { 32u8 } else { 0u8 };
    assert({
        let x = a1 | b1 | c1 | d1 | e1 | f1;
        &&& (x & 1 != 0) == (a1 != 0) && (x & 2 != 0) == (b1 != 0) && (x & 4 != 0) == (c1 != 0)
        &&& (x & 8 != 0) == (d1 != 0) && (x & 16 != 0) == (e1 != 0) && (x & 32 != 0) == (f1 != 0)
        &&& x < 64
        &&& (x == 0) == (a1 == 0 && b1 == 0 && c1 == 0 && d1 == 0 && e1 == 0 && f1 == 0)
    }) by (bit_vector)
        requires
            a1 == 0 || a1 == 1,
            b1 == 0 || b1 == 2,
            c1 == 0 || c1 == 4,
            d1 == 0 || d1 == 8,
            e1 == 0 || e1 == 16,
            f1 == 0 || f1 == 32,
    ;
}

/// The casts without a mask.
pub proof fn lemma_m6_casts0(a: bool, b: bool, d: bool, e: bool, f: bool, g: bool)
    ensures
        (a as u8) | ((b as u8) << 1u8) | ((d as u8) << 2u8) | ((e as u8) << 3u8) | ((f as u8)
            << 4u8) | ((g as u8) << 5u8) == m6(a, b, d, e, f, g),
{
    let a1 = a as u8;
    let b1 = b as u8;
    let d1 = d as u8;
    let e1 = e as u8;
    let f1 = f as u8;
    let g1 = g as u8;
    assert(a1 | (b1 << 1u8) | (d1 << 2u8) | (e1 << 3u8) | (f1 << 4u8) | (g1 << 5u8) == (if a1 == 1 {
        1u8
    } else {
        0u8
    }) | (if b1 == 1 { 2u8 } else { 0u8 }) | (if d1 == 1 { 4u8 } else { 0u8 }) | (if e1 == 1 {
        8u8
    } else {
        0u8
    }) | (if f1 == 1 { 16u8 } else { 0u8 }) | (if g1 == 1 { 32u8 } else { 0u8 })) by (bit_vector)
        requires
            a1 == 0 || a1 == 1,
            b1 == 0 || b1 == 1,
            d1 == 0 || d1 == 1,
            e1 == 0 || e1 == 1,
            f1 == 0 || f1 == 1,
            g1 == 0 || g1 == 1,
    ;
}

/// A mask below 64 is 0 exactly when its six bits are.
pub proof fn lemma_zero6(x: u8)
    requires
        x < 64,
    ensures
        (x == 0) == (x & 1 == 0 && x & 2 == 0 && x & 4 == 0 && x & 8 == 0 && x & 16 == 0 && x & 32
            == 0),
{
    assert((x == 0) == (x & 1 == 0 && x & 2 == 0 && x & 4 == 0 && x & 8 == 0 && x & 16 == 0 && x
        & 32 == 0)) by (bit_vector)
        requires
            x < 64,
    ;
}

pub proof fn lemma_and_lt(a: u8, c: u8)
    requires
        a < 64,
    ensures
        a & c < 64,
        c & a < 64,
{
    assert(a & c < 64 && c & a < 64) by (bit_vector)
        requires
            a < 64,
    ;
}

pub proof fn lemma_or_lt(a: u8, c: u8)
    requires
        a < 64,
        c < 64,
    ensures
        a | c < 64,
{
    assert(a | c < 64) by (bit_vector)
        requires
            a < 64,
            c < 64,
    ;
}

/// `watched_access`'s update of `since_write`, bit `b`.
pub proof fn lemma_wrote_bits(sw: u8, wrote: bool, b: u8)
    requires
        is_bit(b),
    ensures
        ((sw & (if wrote { 0u8 } else { 0xFFu8 })) & b != 0) == (sw & b != 0 && !wrote),
{
    let m: u8 = if wrote { 0u8 } else { 0xFFu8 };
    assert(((sw & m) & b != 0) == (sw & b != 0 && m != 0)) by (bit_vector)
        requires
            b == 1 || b == 2 || b == 4 || b == 8 || b == 16 || b == 32,
            m == 0 || m == 0xFF,
    ;
}

/// A mask's bit `b` through `& !x`, `| x`.
pub proof fn lemma_andnot_bits(a: u8, x: u8, b: u8)
    requires
        is_bit(b),
    ensures
        ((a & !x) & b != 0) == (a & b != 0 && !(x & b != 0)),
        ((a | x) & b != 0) == (a & b != 0 || x & b != 0),
        ((a & x) & b != 0) == (a & b != 0 && x & b != 0),
{
    assert(((a & !x) & b != 0) == (a & b != 0 && !(x & b != 0)) && ((a | x) & b != 0) == (a & b
        != 0 || x & b != 0) && ((a & x) & b != 0) == (a & b != 0 && x & b != 0)) by (bit_vector)
        requires
            b == 1 || b == 2 || b == 4 || b == 8 || b == 16 || b == 32,
    ;
}

/// The fill of `watched_new_borrow_hint`, bit `b`.
pub proof fn lemma_fill_bits(f: u8, picked: u8, m: u8, b: u8)
    requires
        is_bit(b),
        m == 0 || m == 0xFF,
    ensures
        ((f | picked) & b != 0) == (f & b != 0 || picked & b != 0),
        ((f & !picked) & b != 0) == (f & b != 0 && !(picked & b != 0)),
        (((picked & m) | (!picked & f)) & b != 0) == ((picked & b != 0 && m != 0) || (!(picked & b
            != 0) && f & b != 0)),
{
    assert(((f | picked) & b != 0) == (f & b != 0 || picked & b != 0) && ((f & !picked) & b != 0)
        == (f & b != 0 && !(picked & b != 0)) && (((picked & m) | (!picked & f)) & b != 0) == ((
    picked & b != 0 && m != 0) || (!(picked & b != 0) && f & b != 0))) by (bit_vector)
        requires
            b == 1 || b == 2 || b == 4 || b == 8 || b == 16 || b == 32,
            m == 0 || m == 0xFF,
    ;
}

/// The skipped-end bookkeeping, bit `b`.
pub proof fn lemma_skip_bits(md: u8, chosen: u8, valid: u8, interior: u8, active: u8, sw: u8,
    aw: u8, init: u8, below: u8, wild: u8, sm: u8, b: u8)
    requires
        is_bit(b),
        sm == 0 || sm == 0xFF,
    ensures
        ({
            let changeable = chosen & valid & !(interior & !active);
            let cb = chosen & b != 0 && valid & b != 0 && !(interior & b != 0 && !(active & b
                != 0));
            ((md | (sm & changeable & sw & aw & !init & !below) | (sm & changeable & wild)) & b
                != 0) == (md & b != 0 || (sm != 0 && cb && sw & b != 0 && aw & b != 0 && !(init & b
                != 0) && !(below & b != 0)) || (sm != 0 && cb && wild & b != 0))
        }),
{
    assert({
        let changeable = chosen & valid & !(interior & !active);
        let cb = chosen & b != 0 && valid & b != 0 && !(interior & b != 0 && !(active & b != 0));
        ((md | (sm & changeable & sw & aw & !init & !below) | (sm & changeable & wild)) & b != 0)
            == (md & b != 0 || (sm != 0 && cb && sw & b != 0 && aw & b != 0 && !(init & b != 0)
            && !(below & b != 0)) || (sm != 0 && cb && wild & b != 0))
    }) by (bit_vector)
        requires
            b == 1 || b == 2 || b == 4 || b == 8 || b == 16 || b == 32,
            sm == 0 || sm == 0xFF,
    ;
}

/// The bookkeeping keeps `maybe_disabled` below 64.
pub proof fn lemma_skip_lt(md: u8, chosen: u8, valid: u8, interior: u8, active: u8, sw: u8,
    aw: u8, init: u8, below: u8, wild: u8, sm: u8)
    requires
        md < 64,
        chosen < 64,
    ensures
        ({
            let changeable = chosen & valid & !(interior & !active);
            (md | (sm & changeable & sw & aw & !init & !below) | (sm & changeable & wild)) < 64
        }),
{
    assert({
        let changeable = chosen & valid & !(interior & !active);
        (md | (sm & changeable & sw & aw & !init & !below) | (sm & changeable & wild)) < 64
    }) by (bit_vector)
        requires
            md < 64,
            chosen < 64,
    ;
}

/// `watched_loop_head`, bit `b`.
pub proof fn lemma_head_bits(keep: u8, valid: u8, active: u8, frozen: u8, conflicted: u8,
    protected: u8, initialized: u8, interior: u8, common: u8, writers: u8, may: u8, inits: u8, vv: u8,
    va: u8, vf: u8, vc: u8, vi: u8, b: u8)
    requires
        is_bit(b),
    ensures
        ({
            let nv = keep & valid & (vv | writers | common | (interior & !active & !frozen & !may));
            let na = keep & (active | (va & may));
            let nf = keep & (frozen | (vf & !common));
            let nc = keep & (conflicted | (vc & protected & !common));
            let ni = keep & (initialized | vi);
            let k = keep & b != 0;
            let cm = common & b != 0;
            &&& (nv & b != 0) == (k && valid & b != 0 && (vv & b != 0 || writers & b != 0 || cm || (
                interior & b != 0 && !(active & b != 0) && !(frozen & b != 0) && !(may & b != 0))))
            &&& (na & b != 0) == (k && (active & b != 0 || (va & b != 0 && may & b != 0)))
            &&& (nf & b != 0) == (k && (frozen & b != 0 || (vf & b != 0 && !cm)))
            &&& (nc & b != 0) == (k && (conflicted & b != 0 || (vc & b != 0 && protected & b != 0
                && !cm)))
            &&& (ni & b != 0) == (k && (initialized & b != 0 || vi & b != 0))
            &&& (((nf & !frozen & !na) | (nf & interior & !na) | (nc & (na | nf)) | (na & !ni)) & b
                != 0) == ((nf & b != 0 && !(frozen & b != 0) && !(na & b != 0)) || (nf & b != 0
                && interior & b != 0 && !(na & b != 0)) || (nc & b != 0 && (na & b != 0 || nf & b
                != 0)) || (na & b != 0 && !(ni & b != 0)))
        }),
{
    assert({
        let nv = keep & valid & (vv | writers | common | (interior & !active & !frozen & !may));
        let na = keep & (active | (va & may));
        let nf = keep & (frozen | (vf & !common));
        let nc = keep & (conflicted | (vc & protected & !common));
        let ni = keep & (initialized | vi);
        let k = keep & b != 0;
        let cm = common & b != 0;
        &&& (nv & b != 0) == (k && valid & b != 0 && (vv & b != 0 || writers & b != 0 || cm || (
            interior & b != 0 && !(active & b != 0) && !(frozen & b != 0) && !(may & b != 0))))
        &&& (na & b != 0) == (k && (active & b != 0 || (va & b != 0 && may & b != 0)))
        &&& (nf & b != 0) == (k && (frozen & b != 0 || (vf & b != 0 && !cm)))
        &&& (nc & b != 0) == (k && (conflicted & b != 0 || (vc & b != 0 && protected & b != 0
            && !cm)))
        &&& (ni & b != 0) == (k && (initialized & b != 0 || vi & b != 0))
        &&& (((nf & !frozen & !na) | (nf & interior & !na) | (nc & (na | nf)) | (na & !ni)) & b
            != 0) == ((nf & b != 0 && !(frozen & b != 0) && !(na & b != 0)) || (nf & b != 0
            && interior & b != 0 && !(na & b != 0)) || (nc & b != 0 && (na & b != 0 || nf & b
            != 0)) || (na & b != 0 && !(ni & b != 0)))
    }) by (bit_vector)
        requires
            b == 1 || b == 2 || b == 4 || b == 8 || b == 16 || b == 32,
    ;
}

/// The head's check is below 64.
pub proof fn lemma_head_lt(keep: u8, valid: u8, active: u8, frozen: u8, conflicted: u8,
    protected: u8, initialized: u8, interior: u8, common: u8, may: u8, inits: u8, va: u8, vf: u8, vc: u8,
    vi: u8)
    requires
        keep < 64,
    ensures
        ({
            let na = keep & (active | (va & may));
            let nf = keep & (frozen | (vf & !common));
            let nc = keep & (conflicted | (vc & protected & !common));
            let ni = keep & (initialized | vi);
            ((nf & !frozen & !na) | (nf & interior & !na) | (nc & (na | nf)) | (na & !ni)) < 64
        }),
{
    assert({
        let na = keep & (active | (va & may));
        let nf = keep & (frozen | (vf & !common));
        let nc = keep & (conflicted | (vc & protected & !common));
        let ni = keep & (initialized | vi);
        ((nf & !frozen & !na) | (nf & interior & !na) | (nc & (na | nf)) | (na & !ni)) < 64
    }) by (bit_vector)
        requires
            keep < 64,
    ;
}

/// `watched_loop_latch`, bit `b`.
pub proof fn lemma_latch_bits(sv: u8, sa: u8, sf: u8, sc: u8, si: u8, ec: u8, ev: u8, ea: u8,
    ef: u8, ecf: u8, ei: u8, common: u8, writers: u8, may: u8, inits: u8, ep: u8, ein: u8,
    sin: u8, b: u8)
    requires
        is_bit(b),
    ensures
        ({
            let x_active = sv & !sf & sa;
            let x_same_reserved = sv & !sf & !sa & !(sc ^ ecf) & !(si ^ ei);
            let keep = (!ev & !sv) | (ev & ef & sv & sf) | (ev & !ef & ea & x_active) | (ev & !ef
                & !ea & (x_same_reserved | (!ecf & x_active)));
            let lost = (writers | (ei & !ea & !ef & !may)) & ev & !sv;
            let activated = !may & ev & !ef & !ea & sv & (sf | sa);
            let inited = !inits & ep & !ein & sin;
            let xv = sv & b != 0;
            let xf = sf & b != 0;
            let xa = sa & b != 0;
            let yv = ev & b != 0;
            let yf = ef & b != 0;
            let ya = ea & b != 0;
            let yc = ecf & b != 0;
            let xact = xv && !xf && xa;
            let xsame = xv && !xf && !xa && (sc & b != 0) == yc && (si & b != 0) == (ei & b != 0);
            let kb = (!yv && !xv) || (yv && yf && xv && xf) || (yv && !yf && ya && xact) || (yv
                && !yf && !ya && (xsame || (!yc && xact)));
            let lb = (writers & b != 0 || (ei & b != 0 && !ya && !yf && !(may & b != 0))) && yv && !xv;
            let ab = !(may & b != 0) && yv && !yf && !ya && xv && (xf || xa);
            let ib = !(inits & b != 0) && ep & b != 0 && !(ein & b != 0) && sin & b != 0;
            ((ec & ((common & !keep) | lost | activated | inited)) & b != 0) == (ec & b != 0 && ((
                common & b != 0 && !kb) || lb || ab || ib))
        }),
{
    assert({
        let x_active = sv & !sf & sa;
        let x_same_reserved = sv & !sf & !sa & !(sc ^ ecf) & !(si ^ ei);
        let keep = (!ev & !sv) | (ev & ef & sv & sf) | (ev & !ef & ea & x_active) | (ev & !ef & !ea
            & (x_same_reserved | (!ecf & x_active)));
        let lost = (writers | (ei & !ea & !ef & !may)) & ev & !sv;
        let activated = !may & ev & !ef & !ea & sv & (sf | sa);
        let inited = !inits & ep & !ein & sin;
        let xv = sv & b != 0;
        let xf = sf & b != 0;
        let xa = sa & b != 0;
        let yv = ev & b != 0;
        let yf = ef & b != 0;
        let ya = ea & b != 0;
        let yc = ecf & b != 0;
        let xact = xv && !xf && xa;
        let xsame = xv && !xf && !xa && (sc & b != 0) == yc && (si & b != 0) == (ei & b != 0);
        let kb = (!yv && !xv) || (yv && yf && xv && xf) || (yv && !yf && ya && xact) || (yv && !yf
            && !ya && (xsame || (!yc && xact)));
        let lb = (writers & b != 0 || (ei & b != 0 && !ya && !yf && !(may & b != 0))) && yv && !xv;
        let ab = !(may & b != 0) && yv && !yf && !ya && xv && (xf || xa);
        let ib = !(inits & b != 0) && ep & b != 0 && !(ein & b != 0) && sin & b != 0;
        ((ec & ((common & !keep) | lost | activated | inited)) & b != 0) == (ec & b != 0 && ((
            common & b != 0 && !kb) || lb || ab || ib))
    }) by (bit_vector)
        requires
            b == 1 || b == 2 || b == 4 || b == 8 || b == 16 || b == 32,
    ;
}

// =============================================================================================
// The transitions on the view
// =============================================================================================

/// The fields of the view that are not slots.
pub proof fn lemma_mview_flags(s: WatchedState)
    ensures
        mview(s).tracked_object_id == s.tracked_object_id,
        mview(s).tracked_offset == s.tracked_offset,
        mview(s).expose_slots == s.expose_slots,
        mview(s).any_write == s.any_write,
        mview(s).root_exposed == s.root_exposed,
        mview(s).unknown_exposed == s.unknown_exposed,
        mview(s).exposed_values == s.exposed_values,
        mview(s).many_exposed == s.many_exposed,
        mview(s).lost == s.lost,
        mview(s).tree_count == s.tree_count,
        mview(s).tree_older == s.tree_older@,
        mview(s).w.anc == s.anc_w && mview(s).t.anc == s.anc_t && mview(s).e1.anc == s.anc_e1,
        mview(s).e2.anc == s.anc_e2 && mview(s).e3.anc == s.anc_e3 && mview(s).e4.anc == s.anc_e4,
        mview(s).w.tree == s.tree_w && mview(s).t.tree == s.tree_t && mview(s).e1.tree
            == s.tree_e1,
        mview(s).e2.tree == s.tree_e2 && mview(s).e3.tree == s.tree_e3 && mview(s).e4.tree
            == s.tree_e4,
        mview(s).w.chosen == (s.chosen & 1 != 0),
        mview(s).w.valid == (s.valid & 1 != 0),
        mview(s).w.protected == (s.protected & 1 != 0),
        mview(s).w.strong == (s.strong & 1 != 0),
        mview(s).w.initialized == (s.initialized & 1 != 0),
        mview(s).w.frozen == (s.frozen & 1 != 0),
        mview(s).w.conflicted == (s.conflicted & 1 != 0),
        mview(s).w.active == (s.active & 1 != 0),
        mview(s).t.protected == (s.protected & 2 != 0),
        mview(s).t.initialized == (s.initialized & 2 != 0),
        mview(s).t.valid == (s.valid & 2 != 0),
        mview(s).t.active == (s.active & 2 != 0),
        mview(s).t.frozen == (s.frozen & 2 != 0),
        mview(s).t.chosen == (s.chosen & 2 != 0),
        mview(s).w.exposed == (s.exposed & 1 != 0) && mview(s).t.exposed == (s.exposed & 2 != 0),
        mview(s).t.strong == (s.strong & 2 != 0) && mview(s).t.conflicted == (s.conflicted & 2
            != 0),
        mview(s).e1.chosen == (s.chosen & 4 != 0) && mview(s).e2.chosen == (s.chosen & 8 != 0),
        mview(s).e3.chosen == (s.chosen & 16 != 0) && mview(s).e4.chosen == (s.chosen & 32 != 0),
        mview(s).e1.exposed == (s.exposed & 4 != 0) && mview(s).e2.exposed == (s.exposed & 8 != 0),
        mview(s).e3.exposed == (s.exposed & 16 != 0) && mview(s).e4.exposed == (s.exposed & 32
            != 0),
{
}

/// The fields of the view that are not bits of masks.
pub proof fn lemma_mview_basic(s: WatchedState)
    ensures
        mview(s).tracked_object_id == s.tracked_object_id,
        mview(s).tracked_offset == s.tracked_offset,
        mview(s).expose_slots == s.expose_slots,
        mview(s).any_write == s.any_write,
        mview(s).root_exposed == s.root_exposed,
        mview(s).unknown_exposed == s.unknown_exposed,
        mview(s).exposed_values == s.exposed_values,
        mview(s).many_exposed == s.many_exposed,
        mview(s).lost == s.lost,
        mview(s).tree_count == s.tree_count,
        mview(s).tree_older == s.tree_older@,
        mview(s).cell == s.cell && mview(s).cexposed == s.cexposed,
{
    hide(mslot);
}

/// The anc-only helpers on the view.
pub proof fn lemma_mpaths(s: WatchedState, c: u8, tag: u8, below: u8)
    ensures
        mpaths_all_fn(s, c) == kpaths_all(mview(s), c),
        mpaths_any_fn(s, c) == kpaths_any(mview(s), c),
        mslot_tree_fn(s, below) == kslot_tree(mview(s), below),
        mtree_of_fn(s, tag) == ktree_of(mview(s), tag),
        mroot_below_fn(s, tag) == kroot_below(mview(s), tag),
        mcovers_fn(s, 0, 0, 0) == kcovers(mview(s), 0, 0, 0),
{
}

pub proof fn lemma_mcovers(s: WatchedState, obj: usize, offset: usize, size: usize)
    ensures
        mcovers_fn(s, obj, offset, size) == kcovers(mview(s), obj, offset, size),
{
}

/// `watched_apply` keeps `minv`.
pub proof fn lemma_mapply_inv(s: WatchedState, local: u8, foreign: u8, is_write: bool)
    requires
        minv(s),
    ensures
        minv(mapply_fn(s, local, foreign, is_write).1),
        mapply_fn(s, local, foreign, is_write).1.chosen == s.chosen,
{
    let code = mapply_code(s, local, foreign, is_write);
    let ok = code == WATCHED_OK;
    let okm: u8 = if ok { 0xFFu8 } else { 0u8 };
    let wm: u8 = if is_write { 0xFFu8 } else { 0u8 };
    let l = local & s.chosen & !s.cell & okm;
    let f = foreign & s.chosen & s.valid & !s.cell & okm;
    let disabled = wm & f & !(s.interior & !s.active);
    lemma_and_lt(s.maybe_disabled, !disabled);
    lemma_and_lt(s.maybe_disabled & !disabled, !l);
}

/// `watched_wildcard` on the masks is `kwild` on the view.
#[verifier::spinoff_prover]
pub proof fn lemma_mwild(s: WatchedState, is_write: bool, own: u8, older: u8, has_older: bool,
    local0: u8, foreign0: u8)
    requires
        minv(s),
    ensures
        mwild_fn(s, is_write, own, older, has_older, local0, foreign0).0 == kwild(mview(s),
            is_write, own, older, has_older, local0, foreign0).0,
        mview(mwild_fn(s, is_write, own, older, has_older, local0, foreign0).1) == kwild(mview(s),
            is_write, own, older, has_older, local0, foreign0).1,
        minv(mwild_fn(s, is_write, own, older, has_older, local0, foreign0).1),
{
    hide(mapply_fn);
    hide(kapply);
    hide(mview);
    let v = mview(s);
    lemma_mview_flags(s);
    lemma_mview_masks(s);
    lemma_mcands(s, false);
    lemma_mcands(s, true);
    lemma_mtree_slots(s, 0);
    let p = mwild_plan(s, is_write, own, older, has_older);
    let chosen = s.chosen;
    let cands = mcands_fn(s, is_write) & !own;
    let main = if s.tree_count == 0 { chosen } else { mtree_slots_fn(s, 0) };
    lemma_mpaths(s, cands & main, 0, 0);
    lemma_mpaths(s, cands, 0, 0);
    let md = s.maybe_disabled;
    let ex = s.exposed;
    assert((md & ex & !own != 0) == (md & (ex & 63) & !own != 0)) by (bit_vector)
        requires
            md < 64,
    ;
    assert(p.pre == kwild_pre(v, is_write, own, older, has_older));
    assert(p.main_local == kwild_local(v, is_write, own));
    assert(p.wild_foreign == kwild_foreign(v, is_write, own, older, has_older));
    let go = p.pre == WATCHED_OK;
    let gom: u8 = if go { 0xFFu8 } else { 0u8 };
    let l = (local0 | p.main_local) & gom;
    let f = (foreign0 | p.wild_foreign) & gom;
    lemma_mapply(s, l, f, is_write && go);
    lemma_mapply_inv(s, l, f, is_write && go);
    let r = mapply_fn(s, l, f, is_write && go);
    let rm: u8 = if is_write { 0u8 } else { 0xFFu8 };
    let keep = s.maybe_disabled & (s.active | s.protected) & local0 & rm;
    lemma_mkept(s, is_write, local0);
    lemma_mkeep(r.1, keep);
    lemma_mcands(r.1, false);
    lemma_mcands(r.1, true);
    assert(mcands_fn(mkeep_fn(r.1, keep), false) == mcands_fn(r.1, false));
    assert(mcands_fn(mkeep_fn(r.1, keep), true) == mcands_fn(r.1, true));
}

/// The patch's slots on the view.
pub proof fn lemma_mkept(s: WatchedState, is_write: bool, local0: u8)
    requires
        minv(s),
    ensures
        ({
            let rm: u8 = if is_write { 0u8 } else { 0xFFu8 };
            s.maybe_disabled & (s.active | s.protected) & local0 & rm == kkept(mview(s), is_write,
                local0)
        }),
        s.maybe_disabled & (s.active | s.protected) & local0 & (if is_write { 0u8 } else {
            0xFFu8
        }) < 64,
{
    lemma_mview_masks(s);
    let x = s.active | s.protected;
    let md = s.maybe_disabled;
    let rm: u8 = if is_write { 0u8 } else { 0xFFu8 };
    assert(x & 63 < 64) by (bit_vector);
    lemma_m6_bits(x & 63);
    let a = s.active;
    let p = s.protected;
    assert(((a | p) & 63) & 1 != 0 == (a & 1 != 0 || p & 1 != 0) && ((a | p) & 63) & 2 != 0 == (a
        & 2 != 0 || p & 2 != 0) && ((a | p) & 63) & 4 != 0 == (a & 4 != 0 || p & 4 != 0) && ((a
        | p) & 63) & 8 != 0 == (a & 8 != 0 || p & 8 != 0) && ((a | p) & 63) & 16 != 0 == (a & 16
        != 0 || p & 16 != 0) && ((a | p) & 63) & 32 != 0 == (a & 32 != 0 || p & 32 != 0))
        by (bit_vector);
    assert(kact_prot(mview(s)) == x & 63);
    assert(md & x & local0 & rm == (if rm == 0 { 0u8 } else { md & (x & 63) & local0 })
        && md & x & local0 & rm < 64) by (bit_vector)
        requires
            md < 64,
            rm == 0 || rm == 0xFF,
    ;
}

/// `maybe_disabled` set again on `keep`, on the view.
pub proof fn lemma_mkeep(s: WatchedState, keep: u8)
    requires
        minv(s),
        keep < 64,
    ensures
        mview(mkeep_fn(s, keep)) == kkeep(mview(s), keep),
        minv(mkeep_fn(s, keep)),
{
    hide(mslot);
    hide(kkeep_slot);
    lemma_or_lt(s.maybe_disabled, keep);
    lemma_mkeep_slot(s, keep, 1, s.anc_w, s.tree_w);
    lemma_mkeep_slot(s, keep, 2, s.anc_t, s.tree_t);
    lemma_mkeep_slot(s, keep, 4, s.anc_e1, s.tree_e1);
    lemma_mkeep_slot(s, keep, 8, s.anc_e2, s.tree_e2);
    lemma_mkeep_slot(s, keep, 16, s.anc_e3, s.tree_e3);
    lemma_mkeep_slot(s, keep, 32, s.anc_e4, s.tree_e4);
}

pub proof fn lemma_mkeep_slot(s: WatchedState, keep: u8, b: u8, anc: u8, tree: u8)
    requires
        is_bit(b),
    ensures
        mslot(mkeep_fn(s, keep), b, anc, tree) == kkeep_slot(mslot(s, b, anc, tree), keep & b != 0),
{
    lemma_andnot_bits(s.maybe_disabled, keep, b);
}

/// `watched_access`'s update of `since_write` on one slot.
pub proof fn lemma_mwrote_slot(s: WatchedState, wrote: bool, b: u8, anc: u8, tree: u8)
    requires
        is_bit(b),
    ensures
        mslot(WatchedState { since_write: s.since_write & (if wrote { 0u8 } else { 0xFFu8 }), ..s },
            b, anc, tree) == kwrote_slot(mslot(s, b, anc, tree), wrote),
{
    lemma_wrote_bits(s.since_write, wrote, b);
}

/// `watched_access`'s update of `since_write` on the view.
pub proof fn lemma_mwrote(s: WatchedState, wrote: bool)
    ensures
        mview(WatchedState { since_write: s.since_write & (if wrote { 0u8 } else { 0xFFu8 }), ..s })
            == kwrote(mview(s), wrote),
        minv(s) ==> minv(WatchedState { since_write: s.since_write & (if wrote { 0u8 } else {
            0xFFu8
        }), ..s }),
{
    hide(mslot);
    hide(kwrote_slot);
    lemma_mwrote_slot(s, wrote, 1, s.anc_w, s.tree_w);
    lemma_mwrote_slot(s, wrote, 2, s.anc_t, s.tree_t);
    lemma_mwrote_slot(s, wrote, 4, s.anc_e1, s.tree_e1);
    lemma_mwrote_slot(s, wrote, 8, s.anc_e2, s.tree_e2);
    lemma_mwrote_slot(s, wrote, 16, s.anc_e3, s.tree_e3);
    lemma_mwrote_slot(s, wrote, 32, s.anc_e4, s.tree_e4);
}

/// `watched_access_hint` on the masks is `kaccess` on the view.
#[verifier::spinoff_prover]
pub proof fn lemma_maccess(s: WatchedState, tag: u8, is_write: bool, may_wild: bool)
    requires
        minv(s),
    ensures
        maccess_fn(s, tag, is_write, may_wild).0 == kaccess(mview(s), tag, is_write, may_wild).0,
        mview(maccess_fn(s, tag, is_write, may_wild).1) == kaccess(mview(s), tag, is_write,
            may_wild).1,
        minv(maccess_fn(s, tag, is_write, may_wild).1),
{
    hide(mapply_fn);
    hide(kapply);
    hide(mwild_fn);
    hide(kwild);
    hide(mview);
    hide(kwrote);
    lemma_mview_flags(s);
    lemma_mpaths(s, 0, tag, 0);
    if s.lost {
    } else if may_wild && s.exposed_values && tag == WATCHED_EXPOSED_TAG {
        if !s.unknown_exposed {
            lemma_mwild(s, is_write, 0, 0, false, 0, 0);
        }
    } else {
        let known = tag <= 0xCD;
        let mask = if known { 63u8 } else { 0u8 };
        let below = if tag < 0xC0u8 { tag & 63u8 } else { 0u8 };
        if s.tree_count == 0 || !known || mtree_of_fn(s, tag) == 0 {
            lemma_mapply(s, below, !below & mask, is_write);
            lemma_mapply_inv(s, below, !below & mask, is_write);
            let r = mapply_fn(s, below, !below & mask, is_write);
            lemma_mwrote(r.1, known && r.0 == WATCHED_OK && is_write);
        } else if !s.unknown_exposed {
            let tree = mtree_of_fn(s, tag);
            let own = mtree_slots_fn(s, tree);
            let older = if tree < 14 { s.tree_older[tree as int] } else { 0u8 };
            lemma_mtree_slots(s, tree);
            lemma_mwild(s, is_write, own, older, true, below, own & !below);
        }
    }
}

/// `watched_dealloc_hint` on the masks is `kdealloc` on the view.
pub proof fn lemma_mdealloc(s: WatchedState, tag: u8, may_wild: bool)
    requires
        minv(s),
    ensures
        mdealloc_fn(s, tag, may_wild).0 == kdealloc(mview(s), tag, may_wild).0,
        mview(mdealloc_fn(s, tag, may_wild).1) == kdealloc(mview(s), tag, may_wild).1,
        minv(mdealloc_fn(s, tag, may_wild).1),
{
    hide(maccess_fn);
    hide(kaccess);
    hide(mview);
    lemma_maccess(s, tag, true, may_wild);
    let r = maccess_fn(s, tag, true, may_wild);
    lemma_mview_flags(r.1);
    lemma_andnot_bits(r.1.protected, r.1.strong, 1);
    lemma_andnot_bits(r.1.protected & r.1.strong, r.1.initialized, 1);
}

/// `watched_expose` on one slot.
pub proof fn lemma_mexpose_slot(s: WatchedState, which: u8, b: u8, anc: u8, tree: u8)
    requires
        is_bit(b),
    ensures
        mslot(WatchedState { exposed: s.exposed | which, ..s }, b, anc, tree) == (WatchedSlot {
            exposed: mslot(s, b, anc, tree).exposed || which & b != 0,
            ..mslot(s, b, anc, tree)
        }),
{
    lemma_andnot_bits(s.exposed, which, b);
}

/// `watched_expose` of a slot's own reference or `Cell` mark, on the view.
#[verifier::spinoff_prover]
pub proof fn lemma_mexpose_own0(s: WatchedState, bl: u8)
    ensures
        ({
            let v = mview(s);
            mview(WatchedState { exposed: s.exposed | mslot_of_fn(s, bl), ..s }) == KState {
                w: WatchedSlot { exposed: v.w.exposed || (v.w.chosen && v.w.anc == bl), ..v.w },
                t: WatchedSlot { exposed: v.t.exposed || (v.t.chosen && v.t.anc == bl), ..v.t },
                e1: WatchedSlot { exposed: v.e1.exposed || (v.e1.chosen && v.e1.anc == bl), ..v.e1 },
                e2: WatchedSlot { exposed: v.e2.exposed || (v.e2.chosen && v.e2.anc == bl), ..v.e2 },
                e3: WatchedSlot { exposed: v.e3.exposed || (v.e3.chosen && v.e3.anc == bl), ..v.e3 },
                e4: WatchedSlot { exposed: v.e4.exposed || (v.e4.chosen && v.e4.anc == bl), ..v.e4 },
                ..v
            }
        }),
{
    hide(mslot);
    let v = mview(s);
    lemma_mslot_of(s, bl);
    lemma_mview_flags(s);
    let w = mslot_of_fn(s, bl);
    lemma_m6_bit(v.w.chosen && v.w.anc == bl, v.t.chosen && v.t.anc == bl, v.e1.chosen
        && v.e1.anc == bl, v.e2.chosen && v.e2.anc == bl, v.e3.chosen && v.e3.anc == bl,
        v.e4.chosen && v.e4.anc == bl);
    lemma_mexpose_slot(s, w, 1, s.anc_w, s.tree_w);
    lemma_mexpose_slot(s, w, 2, s.anc_t, s.tree_t);
    lemma_mexpose_slot(s, w, 4, s.anc_e1, s.tree_e1);
    lemma_mexpose_slot(s, w, 8, s.anc_e2, s.tree_e2);
    lemma_mexpose_slot(s, w, 16, s.anc_e3, s.tree_e3);
    lemma_mexpose_slot(s, w, 32, s.anc_e4, s.tree_e4);
}

/// The view of a state whose `unknown_exposed` changes.
pub proof fn lemma_mview_unknown(s: WatchedState, x: bool)
    ensures
        mview(WatchedState { unknown_exposed: x, ..s }) == (KState { unknown_exposed: x, ..mview(s) }),
{
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_mexpose_own(s: WatchedState, bl: u8, trk: bool)
    ensures
        ({
            let v = mview(s);
            let which = mslot_of_fn(s, bl);
            mview(WatchedState {
                exposed: s.exposed | which,
                unknown_exposed: s.unknown_exposed || (trk && which == 0u8),
                ..s
            }) == KState {
                w: WatchedSlot { exposed: v.w.exposed || (v.w.chosen && v.w.anc == bl), ..v.w },
                t: WatchedSlot { exposed: v.t.exposed || (v.t.chosen && v.t.anc == bl), ..v.t },
                e1: WatchedSlot { exposed: v.e1.exposed || (v.e1.chosen && v.e1.anc == bl), ..v.e1 },
                e2: WatchedSlot { exposed: v.e2.exposed || (v.e2.chosen && v.e2.anc == bl), ..v.e2 },
                e3: WatchedSlot { exposed: v.e3.exposed || (v.e3.chosen && v.e3.anc == bl), ..v.e3 },
                e4: WatchedSlot { exposed: v.e4.exposed || (v.e4.chosen && v.e4.anc == bl), ..v.e4 },
                unknown_exposed: v.unknown_exposed || (trk && kslot_of(v, bl) == 0u8),
                ..v
            }
        }),
{
    hide(mview);
    let w = mslot_of_fn(s, bl);
    let s1 = WatchedState { exposed: s.exposed | w, ..s };
    let x = s.unknown_exposed || (trk && w == 0u8);
    lemma_mexpose_own0(s, bl);
    lemma_mview_unknown(s1, x);
    lemma_mslot_of(s, bl);
    lemma_mview_flags(s);
    assert(WatchedState { unknown_exposed: x, ..s1 } == (WatchedState {
        exposed: s.exposed | w,
        unknown_exposed: x,
        ..s
    }));
}

/// A state with the masks, `anc` and `tree` fields of `s` has the slots of `s`'s view.
pub proof fn lemma_mview_same_slots(s: WatchedState, s2: WatchedState)
    requires
        s2.chosen == s.chosen && s2.valid == s.valid && s2.active == s.active,
        s2.frozen == s.frozen && s2.conflicted == s.conflicted && s2.interior == s.interior,
        s2.protected == s.protected && s2.strong == s.strong && s2.initialized == s.initialized,
        s2.exposed == s.exposed && s2.maybe_disabled == s.maybe_disabled,
        s2.since_write == s.since_write && s2.after_write == s.after_write,
        s2.anc_w == s.anc_w && s2.anc_t == s.anc_t && s2.anc_e1 == s.anc_e1,
        s2.anc_e2 == s.anc_e2 && s2.anc_e3 == s.anc_e3 && s2.anc_e4 == s.anc_e4,
        s2.tree_w == s.tree_w && s2.tree_t == s.tree_t && s2.tree_e1 == s.tree_e1,
        s2.tree_e2 == s.tree_e2 && s2.tree_e3 == s.tree_e3 && s2.tree_e4 == s.tree_e4,
    ensures
        mview(s2) == (KState {
            tracked_object_id: s2.tracked_object_id,
            tracked_offset: s2.tracked_offset,
            expose_slots: s2.expose_slots,
            any_write: s2.any_write,
            root_exposed: s2.root_exposed,
            unknown_exposed: s2.unknown_exposed,
            exposed_values: s2.exposed_values,
            many_exposed: s2.many_exposed,
            lost: s2.lost,
            tree_count: s2.tree_count,
            tree_older: s2.tree_older@,
            cell: s2.cell,
            cexposed: s2.cexposed,
            ..mview(s)
        }),
{
}

/// The first case of `watched_expose` for a `Cell` mark, on the masks and on the view.
pub proof fn lemma_mcell_first(s: WatchedState, tag: u8)
    ensures
        (tag >> 6u8 == WATCHED_CELL_TAG >> 6u8 && (s.tree_count == 0 || mslot_of_fn(s, tag & 63u8)
            & !s.tree_older[(s.tree_count % 14) as int] != 0)) == kcell_mark_first(mview(s), tag),
{
    lemma_mslot_of(s, tag & 63u8);
    lemma_mview_basic(s);
    assert(WATCHED_CELL_TAG >> 6u8 == 2u8) by (bit_vector);
    assert(s.tree_older@[(s.tree_count % 14) as int] == s.tree_older[(s.tree_count % 14) as int]);
}

/// `watched_expose` when the slots do not change.
#[verifier::spinoff_prover]
pub proof fn lemma_mexpose_flags(s: WatchedState, tag: u8, trk: bool)
    requires
        minv(s),
        !(tag >= WATCHED_OWN_TAG && tag < WATCHED_CELL_TAG),
        !kcell_mark_first(mview(s), tag),
    ensures
        mexpose_fn(s, tag, trk).0 == kexpose(mview(s), tag, trk).0,
        mview(mexpose_fn(s, tag, trk).1) == kexpose(mview(s), tag, trk).1,
        minv(mexpose_fn(s, tag, trk).1),
{
    hide(mview);
    lemma_mview_flags(s);
    lemma_mview_basic(s);
    lemma_mslot_of(s, tag & 63u8);
    lemma_mcell_first(s, tag);
    lemma_andnot_bits(s.chosen, s.exposed, 4);
    lemma_andnot_bits(s.chosen, s.exposed, 8);
    lemma_andnot_bits(s.chosen, s.exposed, 16);
    lemma_andnot_bits(s.chosen, s.exposed, 32);
    lemma_mview_same_slots(s, WatchedState { unknown_exposed: true, ..s });
    lemma_mview_same_slots(s, WatchedState { root_exposed: true, ..s });
    lemma_mview_same_slots(s, WatchedState { many_exposed: true, ..s });
}

/// `watched_expose` of a `Cell` mark in the first case: the slot's `Cell` exposure, or the root's.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_mexpose_cell_tag(s: WatchedState, tag: u8, trk: bool)
    requires
        minv(s),
        kcell_mark_first(mview(s), tag),
    ensures
        mexpose_fn(s, tag, trk).0 == kexpose(mview(s), tag, trk).0,
        mview(mexpose_fn(s, tag, trk).1) == kexpose(mview(s), tag, trk).1,
        minv(mexpose_fn(s, tag, trk).1),
{
    hide(mview);
    lemma_mview_flags(s);
    lemma_mview_basic(s);
    let b = tag & 63u8;
    lemma_mslot_of(s, b);
    lemma_mcell_first(s, tag);
    assert(tag >= WATCHED_CELL_TAG && tag < WATCHED_TREE_TAG) by (bit_vector)
        requires
            tag >> 6u8 == 2u8,
    ;
    let which = mslot_of_fn(s, b);
    lemma_mview_same_slots(s, WatchedState { root_exposed: true, ..s });
    let s2 = WatchedState {
        cexposed: s.cexposed | which,
        unknown_exposed: s.unknown_exposed || (trk && which == 0u8),
        ..s
    };
    lemma_mview_same_slots(s, s2);
}

/// `watched_expose` of a slot's own reference or `Cell` mark.
#[verifier::spinoff_prover]
pub proof fn lemma_mexpose_slot_tag(s: WatchedState, tag: u8, trk: bool)
    requires
        minv(s),
        tag >= WATCHED_OWN_TAG && tag < WATCHED_CELL_TAG,
    ensures
        mexpose_fn(s, tag, trk).0 == kexpose(mview(s), tag, trk).0,
        mview(mexpose_fn(s, tag, trk).1) == kexpose(mview(s), tag, trk).1,
        minv(mexpose_fn(s, tag, trk).1),
{
    hide(mview);
    lemma_mexpose_own(s, tag & 63u8, trk);
}

/// `watched_expose` on the masks is `kexpose` on the view.
pub proof fn lemma_mexpose(s: WatchedState, tag: u8, trk: bool)
    requires
        minv(s),
    ensures
        mexpose_fn(s, tag, trk).0 == kexpose(mview(s), tag, trk).0,
        mview(mexpose_fn(s, tag, trk).1) == kexpose(mview(s), tag, trk).1,
        minv(mexpose_fn(s, tag, trk).1),
{
    if tag >= WATCHED_OWN_TAG && tag < WATCHED_CELL_TAG {
        lemma_mexpose_slot_tag(s, tag, trk);
    } else if kcell_mark_first(mview(s), tag) {
        lemma_mexpose_cell_tag(s, tag, trk);
    } else {
        lemma_mexpose_flags(s, tag, trk);
    }
}

/// The plan of `watched_end_protector` on the view.
#[verifier::spinoff_prover]
pub proof fn lemma_mend_plan(s: WatchedState, tag: u8)
    requires
        minv(s),
    ensures
        ({
            let p = mend_plan(s, tag);
            let q = kend_plan(mview(s), tag);
            &&& p.known == q.known && p.below == q.below && p.kind == q.kind && p.ends == q.ends
            &&& p.is_w == q.is_w && p.is_t == q.is_t && p.skipped == q.skipped
            &&& p.wild_slots == q.wild_slots
            &&& p.ends < 64
        }),
{
    hide(mview);
    let below = if tag < WATCHED_TREE_TAG { tag & WATCHED_ALL_SLOTS } else { 0u8 };
    lemma_mslot_of(s, below);
    lemma_mwild_slots(s);
    lemma_mview_basic(s);
    let v = mview(s);
    lemma_m6_bit(v.w.chosen && v.w.anc == below, v.t.chosen && v.t.anc == below, v.e1.chosen
        && v.e1.anc == below, v.e2.chosen && v.e2.anc == below, v.e3.chosen && v.e3.anc == below,
        v.e4.chosen && v.e4.anc == below);
}

/// The skipped-end bookkeeping on one slot.
pub proof fn lemma_mend_skip_slot(s: WatchedState, tag: u8, b: u8, anc: u8, tree: u8)
    requires
        is_bit(b),
    ensures
        ({
            let p = mend_plan(s, tag);
            mslot(mend_skip(s, tag), b, anc, tree) == kskip_slot(mslot(s, b, anc, tree),
                p.skipped && s.cell & b == 0, p.below & b != 0, p.wild_slots & b != 0)
        }),
{
    let p = mend_plan(s, tag);
    let sm: u8 = if p.skipped { 0xFFu8 } else { 0u8 };
    let (ch, ce, va, it, ac) = (s.chosen, s.cell, s.valid, s.interior, s.active);
    let c2 = ch & !ce;
    assert(ch & va & !(it & !ac) & !ce == c2 & va & !(it & !ac) && ((c2 & b != 0) == (ch & b != 0
        && ce & b == 0))) by (bit_vector)
        requires
            c2 == ch & !ce,
            b == 1 || b == 2 || b == 4 || b == 8 || b == 16 || b == 32,
    ;
    lemma_skip_bits(s.maybe_disabled, c2, s.valid, s.interior, s.active, s.since_write,
        s.after_write, s.initialized, p.below, p.wild_slots, sm, b);
}

/// The skipped-end bookkeeping on the view.
#[verifier::spinoff_prover]
pub proof fn lemma_mend_skip(s: WatchedState, tag: u8)
    requires
        minv(s),
    ensures
        mview(mend_skip(s, tag)) == kend_skip(mview(s), tag),
        minv(mend_skip(s, tag)),
        mend_skip(s, tag).chosen == s.chosen,
{
    hide(mslot);
    hide(kskip_slot);
    hide(mend_plan);
    hide(kend_plan);
    lemma_mend_plan(s, tag);
    let p = mend_plan(s, tag);
    let sm: u8 = if p.skipped { 0xFFu8 } else { 0u8 };
    let (ch, ce, va, it, ac) = (s.chosen, s.cell, s.valid, s.interior, s.active);
    let c2 = ch & !ce;
    assert(ch & va & !(it & !ac) & !ce == c2 & va & !(it & !ac) && (ch < 64 ==> c2 < 64))
        by (bit_vector)
        requires
            c2 == ch & !ce,
    ;
    lemma_skip_lt(s.maybe_disabled, c2, s.valid, s.interior, s.active, s.since_write,
        s.after_write, s.initialized, p.below, p.wild_slots, sm);
    lemma_mview_basic(s);
    lemma_mend_skip_slot(s, tag, 1, s.anc_w, s.tree_w);
    lemma_mend_skip_slot(s, tag, 2, s.anc_t, s.tree_t);
    lemma_mend_skip_slot(s, tag, 4, s.anc_e1, s.tree_e1);
    lemma_mend_skip_slot(s, tag, 8, s.anc_e2, s.tree_e2);
    lemma_mend_skip_slot(s, tag, 16, s.anc_e3, s.tree_e3);
    lemma_mend_skip_slot(s, tag, 32, s.anc_e4, s.tree_e4);
}

/// The protector end access on the view.
#[verifier::spinoff_prover]
pub proof fn lemma_mend_acc(s: WatchedState, tag: u8)
    requires
        minv(s),
    ensures
        ({
            let s1 = mend_skip(s, tag);
            let a = mend_acc(s, s1, tag);
            let c = kend_acc(mview(s), mview(s1), tag);
            &&& a.applies == c.applies && a.is_write == c.is_write && a.anc == c.anc
            &&& a.in_wild_tree == c.in_wild_tree && a.many == c.many
            &&& a.descendants == c.descendants && a.skip == c.skip && a.go == c.go
            &&& a.local == c.local && a.foreign == c.foreign
        }),
{
    hide(mend_skip);
    hide(mview);
    lemma_mend_plan(s, tag);
    lemma_mend_skip(s, tag);
    let s1 = mend_skip(s, tag);
    lemma_mview_flags(s1);
    let p = mend_plan(s, tag);
    let bit = p.ends & 3u8;
    lemma_andnot_bits(s1.protected, s1.initialized, 1);
    lemma_andnot_bits(s1.protected & s1.initialized, s1.valid, 1);
    lemma_andnot_bits(s1.protected, s1.initialized, 2);
    lemma_andnot_bits(s1.protected & s1.initialized, s1.valid, 2);
    lemma_andnot_bits(s1.active, s1.frozen, 1);
    lemma_andnot_bits(s1.active, s1.frozen, 2);
    lemma_mholders(s1, bit);
    lemma_mview_masks(s1);
    let v1 = mview(s1);
    lemma_m6_bit(v1.w.chosen && v1.w.anc & bit != 0, v1.t.chosen && v1.t.anc & bit != 0,
        v1.e1.chosen && v1.e1.anc & bit != 0, v1.e2.chosen && v1.e2.anc & bit != 0, v1.e3.chosen
        && v1.e3.anc & bit != 0, v1.e4.chosen && v1.e4.anc & bit != 0);
    let h = mholders_fn(s1, bit);
    let x = s1.exposed;
    let ce = s1.cexposed;
    let ends = p.ends;
    assert(((((h & !(ends & 3u8)) | (ends & 3u8)) & (x | ce)) == (((h & !(ends & 3u8)) | (ends
        & 3u8)) & ((x & 63) | ce)))) by (bit_vector)
        requires
            h < 64,
    ;
    lemma_mview_basic(s1);
    let mine = ((h & !bit) | bit) & (x | ce);
    lemma_mskipped(s1, mine);
}

/// The end of the protectors on one slot.
pub proof fn lemma_munprotect_slot(s: WatchedState, ends: u8, b: u8, anc: u8, tree: u8)
    requires
        is_bit(b),
    ensures
        mslot(WatchedState {
            protected: s.protected & !ends,
            strong: s.strong & !ends,
            conflicted: s.conflicted & !ends,
            ..s
        }, b, anc, tree) == unprotect_fn(mslot(s, b, anc, tree), ends & b != 0),
{
    lemma_andnot_bits(s.protected, ends, b);
    lemma_andnot_bits(s.strong, ends, b);
    lemma_andnot_bits(s.conflicted, ends, b);
}

/// `watched_end_protector` on the masks is `kend` on the view.
#[verifier::spinoff_prover]
pub proof fn lemma_mend(s: WatchedState, tag: u8)
    requires
        minv(s),
    ensures
        mend_fn(s, tag).0 == kend(mview(s), tag).0,
        mview(mend_fn(s, tag).1) == kend(mview(s), tag).1,
        minv(mend_fn(s, tag).1),
{
    hide(mapply_fn);
    hide(kapply);
    hide(mend_skip);
    hide(kend_skip);
    hide(mend_acc);
    hide(kend_acc);
    hide(mend_plan);
    hide(kend_plan);
    hide(mslot);
    hide(unprotect_fn);
    lemma_mview_flags(s);
    if s.lost {
        return;
    }
    lemma_mend_plan(s, tag);
    lemma_mend_skip(s, tag);
    lemma_mend_acc(s, tag);
    let s1 = mend_skip(s, tag);
    let a = mend_acc(s, s1, tag);
    lemma_mapply(s1, a.local, a.foreign, a.go && a.is_write);
    lemma_mapply_inv(s1, a.local, a.foreign, a.go && a.is_write);
    let r = mapply_fn(s1, a.local, a.foreign, a.go && a.is_write);
    let ends = mend_plan(s, tag).ends;
    lemma_munprotect_slot(r.1, ends, 1, r.1.anc_w, r.1.tree_w);
    lemma_munprotect_slot(r.1, ends, 2, r.1.anc_t, r.1.tree_t);
    lemma_munprotect_slot(r.1, ends, 4, r.1.anc_e1, r.1.tree_e1);
    lemma_munprotect_slot(r.1, ends, 8, r.1.anc_e2, r.1.tree_e2);
    lemma_munprotect_slot(r.1, ends, 16, r.1.anc_e3, r.1.tree_e3);
    lemma_munprotect_slot(r.1, ends, 32, r.1.anc_e4, r.1.tree_e4);
}

// =============================================================================================
// Retags, loops and initialization on the view
// =============================================================================================

/// The retag's plan on the view.
#[verifier::spinoff_prover]
pub proof fn lemma_mnb_plan(s0: WatchedState, parent: u8, in_object: bool, covers: bool,
    in_cell: bool, freeze: bool, is_shared: bool, is_protected: bool, choice: u8, may_wild: bool)
    requires
        minv(s0),
    ensures
        ({
            let p = mnb_plan(s0, parent, in_object, covers, in_cell, freeze, is_shared,
                is_protected, choice, may_wild);
            let q = knb_plan(mview(s0), parent, in_object, covers, in_cell, freeze, is_shared,
                is_protected, choice, may_wild);
            &&& p.wild == q.wild && p.other == q.other && p.unknown == q.unknown
            &&& p.is_cell == q.is_cell && p.new_tree == q.new_tree && p.tree_full == q.tree_full
            &&& p.fresh == q.fresh && p.fresh_ref == q.fresh_ref && p.grow == q.grow
            &&& p.below == q.below && p.tree == q.tree
            &&& p.pick_w == q.pick_w && p.pick_t == q.pick_t && p.pick_e1 == q.pick_e1
            &&& p.pick_e2 == q.pick_e2 && p.pick_e3 == q.pick_e3 && p.pick_e4 == q.pick_e4
            &&& p.picked == q.picked && p.anc == q.anc && p.interior == q.interior
            &&& p.picked < 64
            &&& (p.picked & 1 != 0) == p.pick_w && (p.picked & 2 != 0) == p.pick_t
            &&& (p.picked & 4 != 0) == p.pick_e1 && (p.picked & 8 != 0) == p.pick_e2
            &&& (p.picked & 16 != 0) == p.pick_e3 && (p.picked & 32 != 0) == p.pick_e4
        }),
{
    hide(mview);
    lemma_mview_flags(s0);
    lemma_mpaths(s0, 0, parent, 0);
    lemma_mb_not(s0.chosen, 1);
    lemma_mb_not(s0.chosen, 2);
    lemma_mb_not(s0.chosen, 4);
    lemma_mb_not(s0.chosen, 8);
    lemma_mb_not(s0.chosen, 16);
    lemma_mb_not(s0.chosen, 32);
    let p = mnb_plan(s0, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
        choice, may_wild);
    let q = knb_plan(mview(s0), parent, in_object, covers, in_cell, freeze, is_shared,
        is_protected, choice, may_wild);
    lemma_m6_casts0(p.pick_w, p.pick_t, p.pick_e1, p.pick_e2, p.pick_e3, p.pick_e4);
    lemma_m6_bit(p.pick_w, p.pick_t, p.pick_e1, p.pick_e2, p.pick_e3, p.pick_e4);
    assert(p.fresh == q.fresh);
    assert(p.tree == q.tree);
    assert(p.pick_w == q.pick_w);
    assert(p.pick_t == q.pick_t);
    assert(p.pick_e1 == q.pick_e1);
    assert(p.pick_e2 == q.pick_e2);
    assert(p.pick_e3 == q.pick_e3);
    assert(p.pick_e4 == q.pick_e4);
    assert(p.picked == q.picked);
}

/// The fill on one slot.
pub proof fn lemma_mnb_slot(s0: WatchedState, s: WatchedState, p: MNbPlan, covers: bool,
    is_shared: bool, is_protected: bool, is_strong: bool, b: u8, pick: bool, anc0: u8, tree0: u8,
    anc1: u8, tree1: u8)
    requires
        is_bit(b),
        mnb_masks1(s0, s, p, is_shared),
        mnb_masks2(s0, s, p, covers, is_protected, is_strong),
        pick == (p.picked & b != 0),
        anc1 == (if pick { p.anc } else { anc0 }),
        tree1 == (if pick { p.tree } else { tree0 }),
    ensures
        mslot(s, b, anc1, tree1) == fill_fn(mslot(s0, b, anc0, tree0), pick, p.anc, p.tree, covers
            && !p.is_cell, p.interior, is_shared && !p.is_cell, is_protected && !p.is_cell,
            is_strong, s0.any_write),
{
    reveal(fill_fn);
    let pk = p.picked;
    let shared_m: u8 = if is_shared && !p.is_cell { 0xFFu8 } else { 0u8 };
    let interior_m: u8 = if p.interior { 0xFFu8 } else { 0u8 };
    let protected_m: u8 = if is_protected && !p.is_cell { 0xFFu8 } else { 0u8 };
    let strong_m: u8 = if is_protected && is_strong && !p.is_cell { 0xFFu8 } else { 0u8 };
    let covers_m: u8 = if covers && !p.is_cell { 0xFFu8 } else { 0u8 };
    let after_m: u8 = if s0.any_write { 0xFFu8 } else { 0u8 };
    lemma_fill_bits(s0.chosen, pk, 0, b);
    lemma_fill_bits(s0.valid, pk, 0, b);
    lemma_fill_bits(s0.active, pk, 0, b);
    lemma_fill_bits(s0.frozen, pk, shared_m, b);
    lemma_fill_bits(s0.conflicted, pk, 0, b);
    lemma_fill_bits(s0.interior, pk, interior_m, b);
    lemma_fill_bits(s0.protected, pk, protected_m, b);
    lemma_fill_bits(s0.strong, pk, strong_m, b);
    lemma_fill_bits(s0.initialized, pk, covers_m, b);
    lemma_fill_bits(s0.exposed, pk, 0, b);
    lemma_fill_bits(s0.maybe_disabled, pk, 0, b);
    lemma_fill_bits(s0.since_write, pk, 0, b);
    lemma_fill_bits(s0.after_write, pk, after_m, b);
}

/// The view's slots.
pub proof fn lemma_mview_slots(s: WatchedState)
    ensures
        mview(s).w == mslot(s, 1u8, s.anc_w, s.tree_w),
        mview(s).t == mslot(s, 2u8, s.anc_t, s.tree_t),
        mview(s).e1 == mslot(s, 4u8, s.anc_e1, s.tree_e1),
        mview(s).e2 == mslot(s, 8u8, s.anc_e2, s.tree_e2),
        mview(s).e3 == mslot(s, 16u8, s.anc_e3, s.tree_e3),
        mview(s).e4 == mslot(s, 32u8, s.anc_e4, s.tree_e4),
{
    hide(mslot);
}

/// The slots after `watched_new_borrow_hint`.
#[verifier::spinoff_prover]
pub proof fn lemma_mnb_slots(s0: WatchedState, s: WatchedState, p: MNbPlan, q: KNbPlan,
    covers: bool, is_shared: bool, is_protected: bool, is_strong: bool)
    requires
        mnb_masks1(s0, s, p, is_shared),
        mnb_masks2(s0, s, p, covers, is_protected, is_strong),
        mnb_slots(s0, s, p),
        (p.picked & 1 != 0) == p.pick_w && (p.picked & 2 != 0) == p.pick_t,
        (p.picked & 4 != 0) == p.pick_e1 && (p.picked & 8 != 0) == p.pick_e2,
        (p.picked & 16 != 0) == p.pick_e3 && (p.picked & 32 != 0) == p.pick_e4,
        p.pick_w == q.pick_w && p.pick_t == q.pick_t && p.pick_e1 == q.pick_e1,
        p.pick_e2 == q.pick_e2 && p.pick_e3 == q.pick_e3 && p.pick_e4 == q.pick_e4,
        p.anc == q.anc && p.tree == q.tree && p.interior == q.interior,
        p.is_cell == q.is_cell,
    ensures
        ({
            let v0 = mview(s0);
            let v = mview(s);
            let a = v0.any_write;
            let cv = covers && !q.is_cell;
            let sh = is_shared && !q.is_cell;
            let pr = is_protected && !q.is_cell;
            &&& v.w == fill_fn(v0.w, q.pick_w, q.anc, q.tree, cv, q.interior, sh, pr, is_strong, a)
            &&& v.t == fill_fn(v0.t, q.pick_t, q.anc, q.tree, cv, q.interior, sh, pr, is_strong, a)
            &&& v.e1 == fill_fn(v0.e1, q.pick_e1, q.anc, q.tree, cv, q.interior, sh, pr, is_strong,
                a)
            &&& v.e2 == fill_fn(v0.e2, q.pick_e2, q.anc, q.tree, cv, q.interior, sh, pr, is_strong,
                a)
            &&& v.e3 == fill_fn(v0.e3, q.pick_e3, q.anc, q.tree, cv, q.interior, sh, pr, is_strong,
                a)
            &&& v.e4 == fill_fn(v0.e4, q.pick_e4, q.anc, q.tree, cv, q.interior, sh, pr, is_strong,
                a)
        }),
{
    hide(mslot);
    hide(mview);
    hide(mnb_masks1);
    hide(mnb_masks2);
    lemma_mview_slots(s0);
    lemma_mview_slots(s);
    lemma_mview_basic(s0);
    lemma_mnb_slot(s0, s, p, covers, is_shared, is_protected, is_strong, 1, p.pick_w, s0.anc_w,
        s0.tree_w, s.anc_w, s.tree_w);
    lemma_mnb_slot(s0, s, p, covers, is_shared, is_protected, is_strong, 2, p.pick_t, s0.anc_t,
        s0.tree_t, s.anc_t, s.tree_t);
    lemma_mnb_slot(s0, s, p, covers, is_shared, is_protected, is_strong, 4, p.pick_e1, s0.anc_e1,
        s0.tree_e1, s.anc_e1, s.tree_e1);
    lemma_mnb_slot(s0, s, p, covers, is_shared, is_protected, is_strong, 8, p.pick_e2, s0.anc_e2,
        s0.tree_e2, s.anc_e2, s.tree_e2);
    lemma_mnb_slot(s0, s, p, covers, is_shared, is_protected, is_strong, 16, p.pick_e3,
        s0.anc_e3, s0.tree_e3, s.anc_e3, s.tree_e3);
    lemma_mnb_slot(s0, s, p, covers, is_shared, is_protected, is_strong, 32, p.pick_e4,
        s0.anc_e4, s0.tree_e4, s.anc_e4, s.tree_e4);
}

/// The state after `watched_new_borrow_hint` on the view.
/// The lost flag after `watched_new_borrow_hint` on the view.
pub proof fn lemma_mnb_lost(s0: WatchedState, s: WatchedState, p: MNbPlan, q: KNbPlan,
    is_protected: bool)
    requires
        mnb_lost(s0, s, p, is_protected),
        p.tree_full == q.tree_full && p.is_cell == q.is_cell,
    ensures
        s.lost == (s0.lost || (q.tree_full && is_protected && !q.is_cell)),
{
}

/// The slots of `knb_state`.
pub proof fn lemma_knb_state_slots(v0: KState, parent: u8, in_object: bool, covers: bool,
    in_cell: bool, freeze: bool, is_shared: bool, is_protected: bool, is_strong: bool, choice: u8,
    may_wild: bool)
    ensures
        ({
            let k = knb_state(v0, parent, in_object, covers, in_cell, freeze, is_shared,
                is_protected, is_strong, choice, may_wild);
            let q = knb_plan(v0, parent, in_object, covers, in_cell, freeze, is_shared,
                is_protected, choice, may_wild);
            let a = v0.any_write;
            let cv = covers && !q.is_cell;
            let sh = is_shared && !q.is_cell;
            let pr = is_protected && !q.is_cell;
            &&& k.w == fill_fn(v0.w, q.pick_w, q.anc, q.tree, cv, q.interior, sh, pr, is_strong, a)
            &&& k.t == fill_fn(v0.t, q.pick_t, q.anc, q.tree, cv, q.interior, sh, pr, is_strong, a)
            &&& k.e1 == fill_fn(v0.e1, q.pick_e1, q.anc, q.tree, cv, q.interior, sh, pr, is_strong,
                a)
            &&& k.e2 == fill_fn(v0.e2, q.pick_e2, q.anc, q.tree, cv, q.interior, sh, pr, is_strong,
                a)
            &&& k.e3 == fill_fn(v0.e3, q.pick_e3, q.anc, q.tree, cv, q.interior, sh, pr, is_strong,
                a)
            &&& k.e4 == fill_fn(v0.e4, q.pick_e4, q.anc, q.tree, cv, q.interior, sh, pr, is_strong,
                a)
        }),
{
    hide(knb_plan);
}

/// The slots after `watched_new_borrow_hint` on the view.
#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
pub proof fn lemma_mnb_state_slots(s0: WatchedState, s: WatchedState, p: MNbPlan, parent: u8,
    in_object: bool, covers: bool, in_cell: bool, freeze: bool, is_shared: bool,
    is_protected: bool, is_strong: bool, choice: u8, may_wild: bool)
    requires
        minv(s0),
        p == mnb_plan(s0, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
            choice, may_wild),
        mnb_masks1(s0, s, p, is_shared),
        mnb_masks2(s0, s, p, covers, is_protected, is_strong),
        mnb_slots(s0, s, p),
        mnb_counts(s0, s, p),
        mnb_rest(s0, s),
        mnb_lost(s0, s, p, is_protected),
    ensures
        ({
            let v = mview(s);
            let k = knb_state(mview(s0), parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
            is_strong, choice, may_wild);
            v.w == k.w && v.t == k.t && v.e1 == k.e1 && v.e2 == k.e2 && v.e3 == k.e3 && v.e4 == k.e4
        }),
{
    hide(knb_state);
    hide(mslot);
    hide(mview);
    hide(mnb_plan);
    hide(knb_plan);
    hide(mnb_masks1);
    hide(mnb_masks2);
    hide(mnb_slots);
    hide(mnb_lost);
    lemma_mnb_plan(s0, parent, in_object, covers, in_cell, freeze, is_shared, is_protected, choice,
        may_wild);
    let q = knb_plan(mview(s0), parent, in_object, covers, in_cell, freeze, is_shared,
        is_protected, choice, may_wild);
    lemma_mnb_slots(s0, s, p, q, covers, is_shared, is_protected, is_strong);
    lemma_knb_state_slots(mview(s0), parent, in_object, covers, in_cell, freeze, is_shared,
        is_protected, is_strong, choice, may_wild);
}

/// The fields of `knb_state` that the slots and the trees do not change.
pub proof fn lemma_knb_state_fields(v0: KState, parent: u8, in_object: bool, covers: bool,
    in_cell: bool, freeze: bool, is_shared: bool, is_protected: bool, is_strong: bool, choice: u8,
    may_wild: bool)
    ensures
        ({
            let k = knb_state(v0, parent, in_object, covers, in_cell, freeze, is_shared,
                is_protected, is_strong, choice, may_wild);
            let q = knb_plan(v0, parent, in_object, covers, in_cell, freeze, is_shared,
                is_protected, choice, may_wild);
            &&& k.tracked_object_id == v0.tracked_object_id && k.tracked_offset == v0.tracked_offset
            &&& k.expose_slots == v0.expose_slots && k.any_write == v0.any_write
            &&& k.root_exposed == v0.root_exposed && k.unknown_exposed == v0.unknown_exposed
            &&& k.exposed_values == v0.exposed_values && k.many_exposed == v0.many_exposed
            &&& k.lost == (v0.lost || (q.tree_full && is_protected && !q.is_cell))
            &&& k.cell == (q.picked & (if q.is_cell { 0xFFu8 } else { 0u8 })) | (!q.picked & v0.cell)
            &&& k.cexposed == v0.cexposed & !q.picked
        }),
{
    hide(knb_plan);
}

/// The fields other than the slots and the trees after `watched_new_borrow_hint` on the view.
#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
pub proof fn lemma_mnb_state_rest(s0: WatchedState, s: WatchedState, p: MNbPlan, parent: u8,
    in_object: bool, covers: bool, in_cell: bool, freeze: bool, is_shared: bool,
    is_protected: bool, is_strong: bool, choice: u8, may_wild: bool)
    requires
        minv(s0),
        p == mnb_plan(s0, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
            choice, may_wild),
        mnb_rest(s0, s),
        mnb_lost(s0, s, p, is_protected),
        mnb_masks2(s0, s, p, covers, is_protected, is_strong),
    ensures
        ({
            let v = mview(s);
            let k = knb_state(mview(s0), parent, in_object, covers, in_cell, freeze, is_shared,
                is_protected, is_strong, choice, may_wild);
            &&& v.tracked_object_id == k.tracked_object_id && v.tracked_offset == k.tracked_offset
            &&& v.expose_slots == k.expose_slots && v.any_write == k.any_write
            &&& v.root_exposed == k.root_exposed && v.unknown_exposed == k.unknown_exposed
            &&& v.exposed_values == k.exposed_values && v.many_exposed == k.many_exposed
            &&& v.lost == k.lost
            &&& v.cell == k.cell && v.cexposed == k.cexposed
        }),
{
    hide(mslot);
    hide(mview);
    hide(mnb_plan);
    hide(knb_plan);
    hide(knb_state);
    hide(mnb_lost);
    lemma_mnb_plan(s0, parent, in_object, covers, in_cell, freeze, is_shared, is_protected, choice,
        may_wild);
    let q = knb_plan(mview(s0), parent, in_object, covers, in_cell, freeze, is_shared,
        is_protected, choice, may_wild);
    lemma_mnb_lost(s0, s, p, q, is_protected);
    lemma_knb_state_fields(mview(s0), parent, in_object, covers, in_cell, freeze, is_shared,
        is_protected, is_strong, choice, may_wild);
    lemma_mview_basic(s0);
    lemma_mview_basic(s);
}

/// `tree_count`, `tree_older` after `watched_new_borrow_hint` on the view.
#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
pub proof fn lemma_mnb_state_trees(s0: WatchedState, s: WatchedState, p: MNbPlan, parent: u8,
    in_object: bool, covers: bool, in_cell: bool, freeze: bool, is_shared: bool,
    is_protected: bool, is_strong: bool, choice: u8, may_wild: bool)
    requires
        minv(s0),
        p == mnb_plan(s0, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
            choice, may_wild),
        mnb_masks1(s0, s, p, is_shared),
        mnb_masks2(s0, s, p, covers, is_protected, is_strong),
        mnb_slots(s0, s, p),
        mnb_counts(s0, s, p),
        mnb_rest(s0, s),
        mnb_lost(s0, s, p, is_protected),
    ensures
        ({
            let v = mview(s);
            let k = knb_state(mview(s0), parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
            is_strong, choice, may_wild);
            v.tree_count == k.tree_count && v.tree_older == k.tree_older
        }),
{
    hide(mslot);
    hide(mview);
    hide(mnb_plan);
    hide(knb_plan);
    hide(mnb_masks1);
    hide(mnb_masks2);
    hide(mnb_slots);
    hide(mnb_lost);
    lemma_mnb_plan(s0, parent, in_object, covers, in_cell, freeze, is_shared, is_protected, choice,
        may_wild);
    let q = knb_plan(mview(s0), parent, in_object, covers, in_cell, freeze, is_shared,
        is_protected, choice, may_wild);
    lemma_mnb_lost(s0, s, p, q, is_protected);
    lemma_mnb_slots(s0, s, p, q, covers, is_shared, is_protected, is_strong);
    lemma_mview_basic(s0);
    lemma_mview_basic(s);
    lemma_mview_masks(s0);
    let k = knb_state(mview(s0), parent, in_object, covers, in_cell, freeze, is_shared,
        is_protected, is_strong, choice, may_wild);
}

pub proof fn lemma_mnb_state(s0: WatchedState, s: WatchedState, p: MNbPlan, parent: u8,
    in_object: bool, covers: bool, in_cell: bool, freeze: bool, is_shared: bool,
    is_protected: bool, is_strong: bool, choice: u8, may_wild: bool)
    requires
        minv(s0),
        p == mnb_plan(s0, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
            choice, may_wild),
        mnb_masks1(s0, s, p, is_shared),
        mnb_masks2(s0, s, p, covers, is_protected, is_strong),
        mnb_slots(s0, s, p),
        mnb_counts(s0, s, p),
        mnb_rest(s0, s),
        mnb_lost(s0, s, p, is_protected),
    ensures
        mview(s) == knb_state(mview(s0), parent, in_object, covers, in_cell, freeze, is_shared,
            is_protected, is_strong, choice, may_wild),
{
    hide(mview);
    hide(knb_state);
    lemma_mnb_state_slots(s0, s, p, parent, in_object, covers, in_cell, freeze, is_shared,
        is_protected, is_strong, choice, may_wild);
    lemma_mnb_state_rest(s0, s, p, parent, in_object, covers, in_cell, freeze, is_shared,
        is_protected, is_strong, choice, may_wild);
    lemma_mnb_state_trees(s0, s, p, parent, in_object, covers, in_cell, freeze, is_shared,
        is_protected, is_strong, choice, may_wild);
}

/// The tag `watched_new_borrow_hint` returns on the view.
#[verifier::spinoff_prover]
pub proof fn lemma_mnb_tag(s0: WatchedState, p: MNbPlan, parent: u8, in_object: bool,
    covers: bool, in_cell: bool, freeze: bool, is_shared: bool, is_protected: bool, choice: u8,
    may_wild: bool)
    requires
        minv(s0),
        p == mnb_plan(s0, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
            choice, may_wild),
    ensures
        mnb_tag(s0, parent, p) == knb_tag(mview(s0), parent, in_object, covers, in_cell, freeze,
            is_shared, is_protected, choice, may_wild),
{
    hide(mview);
    hide(mnb_plan);
    hide(knb_plan);
    lemma_mnb_plan(s0, parent, in_object, covers, in_cell, freeze, is_shared, is_protected, choice,
        may_wild);
}

/// `watched_new_borrow_hint` on the masks is `knb_state`, `knb_tag` on the view.
pub proof fn lemma_mnb(s0: WatchedState, s: WatchedState, parent: u8, in_object: bool,
    covers: bool, in_cell: bool, freeze: bool, is_shared: bool, is_protected: bool,
    is_strong: bool, choice: u8, may_wild: bool, r: u8)
    requires
        minv(s0),
        mnb_rel(s0, s, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
            is_strong, choice, may_wild, r),
    ensures
        mview(s) == knb_state(mview(s0), parent, in_object, covers, in_cell, freeze, is_shared,
            is_protected, is_strong, choice, may_wild),
        r == knb_tag(mview(s0), parent, in_object, covers, in_cell, freeze, is_shared,
            is_protected, choice, may_wild),
        minv(s),
{
    hide(mview);
    hide(mnb_plan);
    hide(knb_plan);
    hide(knb_state);
    hide(knb_tag);
    hide(mnb_slots);
    hide(mnb_counts);
    hide(mnb_rest);
    hide(mnb_tag);
    let p = mnb_plan(s0, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
        choice, may_wild);
    lemma_mnb_state(s0, s, p, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
        is_strong, choice, may_wild);
    lemma_mnb_tag(s0, p, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
        choice, may_wild);
    lemma_mnb_plan(s0, parent, in_object, covers, in_cell, freeze, is_shared, is_protected, choice,
        may_wild);
    lemma_or_lt(s0.chosen, p.picked);
    lemma_and_lt(s0.maybe_disabled, !p.picked);
}

/// The head on one slot.
pub proof fn lemma_mhead_slot(e: WatchedState, h: WatchedState, common: u8, writers: u8,
    may_activate: u8, inits: u8, v_valid: u8, v_active: u8, v_frozen: u8, v_conflicted: u8,
    v_initialized: u8, v_unknown_exposed: bool, b: u8, anc: u8, tree: u8)
    requires
        is_bit(b),
        h == mhead_fn(e, common, writers, may_activate, inits, v_valid, v_active, v_frozen,
            v_conflicted, v_initialized, v_unknown_exposed).1,
    ensures
        mslot(h, b, anc, tree) == khead_slot(mslot(e, b, anc, tree), common & b != 0, writers & b
            != 0, may_activate & b != 0, inits & b != 0, v_valid & b != 0, v_active & b != 0,
            v_frozen & b != 0, v_conflicted & b != 0, v_initialized & b != 0),
        (mhead_fn(e, common, writers, may_activate, inits, v_valid, v_active, v_frozen,
            v_conflicted, v_initialized, v_unknown_exposed).0 ==> khead_ok(mslot(e, b, anc, tree),
            mslot(h, b, anc, tree))),
{
    let vi = v_initialized & (inits | !e.protected);
    lemma_head_bits(e.chosen, e.valid, e.active, e.frozen, e.conflicted, e.protected,
        e.initialized, e.interior, common, writers, may_activate, inits, v_valid, v_active, v_frozen,
        v_conflicted, vi, b);
    lemma_vinit_bit(v_initialized, inits, e.protected, b);
    let keep = e.chosen;
    let na = keep & (e.active | (v_active & may_activate));
    let nf = keep & (e.frozen | (v_frozen & !common));
    let nc = keep & (e.conflicted | (v_conflicted & e.protected & !common));
    let ni = keep & (e.initialized | vi);
    let x = (nf & !e.frozen & !na) | (nf & e.interior & !na) | (nc & (na | nf)) | (na & !ni);
    assert(x == 0 ==> x & b == 0) by (bit_vector);
}

/// Bit `b` of the head's initialization choices: the choice where the slot may become
/// initialized (in `inits`, or unprotected).
pub proof fn lemma_vinit_bit(vi: u8, inits: u8, protected: u8, b: u8)
    requires
        is_bit(b),
    ensures
        ((vi & (inits | !protected)) & b != 0) == (vi & b != 0 && (inits & b != 0 || !(protected
            & b != 0))),
{
    assert(((vi & (inits | !protected)) & b != 0) == (vi & b != 0 && (inits & b != 0 || !(protected
        & b != 0)))) by (bit_vector)
        requires
            b == 1 || b == 2 || b == 4 || b == 8 || b == 16 || b == 32,
    ;
}

/// The head's check is the six slots' checks.
pub proof fn lemma_mhead_ok(e: WatchedState, common: u8, writers: u8, may_activate: u8,
    inits: u8, v_valid: u8, v_active: u8, v_frozen: u8, v_conflicted: u8, v_initialized: u8,
    v_unknown_exposed: bool)
    requires
        minv(e),
    ensures
        ({
            let r = mhead_fn(e, common, writers, may_activate, inits, v_valid, v_active, v_frozen,
                v_conflicted, v_initialized, v_unknown_exposed);
            r.0 == khead_result(mview(e), mview(r.1))
        }),
{
    let vi = v_initialized & (inits | !e.protected);
    let keep = e.chosen;
    let na = keep & (e.active | (v_active & may_activate));
    let nf = keep & (e.frozen | (v_frozen & !common));
    let nc = keep & (e.conflicted | (v_conflicted & e.protected & !common));
    let ni = keep & (e.initialized | vi);
    let x = (nf & !e.frozen & !na) | (nf & e.interior & !na) | (nc & (na | nf)) | (na & !ni);
    lemma_head_lt(e.chosen, e.valid, e.active, e.frozen, e.conflicted, e.protected,
        e.initialized, e.interior, common, may_activate, inits, v_active, v_frozen, v_conflicted, vi);
    lemma_zero6(x);
    lemma_head_bits(e.chosen, e.valid, e.active, e.frozen, e.conflicted, e.protected,
        e.initialized, e.interior, common, writers, may_activate, inits, v_valid, v_active, v_frozen,
        v_conflicted, vi, 1);
    lemma_head_bits(e.chosen, e.valid, e.active, e.frozen, e.conflicted, e.protected,
        e.initialized, e.interior, common, writers, may_activate, inits, v_valid, v_active, v_frozen,
        v_conflicted, vi, 2);
    lemma_head_bits(e.chosen, e.valid, e.active, e.frozen, e.conflicted, e.protected,
        e.initialized, e.interior, common, writers, may_activate, inits, v_valid, v_active, v_frozen,
        v_conflicted, vi, 4);
    lemma_head_bits(e.chosen, e.valid, e.active, e.frozen, e.conflicted, e.protected,
        e.initialized, e.interior, common, writers, may_activate, inits, v_valid, v_active, v_frozen,
        v_conflicted, vi, 8);
    lemma_head_bits(e.chosen, e.valid, e.active, e.frozen, e.conflicted, e.protected,
        e.initialized, e.interior, common, writers, may_activate, inits, v_valid, v_active, v_frozen,
        v_conflicted, vi, 16);
    lemma_head_bits(e.chosen, e.valid, e.active, e.frozen, e.conflicted, e.protected,
        e.initialized, e.interior, common, writers, may_activate, inits, v_valid, v_active, v_frozen,
        v_conflicted, vi, 32);
}

/// `watched_loop_head` on the masks is `khead` on the view.
#[verifier::spinoff_prover]
pub proof fn lemma_mhead(e: WatchedState, common: u8, writers: u8, may_activate: u8, inits: u8,
    v_valid: u8, v_active: u8, v_frozen: u8, v_conflicted: u8, v_initialized: u8,
    v_unknown_exposed: bool)
    requires
        minv(e),
    ensures
        ({
            let r = mhead_fn(e, common, writers, may_activate, inits, v_valid, v_active, v_frozen,
                v_conflicted, v_initialized, v_unknown_exposed);
            let h = khead(mview(e), common, writers, may_activate, inits, v_valid, v_active, v_frozen,
                v_conflicted, v_initialized, v_unknown_exposed);
            &&& mview(r.1) == h
            &&& r.0 == khead_result(mview(e), h)
            &&& minv(r.1)
        }),
{
    hide(mslot);
    hide(khead_slot);
    hide(mhead_fn);
    hide(khead_result);
    lemma_mhead_ok(e, common, writers, may_activate, inits, v_valid, v_active, v_frozen, v_conflicted,
        v_initialized, v_unknown_exposed);
    let r = mhead_fn(e, common, writers, may_activate, inits, v_valid, v_active, v_frozen, v_conflicted,
        v_initialized, v_unknown_exposed);
    let h = r.1;
    lemma_mhead_slot(e, h, common, writers, may_activate, inits, v_valid, v_active, v_frozen,
        v_conflicted, v_initialized, v_unknown_exposed, 1, e.anc_w, e.tree_w);
    lemma_mhead_slot(e, h, common, writers, may_activate, inits, v_valid, v_active, v_frozen,
        v_conflicted, v_initialized, v_unknown_exposed, 2, e.anc_t, e.tree_t);
    lemma_mhead_slot(e, h, common, writers, may_activate, inits, v_valid, v_active, v_frozen,
        v_conflicted, v_initialized, v_unknown_exposed, 4, e.anc_e1, e.tree_e1);
    lemma_mhead_slot(e, h, common, writers, may_activate, inits, v_valid, v_active, v_frozen,
        v_conflicted, v_initialized, v_unknown_exposed, 8, e.anc_e2, e.tree_e2);
    lemma_mhead_slot(e, h, common, writers, may_activate, inits, v_valid, v_active, v_frozen,
        v_conflicted, v_initialized, v_unknown_exposed, 16, e.anc_e3, e.tree_e3);
    lemma_mhead_slot(e, h, common, writers, may_activate, inits, v_valid, v_active, v_frozen,
        v_conflicted, v_initialized, v_unknown_exposed, 32, e.anc_e4, e.tree_e4);
    reveal(mhead_fn);
}

/// The mask of the slots whose latch check fails (`watched_loop_latch`).
pub open spec fn mlatch_bad(s: WatchedState, e: WatchedState, common: u8, writers: u8,
    may_activate: u8, inits: u8) -> u8 {
    let x_active = s.valid & !s.frozen & s.active;
    let x_same_reserved = s.valid & !s.frozen & !s.active & !(s.conflicted ^ e.conflicted) & !(
    s.interior ^ e.interior);
    let keep = (!e.valid & !s.valid) | (e.valid & e.frozen & s.valid & s.frozen) | (e.valid
        & !e.frozen & e.active & x_active) | (e.valid & !e.frozen & !e.active & (x_same_reserved
        | (!e.conflicted & x_active)));
    let rim = e.interior & !e.active & !e.frozen & !may_activate;
    let lost = (writers | rim) & e.valid & !s.valid;
    let activated = !may_activate & e.valid & !e.frozen & !e.active & s.valid & (s.frozen
        | s.active);
    let inited = !inits & e.protected & !e.initialized & s.initialized;
    e.chosen & ((common & !keep) | lost | activated | inited)
}

/// `watched_loop_latch`'s check of slot `b` is `klatch_slot` on the view's slot.
#[verifier::spinoff_prover]
pub proof fn lemma_mlatch_slot(s: WatchedState, e: WatchedState, common: u8, writers: u8,
    may_activate: u8, inits: u8, b: u8, sa: u8, st: u8, ea: u8, et: u8)
    requires
        is_bit(b),
    ensures
        (mlatch_bad(s, e, common, writers, may_activate, inits) & b == 0) == klatch_slot(mslot(s, b,
            sa, st), mslot(e, b, ea, et), common & b != 0, writers & b != 0, may_activate & b != 0,
            inits & b != 0),
{
    lemma_latch_bits(s.valid, s.active, s.frozen, s.conflicted, s.interior, e.chosen, e.valid,
        e.active, e.frozen, e.conflicted, e.interior, common, writers, may_activate, inits,
        e.protected, e.initialized, s.initialized, b);
}

/// `watched_loop_latch` on the masks is `klatch` on the view.
#[verifier::spinoff_prover]
pub proof fn lemma_mlatch(s: WatchedState, e: WatchedState, common: u8, writers: u8,
    may_activate: u8, inits: u8)
    requires
        minv(e),
    ensures
        mlatch_fn(s, e, common, writers, may_activate, inits) == klatch(mview(s), mview(e),
            common, writers, may_activate, inits),
{
    hide(klatch_slot);
    hide(mslot);
    let x = mlatch_bad(s, e, common, writers, may_activate, inits);
    let x_active = s.valid & !s.frozen & s.active;
    let x_same_reserved = s.valid & !s.frozen & !s.active & !(s.conflicted ^ e.conflicted) & !(
    s.interior ^ e.interior);
    let keep = (!e.valid & !s.valid) | (e.valid & e.frozen & s.valid & s.frozen) | (e.valid
        & !e.frozen & e.active & x_active) | (e.valid & !e.frozen & !e.active & (x_same_reserved
        | (!e.conflicted & x_active)));
    let rim = e.interior & !e.active & !e.frozen & !may_activate;
    let lost = (writers | rim) & e.valid & !s.valid;
    let activated = !may_activate & e.valid & !e.frozen & !e.active & s.valid & (s.frozen
        | s.active);
    let inited = !inits & e.protected & !e.initialized & s.initialized;
    lemma_and_lt(e.chosen, (common & !keep) | lost | activated | inited);
    lemma_zero6(x);
    lemma_mlatch_slot(s, e, common, writers, may_activate, inits, 1, s.anc_w, s.tree_w, e.anc_w,
        e.tree_w);
    lemma_mlatch_slot(s, e, common, writers, may_activate, inits, 2, s.anc_t, s.tree_t, e.anc_t,
        e.tree_t);
    lemma_mlatch_slot(s, e, common, writers, may_activate, inits, 4, s.anc_e1, s.tree_e1, e.anc_e1,
        e.tree_e1);
    lemma_mlatch_slot(s, e, common, writers, may_activate, inits, 8, s.anc_e2, s.tree_e2, e.anc_e2,
        e.tree_e2);
    lemma_mlatch_slot(s, e, common, writers, may_activate, inits, 16, s.anc_e3, s.tree_e3,
        e.anc_e3, e.tree_e3);
    lemma_mlatch_slot(s, e, common, writers, may_activate, inits, 32, s.anc_e4, s.tree_e4,
        e.anc_e4, e.tree_e4);
    assert(mlatch_fn(s, e, common, writers, may_activate, inits) == ((x == 0) && (e.lost
        || !s.lost)));
}

/// `watched_loop_usable` on the masks is `kusable` on the view.
pub proof fn lemma_musable(s: WatchedState, e: WatchedState, tag: u8, is_write: bool)
    ensures
        musable_fn(s, e, tag, is_write) == kusable(mview(s), mview(e), tag, is_write),
{
    hide(mview);
    lemma_mview_flags(s);
    lemma_mview_flags(e);
    lemma_mpaths(s, 0, tag, 0);
    lemma_andnot_bits(e.protected, e.conflicted, 1);
    lemma_andnot_bits(s.protected, s.conflicted, 1);
}

/// `watched_loop_root_below`, `watched_covers` on the view.
pub proof fn lemma_mroot_below(s: WatchedState, tag: u8)
    ensures
        mroot_below_fn(s, tag) == kroot_below(mview(s), tag),
{
    lemma_mpaths(s, 0, tag, 0);
}

/// `watched_initialize`'s state is `kinit` on the view.
pub proof fn lemma_minit(s: WatchedState, obj: usize, offset: usize, k: u8)
    requires
        minit(s, obj, offset, k),
    ensures
        kinit(mview(s), obj, offset, k),
        minv(s),
{
    assert((0u8 & 1u8) == 0 && (0u8 & 2u8) == 0 && (0u8 & 4u8) == 0 && (0u8 & 8u8) == 0 && (0u8
        & 16u8) == 0 && (0u8 & 32u8) == 0) by (bit_vector);
    let z = WatchedState { tracked_object_id: 0, tracked_offset: 0, expose_slots: 0, ..s };
    assert(z.tree_older == s.tree_older);
    assert(s.tree_older@.len() == 14);
    assert forall|i: int| 0 <= i < 14 implies mview(s).tree_older[i] == 0u8 by {
        assert(z.tree_older[i] == 0);
    }
}

// =============================================================================================
// Runs of the mask code
// =============================================================================================

/// The compiler's hint does not matter for a tag other than `WATCHED_EXPOSED_TAG`.
pub proof fn lemma_mhint(s: WatchedState, tag: u8, wr: bool, mw: bool, in_object: bool,
    covers: bool, in_cell: bool, freeze: bool, is_shared: bool, is_protected: bool, choice: u8)
    requires
        tag != WATCHED_EXPOSED_TAG,
    ensures
        maccess_fn(s, tag, wr, mw) == maccess_fn(s, tag, wr, true),
        mdealloc_fn(s, tag, mw) == mdealloc_fn(s, tag, true),
        mnb_plan(s, tag, in_object, covers, in_cell, freeze, is_shared, is_protected, choice, mw)
            == mnb_plan(s, tag, in_object, covers, in_cell, freeze, is_shared, is_protected,
            choice, true),
{
    hide(mwild_fn);
    hide(mapply_fn);
}

/// A wrong hint fails closed: with `may_wild` false, `WATCHED_EXPOSED_TAG` is a tag the monitor
/// does not know. The access and the deallocation report `WATCHED_UNKNOWN`, and the retag
/// fills no slot and returns the unknown tag (or `WATCHED_OTHER_TAG` outside the allocation).
pub proof fn lemma_mhint_wrong(s: WatchedState, wr: bool, in_object: bool, covers: bool,
    in_cell: bool, freeze: bool, is_shared: bool, is_protected: bool, choice: u8)
    ensures
        maccess_fn(s, WATCHED_EXPOSED_TAG, wr, false).0 == WATCHED_UNKNOWN,
        mdealloc_fn(s, WATCHED_EXPOSED_TAG, false).0 == WATCHED_UNKNOWN,
        ({
            let p = mnb_plan(s, WATCHED_EXPOSED_TAG, in_object, covers, in_cell, freeze, is_shared,
                is_protected, choice, false);
            &&& !p.fresh && !p.grow && p.picked == 0u8
            &&& mnb_tag(s, WATCHED_EXPOSED_TAG, p) == (if in_object {
                WATCHED_UNKNOWN_TAG
            } else {
                WATCHED_OTHER_TAG
            })
        }),
{
    hide(mapply_fn);
    hide(mwild_fn);
    let p = mnb_plan(s, WATCHED_EXPOSED_TAG, in_object, covers, in_cell, freeze, is_shared,
        is_protected, choice, false);
    lemma_m6_casts0(p.pick_w, p.pick_t, p.pick_e1, p.pick_e2, p.pick_e3, p.pick_e4);
    lemma_m6_bit(false, false, false, false, false, false);
}

pub proof fn lemma_mhint_nb(s: WatchedState, s2: WatchedState, tag: u8, mw: bool, in_object: bool,
    covers: bool, in_cell: bool, freeze: bool, is_shared: bool, is_protected: bool,
    is_strong: bool, choice: u8, r: u8)
    requires
        tag != WATCHED_EXPOSED_TAG,
    ensures
        mnb_rel(s, s2, tag, in_object, covers, in_cell, freeze, is_shared, is_protected, is_strong,
            choice, mw, r) == mnb_rel(s, s2, tag, in_object, covers, in_cell, freeze, is_shared,
            is_protected, is_strong, choice, true, r),
{
    hide(mnb_counts);
    hide(mnb_masks1);
    hide(mnb_masks2);
    hide(mnb_slots);
    hide(mnb_rest);
    hide(mnb_tag);
    lemma_mhint(s, tag, false, mw, in_object, covers, in_cell, freeze, is_shared, is_protected,
        choice);
}

/// The code's run: the mask state, the tags it returned, and the fills of `W` and `T`.
pub struct MDrv {
    pub s: WatchedState,
    pub tags: Seq<u8>,
    pub fw: Seq<bool>,
    pub ft: Seq<bool>,
}

pub open spec fn mdrv_view(d: MDrv) -> KDrv {
    KDrv { s: mview(d.s), tags: d.tags, fw: d.fw, ft: d.ft }
}

/// One event of the mask code, as the instrumentation calls it at the tracked byte, with the
/// hint `mw` the compiler gives the site (`watched_access_hint`, `watched_new_borrow_hint`,
/// `watched_dealloc_hint`; `watched_end_protector`, `watched_expose`).
pub open spec fn mistep(ch: spec_fn(nat) -> u8, mw: bool, d: MDrv, ev: TEv, code: u8, d2: MDrv)
    -> bool {
    match ev {
        TEv::Access(p, wr) => {
            let r = maccess_fn(d.s, kitag(mdrv_view(d), p), wr, mw);
            code == r.0 && d2 == MDrv { s: r.1, ..d }
        },
        TEv::Retag(p, g) => {
            let tag = kitag(mdrv_view(d), p);
            let rd = if g.covers && !new_is_cell(g) {
                maccess_fn(d.s, tag, false, mw)
            } else {
                (WATCHED_OK, d.s)
            };
            let n = d.tags.len();
            let pl = mnb_plan(rd.1, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared,
                g.is_protected, ch(n), mw);
            let r = mnb_tag(rd.1, tag, pl);
            &&& code == rd.0
            &&& mnb_rel(rd.1, d2.s, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared,
                g.is_protected, g.is_strong, ch(n), mw, r)
            &&& if r == WATCHED_UNKNOWN_TAG {
                d2.tags == d.tags && d2.fw == d.fw && d2.ft == d.ft
            } else {
                d2.tags == d.tags.push(r) && d2.fw == d.fw.push(pl.pick_w) && d2.ft == d.ft.push(
                    pl.pick_t)
            }
        },
        TEv::EndProt(t) => if t < d.tags.len() {
            let r = mend_fn(d.s, d.tags[t as int]);
            code == r.0 && d2 == MDrv { s: r.1, ..d }
        } else {
            code == WATCHED_OK && d2 == d
        },
        TEv::Dealloc(p) => {
            let r = mdealloc_fn(d.s, kitag(mdrv_view(d), p), mw);
            code == r.0 && d2 == MDrv { s: r.1, ..d }
        },
        TEv::Expose(p) => {
            let r = mexpose_fn(d.s, kitag(mdrv_view(d), p), true);
            r.0 && code == WATCHED_OK && d2 == MDrv { s: r.1, ..d }
        },
    }
}

/// The mask code's initial state.
pub open spec fn miinit(d: MDrv) -> bool {
    &&& minit(d.s, d.s.tracked_object_id, d.s.tracked_offset, d.s.expose_slots)
    &&& d.tags == seq![WATCHED_ROOT_TAG]
    &&& d.fw == seq![false]
    &&& d.ft == seq![false]
}

/// A run of the mask code on the events `evs`, with the choices `ch` and the hints `mws`.
pub open spec fn mtrace(ch: spec_fn(nat) -> u8, mws: Seq<bool>, evs: Seq<TEv>, tr: Seq<MDrv>,
    codes: Seq<u8>) -> bool {
    &&& tr.len() == evs.len() + 1
    &&& codes.len() == evs.len()
    &&& mws.len() == evs.len()
    &&& miinit(tr[0])
    &&& forall|k: int|
        0 <= k < evs.len() ==> #[trigger] mistep(ch, mws[k], tr[k], evs[k], codes[k], tr[k + 1])
}

/// No tag of a run is `WATCHED_EXPOSED_TAG`, and the state keeps `minv`.
pub open spec fn mdrv_ok(d: MDrv) -> bool {
    &&& minv(d.s)
    &&& forall|e: int| 0 <= e < d.tags.len() ==> #[trigger] d.tags[e] != WATCHED_EXPOSED_TAG
}

/// A retag never returns `WATCHED_EXPOSED_TAG` for another parent.
pub proof fn lemma_mnb_tag_not_exposed(s0: WatchedState, parent: u8, pl: MNbPlan)
    requires
        parent != WATCHED_EXPOSED_TAG,
        pl.anc < 64u8,
        pl.below < 64u8,
    ensures
        mnb_tag(s0, parent, pl) != WATCHED_EXPOSED_TAG,
{
    let anc = pl.anc;
    assert((0x40u8 | anc) < 0x80u8) by (bit_vector)
        requires
            anc < 64u8,
    ;
    if 0x40u8 <= parent && parent < 0x80u8 {
        assert(((parent + 0x40u8) as u8) < 0xC0u8) by (bit_vector)
            requires
                0x40u8 <= parent && parent < 0x80u8,
        ;
    }
    let t = pl.tree;
    assert(((0xC0u8 + (t % 14u8)) as u8) <= 0xCDu8) by (bit_vector);
}

/// A retag of the mask code is one of the `k`-slot monitor on the view.
#[verifier::spinoff_prover]
pub proof fn lemma_mstep_retag(ch: spec_fn(nat) -> u8, mw: bool, d: MDrv, ev: TEv, code: u8,
    d2: MDrv)
    requires
        mdrv_ok(d),
        mistep(ch, mw, d, ev, code, d2),
        no_int_ev(ev),
        ev is Retag,
    ensures
        kistep(ch, mdrv_view(d), ev, code, mdrv_view(d2)),
        mdrv_ok(d2),
{
    hide(maccess_fn);
    hide(mnb_rel);
    hide(mnb_plan);
    hide(mnb_tag);
    hide(kaccess);
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(mview);
    let dv = mdrv_view(d);
    let p = ev->Retag_0;
    let g = ev->Retag_1;
    let tag = kitag(dv, p);
    assert(tag != WATCHED_EXPOSED_TAG);
    let rdd = g.covers && !new_is_cell(g);
    lemma_mhint(d.s, tag, false, mw, true, g.covers, g.in_cell, g.freeze, g.is_shared,
        g.is_protected, 0u8);
    if rdd {
        lemma_maccess(d.s, tag, false, true);
    }
    let rd = if rdd {
        maccess_fn(d.s, tag, false, mw)
    } else {
        (WATCHED_OK, d.s)
    };
    let n = d.tags.len();
    lemma_mhint(rd.1, tag, false, mw, true, g.covers, g.in_cell, g.freeze, g.is_shared,
        g.is_protected, ch(n));
    let pl = mnb_plan(rd.1, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared,
        g.is_protected, ch(n), mw);
    let r = mnb_tag(rd.1, tag, pl);
    lemma_mhint_nb(rd.1, d2.s, tag, mw, true, g.covers, g.in_cell, g.freeze, g.is_shared,
        g.is_protected, g.is_strong, ch(n), r);
    lemma_mnb(rd.1, d2.s, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared,
        g.is_protected, g.is_strong, ch(n), true, r);
    lemma_mnb_plan(rd.1, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared,
        g.is_protected, ch(n), true);
    assert(pl.anc < 64u8 && pl.below < 64u8) by {
        reveal(mnb_plan);
        let b = pl.below;
        let pk = pl.picked;
        assert(b < 64u8) by {
            assert(tag & 63u8 < 64u8) by (bit_vector);
        }
        assert((b | pk) < 64u8) by (bit_vector)
            requires
                b < 64u8,
                pk < 64u8,
        ;
    }
    lemma_mnb_tag_not_exposed(rd.1, tag, pl);
    reveal(mnb_rel);
}

/// One step of the mask code is one step of the `k`-slot monitor on the view.
#[verifier::spinoff_prover]
pub proof fn lemma_mstep(ch: spec_fn(nat) -> u8, mw: bool, d: MDrv, ev: TEv, code: u8, d2: MDrv)
    requires
        mdrv_ok(d),
        mistep(ch, mw, d, ev, code, d2),
        no_int_ev(ev),
    ensures
        kistep(ch, mdrv_view(d), ev, code, mdrv_view(d2)),
        mdrv_ok(d2),
{
    hide(maccess_fn);
    hide(mend_fn);
    hide(mdealloc_fn);
    hide(mexpose_fn);
    hide(mnb_rel);
    hide(kaccess);
    hide(kend);
    hide(kdealloc);
    hide(kexpose);
    hide(knb_state);
    hide(mview);
    let dv = mdrv_view(d);
    match ev {
        TEv::Access(p, wr) => {
            let tag = kitag(dv, p);
            assert(tag != WATCHED_EXPOSED_TAG);
            lemma_mhint(d.s, tag, wr, mw, true, false, false, false, false, false, 0u8);
            lemma_maccess(d.s, tag, wr, true);
        },
        TEv::Retag(p, g) => {
            lemma_mstep_retag(ch, mw, d, ev, code, d2);
        },
        TEv::EndProt(t) => {
            if t < d.tags.len() {
                lemma_mend(d.s, d.tags[t as int]);
            }
        },
        TEv::Dealloc(p) => {
            let tag = kitag(dv, p);
            assert(tag != WATCHED_EXPOSED_TAG);
            lemma_mhint(d.s, tag, true, mw, true, false, false, false, false, false, 0u8);
            lemma_mdealloc(d.s, tag, true);
        },
        TEv::Expose(p) => {
            let tag = kitag(dv, p);
            lemma_mexpose(d.s, tag, true);
        },
    }
}

/// The run of the `k`-slot monitor that a run of the mask code is, on the view.
pub open spec fn mtr_view(tr: Seq<MDrv>) -> Seq<KDrv> {
    Seq::new(tr.len(), |i: int| mdrv_view(tr[i]))
}

/// The steps of a run of the mask code are steps of the `k`-slot monitor on the view.
pub proof fn lemma_mrun(ch: spec_fn(nat) -> u8, mws: Seq<bool>, evs: Seq<TEv>, tr: Seq<MDrv>,
    codes: Seq<u8>, k: nat)
    requires
        mtrace(ch, mws, evs, tr, codes),
        no_int(evs),
        k <= evs.len(),
    ensures
        mdrv_ok(tr[k as int]),
        forall|j: int| 0 <= j < k ==> #[trigger] kistep(ch, mdrv_view(tr[j]), evs[j], codes[j],
            mdrv_view(tr[j + 1])),
    decreases k,
{
    hide(mistep);
    hide(kistep);
    if k == 0 {
        let s = tr[0].s;
        lemma_minit(s, s.tracked_object_id, s.tracked_offset, s.expose_slots);
        assert(tr[0].tags[0] == WATCHED_ROOT_TAG);
    } else {
        let k1 = (k - 1) as nat;
        lemma_mrun(ch, mws, evs, tr, codes, k1);
        assert(mistep(ch, mws[k1 as int], tr[k1 as int], evs[k1 as int], codes[k1 as int],
            tr[k1 as int + 1]));
        assert(no_int_ev(evs[k1 as int]));
        lemma_mstep(ch, mws[k1 as int], tr[k1 as int], evs[k1 as int], codes[k1 as int],
            tr[k1 as int + 1]);
        assert(tr[k1 as int + 1] == tr[k as int]);
    }
}

/// A run of the mask code is, on the view, a run of the `k`-slot monitor.
pub proof fn lemma_mtrace_view(ch: spec_fn(nat) -> u8, mws: Seq<bool>, evs: Seq<TEv>,
    tr: Seq<MDrv>, codes: Seq<u8>)
    requires
        mtrace(ch, mws, evs, tr, codes),
        no_int(evs),
    ensures
        kitrace(ch, evs, mtr_view(tr), codes),
{
    hide(kistep);
    lemma_mrun(ch, mws, evs, tr, codes, evs.len());
    let v = mtr_view(tr);
    let s = tr[0].s;
    lemma_minit(s, s.tracked_object_id, s.tracked_offset, s.expose_slots);
    assert(v[0] == mdrv_view(tr[0]));
    assert(kiinit(v[0]));
    assert forall|k: int| 0 <= k < evs.len() implies #[trigger] kistep(ch, v[k], evs[k], codes[k],
        v[k + 1]) by {
        assert(v[k] == mdrv_view(tr[k]));
        assert(v[k + 1] == mdrv_view(tr[k + 1]));
    }
}

/// Theorem 5m (the mask code follows the watched monitor). Take any run of the mask code Kani
/// runs, with any number of exposure slots and any hints, on events without pointers created
/// from integers, and any prefix of it that the tree semantics accepts. Then the code reported
/// `OK` at every event of the prefix; the view of its slots `W` and `T` (bits 0 and 1 of its
/// masks) is the state of the watched monitor that watches `W`'s tag as `w` and `T`'s as `t`,
/// with the choices the code made, and the other way round; at the next event, the code
/// reports what that first monitor reports.
pub proof fn theorem_mcode_follows(ch: spec_fn(nat) -> u8, mws: Seq<bool>, evs: Seq<TEv>,
    tr: Seq<MDrv>, codes: Seq<u8>, k: nat)
    requires
        mtrace(ch, mws, evs, tr, codes),
        no_int(evs),
        k <= evs.len(),
        tree_ok(evs.take(k as int)),
    ensures
        forall|j: int| 0 <= j < k ==> codes[j] == WATCHED_OK,
        ({
            let v = mtr_view(tr);
            &&& drv_run(kfills_w(v), kfills_t(v), evs.take(k as int)) is Ok
            &&& drv_run(kfills_t(v), kfills_w(v), evs.take(k as int)) is Ok
            &&& kview_wt(mview(tr[k as int].s)) == drv_run(kfills_w(v), kfills_t(v), evs.take(
                k as int))->Ok_0.m
            &&& kview_tw(mview(tr[k as int].s)) == drv_run(kfills_t(v), kfills_w(v), evs.take(
                k as int))->Ok_0.m
            &&& k < evs.len() ==> same_dout(codes[k as int], drv_run(kfills_w(v), kfills_t(v),
                evs.take(k as int + 1)))
        }),
{
    lemma_mtrace_view(ch, mws, evs, tr, codes);
    theorem_kcode_follows(ch, evs, mtr_view(tr), codes, k);
    assert(mtr_view(tr)[k as int] == mdrv_view(tr[k as int]));
}

/// Theorem 6m (no false alarm, mask code).
pub proof fn theorem_mcode_no_false_alarm(ch: spec_fn(nat) -> u8, mws: Seq<bool>, evs: Seq<TEv>,
    tr: Seq<MDrv>, codes: Seq<u8>, k: nat)
    requires
        mtrace(ch, mws, evs, tr, codes),
        no_int(evs),
        k <= evs.len(),
        tree_ok(evs.take(k as int)),
    ensures
        forall|j: int| 0 <= j < k ==> codes[j] == WATCHED_OK,
{
    lemma_mtrace_view(ch, mws, evs, tr, codes);
    theorem_kcode_no_false_alarm(ch, evs, mtr_view(tr), codes, k);
}

/// Theorem 7m (the same event, the same kind, mask code).
pub proof fn theorem_mcode_same_event(ch: spec_fn(nat) -> u8, mws: Seq<bool>, evs: Seq<TEv>,
    tr: Seq<MDrv>, codes: Seq<u8>, k: nat)
    requires
        mtrace(ch, mws, evs, tr, codes),
        no_int(evs),
        k < evs.len(),
        tree_ok(evs.take(k as int)),
    ensures
        code_ub(codes[k as int]) ==> tree_run(evs.take(k as int + 1)) is Ub,
        code_unsup(codes[k as int]) ==> tree_run(evs.take(k as int + 1)) is Unsup,
        tree_ok(evs.take(k as int + 1)) ==> codes[k as int] == WATCHED_OK,
{
    lemma_mtrace_view(ch, mws, evs, tr, codes);
    theorem_kcode_same_event(ch, evs, mtr_view(tr), codes, k);
}

} // verus!
