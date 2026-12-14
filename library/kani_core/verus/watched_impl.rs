// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Part A of the proof that the transition functions of the watched-tag monitor
//! (`kani_aliasing_watched_monitor!`, `../src/aliasing_watched_monitor.rs`) implement the watched
//! monitor of `watched_monitor.rs`: each function as a spec function that the code is verified
//! to compute. The `verus_spec` attributes in that file refer to them. Parts B and C are in
//! `watched_compose.rs`.

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;

include!("../src/aliasing_watched_monitor.rs");
kani_aliasing_watched_monitor!();

verus! {

// =============================================================================================
// Part A. The functions, as spec functions
// =============================================================================================

pub open spec fn mask_fn(w: bool, t: bool, e1: bool, e2: bool) -> u8 {
    (if w { 1u8 } else { 0u8 }) | (if t { 2u8 } else { 0u8 }) | (if e1 { 4u8 } else { 0u8 })
        | (if e2 { 8u8 } else { 0u8 })
}

/// `watched_mask`'s casts compute `mask_fn`.
pub proof fn lemma_mask_casts(a: u8, b: u8, c: u8, d: u8)
    requires
        a == 0u8 || a == 1u8,
        b == 0u8 || b == 1u8,
        c == 0u8 || c == 1u8,
        d == 0u8 || d == 1u8,
    ensures
        (a | (b << 1u8) | (c << 2u8) | (d << 3u8)) == ((if a == 1u8 { 1u8 } else { 0u8 }) | (if b
            == 1u8 { 2u8 } else { 0u8 }) | (if c == 1u8 { 4u8 } else { 0u8 }) | (if d == 1u8 {
            8u8
        } else {
            0u8
        })),
{
    assert(a | (b << 1u8) | (c << 2u8) | (d << 3u8) == (if a == 1u8 { 1u8 } else { 0u8 }) | (if b
        == 1u8 { 2u8 } else { 0u8 }) | (if c == 1u8 { 4u8 } else { 0u8 }) | (if d == 1u8 {
        8u8
    } else {
        0u8
    })) by (bit_vector)
        requires
            a == 0u8 || a == 1u8,
            b == 0u8 || b == 1u8,
            c == 0u8 || c == 1u8,
            d == 0u8 || d == 1u8,
    ;
}

pub open spec fn chosen_fn(s: WatchedState) -> u8 {
    mask_fn(s.w.chosen, s.t.chosen, s.e1.chosen, s.e2.chosen)
}

pub open spec fn exposed_fn(s: WatchedState) -> u8 {
    mask_fn(s.w.exposed, s.t.exposed, s.e1.exposed, s.e2.exposed)
}

pub open spec fn maybe_disabled_fn(s: WatchedState) -> u8 {
    mask_fn(s.w.maybe_disabled, s.t.maybe_disabled, s.e1.maybe_disabled, s.e2.maybe_disabled)
}

pub open spec fn tree_slots_fn(s: WatchedState, i: u8) -> u8 {
    mask_fn(s.w.chosen && s.w.tree == i, s.t.chosen && s.t.tree == i, s.e1.chosen && s.e1.tree
        == i, s.e2.chosen && s.e2.tree == i)
}

pub open spec fn holders_fn(s: WatchedState, b: u8) -> u8 {
    mask_fn(s.w.chosen && s.w.anc & b != 0, s.t.chosen && s.t.anc & b != 0, s.e1.chosen
        && s.e1.anc & b != 0, s.e2.chosen && s.e2.anc & b != 0)
}

pub open spec fn paths_all_fn(s: WatchedState, c: u8) -> u8 {
    (if c & 1 != 0 { s.w.anc } else { 15u8 }) & (if c & 2 != 0 { s.t.anc } else { 15u8 }) & (if c
        & 4 != 0 { s.e1.anc } else { 15u8 }) & (if c & 8 != 0 { s.e2.anc } else { 15u8 })
}

pub open spec fn paths_any_fn(s: WatchedState, c: u8) -> u8 {
    (if c & 1 != 0 { s.w.anc } else { 0u8 }) | (if c & 2 != 0 { s.t.anc } else { 0u8 }) | (if c
        & 4 != 0 { s.e1.anc } else { 0u8 }) | (if c & 8 != 0 { s.e2.anc } else { 0u8 })
}

pub open spec fn slot_tree_fn(s: WatchedState, below: u8) -> u8 {
    if below & 1 != 0 {
        s.w.tree
    } else if below & 2 != 0 {
        s.t.tree
    } else if below & 4 != 0 {
        s.e1.tree
    } else {
        s.e2.tree
    }
}

pub open spec fn tree_of_fn(s: WatchedState, tag: u8) -> u8 {
    if tag & 15 != 0 {
        slot_tree_fn(s, tag & 15)
    } else if tag >> 4 == 0 {
        0
    } else {
        ((tag >> 4) - 1) as u8
    }
}

pub open spec fn check_fn(x: WatchedSlot, local: bool, foreign: bool, is_write: bool) -> u8 {
    let foreign = foreign && x.valid;
    let invalidated = local && !x.valid;
    let write_frozen = is_write && local && x.frozen;
    let protector = (is_write && local && x.protected && x.conflicted) || (is_write && foreign
        && !(x.interior && !x.active) && x.protected && x.initialized) || (!is_write && foreign
        && x.protected && x.active && !x.frozen);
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

pub open spec fn step_fn(x: WatchedSlot, local: bool, foreign: bool, is_write: bool) -> WatchedSlot {
    let foreign = foreign && x.valid;
    let disabled = is_write && foreign && !(x.interior && !x.active);
    let conflicted = !is_write && foreign && x.protected && !x.active && !x.frozen;
    let frozen = !is_write && foreign && x.active;
    WatchedSlot {
        valid: x.valid && !disabled,
        active: x.active || (is_write && local),
        conflicted: x.conflicted || conflicted,
        frozen: x.frozen || frozen,
        initialized: x.initialized || local,
        maybe_disabled: x.maybe_disabled && !disabled && !local,
        ..x
    }
}

pub open spec fn apply_fn(s: WatchedState, local: u8, foreign: u8, is_write: bool) -> (u8,
    WatchedState)
{
    let local_w = s.w.chosen && local & 1 != 0;
    let foreign_w = s.w.chosen && foreign & 1 != 0;
    let local_t = s.t.chosen && local & 2 != 0;
    let foreign_t = s.t.chosen && foreign & 2 != 0;
    let local_e1 = s.e1.chosen && local & 4 != 0;
    let foreign_e1 = s.e1.chosen && foreign & 4 != 0;
    let local_e2 = s.e2.chosen && local & 8 != 0;
    let foreign_e2 = s.e2.chosen && foreign & 8 != 0;
    let code = check_fn(s.w, local_w, foreign_w, is_write);
    let ok = code == WATCHED_OK;
    (code, WatchedState {
        w: step_fn(s.w, local_w && ok, foreign_w && ok, is_write),
        t: step_fn(s.t, local_t && ok, foreign_t && ok, is_write),
        e1: step_fn(s.e1, local_e1 && ok, foreign_e1 && ok, is_write),
        e2: step_fn(s.e2, local_e2 && ok, foreign_e2 && ok, is_write),
        any_write: s.any_write || (is_write && ok),
        ..s
    })
}

pub open spec fn cand_fn(x: WatchedSlot, is_write: bool) -> bool {
    x.chosen && x.exposed && x.valid && !(is_write && (x.frozen || (x.protected && x.conflicted)))
}

pub open spec fn cands_fn(s: WatchedState, is_write: bool) -> u8 {
    mask_fn(cand_fn(s.w, is_write), cand_fn(s.t, is_write), cand_fn(s.e1, is_write), cand_fn(s.e2,
        is_write))
}

pub open spec fn wild_fn(s: WatchedState, is_write: bool, own: u8, older: u8, has_older: bool,
    local0: u8, foreign0: u8) -> (u8, WatchedState)
{
    if s.many_exposed {
        (WATCHED_UNKNOWN_MANY_EXPOSED, s)
    } else if maybe_disabled_fn(s) & exposed_fn(s) & !own != 0 {
        (WATCHED_UNKNOWN_WILDCARD, s)
    } else {
        let chosen = chosen_fn(s);
        let cands = cands_fn(s, is_write) & !own;
        let main = tree_slots_fn(s, 0);
        let main_cands = cands & main;
        let root = s.root_exposed;
        if main_cands == 0 && !root {
            (WATCHED_NOT_EXPOSED, s)
        } else if has_older && !root && main_cands & older == 0 {
            (WATCHED_NOT_EXPOSED, s)
        } else {
            let main_all = paths_all_fn(s, main_cands);
            let any = paths_any_fn(s, cands);
            let main_local = if root { 0u8 } else { main_all & main & !own };
            let above = if has_older { !older & 15u8 } else { 0u8 };
            if main_local & above != 0 {
                (WATCHED_NOT_EXPOSED, s)
            } else {
                let wild_local = main_local;
                let wild_foreign = chosen & !own & !main_local & (!any | above);
                let before_read = cands_fn(s, false);
                let before_write = cands_fn(s, true);
                let (code, s2) = apply_fn(s, local0 | wild_local, foreign0 | wild_foreign, is_write);
                if code == WATCHED_OK && ((cands_fn(s2, false) ^ before_read) | (cands_fn(s2, true)
                    ^ before_write)) & !own != 0 {
                    (WATCHED_UNKNOWN_WILDCARD, s2)
                } else {
                    (code, s2)
                }
            }
        }
    }
}

pub open spec fn wrote_fn(s: WatchedState, wrote: bool) -> WatchedState {
    WatchedState {
        w: WatchedSlot { since_write: s.w.since_write && !wrote, ..s.w },
        t: WatchedSlot { since_write: s.t.since_write && !wrote, ..s.t },
        e1: WatchedSlot { since_write: s.e1.since_write && !wrote, ..s.e1 },
        e2: WatchedSlot { since_write: s.e2.since_write && !wrote, ..s.e2 },
        ..s
    }
}

pub open spec fn access_fn(s: WatchedState, tag: u8, is_write: bool) -> (u8, WatchedState) {
    if s.exposed_values && tag == WATCHED_EXPOSED_TAG {
        if s.unknown_exposed {
            (WATCHED_UNKNOWN_EXPOSED, s)
        } else {
            wild_fn(s, is_write, 0, 0, false, 0, 0)
        }
    } else {
        let known = tag <= 0xE0;
        let mask = if known { 15u8 } else { 0u8 };
        let below = tag & mask;
        if s.tree_count == 0 || !known || tree_of_fn(s, tag) == 0 {
            let (code, s2) = apply_fn(s, below, chosen_fn(s) & !below & mask, is_write);
            (if known { code } else { WATCHED_UNKNOWN }, wrote_fn(s2, known && code == WATCHED_OK
                && is_write))
        } else if s.unknown_exposed {
            (WATCHED_UNKNOWN_EXPOSED, s)
        } else {
            let tree = tree_of_fn(s, tag);
            let own = tree_slots_fn(s, tree);
            let older = if tree < 14 { s.tree_older[tree as int] } else { 0u8 };
            wild_fn(s, is_write, own, older, true, below, own & !below)
        }
    }
}

pub open spec fn cell_tag_fn(parent: u8) -> u8 {
    if parent & 15 != 0 && parent >> 4 >= 1 && parent >> 4 <= 4 {
        (parent + 0x40) as u8
    } else {
        parent
    }
}

#[verifier::opaque]
pub open spec fn fill_fn(x: WatchedSlot, pick: bool, anc: u8, tree: u8, covers: bool,
    interior: bool, is_shared: bool, is_protected: bool, is_strong: bool, after_write: bool)
    -> WatchedSlot
{
    WatchedSlot {
        chosen: x.chosen || pick,
        anc: if pick { anc } else { x.anc },
        tree: if pick { tree } else { x.tree },
        valid: x.valid || pick,
        active: x.active && !pick,
        frozen: (pick && is_shared) || (!pick && x.frozen),
        conflicted: x.conflicted && !pick,
        interior: (pick && interior) || (!pick && x.interior),
        protected: (pick && is_protected) || (!pick && x.protected),
        strong: (pick && is_protected && is_strong) || (!pick && x.strong),
        initialized: (pick && covers) || (!pick && x.initialized),
        exposed: x.exposed && !pick,
        maybe_disabled: x.maybe_disabled && !pick,
        since_write: x.since_write || pick,
        after_write: (pick && after_write) || (!pick && x.after_write),
    }
}

/// The retag's choices and the parts of the new state `watched_new_borrow` computes from them.
pub struct NbPlan {
    pub other: bool,
    pub unknown: bool,
    pub is_cell: bool,
    pub wild: bool,
    pub new_tree: bool,
    pub tree_full: bool,
    pub fresh: bool,
    pub grow: bool,
    pub tc: u8,
    pub below: u8,
    pub tree: u8,
    pub pick_w: bool,
    pub pick_t: bool,
    pub pick_e1: bool,
    pub pick_e2: bool,
    pub anc: u8,
    pub interior: bool,
}

pub open spec fn nb_plan(s: WatchedState, parent: u8, in_object: bool, covers: bool,
    in_cell: bool, freeze: bool, is_shared: bool, is_protected: bool, choice: u8) -> NbPlan
{
    let wild = parent == WATCHED_EXPOSED_TAG;
    let other = parent == WATCHED_OTHER_TAG || !in_object;
    let unknown = (parent > 0xE0 && !wild) || (wild && !s.exposed_values);
    let cellish = if covers { in_cell } else { !freeze };
    let is_cell = is_shared && cellish;
    let new_tree = s.exposed_values && wild;
    let tree_full = new_tree && s.tree_count >= WATCHED_MAX_TREES;
    let fresh = !other && !unknown && !is_cell && !tree_full;
    let grow = new_tree && fresh;
    let tc = if grow { (s.tree_count + 1) as u8 } else { s.tree_count };
    let below = if new_tree { 0u8 } else { parent & 15 };
    let tree = if tc == 0 { 0u8 } else if new_tree { tc } else { tree_of_fn(s, parent) };
    let pick_w = fresh && choice == WATCHED_W && !s.w.chosen;
    let pick_t = fresh && choice == WATCHED_T && !s.t.chosen && is_protected;
    let pick_e1 = fresh && choice == WATCHED_E1 && !s.e1.chosen;
    let pick_e2 = fresh && choice == WATCHED_E2 && !s.e2.chosen && s.e1.chosen;
    NbPlan {
        other,
        unknown,
        is_cell,
        wild,
        new_tree,
        tree_full,
        fresh,
        grow,
        tc,
        below,
        tree,
        pick_w,
        pick_t,
        pick_e1,
        pick_e2,
        anc: below | mask_fn(pick_w, pick_t, pick_e1, pick_e2),
        interior: !is_shared && cellish && !is_protected,
    }
}

/// `watched_new_borrow`: the state after it, and its result.
#[verifier::opaque]
pub open spec fn nb_state(s0: WatchedState, s: WatchedState, parent: u8, in_object: bool,
    covers: bool, in_cell: bool, freeze: bool, is_shared: bool, is_protected: bool,
    is_strong: bool, choice: u8) -> bool
{
    let p = nb_plan(s0, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
        choice);
    let after = s0.any_write;
    &&& s.w == fill_fn(s0.w, p.pick_w, p.anc, p.tree, covers, p.interior, is_shared, is_protected,
        is_strong, after)
    &&& s.t == fill_fn(s0.t, p.pick_t, p.anc, p.tree, covers, p.interior, is_shared, is_protected,
        is_strong, after)
    &&& s.e1 == fill_fn(s0.e1, p.pick_e1, p.anc, p.tree, covers, p.interior, is_shared,
        is_protected, is_strong, after)
    &&& s.e2 == fill_fn(s0.e2, p.pick_e2, p.anc, p.tree, covers, p.interior, is_shared,
        is_protected, is_strong, after)
    &&& s.tree_count == p.tc
    &&& s.tree_older@ == (if p.grow { s0.tree_older@.update((p.tc % 14) as int, chosen_fn(s0)) }
        else { s0.tree_older@ })
    &&& same_flags(s0, s)
}

/// `watched_new_borrow`: the state after it, and its result.
pub open spec fn nb_rel(s0: WatchedState, s: WatchedState, parent: u8, in_object: bool,
    covers: bool, in_cell: bool, freeze: bool, is_shared: bool, is_protected: bool,
    is_strong: bool, choice: u8, r: u8) -> bool
{
    &&& nb_state(s0, s, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
        is_strong, choice)
    &&& nb_result_ok(s0, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
        choice, r)
}

pub open spec fn dealloc_fn(s: WatchedState, tag: u8) -> (u8, WatchedState) {
    let (code, s2) = access_fn(s, tag, true);
    if code != WATCHED_OK {
        (code, s2)
    } else if s2.w.protected && s2.w.strong && s2.w.initialized {
        (WATCHED_PROTECTED_DEALLOC, s2)
    } else {
        (WATCHED_OK, s2)
    }
}

/// The exposure of slot `k`'s own reference (or of a `Cell` mark that exposes its slot).
pub open spec fn expose_slot_fn(s: WatchedState, k: u8) -> WatchedState {
    WatchedState {
        w: WatchedSlot { exposed: s.w.exposed || k == WATCHED_W, ..s.w },
        t: WatchedSlot { exposed: s.t.exposed || k == WATCHED_T, ..s.t },
        e1: WatchedSlot { exposed: s.e1.exposed || k == WATCHED_E1, ..s.e1 },
        e2: WatchedSlot { exposed: s.e2.exposed || k == WATCHED_E2, ..s.e2 },
        ..s
    }
}

/// A tag of slot `k` (`hi` its kind and slot) exposes the slot: the own reference, or a `Cell`
/// mark with no wildcard tree created after the slot.
pub open spec fn expose_slot_ok(s: WatchedState, k: u8, hi: u8) -> bool {
    let older = if s.tree_count == 0 { 0u8 } else { s.tree_older[(s.tree_count % 14) as int] };
    hi <= 4 || older & (1u8 << k) == 0u8
}

pub open spec fn expose_fn(s: WatchedState, tag: u8, trk: bool) -> (bool, WatchedState) {
    if tag == WATCHED_EXPOSED_TAG || tag == WATCHED_OTHER_TAG {
        (true, s)
    } else if tag > 0xE0 {
        (true, if trk { WatchedState { unknown_exposed: true, ..s } } else { s })
    } else {
        let below = tag & 15;
        let hi = tag >> 4;
        if below == 0 && hi == 0 {
            // The root, or a `Cell` of the root, which has the root's tag here: with a wildcard
            // tree, the exposed tag may be younger than it, so decisions fail closed.
            (true, if trk {
                WatchedState {
                    root_exposed: true,
                    many_exposed: s.many_exposed || (!s.root_exposed && s.tree_count != 0),
                    ..s
                }
            } else {
                s
            })
        } else if below != 0 && hi >= 1 && hi <= 8 {
            let k = if hi <= 4 { (hi - 1) as u8 } else { (hi - 5) as u8 };
            if expose_slot_ok(s, k, hi) {
                // The own reference, or a `Cell` with no wildcard tree created after slot `k`.
                (true, expose_slot_fn(s, k))
            } else {
                // A `Cell` whose age no slot follows.
                (true, if trk { WatchedState { many_exposed: true, ..s } } else { s })
            }
        } else if !trk {
            (true, s)
        } else if !(s.e1.chosen && s.e1.exposed) || !(s.e2.chosen && s.e2.exposed) {
            (false, s)
        } else {
            (true, WatchedState { many_exposed: true, ..s })
        }
    }
}

pub open spec fn skip_end_fn(x: WatchedSlot, skipped: bool, above: bool) -> WatchedSlot {
    WatchedSlot {
        maybe_disabled: x.maybe_disabled || (skipped && x.chosen && x.since_write && x.after_write
            && x.valid && !x.initialized && !(x.interior && !x.active) && !above) || (skipped
            && x.chosen && x.tree != 0 && x.valid && !(x.interior && !x.active)),
        ..x
    }
}

pub open spec fn unprotect_fn(x: WatchedSlot, end: bool) -> WatchedSlot {
    WatchedSlot {
        protected: x.protected && !end,
        strong: x.strong && !end,
        conflicted: x.conflicted && !end,
        ..x
    }
}

pub open spec fn skipped_fn(s: WatchedState, mine: u8) -> u8 {
    mask_fn(s.w.chosen && s.w.tree != 0 && s.tree_older[(s.w.tree % 14) as int] & mine != 0,
        s.t.chosen && s.t.tree != 0 && s.tree_older[(s.t.tree % 14) as int] & mine != 0,
        s.e1.chosen && s.e1.tree != 0 && s.tree_older[(s.e1.tree % 14) as int] & mine != 0,
        s.e2.chosen && s.e2.tree != 0 && s.tree_older[(s.e2.tree % 14) as int] & mine != 0)
}

/// The parts of `watched_end_protector`'s computation.
pub struct EndPlan {
    pub is_slot: bool,
    pub skipped: bool,
    pub is_w: bool,
    pub is_t: bool,
    pub is_e1: bool,
    pub is_e2: bool,
    pub bit: u8,
    pub applies: bool,
    pub is_write: bool,
    pub anc: u8,
    pub chosen: u8,
    pub wild_slots: u8,
    pub in_wild_tree: bool,
    pub many: bool,
    pub descendants: u8,
    pub mine: u8,
    pub skip: u8,
    pub go: bool,
    pub local: u8,
    pub foreign: u8,
}

/// `watched_end_skips`.
pub open spec fn skips_fn(s: WatchedState, skipped: bool, below: u8) -> WatchedState {
    WatchedState {
        w: skip_end_fn(s.w, skipped, below & 1 != 0),
        t: skip_end_fn(s.t, skipped, below & 2 != 0),
        e1: skip_end_fn(s.e1, skipped, below & 4 != 0),
        e2: skip_end_fn(s.e2, skipped, below & 8 != 0),
        ..s
    }
}

/// `watched_end_unprotect`.
pub open spec fn unprotects_fn(s: WatchedState, is_w: bool, is_t: bool, is_e1: bool, is_e2: bool)
    -> WatchedState
{
    WatchedState {
        w: unprotect_fn(s.w, is_w),
        t: unprotect_fn(s.t, is_t),
        e1: unprotect_fn(s.e1, is_e1),
        e2: unprotect_fn(s.e2, is_e2),
        ..s
    }
}

/// The `below` and `hi` of a tag `watched_end_protector` uses: 0 for an unknown tag.
pub open spec fn end_below(tag: u8) -> u8 {
    if tag <= 0xE0 { tag & 15 } else { 0 }
}

pub open spec fn end_hi(tag: u8) -> u8 {
    if tag <= 0xE0 { tag >> 4 } else { 0 }
}

/// The state after the skipped-end bookkeeping.
pub open spec fn end_skip_state(s: WatchedState, tag: u8) -> WatchedState {
    let below = end_below(tag);
    let hi = end_hi(tag);
    let is_slot = below != 0 && hi >= 1 && hi <= 4;
    let skipped = (below != 0 && hi == 0) || (below == 0 && hi != 0) || (is_slot && hi >= 3);
    skips_fn(s, skipped, below)
}

pub open spec fn end_plan(s1: WatchedState, tag: u8) -> EndPlan {
    let below = end_below(tag);
    let hi = end_hi(tag);
    let is_slot = below != 0 && hi >= 1 && hi <= 4;
    let skipped = (below != 0 && hi == 0) || (below == 0 && hi != 0) || (is_slot && hi >= 3);
    let is_w = is_slot && hi == 1;
    let is_t = is_slot && hi == 2;
    let is_e1 = is_slot && hi == 3;
    let is_e2 = is_slot && hi == 4;
    let bit = mask_fn(is_w, is_t, false, false);
    let applies = (is_w && s1.w.protected && s1.w.initialized && s1.w.valid) || (is_t
        && s1.t.protected && s1.t.initialized && s1.t.valid);
    let is_write = (is_w && s1.w.active && !s1.w.frozen) || (is_t && s1.t.active && !s1.t.frozen);
    let anc = if is_w { s1.w.anc } else if is_t { s1.t.anc } else { 0u8 };
    let chosen = chosen_fn(s1);
    let wild_slots = if s1.tree_count == 0 { 0u8 } else { chosen & !tree_slots_fn(s1, 0) };
    let in_wild_tree = applies && bit & wild_slots != 0;
    let many = applies && !in_wild_tree && s1.many_exposed && wild_slots != 0;
    let descendants = holders_fn(s1, bit) & !bit;
    let mine = (descendants | bit) & exposed_fn(s1);
    let skip = if wild_slots != 0 && mine != 0 { skipped_fn(s1, mine) } else { 0u8 };
    let go = applies && !in_wild_tree && !many;
    EndPlan {
        is_slot,
        skipped,
        is_w,
        is_t,
        is_e1,
        is_e2,
        bit,
        applies,
        is_write,
        anc,
        chosen,
        wild_slots,
        in_wild_tree,
        many,
        descendants,
        mine,
        skip,
        go,
        local: if go { anc } else { 0u8 },
        foreign: if go { chosen & !anc & !descendants & !skip } else { 0u8 },
    }
}

pub open spec fn end_fn(s: WatchedState, tag: u8) -> (u8, WatchedState) {
    let s1 = end_skip_state(s, tag);
    let p = end_plan(s1, tag);
    let (code, s2) = apply_fn(s1, p.local, p.foreign, p.go && p.is_write);
    let s3 = unprotects_fn(s2, p.is_w, p.is_t, p.is_e1, p.is_e2);
    (if p.in_wild_tree { WATCHED_UNKNOWN_WILDCARD } else if p.many {
        WATCHED_UNKNOWN_MANY_EXPOSED
    } else {
        code
    }, s3)
}

pub open spec fn slot_empty_fn() -> WatchedSlot {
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
        maybe_disabled: false,
        since_write: false,
        after_write: false,
    }
}

pub open spec fn winit_rel(s: WatchedState, obj: usize, offset: usize) -> bool {
    &&& s.tracked_object_id == obj
    &&& s.tracked_offset == offset
    &&& s.w == slot_empty_fn()
    &&& s.t == slot_empty_fn()
    &&& s.e1 == slot_empty_fn()
    &&& s.e2 == slot_empty_fn()
    &&& !s.any_write
    &&& !s.root_exposed
    &&& !s.unknown_exposed
    &&& !s.exposed_values
    &&& !s.many_exposed
    &&& s.tree_count == 0
    &&& forall|i: int| 0 <= i < 14 ==> s.tree_older[i] == 0
}

pub open spec fn wcovers_fn(s: WatchedState, obj: usize, offset: usize, size: usize) -> bool {
    s.tracked_object_id == obj && s.tracked_offset >= offset && s.tracked_offset - offset < size
}

/// `watched_fill_slots`, field by field.
pub open spec fn fills_rel(s0: WatchedState, s: WatchedState, pick_w: bool, pick_t: bool,
    pick_e1: bool, pick_e2: bool, anc: u8, tree: u8, covers: bool, interior: bool,
    is_shared: bool, is_protected: bool, is_strong: bool, after_write: bool) -> bool
{
    &&& s.w == fill_fn(s0.w, pick_w, anc, tree, covers, interior, is_shared, is_protected,
        is_strong, after_write)
    &&& s.t == fill_fn(s0.t, pick_t, anc, tree, covers, interior, is_shared, is_protected,
        is_strong, after_write)
    &&& s.e1 == fill_fn(s0.e1, pick_e1, anc, tree, covers, interior, is_shared, is_protected,
        is_strong, after_write)
    &&& s.e2 == fill_fn(s0.e2, pick_e2, anc, tree, covers, interior, is_shared, is_protected,
        is_strong, after_write)
    &&& s.tree_count == s0.tree_count
    &&& s.tree_older == s0.tree_older
    &&& same_flags(s0, s)
}

/// The fields other than the slots, `tree_count` and `tree_older`, are those of `s0`.
pub open spec fn same_flags(s0: WatchedState, s: WatchedState) -> bool {
    &&& s.tracked_object_id == s0.tracked_object_id
    &&& s.tracked_offset == s0.tracked_offset
    &&& s.any_write == s0.any_write
    &&& s.root_exposed == s0.root_exposed
    &&& s.unknown_exposed == s0.unknown_exposed
    &&& s.exposed_values == s0.exposed_values
    &&& s.many_exposed == s0.many_exposed
}

/// `watched_new_tree`.
pub open spec fn newtree_rel(s0: WatchedState, s: WatchedState, grow: bool) -> bool {
    &&& s.tree_count == (if grow { (s0.tree_count + 1) as u8 } else { s0.tree_count })
    &&& s.tree_older@ == (if grow { s0.tree_older@.update(((s0.tree_count + 1) % 14) as int,
        chosen_fn(s0)) } else { s0.tree_older@ })
    &&& s.w == s0.w && s.t == s0.t && s.e1 == s0.e1 && s.e2 == s0.e2
    &&& same_flags(s0, s)
}

/// The tag `watched_new_borrow` returns (for diagnosis).
pub open spec fn nb_result_ok(s0: WatchedState, parent: u8, in_object: bool, covers: bool,
    in_cell: bool, freeze: bool, is_shared: bool, is_protected: bool, choice: u8, r: u8) -> bool
{
    let p = nb_plan(s0, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
        choice);
    r == (if p.other {
        WATCHED_OTHER_TAG
    } else if p.unknown || (p.is_cell && p.wild) || p.tree_full {
        WATCHED_UNKNOWN_TAG
    } else if p.is_cell {
        cell_tag_fn(parent)
    } else if p.pick_w {
        0x10u8 | p.anc
    } else if p.pick_t {
        0x20u8 | p.anc
    } else if p.pick_e1 {
        0x30u8 | p.anc
    } else if p.pick_e2 {
        0x40u8 | p.anc
    } else if p.below != 0 {
        p.below
    } else {
        (((p.tree % 14) + 1) as u8) << 4u8
    })
}

/// The state after `watched_new_borrow`, from its two steps: the new wildcard tree, then the
/// fills.
pub proof fn lemma_nb_state(s0: WatchedState, mid: WatchedState, s: WatchedState, parent: u8,
    in_object: bool, covers: bool, in_cell: bool, freeze: bool, is_shared: bool,
    is_protected: bool, is_strong: bool, choice: u8, pick_w: bool, pick_t: bool, pick_e1: bool,
    pick_e2: bool, anc: u8, tree: u8, interior: bool, after: bool)
    requires
        newtree_rel(s0, mid, nb_plan(s0, parent, in_object, covers, in_cell, freeze, is_shared,
            is_protected, choice).grow),
        fills_rel(mid, s, pick_w, pick_t, pick_e1, pick_e2, anc, tree, covers, interior, is_shared,
            is_protected, is_strong, after),
        ({
            let p = nb_plan(s0, parent, in_object, covers, in_cell, freeze, is_shared,
                is_protected, choice);
            &&& pick_w == p.pick_w && pick_t == p.pick_t && pick_e1 == p.pick_e1
                && pick_e2 == p.pick_e2
            &&& anc == p.anc && tree == p.tree && interior == p.interior
            &&& after == s0.any_write
        }),
    ensures
        nb_state(s0, s, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
            is_strong, choice),
{
    reveal(nb_state);
}

} // verus!
