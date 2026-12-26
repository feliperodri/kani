// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! The watched-tag monitor with `k` exposure slots, as spec functions on one state, `KState`:
//! six slots `W`, `T`, `E1` .. `E4` (of `watched_impl.rs`'s type `WatchedSlot`, so the slot
//! lemmas of Part B apply to each), `expose_slots` (`k`) and the flags. Both Rust versions
//! compute these functions:
//!
//! - the mask code (`kani_aliasing_watched_monitor_m!`, `../src/aliasing_watched_monitor_m.rs`,
//!   Kani's default), through the view that reads bit `j` of every mask as slot `j`'s field
//!   (`watched_impl_m.rs`);
//! - the boolean code (`kani_aliasing_watched_monitor_k!`, `../src/aliasing_watched_monitor_k.rs`),
//!   through the view that copies its slots (`watched_impl_k.rs`).
//!
//! So the two versions compute the same transitions, and what is proved of these functions holds
//! for both. The functions are written as the mask code computes (one operation on all slots,
//! a wildcard access without early returns); `kwild_ret` is the boolean code's form of the
//! wildcard access.
//!
//! The wildcard access includes the wildcard-read rule: a
//! read through a wildcard tree keeps `maybe_disabled` on the slots it reads through that are
//! Active or protected (`kkept`).

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_impl::*;

verus! {

// =============================================================================================
// The state
// =============================================================================================

/// The state of the `k`-slot monitor at the tracked byte.
pub struct KState {
    pub tracked_object_id: usize,
    pub tracked_offset: usize,
    pub expose_slots: u8,
    pub w: WatchedSlot,
    pub t: WatchedSlot,
    pub e1: WatchedSlot,
    pub e2: WatchedSlot,
    pub e3: WatchedSlot,
    pub e4: WatchedSlot,
    /// The exposure slots that hold a `Cell` (bit `j` for slot `j`; never `W` or `T`): no access
    /// changes them, and exposed they allow any access through a pointer created from an integer.
    pub cell: u8,
    /// The slots with an exposed `Cell` reborrowed from them that no slot holds, with no wildcard
    /// tree created after them: a candidate that allows any access, of the slot's age.
    pub cexposed: u8,
    pub any_write: bool,
    pub root_exposed: bool,
    pub unknown_exposed: bool,
    pub exposed_values: bool,
    pub many_exposed: bool,
    /// A protected reference no slot can watch was created (`lost`): every later access
    /// and protector end fails closed.
    pub lost: bool,
    pub tree_count: u8,
    pub tree_older: Seq<u8>,
}

/// The mask of the slots for which `a` (`W`), `b` (`T`), `c` .. `f` (`E1` .. `E4`) hold.
pub open spec fn m6(a: bool, b: bool, c: bool, d: bool, e: bool, f: bool) -> u8 {
    (if a { 1u8 } else { 0u8 }) | (if b { 2u8 } else { 0u8 }) | (if c { 4u8 } else { 0u8 }) | (if d {
        8u8
    } else {
        0u8
    }) | (if e { 16u8 } else { 0u8 }) | (if f { 32u8 } else { 0u8 })
}

/// Slot `j` (0 `W`, 1 `T`, 2 .. 5 `E1` .. `E4`).
pub open spec fn kslot(s: KState, j: int) -> WatchedSlot {
    if j == 0 {
        s.w
    } else if j == 1 {
        s.t
    } else if j == 2 {
        s.e1
    } else if j == 3 {
        s.e2
    } else if j == 4 {
        s.e3
    } else {
        s.e4
    }
}

/// The bit of slot `j`.
pub open spec fn kbit(j: int) -> u8 {
    if j == 0 {
        1u8
    } else if j == 1 {
        2u8
    } else if j == 2 {
        4u8
    } else if j == 3 {
        8u8
    } else if j == 4 {
        16u8
    } else {
        32u8
    }
}

/// The state with each slot `j` replaced by `f(j, slot j)`.
pub open spec fn kmap(s: KState, f: spec_fn(int, WatchedSlot) -> WatchedSlot) -> KState {
    KState {
        w: f(0, s.w),
        t: f(1, s.t),
        e1: f(2, s.e1),
        e2: f(3, s.e2),
        e3: f(4, s.e3),
        e4: f(5, s.e4),
        ..s
    }
}

pub open spec fn kchosen(s: KState) -> u8 {
    m6(s.w.chosen, s.t.chosen, s.e1.chosen, s.e2.chosen, s.e3.chosen, s.e4.chosen)
}

pub open spec fn kexposed(s: KState) -> u8 {
    m6(s.w.exposed, s.t.exposed, s.e1.exposed, s.e2.exposed, s.e3.exposed, s.e4.exposed)
}

pub open spec fn kmaybe_disabled(s: KState) -> u8 {
    m6(s.w.maybe_disabled, s.t.maybe_disabled, s.e1.maybe_disabled, s.e2.maybe_disabled,
        s.e3.maybe_disabled, s.e4.maybe_disabled)
}

// =============================================================================================
// The helpers
// =============================================================================================

/// `watched_below`.
pub open spec fn kbelow(tag: u8) -> u8 {
    if tag < 0xC0u8 {
        tag & 63u8
    } else {
        0u8
    }
}

/// `watched_tree_slots`.
pub open spec fn ktree_slots(s: KState, i: u8) -> u8 {
    m6(s.w.chosen && s.w.tree == i, s.t.chosen && s.t.tree == i, s.e1.chosen && s.e1.tree == i,
        s.e2.chosen && s.e2.tree == i, s.e3.chosen && s.e3.tree == i, s.e4.chosen && s.e4.tree
        == i)
}

/// `watched_wild_slots`.
pub open spec fn kwild_slots(s: KState) -> u8 {
    if s.tree_count == 0 {
        0u8
    } else {
        kchosen(s) & !ktree_slots(s, 0)
    }
}

/// `watched_holders`.
pub open spec fn kholders(s: KState, b: u8) -> u8 {
    m6(s.w.chosen && s.w.anc & b != 0, s.t.chosen && s.t.anc & b != 0, s.e1.chosen && s.e1.anc & b
        != 0, s.e2.chosen && s.e2.anc & b != 0, s.e3.chosen && s.e3.anc & b != 0, s.e4.chosen
        && s.e4.anc & b != 0)
}

/// `watched_paths_all`.
pub open spec fn kpaths_all(s: KState, c: u8) -> u8 {
    (if c & 1 != 0 { s.w.anc } else { 63u8 }) & (if c & 2 != 0 { s.t.anc } else { 63u8 }) & (if c
        & 4 != 0 { s.e1.anc } else { 63u8 }) & (if c & 8 != 0 { s.e2.anc } else { 63u8 }) & (if c
        & 16 != 0 { s.e3.anc } else { 63u8 }) & (if c & 32 != 0 { s.e4.anc } else { 63u8 })
}

/// `watched_paths_any`.
pub open spec fn kpaths_any(s: KState, c: u8) -> u8 {
    (if c & 1 != 0 { s.w.anc } else { 0u8 }) | (if c & 2 != 0 { s.t.anc } else { 0u8 }) | (if c & 4
        != 0 { s.e1.anc } else { 0u8 }) | (if c & 8 != 0 { s.e2.anc } else { 0u8 }) | (if c & 16
        != 0 { s.e3.anc } else { 0u8 }) | (if c & 32 != 0 { s.e4.anc } else { 0u8 })
}

/// `watched_slot_tree`.
pub open spec fn kslot_tree(s: KState, below: u8) -> u8 {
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

/// `watched_tree_of`.
pub open spec fn ktree_of(s: KState, tag: u8) -> u8 {
    if tag >= 0xC0u8 {
        (tag - 0xC0u8) as u8
    } else if tag & 63 != 0 {
        kslot_tree(s, tag & 63)
    } else {
        0u8
    }
}

/// `watched_slot_of`: the slots whose ancestors are `below`.
pub open spec fn kslot_of(s: KState, below: u8) -> u8 {
    m6(s.w.chosen && s.w.anc == below, s.t.chosen && s.t.anc == below, s.e1.chosen && s.e1.anc
        == below, s.e2.chosen && s.e2.anc == below, s.e3.chosen && s.e3.anc == below, s.e4.chosen
        && s.e4.anc == below)
}

// =============================================================================================
// Accesses
// =============================================================================================

/// `watched_apply`: `W`'s check (`check_fn` of bit 0) and every slot's step (`step_fn`).
pub open spec fn kapply(s: KState, local: u8, foreign: u8, is_write: bool) -> (u8, KState) {
    // A `Cell` slot sees no access.
    let local = local & !s.cell;
    let foreign = foreign & !s.cell;
    let lw = s.w.chosen && local & 1 != 0;
    let fw = s.w.chosen && foreign & 1 != 0;
    let code = check_fn(s.w, lw, fw, is_write);
    let ok = code == WATCHED_OK;
    (code, KState {
        w: step_fn(s.w, lw && ok, fw && ok, is_write),
        t: step_fn(s.t, s.t.chosen && local & 2 != 0 && ok, s.t.chosen && foreign & 2 != 0 && ok,
            is_write),
        e1: step_fn(s.e1, s.e1.chosen && local & 4 != 0 && ok, s.e1.chosen && foreign & 4 != 0
            && ok, is_write),
        e2: step_fn(s.e2, s.e2.chosen && local & 8 != 0 && ok, s.e2.chosen && foreign & 8 != 0
            && ok, is_write),
        e3: step_fn(s.e3, s.e3.chosen && local & 16 != 0 && ok, s.e3.chosen && foreign & 16 != 0
            && ok, is_write),
        e4: step_fn(s.e4, s.e4.chosen && local & 32 != 0 && ok, s.e4.chosen && foreign & 32 != 0
            && ok, is_write),
        any_write: s.any_write || (is_write && ok),
        ..s
    })
}

/// A slot's candidacy (`watched_candidates` for one slot): `cand_fn`, or an exposed `Cell` slot,
/// or an exposed `Cell` reborrowed from the slot (`cexp`), which allow any access.
pub open spec fn kcand(x: WatchedSlot, cell: bool, cexp: bool, is_write: bool) -> bool {
    cand_fn(x, is_write) || (x.chosen && ((x.exposed && cell) || cexp))
}

/// `watched_candidates`.
pub open spec fn kcands(s: KState, is_write: bool) -> u8 {
    m6(kcand(s.w, s.cell & 1 != 0, s.cexposed & 1 != 0, is_write), kcand(s.t, s.cell & 2 != 0,
        s.cexposed & 2 != 0, is_write), kcand(s.e1, s.cell & 4 != 0, s.cexposed & 4 != 0,
        is_write), kcand(s.e2, s.cell & 8 != 0, s.cexposed & 8 != 0, is_write), kcand(s.e3, s.cell
        & 16 != 0, s.cexposed & 16 != 0, is_write), kcand(s.e4, s.cell & 32 != 0, s.cexposed & 32
        != 0, is_write))
}

/// The slots that are Active or protected.
pub open spec fn kact_prot(s: KState) -> u8 {
    m6(s.w.active || s.w.protected, s.t.active || s.t.protected, s.e1.active || s.e1.protected,
        s.e2.active || s.e2.protected, s.e3.active || s.e3.protected, s.e4.active
        || s.e4.protected)
}

/// The wildcard-read rule: the slots whose `maybe_disabled` a wildcard access keeps although it
/// reads through them: on a read, those of `local0` (the source's own tree) that are Active or
/// protected. A protector end the run skips may have made them Frozen or conflicted, which a
/// read does not show.
pub open spec fn kkept(s: KState, is_write: bool, local0: u8) -> u8 {
    if is_write {
        0u8
    } else {
        kmaybe_disabled(s) & kact_prot(s) & local0
    }
}

pub open spec fn kkeep_slot(x: WatchedSlot, keep: bool) -> WatchedSlot {
    WatchedSlot { maybe_disabled: x.maybe_disabled || keep, ..x }
}

/// The state with `maybe_disabled` set again on the slots of `keep`.
pub open spec fn kkeep(s: KState, keep: u8) -> KState {
    KState {
        w: kkeep_slot(s.w, keep & 1 != 0),
        t: kkeep_slot(s.t, keep & 2 != 0),
        e1: kkeep_slot(s.e1, keep & 4 != 0),
        e2: kkeep_slot(s.e2, keep & 8 != 0),
        e3: kkeep_slot(s.e3, keep & 16 != 0),
        e4: kkeep_slot(s.e4, keep & 32 != 0),
        ..s
    }
}

/// The decision of `watched_wildcard` before its access: `WATCHED_OK` if the access runs.
pub open spec fn kwild_pre(s: KState, is_write: bool, own: u8, older: u8, has_older: bool) -> u8 {
    let chosen = kchosen(s);
    let cands = kcands(s, is_write) & !own;
    let main = if s.tree_count == 0 { chosen } else { ktree_slots(s, 0) };
    let main_cands = cands & main;
    let root = s.root_exposed;
    let main_all = kpaths_all(s, main_cands);
    let main_local = if root { 0u8 } else { main_all & main & !own };
    let above = if has_older { !older & 63u8 } else { 0u8 };
    if s.many_exposed {
        WATCHED_UNKNOWN_MANY_EXPOSED
    } else if kmaybe_disabled(s) & kexposed(s) & !own != 0 {
        WATCHED_UNKNOWN_WILDCARD
    } else if main_cands == 0 && !root {
        WATCHED_NOT_EXPOSED
    } else if has_older && !root && main_cands & older == 0 {
        WATCHED_NOT_EXPOSED
    } else if main_local & above != 0 {
        WATCHED_NOT_EXPOSED
    } else {
        WATCHED_OK
    }
}

/// The slots local to the wildcard access (`main_local`) and foreign to it (`wild_foreign`).
pub open spec fn kwild_local(s: KState, is_write: bool, own: u8) -> u8 {
    let chosen = kchosen(s);
    let cands = kcands(s, is_write) & !own;
    let main = if s.tree_count == 0 { chosen } else { ktree_slots(s, 0) };
    let main_cands = cands & main;
    if s.root_exposed {
        0u8
    } else {
        kpaths_all(s, main_cands) & main & !own
    }
}

pub open spec fn kwild_foreign(s: KState, is_write: bool, own: u8, older: u8, has_older: bool)
    -> u8 {
    let chosen = kchosen(s);
    let cands = kcands(s, is_write) & !own;
    let any = kpaths_any(s, cands);
    let above = if has_older { !older & 63u8 } else { 0u8 };
    chosen & !own & !kwild_local(s, is_write, own) & (!any | above)
}

/// `watched_wildcard` (the mask code's form: the access runs with no slot local or foreign
/// when the decision before it is not `OK`).
pub open spec fn kwild(s: KState, is_write: bool, own: u8, older: u8, has_older: bool, local0: u8,
    foreign0: u8) -> (u8, KState) {
    let pre = kwild_pre(s, is_write, own, older, has_older);
    let go = pre == WATCHED_OK;
    let gom: u8 = if go { 0xFFu8 } else { 0u8 };
    let r = kapply(s, (local0 | kwild_local(s, is_write, own)) & gom, (foreign0 | kwild_foreign(s,
        is_write, own, older, has_older)) & gom, is_write && go);
    let changed = ((kcands(r.1, false) ^ kcands(s, false)) | (kcands(r.1, true) ^ kcands(s, true)))
        & !own != 0;
    (if !go {
        pre
    } else if r.0 == WATCHED_OK && changed {
        WATCHED_UNKNOWN_WILDCARD
    } else {
        r.0
    }, kkeep(r.1, kkept(s, is_write, local0)))
}

/// The boolean code's form of `watched_wildcard`, with early returns.
pub open spec fn kwild_ret(s: KState, is_write: bool, own: u8, older: u8, has_older: bool,
    local0: u8, foreign0: u8) -> (u8, KState) {
    let pre = kwild_pre(s, is_write, own, older, has_older);
    if pre != WATCHED_OK {
        (pre, s)
    } else {
        let r = kapply(s, local0 | kwild_local(s, is_write, own), foreign0 | kwild_foreign(s,
            is_write, own, older, has_older), is_write);
        let s2 = kkeep(r.1, kkept(s, is_write, local0));
        if r.0 == WATCHED_OK && ((kcands(r.1, false) ^ kcands(s, false)) | (kcands(r.1, true)
            ^ kcands(s, true))) & !own != 0 {
            (WATCHED_UNKNOWN_WILDCARD, s2)
        } else {
            (r.0, s2)
        }
    }
}

/// `watched_wrote`.
pub open spec fn kwrote_slot(x: WatchedSlot, wrote: bool) -> WatchedSlot {
    WatchedSlot { since_write: x.since_write && !wrote, ..x }
}

pub open spec fn kwrote(s: KState, wrote: bool) -> KState {
    KState {
        w: kwrote_slot(s.w, wrote),
        t: kwrote_slot(s.t, wrote),
        e1: kwrote_slot(s.e1, wrote),
        e2: kwrote_slot(s.e2, wrote),
        e3: kwrote_slot(s.e3, wrote),
        e4: kwrote_slot(s.e4, wrote),
        ..s
    }
}

/// `watched_access_hint` (`watched_access` with `may_wild`).
pub open spec fn kaccess(s: KState, tag: u8, is_write: bool, may_wild: bool) -> (u8, KState) {
    // After a protected reference no slot can watch (`lost`), nothing is decided.
    if s.lost {
        (WATCHED_UNKNOWN, s)
    } else {
        if may_wild && s.exposed_values && tag == WATCHED_EXPOSED_TAG {
            if s.unknown_exposed {
                (WATCHED_UNKNOWN_EXPOSED, s)
            } else {
                kwild(s, is_write, 0, 0, false, 0, 0)
            }
        } else {
            let known = tag <= 0xCD;
            let mask = if known { 63u8 } else { 0u8 };
            let below = kbelow(tag);
            if s.tree_count == 0 || !known || ktree_of(s, tag) == 0 {
                let r = kapply(s, below, !below & mask, is_write);
                (if known { r.0 } else { WATCHED_UNKNOWN }, kwrote(r.1, known && r.0 == WATCHED_OK
                    && is_write))
            } else if s.unknown_exposed {
                (WATCHED_UNKNOWN_EXPOSED, s)
            } else {
                let tree = ktree_of(s, tag);
                let own = ktree_slots(s, tree);
                let older = if tree < 14 { s.tree_older[tree as int] } else { 0u8 };
                kwild(s, is_write, own, older, true, below, own & !below)
            }
        }
    }
}

/// `watched_dealloc_hint`.
pub open spec fn kdealloc(s: KState, tag: u8, may_wild: bool) -> (u8, KState) {
    let r = kaccess(s, tag, true, may_wild);
    if r.0 != WATCHED_OK {
        r
    } else if r.1.w.protected && r.1.w.strong && r.1.w.initialized {
        (WATCHED_PROTECTED_DEALLOC, r.1)
    } else {
        (WATCHED_OK, r.1)
    }
}

// =============================================================================================
// Retags
// =============================================================================================

/// `watched_cell_tag`.
pub open spec fn kcell_tag(parent: u8) -> u8 {
    if parent >= 0x40u8 && parent < 0x80u8 {
        (parent + 0x40u8) as u8
    } else if parent == 0u8 {
        0x80u8
    } else {
        parent
    }
}

/// `watched_new_tree`.
pub open spec fn knew_tree(s: KState, grow: bool) -> KState {
    if grow {
        KState {
            tree_count: (s.tree_count + 1) as u8,
            tree_older: s.tree_older.update(((s.tree_count + 1) % 14) as int, kchosen(s)),
            ..s
        }
    } else {
        s
    }
}

/// The retag's choices.
pub struct KNbPlan {
    pub wild: bool,
    pub other: bool,
    pub unknown: bool,
    pub is_cell: bool,
    pub new_tree: bool,
    pub tree_full: bool,
    pub fresh: bool,
    /// `fresh` and not a `Cell`: may fill `W` or `T`, or start a tree.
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

pub open spec fn knb_plan(s: KState, parent: u8, in_object: bool, covers: bool, in_cell: bool,
    freeze: bool, is_shared: bool, is_protected: bool, choice: u8, may_wild: bool) -> KNbPlan {
    let wild = may_wild && parent == WATCHED_EXPOSED_TAG;
    let other = parent == WATCHED_OTHER_TAG || !in_object;
    let unknown = (parent > 0xCD && !wild) || (wild && !s.exposed_values);
    let cellish = if covers { in_cell } else { !freeze };
    let is_cell = is_shared && cellish;
    let new_tree = s.exposed_values && wild;
    let tree_full = new_tree && s.tree_count >= 13;
    let fresh = !other && !unknown && !(is_cell && wild) && !tree_full;
    let fresh_ref = fresh && !is_cell;
    let grow = new_tree && fresh_ref;
    let tc = if grow { (s.tree_count + 1) as u8 } else { s.tree_count };
    let below = if new_tree || parent >= 0xC0u8 { 0u8 } else { parent & 63u8 };
    let tree = if tc == 0 { 0u8 } else if new_tree { tc } else { ktree_of(s, parent) };
    let k = s.expose_slots;
    let pick_w = fresh_ref && choice == 0 && !s.w.chosen;
    let pick_t = fresh_ref && choice == 1 && !s.t.chosen && is_protected;
    let pick_e1 = fresh && choice == 2 && !s.e1.chosen && k >= 1;
    let pick_e2 = fresh && choice == 3 && !s.e2.chosen && k >= 2 && s.e1.chosen;
    let pick_e3 = fresh && choice == 4 && !s.e3.chosen && k >= 3 && s.e2.chosen;
    let pick_e4 = fresh && choice == 5 && !s.e4.chosen && k >= 4 && s.e3.chosen;
    let picked = m6(pick_w, pick_t, pick_e1, pick_e2, pick_e3, pick_e4);
    KNbPlan {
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

/// The state after `watched_new_borrow_hint`.
pub open spec fn knb_state(s: KState, parent: u8, in_object: bool, covers: bool, in_cell: bool,
    freeze: bool, is_shared: bool, is_protected: bool, is_strong: bool, choice: u8, may_wild: bool)
    -> KState {
    let p = knb_plan(s, parent, in_object, covers, in_cell, freeze, is_shared, is_protected, choice,
        may_wild);
    let s1 = knew_tree(s, p.grow);
    let a = s.any_write;
    // A `Cell` slot: valid, Reserved-like bits that no access changes, not protected and not
    // initialized.
    let c = p.is_cell;
    let cv = covers && !c;
    let sh = is_shared && !c;
    let pr = is_protected && !c;
    let cell_m = if c { 0xFFu8 } else { 0u8 };
    KState {
        w: fill_fn(s.w, p.pick_w, p.anc, p.tree, cv, p.interior, sh, pr, is_strong, a),
        t: fill_fn(s.t, p.pick_t, p.anc, p.tree, cv, p.interior, sh, pr, is_strong, a),
        e1: fill_fn(s.e1, p.pick_e1, p.anc, p.tree, cv, p.interior, sh, pr, is_strong, a),
        e2: fill_fn(s.e2, p.pick_e2, p.anc, p.tree, cv, p.interior, sh, pr, is_strong, a),
        e3: fill_fn(s.e3, p.pick_e3, p.anc, p.tree, cv, p.interior, sh, pr, is_strong, a),
        e4: fill_fn(s.e4, p.pick_e4, p.anc, p.tree, cv, p.interior, sh, pr, is_strong, a),
        cell: (p.picked & cell_m) | (!p.picked & s.cell),
        cexposed: s.cexposed & !p.picked,
        lost: s.lost || (p.tree_full && is_protected && !p.is_cell),
        ..s1
    }
}

/// The tag `watched_new_borrow_hint` returns.
pub open spec fn knb_tag(s: KState, parent: u8, in_object: bool, covers: bool, in_cell: bool,
    freeze: bool, is_shared: bool, is_protected: bool, choice: u8, may_wild: bool) -> u8 {
    let p = knb_plan(s, parent, in_object, covers, in_cell, freeze, is_shared, is_protected, choice,
        may_wild);
    if p.other {
        WATCHED_OTHER_TAG
    } else if p.unknown || (p.is_cell && p.wild) || p.tree_full {
        WATCHED_UNKNOWN_TAG
    } else if p.picked != 0 {
        0x40u8 | p.anc
    } else if p.is_cell {
        kcell_tag(parent)
    } else if p.below != 0 {
        p.below
    } else {
        (0xC0u8 + (p.tree % 14)) as u8
    }
}

// =============================================================================================
// Exposure
// =============================================================================================

/// `watched_expose`.
pub open spec fn kexpose(s: KState, tag: u8, trk: bool) -> (bool, KState) {
    if tag == WATCHED_EXPOSED_TAG || tag == WATCHED_OTHER_TAG {
        (true, s)
    } else if tag > 0xCD {
        (true, if trk { KState { unknown_exposed: true, ..s } } else { s })
    } else if tag == 0 {
        (true, if trk { KState { root_exposed: true, ..s } } else { s })
    } else if tag >= 0x40u8 && tag < 0x80u8 {
        // A slot's own reference (a `Cell` slot's too): that slot is exposed. A tag of that kind
        // names a filled slot in every reachable state; if none, the exposed tag is unknown (a
        // fail-closed default).
        let b = tag & 63u8;
        (true, KState {
            w: WatchedSlot { exposed: s.w.exposed || (s.w.chosen && s.w.anc == b), ..s.w },
            t: WatchedSlot { exposed: s.t.exposed || (s.t.chosen && s.t.anc == b), ..s.t },
            e1: WatchedSlot { exposed: s.e1.exposed || (s.e1.chosen && s.e1.anc == b), ..s.e1 },
            e2: WatchedSlot { exposed: s.e2.exposed || (s.e2.chosen && s.e2.anc == b), ..s.e2 },
            e3: WatchedSlot { exposed: s.e3.exposed || (s.e3.chosen && s.e3.anc == b), ..s.e3 },
            e4: WatchedSlot { exposed: s.e4.exposed || (s.e4.chosen && s.e4.anc == b), ..s.e4 },
            unknown_exposed: s.unknown_exposed || (trk && kslot_of(s, b) == 0u8),
            ..s
        })
    } else if kcell_mark_first(s, tag) {
        // A `Cell` that no slot holds, reborrowed from the slot whose ancestors are its `below`
        // (from the root if empty), with no wildcard tree created after that slot: its exposure
        // is the slot's `Cell` exposure (`cexposed`), or, of the root, the root's.
        let b = tag & 63u8;
        if b == 0 {
            (true, if trk { KState { root_exposed: true, ..s } } else { s })
        } else {
            let which = kslot_of(s, b);
            (true, KState {
                cexposed: s.cexposed | which,
                unknown_exposed: s.unknown_exposed || (trk && which == 0u8),
                ..s
            })
        }
    } else if !trk {
        (true, s)
    } else {
        let k = s.expose_slots;
        let full = (k < 1 || (s.e1.chosen && s.e1.exposed)) && (k < 2 || (s.e2.chosen
            && s.e2.exposed)) && (k < 3 || (s.e3.chosen && s.e3.exposed)) && (k < 4 || (s.e4.chosen
            && s.e4.exposed));
        (full, if full { KState { many_exposed: true, ..s } } else { s })
    }
}

/// The first case of `watched_expose` for a `Cell` mark (kind 2): no wildcard tree, or the slot
/// it was reborrowed from is not older than the latest tree.
pub open spec fn kcell_mark_first(s: KState, tag: u8) -> bool {
    &&& tag >> 6u8 == 2u8
    &&& (s.tree_count == 0 || kslot_of(s, tag & 63u8) & !s.tree_older[(s.tree_count % 14) as int]
        != 0u8)
}

// =============================================================================================
// Protector ends
// =============================================================================================

/// `watched_skipped`.
pub open spec fn kskipped(s: KState, mine: u8) -> u8 {
    m6(s.w.chosen && s.w.tree != 0 && s.tree_older[(s.w.tree % 14) as int] & mine != 0, s.t.chosen
        && s.t.tree != 0 && s.tree_older[(s.t.tree % 14) as int] & mine != 0, s.e1.chosen
        && s.e1.tree != 0 && s.tree_older[(s.e1.tree % 14) as int] & mine != 0, s.e2.chosen
        && s.e2.tree != 0 && s.tree_older[(s.e2.tree % 14) as int] & mine != 0, s.e3.chosen
        && s.e3.tree != 0 && s.tree_older[(s.e3.tree % 14) as int] & mine != 0, s.e4.chosen
        && s.e4.tree != 0 && s.tree_older[(s.e4.tree % 14) as int] & mine != 0)
}

/// A skipped protector end's bookkeeping for one slot (`watched_slot_skip_end`, with the slot's
/// bit of `watched_wild_slots` as `wild`).
pub open spec fn kskip_slot(x: WatchedSlot, skipped: bool, above: bool, wild: bool) -> WatchedSlot {
    let changeable = x.chosen && x.valid && !(x.interior && !x.active);
    WatchedSlot {
        maybe_disabled: x.maybe_disabled || (skipped && changeable && x.since_write
            && x.after_write && !x.initialized && !above) || (skipped && changeable && wild),
        ..x
    }
}

/// The parts of `watched_end_protector`'s computation.
pub struct KEndPlan {
    pub known: bool,
    pub below: u8,
    pub kind: u8,
    pub ends: u8,
    pub is_w: bool,
    pub is_t: bool,
    pub skipped: bool,
    pub wild_slots: u8,
}

pub open spec fn kend_plan(s: KState, tag: u8) -> KEndPlan {
    let known = tag <= 0xCD;
    let below = kbelow(tag);
    let kind = if known { tag >> 6u8 } else { 0u8 };
    let is_own = below != 0 && kind == 1;
    let ends = if is_own { kslot_of(s, below) } else { 0u8 };
    KEndPlan {
        known,
        below,
        kind,
        ends,
        is_w: ends & 1 != 0,
        is_t: ends & 2 != 0,
        skipped: (below != 0 && kind == 0) || (known && kind == 3) || (ends & !3u8 & !s.cell != 0),
        wild_slots: kwild_slots(s),
    }
}

/// The state after the skipped-end bookkeeping.
pub open spec fn kend_skip(s: KState, tag: u8) -> KState {
    let p = kend_plan(s, tag);
    KState {
        // A `Cell` slot is not changeable: it records no skipped end.
        w: kskip_slot(s.w, p.skipped && s.cell & 1 == 0, p.below & 1 != 0, p.wild_slots & 1 != 0),
        t: kskip_slot(s.t, p.skipped && s.cell & 2 == 0, p.below & 2 != 0, p.wild_slots & 2 != 0),
        e1: kskip_slot(s.e1, p.skipped && s.cell & 4 == 0, p.below & 4 != 0, p.wild_slots & 4 != 0),
        e2: kskip_slot(s.e2, p.skipped && s.cell & 8 == 0, p.below & 8 != 0, p.wild_slots & 8 != 0),
        e3: kskip_slot(s.e3, p.skipped && s.cell & 16 == 0, p.below & 16 != 0, p.wild_slots & 16
            != 0),
        e4: kskip_slot(s.e4, p.skipped && s.cell & 32 == 0, p.below & 32 != 0, p.wild_slots & 32
            != 0),
        ..s
    }
}

/// The protector end access of `watched_end_protector`, on the state after the bookkeeping.
pub struct KEndAcc {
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

pub open spec fn kend_acc(s: KState, s1: KState, tag: u8) -> KEndAcc {
    let p = kend_plan(s, tag);
    let bit = p.ends & 3u8;
    let applies = (p.is_w && s1.w.protected && s1.w.initialized && s1.w.valid) || (p.is_t
        && s1.t.protected && s1.t.initialized && s1.t.valid);
    let is_write = (p.is_w && s1.w.active && !s1.w.frozen) || (p.is_t && s1.t.active
        && !s1.t.frozen);
    let anc = if p.is_w { s1.w.anc } else if p.is_t { s1.t.anc } else { 0u8 };
    let chosen = kchosen(s1);
    let in_wild_tree = applies && bit & p.wild_slots != 0;
    let many = applies && !in_wild_tree && s1.many_exposed && p.wild_slots != 0;
    let descendants = kholders(s1, bit) & !bit;
    let mine = (descendants | bit) & (kexposed(s1) | s1.cexposed);
    let skip = if p.wild_slots != 0 && mine != 0 { kskipped(s1, mine) } else { 0u8 };
    let go = applies && !in_wild_tree && !many;
    KEndAcc {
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

pub open spec fn kunprotect(s: KState, ends: u8) -> KState {
    KState {
        w: unprotect_fn(s.w, ends & 1 != 0),
        t: unprotect_fn(s.t, ends & 2 != 0),
        e1: unprotect_fn(s.e1, ends & 4 != 0),
        e2: unprotect_fn(s.e2, ends & 8 != 0),
        e3: unprotect_fn(s.e3, ends & 16 != 0),
        e4: unprotect_fn(s.e4, ends & 32 != 0),
        ..s
    }
}

/// `watched_end_protector`.
pub open spec fn kend(s: KState, tag: u8) -> (u8, KState) {
    // After a protected reference no slot can watch (`lost`), nothing is decided.
    if s.lost {
        (WATCHED_UNKNOWN, s)
    } else {
        let p = kend_plan(s, tag);
        let s1 = kend_skip(s, tag);
        let a = kend_acc(s, s1, tag);
        let r = kapply(s1, a.local, a.foreign, a.go && a.is_write);
        // An own reference names a filled slot in every reachable state; if none, the end is
        // undecided (a fail-closed default).
        let orphan = p.below != 0 && p.kind == 1 && p.ends == 0;
        (if orphan {
            WATCHED_UNKNOWN
        } else if a.in_wild_tree {
            WATCHED_UNKNOWN_WILDCARD
        } else if a.many {
            WATCHED_UNKNOWN_MANY_EXPOSED
        } else {
            r.0
        }, kunprotect(r.1, p.ends))
    }
}

// =============================================================================================
// Initialization
// =============================================================================================

pub open spec fn kinit(s: KState, obj: usize, offset: usize, k: u8) -> bool {
    &&& s.tracked_object_id == obj
    &&& s.tracked_offset == offset
    &&& s.expose_slots == (if k > 4 { 4u8 } else { k })
    &&& s.w == slot_empty_fn() && s.t == slot_empty_fn()
    &&& s.e1 == slot_empty_fn() && s.e2 == slot_empty_fn()
    &&& s.e3 == slot_empty_fn() && s.e4 == slot_empty_fn()
    &&& s.cell == 0 && s.cexposed == 0
    &&& !s.any_write && !s.root_exposed && !s.unknown_exposed && !s.exposed_values
        && !s.many_exposed && !s.lost
    &&& s.tree_count == 0
    &&& s.tree_older.len() == 14
    &&& forall|i: int| 0 <= i < 14 ==> s.tree_older[i] == 0
}

pub open spec fn kcovers(s: KState, obj: usize, offset: usize, size: usize) -> bool {
    s.tracked_object_id == obj && s.tracked_offset >= offset && s.tracked_offset - offset < size
}

// =============================================================================================
// Loops with a contract
// =============================================================================================

/// An interior-mutable Reserved slot of the snapshot that no write of the loop is local to
/// (outside `may_activate`): no foreign access changes it, and only a local write makes it
/// Active, so it stays valid at every head; the latch checks that each iteration kept it so.
pub open spec fn krim(x: WatchedSlot, may_activate: bool) -> bool {
    x.interior && !x.active && !x.frozen && !may_activate
}

/// `watched_slot_loop_head` for one slot `x` of the snapshot, with the slot's bits of the
/// roots and of the nondeterministic choices.
pub open spec fn khead_slot(x: WatchedSlot, common: bool, writers: bool, may_activate: bool,
    init_ok: bool, v_valid: bool, v_active: bool, v_frozen: bool, v_conflicted: bool,
    v_initialized: bool) -> WatchedSlot {
    let keep = x.chosen;
    WatchedSlot {
        valid: keep && x.valid && (v_valid || writers || common || krim(x, may_activate)),
        active: keep && (x.active || (v_active && may_activate)),
        frozen: keep && (x.frozen || (v_frozen && !common)),
        conflicted: keep && (x.conflicted || (v_conflicted && x.protected && !common)),
        initialized: keep && (x.initialized || (v_initialized && (init_ok || !x.protected))),
        ..x
    }
}

/// The head's consistency condition for one slot (newly Frozen only from Active, never an
/// interior-mutable Reserved, conflicted only while Reserved, Active only if initialized).
pub open spec fn khead_ok(e: WatchedSlot, x: WatchedSlot) -> bool {
    &&& !(x.frozen && !e.frozen && !x.active)
    &&& !(x.frozen && e.interior && !x.active)
    &&& !(x.conflicted && (x.active || x.frozen))
    &&& !(x.active && !x.initialized)
}

/// `watched_loop_head`: the result and the state.
pub open spec fn khead(e: KState, common: u8, writers: u8, may_activate: u8, inits: u8,
    v_valid: u8, v_active: u8, v_frozen: u8, v_conflicted: u8, v_initialized: u8,
    v_unknown_exposed: bool) -> KState {
    KState {
        w: khead_slot(e.w, common & 1 != 0, writers & 1 != 0, may_activate & 1 != 0, inits & 1 != 0, v_valid & 1
            != 0, v_active & 1 != 0, v_frozen & 1 != 0, v_conflicted & 1 != 0, v_initialized & 1
            != 0),
        t: khead_slot(e.t, common & 2 != 0, writers & 2 != 0, may_activate & 2 != 0, inits & 2 != 0, v_valid & 2
            != 0, v_active & 2 != 0, v_frozen & 2 != 0, v_conflicted & 2 != 0, v_initialized & 2
            != 0),
        e1: khead_slot(e.e1, common & 4 != 0, writers & 4 != 0, may_activate & 4 != 0, inits & 4 != 0, v_valid & 4
            != 0, v_active & 4 != 0, v_frozen & 4 != 0, v_conflicted & 4 != 0, v_initialized & 4
            != 0),
        e2: khead_slot(e.e2, common & 8 != 0, writers & 8 != 0, may_activate & 8 != 0, inits & 8 != 0, v_valid & 8
            != 0, v_active & 8 != 0, v_frozen & 8 != 0, v_conflicted & 8 != 0, v_initialized & 8
            != 0),
        e3: khead_slot(e.e3, common & 16 != 0, writers & 16 != 0, may_activate & 16 != 0, inits & 16 != 0, v_valid
            & 16 != 0, v_active & 16 != 0, v_frozen & 16 != 0, v_conflicted & 16 != 0,
            v_initialized & 16 != 0),
        e4: khead_slot(e.e4, common & 32 != 0, writers & 32 != 0, may_activate & 32 != 0, inits & 32 != 0, v_valid
            & 32 != 0, v_active & 32 != 0, v_frozen & 32 != 0, v_conflicted & 32 != 0,
            v_initialized & 32 != 0),
        unknown_exposed: e.unknown_exposed || v_unknown_exposed,
        ..e
    }
}

pub open spec fn khead_result(e: KState, h: KState) -> bool {
    &&& khead_ok(e.w, h.w) && khead_ok(e.t, h.t) && khead_ok(e.e1, h.e1)
    &&& khead_ok(e.e2, h.e2) && khead_ok(e.e3, h.e3) && khead_ok(e.e4, h.e4)
}

/// `watched_slot_loop_latch`: whether the slot `x` at the latch kept what the head assumed of
/// the snapshot's slot `e`.
pub open spec fn klatch_slot(x: WatchedSlot, e: WatchedSlot, common: bool, writers: bool,
    may_activate: bool, init_ok: bool) -> bool {
    let x_active = x.valid && !x.frozen && x.active;
    let x_same_reserved = x.valid && !x.frozen && !x.active && x.conflicted == e.conflicted
        && x.interior == e.interior;
    let keep = (!e.valid && !x.valid) || (e.valid && e.frozen && x.valid && x.frozen) || (e.valid
        && !e.frozen && e.active && x_active) || (e.valid && !e.frozen && !e.active && (
    x_same_reserved || (!e.conflicted && x_active)));
    let lost = (writers || krim(e, may_activate)) && e.valid && !x.valid;
    let activated = !may_activate && e.valid && !e.frozen && !e.active && x.valid && (x.frozen
        || x.active);
    let inited = !init_ok && e.protected && !e.initialized && x.initialized;
    e.chosen ==> !((common && !keep) || lost || activated || inited)
}

/// `watched_loop_latch`. An iteration that loses a protected reference no slot can watch fails
/// the latch (`lost`).
pub open spec fn klatch(s: KState, e: KState, common: u8, writers: u8, may_activate: u8,
    inits: u8) -> bool {
    &&& e.lost || !s.lost
    &&& klatch_slot(s.w, e.w, common & 1 != 0, writers & 1 != 0, may_activate & 1 != 0,
        inits & 1 != 0)
    &&& klatch_slot(s.t, e.t, common & 2 != 0, writers & 2 != 0, may_activate & 2 != 0,
        inits & 2 != 0)
    &&& klatch_slot(s.e1, e.e1, common & 4 != 0, writers & 4 != 0, may_activate & 4 != 0,
        inits & 4 != 0)
    &&& klatch_slot(s.e2, e.e2, common & 8 != 0, writers & 8 != 0, may_activate & 8 != 0,
        inits & 8 != 0)
    &&& klatch_slot(s.e3, e.e3, common & 16 != 0, writers & 16 != 0, may_activate & 16 != 0,
        inits & 16 != 0)
    &&& klatch_slot(s.e4, e.e4, common & 32 != 0, writers & 32 != 0, may_activate & 32 != 0,
        inits & 32 != 0)
}

/// `watched_loop_root_below`.
pub open spec fn kroot_below(s: KState, tag: u8) -> u8 {
    if tag > 0xCD {
        64u8
    } else if s.tree_count != 0 && ktree_of(s, tag) != 0 {
        64u8
    } else {
        kbelow(tag)
    }
}

/// `watched_loop_usable`: `W`'s check of a local access in `s` (`check_fn`), if `W` is above
/// the pointer and the access passed in `e`.
pub open spec fn kusable(s: KState, e: KState, tag: u8, is_write: bool) -> u8 {
    let main = if s.tree_count == 0 { tag <= 0xCD } else { tag <= 0xCD && ktree_of(s, tag) == 0 };
    let in_w = main && kbelow(tag) & 1 != 0 && e.w.chosen;
    if in_w && check_fn(e.w, true, false, is_write) == WATCHED_OK {
        check_fn(s.w, true, false, is_write)
    } else {
        WATCHED_OK
    }
}

// =============================================================================================
// Bits
// =============================================================================================

pub open spec fn is_bit(b: u8) -> bool {
    b == 1 || b == 2 || b == 4 || b == 8 || b == 16 || b == 32
}

pub broadcast proof fn lemma_mb_and(a: u8, c: u8, b: u8)
    requires
        is_bit(b),
    ensures
        (#[trigger] ((a & c) & b) != 0) == ((a & b != 0) && (c & b != 0)),
{
    assert(((a & c) & b != 0) == ((a & b != 0) && (c & b != 0))) by (bit_vector)
        requires
            b == 1 || b == 2 || b == 4 || b == 8 || b == 16 || b == 32,
    ;
}

pub broadcast proof fn lemma_mb_or(a: u8, c: u8, b: u8)
    requires
        is_bit(b),
    ensures
        (#[trigger] ((a | c) & b) != 0) == ((a & b != 0) || (c & b != 0)),
{
    assert(((a | c) & b != 0) == ((a & b != 0) || (c & b != 0))) by (bit_vector)
        requires
            b == 1 || b == 2 || b == 4 || b == 8 || b == 16 || b == 32,
    ;
}

pub broadcast proof fn lemma_mb_xor(a: u8, c: u8, b: u8)
    requires
        is_bit(b),
    ensures
        (#[trigger] ((a ^ c) & b) != 0) == ((a & b != 0) != (c & b != 0)),
{
    assert(((a ^ c) & b != 0) == ((a & b != 0) != (c & b != 0))) by (bit_vector)
        requires
            b == 1 || b == 2 || b == 4 || b == 8 || b == 16 || b == 32,
    ;
}

pub broadcast proof fn lemma_mb_not(a: u8, b: u8)
    requires
        is_bit(b),
    ensures
        (#[trigger] ((!a) & b) != 0) == !(a & b != 0),
{
    assert(((!a) & b != 0) == !(a & b != 0)) by (bit_vector)
        requires
            b == 1 || b == 2 || b == 4 || b == 8 || b == 16 || b == 32,
    ;
}

pub broadcast proof fn lemma_mb_consts(b: u8)
    requires
        is_bit(b),
    ensures
        #[trigger] (0xFFu8 & b) != 0,
        (0u8 & b) == 0,
        (63u8 & b) != 0,
{
    assert((0xFFu8 & b) != 0 && (0u8 & b) == 0 && (63u8 & b) != 0) by (bit_vector)
        requires
            b == 1 || b == 2 || b == 4 || b == 8 || b == 16 || b == 32,
    ;
}

/// `a & c` is at most `a` and at most `c`.
pub broadcast proof fn lemma_mb_and_le(a: u8, c: u8)
    ensures
        #[trigger] (a & c) <= a,
        (a & c) <= c,
{
    assert((a & c) <= a && (a & c) <= c) by (bit_vector);
}

pub broadcast group group_mbits {
    lemma_mb_and,
    lemma_mb_or,
    lemma_mb_xor,
    lemma_mb_not,
    lemma_mb_consts,
    lemma_mb_and_le,
}

} // verus!
