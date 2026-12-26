// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! The code of footprint contracts against the model of `watched_stub.rs`: the pure
//! functions of `../src/aliasing_footprint_monitor.rs` (`kani_aliasing_footprint_monitor!`, which
//! Kani expands in the mask monitor's module) compute the spec functions below, and those are the
//! model's end check, havoc and simulation check on the view `sview` of the mask state's slots
//! `W` and `T`.
//!
//! Needs the mask code's annotations (`--cfg watched_annot`, see README.md) and this file's own
//! for `aliasing_footprint_monitor.rs` (`--cfg fp_annot`, with
//! `footprint_monitor_annotations.patch`; see README.md).

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::{Perm, perm_le};
use crate::{WNode, K, kstep, w_local, w_foreign, wn_ok, anc_ok};
use crate::watched_impl::{WatchedSlot, check_fn, step_fn};
use crate::watched_compose::{slot_node, slot_ok, slot_perm, kind_of, lemma_slot_check};
use crate::watched_kspec::{is_bit, m6};
use crate::watched_impl_m::*;
use crate::watched_stub::{SMon, SPtr, Own, SOut2, dom, dom_check, sn_ok, endcheck, mon_ok, ptr_ok,
    sapply, sacc, bk, srej, sadv, anc_inv};

include!("../src/aliasing_footprint_monitor.rs");
kani_aliasing_footprint_monitor!();

verus! {

// =============================================================================================
// The functions, as spec functions
// =============================================================================================

/// `watched_dom_slots`.
pub open spec fn fdom_fn(new: WatchedState, old: WatchedState, m: u8) -> bool {
    let a_d = !new.valid;
    let a_f = new.valid & new.frozen;
    let a_a = new.valid & !new.frozen & new.active;
    let a_r = new.valid & !new.frozen & !new.active;
    let a_rim = a_r & new.interior;
    let a_r1 = a_r & !new.interior & new.conflicted;
    let a_r0 = a_r & !new.interior & !new.conflicted;
    let b_d = !old.valid;
    let b_f = old.valid & old.frozen;
    let b_a = old.valid & !old.frozen & old.active;
    let b_r = old.valid & !old.frozen & !old.active;
    let b_rim = b_r & old.interior;
    let b_r1 = b_r & !old.interior & old.conflicted;
    let b_r0 = b_r & !old.interior & !old.conflicted;
    let le = (b_d & a_d) | (b_f & (a_f | a_d)) | (b_a & (a_a | a_f | a_d)) | (b_rim & (a_rim | a_a
        | a_f | a_d)) | (b_r0 & (a_r0 | a_r1 | a_a | a_f | a_d)) | (b_r1 & (a_r1 | a_a | a_f | a_d));
    let conflicted = !b_r1 | a_r1 | a_d;
    let frozen_init = !(a_f & !b_f) | new.initialized;
    let init = !(old.protected & old.initialized) | new.initialized;
    let protector = !(new.protected ^ old.protected) & !(new.strong ^ old.strong);
    let protected_frozen = !(old.protected & a_f & !b_f);
    let protected_disabled = !(old.protected & old.initialized & !b_d & a_d);
    let ok = le & conflicted & frozen_init & init & protector & protected_frozen & protected_disabled;
    ok & m == m
}

/// `watched_fp_havoc`'s new state.
pub open spec fn fhavoc_rel(s0: WatchedState, s: WatchedState, pick: u8, valid: u8, active: u8,
    frozen: u8, conflicted: u8, interior: u8, protected: u8, strong: u8, initialized: u8, rel: u8)
    -> bool {
    let chosen = pick & 3;
    let both = chosen == 3;
    let w_above_t = both && (rel & 3 == 1);
    let t_above_w = both && (rel & 3 == 2);
    &&& s.tracked_object_id == s0.tracked_object_id
    &&& s.tracked_offset == s0.tracked_offset
    &&& s.expose_slots == s0.expose_slots
    &&& s.chosen == chosen
    &&& s.valid == valid & chosen
    &&& s.active == active & chosen
    &&& s.frozen == frozen & chosen
    &&& s.conflicted == conflicted & chosen
    &&& s.interior == interior & chosen
    &&& s.protected == protected & chosen
    &&& s.strong == strong & chosen
    &&& s.initialized == initialized & chosen
    &&& s.anc_w == ((chosen & 1) | (if t_above_w { 2u8 } else { 0u8 }))
    &&& s.anc_t == ((chosen & 2) | (if w_above_t { 1u8 } else { 0u8 }))
    &&& s.exposed == 0 && s.maybe_disabled == 0 && s.since_write == 0 && s.after_write == 0
    &&& s.anc_e1 == 0 && s.anc_e2 == 0 && s.anc_e3 == 0 && s.anc_e4 == 0
    &&& s.tree_w == 0 && s.tree_t == 0 && s.tree_e1 == 0 && s.tree_e2 == 0 && s.tree_e3 == 0
        && s.tree_e4 == 0
    &&& !s.any_write && !s.root_exposed && !s.unknown_exposed && !s.exposed_values
        && !s.many_exposed
    &&& s.tree_count == 0
}

/// `watched_fp_havoc`'s result: the state is one the monitor reaches without an earlier
/// violation (exactly those encodings).
pub open spec fn fhavoc_ok(s: WatchedState) -> bool {
    (s.active & !s.initialized) | (s.conflicted & !s.protected) | (s.conflicted & (s.active
        | s.frozen)) | (s.interior & s.protected) | (s.interior & s.frozen & !s.active) | (
    s.interior & !s.valid & !s.active) | (s.protected & s.initialized & !s.valid) | (s.protected
        & s.valid & s.frozen & s.active) | (s.strong & !s.protected) == 0
}

/// `watched_fp_havoc_tag`.
pub open spec fn fhtag_fn(s: WatchedState, raw: u8) -> (u8, bool) {
    let below = raw & s.chosen;
    let closed = ((below & 1 == 0) || (s.anc_w & !below == 0)) && ((below & 2 == 0) || (s.anc_t
        & !below == 0)) && ((below & 4 == 0) || (s.anc_e1 & !below == 0)) && ((below & 8 == 0) || (
    s.anc_e2 & !below == 0)) && ((below & 16 == 0) || (s.anc_e3 & !below == 0)) && ((below & 32
        == 0) || (s.anc_e4 & !below == 0));
    (below, closed)
}

/// `watched_fp_violation`.
pub open spec fn fviol_fn(s: WatchedState, tag: u8, is_write: bool) -> bool {
    let main = (tag <= 0xE0) && ((s.tree_count == 0) || (mtree_of_fn(s, tag) == 0));
    let below: u8 = if tag < WATCHED_TREE_TAG { tag & WATCHED_ALL_SLOTS } else { 0 };
    let local = below & s.chosen;
    let foreign = !below & s.chosen & s.valid;
    let wm: u8 = if is_write { 0xFF } else { 0 };
    let bad = (local & !s.valid) | (wm & local & s.frozen) | (wm & local & s.protected
        & s.conflicted) | (wm & foreign & !(s.interior & !s.active) & s.protected & s.initialized) | (
    !wm & foreign & s.protected & s.active & !s.frozen);
    main && (bad != 0)
}

/// `watched_fp_closed_w`: every slot in `below` has its ancestors in `below`, with `anc_w` as
/// `W`'s.
pub open spec fn fclosed_w_fn(s: WatchedState, below: u8, anc_w: u8) -> bool {
    &&& (below & 1 == 0) || (anc_w & !below == 0)
    &&& (below & 2 == 0) || (s.anc_t & !below == 0)
    &&& (below & 4 == 0) || (s.anc_e1 & !below == 0)
    &&& (below & 8 == 0) || (s.anc_e2 & !below == 0)
    &&& (below & 16 == 0) || (s.anc_e3 & !below == 0)
    &&& (below & 32 == 0) || (s.anc_e4 & !below == 0)
}

/// `watched_fp_main_slots`.
pub open spec fn fmain_slots_fn(s: WatchedState) -> u8 {
    if s.tree_count == 0 { s.chosen } else { mtree_slots_fn(s, 0) }
}

/// `watched_fp_own_tag`.
pub open spec fn fown_tag_fn(s: WatchedState, tag: u8) -> bool {
    if tag < WATCHED_TREE_TAG {
        (s.tree_count == 0) || (mtree_of_fn(s, tag) == 0)
    } else {
        tag == WATCHED_TREE_TAG
    }
}

/// `watched_fp_usable`: only `W` and `T`.
pub open spec fn fusable_fn(s: WatchedState, tag: u8, is_write: bool) -> bool {
    let below = crate::watched_kspec::kbelow(tag) & s.chosen & 3;
    let wm: u8 = if is_write { 0xFF } else { 0 };
    let bad = (below & !s.valid) | (wm & below & s.valid & s.frozen) | (wm & below & s.protected
        & s.conflicted);
    !fown_tag_fn(s, tag) || (bad == 0)
}

/// `watched_fp_on_path`: only `W` and `T`.
pub open spec fn fonpath_fn(s: WatchedState, tag: u8) -> bool {
    s.chosen & s.valid & !crate::watched_kspec::kbelow(tag) & 3 == 0
}

/// `watched_fp_above`: only `W` and `T`.
pub open spec fn fabove_fn(s: WatchedState, a: u8, b: u8) -> bool {
    crate::watched_kspec::kbelow(a) & s.chosen & !crate::watched_kspec::kbelow(b) & 3 == 0
}

/// `watched_fp_loop_key`.
pub open spec fn fkey_fn(s: WatchedState, tag: u8, in_tracked: bool) -> u8 {
    if in_tracked && fown_tag_fn(s, tag) { crate::watched_kspec::kbelow(tag) } else { 0x40 }
}

/// `fp_loop_rel`: only `W` and `T`.
pub open spec fn frel_fn(e: WatchedState, a: u8, b: u8, with_w: bool) -> bool {
    let m = (e.chosen & 3) | (if with_w { 1u8 } else { 0u8 });
    (a >= 0x40) || (b >= 0x40) || (a & !b & m == 0)
}

/// `fp_loop_consistent`: only `W` and `T`; for an exact root (`exact`), its writes activate only
/// the slots above it.
pub open spec fn fcons_fn(s: WatchedState, e: WatchedState, common: u64, writers: u64, actives: u64,
    tag: u8, is_write: bool, exact: bool) -> bool {
    if tag == WATCHED_UNKNOWN_TAG || tag == WATCHED_OTHER_TAG {
        true
    } else if !fown_tag_fn(s, tag) {
        false
    } else {
        let below = crate::watched_kspec::kbelow(tag);
        let filled = e.chosen & 3;
        let act = if exact {
            below & 3
        } else if tag == WATCHED_ROOT_TAG {
            WATCHED_ALL_SLOTS
        } else {
            mholders_fn(e, below & 3)
        };
        ((common as u8) & !below & filled == 0) && (!is_write || (((writers as u8) & !below & filled
            == 0) && (act & !(actives as u8) & filled == 0)))
    }
}

/// `watched_fp_loop_w`.
pub open spec fn floop_w_fn(e: WatchedState, fill: bool, raw: u8) -> (bool, u8, bool) {
    let fill = fill && (e.chosen & 1 == 0);
    let anc = raw & fmain_slots_fn(e) & !1u8;
    let ok = !fill || fclosed_w_fn(e, anc, e.anc_w);
    (fill, if fill { anc | 1 } else { 0 }, ok)
}

/// `watched_fp_loop_tag`.
pub open spec fn floop_tag_fn(e: WatchedState, fill: bool, anc: u8, raw: u8) -> (u8, bool) {
    let slots = fmain_slots_fn(e) | (if fill { 1u8 } else { 0u8 });
    let below = raw & WATCHED_ALL_SLOTS & slots;
    let anc_w = if fill { anc } else { e.anc_w };
    let closed = fclosed_w_fn(e, below, anc_w);
    let own_of = ((slots & 1 != 0) && (anc_w == below)) || ((slots & 2 != 0) && (e.anc_t == below))
        || ((slots & 4 != 0) && (e.anc_e1 == below)) || ((slots & 8 != 0) && (e.anc_e2 == below))
        || ((slots & 16 != 0) && (e.anc_e3 == below)) || ((slots & 32 != 0) && (e.anc_e4 == below));
    let marked = closed && own_of && (below != 0);
    if raw >> 6 == 0 {
        (below, closed)
    } else if raw >> 6 == 1 {
        (WATCHED_OWN_TAG | below, marked)
    } else if raw >> 6 == 2 {
        (WATCHED_CELL_TAG | below, marked)
    } else {
        (WATCHED_TREE_TAG, true)
    }
}

/// `watched_fp_loop_fill`'s new state.
pub open spec fn ffill_fn(s: WatchedState, anc: u8, valid: u8, active: u8, frozen: u8, interior: u8,
    initialized: u8) -> WatchedState {
    let keep: u8 = !1u8;
    WatchedState {
        chosen: s.chosen | 1,
        valid: (s.valid & keep) | (valid & 1),
        active: (s.active & keep) | (active & 1),
        frozen: (s.frozen & keep) | (frozen & 1),
        conflicted: s.conflicted & keep,
        interior: (s.interior & keep) | (interior & 1),
        protected: s.protected & keep,
        strong: s.strong & keep,
        initialized: (s.initialized & keep) | (initialized & 1),
        exposed: s.exposed & keep,
        maybe_disabled: s.maybe_disabled & keep,
        since_write: s.since_write | 1,
        after_write: (s.after_write & keep) | (if s.any_write { 1u8 } else { 0u8 }),
        anc_w: anc,
        tree_w: 0,
        ..s
    }
}

/// `watched_fp_loop_fill`'s result.
pub open spec fn ffill_ok(valid: u8, active: u8, frozen: u8, interior: u8, initialized: u8) -> bool {
    let v = valid & 1;
    let a = active & 1;
    let f = frozen & 1;
    let i = interior & 1;
    let n = initialized & 1;
    (a & !n) | (i & f & !a) | (i & !v & !a) == 0
}

// =============================================================================================
// The view: the mask state's slots `W` and `T` as the model's monitor
// =============================================================================================

pub open spec fn mnode(s: WatchedState, b: u8) -> WNode {
    slot_node(mslot(s, b, 0, 0))
}

/// The encoding invariants of slot `b` (`slot_ok`, for the slot's fields only).
pub open spec fn mok(s: WatchedState, b: u8) -> bool {
    slot_ok(mslot(s, b, 0, 0))
}

pub open spec fn sview(s: WatchedState) -> SMon {
    SMon {
        w: if s.chosen & 1 != 0 { Some(mnode(s, 1)) } else { None },
        t: if s.chosen & 2 != 0 { Some(mnode(s, 2)) } else { None },
        tw: s.chosen & 3 == 3 && s.anc_w & 2 != 0,
        wt: s.chosen & 3 == 3 && s.anc_t & 1 != 0,
    }
}

/// A plain tag of the allocation's tree, as the model's pointer.
pub open spec fn tview(tag: u8) -> SPtr {
    SPtr::Tag { w: tag & 1 != 0, t: tag & 2 != 0, own: Own::No }
}

// =============================================================================================
// The end check: `watched_dom_slots` implies `dom` on every slot of the mask
// =============================================================================================

/// The order of one slot, on the slot's bits.
pub open spec fn dom_bits(nv: bool, nf: bool, na: bool, nc: bool, ni: bool, np: bool, ns: bool,
    nn: bool, ov: bool, of: bool, oa: bool, oc: bool, oi: bool, op: bool, os: bool, on: bool) -> bool {
    let a_d = !nv;
    let a_f = nv && nf;
    let a_a = nv && !nf && na;
    let a_r = nv && !nf && !na;
    let a_rim = a_r && ni;
    let a_r1 = a_r && !ni && nc;
    let a_r0 = a_r && !ni && !nc;
    let b_d = !ov;
    let b_f = ov && of;
    let b_a = ov && !of && oa;
    let b_r = ov && !of && !oa;
    let b_rim = b_r && oi;
    let b_r1 = b_r && !oi && oc;
    let b_r0 = b_r && !oi && !oc;
    let le = (b_d && a_d) || (b_f && (a_f || a_d)) || (b_a && (a_a || a_f || a_d)) || (b_rim && (
    a_rim || a_a || a_f || a_d)) || (b_r0 && (a_r0 || a_r1 || a_a || a_f || a_d)) || (b_r1 && (a_r1
        || a_a || a_f || a_d));
    &&& le
    &&& !b_r1 || a_r1 || a_d
    &&& !(a_f && !b_f) || nn
    &&& !(op && on) || nn
    &&& np == op && ns == os
    &&& !(op && a_f && !b_f)
    &&& !(op && on && !b_d && a_d)
}

pub proof fn lemma_fdom_bits(nv: u8, nf: u8, na: u8, nc: u8, ni: u8, np: u8, ns: u8, nn: u8,
    ov: u8, of: u8, oa: u8, oc: u8, oi: u8, op: u8, os: u8, on: u8, m: u8, b: u8)
    requires b == 1 || b == 2 || b == 4 || b == 8 || b == 16 || b == 32,
    ensures ({
        let a_d = !nv;
        let a_f = nv & nf;
        let a_a = nv & !nf & na;
        let a_r = nv & !nf & !na;
        let a_rim = a_r & ni;
        let a_r1 = a_r & !ni & nc;
        let a_r0 = a_r & !ni & !nc;
        let b_d = !ov;
        let b_f = ov & of;
        let b_a = ov & !of & oa;
        let b_r = ov & !of & !oa;
        let b_rim = b_r & oi;
        let b_r1 = b_r & !oi & oc;
        let b_r0 = b_r & !oi & !oc;
        let le = (b_d & a_d) | (b_f & (a_f | a_d)) | (b_a & (a_a | a_f | a_d)) | (b_rim & (a_rim
            | a_a | a_f | a_d)) | (b_r0 & (a_r0 | a_r1 | a_a | a_f | a_d)) | (b_r1 & (a_r1 | a_a | a_f
            | a_d));
        let ok = le & (!b_r1 | a_r1 | a_d) & (!(a_f & !b_f) | nn) & (!(op & on) | nn) & (!(np ^ op) & !(ns
            ^ os)) & !(op & a_f & !b_f) & !(op & on & !b_d & a_d);
        &&& (ok & m == m && m & b != 0) ==> ok & b != 0
        &&& (ok & b != 0) == dom_bits(nv & b != 0, nf & b != 0, na & b != 0, nc & b != 0, ni & b
            != 0, np & b != 0, ns & b != 0, nn & b != 0, ov & b != 0, of & b != 0, oa & b != 0, oc
            & b != 0, oi & b != 0, op & b != 0, os & b != 0, on & b != 0)
    }),
{
    let a_d = !nv;
    let a_f = nv & nf;
    let a_a = nv & !nf & na;
    let a_r = nv & !nf & !na;
    let a_rim = a_r & ni;
    let a_r1 = a_r & !ni & nc;
    let a_r0 = a_r & !ni & !nc;
    let b_d = !ov;
    let b_f = ov & of;
    let b_a = ov & !of & oa;
    let b_r = ov & !of & !oa;
    let b_rim = b_r & oi;
    let b_r1 = b_r & !oi & oc;
    let b_r0 = b_r & !oi & !oc;
    let le = (b_d & a_d) | (b_f & (a_f | a_d)) | (b_a & (a_a | a_f | a_d)) | (b_rim & (a_rim | a_a
        | a_f | a_d)) | (b_r0 & (a_r0 | a_r1 | a_a | a_f | a_d)) | (b_r1 & (a_r1 | a_a | a_f | a_d));
    let ok = le & (!b_r1 | a_r1 | a_d) & (!(a_f & !b_f) | nn) & (!(op & on) | nn) & (!(np ^ op) & !(ns
        ^ os)) & !(op & a_f & !b_f) & !(op & on & !b_d & a_d);
    assert((ok & m == m && m & b != 0) ==> ok & b != 0) by (bit_vector)
        requires b == 1 || b == 2 || b == 4 || b == 8 || b == 16 || b == 32,
            a_d == !nv, a_f == nv & nf, a_a == nv & !nf & na, a_r == nv & !nf & !na, a_rim == a_r & ni,
            a_r1 == a_r & !ni & nc, a_r0 == a_r & !ni & !nc, b_d == !ov, b_f == ov & of,
            b_a == ov & !of & oa, b_r == ov & !of & !oa, b_rim == b_r & oi, b_r1 == b_r & !oi & oc,
            b_r0 == b_r & !oi & !oc,
            le == (b_d & a_d) | (b_f & (a_f | a_d)) | (b_a & (a_a | a_f | a_d)) | (b_rim & (a_rim | a_a
                | a_f | a_d)) | (b_r0 & (a_r0 | a_r1 | a_a | a_f | a_d)) | (b_r1 & (a_r1 | a_a | a_f | a_d)),
            ok == le & (!b_r1 | a_r1 | a_d) & (!(a_f & !b_f) | nn) & (!(op & on) | nn) & (!(np ^ op) & !(ns
                ^ os)) & !(op & a_f & !b_f) & !(op & on & !b_d & a_d),
;
    assert((le & b != 0) == (((ov & b == 0) && (nv & b == 0)) || ((ov & b != 0 && of & b != 0) && ((nv & b != 0
        && nf & b != 0) || nv & b == 0)) || ((ov & b != 0 && of & b == 0 && oa & b != 0) && ((nv & b
        != 0 && nf & b == 0 && na & b != 0) || (nv & b != 0 && nf & b != 0) || nv & b == 0)) || ((
    ov & b != 0 && of & b == 0 && oa & b == 0 && oi & b != 0) && ((nv & b != 0 && nf & b == 0 && na
        & b == 0 && ni & b != 0) || (nv & b != 0 && nf & b == 0 && na & b != 0) || (nv & b != 0 && nf
        & b != 0) || nv & b == 0)) || ((ov & b != 0 && of & b == 0 && oa & b == 0 && oi & b == 0 && oc
        & b == 0) && ((nv & b != 0 && nf & b == 0 && na & b == 0 && ni & b == 0) || (nv & b != 0 && nf
        & b == 0 && na & b != 0) || (nv & b != 0 && nf & b != 0) || nv & b == 0)) || ((ov & b != 0
        && of & b == 0 && oa & b == 0 && oi & b == 0 && oc & b != 0) && ((nv & b != 0 && nf & b == 0
        && na & b == 0 && ni & b == 0 && nc & b != 0) || (nv & b != 0 && nf & b == 0 && na & b != 0)
        || (nv & b != 0 && nf & b != 0) || nv & b == 0)))) by (bit_vector)
        requires b == 1 || b == 2 || b == 4 || b == 8 || b == 16 || b == 32,
            a_d == !nv, a_f == nv & nf, a_a == nv & !nf & na, a_r == nv & !nf & !na, a_rim == a_r & ni,
            a_r1 == a_r & !ni & nc, a_r0 == a_r & !ni & !nc, b_d == !ov, b_f == ov & of,
            b_a == ov & !of & oa, b_r == ov & !of & !oa, b_rim == b_r & oi, b_r1 == b_r & !oi & oc,
            b_r0 == b_r & !oi & !oc,
            le == (b_d & a_d) | (b_f & (a_f | a_d)) | (b_a & (a_a | a_f | a_d)) | (b_rim & (a_rim | a_a
                | a_f | a_d)) | (b_r0 & (a_r0 | a_r1 | a_a | a_f | a_d)) | (b_r1 & (a_r1 | a_a | a_f | a_d)),
            ok == le & (!b_r1 | a_r1 | a_d) & (!(a_f & !b_f) | nn) & (!(op & on) | nn) & (!(np ^ op) & !(ns
                ^ os)) & !(op & a_f & !b_f) & !(op & on & !b_d & a_d),
;
    assert((ok & b != 0) == ((le & b != 0) && ((!b_r1 | a_r1 | a_d) & b != 0) && ((!(a_f & !b_f)
        | nn) & b != 0) && ((!(op & on) | nn) & b != 0) && ((!(np ^ op) & !(ns ^ os)) & b != 0) && (!(op
        & a_f & !b_f) & b != 0) && (!(op & on & !b_d & a_d) & b != 0))) by (bit_vector)
        requires b == 1 || b == 2 || b == 4 || b == 8 || b == 16 || b == 32,
            a_d == !nv, a_f == nv & nf, a_a == nv & !nf & na, a_r == nv & !nf & !na, a_rim == a_r & ni,
            a_r1 == a_r & !ni & nc, a_r0 == a_r & !ni & !nc, b_d == !ov, b_f == ov & of,
            b_a == ov & !of & oa, b_r == ov & !of & !oa, b_rim == b_r & oi, b_r1 == b_r & !oi & oc,
            b_r0 == b_r & !oi & !oc,
            le == (b_d & a_d) | (b_f & (a_f | a_d)) | (b_a & (a_a | a_f | a_d)) | (b_rim & (a_rim | a_a
                | a_f | a_d)) | (b_r0 & (a_r0 | a_r1 | a_a | a_f | a_d)) | (b_r1 & (a_r1 | a_a | a_f | a_d)),
            ok == le & (!b_r1 | a_r1 | a_d) & (!(a_f & !b_f) | nn) & (!(op & on) | nn) & (!(np ^ op) & !(ns
                ^ os)) & !(op & a_f & !b_f) & !(op & on & !b_d & a_d),
;
    assert(((!b_r1 | a_r1 | a_d) & b != 0) == (!(ov & b != 0 && of & b == 0 && oa & b == 0 && oi
        & b == 0 && oc & b != 0) || (nv & b != 0 && nf & b == 0 && na & b == 0 && ni & b == 0 && nc
        & b != 0) || nv & b == 0)) by (bit_vector)
        requires b == 1 || b == 2 || b == 4 || b == 8 || b == 16 || b == 32,
            a_d == !nv, a_f == nv & nf, a_a == nv & !nf & na, a_r == nv & !nf & !na, a_rim == a_r & ni,
            a_r1 == a_r & !ni & nc, a_r0 == a_r & !ni & !nc, b_d == !ov, b_f == ov & of,
            b_a == ov & !of & oa, b_r == ov & !of & !oa, b_rim == b_r & oi, b_r1 == b_r & !oi & oc,
            b_r0 == b_r & !oi & !oc,
            le == (b_d & a_d) | (b_f & (a_f | a_d)) | (b_a & (a_a | a_f | a_d)) | (b_rim & (a_rim | a_a
                | a_f | a_d)) | (b_r0 & (a_r0 | a_r1 | a_a | a_f | a_d)) | (b_r1 & (a_r1 | a_a | a_f | a_d)),
            ok == le & (!b_r1 | a_r1 | a_d) & (!(a_f & !b_f) | nn) & (!(op & on) | nn) & (!(np ^ op) & !(ns
                ^ os)) & !(op & a_f & !b_f) & !(op & on & !b_d & a_d),
;
    assert(((!(a_f & !b_f) | nn) & b != 0) == (!((nv & b != 0 && nf & b != 0) && !(ov & b != 0 && of
        & b != 0)) || nn & b != 0)) by (bit_vector)
        requires b == 1 || b == 2 || b == 4 || b == 8 || b == 16 || b == 32,
            a_d == !nv, a_f == nv & nf, a_a == nv & !nf & na, a_r == nv & !nf & !na, a_rim == a_r & ni,
            a_r1 == a_r & !ni & nc, a_r0 == a_r & !ni & !nc, b_d == !ov, b_f == ov & of,
            b_a == ov & !of & oa, b_r == ov & !of & !oa, b_rim == b_r & oi, b_r1 == b_r & !oi & oc,
            b_r0 == b_r & !oi & !oc,
            le == (b_d & a_d) | (b_f & (a_f | a_d)) | (b_a & (a_a | a_f | a_d)) | (b_rim & (a_rim | a_a
                | a_f | a_d)) | (b_r0 & (a_r0 | a_r1 | a_a | a_f | a_d)) | (b_r1 & (a_r1 | a_a | a_f | a_d)),
            ok == le & (!b_r1 | a_r1 | a_d) & (!(a_f & !b_f) | nn) & (!(op & on) | nn) & (!(np ^ op) & !(ns
                ^ os)) & !(op & a_f & !b_f) & !(op & on & !b_d & a_d),
;
    assert(((!(op & on) | nn) & b != 0) == (!(op & b != 0 && on & b != 0) || nn & b != 0)) by (bit_vector)
        requires b == 1 || b == 2 || b == 4 || b == 8 || b == 16 || b == 32,
            a_d == !nv, a_f == nv & nf, a_a == nv & !nf & na, a_r == nv & !nf & !na, a_rim == a_r & ni,
            a_r1 == a_r & !ni & nc, a_r0 == a_r & !ni & !nc, b_d == !ov, b_f == ov & of,
            b_a == ov & !of & oa, b_r == ov & !of & !oa, b_rim == b_r & oi, b_r1 == b_r & !oi & oc,
            b_r0 == b_r & !oi & !oc,
            le == (b_d & a_d) | (b_f & (a_f | a_d)) | (b_a & (a_a | a_f | a_d)) | (b_rim & (a_rim | a_a
                | a_f | a_d)) | (b_r0 & (a_r0 | a_r1 | a_a | a_f | a_d)) | (b_r1 & (a_r1 | a_a | a_f | a_d)),
            ok == le & (!b_r1 | a_r1 | a_d) & (!(a_f & !b_f) | nn) & (!(op & on) | nn) & (!(np ^ op) & !(ns
                ^ os)) & !(op & a_f & !b_f) & !(op & on & !b_d & a_d),
;
    assert(((!(np ^ op) & !(ns ^ os)) & b != 0) == ((np & b != 0) == (op & b != 0) && (ns & b != 0)
        == (os & b != 0))) by (bit_vector)
        requires b == 1 || b == 2 || b == 4 || b == 8 || b == 16 || b == 32,
            a_d == !nv, a_f == nv & nf, a_a == nv & !nf & na, a_r == nv & !nf & !na, a_rim == a_r & ni,
            a_r1 == a_r & !ni & nc, a_r0 == a_r & !ni & !nc, b_d == !ov, b_f == ov & of,
            b_a == ov & !of & oa, b_r == ov & !of & !oa, b_rim == b_r & oi, b_r1 == b_r & !oi & oc,
            b_r0 == b_r & !oi & !oc,
            le == (b_d & a_d) | (b_f & (a_f | a_d)) | (b_a & (a_a | a_f | a_d)) | (b_rim & (a_rim | a_a
                | a_f | a_d)) | (b_r0 & (a_r0 | a_r1 | a_a | a_f | a_d)) | (b_r1 & (a_r1 | a_a | a_f | a_d)),
            ok == le & (!b_r1 | a_r1 | a_d) & (!(a_f & !b_f) | nn) & (!(op & on) | nn) & (!(np ^ op) & !(ns
                ^ os)) & !(op & a_f & !b_f) & !(op & on & !b_d & a_d),
;
    assert((!(op & a_f & !b_f) & b != 0) == !(op & b != 0 && (nv & b != 0 && nf & b != 0) && !(ov
        & b != 0 && of & b != 0))) by (bit_vector)
        requires b == 1 || b == 2 || b == 4 || b == 8 || b == 16 || b == 32,
            a_d == !nv, a_f == nv & nf, a_a == nv & !nf & na, a_r == nv & !nf & !na, a_rim == a_r & ni,
            a_r1 == a_r & !ni & nc, a_r0 == a_r & !ni & !nc, b_d == !ov, b_f == ov & of,
            b_a == ov & !of & oa, b_r == ov & !of & !oa, b_rim == b_r & oi, b_r1 == b_r & !oi & oc,
            b_r0 == b_r & !oi & !oc,
            le == (b_d & a_d) | (b_f & (a_f | a_d)) | (b_a & (a_a | a_f | a_d)) | (b_rim & (a_rim | a_a
                | a_f | a_d)) | (b_r0 & (a_r0 | a_r1 | a_a | a_f | a_d)) | (b_r1 & (a_r1 | a_a | a_f | a_d)),
            ok == le & (!b_r1 | a_r1 | a_d) & (!(a_f & !b_f) | nn) & (!(op & on) | nn) & (!(np ^ op) & !(ns
                ^ os)) & !(op & a_f & !b_f) & !(op & on & !b_d & a_d),
;
    assert((!(op & on & !b_d & a_d) & b != 0) == !(op & b != 0 && on & b != 0 && ov & b != 0 && nv
        & b == 0)) by (bit_vector)
        requires b == 1 || b == 2 || b == 4 || b == 8 || b == 16 || b == 32,
            a_d == !nv, a_f == nv & nf, a_a == nv & !nf & na, a_r == nv & !nf & !na, a_rim == a_r & ni,
            a_r1 == a_r & !ni & nc, a_r0 == a_r & !ni & !nc, b_d == !ov, b_f == ov & of,
            b_a == ov & !of & oa, b_r == ov & !of & !oa, b_rim == b_r & oi, b_r1 == b_r & !oi & oc,
            b_r0 == b_r & !oi & !oc,
            le == (b_d & a_d) | (b_f & (a_f | a_d)) | (b_a & (a_a | a_f | a_d)) | (b_rim & (a_rim | a_a
                | a_f | a_d)) | (b_r0 & (a_r0 | a_r1 | a_a | a_f | a_d)) | (b_r1 & (a_r1 | a_a | a_f | a_d)),
            ok == le & (!b_r1 | a_r1 | a_d) & (!(a_f & !b_f) | nn) & (!(op & on) | nn) & (!(np ^ op) & !(ns
                ^ os)) & !(op & a_f & !b_f) & !(op & on & !b_d & a_d),
;
}

/// On the slots' encoding invariants, the bits' order is `dom_check` of the slots' nodes.
pub proof fn lemma_dom_bits_node(x: WatchedSlot, y: WatchedSlot)
    requires slot_ok(x), slot_ok(y),
    ensures
        dom_bits(x.valid, x.frozen, x.active, x.conflicted, x.interior, x.protected, x.strong,
            x.initialized, y.valid, y.frozen, y.active, y.conflicted, y.interior, y.protected,
            y.strong, y.initialized) == dom_check(slot_node(x), slot_node(y)),
{
}

/// One slot of `watched_dom_slots`.
pub proof fn lemma_fdom_slot(new: WatchedState, old: WatchedState, m: u8, b: u8)
    requires is_bit(b), m & b != 0, mok(new, b), mok(old, b), fdom_fn(new, old, m),
    ensures dom(mnode(new, b), mnode(old, b)),
{
    lemma_fdom_bits(new.valid, new.frozen, new.active, new.conflicted, new.interior, new.protected,
        new.strong, new.initialized, old.valid, old.frozen, old.active, old.conflicted,
        old.interior, old.protected, old.strong, old.initialized, m, b);
    lemma_dom_bits_node(mslot(new, b, 0, 0), mslot(old, b, 0, 0));
}

/// The proof's end check, as Kani runs it, implies the model's (`endcheck`) on the view.
pub proof fn lemma_end_check_code(m1: WatchedState, sim: WatchedState, m2: WatchedState)
    requires
        fdom_fn(sim, m2, m1.chosen),
        m1.chosen & 1 != 0 ==> (sim.chosen & 1 != 0 && m2.chosen & 1 != 0 && mok(sim, 1) && mok(m2,
            1)),
        m1.chosen & 2 != 0 ==> (sim.chosen & 2 != 0 && m2.chosen & 2 != 0 && mok(sim, 2) && mok(m2,
            2)),
    ensures endcheck(sview(m1), sview(sim), sview(m2)),
{
    if m1.chosen & 1 != 0 {
        lemma_fdom_slot(sim, m2, m1.chosen, 1);
    }
    if m1.chosen & 2 != 0 {
        lemma_fdom_slot(sim, m2, m1.chosen, 2);
    }
}

// =============================================================================================
// The havoc covers every caller
// =============================================================================================

/// Two slots' booleans as a mask.
pub open spec fn m2(a: bool, b: bool) -> u8 {
    (if a { 1u8 } else { 0u8 }) | (if b { 2u8 } else { 0u8 })
}

pub proof fn lemma_m2_bits(a: bool, b: bool)
    ensures m2(a, b) < 4, (m2(a, b) & 1 != 0) == a, (m2(a, b) & 2 != 0) == b,
{
    assert((0u8 | 0u8) == 0 && (1u8 | 0u8) == 1 && (0u8 | 2u8) == 2 && (1u8 | 2u8) == 3)
        by (bit_vector);
    assert((0u8 & 1) == 0 && (1u8 & 1) != 0 && (2u8 & 1) == 0 && (3u8 & 1) != 0) by (bit_vector);
    assert((0u8 & 2) == 0 && (1u8 & 2) == 0 && (2u8 & 2) != 0 && (3u8 & 2) != 0) by (bit_vector);
}

pub proof fn lemma_and_bit(x: u8, y: u8)
    ensures
        ((x & y) & 1 != 0) == (x & 1 != 0 && y & 1 != 0),
        ((x & y) & 2 != 0) == (x & 2 != 0 && y & 2 != 0),
        y < 4 ==> x & y < 4,
{
    assert(((x & y) & 1 != 0) == (x & 1 != 0 && y & 1 != 0)) by (bit_vector);
    assert(((x & y) & 2 != 0) == (x & 2 != 0 && y & 2 != 0)) by (bit_vector);
    assert(y < 4 ==> x & y < 4) by (bit_vector);
}

/// The havoc's check, bit by bit, on masks of the two slots.
pub open spec fn hv_bit(v: bool, a: bool, f: bool, c: bool, i: bool, p: bool, st: bool, n: bool)
    -> bool {
    !(a && !n) && !(c && !p) && !(c && (a || f)) && !(i && p) && !(i && f && !a) && !(i && !v && !a)
        && !(p && n && !v) && !(p && v && f && a) && !(st && !p)
}

pub proof fn lemma_havoc_ok_bits(v: u8, a: u8, f: u8, c: u8, i: u8, p: u8, st: u8, n: u8)
    requires v < 4, a < 4, f < 4, c < 4, i < 4, p < 4, st < 4, n < 4,
    ensures
        (((a & !n) | (c & !p) | (c & (a | f)) | (i & p) | (i & f & !a) | (i & !v & !a) | (p & n & !v) | (p & v & f & a) | (st & !p)) == 0) == (hv_bit(v & 1 != 0, a & 1 != 0, f & 1 != 0, c & 1 != 0, i & 1 != 0,
            p & 1 != 0, st & 1 != 0, n & 1 != 0) && hv_bit(v & 2 != 0, a & 2 != 0, f & 2 != 0, c
            & 2 != 0, i & 2 != 0, p & 2 != 0, st & 2 != 0, n & 2 != 0)),
{
    assert((((a & !n) | (c & !p) | (c & (a | f)) | (i & p) | (i & f & !a) | (i & !v & !a) | (p & n & !v) | (p & v & f & a) | (st & !p)) == 0) == ((!((a & 1 != 0) && (n & 1 == 0)) && !((c & 1 != 0) && (p & 1 == 0)) && !((c & 1 != 0) && ((a & 1 != 0) || (f & 1 != 0))) && !((i & 1 != 0) && (p & 1 != 0)) && !((i & 1 != 0) && (f & 1 != 0) && (a & 1 == 0)) && !((i & 1 != 0) && (v & 1 == 0) && (a & 1 == 0)) && !((p & 1 != 0) && (n & 1 != 0) && (v & 1 == 0)) && !((p & 1 != 0) && (v & 1 != 0) && (f & 1 != 0) && (a & 1 != 0)) && !((st & 1 != 0) && (p & 1 == 0))) && (!((a & 2 != 0) && (n & 2 == 0)) && !((c & 2 != 0) && (p & 2 == 0)) && !((c & 2 != 0) && ((a & 2 != 0) || (f & 2 != 0))) && !((i & 2 != 0) && (p & 2 != 0)) && !((i & 2 != 0) && (f & 2 != 0) && (a & 2 == 0)) && !((i & 2 != 0) && (v & 2 == 0) && (a & 2 == 0)) && !((p & 2 != 0) && (n & 2 != 0) && (v & 2 == 0)) && !((p & 2 != 0) && (v & 2 != 0) && (f & 2 != 0) && (a & 2 != 0)) && !((st & 2 != 0) && (p & 2 == 0))))) by (bit_vector)
        requires v < 4, a < 4, f < 4, c < 4, i < 4, p < 4, st < 4, n < 4;
}

/// A node's encoding in one slot, as the mask fields' bits.
pub open spec fn ev(n: WNode) -> bool { n.perm != Perm::Disabled }
pub open spec fn ef(n: WNode) -> bool { n.perm == Perm::Frozen }
pub open spec fn ea(n: WNode) -> bool { n.perm == Perm::Active }
pub open spec fn ec(n: WNode) -> bool { n.perm matches Perm::Reserved { conflicted: true, .. } }
pub open spec fn ei(n: WNode) -> bool { n.perm matches Perm::Reserved { interior: true, .. } }

/// The havoc's inputs for a caller state `m`: each slot's node encoded, the relation.
pub open spec fn hv_in(m: SMon) -> (u8, u8, u8, u8, u8, u8, u8, u8, u8, u8) {
    let wf = m.w is Some;
    let tf = m.t is Some;
    let w = m.w->Some_0;
    let t = m.t->Some_0;
    (m2(wf, tf), m2(wf && ev(w), tf && ev(t)), m2(wf && ea(w), tf && ea(t)), m2(wf && ef(w), tf
        && ef(t)), m2(wf && ec(w), tf && ec(t)), m2(wf && ei(w), tf && ei(t)), m2(wf && w.protected,
    tf && t.protected), m2(wf && w.strong, tf && t.strong), m2(wf && w.initialized, tf
        && t.initialized), if m.wt { 1u8 } else if m.tw { 2u8 } else { 0u8 })
}

/// The encoded node of a filled slot satisfies the havoc's check and the encoding invariants,
/// and the slot's view is the node.
pub proof fn lemma_enc_node(n: WNode, x: WatchedSlot)
    requires
        sn_ok(n),
        x.valid == ev(n), x.active == ea(n), x.frozen == ef(n), x.conflicted == ec(n),
        x.interior == ei(n), x.protected == n.protected, x.strong == n.strong,
        x.initialized == n.initialized,
    ensures
        hv_bit(x.valid, x.active, x.frozen, x.conflicted, x.interior, x.protected, x.strong,
            x.initialized),
        slot_ok(x),
        slot_node(x) == n,
{
}

/// The masks the havoc builds from `hv_in`: slot `b`'s bits encode its node.
pub open spec fn enc_slot(s: WatchedState, b: u8, filled: bool, n: WNode) -> bool {
    &&& (s.chosen & b != 0) == filled
    &&& (s.valid & b != 0) == (filled && ev(n))
    &&& (s.active & b != 0) == (filled && ea(n))
    &&& (s.frozen & b != 0) == (filled && ef(n))
    &&& (s.conflicted & b != 0) == (filled && ec(n))
    &&& (s.interior & b != 0) == (filled && ei(n))
    &&& (s.protected & b != 0) == (filled && n.protected)
    &&& (s.strong & b != 0) == (filled && n.strong)
    &&& (s.initialized & b != 0) == (filled && n.initialized)
}

#[verifier::spinoff_prover]
pub proof fn lemma_havoc_slots(m: SMon, s0: WatchedState, s: WatchedState)
    requires
        ({
            let (pick, valid, active, frozen, conflicted, interior, protected, strong, initialized,
                rel) = hv_in(m);
            fhavoc_rel(s0, s, pick, valid, active, frozen, conflicted, interior, protected, strong,
                initialized, rel)
        }),
    ensures
        enc_slot(s, 1, m.w is Some, m.w->Some_0),
        enc_slot(s, 2, m.t is Some, m.t->Some_0),
        s.chosen < 4 && s.valid < 4 && s.active < 4 && s.frozen < 4 && s.conflicted < 4
            && s.interior < 4 && s.protected < 4 && s.strong < 4 && s.initialized < 4,
        s.chosen == m2(m.w is Some, m.t is Some),
{
    let wf = m.w is Some;
    let tf = m.t is Some;
    let w = m.w->Some_0;
    let t = m.t->Some_0;
    let (pick, valid, active, frozen, conflicted, interior, protected, strong, initialized, rel)
        = hv_in(m);
    lemma_m2_bits(wf, tf);
    let ch = pick & 3;
    assert(ch == pick) by {
        let x = pick;
        assert(x < 4 ==> x & 3 == x) by (bit_vector);
    }
    lemma_m2_bits(wf && ev(w), tf && ev(t));
    lemma_m2_bits(wf && ea(w), tf && ea(t));
    lemma_m2_bits(wf && ef(w), tf && ef(t));
    lemma_m2_bits(wf && ec(w), tf && ec(t));
    lemma_m2_bits(wf && ei(w), tf && ei(t));
    lemma_m2_bits(wf && w.protected, tf && t.protected);
    lemma_m2_bits(wf && w.strong, tf && t.strong);
    lemma_m2_bits(wf && w.initialized, tf && t.initialized);
    lemma_and_bit(valid, ch);
    lemma_and_bit(active, ch);
    lemma_and_bit(frozen, ch);
    lemma_and_bit(conflicted, ch);
    lemma_and_bit(interior, ch);
    lemma_and_bit(protected, ch);
    lemma_and_bit(strong, ch);
    lemma_and_bit(initialized, ch);
}

/// The havoc's relation of the slots is the caller's.
#[verifier::spinoff_prover]
pub proof fn lemma_havoc_relation(m: SMon, s0: WatchedState, s: WatchedState)
    requires
        mon_ok(m),
        ({
            let (pick, valid, active, frozen, conflicted, interior, protected, strong, initialized,
                rel) = hv_in(m);
            fhavoc_rel(s0, s, pick, valid, active, frozen, conflicted, interior, protected, strong,
                initialized, rel)
        }),
    ensures
        (s.chosen & 3 == 3 && s.anc_w & 2 != 0) == m.tw,
        (s.chosen & 3 == 3 && s.anc_t & 1 != 0) == m.wt,
{
    let wf = m.w is Some;
    let tf = m.t is Some;
    let (pick, valid, active, frozen, conflicted, interior, protected, strong, initialized, rel)
        = hv_in(m);
    lemma_m2_bits(wf, tf);
    let ch = pick & 3;
    assert(ch == pick) by {
        let x = pick;
        assert(x < 4 ==> x & 3 == x) by (bit_vector);
    }
    let both = ch == 3;
    assert(both == (wf && tf)) by {
        let x = ch;
        assert(x < 4 ==> ((x == 3) == (x & 1 != 0 && x & 2 != 0))) by (bit_vector);
    }
    assert(ch & 3 == ch) by {
        let x = ch;
        assert(x < 4 ==> x & 3 == x) by (bit_vector);
    }
    let cw = ch & 1;
    let ct = ch & 2;
    let yw: u8 = if both && rel & 3 == 2 { 2u8 } else { 0u8 };
    let yt: u8 = if both && rel & 3 == 1 { 1u8 } else { 0u8 };
    assert(s.anc_w == cw | yw);
    assert(s.anc_t == ct | yt);
    assert(((cw | yw) & 2 != 0) == (yw == 2)) by (bit_vector)
        requires cw == ch & 1, yw == 0 || yw == 2;
    assert(((ct | yt) & 1 != 0) == (yt == 1)) by (bit_vector)
        requires ct == ch & 2, yt == 0 || yt == 1;
    assert((1u8 & 3) == 1 && (2u8 & 3) == 2 && (0u8 & 3) == 0) by (bit_vector);
}

/// Every caller state (`mon_ok`) is the view of the state the havoc builds from `hv_in`, which
/// the havoc accepts, with each filled slot's encoding invariants.
#[verifier::spinoff_prover]
pub proof fn lemma_havoc_complete(m: SMon, s0: WatchedState, s: WatchedState)
    requires
        mon_ok(m),
        ({
            let (pick, valid, active, frozen, conflicted, interior, protected, strong, initialized,
                rel) = hv_in(m);
            fhavoc_rel(s0, s, pick, valid, active, frozen, conflicted, interior, protected, strong,
                initialized, rel)
        }),
    ensures
        fhavoc_ok(s),
        sview(s) == m,
        m.w is Some ==> mok(s, 1),
        m.t is Some ==> mok(s, 2),
        s.chosen < 4,
        s.tree_count == 0,
{
    hide(hv_in);
    hide(fhavoc_rel);
    lemma_havoc_slots(m, s0, s);
    lemma_havoc_relation(m, s0, s);
    let xw = mslot(s, 1, 0, 0);
    let xt = mslot(s, 2, 0, 0);
    if m.w is Some {
        lemma_enc_node(m.w->Some_0, xw);
    }
    if m.t is Some {
        lemma_enc_node(m.t->Some_0, xt);
    }
    lemma_havoc_ok_bits(s.valid, s.active, s.frozen, s.conflicted, s.interior, s.protected,
        s.strong, s.initialized);
    assert(hv_bit(xw.valid, xw.active, xw.frozen, xw.conflicted, xw.interior, xw.protected,
        xw.strong, xw.initialized));
    assert(hv_bit(xt.valid, xt.active, xt.frozen, xt.conflicted, xt.interior, xt.protected,
        xt.strong, xt.initialized));
    reveal(fhavoc_rel);
    reveal(hv_in);
    assert(fhavoc_ok(s));
    assert(sview(s).w == m.w);
    assert(sview(s).t == m.t);
}

/// **The proof's caller where the tracked byte is read-only** (`watched_fp_enter`'s assumption
/// `!TRACKED_READ_ONLY | (s.chosen == 0)`, right after the havoc's): the havoc's states that pass
/// it there are those with no slot filled, whose view is the model's caller with no tracked borrow
/// (`crate::watched_stub_ro::empty_m`); and every such model caller is the view of a state the
/// havoc builds and accepts that passes it (`lemma_havoc_complete`). So the instances Kani's proof
/// checks there are the ones `proof_ok_ro` quantifies over.
pub proof fn lemma_ro_havoc(s0: WatchedState, s: WatchedState)
    requires
        ({
            let (pick, valid, active, frozen, conflicted, interior, protected, strong, initialized,
                rel) = hv_in(crate::watched_stub_ro::empty_m());
            fhavoc_rel(s0, s, pick, valid, active, frozen, conflicted, interior, protected, strong,
                initialized, rel)
        }),
    ensures
        fhavoc_ok(s),
        sview(s) == crate::watched_stub_ro::empty_m(),
        s.chosen == 0,
{
    lemma_havoc_complete(crate::watched_stub_ro::empty_m(), s0, s);
    let c = s.chosen;
    assert(c & 1 == 0 && c & 2 == 0);
    assert(c == 0) by (bit_vector)
        requires c & 1 == 0u8, c & 2 == 0u8, c < 4u8;
}

/// A state with no slot filled is the model's caller with no tracked borrow.
pub proof fn lemma_ro_view(s: WatchedState)
    requires s.chosen == 0,
    ensures sview(s) == crate::watched_stub_ro::empty_m(),
{
    let c = s.chosen;
    assert(c & 1 == 0 && c & 2 == 0 && c & 3 != 3) by (bit_vector)
        requires c == 0u8;
}

// =============================================================================================
// The tags of the arguments, and the simulation's check
// =============================================================================================

/// The havoc's tags are every pointer of the allocation's tree whose bits are closed under the
/// slots' relation (`ptr_ok`), as plain tags.
pub proof fn lemma_htag_complete(s: WatchedState, w: bool, t: bool)
    requires
        s.chosen < 4,
        s.anc_e1 == 0 && s.anc_e2 == 0 && s.anc_e3 == 0 && s.anc_e4 == 0,
        s.anc_w == ((s.chosen & 1) | (if sview(s).tw { 2u8 } else { 0u8 })),
        s.anc_t == ((s.chosen & 2) | (if sview(s).wt { 1u8 } else { 0u8 })),
        ptr_ok(sview(s), SPtr::Tag { w, t, own: Own::No }),
    ensures
        fhtag_fn(s, m2(w, t)) == (m2(w, t), true),
        tview(m2(w, t)) == (SPtr::Tag { w, t, own: Own::No }),
        m2(w, t) < 0x40,
{
    lemma_m2_bits(w, t);
    let x = m2(w, t);
    let c = s.chosen;
    let aw = s.anc_w;
    let at = s.anc_t;
    assert(x & c == x) by (bit_vector)
        requires x < 4, c < 4, (x & 1 != 0) ==> (c & 1 != 0), (x & 2 != 0) ==> (c & 2 != 0);
    let yw: u8 = if sview(s).tw { 2u8 } else { 0u8 };
    let yt: u8 = if sview(s).wt { 1u8 } else { 0u8 };
    assert((x & 1 == 0) || (aw & !x == 0)) by (bit_vector)
        requires x < 4, c < 4, aw == (c & 1) | yw, yw == 0 || yw == 2, (x & 1 != 0) ==> (c & 1
            != 0), (x & 1 != 0 && yw == 2) ==> (x & 2 != 0);
    assert((x & 2 == 0) || (at & !x == 0)) by (bit_vector)
        requires x < 4, c < 4, at == (c & 2) | yt, yt == 0 || yt == 1, (x & 2 != 0) ==> (c & 2
            != 0), (x & 2 != 0 && yt == 1) ==> (x & 1 != 0);
    assert((x & 4 == 0) && (x & 8 == 0) && (x & 16 == 0) && (x & 32 == 0) && x < 0x40) by (bit_vector)
        requires x < 4;
}

/// The violation test of the simulation, on one slot's bits.
pub proof fn lemma_viol_bits(tag: u8, c: u8, v: u8, a: u8, f: u8, cf: u8, i: u8, p: u8, n: u8,
    wr: bool, b: u8)
    requires b == 1 || b == 2, c < 4, tag < 0xC0,
    ensures ({
        let below = tag & 63u8;
        let local = below & c;
        let foreign = !below & c & v;
        let wm: u8 = if wr { 0xFF } else { 0 };
        let bad = (local & !v) | (wm & local & f) | (wm & local & p & cf) | (wm & foreign & !(i & !a)
            & p & n) | (!wm & foreign & p & a & !f);
        let l = c & b != 0 && tag & b != 0;
        let fo = c & b != 0 && tag & b == 0;
        let x_v = v & b != 0;
        let x_a = a & b != 0;
        let x_f = f & b != 0;
        let x_c = cf & b != 0;
        let x_i = i & b != 0;
        let x_p = p & b != 0;
        let x_n = n & b != 0;
        &&& (bad & b != 0) == ((l && !x_v) || (wr && l && x_f) || (wr && l && x_p && x_c) || (wr
            && fo && x_v && !(x_i && !x_a) && x_p && x_n) || (!wr && fo && x_v && x_p && x_a && !x_f))
        &&& (bad != 0) == ((bad & 1 != 0) || (bad & 2 != 0))
    }),
{
    let below = tag & 63u8;
    let local = below & c;
    let foreign = !below & c & v;
    let wm: u8 = if wr { 0xFF } else { 0 };
    let bad = (local & !v) | (wm & local & f) | (wm & local & p & cf) | (wm & foreign & !(i & !a)
        & p & n) | (!wm & foreign & p & a & !f);
    assert((bad & b != 0) == (((c & b != 0 && tag & b != 0) && !(v & b != 0)) || (wm != 0 && (c & b
        != 0 && tag & b != 0) && f & b != 0) || (wm != 0 && (c & b != 0 && tag & b != 0) && p & b != 0
        && cf & b != 0) || (wm != 0 && (c & b != 0 && tag & b == 0) && v & b != 0 && !(i & b != 0
        && !(a & b != 0)) && p & b != 0 && n & b != 0) || (wm == 0 && (c & b != 0 && tag & b == 0)
        && v & b != 0 && p & b != 0 && a & b != 0 && !(f & b != 0)))) by (bit_vector)
        requires b == 1 || b == 2, wm == 0 || wm == 0xFF, below == tag & 63u8, local == below & c,
            foreign == !below & c & v, bad == (local & !v) | (wm & local & f) | (wm & local & p & cf)
            | (wm & foreign & !(i & !a) & p & n) | (!wm & foreign & p & a & !f);
    assert((bad != 0) == ((bad & 1 != 0) || (bad & 2 != 0))) by (bit_vector)
        requires c < 4, local == below & c, foreign == !below & c & v, bad == (local & !v) | (wm
            & local & f) | (wm & local & p & cf) | (wm & foreign & !(i & !a) & p & n) | (!wm & foreign
            & p & a & !f);
}

/// The simulation's violation test (`watched_fp_violation`) is the model's: some filled slot
/// rejects the access, on the view.
pub proof fn lemma_viol(s: WatchedState, tag: u8, wr: bool)
    requires
        s.tree_count == 0,
        s.chosen < 4,
        tag < 0xC0,
        s.chosen & 1 != 0 ==> mok(s, 1),
        s.chosen & 2 != 0 ==> mok(s, 2),
    ensures fviol_fn(s, tag, wr) == (sacc(sview(s), tag & 1 != 0, tag & 2 != 0, wr) is Ub),
{
    lemma_viol_bits(tag, s.chosen, s.valid, s.active, s.frozen, s.conflicted, s.interior,
        s.protected, s.initialized, wr, 1);
    lemma_viol_bits(tag, s.chosen, s.valid, s.active, s.frozen, s.conflicted, s.interior,
        s.protected, s.initialized, wr, 2);
    let xw = mslot(s, 1, 0, 0);
    let xt = mslot(s, 2, 0, 0);
    if s.chosen & 1 != 0 {
        lemma_slot_check(xw, tag & 1 != 0, tag & 1 == 0, wr);
    }
    if s.chosen & 2 != 0 {
        lemma_slot_check(xt, tag & 2 != 0, tag & 2 == 0, wr);
    }
    assert(tag <= 0xE0);
    assert(tag < WATCHED_TREE_TAG);
}


// =============================================================================================
// The proof's own call: the choice of the harness's own state (`fp_real_choice`), moved out of the
// glue into `aliasing_footprint_monitor.rs`: the code's test is the model's `real_inst`
// =============================================================================================

/// `watched_same_slots`.
pub open spec fn fsame_fn(a: WatchedState, b: WatchedState, m: u8) -> bool {
    let a_f = a.valid & a.frozen;
    let b_f = b.valid & b.frozen;
    let a_a = a.valid & !a.frozen & a.active;
    let b_a = b.valid & !b.frozen & b.active;
    let a_r = a.valid & !a.frozen & !a.active;
    let b_r = b.valid & !b.frozen & !b.active;
    let differ = (a.valid ^ b.valid) | (a_f ^ b_f) | (a_a ^ b_a) | ((a_r & a.interior) ^ (b_r
        & b.interior)) | ((a_r & a.conflicted) ^ (b_r & b.conflicted)) | (a.initialized
        ^ b.initialized) | (a.protected ^ b.protected) | (a.strong ^ b.strong);
    differ & m == 0
}

/// `watched_fp_same_wt`.
pub open spec fn fsame_wt_fn(a: WatchedState, b: WatchedState) -> bool {
    (((a.chosen ^ b.chosen) & 3) == 0) && fsame_fn(a, b, a.chosen & 3) && (((a.anc_w ^ b.anc_w) & 3)
        == 0) && (((a.anc_t ^ b.anc_t) & 3) == 0)
}

/// `watched_fp_tag_wt`.
pub open spec fn ftag_wt_fn(tag: u8) -> u8 {
    if tag < 0xC0u8 { tag & 3u8 } else { 0u8 }
}

/// Two encodings agree on slot bit `b` where `watched_same_slots` finds no difference.
pub proof fn lemma_same_bits(v1: u8, f1: u8, a1: u8, i1: u8, c1: u8, n1: u8, p1: u8, s1: u8,
    v2: u8, f2: u8, a2: u8, i2: u8, c2: u8, n2: u8, p2: u8, s2: u8, m: u8, b: u8)
    requires
        b == 1u8 || b == 2u8,
        m & b != 0u8,
        ((v1 ^ v2) | ((v1 & f1) ^ (v2 & f2)) | ((v1 & !f1 & a1) ^ (v2 & !f2 & a2)) | (((v1 & !f1
            & !a1) & i1) ^ ((v2 & !f2 & !a2) & i2)) | (((v1 & !f1 & !a1) & c1) ^ ((v2 & !f2 & !a2)
            & c2)) | (n1 ^ n2) | (p1 ^ p2) | (s1 ^ s2)) & m == 0u8,
    ensures
        (v1 & b != 0u8) == (v2 & b != 0u8),
        (v1 & b != 0u8) ==> ((f1 & b != 0u8) == (f2 & b != 0u8)),
        (v1 & b != 0u8 && f1 & b == 0u8) ==> ((a1 & b != 0u8) == (a2 & b != 0u8)),
        (v1 & b != 0u8 && f1 & b == 0u8 && a1 & b == 0u8) ==> ((i1 & b != 0u8) == (i2 & b != 0u8)
            && (c1 & b != 0u8) == (c2 & b != 0u8)),
        (n1 & b != 0u8) == (n2 & b != 0u8),
        (p1 & b != 0u8) == (p2 & b != 0u8),
        (s1 & b != 0u8) == (s2 & b != 0u8),
{
    assert(((v1 & b != 0u8) == (v2 & b != 0u8)) && ((v1 & b != 0u8) ==> ((f1 & b != 0u8) == (f2 & b
        != 0u8))) && ((v1 & b != 0u8 && f1 & b == 0u8) ==> ((a1 & b != 0u8) == (a2 & b != 0u8))) && ((
        v1 & b != 0u8 && f1 & b == 0u8 && a1 & b == 0u8) ==> ((i1 & b != 0u8) == (i2 & b != 0u8) && (
        c1 & b != 0u8) == (c2 & b != 0u8))) && ((n1 & b != 0u8) == (n2 & b != 0u8)) && ((p1 & b
        != 0u8) == (p2 & b != 0u8)) && ((s1 & b != 0u8) == (s2 & b != 0u8))) by (bit_vector)
        requires
            b == 1u8 || b == 2u8,
            m & b != 0u8,
            ((v1 ^ v2) | ((v1 & f1) ^ (v2 & f2)) | ((v1 & !f1 & a1) ^ (v2 & !f2 & a2)) | (((v1 & !f1
                & !a1) & i1) ^ ((v2 & !f2 & !a2) & i2)) | (((v1 & !f1 & !a1) & c1) ^ ((v2 & !f2
                & !a2) & c2)) | (n1 ^ n2) | (p1 ^ p2) | (s1 ^ s2)) & m == 0u8;
}

/// The low bits of two values agree where their `xor` has none.
pub proof fn lemma_xor_low(x: u8, y: u8)
    requires ((x ^ y) & 3u8) == 0u8,
    ensures (x & 1u8 != 0u8) == (y & 1u8 != 0u8), (x & 2u8 != 0u8) == (y & 2u8 != 0u8),
{
    assert((x & 1u8 != 0u8) == (y & 1u8 != 0u8) && (x & 2u8 != 0u8) == (y & 2u8 != 0u8)) by (bit_vector)
        requires ((x ^ y) & 3u8) == 0u8;
}

pub proof fn lemma_mask3(x: u8)
    ensures ((x & 3u8) & 1u8 != 0u8) == (x & 1u8 != 0u8), ((x & 3u8) & 2u8 != 0u8) == (x & 2u8 != 0u8),
{
    assert(((x & 3u8) & 1u8 != 0u8) == (x & 1u8 != 0u8) && ((x & 3u8) & 2u8 != 0u8) == (x & 2u8
        != 0u8)) by (bit_vector);
}

/// Where `watched_fp_same_wt` holds, the two states are the same to the model: the same slots
/// `W` and `T`, with the same nodes, in the same relation. So the code's execution where the
/// havoc's choice passes the test (`fp_real_choice`) is the model's `real_inst` on the slots.
pub proof fn lemma_same_wt_view(a: WatchedState, b: WatchedState)
    requires fsame_wt_fn(a, b),
    ensures crate::watched_stub_kcode::kvm(mview(a)) == crate::watched_stub_kcode::kvm(mview(b)),
{
    lemma_xor_low(a.chosen, b.chosen);
    lemma_xor_low(a.anc_w, b.anc_w);
    lemma_xor_low(a.anc_t, b.anc_t);
    let m = a.chosen & 3u8;
    lemma_mask3(a.chosen);
    if a.chosen & 1u8 != 0u8 {
        lemma_same_bits(a.valid, a.frozen, a.active, a.interior, a.conflicted, a.initialized,
            a.protected, a.strong, b.valid, b.frozen, b.active, b.interior, b.conflicted,
            b.initialized, b.protected, b.strong, m, 1u8);
    }
    if a.chosen & 2u8 != 0u8 {
        lemma_same_bits(a.valid, a.frozen, a.active, a.interior, a.conflicted, a.initialized,
            a.protected, a.strong, b.valid, b.frozen, b.active, b.interior, b.conflicted,
            b.initialized, b.protected, b.strong, m, 2u8);
    }
    let va = mview(a);
    let vb = mview(b);
    assert(va.w.chosen == vb.w.chosen && va.t.chosen == vb.t.chosen);
    if va.w.chosen {
        assert(slot_node(va.w) == slot_node(vb.w));
    }
    if va.t.chosen {
        assert(slot_node(va.t) == slot_node(vb.t));
    }
}

/// `watched_fp_tag_wt` gives a tag's bits of `W` and `T` (`kbelow`).
pub proof fn lemma_tag_wt(tag: u8)
    requires tag <= 0xC0u8,
    ensures
        ftag_wt_fn(tag) & 1u8 != 0u8 <==> crate::watched_kspec::kbelow(tag) & 1u8 != 0u8,
        ftag_wt_fn(tag) & 2u8 != 0u8 <==> crate::watched_kspec::kbelow(tag) & 2u8 != 0u8,
{
    assert(((tag & 3u8) & 1u8 != 0u8) == ((tag & 63u8) & 1u8 != 0u8) && ((tag & 3u8) & 2u8 != 0u8)
        == ((tag & 63u8) & 2u8 != 0u8)) by (bit_vector);
    assert((0u8 & 1u8) == 0u8 && (0u8 & 2u8) == 0u8) by (bit_vector);
}


// =============================================================================================
// The flags of the harness after the call and the tag store's epochs, out of the glue: the code's
// decision is the one `theorem_after_call` covers
// =============================================================================================

/// `watched_fp_after_call_new`.
pub open spec fn after_call_new_fn() -> FpAfterCall {
    FpAfterCall { touched: false, post: false, saved_post: false, allocated: false }
}

/// `watched_fp_after_call_enter`'s flags.
pub open spec fn after_call_enter_fn(w: FpAfterCall) -> FpAfterCall {
    FpAfterCall { touched: false, post: false, saved_post: w.post, allocated: false }
}

/// `watched_fp_after_call_event`'s and `watched_fp_after_call_touch`'s flags.
pub open spec fn after_call_event_fn(w: FpAfterCall, depth: u8) -> FpAfterCall {
    FpAfterCall { touched: w.touched || depth != 0u8, post: w.post, saved_post: w.saved_post, allocated:
        w.allocated }
}

/// `watched_fp_after_call_alloc`'s flags.
pub open spec fn after_call_alloc_fn(w: FpAfterCall) -> FpAfterCall {
    FpAfterCall { touched: w.touched, post: w.post, saved_post: w.saved_post, allocated: true }
}

/// `watched_fp_after_call_leave`'s result (the restore) and flags.
pub open spec fn after_call_restore_fn(w: FpAfterCall) -> bool {
    !(w.touched || w.allocated)
}

pub open spec fn after_call_leave_fn(w: FpAfterCall) -> FpAfterCall {
    FpAfterCall { touched: w.touched, post: w.saved_post || w.touched || w.allocated, saved_post:
        w.saved_post, allocated: w.allocated }
}

/// `watched_epoch_sum`, `watched_epoch_next`, `watched_tag_record`, `watched_tag_accept`.
pub open spec fn fepoch_sum_fn(obj: u8, generation: u8) -> u8 {
    if obj as int + generation as int >= 255 { 255u8 } else { (obj as int + generation as int) as u8 }
}

pub open spec fn fepoch_next_fn(e: u8) -> u8 {
    if e < 255u8 { (e as int + 1) as u8 } else { e }
}

pub open spec fn ftag_record_fn(tag: u8, epoch: u8) -> (bool, u8) {
    (tag != 255u8 && epoch != 255u8, if tag == 255u8 { 0u8 } else { (tag as int + 1) as u8 })
}

pub open spec fn ftag_accept_fn(stored: u8, stored_inv: u8, epoch_at: u8, epoch_at_inv: u8, now: u8)
    -> u8 {
    if stored == 0u8 || stored != !stored_inv {
        255u8
    } else if epoch_at != !epoch_at_inv || epoch_at != now {
        255u8
    } else {
        (stored as int - 1) as u8
    }
}

/// The code's flags over a sequence of the model's statements inside the proof's call (at
/// `depth`): each event that may change a permission at the byte (`acc_ev`) reaches
/// `watched_fp_after_call_event` before the monitor (the access and deallocation wrappers, a retag's read
/// through the access wrapper, `watched_fp_event` for a footprint stub's accesses and
/// deallocations), and no other statement changes the flags. Which functions call it is checked
/// on the source (`check_after_call_sites.py`).
pub open spec fn after_call_run(w: FpAfterCall, ss: Seq<crate::watched_stub::Stmt>, depth: u8) -> FpAfterCall
    decreases ss.len(),
{
    if ss.len() == 0 {
        w
    } else {
        after_call_run(if crate::watched_stub_after_call::acc_ev(ss[0]) { after_call_event_fn(w, depth) } else { w },
            ss.drop_first(), depth)
    }
}

pub proof fn lemma_touched_cons(ss: Seq<crate::watched_stub::Stmt>)
    requires ss.len() > 0,
    ensures crate::watched_stub_after_call::touched(ss) == (crate::watched_stub_after_call::acc_ev(ss[0])
        || crate::watched_stub_after_call::touched(ss.drop_first())),
{
    if crate::watched_stub_after_call::touched(ss) && !crate::watched_stub_after_call::acc_ev(ss[0]) {
        let i = choose|i: int| 0 <= i < ss.len() && #[trigger] crate::watched_stub_after_call::acc_ev(ss[i]);
        assert(i > 0);
        assert(ss.drop_first()[i - 1] == ss[i]);
        assert(crate::watched_stub_after_call::acc_ev(ss.drop_first()[i - 1]));
    }
    if crate::watched_stub_after_call::touched(ss.drop_first()) {
        let i = choose|i: int| 0 <= i < ss.drop_first().len() && #[trigger]
            crate::watched_stub_after_call::acc_ev(ss.drop_first()[i]);
        assert(ss.drop_first()[i] == ss[i + 1]);
        assert(crate::watched_stub_after_call::acc_ev(ss[i + 1]));
    }
    if crate::watched_stub_after_call::acc_ev(ss[0]) {
        assert(crate::watched_stub_after_call::acc_ev(ss[0]));
    }
}

pub proof fn lemma_after_call_run(w: FpAfterCall, ss: Seq<crate::watched_stub::Stmt>, depth: u8)
    ensures
        after_call_run(w, ss, depth).touched == (w.touched || (depth != 0u8
            && crate::watched_stub_after_call::touched(ss))),
        after_call_run(w, ss, depth).post == w.post,
        after_call_run(w, ss, depth).saved_post == w.saved_post,
        after_call_run(w, ss, depth).allocated == w.allocated,
    decreases ss.len(),
{
    if ss.len() > 0 {
        let w2 = if crate::watched_stub_after_call::acc_ev(ss[0]) { after_call_event_fn(w, depth) } else { w };
        lemma_after_call_run(w2, ss.drop_first(), depth);
        lemma_touched_cons(ss);
    } else {
        if crate::watched_stub_after_call::touched(ss) {
            let i = choose|i: int| 0 <= i < ss.len() && #[trigger] crate::watched_stub_after_call::acc_ev(
                ss[i]);
        }
    }
}

/// An allocation of the tracked object and an event commute: the order of the call's allocations
/// among its events does not matter.
pub proof fn lemma_after_call_alloc_commutes(w: FpAfterCall, depth: u8)
    ensures after_call_alloc_fn(after_call_event_fn(w, depth)) == after_call_event_fn(after_call_alloc_fn(w), depth),
{
}

/// **The code's restore decision is the one `theorem_after_call` covers.** At the proof's top-level call,
/// from any flags `w0` of the harness (`post` from earlier calls), with the call's events at a
/// depth of at least 1 and allocations of the tracked object in it or not (`al`): the code restores
/// the harness's state only where no statement of the call may change a permission at the byte
/// (`!touched(cc)`, the model's), and it is in post mode afterwards exactly where the call touched
/// the byte or allocated its object, or an earlier call left post mode.
pub proof fn theorem_after_call_code_decision(w0: FpAfterCall, cc: Seq<crate::watched_stub::Stmt>, depth: u8,
    al: bool)
    requires depth != 0u8,
    ensures ({
        let w2 = after_call_run(after_call_enter_fn(w0), cc, depth);
        let w3 = if al { after_call_alloc_fn(w2) } else { w2 };
        &&& after_call_restore_fn(w3) == (!crate::watched_stub_after_call::touched(cc) && !al)
        &&& after_call_leave_fn(w3).post == (w0.post || crate::watched_stub_after_call::touched(cc) || al)
    }),
{
    lemma_after_call_run(after_call_enter_fn(w0), cc, depth);
}

/// **In post mode the code fails wherever the model's post mode does** (`post_step`). An event
/// that may change a permission at the byte fails as undecided (`watched_fp_after_call_event` returns
/// `post`), and post mode stays; the end of the protector of a tag fails as undecided exactly
/// where the model's pointer is a tag the checks know (`kptr`: at most `0xE0`); a new reference
/// into the tracked object gets the unknown tag, the model's unknown pointer.
pub proof fn theorem_after_call_code_post(w: FpAfterCall, depth: u8, s: crate::watched_kspec::KState, tag: u8)
    requires w.post,
    ensures
        after_call_event_fn(w, depth).post,
        (w.post && tag <= 0xE0u8) == (crate::watched_stub_kcode::kptr(s, tag) is Tag),
        crate::watched_stub_kcode::kptr(s, 255u8) is Unknown,
{
}

/// The code's `FpAfterCall` flags over a harness (`watched_stub_n::Top`) up to the entry of call `i`: each
/// earlier call's `mid` (outside the proof's call: depth 0), then the call (its entry, its events
/// at `depth`, an allocation of the tracked object where `al` says so, its return).
pub open spec fn after_call_upto(w: FpAfterCall, ts: Seq<crate::watched_stub_n::Top>, al: Seq<bool>, depth: u8,
    i: int) -> FpAfterCall
    decreases i,
{
    if i <= 0 {
        w
    } else {
        let w1 = after_call_upto(w, ts, al, depth, i - 1);
        let t = ts[i - 1];
        let wm = after_call_run(w1, t.mid, 0u8);
        let w2 = after_call_run(after_call_enter_fn(wm), crate::watched_stub::call_body(t.k, t.body), depth);
        after_call_leave_fn(if al[i - 1] { after_call_alloc_fn(w2) } else { w2 })
    }
}

pub proof fn lemma_after_call_upto(w: FpAfterCall, ts: Seq<crate::watched_stub_n::Top>, al: Seq<bool>, depth: u8,
    i: int)
    requires depth != 0u8, 0 <= i <= ts.len(), al.len() == ts.len(),
    ensures
        after_call_upto(w, ts, al, depth, i).post == (w.post || exists|k: int| 0 <= k < i
            && #[trigger] crate::watched_stub_n::leaves_post(ts, al, k)),
    decreases i,
{
    if i > 0 {
        lemma_after_call_upto(w, ts, al, depth, i - 1);
        let w1 = after_call_upto(w, ts, al, depth, i - 1);
        let t = ts[i - 1];
        let wm = after_call_run(w1, t.mid, 0u8);
        lemma_after_call_run(w1, t.mid, 0u8);
        theorem_after_call_code_decision(wm, crate::watched_stub::call_body(t.k, t.body), depth, al[i - 1]);
        if exists|k: int| 0 <= k < i && #[trigger] crate::watched_stub_n::leaves_post(ts, al, k) {
            let k = choose|k: int| 0 <= k < i && #[trigger] crate::watched_stub_n::leaves_post(ts, al, k);
            if k < i - 1 {
                assert(exists|k2: int| 0 <= k2 < i - 1 && #[trigger] crate::watched_stub_n::leaves_post(ts,
                    al, k2));
            }
        }
        if crate::watched_stub_n::leaves_post(ts, al, i - 1) {
            assert(exists|k: int| 0 <= k < i && #[trigger] crate::watched_stub_n::leaves_post(ts, al, k));
        }
        if exists|k: int| 0 <= k < i - 1 && #[trigger] crate::watched_stub_n::leaves_post(ts, al, k) {
            let k = choose|k: int| 0 <= k < i - 1 && #[trigger] crate::watched_stub_n::leaves_post(ts, al,
                k);
            assert(exists|k2: int| 0 <= k2 < i && #[trigger] crate::watched_stub_n::leaves_post(ts, al, k2));
        }
    }
}

/// **The post-mode rule's condition is the model's.** In `watched_fp_enter`, the rule fails a
/// top-level call of the proof's target when `watched_fp_after_call_enter` returns `true`, which is the
/// flags' `post` there (its specification). From the harness's start (`watched_fp_after_call_new`), at the
/// entry of call `i` (after its `mid`) that is: some earlier call touched the byte or allocated its
/// object. So the first call the rule fails is the one after `first_post`'s, where `rule_cut` puts
/// `Wild`, and the rule fails none before it.
pub proof fn theorem_post_rule_code(ts: Seq<crate::watched_stub_n::Top>, al: Seq<bool>, depth: u8,
    i: int)
    requires depth != 0u8, 0 <= i < ts.len(), al.len() == ts.len(),
    ensures
        after_call_run(after_call_upto(after_call_new_fn(), ts, al, depth, i), ts[i].mid, 0u8).post == exists|k: int| 0 <= k
            < i && #[trigger] crate::watched_stub_n::leaves_post(ts, al, k),
        ({
            let j = crate::watched_stub_n::first_post(ts, al, 0);
            &&& i <= j ==> !after_call_run(after_call_upto(after_call_new_fn(), ts, al, depth, i), ts[i].mid, 0u8).post
            &&& (j < ts.len() - 1 && i == j + 1) ==> after_call_run(after_call_upto(after_call_new_fn(), ts, al, depth, i),
                ts[i].mid, 0u8).post
        }),
{
    lemma_after_call_upto(after_call_new_fn(), ts, al, depth, i);
    lemma_after_call_run(after_call_upto(after_call_new_fn(), ts, al, depth, i), ts[i].mid, 0u8);
    crate::watched_stub_n::lemma_first_post(ts, al, 0);
    let j = crate::watched_stub_n::first_post(ts, al, 0);
    if j < ts.len() - 1 && i == j + 1 {
        assert(crate::watched_stub_n::leaves_post(ts, al, j));
    }
}

/// One word of the tag store as the glue sees it (`kani_aliasing!`): its four fields (as every
/// byte of the word holds them after a store), its object's epoch (`FIELD_EPOCH`) and the
/// generation.
pub struct TWord {
    pub tag: u8,
    pub tag_inv: u8,
    pub at: u8,
    pub at_inv: u8,
    pub oe: u8,
    pub g: u8,
}

/// The glue's operations on the word: a store of a pointer's tag there
/// (`watched_aliasing_store_tag` with `enabled`), `aliasing_forget_all`, `aliasing_forget_tags`
/// of its object, and `clear_word` (a write of other bytes over it).
pub enum TOp {
    Store { tag: u8 },
    ForgetAll,
    ForgetObj,
    Clear,
}

pub open spec fn tepoch(w: TWord) -> u8 {
    fepoch_sum_fn(w.oe, w.g)
}

pub open spec fn tstep(w: TWord, op: TOp) -> TWord {
    match op {
        TOp::Store { tag } => {
            let r = ftag_record_fn(tag, tepoch(w));
            if r.0 {
                TWord { tag: r.1, tag_inv: !r.1, at: tepoch(w), at_inv: !tepoch(w), ..w }
            } else {
                TWord { tag_inv: 255u8, ..w }
            }
        },
        TOp::ForgetAll => TWord { g: fepoch_next_fn(w.g), ..w },
        TOp::ForgetObj => TWord { oe: fepoch_next_fn(w.oe), ..w },
        TOp::Clear => TWord { tag_inv: 255u8, ..w },
    }
}

pub open spec fn trun(w: TWord, ops: Seq<TOp>) -> TWord
    decreases ops.len(),
{
    if ops.len() == 0 {
        w
    } else {
        tstep(trun(w, ops.drop_last()), ops.last())
    }
}

/// `aliasing_load_tag` at the word.
pub open spec fn tload(w: TWord) -> u8 {
    ftag_accept_fn(w.tag, w.tag_inv, w.at, w.at_inv, tepoch(w))
}

/// A word of an object just allocated: its shadow memory is zero, at the generation `g`.
pub open spec fn tinit(g: u8) -> TWord {
    TWord { tag: 0u8, tag_inv: 0u8, at: 0u8, at_inv: 0u8, oe: 0u8, g }
}

/// The word as the model's variable: the tag of the last operation if it stored a known tag at
/// an epoch that keeps tags; unknown otherwise (a forget, a clear, an unknown tag or a saturated
/// epoch since the last store, or no store at all).
pub open spec fn tval(w: TWord, ops: Seq<TOp>) -> Option<u8> {
    if ops.len() == 0 {
        None
    } else {
        match ops.last() {
            TOp::Store { tag } => if tag != 255u8 && tepoch(trun(w, ops.drop_last())) != 255u8 {
                Some(tag)
            } else {
                None
            },
            _ => None,
        }
    }
}

/// A word whose load gives the unknown tag, and still does after any forget.
pub open spec fn tdead(w: TWord) -> bool {
    w.tag == 0u8 || w.tag != !w.tag_inv || w.at != !w.at_inv || w.at < tepoch(w)
}

pub open spec fn tinv(w: TWord, v: Option<u8>) -> bool {
    match v {
        Some(t) => t != 255u8 && w.tag == (t as int + 1) as u8 && w.tag_inv == !w.tag && w.at
            == tepoch(w) && w.at_inv == !w.at && tepoch(w) != 255u8,
        None => tdead(w),
    }
}

/// The epochs only grow, and strictly until they saturate.
pub proof fn lemma_tepoch_up(w: TWord)
    ensures
        tepoch(TWord { g: fepoch_next_fn(w.g), ..w }) >= tepoch(w),
        tepoch(TWord { oe: fepoch_next_fn(w.oe), ..w }) >= tepoch(w),
        tepoch(w) != 255u8 ==> tepoch(TWord { g: fepoch_next_fn(w.g), ..w }) > tepoch(w),
        tepoch(w) != 255u8 ==> tepoch(TWord { oe: fepoch_next_fn(w.oe), ..w }) > tepoch(w),
{
}

pub proof fn lemma_tdead_load(w: TWord)
    requires tdead(w),
    ensures tload(w) == 255u8,
{
}

pub proof fn lemma_tinv_load(w: TWord, t: u8)
    requires tinv(w, Some(t)),
    ensures tload(w) == t,
{
    lemma_not_not(w.tag);
    lemma_not_not(w.at);
}

pub proof fn lemma_tinv_step(w: TWord, v: Option<u8>, op: TOp)
    requires tinv(w, v),
    ensures
        tinv(tstep(w, op), match op {
            TOp::Store { tag } => if tag != 255u8 && tepoch(w) != 255u8 { Some(tag) } else { None },
            _ => None,
        }),
{
    lemma_tepoch_up(w);
    lemma_not_not(w.tag);
    lemma_not_not(w.at);
    match op {
        TOp::Store { tag } => {
            let r = ftag_record_fn(tag, tepoch(w));
            if !r.0 {
                let w2 = tstep(w, op);
                assert(!255u8 == 0u8) by (bit_vector);
                assert(w2.tag == 0u8 || w2.tag != !w2.tag_inv);
            }
        },
        TOp::Clear => {
            let w2 = tstep(w, op);
            assert(!255u8 == 0u8) by (bit_vector);
            if let Some(t) = v {
                assert(w2.tag != 0u8);
            }
            assert(w2.tag == 0u8 || w2.tag != !w2.tag_inv);
        },
        _ => {},
    }
}

pub proof fn lemma_tinv_run(g0: u8, ops: Seq<TOp>)
    ensures tinv(trun(tinit(g0), ops), tval(tinit(g0), ops)),
    decreases ops.len(),
{
    if ops.len() > 0 {
        let pre = ops.drop_last();
        lemma_tinv_run(g0, pre);
        lemma_tinv_step(trun(tinit(g0), pre), tval(tinit(g0), pre), ops.last());
    }
}

/// **The tag store is a memory of tags with forgetting.** For any sequence
/// of the glue's operations on a word since its object was allocated, `aliasing_load_tag` there
/// gives the tag of the last store if no forget of its object, `aliasing_forget_all` or clear came
/// after it (and the store kept it: a known tag, an epoch below saturation), and the unknown tag
/// otherwise. So the model's variables are the words: a load is a copy of its word's variable, a
/// store an assignment, and a forget a `Forget` of the words it reaches.
pub proof fn theorem_tag_store(g0: u8, ops: Seq<TOp>)
    ensures
        tload(trun(tinit(g0), ops)) == (match tval(tinit(g0), ops) {
            Some(t) => t,
            None => 255u8,
        }),
{
    lemma_tinv_run(g0, ops);
    let w = trun(tinit(g0), ops);
    match tval(tinit(g0), ops) {
        Some(t) => lemma_tinv_load(w, t),
        None => lemma_tdead_load(w),
    }
}

pub open spec fn umax(a: u8, b: u8) -> u8 {
    if a >= b { a } else { b }
}

/// A load whose word's bytes hold the fields of two stores of different values (stores at
/// overlapping, unaligned words) gives the unknown tag: `shadow_get` takes each field's maximum
/// over the bytes, and the maxima of two values and of their complements are no complements.
pub proof fn lemma_tag_mix(a: u8, b: u8)
    requires a != b,
    ensures umax(a, b) != !umax(!a, !b),
{
    assert(a != b ==> (if a >= b { a } else { b }) != !(if !a >= !b { !a } else { !b })) by (bit_vector);
}

pub proof fn lemma_not_not(x: u8)
    ensures !(!x) == x, !255u8 == 0u8,
{
    assert(!(!x) == x) by (bit_vector);
    assert(!255u8 == 0u8) by (bit_vector);
}

/// The store gives back what it recorded, at the epoch it recorded it.
pub proof fn lemma_tag_roundtrip(tag: u8, epoch: u8)
    requires ftag_record_fn(tag, epoch).0,
    ensures ({
        let st = ftag_record_fn(tag, epoch).1;
        ftag_accept_fn(st, !st, epoch, !epoch, epoch) == tag
    }),
{
    let st = ftag_record_fn(tag, epoch).1;
    lemma_not_not(st);
    lemma_not_not(epoch);
}

/// A word whose tag was cleared (its complement set to all ones: `aliasing_clear_tags`, a store
/// of an unknown tag or at a saturated epoch) gives the unknown tag.
pub proof fn lemma_tag_cleared(stored: u8, epoch_at: u8, epoch_at_inv: u8, now: u8)
    ensures ftag_accept_fn(stored, 255u8, epoch_at, epoch_at_inv, now) == 255u8,
{
    lemma_not_not(stored);
}

/// The epochs only grow.
pub proof fn lemma_epoch_mono(e1: u8, g1: u8, e2: u8, g2: u8)
    requires e2 >= e1, g2 >= g1,
    ensures
        fepoch_sum_fn(e2, g2) >= fepoch_sum_fn(e1, g1),
        fepoch_next_fn(e1) >= e1,
        g2 >= g1 ==> fepoch_next_fn(g2) >= fepoch_next_fn(g1),
{
}

/// **A tag stored before a forget is unknown after it** (`aliasing_forget_all` at the entry and the
/// return of the proof's call: `theorem_after_call`'s `leave_env`). A word recorded at the object's epoch
/// `fepoch_sum(e1, g1)`, loaded when the object's own epoch is `e2 >= e1` and the generation `g2`
/// is past `g1` (every `aliasing_forget_all` after the store gives `g2 >= fepoch_next(g1)`): the
/// load finds the unknown tag. (The fields are those `aliasing_store_tag` wrote, as CBMC's shadow
/// memory keeps them.)
pub proof fn theorem_forget(tag: u8, e1: u8, g1: u8, e2: u8, g2: u8)
    requires
        ftag_record_fn(tag, fepoch_sum_fn(e1, g1)).0,
        e2 >= e1,
        g2 >= fepoch_next_fn(g1),
    ensures ({
        let at = fepoch_sum_fn(e1, g1);
        let st = ftag_record_fn(tag, at).1;
        ftag_accept_fn(st, !st, at, !at, fepoch_sum_fn(e2, g2)) == 255u8
    }),
{
    let at = fepoch_sum_fn(e1, g1);
    let st = ftag_record_fn(tag, at).1;
    lemma_not_not(st);
    lemma_not_not(at);
    assert(at < 255u8);
    assert(g1 < 255u8);
    assert(fepoch_sum_fn(e2, g2) > at);
}

/// **`theorem_after_call` for the code.** In `theorem_after_call`'s setting, with the code's flags at the proof's
/// call (`w0` before it, the call's events at a depth of at least 1, allocations of the tracked
/// object in it or not): whichever way the code goes at the return, Kani reports a failure of the
/// harness. Where the code restores (`watched_fp_after_call_leave`), a run of the rest from the restored
/// state fails in some instance; where it goes to post mode, the rest fails as undecided
/// (`post_run`, which is the code's post mode by `theorem_after_call_code_post`); for every pointer state
/// the code may keep (`leave_env`, whose forgetting `theorem_forget` proves for stored tags).
pub proof fn theorem_after_call_code(k: crate::watched_stub::Call, body: Seq<crate::watched_stub::Stmt>,
    fresh: bool, pv: ISet<nat>, pc: ISet<nat>, pvq: ISet<nat>, pre: Seq<crate::watched_stub::Stmt>,
    q: Seq<crate::watched_stub::Stmt>, chs: Seq<crate::watched_stub::Ch>, w0: FpAfterCall, depth: u8,
    al: bool)
    requires
        depth != 0u8,
        crate::watched_stub::call_wf(k, body, pv),
        crate::watched_stub::stmts_ok(q, pvq),
        crate::watched_stub_after_call::ends_in(crate::watched_stub::call_body(k, body), pc),
        forall|v: nat| pc.contains(v) ==> !#[trigger] crate::watched_stub::writes_in(pre, v),
        forall|v: nat| pvq.contains(v) ==> !#[trigger] crate::watched_stub::writes_in(
            crate::watched_stub::call_body(k, body), v),
        chs.len() == pre.len() + crate::watched_stub::call_body(k, body).len() + q.len(),
        crate::watched_stub::failed(crate::watched_stub::run(crate::watched_stub::init_cfg(), pre + (
            crate::watched_stub::call_body(k, body) + q), chs)),
    ensures
        exists|chs2: Seq<crate::watched_stub::Ch>| chs2.len() == chs.len() && #[trigger]
            after_call_code_reports(k, body, fresh, pre, q, pvq, chs2, w0, depth, al),
{
    crate::watched_stub_after_call::theorem_after_call(k, body, fresh, pv, pc, pvq, pre, q, chs);
    let chs2 = choose|chs2: Seq<crate::watched_stub::Ch>| chs2.len() == chs.len() && #[trigger]
        crate::watched_stub_after_call::after_call_reports(k, body, fresh, pre, q, pvq, chs2);
    theorem_after_call_code_decision(w0, crate::watched_stub::call_body(k, body), depth, al);
    assert(after_call_code_reports(k, body, fresh, pre, q, pvq, chs2, w0, depth, al));
}

/// What the code reports of the harness (`theorem_after_call_code`): the prefix or the call in the
/// harness's own instance (`harness_reports`), or the rest, as the code goes at the return.
pub open spec fn after_call_code_reports(k: crate::watched_stub::Call, body: Seq<crate::watched_stub::Stmt>,
    fresh: bool, pre: Seq<crate::watched_stub::Stmt>, q: Seq<crate::watched_stub::Stmt>,
    pvq: ISet<nat>, chs: Seq<crate::watched_stub::Ch>, w0: FpAfterCall, depth: u8, al: bool) -> bool {
    let n = pre.len() as int;
    let cc = crate::watched_stub::call_body(k, body);
    let m = n + cc.len();
    let w2 = after_call_run(after_call_enter_fn(w0), cc, depth);
    let w3 = if al { after_call_alloc_fn(w2) } else { w2 };
    let c = crate::watched_stub::run(crate::watched_stub::init_cfg(), pre, chs.subrange(0, n))->Ok_0;
    ||| crate::watched_stub_own_call::harness_reports(k, body, fresh, pre, chs.subrange(0, m))
    ||| (crate::watched_stub::run(crate::watched_stub::init_cfg(), pre + cc, chs.subrange(0, m)) is Ok
        && (after_call_restore_fn(w3) ==> forall|se: Map<nat, SPtr>| #[trigger]
        crate::watched_stub_after_call::leave_env(cc, c, se, pvq) ==> exists|chs3: Seq<crate::watched_stub::Ch>|
        chs3.len() == q.len() && #[trigger] crate::watched_stub::kani_fails(crate::watched_stub::run(
        crate::watched_stub::mk(c.m, se), q, chs3))) && (!after_call_restore_fn(w3) ==> forall|se: Map<nat,
        SPtr>| #[trigger] crate::watched_stub_after_call::leave_env(cc, c, se, pvq)
        ==> crate::watched_stub_after_call::post_run(se, q)))
}

// =============================================================================================
// Keeps (the keep's logic out of the glue): the code's keep is the `k`-slot monitor's `kkeep`
// =============================================================================================

/// `watched_lower`.
pub open spec fn flower_fn(s: WatchedState, perm: u8) -> WatchedState {
    WatchedState {
        valid: ((s.valid & !1u8) | ((perm != 4u8) as u8)) as u8,
        active: ((s.active & !1u8) | ((perm == 2u8) as u8)) as u8,
        frozen: ((s.frozen & !1u8) | ((perm == 3u8) as u8)) as u8,
        conflicted: (s.conflicted & !1u8) as u8,
        interior: ((s.interior & !1u8) | ((perm == 1u8) as u8)) as u8,
        protected: (s.protected & !1u8) as u8,
        strong: (s.strong & !1u8) as u8,
        initialized: (s.initialized | 1u8) as u8,
        ..s
    }
}

/// `watched_fp_keep_new`: from `s0`, a state `s` and tag `r` the keep can give.
pub open spec fn fkeep_rel(s0: WatchedState, s: WatchedState, src: u8, in_object: bool,
    covers: bool, in_cell: bool, freeze: bool, is_shared: bool, node: u8, pick: u8, r: u8) -> bool {
    let wild = src <= 0xE0u8 && s0.tree_count != 0 && mtree_of_fn(s0, src) != 0;
    let choice: u8 = if pick == 0 { 0u8 } else { u8::MAX };
    if src == WATCHED_UNKNOWN_TAG || src == WATCHED_EXPOSED_TAG || wild {
        r == WATCHED_UNKNOWN_TAG && s == s0
    } else if src == WATCHED_OTHER_TAG {
        r == WATCHED_OTHER_TAG && s == s0
    } else {
        exists|mid: WatchedState| #[trigger] mnb_rest(s0, mid) && mnb_rel(s0, mid, src, in_object,
            covers, in_cell, freeze, is_shared, false, false, choice, false, r) && s == (if r & 0xC0u8
            == 0x40u8 && r & 1u8 != 0u8 { flower_fn(mid, node) } else { mid })
    }
}

/// `watched_lower` on one mask: bit 0 set from `v`, the other bits kept.
pub proof fn lemma_low_bit(x: u8, v: u8)
    requires v < 2u8,
    ensures
        ((x & !1u8) | v) as u8 & 1u8 == v,
        ((x & !1u8) | v) as u8 & 2u8 == x & 2u8,
        ((x & !1u8) | v) as u8 & 4u8 == x & 4u8,
        ((x & !1u8) | v) as u8 & 8u8 == x & 8u8,
        ((x & !1u8) | v) as u8 & 16u8 == x & 16u8,
        ((x & !1u8) | v) as u8 & 32u8 == x & 32u8,
{
    assert(((x & !1u8) | v) as u8 & 1u8 == v) by (bit_vector)
        requires v < 2u8;
    assert(((x & !1u8) | v) as u8 & 2u8 == x & 2u8) by (bit_vector)
        requires v < 2u8;
    assert(((x & !1u8) | v) as u8 & 4u8 == x & 4u8) by (bit_vector)
        requires v < 2u8;
    assert(((x & !1u8) | v) as u8 & 8u8 == x & 8u8) by (bit_vector)
        requires v < 2u8;
    assert(((x & !1u8) | v) as u8 & 16u8 == x & 16u8) by (bit_vector)
        requires v < 2u8;
    assert(((x & !1u8) | v) as u8 & 32u8 == x & 32u8) by (bit_vector)
        requires v < 2u8;
}

pub proof fn lemma_bool_u8(b: bool)
    ensures (b as u8) < 2u8, ((b as u8) == 1u8) == b,
{
}

/// `watched_lower` keeps the slots but `W`.
#[verifier::spinoff_prover]
pub proof fn lemma_mlower_slot(s: WatchedState, perm: u8, b: u8, anc: u8, tree: u8)
    requires b == 2u8 || b == 4u8 || b == 8u8 || b == 16u8 || b == 32u8,
    ensures mslot(flower_fn(s, perm), b, anc, tree) == mslot(s, b, anc, tree),
{
    let f = flower_fn(s, perm);
    lemma_bool_u8(perm != 4u8);
    lemma_bool_u8(perm == 2u8);
    lemma_bool_u8(perm == 3u8);
    lemma_bool_u8(perm == 1u8);
    lemma_low_bit(s.valid, (perm != 4u8) as u8);
    lemma_low_bit(s.active, (perm == 2u8) as u8);
    lemma_low_bit(s.frozen, (perm == 3u8) as u8);
    lemma_low_bit(s.conflicted, 0u8);
    lemma_low_bit(s.interior, (perm == 1u8) as u8);
    lemma_low_bit(s.protected, 0u8);
    lemma_low_bit(s.strong, 0u8);
    let c = s.conflicted;
    let p = s.protected;
    let st = s.strong;
    let i = s.initialized;
    assert((c & !1u8) as u8 == ((c & !1u8) | 0u8) as u8) by (bit_vector);
    assert((p & !1u8) as u8 == ((p & !1u8) | 0u8) as u8) by (bit_vector);
    assert((st & !1u8) as u8 == ((st & !1u8) | 0u8) as u8) by (bit_vector);
    assert((i | 1u8) as u8 & 2u8 == i & 2u8 && (i | 1u8) as u8 & 4u8 == i & 4u8 && (i | 1u8) as u8
        & 8u8 == i & 8u8 && (i | 1u8) as u8 & 16u8 == i & 16u8 && (i | 1u8) as u8 & 32u8 == i & 32u8)
        by (bit_vector);
}

/// `watched_lower` sets `W`'s node.
#[verifier::spinoff_prover]
pub proof fn lemma_mlower_w(s: WatchedState, perm: u8, anc: u8, tree: u8)
    ensures mslot(flower_fn(s, perm), 1u8, anc, tree) == (WatchedSlot { valid: perm != 4, active:
        perm == 2, frozen: perm == 3, conflicted: false, interior: perm == 1, protected: false,
        strong: false, initialized: true, ..mslot(s, 1u8, anc, tree) }),
{
    lemma_bool_u8(perm != 4u8);
    lemma_bool_u8(perm == 2u8);
    lemma_bool_u8(perm == 3u8);
    lemma_bool_u8(perm == 1u8);
    lemma_low_bit(s.valid, (perm != 4u8) as u8);
    lemma_low_bit(s.active, (perm == 2u8) as u8);
    lemma_low_bit(s.frozen, (perm == 3u8) as u8);
    lemma_low_bit(s.interior, (perm == 1u8) as u8);
    let c = s.conflicted;
    let p = s.protected;
    let st = s.strong;
    let i = s.initialized;
    assert((c & !1u8) as u8 & 1u8 == 0u8) by (bit_vector);
    assert((p & !1u8) as u8 & 1u8 == 0u8) by (bit_vector);
    assert((st & !1u8) as u8 & 1u8 == 0u8) by (bit_vector);
    assert((i | 1u8) as u8 & 1u8 != 0u8) by (bit_vector);
}

/// `watched_lower` on the view is `klower`.
#[verifier::spinoff_prover]
pub proof fn lemma_mlower(s: WatchedState, perm: u8)
    requires minv(s),
    ensures
        mview(flower_fn(s, perm)) == crate::watched_stub_kkeep::klower(mview(s), perm),
        minv(flower_fn(s, perm)),
{
    let f = flower_fn(s, perm);
    lemma_mlower_w(s, perm, s.anc_w, s.tree_w);
    lemma_mlower_slot(s, perm, 2u8, s.anc_t, s.tree_t);
    lemma_mlower_slot(s, perm, 4u8, s.anc_e1, s.tree_e1);
    lemma_mlower_slot(s, perm, 8u8, s.anc_e2, s.tree_e2);
    lemma_mlower_slot(s, perm, 16u8, s.anc_e3, s.tree_e3);
    lemma_mlower_slot(s, perm, 32u8, s.anc_e4, s.tree_e4);
    assert(f.anc_w == s.anc_w && f.tree_w == s.tree_w && f.chosen == s.chosen);
    assert(mview(f) == crate::watched_stub_kkeep::klower(mview(s), perm));
}

/// `watched_tree_of` on the view.
pub proof fn lemma_mtree_of(s: WatchedState, tag: u8)
    ensures mtree_of_fn(s, tag) == crate::watched_kspec::ktree_of(mview(s), tag),
{
}

/// The keep's new borrow from a known source, on the view.
#[verifier::spinoff_prover]
pub proof fn lemma_mkeep_nb(s0: WatchedState, mid: WatchedState, s: WatchedState, src: u8,
    it: crate::watched_stub_kkeep::KcItem, pick: u8, r: u8)
    requires
        minv(s0),
        !crate::watched_stub_kkeep::kkeep_unknown(mview(s0), src),
        src != WATCHED_OTHER_TAG,
        mnb_rel(s0, mid, src, true, it.covers, it.in_cell, it.freeze, it.is_shared, false, false,
            crate::watched_stub_kkeep::kchoice(pick), false, r),
        s == (if r & 0xC0u8 == 0x40u8 && r & 1u8 != 0u8 { flower_fn(mid, it.perm) } else { mid }),
    ensures
        mview(s) == crate::watched_stub_kkeep::kkeep_state(mview(s0), src, it, pick),
        r == crate::watched_stub_kkeep::kkeep_tag(mview(s0), src, it, pick),
        minv(s),
{
    hide(mview);
    hide(mnb_rel);
    hide(crate::watched_kspec::knb_state);
    hide(crate::watched_kspec::knb_tag);
    hide(flower_fn);
    lemma_mnb(s0, mid, src, true, it.covers, it.in_cell, it.freeze, it.is_shared, false, false,
        crate::watched_stub_kkeep::kchoice(pick), false, r);
    if r & 0xC0u8 == 0x40u8 && r & 1u8 != 0u8 {
        lemma_mlower(mid, it.perm);
    }
}

/// **The code's keep on the view.** In the tracked object, `watched_fp_keep_new` is the `k`-slot
/// monitor's keep (`kkeep_state`, `kkeep_tag`) on the view.
#[verifier::spinoff_prover]
pub proof fn lemma_mkeep(s0: WatchedState, s: WatchedState, src: u8,
    it: crate::watched_stub_kkeep::KcItem, pick: u8, r: u8)
    requires
        minv(s0),
        fkeep_rel(s0, s, src, true, it.covers, it.in_cell, it.freeze, it.is_shared, it.perm, pick, r),
    ensures
        mview(s) == crate::watched_stub_kkeep::kkeep_state(mview(s0), src, it, pick),
        r == crate::watched_stub_kkeep::kkeep_tag(mview(s0), src, it, pick),
        minv(s),
{
    lemma_mtree_of(s0, src);
    let choice: u8 = if pick == 0 { 0u8 } else { u8::MAX };
    assert(choice == crate::watched_stub_kkeep::kchoice(pick));
    assert(mview(s0).tree_count == s0.tree_count);
    let wild = src <= 0xE0u8 && s0.tree_count != 0 && mtree_of_fn(s0, src) != 0;
    assert(crate::watched_stub_kkeep::kkeep_unknown(mview(s0), src) == (src == WATCHED_UNKNOWN_TAG
        || src == WATCHED_EXPOSED_TAG || wild));
    if !(src == WATCHED_UNKNOWN_TAG || src == WATCHED_EXPOSED_TAG || wild) && src != WATCHED_OTHER_TAG {
        let mid = choose|mid: WatchedState| #[trigger] mnb_rest(s0, mid) && mnb_rel(s0, mid, src, true,
            it.covers, it.in_cell, it.freeze, it.is_shared, false, false, choice, false, r) && s == (if r
            & 0xC0u8 == 0x40u8 && r & 1u8 != 0u8 { flower_fn(mid, it.perm) } else { mid });
        lemma_mkeep_nb(s0, mid, s, src, it, pick, r);
    }
}

// ---------------------------------------------------------------------------------------------
// Stub soundness with keeps, for the mask code Kani runs
// ---------------------------------------------------------------------------------------------

/// One keep of the mask code: `watched_fp_keep_new` on the source's tag local.
pub open spec fn mkeep_rel(mc: crate::watched_stub_mcode::MCfg, k: crate::watched_stub::Call,
    it: crate::watched_stub_kkeep::KcItem, pick: u8, mc2: crate::watched_stub_mcode::MCfg) -> bool {
    let p = crate::watched_stub_mcode::mtag(mc, k.av[it.src as int]);
    exists|r: u8| #[trigger] fkeep_rel(mc.s, mc2.s, p, true, it.covers, it.in_cell, it.freeze,
        it.is_shared, it.perm, pick, r) && mc2.tags == mc.tags.insert(it.kv, r) && mc2.stubbed
        == mc.stubbed
}

pub open spec fn mkeeps_rel(mc: crate::watched_stub_mcode::MCfg, k: crate::watched_stub::Call,
    ks: Seq<crate::watched_stub_kkeep::KcItem>, picks: Seq<u8>, mc2: crate::watched_stub_mcode::MCfg)
    -> bool
    decreases ks.len(),
{
    if ks.len() == 0 {
        mc2 == mc
    } else {
        exists|m1: crate::watched_stub_mcode::MCfg| #[trigger] mkeep_rel(mc, k, ks[0], picks[0], m1)
            && mkeeps_rel(m1, k, ks.drop_first(), picks.drop_first(), mc2)
    }
}

/// The mask code's keeps are the `k`-slot monitor's on the view.
pub proof fn lemma_mkeeps_corr(mc: crate::watched_stub_mcode::MCfg,
    kc: crate::watched_stub_kcode::KCfg, k: crate::watched_stub::Call,
    ks: Seq<crate::watched_stub_kkeep::KcItem>, picks: Seq<u8>, mc2: crate::watched_stub_mcode::MCfg)
    requires
        crate::watched_stub_mcode::mcorr(mc, kc),
        picks.len() == ks.len(),
        mkeeps_rel(mc, k, ks, picks, mc2),
    ensures crate::watched_stub_mcode::mcorr(mc2, crate::watched_stub_kkeep::kkeeps(kc, k, ks, picks)),
    decreases ks.len(),
{
    if ks.len() > 0 {
        let it = ks[0];
        let m1 = choose|m1: crate::watched_stub_mcode::MCfg| #[trigger] mkeep_rel(mc, k, ks[0], picks[0],
            m1) && mkeeps_rel(m1, k, ks.drop_first(), picks.drop_first(), mc2);
        let p = crate::watched_stub_mcode::mtag(mc, k.av[it.src as int]);
        assert(p == crate::watched_stub_kcode::ktag(kc, k.av[it.src as int]));
        let r = choose|r: u8| #[trigger] fkeep_rel(mc.s, m1.s, p, true, it.covers, it.in_cell,
            it.freeze, it.is_shared, it.perm, picks[0], r) && m1.tags == mc.tags.insert(it.kv, r)
            && m1.stubbed == mc.stubbed;
        lemma_mkeep(mc.s, m1.s, p, it, picks[0], r);
        let kc1 = crate::watched_stub_kkeep::kkeep(kc, k, it, picks[0]);
        assert(crate::watched_stub_mcode::mcorr(m1, kc1));
        lemma_mkeeps_corr(m1, kc1, k, ks.drop_first(), picks.drop_first(), mc2);
    }
}

/// Every mask run of the program with the stub and its keeps fails, with the choices `chs`
/// (the prefix's, the stub's entry, replay and value havoc's, then the rest's) and the keeps'
/// picks, and any hints.
pub open spec fn mstub_fails_k(s0: WatchedState, st0: bool, k: crate::watched_stub::Call,
    ks: Seq<crate::watched_stub_kkeep::KcItem>, pre: Seq<crate::watched_stub::Stmt>,
    cont: Seq<crate::watched_stub::Stmt>, chs: Seq<u8>, picks: Seq<u8>) -> bool {
    let n = pre.len() as int;
    let ne = crate::watched_stub_kkeep::eaf_seg(k).len() as int;
    let rest = crate::watched_stub_kkeep::rest_seg(k, ks, cont);
    forall|mws: Seq<bool>, o1: crate::watched_stub_mcode::MOut|
        mws.len() == chs.len() && #[trigger] crate::watched_stub_mcode::mruns(
            crate::watched_stub_mcode::mcfgs(s0, st0), pre, chs.subrange(0, n), mws.subrange(0, n), o1)
            ==> match o1 {
            crate::watched_stub_mcode::MOut::Fail => true,
            crate::watched_stub_mcode::MOut::Stop => false,
            crate::watched_stub_mcode::MOut::Ok(mc) => !crate::watched_stub_mcode::margs_known(k, mc)
                || forall|o2: crate::watched_stub_mcode::MOut| #[trigger] crate::watched_stub_mcode::mruns(
                crate::watched_stub_mcode::MCfg { stubbed: true, ..mc },
                crate::watched_stub_kkeep::eaf_seg(k), chs.subrange(n, n + ne), mws.subrange(n, n + ne),
                o2) ==> match o2 {
                crate::watched_stub_mcode::MOut::Fail => true,
                crate::watched_stub_mcode::MOut::Stop => false,
                crate::watched_stub_mcode::MOut::Ok(mc1) => forall|mc2: crate::watched_stub_mcode::MCfg,
                    o3: crate::watched_stub_mcode::MOut| #[trigger] mkeeps_rel(mc1, k, ks, picks, mc2)
                    && #[trigger] crate::watched_stub_mcode::mruns(mc2, rest, chs.subrange(n + ne,
                    chs.len() as int), mws.subrange(n + ne, mws.len() as int), o3) ==> o3 is Fail,
            },
        }
}

/// After the gate: where the model's stub fails as Kani reports from the call on, every mask run
/// of the stub fails.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
pub proof fn lemma_mstub_after_k(k: crate::watched_stub::Call,
    ks: Seq<crate::watched_stub_kkeep::KcItem>, ev: ISet<nat>, cont: Seq<crate::watched_stub::Stmt>,
    mcs: crate::watched_stub_mcode::MCfg, kcs: crate::watched_stub_kcode::KCfg,
    c1: crate::watched_stub::Cfg, che_m: Seq<crate::watched_stub::Ch>,
    chk_m: Seq<crate::watched_stub::Ch>, chr_m: Seq<crate::watched_stub::Ch>, mws_e: Seq<bool>,
    mws_r: Seq<bool>, o2: crate::watched_stub_mcode::MOut)
    requires
        crate::watched_stub_mcode::mcorr(mcs, kcs),
        crate::watched_stub_kcode::kcorr(kcs, c1, ev),
        kcs.stubbed,
        crate::watched_stub_kkeep::kcs_ok(k, ks, ev),
        crate::watched_stub_kcode::kst_oks(crate::watched_stub_kkeep::eaf_seg(k), ev),
        crate::watched_stub_kcode::kst_oks(crate::watched_stub_kkeep::rest_seg(k, ks, cont), ev),
        che_m.len() == crate::watched_stub_kkeep::eaf_seg(k).len(),
        chk_m.len() == ks.len(),
        chr_m.len() == crate::watched_stub_kkeep::rest_seg(k, ks, cont).len(),
        mws_e.len() == che_m.len(),
        mws_r.len() == chr_m.len(),
        crate::watched_stub::kani_fails(crate::watched_stub::run(c1, crate::watched_stub_kkeep::eaf_seg(k)
            + (crate::watched_stub_keep::seg_k(k, crate::watched_stub_kkeep::kc_models(ks))
            + crate::watched_stub_kkeep::rest_seg(k, ks, cont)), che_m + (chk_m + chr_m))),
        crate::watched_stub_mcode::mruns(mcs, crate::watched_stub_kkeep::eaf_seg(k),
            crate::watched_stub_kcode::kchs(che_m), mws_e, o2),
    ensures
        match o2 {
            crate::watched_stub_mcode::MOut::Fail => true,
            crate::watched_stub_mcode::MOut::Stop => false,
            crate::watched_stub_mcode::MOut::Ok(mc1) => forall|mc2: crate::watched_stub_mcode::MCfg,
                o3: crate::watched_stub_mcode::MOut| #[trigger] mkeeps_rel(mc1, k, ks,
                crate::watched_stub_kkeep::ch_picks(chk_m), mc2) && #[trigger]
                crate::watched_stub_mcode::mruns(mc2, crate::watched_stub_kkeep::rest_seg(k, ks, cont),
                crate::watched_stub_kcode::kchs(chr_m), mws_r, o3) ==> o3 is Fail,
        },
{
    let ms = crate::watched_stub_kkeep::kc_models(ks);
    let eaf = crate::watched_stub_kkeep::eaf_seg(k);
    let kk = crate::watched_stub_keep::seg_k(k, ms);
    let rest = crate::watched_stub_kkeep::rest_seg(k, ks, cont);
    let picks = crate::watched_stub_kkeep::ch_picks(chk_m);
    crate::watched_stub_kcode::lemma_mchs_kchs(che_m);
    crate::watched_stub_kcode::lemma_mchs_kchs(chr_m);
    crate::watched_stub::lemma_run_append(c1, eaf, kk + rest, che_m, chk_m + chr_m);
    crate::watched_stub_mcode::lemma_mruns_corr(mcs, kcs, c1, ev, eaf,
        crate::watched_stub_kcode::kchs(che_m), mws_e, o2);
    crate::watched_stub_kcode::lemma_krun_corr(kcs, c1, ev, eaf, crate::watched_stub_kcode::kchs(che_m));
    if let crate::watched_stub::SOut::Ok(c2) = crate::watched_stub::run(c1, eaf, che_m) {
        let kc2 = crate::watched_stub_kcode::krun(kcs, eaf, crate::watched_stub_kcode::kchs(che_m))->Ok_0;
        let mc1 = o2->Ok_0;
        crate::watched_stub::lemma_run_append(c2, kk, rest, chk_m, chr_m);
        assert forall|j: int| 0 <= j < ms.len() implies (#[trigger] chk_m[j] is W) == (
            crate::watched_stub_kkeep::pick_chs(picks)[j] is W) by {
            assert(crate::watched_stub_kkeep::pick_chs(picks)[j] == crate::watched_stub_kkeep::pick_ch(
                crate::watched_stub_kkeep::ch_pick(chk_m[j])));
        }
        crate::watched_stub_kkeep::lemma_seg_k_choices(c2, k, ms, chk_m,
            crate::watched_stub_kkeep::pick_chs(picks));
        crate::watched_stub_kkeep::lemma_kkeeps_corr(kc2, c2, ev, k, ks, picks);
        let c3 = crate::watched_stub::run(c2, kk, chk_m)->Ok_0;
        let kc3 = crate::watched_stub_kkeep::kkeeps(kc2, k, ks, picks);
        assert forall|mc2: crate::watched_stub_mcode::MCfg, o3: crate::watched_stub_mcode::MOut|
            #[trigger] mkeeps_rel(mc1, k, ks, picks, mc2) && #[trigger] crate::watched_stub_mcode::mruns(
            mc2, rest, crate::watched_stub_kcode::kchs(chr_m), mws_r, o3) implies o3 is Fail by {
            lemma_mkeeps_corr(mc1, kc2, k, ks, picks, mc2);
            crate::watched_stub_mcode::lemma_mruns_corr(mc2, kc3, c3, ev, rest,
                crate::watched_stub_kcode::kchs(chr_m), mws_r, o3);
        }
    }
}

/// The code's choices for the model's: the prefix's, the stub's entry, replay and value havoc's,
/// the rest's; and the keeps' picks.
pub open spec fn kchs_of(k: crate::watched_stub::Call, ks: Seq<crate::watched_stub_kkeep::KcItem>,
    pre: Seq<crate::watched_stub::Stmt>, chs2m: Seq<crate::watched_stub::Ch>) -> Seq<u8> {
    let n = pre.len() as int;
    let ne = crate::watched_stub_kkeep::eaf_seg(k).len() as int;
    let nk = ks.len() as int;
    crate::watched_stub_kcode::kchs(chs2m.subrange(0, n)) + (crate::watched_stub_kcode::kchs(
        chs2m.subrange(n, n + ne)) + crate::watched_stub_kcode::kchs(chs2m.subrange(n + ne + nk,
        chs2m.len() as int)))
}

pub open spec fn picks_of(k: crate::watched_stub::Call, ks: Seq<crate::watched_stub_kkeep::KcItem>,
    pre: Seq<crate::watched_stub::Stmt>, chs2m: Seq<crate::watched_stub::Ch>) -> Seq<u8> {
    let n = pre.len() as int;
    let ne = crate::watched_stub_kkeep::eaf_seg(k).len() as int;
    crate::watched_stub_kkeep::ch_picks(chs2m.subrange(n + ne, n + ne + ks.len()))
}

/// Where the model's program with the stub fails as Kani reports, or reaches the call with an
/// argument unknown, every mask run of it (with the code's choices for the model's) fails.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_mstub_fails_k(s0: WatchedState, obj: usize, off: usize, ne: u8,
    k: crate::watched_stub::Call, ks: Seq<crate::watched_stub_kkeep::KcItem>, ev: ISet<nat>,
    pre: Seq<crate::watched_stub::Stmt>, cont: Seq<crate::watched_stub::Stmt>, st0: bool,
    chs2m: Seq<crate::watched_stub::Ch>)
    requires
        minit(s0, obj, off, ne),
        crate::watched_stub_kkeep::kcs_ok(k, ks, ev),
        crate::watched_stub_kcode::kst_oks(pre, ev),
        st0 || crate::watched_stub_kcode::noexp(pre),
        crate::watched_stub_kcode::kst_oks(crate::watched_stub_kkeep::eaf_seg(k), ev),
        crate::watched_stub_kcode::kst_oks(crate::watched_stub_kkeep::rest_seg(k, ks, cont), ev),
        chs2m.len() == pre.len() + crate::watched_stub_keep::call_stub_k(k,
            crate::watched_stub_kkeep::kc_models(ks)).len() + cont.len(),
        crate::watched_stub::kani_fails(crate::watched_stub::run(crate::watched_stub::init_cfg(), pre + (
            crate::watched_stub_keep::call_stub_k(k, crate::watched_stub_kkeep::kc_models(ks)) + cont),
            chs2m)) || (crate::watched_stub::run(crate::watched_stub::init_cfg(), pre, chs2m.subrange(0,
            pre.len() as int)) is Ok && !crate::watched_stub::args_known(k, crate::watched_stub::run(
            crate::watched_stub::init_cfg(), pre, chs2m.subrange(0, pre.len() as int))->Ok_0)),
    ensures mstub_fails_k(s0, st0, k, ks, pre, cont, kchs_of(k, ks, pre, chs2m), picks_of(k, ks, pre,
        chs2m)),
{
    let n = pre.len() as int;
    let ne2 = crate::watched_stub_kkeep::eaf_seg(k).len() as int;
    let nk = ks.len() as int;
    let ms = crate::watched_stub_kkeep::kc_models(ks);
    let eaf = crate::watched_stub_kkeep::eaf_seg(k);
    let kk = crate::watched_stub_keep::seg_k(k, ms);
    let rest = crate::watched_stub_kkeep::rest_seg(k, ks, cont);
    let c0 = crate::watched_stub::init_cfg();
    let kc0 = crate::watched_stub_kcode::kcfgs(mview(s0), st0);
    let mc0 = crate::watched_stub_mcode::mcfgs(s0, st0);
    crate::watched_stub_mcode::lemma_mstart(s0, obj, off, ne, ev, st0);
    assert(crate::watched_stub_keep::call_stub_k(k, ms) + cont =~= eaf + (kk + rest));
    let chp_m = chs2m.subrange(0, n);
    let che_m = chs2m.subrange(n, n + ne2);
    let chk_m = chs2m.subrange(n + ne2, n + ne2 + nk);
    let chr_m = chs2m.subrange(n + ne2 + nk, chs2m.len() as int);
    assert(chs2m =~= chp_m + (che_m + (chk_m + chr_m)));
    crate::watched_stub_kcode::lemma_mchs_kchs(chp_m);
    let chp = crate::watched_stub_kcode::kchs(chp_m);
    let che = crate::watched_stub_kcode::kchs(che_m);
    let chr = crate::watched_stub_kcode::kchs(chr_m);
    let chs = kchs_of(k, ks, pre, chs2m);
    let picks = picks_of(k, ks, pre, chs2m);
    assert(chs =~= chp + (che + chr));
    assert(chs.subrange(0, n) =~= chp);
    assert(chs.subrange(n, n + ne2) =~= che);
    assert(chs.subrange(n + ne2, chs.len() as int) =~= chr);
    crate::watched_stub::lemma_run_append(c0, pre, eaf + (kk + rest), chp_m, che_m + (chk_m + chr_m));
    assert forall|mws: Seq<bool>, o1: crate::watched_stub_mcode::MOut|
        mws.len() == chs.len() && #[trigger] crate::watched_stub_mcode::mruns(mc0, pre, chs.subrange(0,
            n), mws.subrange(0, n), o1) implies match o1 {
            crate::watched_stub_mcode::MOut::Fail => true,
            crate::watched_stub_mcode::MOut::Stop => false,
            crate::watched_stub_mcode::MOut::Ok(mc) => !crate::watched_stub_mcode::margs_known(k, mc)
                || forall|o2: crate::watched_stub_mcode::MOut| #[trigger] crate::watched_stub_mcode::mruns(
                crate::watched_stub_mcode::MCfg { stubbed: true, ..mc }, eaf, chs.subrange(n, n + ne2),
                mws.subrange(n, n + ne2), o2) ==> match o2 {
                crate::watched_stub_mcode::MOut::Fail => true,
                crate::watched_stub_mcode::MOut::Stop => false,
                crate::watched_stub_mcode::MOut::Ok(mc1) => forall|mc2: crate::watched_stub_mcode::MCfg,
                    o3: crate::watched_stub_mcode::MOut| #[trigger] mkeeps_rel(mc1, k, ks, picks, mc2)
                    && #[trigger] crate::watched_stub_mcode::mruns(mc2, rest, chs.subrange(n + ne2,
                    chs.len() as int), mws.subrange(n + ne2, mws.len() as int), o3) ==> o3 is Fail,
            },
        } by {
        crate::watched_stub_mcode::lemma_mruns_corr(mc0, kc0, c0, ev, pre, chp, mws.subrange(0, n), o1);
        if let crate::watched_stub::SOut::Ok(c1) = crate::watched_stub::run(c0, pre, chp_m) {
            let mc1 = o1->Ok_0;
            let kc1 = crate::watched_stub_kcode::krun(kc0, pre, chp)->Ok_0;
            if !crate::watched_stub::args_known(k, c1) {
                let i = choose|i: int| 0 <= i < k.cv.len() && !(#[trigger] k.entry[i] is Out
                    || crate::watched_stub::get(c1.env, k.cv[i]) is Tag);
                assert(crate::watched_stub_kcode::kvar_at(kc1, c1, ev, k.cv[i]));
                crate::watched_stub_kcode::lemma_kvar_ptr(kc1.s, crate::watched_stub_kcode::ktag(kc1,
                    k.cv[i]), crate::watched_stub::get(c1.env, k.cv[i]), ev.contains(k.cv[i]));
                assert(crate::watched_stub_mcode::mtag(mc1, k.cv[i]) == crate::watched_stub_kcode::ktag(
                    kc1, k.cv[i]));
                assert(!crate::watched_stub_mcode::margs_known(k, mc1));
            } else {
                let mcs = crate::watched_stub_mcode::MCfg { stubbed: true, ..mc1 };
                let kcs = crate::watched_stub_kcode::KCfg { stubbed: true, ..kc1 };
                assert(crate::watched_stub_mcode::mcorr(mcs, kcs));
                assert forall|v: nat| #[trigger] crate::watched_stub_kcode::kvar_at(kcs, c1, ev, v) by {
                    assert(crate::watched_stub_kcode::kvar_at(kc1, c1, ev, v));
                    assert(crate::watched_stub_kcode::ktag(kcs, v) == crate::watched_stub_kcode::ktag(kc1,
                        v));
                }
                assert(crate::watched_stub_kcode::kcorr(kcs, c1, ev));
                assert forall|o2: crate::watched_stub_mcode::MOut| #[trigger] crate::watched_stub_mcode::mruns(
                    mcs, eaf, chs.subrange(n, n + ne2), mws.subrange(n, n + ne2), o2) implies match o2 {
                    crate::watched_stub_mcode::MOut::Fail => true,
                    crate::watched_stub_mcode::MOut::Stop => false,
                    crate::watched_stub_mcode::MOut::Ok(mc1b) => forall|mc2: crate::watched_stub_mcode::MCfg,
                        o3: crate::watched_stub_mcode::MOut| #[trigger] mkeeps_rel(mc1b, k, ks, picks, mc2)
                        && #[trigger] crate::watched_stub_mcode::mruns(mc2, rest, chs.subrange(n + ne2,
                        chs.len() as int), mws.subrange(n + ne2, mws.len() as int), o3) ==> o3 is Fail,
                } by {
                    lemma_mstub_after_k(k, ks, ev, cont, mcs, kcs, c1, che_m, chk_m, chr_m,
                        mws.subrange(n, n + ne2), mws.subrange(n + ne2, mws.len() as int), o2);
                }
            }
        }
    }
}

/// **Stub soundness with keeps, for the mask code Kani runs** (`theorem_stub_sound_k` for the code). If some
/// run of the mask code of a program with `f`'s body fails a check (with any hints), there are
/// choices and picks with which every run of the mask code of the program with `f`'s footprint stub
/// and its keeps (`watched_fp_keep_new`) fails a check, the stub's gate being the check of the
/// arguments' tags (`margs_known`). The hypotheses: those of `theorem_stub_sound_mcode`, the
/// proof's with the keeps' checks (`proof_ok_k`), kept variables that are no protector variables.
#[verifier::spinoff_prover]
pub proof fn theorem_stub_sound_mcode_k(k: crate::watched_stub::Call,
    body: Seq<crate::watched_stub::Stmt>, ks: Seq<crate::watched_stub_kkeep::KcItem>, fresh: bool,
    pv: ISet<nat>, ev: ISet<nat>, pre: Seq<crate::watched_stub::Stmt>,
    cont: Seq<crate::watched_stub::Stmt>, s0: WatchedState, obj: usize, off: usize, ne: u8,
    chs: Seq<u8>, mws: Seq<bool>, st0: bool)
    requires
        crate::watched_stub::call_wf(k, body, pv),
        crate::watched_stub_keep::keeps_wf(k, crate::watched_stub_kkeep::kc_models(ks)),
        crate::watched_stub_keep::proof_ok_k(k, body, crate::watched_stub_kkeep::kc_models(ks), fresh),
        crate::watched_stub::prot_closed(body),
        crate::watched_stub::stmts_ok(cont, pv),
        crate::watched_stub_kkeep::kcs_ok(k, ks, ev),
        crate::watched_stub_kcode::kst_oks(pre, ev),
        st0 || crate::watched_stub_kcode::noexp(pre),
        crate::watched_stub_kcode::kst_oks(crate::watched_stub::seg_e(k), ev),
        crate::watched_stub_kcode::kst_oks(body, ev),
        crate::watched_stub_kcode::kst_oks(crate::watched_stub::seg_p(k), ev),
        crate::watched_stub_kcode::kst_oks(cont, ev),
        fresh ==> forall|i: int| 0 <= i < pre.len() ==> !(#[trigger] pre[i] is Retag),
        minit(s0, obj, off, ne),
        chs.len() == pre.len() + crate::watched_stub_keep::call_body_k(k, body,
            crate::watched_stub_kkeep::kc_models(ks)).len() + cont.len(),
        mws.len() == chs.len(),
        crate::watched_stub_mcode::mruns(crate::watched_stub_mcode::mcfgs(s0, st0), pre + (
            crate::watched_stub_keep::call_body_k(k, body, crate::watched_stub_kkeep::kc_models(ks))
            + cont), chs, mws, crate::watched_stub_mcode::MOut::Fail),
    ensures
        exists|chs2: Seq<u8>, picks: Seq<u8>| #[trigger] mstub_fails_k(s0, st0, k, ks, pre, cont, chs2,
            picks),
{
    let ms = crate::watched_stub_kkeep::kc_models(ks);
    let n = pre.len() as int;
    let c0 = crate::watched_stub::init_cfg();
    let kc0 = crate::watched_stub_kcode::kcfgs(mview(s0), st0);
    crate::watched_stub_mcode::lemma_mstart(s0, obj, off, ne, ev, st0);
    let sb = pre + (crate::watched_stub_keep::call_body_k(k, body, ms) + cont);
    crate::watched_stub_kkeep::lemma_kst_oks_progs_k(k, body, ks, ev, pre, cont);
    crate::watched_stub_mcode::lemma_mruns_corr(crate::watched_stub_mcode::mcfgs(s0, st0), kc0, c0, ev,
        sb, chs, mws, crate::watched_stub_mcode::MOut::Fail);
    let stub_len = pre.len() + crate::watched_stub_keep::call_stub_k(k, ms).len() + cont.len();
    if exists|chp: Seq<crate::watched_stub::Ch>| chp.len() == pre.len() && #[trigger]
        crate::watched_stub::run(c0, pre, chp) is Ok && !crate::watched_stub::args_known(k,
        crate::watched_stub::run(c0, pre, chp)->Ok_0) {
        // The gate fails in that run.
        let chp = choose|chp: Seq<crate::watched_stub::Ch>| chp.len() == pre.len() && #[trigger]
            crate::watched_stub::run(c0, pre, chp) is Ok && !crate::watched_stub::args_known(k,
            crate::watched_stub::run(c0, pre, chp)->Ok_0);
        let chs2m = chp + Seq::new((stub_len - pre.len()) as nat, |i: int| crate::watched_stub::Ch::No);
        assert(chs2m.subrange(0, n) =~= chp);
        lemma_mstub_fails_k(s0, obj, off, ne, k, ks, ev, pre, cont, st0, chs2m);
        assert(mstub_fails_k(s0, st0, k, ks, pre, cont, kchs_of(k, ks, pre, chs2m), picks_of(k, ks,
            pre, chs2m)));
    } else {
        // The model's hypothesis at the call holds in every instance.
        assert(crate::watched_stub_keep::call_ok_all(k, fresh, pre)) by {
            assert forall|chp: Seq<crate::watched_stub::Ch>| chp.len() == pre.len() && #[trigger]
                crate::watched_stub::run(crate::watched_stub::init_cfg(), pre, chp) is Ok implies ({
                let c = crate::watched_stub::run(crate::watched_stub::init_cfg(), pre, chp)->Ok_0;
                crate::watched_stub::args_known(k, c) && (fresh ==> (c.m.w is None && c.m.t is None))
            }) by {
                if fresh {
                    assert forall|i: int| 0 <= i < pre.len() implies !(#[trigger] pre[i] is Retag) && !(
                        pre[i] is Keep) by {
                        assert(crate::watched_stub_kcode::kst_ok(pre[i], ev));
                    }
                    crate::watched_stub_kcode::lemma_run_noretag(c0, pre, chp);
                }
            }
        }
        crate::watched_stub::lemma_prot_closed(body);
        crate::watched_stub_keep::theorem_stub_sound_k(k, body, ms, fresh, pv, pre, cont,
            crate::watched_stub_kcode::mchs(chs));
        let chs2m = choose|chs2: Seq<crate::watched_stub::Ch>| chs2.len() == stub_len
            && crate::watched_stub::kani_fails(#[trigger] crate::watched_stub::run(
            crate::watched_stub::init_cfg(), pre + (crate::watched_stub_keep::call_stub_k(k, ms)
            + cont), chs2));
        lemma_mstub_fails_k(s0, obj, off, ne, k, ks, ev, pre, cont, st0, chs2m);
        assert(mstub_fails_k(s0, st0, k, ks, pre, cont, kchs_of(k, ks, pre, chs2m), picks_of(k, ks,
            pre, chs2m)));
    }
}

// ---------------------------------------------------------------------------------------------
// The proof's side of the keep: the end check is `keep_ok`'s
// ---------------------------------------------------------------------------------------------

/// `watched_fp_keep_verdict`.
pub open spec fn fverdict_fn(s: WatchedState, m1: u8, tag: u8, src: u8, cell: bool, node: u8) -> (
    bool, bool, bool) {
    let below = crate::watched_kspec::kbelow(tag);
    let same = (below ^ crate::watched_kspec::kbelow(src)) & m1 == 0;
    let w_body = (s.chosen & 1 != 0) && (m1 & 1 == 0) && (below & 1 != 0);
    let case_c = !w_body || fdom_fn(flower_fn(s, node), s, 1u8);
    (same && case_c, w_body && cell, w_body)
}

pub proof fn lemma_xor_bit(a: u8, b: u8, m: u8)
    requires (a ^ b) & m == 0u8,
    ensures
        m & 1u8 != 0u8 ==> ((a & 1u8 != 0u8) == (b & 1u8 != 0u8)),
        m & 2u8 != 0u8 ==> ((a & 2u8 != 0u8) == (b & 2u8 != 0u8)),
{
    assert(m & 1u8 != 0u8 ==> ((a & 1u8 != 0u8) == (b & 1u8 != 0u8))) by (bit_vector)
        requires (a ^ b) & m == 0u8;
    assert(m & 2u8 != 0u8 ==> ((a & 2u8 != 0u8) == (b & 2u8 != 0u8))) by (bit_vector)
        requires (a ^ b) & m == 0u8;
}

/// **The keep's end check is `keep_ok`'s, on the view.** Where `watched_fp_keep_verdict` passes and
/// the keep is no `Cell` below a `W` the body filled (else undecided): the kept pointer has its
/// source's bit on every slot filled at the snapshot (`m1`, the snapshot's state); where the body
/// filled `W` and the kept pointer is below it, the declared node is at or below `W`'s (the stub's
/// keep fills `W` with that node); a `Cell` is below no `W` the body filled; and the verdict's last
/// part says whether the kept pointer is below such a `W`.
pub proof fn lemma_keep_check_code(m1: WatchedState, s: WatchedState, tag: u8, src: u8, cell: bool,
    node: u8)
    requires
        fverdict_fn(s, m1.chosen, tag, src, cell, node).0,
        !fverdict_fn(s, m1.chosen, tag, src, cell, node).1,
        s.chosen & 1 != 0 ==> mok(s, 1u8),
    ensures ({
        let a = sview(m1);
        let b = sview(s);
        let kw = crate::watched_kspec::kbelow(tag) & 1u8 != 0u8;
        let kt = crate::watched_kspec::kbelow(tag) & 2u8 != 0u8;
        let sw = crate::watched_kspec::kbelow(src) & 1u8 != 0u8;
        let st = crate::watched_kspec::kbelow(src) & 2u8 != 0u8;
        &&& a.w is Some ==> kw == sw
        &&& a.t is Some ==> kt == st
        &&& (!cell && a.w is None && b.w is Some && kw) ==> dom(crate::watched_stub_kkeep::decl_node(
            node), b.w->Some_0)
        &&& (cell && a.w is None && b.w is Some) ==> !kw
        &&& fverdict_fn(s, m1.chosen, tag, src, cell, node).2 == (a.w is None && b.w is Some && kw)
    }),
{
    let below = crate::watched_kspec::kbelow(tag);
    let bs = crate::watched_kspec::kbelow(src);
    lemma_xor_bit(below, bs, m1.chosen);
    let a = sview(m1);
    let b = sview(s);
    if !cell && a.w is None && b.w is Some && below & 1u8 != 0u8 {
        let f = flower_fn(s, node);
        assert(fdom_fn(f, s, 1u8));
        lemma_mlower_w(s, node, 0u8, 0u8);
        assert(mslot(f, 1u8, 0u8, 0u8).chosen == mslot(s, 1u8, 0u8, 0u8).chosen);
        assert(slot_node(mslot(f, 1u8, 0u8, 0u8)) == crate::watched_stub_kkeep::decl_node(node));
        assert(slot_ok(mslot(f, 1u8, 0u8, 0u8)));
        assert(is_bit(1u8));
        assert(1u8 & 1u8 != 0u8) by (bit_vector);
        lemma_fdom_slot(f, s, 1u8, 1u8);
    }
}

} // verus!
