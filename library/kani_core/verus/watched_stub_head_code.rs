// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! The footprint part of a loop head against the model's head (`head_ok`, `watched_stub_rec.rs`):
//! from the state where the loop starts, `watched_fp_loop_w`, `watched_fp_loop_fill` and
//! `watched_fp_loop_tag` produce every choice of `W` and every carried pointer that the model's
//! head allows, for inputs that the functions accept. The plain head's `watched_loop_head`
//! produces the slots filled where the loop starts (`watched_kloop.rs`).
//!
//! - `lemma_loop_w_complete`: `W`, free at the start, stays free or is filled, with `T` above it
//!   or not where `T` is filled; `W` filled at the start is never filled again.
//! - `lemma_loop_fill_complete`: the filled `W` is any unprotected node (`sn_ok`), and the other
//!   slots are unchanged.
//! - `lemma_loop_tag_complete`: each carried pointer is any pointer the head's monitor admits
//!   (`ptr_ok`): plain, or `W`'s or `T`'s own reference.
//! - `lemma_fp_head_complete`: the three together, for the monitor and pointers of a state
//!   `head_ok` allows.
//!
//! One premise on the start state: the ancestors of `W` and of `T` are closed under ancestors
//! (`mclosed`). The `k`-slot invariant (`ksinv`) does not state it; the invariant of
//! `watched_stub_anc.rs` does (`lemma_mclosed_of`), and the stub's havoc, the head's plain part,
//! its fill and its tags keep that invariant (`lemma_havoc_kclosed`, `lemma_mhead_kclosed`,
//! `lemma_fill_kclosed`, `lemma_loop_tag_kclosed`).
//!
//! Needs `--cfg watched_annot` and `--cfg fp_annot`.

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::Perm;
use crate::{WNode, wn_ok};
use crate::watched_impl::{WatchedSlot, slot_empty_fn};
use crate::watched_compose::{slot_node, slot_ok, slot_inv};
use crate::watched_kspec::{m6, kbelow, kchosen, kslot_of};
use crate::watched_kcompose::{ksinv, kanc_ok, kdist, ktag_inv, kis_w, kis_t};
use crate::watched_impl_m::*;
use crate::watched_stub::{SMon, SPtr, Own, sn_ok, ptr_ok};
use crate::watched_stub_kcode::kptr;
use crate::watched_stub_code::*;
use crate::watched_stub_anc::{kclosed_below, kanc_closed, ktag_closed, kstruct_ok};

verus! {

// =============================================================================================
// The start state
// =============================================================================================

/// The ancestors of `W` and of `T` are closed under ancestors (the code's own test).
pub open spec fn mclosed(e: WatchedState) -> bool {
    &&& e.chosen & 1 != 0 ==> fclosed_w_fn(e, e.anc_w, e.anc_w)
    &&& e.chosen & 2 != 0 ==> fclosed_w_fn(e, e.anc_t, e.anc_w)
}

/// What the lemmas use of the start state's invariants, on the masks.
pub proof fn lemma_entry_masks(e: WatchedState)
    requires
        minv(e),
        ksinv(mview(e)),
    ensures
        e.tree_count == 0,
        e.chosen < 64,
        e.chosen & 1 != 0 ==> (e.anc_w & 1 != 0 && e.anc_w & !e.chosen == 0),
        e.chosen & 2 != 0 ==> (e.anc_t & 2 != 0 && e.anc_t & !e.chosen == 0),
        e.anc_t & 1 != 0 ==> e.chosen & 1 != 0,
        e.anc_w & 2 != 0 ==> e.chosen & 2 != 0,
        !(e.anc_w & 2 != 0 && e.anc_t & 1 != 0),
        (e.chosen & 1 != 0 && e.chosen & 2 != 0) ==> e.anc_w != e.anc_t,
        e.chosen & 1 == 0 ==> e.anc_w == 0,
        e.chosen & 2 == 0 ==> e.anc_t == 0,
{
    lemma_mview_masks(e);
    let s = mview(e);
    assert(s.w.anc == e.anc_w && s.t.anc == e.anc_t);
    assert(s.w.chosen == (e.chosen & 1 != 0) && s.t.chosen == (e.chosen & 2 != 0));
    assert(kanc_ok(s.w, 1u8, kchosen(s)) && kanc_ok(s.t, 2u8, kchosen(s)));
    assert(slot_inv(s.w, 1u8) && slot_inv(s.t, 2u8));
    if !s.w.chosen {
        assert(s.w == slot_empty_fn());
    }
    if !s.t.chosen {
        assert(s.t == slot_empty_fn());
    }
}

/// The empty set and unions are closed.
proof fn lemma_closed_zero(e: WatchedState, aw: u8)
    ensures fclosed_w_fn(e, 0u8, aw),
{
    assert(0u8 & 1 == 0 && 0u8 & 2 == 0 && 0u8 & 4 == 0 && 0u8 & 8 == 0 && 0u8 & 16 == 0
        && 0u8 & 32 == 0) by (bit_vector);
}

proof fn lemma_union_bit(a: u8, b: u8, x: u8, k: u8)
    ensures
        ((a & k == 0) || (x & !a == 0)) && ((b & k == 0) || (x & !b == 0)) ==> ((a | b) & k == 0)
            || (x & !(a | b) == 0),
{
    assert(((a & k == 0) || (x & !a == 0)) && ((b & k == 0) || (x & !b == 0)) ==> ((a | b) & k
        == 0) || (x & !(a | b) == 0)) by (bit_vector);
}

proof fn lemma_closed_union(e: WatchedState, a: u8, b: u8, aw: u8)
    requires
        fclosed_w_fn(e, a, aw),
        fclosed_w_fn(e, b, aw),
    ensures
        fclosed_w_fn(e, a | b, aw),
{
    lemma_union_bit(a, b, aw, 1u8);
    lemma_union_bit(a, b, e.anc_t, 2u8);
    lemma_union_bit(a, b, e.anc_e1, 4u8);
    lemma_union_bit(a, b, e.anc_e2, 8u8);
    lemma_union_bit(a, b, e.anc_e3, 16u8);
    lemma_union_bit(a, b, e.anc_e4, 32u8);
}

/// A closed set stays closed with another `W`, where `W` is not in it.
proof fn lemma_closed_other_w(e: WatchedState, a: u8, aw: u8, aw2: u8)
    requires
        fclosed_w_fn(e, a, aw),
        a & 1 == 0,
    ensures
        fclosed_w_fn(e, a, aw2),
{
}

proof fn lemma_add_w_bit(a: u8, x: u8, k: u8)
    requires
        k == 2u8 || k == 4u8 || k == 8u8 || k == 16u8 || k == 32u8,
    ensures
        ((a & k == 0) || (x & !a == 0)) ==> (((1u8 | a) & k == 0) || (x & !(1u8 | a) == 0)),
{
    assert(((a & k == 0) || (x & !a == 0)) ==> (((1u8 | a) & k == 0) || (x & !(1u8 | a) == 0)))
        by (bit_vector)
        requires k == 2u8 || k == 4u8 || k == 8u8 || k == 16u8 || k == 32u8;
}

/// A closed set without `W`, with `W` added (as `W`'s ancestors), is closed.
proof fn lemma_closed_add_w(e: WatchedState, a: u8, aw: u8)
    requires
        fclosed_w_fn(e, a, aw),
        a & 1 == 0,
    ensures
        fclosed_w_fn(e, 1u8 | a, 1u8 | a),
{
    lemma_add_w_bit(a, e.anc_t, 2u8);
    lemma_add_w_bit(a, e.anc_e1, 4u8);
    lemma_add_w_bit(a, e.anc_e2, 8u8);
    lemma_add_w_bit(a, e.anc_e3, 16u8);
    lemma_add_w_bit(a, e.anc_e4, 32u8);
    assert((1u8 | a) & !(1u8 | a) == 0) by (bit_vector);
}

// =============================================================================================
// `watched_fp_loop_w`
// =============================================================================================

/// The choice that puts `T` above a filled `W`: `T`'s ancestors.
pub open spec fn loop_w_raw(e: WatchedState, tw: bool) -> u8 {
    if tw && e.chosen & 2 != 0 { e.anc_t } else { 0u8 }
}

/// **`watched_fp_loop_w` makes every choice of the model's head.** From a start state whose `W`
/// is free, `fill` and `tw` (`T` above the filled `W`, where `T` is filled) are its output for
/// the input `loop_w_raw(e, tw)`, which it accepts; from one whose `W` is filled it never fills
/// `W`, and accepts.
pub proof fn lemma_loop_w_complete(e: WatchedState, fill: bool, tw: bool)
    requires
        minv(e),
        ksinv(mview(e)),
        mclosed(e),
    ensures
        ({
            let r = floop_w_fn(e, fill, loop_w_raw(e, tw));
            &&& r.2
            &&& r.0 == (fill && e.chosen & 1 == 0)
            &&& r.0 ==> r.1 == (1u8 | loop_w_raw(e, tw))
            &&& !r.0 ==> r.1 == 0
        }),
{
    lemma_entry_masks(e);
    let raw = loop_w_raw(e, tw);
    let c = e.chosen;
    assert(fmain_slots_fn(e) == c);
    if fill && c & 1 == 0 {
        if tw && c & 2 != 0 {
            let at = e.anc_t;
            assert(at & 1 == 0);
            assert(at & c & !1u8 == at) by (bit_vector)
                requires at & !c == 0, at & 1 == 0;
            assert((at | 1u8) == (1u8 | at)) by (bit_vector);
            assert(fclosed_w_fn(e, at, e.anc_w));
        } else {
            assert(0u8 & c & !1u8 == 0 && (0u8 | 1u8) == (1u8 | 0u8)) by (bit_vector);
            lemma_closed_zero(e, e.anc_w);
        }
    }
}

// =============================================================================================
// `watched_fp_loop_fill`
// =============================================================================================

pub open spec fn b01(b: bool) -> u8 {
    if b { 1u8 } else { 0u8 }
}

/// A node as `watched_fp_loop_fill`'s bits.
pub open spec fn fill_in(n: WNode) -> (u8, u8, u8, u8, u8) {
    (b01(ev(n)), b01(ea(n)), b01(ef(n)), b01(ei(n)), b01(n.initialized))
}

/// A mask after the fill: bit 0 replaced or set, the slots of the other bits kept.
proof fn lemma_fill_mask(m: u8, x: u8)
    requires
        x <= 1,
    ensures
        ((m & !1u8) | x) & 1 == x,
        ((m & !1u8) | x) & 2 == m & 2,
        ((m & !1u8) | x) & 4 == m & 4,
        ((m & !1u8) | x) & 8 == m & 8,
        ((m & !1u8) | x) & 16 == m & 16,
        ((m & !1u8) | x) & 32 == m & 32,
        (m | 1) & 1 == 1,
        (m | 1) & 2 == m & 2,
        (m | 1) & 4 == m & 4,
        (m | 1) & 8 == m & 8,
        (m | 1) & 16 == m & 16,
        (m | 1) & 32 == m & 32,
        (m & !1u8) & 1 == 0,
        (m & !1u8) & 2 == m & 2,
        (m & !1u8) & 4 == m & 4,
        (m & !1u8) & 8 == m & 8,
        (m & !1u8) & 16 == m & 16,
        (m & !1u8) & 32 == m & 32,
        x & 1 == x,
{
    assert(((m & !1u8) | x) & 1 == x && ((m & !1u8) | x) & 2 == m & 2 && ((m & !1u8) | x) & 4 == m
        & 4 && ((m & !1u8) | x) & 8 == m & 8 && ((m & !1u8) | x) & 16 == m & 16 && ((m & !1u8)
        | x) & 32 == m & 32) by (bit_vector)
        requires x <= 1;
    assert((m | 1) & 1 == 1 && (m | 1) & 2 == m & 2 && (m | 1) & 4 == m & 4 && (m | 1) & 8 == m
        & 8 && (m | 1) & 16 == m & 16 && (m | 1) & 32 == m & 32) by (bit_vector);
    assert((m & !1u8) & 1 == 0 && (m & !1u8) & 2 == m & 2 && (m & !1u8) & 4 == m & 4 && (m
        & !1u8) & 8 == m & 8 && (m & !1u8) & 16 == m & 16 && (m & !1u8) & 32 == m & 32)
        by (bit_vector);
    assert(x & 1 == x) by (bit_vector)
        requires x <= 1;
}

proof fn lemma_fill_ok_bits(v: u8, a: u8, f: u8, i: u8, n: u8)
    requires
        v <= 1, a <= 1, f <= 1, i <= 1, n <= 1,
        !(a == 1 && n == 0),
        !(i == 1 && f == 1 && a == 0),
        !(i == 1 && v == 0 && a == 0),
    ensures
        (a & !n) | (i & f & !a) | (i & !v & !a) == 0,
{
    assert((a & !n) | (i & f & !a) | (i & !v & !a) == 0) by (bit_vector)
        requires v <= 1, a <= 1, f <= 1, i <= 1, n <= 1, !(a == 1 && n == 0), !(i == 1 && f == 1
            && a == 0), !(i == 1 && v == 0 && a == 0);
}

/// **`watched_fp_loop_fill` gives `W` every node of the model's head.** For every unprotected
/// node `n` (`sn_ok`), the bits `fill_in(n)` are accepted, `W`'s view is `n` with the encoding's
/// invariants, its ancestors are `anc` and its tree the allocation's, and every other slot is as
/// it was.
pub proof fn lemma_loop_fill_complete(s: WatchedState, anc: u8, n: WNode)
    requires
        sn_ok(n),
        !n.protected,
    ensures
        ({
            let (v, a, f, i, ni) = fill_in(n);
            let s2 = ffill_fn(s, anc, v, a, f, i, ni);
            &&& ffill_ok(v, a, f, i, ni)
            &&& s2.chosen & 1 != 0
            &&& mnode(s2, 1) == n
            &&& mok(s2, 1)
            &&& s2.anc_w == anc && s2.tree_w == 0
            &&& s2.anc_t == s.anc_t && s2.tree_t == s.tree_t
            &&& s2.anc_e1 == s.anc_e1 && s2.anc_e2 == s.anc_e2 && s2.anc_e3 == s.anc_e3
                && s2.anc_e4 == s.anc_e4
            &&& s2.tree_count == s.tree_count
            &&& s2.chosen == s.chosen | 1
            &&& mslot(s2, 2, s2.anc_t, s2.tree_t) == mslot(s, 2, s.anc_t, s.tree_t)
            &&& mslot(s2, 4, s2.anc_e1, s2.tree_e1) == mslot(s, 4, s.anc_e1, s.tree_e1)
            &&& mslot(s2, 8, s2.anc_e2, s2.tree_e2) == mslot(s, 8, s.anc_e2, s.tree_e2)
            &&& mslot(s2, 16, s2.anc_e3, s2.tree_e3) == mslot(s, 16, s.anc_e3, s.tree_e3)
            &&& mslot(s2, 32, s2.anc_e4, s2.tree_e4) == mslot(s, 32, s.anc_e4, s.tree_e4)
        }),
{
    let (v, a, f, i, ni) = fill_in(n);
    let s2 = ffill_fn(s, anc, v, a, f, i, ni);
    assert(wn_ok(n) && !n.cell);
    assert(!n.strong);
    assert(!ec(n));
    lemma_fill_mask(s.valid, v);
    lemma_fill_mask(s.active, a);
    lemma_fill_mask(s.frozen, f);
    lemma_fill_mask(s.interior, i);
    lemma_fill_mask(s.initialized, ni);
    lemma_fill_mask(s.chosen, 0u8);
    lemma_fill_mask(s.conflicted, 0u8);
    lemma_fill_mask(s.protected, 0u8);
    lemma_fill_mask(s.strong, 0u8);
    lemma_fill_mask(s.exposed, 0u8);
    lemma_fill_mask(s.maybe_disabled, 0u8);
    lemma_fill_mask(s.since_write, 0u8);
    lemma_fill_mask(s.after_write, b01(s.any_write));
    let x = mslot(s2, 1, 0, 0);
    assert(x.valid == ev(n) && x.active == ea(n) && x.frozen == ef(n) && x.interior == ei(n));
    assert(x.conflicted == ec(n) && x.protected == n.protected && x.strong == n.strong);
    assert(x.initialized == n.initialized);
    lemma_enc_node(n, x);
    lemma_fill_ok_bits(v, a, f, i, ni);
    assert(ffill_ok(v, a, f, i, ni));
    let b = 2u8;
    assert(mslot(s2, 2, s2.anc_t, s2.tree_t) == mslot(s, 2, s.anc_t, s.tree_t));
    assert(mslot(s2, 4, s2.anc_e1, s2.tree_e1) == mslot(s, 4, s.anc_e1, s.tree_e1));
    assert(mslot(s2, 8, s2.anc_e2, s2.tree_e2) == mslot(s, 8, s.anc_e2, s.tree_e2));
    assert(mslot(s2, 16, s2.anc_e3, s2.tree_e3) == mslot(s, 16, s.anc_e3, s.tree_e3));
    assert(mslot(s2, 32, s2.anc_e4, s2.tree_e4) == mslot(s, 32, s.anc_e4, s.tree_e4));
}

/// **The fill keeps the code's state invariant**: the `k`-slot invariant of the state after
/// `watched_fp_loop_fill`, from the one before, where `W` was free and its ancestors are `anc`
/// (`W` itself, and slots that are filled).
pub proof fn lemma_fill_ksinv(s: WatchedState, anc: u8, n: WNode)
    requires
        minv(s),
        ksinv(mview(s)),
        s.chosen & 1 == 0,
        anc & 1 != 0,
        anc & !(s.chosen | 1) == 0,
        anc < 64,
        anc & 2 != 0 ==> s.chosen & 2 != 0,
        sn_ok(n),
        !n.protected,
    ensures
        ({
            let (v, a, f, i, ni) = fill_in(n);
            let s2 = ffill_fn(s, anc, v, a, f, i, ni);
            &&& minv(s2)
            &&& ksinv(mview(s2))
        }),
{
    let (v, a, f, i, ni) = fill_in(n);
    let s2 = ffill_fn(s, anc, v, a, f, i, ni);
    lemma_loop_fill_complete(s, anc, n);
    lemma_entry_masks(s);
    lemma_mview_masks(s);
    let c = s.chosen;
    let c2 = s2.chosen;
    let md = s.maybe_disabled;
    assert(c2 == c | 1);
    assert(c2 < 64 && md & !1u8 < 64) by (bit_vector)
        requires c2 == c | 1, c < 64, md < 64;
    assert(minv(s2));
    lemma_mview_masks(s2);
    let k = mview(s);
    let k2 = mview(s2);
    assert(kchosen(k2) == c2 && kchosen(k) == c);
    // The other slots are as they were.
    assert(k2.t == k.t && k2.e1 == k.e1 && k2.e2 == k.e2 && k2.e3 == k.e3 && k2.e4 == k.e4);
    assert(k2.cell == k.cell && k2.cexposed == k.cexposed && k2.tree_count == k.tree_count);
    assert(k2.exposed_values == k.exposed_values && k2.lost == k.lost);
    // `W`'s slot: the node's encoding, with its ancestors and the allocation's tree.
    assert(k2.w.chosen && k2.w.anc == anc && k2.w.tree == 0);
    let x = mslot(s2, 1, 0, 0);
    assert(slot_ok(x));
    assert(k2.w.valid == x.valid && k2.w.active == x.active && k2.w.frozen == x.frozen
        && k2.w.conflicted == x.conflicted && k2.w.interior == x.interior && k2.w.protected
        == x.protected && k2.w.strong == x.strong && k2.w.initialized == x.initialized);
    assert(slot_node(k2.w) == slot_node(x));
    assert(slot_ok(k2.w));
    assert(slot_inv(k2.w, 1u8));
    // The ancestors: `W`'s are filled slots; no other slot has `W` among its ancestors, so none has
    // `W`'s.
    let cx = k.cexposed;
    assert(cx & !c == 0);
    assert(cx & !c2 == 0) by (bit_vector)
        requires cx & !c == 0, c2 == c | 1;
    assert(kanc_ok(k2.w, 1u8, c2));
    let at = k.t.anc;
    let a1 = k.e1.anc;
    let a2 = k.e2.anc;
    let a3 = k.e3.anc;
    let a4 = k.e4.anc;
    assert(kanc_ok(k.t, 2u8, c) && kanc_ok(k.e1, 4u8, c) && kanc_ok(k.e2, 8u8, c)
        && kanc_ok(k.e3, 16u8, c) && kanc_ok(k.e4, 32u8, c));
    assert(forall|y: u8| y & !c == 0 ==> #[trigger] (y & !c2) == 0 && y & 1 == 0) by {
        assert forall|y: u8| y & !c == 0 implies #[trigger] (y & !c2) == 0 && y & 1 == 0 by {
            assert(y & !c2 == 0 && y & 1 == 0) by (bit_vector)
                requires y & !c == 0, c2 == c | 1, c & 1 == 0;
        }
    }
    assert(kanc_ok(k2.t, 2u8, c2) && kanc_ok(k2.e1, 4u8, c2) && kanc_ok(k2.e2, 8u8, c2)
        && kanc_ok(k2.e3, 16u8, c2) && kanc_ok(k2.e4, 32u8, c2));
    assert(kdist(k2.w, k2.t) && kdist(k2.w, k2.e1) && kdist(k2.w, k2.e2) && kdist(k2.w, k2.e3)
        && kdist(k2.w, k2.e4));
    assert(at & 1 == 0);
    assert(ksinv(k2));
}

// =============================================================================================
// `watched_fp_loop_tag`
// =============================================================================================

/// The head's state after its footprint part, as the tags see it: the start's slots, with `W`
/// filled with ancestors `anc` where `fill`.
pub open spec fn head_shape(e: WatchedState, s2: WatchedState, fill: bool, anc: u8) -> bool {
    &&& s2.chosen == e.chosen | b01(fill)
    &&& s2.anc_w == (if fill { anc } else { e.anc_w })
    &&& s2.anc_t == e.anc_t
    &&& minv(s2)
}

/// `W`'s ancestors after the head.
pub open spec fn head_anc_w(e: WatchedState, fill: bool, anc: u8) -> u8 {
    if fill { anc } else { e.anc_w }
}

/// The slots above a pointer with `W`'s bit `w` and `T`'s bit `t`: the ancestors of each.
pub open spec fn tag_below(e: WatchedState, fill: bool, anc: u8, w: bool, t: bool) -> u8 {
    (if w { head_anc_w(e, fill, anc) } else { 0u8 }) | (if t { e.anc_t } else { 0u8 })
}

/// The input of `watched_fp_loop_tag` for the pointer `p`: a plain tag, or `W`'s or `T`'s own
/// reference.
pub open spec fn tag_raw(e: WatchedState, fill: bool, anc: u8, p: SPtr) -> u8 {
    match p {
        SPtr::Tag { w, t, own } => match own {
            Own::No => tag_below(e, fill, anc, w, t),
            Own::W => 0x40u8 | head_anc_w(e, fill, anc),
            Own::T => 0x40u8 | e.anc_t,
        },
        SPtr::Unknown => 0xC0u8,
    }
}

/// What the tag lemmas use of the start, of `anc` (`lemma_loop_w_complete`'s), and of the head's
/// state.
pub open spec fn tag_pre(e: WatchedState, s2: WatchedState, fill: bool, anc: u8) -> bool {
    &&& minv(e)
    &&& ksinv(mview(e))
    &&& mclosed(e)
    &&& fill ==> (e.chosen & 1 == 0 && (anc == 1u8 || (e.chosen & 2 != 0 && anc == (1u8
        | e.anc_t))))
    &&& head_shape(e, s2, fill, anc)
}

/// `W`'s ancestors after the head: `W`, among the slots, closed.
proof fn lemma_anc_w(e: WatchedState, s2: WatchedState, fill: bool, anc: u8)
    requires
        tag_pre(e, s2, fill, anc),
        s2.chosen & 1 != 0,
    ensures
        ({
            let aw = head_anc_w(e, fill, anc);
            &&& aw & 1 != 0
            &&& aw & !s2.chosen == 0
            &&& aw < 64
            &&& fclosed_w_fn(e, aw, aw)
            &&& (aw & 2 != 0) ==> s2.chosen & 2 != 0
        }),
{
    lemma_entry_masks(e);
    let aw = head_anc_w(e, fill, anc);
    let c = e.chosen;
    let c2 = s2.chosen;
    let at = e.anc_t;
    if fill {
        assert(c & 1 == 0);
        assert(c2 == c | 1);
        if anc == 1u8 {
            assert(1u8 & 1 != 0 && 1u8 & !c2 == 0 && 1u8 < 64 && 1u8 & 2 == 0) by (bit_vector)
                requires c2 == c | 1;
            assert(1u8 & 4 == 0 && 1u8 & 8 == 0 && 1u8 & 16 == 0 && 1u8 & 32 == 0 && 1u8 & !1u8 == 0)
                by (bit_vector);
            assert(fclosed_w_fn(e, 1u8, 1u8));
        } else {
            assert(c & 2 != 0);
            assert(at & !c == 0 && at & 2 != 0 && at & 1 == 0);
            assert(c < 64);
            assert((1u8 | at) & 1 != 0 && (1u8 | at) & !c2 == 0 && (1u8 | at) < 64) by (bit_vector)
                requires c2 == c | 1, at & !c == 0, c < 64;
            assert((1u8 | at) & 2 != 0 ==> c2 & 2 != 0) by (bit_vector)
                requires c2 == c | 1, c & 2 != 0;
            // `T`'s ancestors are closed; with `W` added, `W`'s are.
            assert(fclosed_w_fn(e, at, e.anc_w));
            lemma_closed_add_w(e, at, e.anc_w);
            let a1 = 1u8 | at;
            assert(fclosed_w_fn(e, a1, a1));
        }
    } else {
        assert(c2 == c | b01(false));
        assert(c2 == c) by (bit_vector)
            requires c2 == c | 0u8;
        assert(c & 1 != 0);
        assert(fclosed_w_fn(e, e.anc_w, e.anc_w));
        let aw0 = e.anc_w;
        assert(aw0 & !c == 0);
        assert(aw0 < 64) by (bit_vector)
            requires aw0 & !c == 0, c < 64;
    }
}


/// `T`'s ancestors after the head: `T`, among the slots, closed with the head's `W`.
proof fn lemma_anc_t(e: WatchedState, s2: WatchedState, fill: bool, anc: u8)
    requires
        tag_pre(e, s2, fill, anc),
        e.chosen & 2 != 0,
    ensures
        e.anc_t & 2 != 0,
        e.anc_t & !s2.chosen == 0,
        e.anc_t < 64,
        fclosed_w_fn(e, e.anc_t, head_anc_w(e, fill, anc)),
        e.anc_t & 1 != 0 ==> (e.chosen & 1 != 0 && !fill),
{
    lemma_entry_masks(e);
    let c = e.chosen;
    let c2 = s2.chosen;
    let at = e.anc_t;
    let f1 = b01(fill);
    assert(f1 <= 1);
    assert(at & !c2 == 0 && at < 64) by (bit_vector)
        requires c2 == c | f1, at & !c == 0, c < 64;
    assert(fclosed_w_fn(e, at, e.anc_w));
    if fill {
        assert(at & 1 == 0);
        lemma_closed_other_w(e, at, e.anc_w, anc);
    }
}

proof fn lemma_or_bits(x: u8, y: u8)
    ensures
        ((x | y) & 1 != 0) == (x & 1 != 0 || y & 1 != 0),
        ((x | y) & 2 != 0) == (x & 2 != 0 || y & 2 != 0),
        (0u8 & 1 == 0) && (0u8 & 2 == 0),
        x | 0u8 == x && 0u8 | y == y,
{
    assert(((x | y) & 1 != 0) == (x & 1 != 0 || y & 1 != 0) && ((x | y) & 2 != 0) == (x & 2 != 0
        || y & 2 != 0) && (0u8 & 1 == 0) && (0u8 & 2 == 0) && x | 0u8 == x && 0u8 | y == y)
        by (bit_vector);
}

proof fn lemma_chosen3(c: u8)
    ensures (c & 3 == 3) == (c & 1 != 0 && c & 2 != 0),
{
    assert((c & 3 == 3) == (c & 1 != 0 && c & 2 != 0)) by (bit_vector);
}

/// A tag below 64 is itself as `kbelow`, and its kind is plain.
proof fn lemma_plain_tag(b: u8)
    requires b < 64,
    ensures
        kbelow(b) == b,
        b >> 6 == 0,
        b <= 0xCDu8,
{
    assert(b & 63 == b && b >> 6 == 0) by (bit_vector)
        requires b < 64;
}

/// An own tag over `b`, below 64.
proof fn lemma_own_tag(b: u8)
    requires b < 64,
    ensures
        kbelow(0x40u8 | b) == b,
        (0x40u8 | b) >> 6 == 1,
        (0x40u8 | b) & 63 == b,
        0x40u8 <= (0x40u8 | b) && (0x40u8 | b) < 0x80u8,
        (0x40u8 | b) <= 0xCDu8,
        (0x40u8 | b) != 0x80u8,
{
    assert((0x40u8 | b) & 63 == b && (0x40u8 | b) >> 6 == 1 && 0x40u8 <= (0x40u8 | b) && (0x40u8 | b)
        < 0x80u8 && (0x40u8 | b) < 0xC0u8) by (bit_vector)
        requires b < 64;
}

/// `raw & 63 & slots` is `raw` for a set of slots.
proof fn lemma_in_slots(raw: u8, slots: u8)
    requires raw & !slots == 0, raw < 64,
    ensures raw & WATCHED_ALL_SLOTS & slots == raw,
{
    assert(raw & 63u8 & slots == raw) by (bit_vector)
        requires raw & !slots == 0, raw < 64;
}

proof fn lemma_own_in_slots(b: u8, slots: u8)
    requires b & !slots == 0, b < 64,
    ensures (0x40u8 | b) & WATCHED_ALL_SLOTS & slots == b,
{
    assert((0x40u8 | b) & 63u8 & slots == b) by (bit_vector)
        requires b & !slots == 0, b < 64;
}

proof fn lemma_union_in(x: u8, y: u8, c: u8)
    requires x & !c == 0, y & !c == 0, x < 64, y < 64,
    ensures (x | y) & !c == 0, (x | y) < 64,
{
    assert((x | y) & !c == 0 && (x | y) < 64) by (bit_vector)
        requires x & !c == 0, y & !c == 0, x < 64, y < 64;
}

/// The slots `watched_fp_loop_tag` takes are the head's.
proof fn lemma_tag_slots(e: WatchedState, s2: WatchedState, fill: bool, anc: u8)
    requires tag_pre(e, s2, fill, anc),
    ensures
        fmain_slots_fn(e) | (if fill { 1u8 } else { 0u8 }) == s2.chosen,
        kchosen(mview(s2)) == s2.chosen,
        mview(s2).w.anc == s2.anc_w && mview(s2).t.anc == s2.anc_t,
        mview(s2).w.chosen == (s2.chosen & 1 != 0) && mview(s2).t.chosen == (s2.chosen & 2 != 0),
        (s2.chosen & 1 != 0) == (e.chosen & 1 != 0 || fill),
        (s2.chosen & 2 != 0) == (e.chosen & 2 != 0),
{
    lemma_entry_masks(e);
    lemma_mview_masks(s2);
    let c = e.chosen;
    let f1 = b01(fill);
    assert(f1 <= 1);
    assert(((c | f1) & 1 != 0) == (c & 1 != 0 || f1 == 1) && ((c | f1) & 2 != 0) == (c & 2 != 0))
        by (bit_vector)
        requires f1 <= 1;
}

/// **A plain carried pointer.** Every pointer the head's monitor admits that is no slot's own
/// reference is `watched_fp_loop_tag`'s output for `tag_raw`, which it accepts.
proof fn lemma_loop_tag_plain(e: WatchedState, s2: WatchedState, fill: bool, anc: u8, w: bool,
    t: bool)
    requires
        tag_pre(e, s2, fill, anc),
        ptr_ok(sview(s2), SPtr::Tag { w, t, own: Own::No }),
    ensures
        ({
            let r = floop_tag_fn(e, fill, anc, tag_raw(e, fill, anc, SPtr::Tag { w, t, own: Own::No }));
            &&& r.1
            &&& kptr(mview(s2), r.0) == (SPtr::Tag { w, t, own: Own::No })
            &&& ktag_inv(mview(s2), r.0)
        }),
{
    lemma_entry_masks(e);
    lemma_tag_slots(e, s2, fill, anc);
    let aw = head_anc_w(e, fill, anc);
    let at = e.anc_t;
    let c2 = s2.chosen;
    let sv = sview(s2);
    lemma_chosen3(c2);
    let bw: u8 = if w { aw } else { 0u8 };
    let bt: u8 = if t { at } else { 0u8 };
    let b = tag_below(e, fill, anc, w, t);
    assert(b == bw | bt);
    lemma_closed_zero(e, aw);
    if w {
        lemma_anc_w(e, s2, fill, anc);
    } else {
        assert(bw == 0u8);
        assert(0u8 & !c2 == 0 && 0u8 < 64) by (bit_vector);
    }
    if t {
        lemma_anc_t(e, s2, fill, anc);
    } else {
        assert(bt == 0u8);
        assert(0u8 & !c2 == 0 && 0u8 < 64) by (bit_vector);
    }
    assert(fclosed_w_fn(e, bw, aw) && fclosed_w_fn(e, bt, aw));
    lemma_closed_union(e, bw, bt, aw);
    lemma_union_in(bw, bt, c2);
    lemma_or_bits(bw, bt);
    // `W`'s and `T`'s bits of the slots above it are the pointer's.
    if t && at & 1 != 0 {
        assert(sv.wt);
        assert(w);
    }
    if w && aw & 2 != 0 {
        assert(sv.tw);
        assert(t);
    }
    if w {
        assert(aw & 1 != 0);
    }
    if t {
        assert(at & 2 != 0);
    }
    assert((b & 1 != 0) == w);
    assert((b & 2 != 0) == t);
    lemma_plain_tag(b);
    lemma_in_slots(b, c2);
    let r = floop_tag_fn(e, fill, anc, b);
    assert(r == (b, fclosed_w_fn(e, b, aw)));
    assert(!kis_w(mview(s2), b) && !kis_t(mview(s2), b));
    assert(kptr(mview(s2), b) == (SPtr::Tag { w, t, own: Own::No }));
    assert(ktag_inv(mview(s2), b));
}

/// **`W`'s own reference** is `watched_fp_loop_tag`'s output for `tag_raw`, which it accepts.
proof fn lemma_loop_tag_own_w(e: WatchedState, s2: WatchedState, fill: bool, anc: u8, w: bool,
    t: bool)
    requires
        tag_pre(e, s2, fill, anc),
        ptr_ok(sview(s2), SPtr::Tag { w, t, own: Own::W }),
    ensures
        ({
            let r = floop_tag_fn(e, fill, anc, tag_raw(e, fill, anc, SPtr::Tag { w, t, own: Own::W }));
            &&& r.1
            &&& kptr(mview(s2), r.0) == (SPtr::Tag { w, t, own: Own::W })
            &&& ktag_inv(mview(s2), r.0)
        }),
{
    lemma_entry_masks(e);
    lemma_tag_slots(e, s2, fill, anc);
    let aw = head_anc_w(e, fill, anc);
    let c2 = s2.chosen;
    let sv = sview(s2);
    lemma_chosen3(c2);
    assert(c2 & 1 != 0);
    lemma_anc_w(e, s2, fill, anc);
    lemma_own_tag(aw);
    lemma_own_in_slots(aw, c2);
    let raw = 0x40u8 | aw;
    assert(tag_raw(e, fill, anc, SPtr::Tag { w, t, own: Own::W }) == raw);
    assert(aw != 0) by (bit_vector)
        requires aw & 1 != 0;
    let r = floop_tag_fn(e, fill, anc, raw);
    assert(r == (WATCHED_OWN_TAG | aw, true));
    assert(WATCHED_OWN_TAG | aw == raw);
    if aw & 2 != 0 {
        assert(sv.tw);
    } else {
        assert(!sv.tw);
    }
    assert(t == (aw & 2 != 0));
    assert(kis_w(mview(s2), raw));
    assert(kptr(mview(s2), raw) == (SPtr::Tag { w, t, own: Own::W }));
    lemma_m6_bit(true, mview(s2).t.chosen && mview(s2).t.anc == aw, mview(s2).e1.chosen
        && mview(s2).e1.anc == aw, mview(s2).e2.chosen && mview(s2).e2.anc == aw, mview(s2).e3.chosen
        && mview(s2).e3.anc == aw, mview(s2).e4.chosen && mview(s2).e4.anc == aw);
    assert(kslot_of(mview(s2), aw) != 0u8);
    assert(ktag_inv(mview(s2), raw));
}

/// **`T`'s own reference** is `watched_fp_loop_tag`'s output for `tag_raw`, which it accepts.
proof fn lemma_loop_tag_own_t(e: WatchedState, s2: WatchedState, fill: bool, anc: u8, w: bool,
    t: bool)
    requires
        tag_pre(e, s2, fill, anc),
        ptr_ok(sview(s2), SPtr::Tag { w, t, own: Own::T }),
    ensures
        ({
            let r = floop_tag_fn(e, fill, anc, tag_raw(e, fill, anc, SPtr::Tag { w, t, own: Own::T }));
            &&& r.1
            &&& kptr(mview(s2), r.0) == (SPtr::Tag { w, t, own: Own::T })
            &&& ktag_inv(mview(s2), r.0)
        }),
{
    lemma_entry_masks(e);
    lemma_tag_slots(e, s2, fill, anc);
    let aw = head_anc_w(e, fill, anc);
    let at = e.anc_t;
    let c2 = s2.chosen;
    let sv = sview(s2);
    lemma_chosen3(c2);
    assert(c2 & 2 != 0);
    assert(e.chosen & 2 != 0);
    lemma_anc_t(e, s2, fill, anc);
    lemma_own_tag(at);
    lemma_own_in_slots(at, c2);
    let raw = 0x40u8 | at;
    assert(tag_raw(e, fill, anc, SPtr::Tag { w, t, own: Own::T }) == raw);
    assert(at != 0) by (bit_vector)
        requires at & 2 != 0;
    let r = floop_tag_fn(e, fill, anc, raw);
    // `T`'s ancestors are not `W`'s: `W`'s hold `W`, and `T`'s hold `W` only if `W` is above `T`,
    // when `T` is not above `W`.
    if c2 & 1 != 0 {
        lemma_anc_w(e, s2, fill, anc);
        if fill {
            assert(at & 1 == 0);
            assert(aw != at);
        } else {
            assert(aw == e.anc_w);
            assert(e.chosen & 1 != 0);
            assert(aw != at);
        }
    }
    assert(r == (WATCHED_OWN_TAG | at, true));
    assert(WATCHED_OWN_TAG | at == raw);
    if at & 1 != 0 {
        assert(e.chosen & 1 != 0);
        assert(sv.wt);
    } else {
        assert(!sv.wt);
    }
    assert(w == (at & 1 != 0));
    assert(!kis_w(mview(s2), raw));
    assert(kis_t(mview(s2), raw));
    assert(kptr(mview(s2), raw) == (SPtr::Tag { w, t, own: Own::T }));
    lemma_m6_bit(mview(s2).w.chosen && mview(s2).w.anc == at, true, mview(s2).e1.chosen
        && mview(s2).e1.anc == at, mview(s2).e2.chosen && mview(s2).e2.anc == at, mview(s2).e3.chosen
        && mview(s2).e3.anc == at, mview(s2).e4.chosen && mview(s2).e4.anc == at);
    assert(kslot_of(mview(s2), at) != 0u8);
    assert(ktag_inv(mview(s2), raw));
}

/// **`watched_fp_loop_tag` makes every carried pointer of the model's head.** For the head's
/// state `s2` (`head_shape`, with `lemma_loop_w_complete`'s `anc`), every pointer that its view
/// admits (`ptr_ok`) is the pointer of the tag the function gives for `tag_raw`, which it
/// accepts, and the tag meets the code's tag invariants.
pub proof fn lemma_loop_tag_complete(e: WatchedState, s2: WatchedState, fill: bool, anc: u8,
    p: SPtr)
    requires
        tag_pre(e, s2, fill, anc),
        p is Tag,
        ptr_ok(sview(s2), p),
    ensures
        ({
            let r = floop_tag_fn(e, fill, anc, tag_raw(e, fill, anc, p));
            &&& r.1
            &&& kptr(mview(s2), r.0) == p
            &&& ktag_inv(mview(s2), r.0)
        }),
{
    match p {
        SPtr::Tag { w, t, own } => match own {
            Own::No => lemma_loop_tag_plain(e, s2, fill, anc, w, t),
            Own::W => lemma_loop_tag_own_w(e, s2, fill, anc, w, t),
            Own::T => lemma_loop_tag_own_t(e, s2, fill, anc, w, t),
        },
        SPtr::Unknown => {},
    }
}

// =============================================================================================
// The three together
// =============================================================================================

/// The plain head keeps what the footprint part reads: the slots, their ancestors and trees.
pub open spec fn same_shape(e: WatchedState, s: WatchedState) -> bool {
    &&& s.chosen == e.chosen
    &&& s.anc_w == e.anc_w && s.anc_t == e.anc_t
    &&& s.tree_count == e.tree_count
    &&& minv(s)
}

/// `watched_loop_head`'s state keeps the shape of the start (`mhead_fn`, the mask code's head).
pub proof fn lemma_mhead_shape(e: WatchedState, common: u8, writers: u8, may_activate: u8, inits: u8,
    v_valid: u8, v_active: u8, v_frozen: u8, v_conflicted: u8, v_initialized: u8,
    v_unknown_exposed: bool)
    requires
        minv(e),
    ensures
        same_shape(e, mhead_fn(e, common, writers, may_activate, inits, v_valid, v_active,
            v_frozen, v_conflicted, v_initialized, v_unknown_exposed).1),
{
}

/// The monitors the model's head allows on top of the plain head's state `s`: `T` as the plain
/// head made it; `W`, filled at the start, as the plain head made it; free at the start, free or
/// an unprotected node, below `T` or not, and never above `T`.
pub open spec fn fp_head_m(e: WatchedState, s: WatchedState, m: SMon) -> bool {
    &&& m.t == sview(s).t
    &&& e.chosen & 1 != 0 ==> m == sview(s)
    &&& e.chosen & 1 == 0 ==> {
        &&& m.w is Some ==> (sn_ok(m.w->Some_0) && !m.w->Some_0.protected)
        &&& !m.wt
        &&& m.tw ==> (m.w is Some && m.t is Some)
    }
}

/// The head's state after its footprint part, for the monitor `m`.
pub open spec fn fp_head_state(e: WatchedState, s: WatchedState, m: SMon) -> WatchedState {
    let fill = e.chosen & 1 == 0 && m.w is Some;
    let r = floop_w_fn(e, fill, loop_w_raw(e, m.tw));
    let (v, a, f, i, ni) = fill_in(m.w->Some_0);
    if r.0 { ffill_fn(s, r.1, v, a, f, i, ni) } else { s }
}

/// **The footprint part of a loop head makes every choice of the model's head.** From the start
/// `e` and the plain head's state `s`, for every monitor the model's head allows (`fp_head_m`),
/// the inputs `loop_w_raw` and `fill_in` make `watched_fp_loop_w` and `watched_fp_loop_fill` accept
/// and give the state whose view is that monitor, and for every pointer the monitor admits,
/// `tag_raw` makes `watched_fp_loop_tag` accept and give a tag whose pointer it is.
pub proof fn lemma_fp_head_complete(e: WatchedState, s: WatchedState, m: SMon)
    requires
        minv(e),
        ksinv(mview(e)),
        mclosed(e),
        same_shape(e, s),
        fp_head_m(e, s, m),
    ensures
        ({
            let fill = e.chosen & 1 == 0 && m.w is Some;
            let r = floop_w_fn(e, fill, loop_w_raw(e, m.tw));
            let (v, a, f, i, ni) = fill_in(m.w->Some_0);
            let s2 = fp_head_state(e, s, m);
            &&& ksinv(mview(s)) ==> ksinv(mview(s2))
            &&& r.2
            &&& r.0 == fill
            &&& r.0 ==> ffill_ok(v, a, f, i, ni)
            &&& sview(s2) == m
            &&& tag_pre(e, s2, r.0, r.1)
            &&& forall|p: SPtr| #[trigger] ptr_ok(m, p) && p is Tag ==> {
                let rt = floop_tag_fn(e, r.0, r.1, tag_raw(e, r.0, r.1, p));
                &&& rt.1
                &&& kptr(mview(s2), rt.0) == p
                &&& ktag_inv(mview(s2), rt.0)
            }
        }),
{
    lemma_entry_masks(e);
    let fill = e.chosen & 1 == 0 && m.w is Some;
    let raw = loop_w_raw(e, m.tw);
    lemma_loop_w_complete(e, fill, m.tw);
    let r = floop_w_fn(e, fill, raw);
    let s2 = fp_head_state(e, s, m);
    let c = e.chosen;
    lemma_chosen3(c);
    if r.0 {
        let n = m.w->Some_0;
        let (v, a, f, i, ni) = fill_in(n);
        lemma_loop_fill_complete(s, r.1, n);
        assert(s2 == ffill_fn(s, r.1, v, a, f, i, ni));
        let c2 = s2.chosen;
        assert(c2 == c | 1);
        assert(c < 64);
        assert(c2 < 64 && (c2 & 1 != 0) && ((c2 & 2 != 0) == (c & 2 != 0))) by (bit_vector)
            requires c2 == c | 1, c < 64;
        lemma_chosen3(c2);
        let md = s.maybe_disabled;
        assert(md < 64);
        assert(md & !1u8 < 64) by (bit_vector)
            requires md < 64;
        assert(minv(s2));
        // `T`, as the plain head made it.
        let x2 = mslot(s2, 2, 0, 0);
        let x1 = mslot(s, 2, 0, 0);
        assert(mslot(s2, 2, s2.anc_t, s2.tree_t) == mslot(s, 2, s.anc_t, s.tree_t));
        assert(x2.valid == x1.valid && x2.active == x1.active && x2.frozen == x1.frozen
            && x2.conflicted == x1.conflicted && x2.interior == x1.interior && x2.protected
            == x1.protected && x2.strong == x1.strong && x2.initialized == x1.initialized);
        assert(mnode(s2, 2) == mnode(s, 2));
        assert(sview(s2).t == sview(s).t);
        assert(sview(s2).w == m.w);
        // `T` above `W` exactly where the model chose it.
        if m.tw {
            assert(m.t is Some);
            assert(c & 2 != 0);
            assert(raw == e.anc_t);
            assert(e.anc_t & 2 != 0);
            let at = e.anc_t;
            assert((1u8 | at) & 2 != 0) by (bit_vector)
                requires at & 2 != 0;
        } else {
            assert(raw == 0u8);
            assert((1u8 | 0u8) & 2 == 0 && (1u8 | 0u8) == 1u8) by (bit_vector);
            assert(r.1 == 1u8);
        }
        assert(sview(s2).tw == m.tw);
        assert(e.anc_t & 1 == 0);
        assert(sview(s2).wt == m.wt);
        assert(sview(s2) == m);
        assert(head_shape(e, s2, true, r.1));
        if ksinv(mview(s)) {
            let an = r.1;
            assert(an & 1 != 0 && an < 64 && an & !(c | 1) == 0) by {
                if m.tw {
                    let at = e.anc_t;
                    assert(at & !c == 0 && c < 64);
                    assert(an == 1u8 | at);
                    assert(an & 1 != 0 && an < 64 && an & !(c | 1) == 0) by (bit_vector)
                        requires an == 1u8 | at, at & !c == 0, c < 64;
                } else {
                    assert(an == 1u8);
                    assert(an & 1 != 0 && an < 64 && an & !(c | 1) == 0) by (bit_vector)
                        requires an == 1u8;
                }
            }
            assert(s.chosen == c);
            lemma_fill_ksinv(s, r.1, n);
        }
    } else {
        assert(s2 == s);
        assert(r.1 == 0u8);
        let c0 = c | b01(false);
        assert(c0 == c) by (bit_vector)
            requires c0 == c | 0u8;
        assert(head_shape(e, s2, false, r.1));
        if c & 1 == 0 {
            assert(m.w is None);
            assert(!m.tw);
            assert(sview(s).w is None);
            assert(!sview(s).tw && !sview(s).wt);
            assert(sview(s2) == m);
        } else {
            assert(sview(s2) == m);
        }
    }
    assert(tag_pre(e, s2, r.0, r.1));
    assert forall|p: SPtr| #[trigger] ptr_ok(m, p) && p is Tag implies {
        let rt = floop_tag_fn(e, r.0, r.1, tag_raw(e, r.0, r.1, p));
        &&& rt.1
        &&& kptr(mview(s2), rt.0) == p
        &&& ktag_inv(mview(s2), rt.0)
    } by {
        lemma_loop_tag_complete(e, s2, r.0, r.1, p);
    }
}


// =============================================================================================
// `mclosed` from the code's run
// =============================================================================================

/// The code's invariant on the mask's view gives the loop head's premise: where the loop starts,
/// the ancestors of `W` and of `T` are closed under ancestors.
pub proof fn lemma_mclosed_of(e: WatchedState)
    requires kanc_closed(mview(e)),
    ensures mclosed(e),
{
    let k = mview(e);
    assert(k.w.anc == e.anc_w && k.t.anc == e.anc_t && k.e1.anc == e.anc_e1 && k.e2.anc == e.anc_e2
        && k.e3.anc == e.anc_e3 && k.e4.anc == e.anc_e4);
    assert(k.w.chosen == (e.chosen & 1 != 0) && k.t.chosen == (e.chosen & 2 != 0));
    assert(forall|b: u8| #[trigger] kclosed_below(k, b) == fclosed_w_fn(e, b, e.anc_w));
}

/// **The stub's havoc gives a state with the invariant**: `W` and `T` alone, each with itself and
/// at most the other as ancestors, never both ways.
pub proof fn lemma_havoc_kclosed(s0: WatchedState, s: WatchedState, pick: u8, valid: u8, active: u8,
    frozen: u8, conflicted: u8, interior: u8, protected: u8, strong: u8, initialized: u8, rel: u8)
    requires
        fhavoc_rel(s0, s, pick, valid, active, frozen, conflicted, interior, protected, strong,
            initialized, rel),
    ensures
        kanc_closed(mview(s)),
{
    let ch = s.chosen;
    let aw = s.anc_w;
    let at = s.anc_t;
    assert(ch == pick & 3);
    let both = ch == 3;
    let tw = both && (rel & 3 == 2);
    let wt = both && (rel & 3 == 1);
    let yw: u8 = if tw { 2u8 } else { 0u8 };
    let yt: u8 = if wt { 1u8 } else { 0u8 };
    assert(aw == (ch & 1) | yw && at == (ch & 2) | yt);
    assert(!(tw && wt));
    assert(ch < 4) by (bit_vector)
        requires ch == pick & 3;
    // `W`'s ancestors: `W`, and `T` above it; then `T`'s are `T` alone.
    assert((aw & 1 == 0 || aw & !aw == 0) && (aw & 2 == 0 || at & !aw == 0) && (aw & 4 == 0) && (aw
        & 8 == 0) && (aw & 16 == 0) && (aw & 32 == 0)) by (bit_vector)
        requires aw == (ch & 1) | yw, at == (ch & 2) | yt, ch < 4, yw == 0u8 || yw == 2u8, yt == 0u8
            || yt == 1u8, yw == 2u8 ==> yt == 0u8, yw == 2u8 ==> ch == 3u8;
    assert((at & 1 == 0 || aw & !at == 0) && (at & 2 == 0 || at & !at == 0) && (at & 4 == 0) && (at
        & 8 == 0) && (at & 16 == 0) && (at & 32 == 0)) by (bit_vector)
        requires aw == (ch & 1) | yw, at == (ch & 2) | yt, ch < 4, yw == 0u8 || yw == 2u8, yt == 0u8
            || yt == 1u8, yt == 1u8 ==> yw == 0u8, yt == 1u8 ==> ch == 3u8;
    assert((ch & 4 == 0) && (ch & 8 == 0) && (ch & 16 == 0) && (ch & 32 == 0)) by (bit_vector)
        requires ch < 4;
    let k = mview(s);
    assert(!k.e1.chosen && !k.e2.chosen && !k.e3.chosen && !k.e4.chosen);
}

/// **The head's fill keeps the invariant**: `W`, free before, gets ancestors that the head's
/// check closes (`lemma_loop_w_complete`'s), and no other slot has `W` among its ancestors.
pub proof fn lemma_fill_kclosed(s: WatchedState, anc: u8, n: WNode)
    requires
        minv(s),
        kstruct_ok(mview(s)),
        kanc_closed(mview(s)),
        s.chosen & 1 == 0,
        fclosed_w_fn(s, anc, anc),
        anc & 1 != 0,
        sn_ok(n),
        !n.protected,
    ensures
        ({
            let (v, a, f, i, ni) = fill_in(n);
            kanc_closed(mview(ffill_fn(s, anc, v, a, f, i, ni)))
        }),
{
    let (v, a, f, i, ni) = fill_in(n);
    let s2 = ffill_fn(s, anc, v, a, f, i, ni);
    lemma_loop_fill_complete(s, anc, n);
    lemma_mview_masks(s);
    let k = mview(s);
    let k2 = mview(s2);
    let c = s.chosen;
    // No filled slot has `W` among its ancestors.
    assert(forall|y: u8| y & !c == 0 ==> #[trigger] (y & 1) == 0) by {
        assert forall|y: u8| y & !c == 0 implies #[trigger] (y & 1) == 0 by {
            assert(y & 1 == 0) by (bit_vector)
                requires y & !c == 0, c & 1 == 0;
        }
    }
    assert(k2.w.anc == anc && k2.t.anc == k.t.anc && k2.e1.anc == k.e1.anc && k2.e2.anc == k.e2.anc
        && k2.e3.anc == k.e3.anc && k2.e4.anc == k.e4.anc);
    assert(k2.t.chosen == k.t.chosen && k2.e1.chosen == k.e1.chosen && k2.e2.chosen == k.e2.chosen
        && k2.e3.chosen == k.e3.chosen && k2.e4.chosen == k.e4.chosen);
    assert(kclosed_below(k2, anc));
    assert(forall|b: u8| b & 1 == 0 && kclosed_below(k, b) ==> #[trigger] kclosed_below(k2, b));
}

/// **The head's tags meet the invariant**: a tag `watched_fp_loop_tag` accepts names slots of the
/// head's state, closed under their ancestors, or no slot.
pub proof fn lemma_loop_tag_kclosed(e: WatchedState, s2: WatchedState, fill: bool, anc: u8, raw: u8)
    requires
        minv(e),
        ksinv(mview(e)),
        head_shape(e, s2, fill, anc),
        s2.anc_e1 == e.anc_e1 && s2.anc_e2 == e.anc_e2 && s2.anc_e3 == e.anc_e3 && s2.anc_e4
            == e.anc_e4,
        floop_tag_fn(e, fill, anc, raw).1,
    ensures
        ktag_closed(mview(s2), floop_tag_fn(e, fill, anc, raw).0),
{
    lemma_entry_masks(e);
    lemma_mview_masks(s2);
    let slots = fmain_slots_fn(e) | (if fill { 1u8 } else { 0u8 });
    let below = raw & WATCHED_ALL_SLOTS & slots;
    let aw = if fill { anc } else { e.anc_w };
    let c2 = s2.chosen;
    assert(fmain_slots_fn(e) == e.chosen);
    assert(slots == c2);
    assert(below & !c2 == 0 && below < 64) by (bit_vector)
        requires below == raw & 63u8 & c2;
    let k2 = mview(s2);
    assert(k2.w.anc == aw && k2.t.anc == e.anc_t && k2.e1.anc == e.anc_e1 && k2.e2.anc == e.anc_e2
        && k2.e3.anc == e.anc_e3 && k2.e4.anc == e.anc_e4);
    assert(forall|b: u8| #[trigger] kclosed_below(k2, b) == fclosed_w_fn(e, b, aw));
    let r = floop_tag_fn(e, fill, anc, raw);
    if raw >> 6 == 0 {
        assert(r.0 == below);
        assert(kbelow(below) == below) by (bit_vector)
            requires below < 64, kbelow(below) == (if below < 0xC0u8 { below & 63u8 } else { 0u8 });
    } else if raw >> 6 == 1 || raw >> 6 == 2 {
        let t = r.0;
        assert(t == WATCHED_OWN_TAG | below || t == WATCHED_CELL_TAG | below);
        assert(kbelow(0x40u8 | below) == below && kbelow(0x80u8 | below) == below) by (bit_vector)
            requires below < 64, kbelow(0x40u8 | below) == (if (0x40u8 | below) < 0xC0u8 { (0x40u8
                | below) & 63u8 } else { 0u8 }), kbelow(0x80u8 | below) == (if (0x80u8 | below)
                < 0xC0u8 { (0x80u8 | below) & 63u8 } else { 0u8 });
    } else {
        assert(r.0 == WATCHED_TREE_TAG);
        crate::watched_stub_anc::lemma_ktag_high(k2, WATCHED_TREE_TAG);
    }
}

/// The plain head changes no slot's tag, so it keeps the invariant.
pub proof fn lemma_mhead_kclosed(e: WatchedState, common: u8, writers: u8, may_activate: u8,
    inits: u8, v_valid: u8, v_active: u8, v_frozen: u8, v_conflicted: u8, v_initialized: u8,
    v_unknown_exposed: bool)
    requires
        kanc_closed(mview(e)),
    ensures
        kanc_closed(mview(mhead_fn(e, common, writers, may_activate, inits, v_valid, v_active,
            v_frozen, v_conflicted, v_initialized, v_unknown_exposed).1)),
{
    let h = mhead_fn(e, common, writers, may_activate, inits, v_valid, v_active, v_frozen,
        v_conflicted, v_initialized, v_unknown_exposed).1;
    assert(h.chosen == e.chosen && h.anc_w == e.anc_w && h.anc_t == e.anc_t && h.anc_e1 == e.anc_e1
        && h.anc_e2 == e.anc_e2 && h.anc_e3 == e.anc_e3 && h.anc_e4 == e.anc_e4);
    assert(crate::watched_kcompose::same_tags(mview(e), mview(h)));
    crate::watched_stub_anc::lemma_same_tags_closed(mview(e), mview(h));
}

} // verus!
