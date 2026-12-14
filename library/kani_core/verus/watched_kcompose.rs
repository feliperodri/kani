// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Part C for the monitor with `k` exposure slots (`watched_kspec.rs`, which the mask code and
//! the boolean `k`-slot code compute): the view of the slots `W` and `T` is the watched monitor
//! that watches `W`'s tag as `w` and `T`'s as `t`, and the view of `T` and `W` the one that
//! watches them the other way round, on every prefix the tree accepts, in runs without pointers
//! created from integers (pointers may be exposed). This is `watched_compose.rs`'s Part C with
//! six slots and the code's tag layout (`aliasing_watched_monitor_k.rs`); the slot lemmas of
//! Part B are used unchanged.
//! The argument does not depend on `k`: the exposure slots only enter through their `chosen`,
//! `anc` and `exposed` fields, which every lemma treats alike.

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_impl::{
    WatchedSlot, check_fn, step_fn, fill_fn, cand_fn, unprotect_fn, slot_empty_fn,
    WATCHED_OK, WATCHED_INVALIDATED, WATCHED_WRITE_FROZEN, WATCHED_PROTECTOR,
    WATCHED_NOT_EXPOSED, WATCHED_UNKNOWN, WATCHED_UNKNOWN_EXPOSED, WATCHED_UNKNOWN_WILDCARD,
    WATCHED_PROTECTED_DEALLOC, WATCHED_UNKNOWN_MANY_EXPOSED, WATCHED_ROOT_TAG,
    WATCHED_UNKNOWN_TAG, WATCHED_EXPOSED_TAG, WATCHED_OTHER_TAG, WATCHED_W, WATCHED_T,
};
use crate::watched_compose::{
    slot_perm, slot_node, slot_ok, kind_of, code_ub, code_unsup, lemma_slot_check,
    lemma_slot_step, lemma_slot_none, lemma_slot_keep, g_interior, lemma_slot_fill,
    lemma_slot_nofill, lemma_slot_unprotect, slot_summ, lemma_slot_summ, lemma_slot_summ_ok,
    no_int_ev, no_int, lemma_noint_step, lemma_no_wild_run, theorem_exact_noint, wview, tview,
    lemma_wm_access_bits, same_out, same_dout, drv_new, lemma_drv_retag, slot_inv,
    lemma_unprotect_keep, lemma_anc_ok_unprotect,
};
use crate::watched_kspec::*;

verus! {

// =============================================================================================
// The views
// =============================================================================================

/// Some pointer into the tracked allocation was exposed.
pub open spec fn kiexposed(s: KState) -> bool {
    s.root_exposed || s.unknown_exposed || s.many_exposed || s.w.exposed || s.t.exposed
        || s.e1.exposed || s.e2.exposed || s.e3.exposed || s.e4.exposed || s.cexposed != 0u8
}

/// The watched monitor that watches `W`'s tag as `w` and `T`'s as `t`.
pub open spec fn kview_wt(s: KState) -> WMon {
    WMon {
        w: wview(s.w),
        w_main: s.w.tree == 0,
        w_under_t: s.w.anc & 2u8 != 0u8,
        t: tview(s.t),
        exposed: kiexposed(s),
    }
}

/// The watched monitor that watches `T`'s tag as `w` and `W`'s as `t`.
pub open spec fn kview_tw(s: KState) -> WMon {
    WMon {
        w: wview(s.t),
        w_main: s.t.tree == 0,
        w_under_t: s.t.anc & 1u8 != 0u8,
        t: tview(s.w),
        exposed: kiexposed(s),
    }
}

/// The bits a tag carries for the view that watches slot bit `a` as `w` and `b` as `t`.
pub open spec fn kbits_of(tag: u8, a: u8, b: u8) -> WBits {
    WBits { w: kbelow(tag) & a != 0u8, t: kbelow(tag) & b != 0u8, wild: false }
}

/// The code's run: its state, the tag it returned for each tag of the tree (in creation
/// order), and whether the retag that created it filled `W`, `T`.
pub struct KDrv {
    pub s: KState,
    pub tags: Seq<u8>,
    pub fw: Seq<bool>,
    pub ft: Seq<bool>,
}

/// The tag the instrumentation passes for a pointer of an event.
pub open spec fn kitag(d: KDrv, p: TPtr) -> u8 {
    match p {
        TPtr::Tag(e) => if e < d.tags.len() {
            d.tags[e as int]
        } else {
            WATCHED_UNKNOWN_TAG
        },
        TPtr::Int => WATCHED_EXPOSED_TAG,
        TPtr::Unknown => WATCHED_UNKNOWN_TAG,
    }
}

/// A filled slot is its own ancestor and has only filled slots as ancestors.
pub open spec fn kanc_ok(x: WatchedSlot, bit: u8, chosen: u8) -> bool {
    x.chosen ==> x.anc & bit != 0u8 && x.anc & !chosen == 0u8
}

/// The filled slot `y` does not have the ancestors of `x`.
pub open spec fn kdist(x: WatchedSlot, y: WatchedSlot) -> bool {
    x.chosen && y.chosen ==> x.anc != y.anc
}

/// The state's invariants, in runs without pointers created from integers.
pub open spec fn ksinv(s: KState) -> bool {
    let c = kchosen(s);
    &&& s.tree_count == 0
    &&& !s.exposed_values
    &&& !s.lost
    &&& s.cell & 3u8 == 0u8
    &&& s.cexposed & !c == 0u8
    &&& slot_inv(s.w, 1u8) && slot_inv(s.t, 2u8)
    &&& !s.e1.chosen ==> !s.e1.exposed
    &&& !s.e2.chosen ==> !s.e2.exposed
    &&& !s.e3.chosen ==> !s.e3.exposed
    &&& !s.e4.chosen ==> !s.e4.exposed
    &&& kanc_ok(s.w, 1u8, c) && kanc_ok(s.t, 2u8, c) && kanc_ok(s.e1, 4u8, c)
    &&& kanc_ok(s.e2, 8u8, c) && kanc_ok(s.e3, 16u8, c) && kanc_ok(s.e4, 32u8, c)
    &&& kdist(s.w, s.t) && kdist(s.w, s.e1) && kdist(s.w, s.e2) && kdist(s.w, s.e3)
        && kdist(s.w, s.e4)
    &&& kdist(s.t, s.e1) && kdist(s.t, s.e2) && kdist(s.t, s.e3) && kdist(s.t, s.e4)
    &&& s.w.anc & 2u8 != 0u8 ==> s.t.chosen
    &&& s.t.anc & 1u8 != 0u8 ==> s.w.chosen
    &&& !(s.w.anc & 2u8 != 0u8 && s.t.anc & 1u8 != 0u8)
    &&& s.w.chosen && s.w.anc & 2u8 != 0u8 && s.w.protected ==> anc_ok(slot_node(s.w), slot_node(
        s.t))
    &&& s.t.chosen && s.t.anc & 1u8 != 0u8 && s.t.protected ==> anc_ok(slot_node(s.t), slot_node(
        s.w))
}

/// A tag's invariants: its `below` names filled slots and is closed under `W`'s and `T`'s
/// ancestors; an own reference or a `Cell` mark (kind 1 or 2) has a filled slot's ancestors as
/// its `below`.
pub open spec fn ktag_inv(s: KState, tag: u8) -> bool {
    let b = kbelow(tag);
    &&& tag <= 0xCDu8
    &&& b & !kchosen(s) == 0u8
    &&& b & 1u8 != 0u8 && s.w.anc & 2u8 != 0u8 ==> b & 2u8 != 0u8
    &&& b & 2u8 != 0u8 && s.t.anc & 1u8 != 0u8 ==> b & 1u8 != 0u8
    &&& 0x40u8 <= tag && tag < 0xC0u8 && tag != 0x80u8 ==> kslot_of(s, b) != 0u8
}

/// The own reference of `W`, of `T`.
pub open spec fn kis_w(s: KState, tag: u8) -> bool {
    0x40u8 <= tag && tag < 0x80u8 && s.w.chosen && s.w.anc == kbelow(tag)
}

pub open spec fn kis_t(s: KState, tag: u8) -> bool {
    0x40u8 <= tag && tag < 0x80u8 && s.t.chosen && s.t.anc == kbelow(tag)
}

/// The code's run and the two watched monitors' runs (`WDrv`) agree.
#[verifier::opaque]
pub open spec fn kirel(d: KDrv, d1: WDrv, d2: WDrv) -> bool {
    &&& ksinv(d.s)
    &&& d1.m == kview_wt(d.s)
    &&& d2.m == kview_tw(d.s)
    &&& d1.bits.len() == d.tags.len() && d2.bits.len() == d.tags.len()
    &&& d.fw.len() == d.tags.len() && d.ft.len() == d.tags.len()
    &&& forall|e: int|
        #![trigger d.tags[e]]
        0 <= e < d.tags.len() ==> {
            &&& ktag_inv(d.s, d.tags[e])
            &&& d1.bits[e] == kbits_of(d.tags[e], 1u8, 2u8)
            &&& d2.bits[e] == kbits_of(d.tags[e], 2u8, 1u8)
            &&& kis_w(d.s, d.tags[e]) == (d1.wtag == Some(e as nat))
            &&& kis_t(d.s, d.tags[e]) == (d1.ttag == Some(e as nat))
        }
    &&& d2.wtag == d1.ttag && d2.ttag == d1.wtag
    &&& (d1.wtag is Some) == d.s.w.chosen
    &&& (d1.ttag is Some) == d.s.t.chosen
    &&& d1.wtag is Some ==> d1.wtag->Some_0 < d.tags.len()
    &&& d1.ttag is Some ==> d1.ttag->Some_0 < d.tags.len()
}

/// After a read through `tag` that both views accept, the slots above `tag` are initialized
/// and not Disabled (the retag then creates the new tag below them).
pub open spec fn kread_mark(s: KState, tag: u8) -> bool {
    &&& kbelow(tag) & 1u8 != 0u8 && s.w.chosen ==> s.w.initialized && s.w.valid
    &&& kbelow(tag) & 2u8 != 0u8 && s.t.chosen ==> s.t.initialized && s.t.valid
}

/// The exposure slots keep their fields the invariants read.
pub open spec fn same_e(x: WatchedSlot, y: WatchedSlot) -> bool {
    y.chosen == x.chosen && y.anc == x.anc && y.exposed == x.exposed
}

/// The fields the views and the invariants read, other than `W`'s and `T`'s, are unchanged.
pub open spec fn same_rest(s: KState, s2: KState) -> bool {
    &&& same_e(s.e1, s2.e1) && same_e(s.e2, s2.e2) && same_e(s.e3, s2.e3) && same_e(s.e4, s2.e4)
    &&& s2.tree_count == s.tree_count && s2.exposed_values == s.exposed_values
    &&& s2.root_exposed == s.root_exposed && s2.unknown_exposed == s.unknown_exposed
    &&& s2.many_exposed == s.many_exposed
    &&& s2.lost == s.lost
    &&& s2.cell == s.cell && s2.cexposed == s.cexposed
}

/// `W` and `T` keep their tags.
pub open spec fn same_wt_k(s: KState, s2: KState) -> bool {
    &&& s2.w.chosen == s.w.chosen && s2.w.anc == s.w.anc
    &&& s2.t.chosen == s.t.chosen && s2.t.anc == s.t.anc
    &&& same_e(s.e1, s2.e1) && same_e(s.e2, s2.e2) && same_e(s.e3, s2.e3) && same_e(s.e4, s2.e4)
}

/// Every slot keeps its tag (whether filled, and its ancestors).
pub open spec fn same_tags(s: KState, s2: KState) -> bool {
    &&& s2.w.chosen == s.w.chosen && s2.w.anc == s.w.anc
    &&& s2.t.chosen == s.t.chosen && s2.t.anc == s.t.anc
    &&& s2.e1.chosen == s.e1.chosen && s2.e1.anc == s.e1.anc
    &&& s2.e2.chosen == s.e2.chosen && s2.e2.anc == s.e2.anc
    &&& s2.e3.chosen == s.e3.chosen && s2.e3.anc == s.e3.anc
    &&& s2.e4.chosen == s.e4.chosen && s2.e4.anc == s.e4.anc
}

pub proof fn lemma_kchosen_same(s: KState, s2: KState)
    requires
        same_tags(s, s2),
    ensures
        kchosen(s2) == kchosen(s),
{
}

/// A tag's invariants carry over when the slots keep their tags.
pub proof fn lemma_same_wt_k(s: KState, s2: KState, tag: u8)
    requires
        same_tags(s, s2),
        ktag_inv(s, tag),
    ensures
        ktag_inv(s2, tag),
        kis_w(s2, tag) == kis_w(s, tag),
        kis_t(s2, tag) == kis_t(s, tag),
{
    lemma_kchosen_same(s, s2);
}

// =============================================================================================
// Bits
// =============================================================================================

/// The masks `watched_access` passes to `watched_apply` for a known tag.
pub proof fn lemma_kacc_bits(b: u8)
    ensures
        ((!b & 63u8) & 1u8 != 0u8) == (b & 1u8 == 0u8),
        ((!b & 63u8) & 2u8 != 0u8) == (b & 2u8 == 0u8),
{
    assert(((!b & 63u8) & 1u8 != 0u8) == (b & 1u8 == 0u8) && ((!b & 63u8) & 2u8 != 0u8) == (b & 2u8
        == 0u8)) by (bit_vector);
}

/// `kbelow`'s bits name filled slots: `W` and `T` in particular.
pub proof fn lemma_kbelow_chosen(s: KState, tag: u8)
    requires
        kbelow(tag) & !kchosen(s) == 0u8,
    ensures
        kbelow(tag) & 1u8 != 0u8 ==> s.w.chosen,
        kbelow(tag) & 2u8 != 0u8 ==> s.t.chosen,
        kbelow(tag) & 4u8 != 0u8 ==> s.e1.chosen,
        kbelow(tag) & 8u8 != 0u8 ==> s.e2.chosen,
        kbelow(tag) & 16u8 != 0u8 ==> s.e3.chosen,
        kbelow(tag) & 32u8 != 0u8 ==> s.e4.chosen,
{
    let b = kbelow(tag);
    let c = kchosen(s);
    lemma_m6_bit6(s.w.chosen, s.t.chosen, s.e1.chosen, s.e2.chosen, s.e3.chosen, s.e4.chosen);
    assert(b & !c == 0u8 ==> (b & 1u8 != 0u8 ==> c & 1u8 != 0u8) && (b & 2u8 != 0u8 ==> c & 2u8
        != 0u8) && (b & 4u8 != 0u8 ==> c & 4u8 != 0u8) && (b & 8u8 != 0u8 ==> c & 8u8 != 0u8) && (b
        & 16u8 != 0u8 ==> c & 16u8 != 0u8) && (b & 32u8 != 0u8 ==> c & 32u8 != 0u8))
        by (bit_vector);
}

/// `m6`'s bits (the same as `watched_impl_m.rs`'s `lemma_m6_bit`, which is behind `cfg`).
pub proof fn lemma_m6_bit6(a: bool, b: bool, c: bool, d: bool, e: bool, f: bool)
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

// =============================================================================================
// Accesses
// =============================================================================================

/// `kapply`, slot by slot (a `Cell` slot sees no access).
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_kapply_shape(s: KState, local: u8, foreign: u8, wr: bool)
    ensures
        ({
            let r = kapply(s, local, foreign, wr);
            let ok = r.0 == WATCHED_OK;
            let c = s.cell;
            &&& r.0 == check_fn(s.w, s.w.chosen && local & 1 != 0 && c & 1 == 0, s.w.chosen
                && foreign & 1 != 0 && c & 1 == 0, wr)
            &&& r.1.w == step_fn(s.w, s.w.chosen && local & 1 != 0 && c & 1 == 0 && ok, s.w.chosen
                && foreign & 1 != 0 && c & 1 == 0 && ok, wr)
            &&& r.1.t == step_fn(s.t, s.t.chosen && local & 2 != 0 && c & 2 == 0 && ok, s.t.chosen
                && foreign & 2 != 0 && c & 2 == 0 && ok, wr)
            &&& r.1.e1 == step_fn(s.e1, s.e1.chosen && local & 4 != 0 && c & 4 == 0 && ok,
                s.e1.chosen && foreign & 4 != 0 && c & 4 == 0 && ok, wr)
            &&& r.1.e2 == step_fn(s.e2, s.e2.chosen && local & 8 != 0 && c & 8 == 0 && ok,
                s.e2.chosen && foreign & 8 != 0 && c & 8 == 0 && ok, wr)
            &&& r.1.e3 == step_fn(s.e3, s.e3.chosen && local & 16 != 0 && c & 16 == 0 && ok,
                s.e3.chosen && foreign & 16 != 0 && c & 16 == 0 && ok, wr)
            &&& r.1.e4 == step_fn(s.e4, s.e4.chosen && local & 32 != 0 && c & 32 == 0 && ok,
                s.e4.chosen && foreign & 32 != 0 && c & 32 == 0 && ok, wr)
            &&& r.1 == (KState { w: r.1.w, t: r.1.t, e1: r.1.e1, e2: r.1.e2, e3: r.1.e3, e4: r.1.e4,
                any_write: s.any_write || (wr && ok), ..s })
        }),
{
    let c = s.cell;
    lemma_mask_cell(local, c);
    lemma_mask_cell(foreign, c);
}

/// A mask without the `Cell` slots, bit by bit.
pub proof fn lemma_mask_cell(m: u8, c: u8)
    ensures
        ((m & !c) & 1 != 0) == (m & 1 != 0 && c & 1 == 0),
        ((m & !c) & 2 != 0) == (m & 2 != 0 && c & 2 == 0),
        ((m & !c) & 4 != 0) == (m & 4 != 0 && c & 4 == 0),
        ((m & !c) & 8 != 0) == (m & 8 != 0 && c & 8 == 0),
        ((m & !c) & 16 != 0) == (m & 16 != 0 && c & 16 == 0),
        ((m & !c) & 32 != 0) == (m & 32 != 0 && c & 32 == 0),
{
    assert(((m & !c) & 1 != 0) == (m & 1 != 0 && c & 1 == 0) && ((m & !c) & 2 != 0) == (m & 2 != 0
        && c & 2 == 0) && ((m & !c) & 4 != 0) == (m & 4 != 0 && c & 4 == 0) && ((m & !c) & 8 != 0)
        == (m & 8 != 0 && c & 8 == 0) && ((m & !c) & 16 != 0) == (m & 16 != 0 && c & 16 == 0) && ((m
        & !c) & 32 != 0) == (m & 32 != 0 && c & 32 == 0)) by (bit_vector);
}

/// `kapply` keeps the slots' tags.
pub proof fn lemma_kapply_same(s: KState, local: u8, foreign: u8, wr: bool)
    ensures
        ({
            let r = kapply(s, local, foreign, wr).1;
            &&& same_e(s.e1, r.e1) && same_e(s.e2, r.e2) && same_e(s.e3, r.e3) && same_e(s.e4, r.e4)
            &&& r.w.chosen == s.w.chosen && r.w.anc == s.w.anc && r.t.chosen == s.t.chosen
                && r.t.anc == s.t.anc
            &&& r.tree_count == s.tree_count && r.exposed_values == s.exposed_values
            &&& r.root_exposed == s.root_exposed && r.unknown_exposed == s.unknown_exposed
            &&& r.many_exposed == s.many_exposed
            &&& r.cell == s.cell && r.cexposed == s.cexposed
        }),
{
}

/// `kwrote` keeps the slots' tags.
pub proof fn lemma_kwrote_same(s: KState, wrote: bool)
    ensures
        ({
            let r = kwrote(s, wrote);
            &&& same_e(s.e1, r.e1) && same_e(s.e2, r.e2) && same_e(s.e3, r.e3) && same_e(s.e4, r.e4)
            &&& r.tree_count == s.tree_count && r.exposed_values == s.exposed_values
            &&& r.root_exposed == s.root_exposed && r.unknown_exposed == s.unknown_exposed
            &&& r.many_exposed == s.many_exposed
            &&& r.cell == s.cell && r.cexposed == s.cexposed
            &&& r.w == kwrote_slot(s.w, wrote) && r.t == kwrote_slot(s.t, wrote)
        }),
{
}

/// `kwrote`, slot by slot.
pub proof fn lemma_kwrote_shape(s: KState, wrote: bool)
    ensures
        kwrote(s, wrote) == (KState {
            w: kwrote_slot(s.w, wrote),
            t: kwrote_slot(s.t, wrote),
            e1: kwrote_slot(s.e1, wrote),
            e2: kwrote_slot(s.e2, wrote),
            e3: kwrote_slot(s.e3, wrote),
            e4: kwrote_slot(s.e4, wrote),
            ..s
        }),
{
}

/// `kaccess` for a known tag, without wildcard trees, is `kapply` and `kwrote`.
pub proof fn lemma_kaccess_main(s: KState, tag: u8, wr: bool)
    requires
        !s.lost,
        s.tree_count == 0,
        !s.exposed_values,
        tag <= 0xCDu8,
    ensures
        ({
            let b = kbelow(tag);
            let r = kapply(s, b, !b & 63u8, wr);
            kaccess(s, tag, wr, true) == (r.0, kwrote(r.1, r.0 == WATCHED_OK && wr))
        }),
{
    hide(kwild);
    hide(kapply);
    hide(kwrote);
    hide(ktree_slots);
    hide(ktree_of);
}

/// `kaccess` for a known tag, without wildcard trees: `W` and `T` take the access as local if
/// the tag is below them and foreign otherwise; the exposure slots keep their tags.
#[verifier::spinoff_prover]
pub proof fn lemma_kaccess_known(s: KState, tag: u8, wr: bool)
    requires
        !s.lost,
        s.tree_count == 0,
        !s.exposed_values,
        tag <= 0xCDu8,
        s.cell & 3u8 == 0u8,
    ensures
        ({
            let b = kbelow(tag);
            let lw = s.w.chosen && b & 1u8 != 0u8;
            let fw = s.w.chosen && b & 1u8 == 0u8;
            let lt = s.t.chosen && b & 2u8 != 0u8;
            let ft = s.t.chosen && b & 2u8 == 0u8;
            let r = kaccess(s, tag, wr, true);
            let ok = r.0 == WATCHED_OK;
            &&& r.0 == check_fn(s.w, lw, fw, wr)
            &&& r.1.w == kwrote_slot(step_fn(s.w, lw && ok, fw && ok, wr), ok && wr)
            &&& r.1.t == kwrote_slot(step_fn(s.t, lt && ok, ft && ok, wr), ok && wr)
            &&& same_rest(s, r.1)
        }),
{
    hide(kaccess);
    hide(kapply);
    hide(kwrote);
    hide(check_fn);
    hide(step_fn);
    hide(same_e);
    hide(kwrote_slot);
    let b = kbelow(tag);
    lemma_kaccess_main(s, tag, wr);
    lemma_kacc_bits(b);
    let c = s.cell;
    assert(c & 1u8 == 0u8 && c & 2u8 == 0u8) by (bit_vector)
        requires
            c & 3u8 == 0u8,
    ;
    let r = kapply(s, b, !b & 63u8, wr);
    let ok = r.0 == WATCHED_OK;
    lemma_kapply_shape(s, b, !b & 63u8, wr);
    lemma_kapply_same(s, b, !b & 63u8, wr);
    lemma_kwrote_same(r.1, ok && wr);
    assert(r.1.lost == s.lost) by {
        reveal(kapply);
    }
    assert(kwrote(r.1, ok && wr).lost == r.1.lost) by {
        reveal(kwrote);
    }
    lemma_same_e_trans(s.e1, r.1.e1, kwrote(r.1, ok && wr).e1);
    lemma_same_e_trans(s.e2, r.1.e2, kwrote(r.1, ok && wr).e2);
    lemma_same_e_trans(s.e3, r.1.e3, kwrote(r.1, ok && wr).e3);
    lemma_same_e_trans(s.e4, r.1.e4, kwrote(r.1, ok && wr).e4);
}

pub proof fn lemma_same_e_trans(x: WatchedSlot, y: WatchedSlot, z: WatchedSlot)
    requires
        same_e(x, y),
        same_e(y, z),
    ensures
        same_e(x, z),
{
}

/// `kaccess` for the unknown tag: unsupported.
pub proof fn lemma_kaccess_unknown(s: KState, wr: bool)
    requires
        ksinv(s),
    ensures
        kaccess(s, WATCHED_UNKNOWN_TAG, wr, true).0 == WATCHED_UNKNOWN,
{
    hide(kwild);
}

/// The slots of a state after an access with these kinds for `W` and `T`, as the views see
/// them.
#[verifier::spinoff_prover]
pub proof fn lemma_kviews_step(s: KState, s2: KState, lw: bool, fw: bool, lt: bool, ft: bool,
    wr: bool, m1: WMon, m2: WMon)
    requires
        ksinv(s),
        !(lw && fw),
        !(lt && ft),
        s.w.chosen || (!lw && !fw),
        s.t.chosen || (!lt && !ft),
        check_fn(s.w, lw, fw, wr) == WATCHED_OK,
        check_fn(s.t, lt, ft, wr) == WATCHED_OK,
        slot_node(s2.w) == slot_node(step_fn(s.w, lw, fw, wr)),
        slot_node(s2.t) == slot_node(step_fn(s.t, lt, ft, wr)),
        s2.w == (WatchedSlot { since_write: s2.w.since_write, ..step_fn(s.w, lw, fw, wr) }),
        s2.t == (WatchedSlot { since_write: s2.t.since_write, ..step_fn(s.t, lt, ft, wr) }),
        !s.w.chosen ==> s2.w == s.w,
        !s.t.chosen ==> s2.t == s.t,
        same_rest(s, s2),
        s.w.anc & 2u8 != 0u8 && s.w.chosen ==> (lw ==> lt) && (ft ==> fw),
        s.t.anc & 1u8 != 0u8 && s.t.chosen ==> (lt ==> lw) && (fw ==> ft),
        m1 == (WMon {
            w: match wview(s.w) {
                Some(n) => Some(kstep(n, kind_of(lw, fw), wr)->Some_0),
                None => None,
            },
            t: t_after(tview(s.t), lt, wr),
            ..kview_wt(s)
        }),
        m2 == (WMon {
            w: match wview(s.t) {
                Some(n) => Some(kstep(n, kind_of(lt, ft), wr)->Some_0),
                None => None,
            },
            t: t_after(tview(s.w), lw, wr),
            ..kview_tw(s)
        }),
    ensures
        ksinv(s2),
        kview_wt(s2) == m1,
        kview_tw(s2) == m2,
        same_wt_k(s, s2),
{
    if s.w.chosen {
        lemma_slot_step(s.w, lw, fw, wr);
        lemma_slot_keep(s.w, lw, fw, wr);
        if s.w.protected {
            lemma_slot_summ(s.w, lw, fw, wr);
        }
    }
    if s.t.chosen {
        lemma_slot_step(s.t, lt, ft, wr);
        lemma_slot_keep(s.t, lt, ft, wr);
        if s.t.protected {
            lemma_slot_summ(s.t, lt, ft, wr);
        }
    }
    if s.w.chosen && s.w.anc & 2u8 != 0u8 && s.w.protected {
        lemma_anc_ok_step(slot_node(s.w), slot_node(s.t), kind_of(lw, fw), kind_of(lt, ft), wr);
    }
    if s.t.chosen && s.t.anc & 1u8 != 0u8 && s.t.protected {
        lemma_anc_ok_step(slot_node(s.t), slot_node(s.w), kind_of(lt, ft), kind_of(lw, fw), wr);
    }
    assert(same_wt_k(s, s2));
    lemma_kchosen_same(s, s2);
}

/// An access through a known tag, on the state: the code's verdict is the first view's, and
/// both views step as the watched monitor does.
#[verifier::spinoff_prover]
pub proof fn lemma_kc_access_known(s: KState, tag: u8, wr: bool)
    requires
        ksinv(s),
        ktag_inv(s, tag),
    ensures
        ({
            let r = kaccess(s, tag, wr, true);
            let o1 = wm_access(kview_wt(s), WPtr::Bits(kbits_of(tag, 1u8, 2u8)), wr);
            let o2 = wm_access(kview_tw(s), WPtr::Bits(kbits_of(tag, 2u8, 1u8)), wr);
            &&& same_out(r.0, o1)
            &&& !(o1 is Unsup)
            &&& !(o2 is Unsup)
            &&& o1 is Ok ==> (r.1.w.protected && r.1.w.strong && r.1.w.initialized) == (
                o1->Ok_0.w is Some && strong_init(o1->Ok_0.w->Some_0))
            &&& o1 is Ok && o2 is Ok ==> {
                &&& ksinv(r.1)
                &&& kview_wt(r.1) == o1->Ok_0
                &&& kview_tw(r.1) == o2->Ok_0
                &&& same_wt_k(s, r.1)
                &&& !wr ==> kread_mark(r.1, tag)
            }
        }),
{
    hide(kaccess);
    let b1 = kbits_of(tag, 1u8, 2u8);
    let b2 = kbits_of(tag, 2u8, 1u8);
    let b = kbelow(tag);
    let lw = s.w.chosen && b & 1u8 != 0u8;
    let fw = s.w.chosen && b & 1u8 == 0u8;
    let lt = s.t.chosen && b & 2u8 != 0u8;
    let ft = s.t.chosen && b & 2u8 == 0u8;
    lemma_kaccess_known(s, tag, wr);
    lemma_kbelow_chosen(s, tag);
    let r = kaccess(s, tag, wr, true);
    assert(!s.w.chosen ==> r.1.w == s.w);
    assert(!s.t.chosen ==> r.1.t == s.t);
    lemma_wm_access_bits(kview_wt(s), b1, wr);
    lemma_wm_access_bits(kview_tw(s), b2, wr);
    if s.w.chosen {
        lemma_slot_check(s.w, lw, fw, wr);
    } else {
        lemma_slot_none(s.w, wr);
    }
    if s.t.chosen {
        lemma_slot_check(s.t, lt, ft, wr);
    } else {
        lemma_slot_none(s.t, wr);
    }
    let o1 = wm_access(kview_wt(s), WPtr::Bits(b1), wr);
    let o2 = wm_access(kview_tw(s), WPtr::Bits(b2), wr);
    assert(same_out(r.0, o1));
    if o1 is Ok && s.w.chosen {
        lemma_slot_step(s.w, lw, fw, wr);
        lemma_slot_keep(s.w, lw, fw, wr);
        assert(o1->Ok_0.w == Some(slot_node(r.1.w)));
    }
    if o1 is Ok && o2 is Ok {
        assert(r.0 == WATCHED_OK);
        assert(check_fn(s.t, lt, ft, wr) == WATCHED_OK);
        lemma_kviews_step(s, r.1, lw, fw, lt, ft, wr, o1->Ok_0, o2->Ok_0);
        if s.w.chosen {
            lemma_slot_keep(s.w, lw, fw, wr);
        }
        if s.t.chosen {
            lemma_slot_keep(s.t, lt, ft, wr);
        }
    }
}

/// An access: the code's verdict is the first view's, and both views step as the watched
/// monitor does.
pub proof fn lemma_kc_access(d: KDrv, d1: WDrv, d2: WDrv, p: TPtr, wr: bool)
    requires
        kirel(d, d1, d2),
        !(p is Int),
    ensures
        ({
            let r = kaccess(d.s, kitag(d, p), wr, true);
            let o1 = wm_access(d1.m, wptr(d1, p), wr);
            let o2 = wm_access(d2.m, wptr(d2, p), wr);
            &&& same_out(r.0, o1)
            &&& (o2 is Unsup) == (o1 is Unsup)
            &&& o1 is Ok ==> (r.1.w.protected && r.1.w.strong && r.1.w.initialized) == (
                o1->Ok_0.w is Some && strong_init(o1->Ok_0.w->Some_0))
            &&& o1 is Ok && o2 is Ok ==> kirel(KDrv { s: r.1, ..d }, WDrv { m: o1->Ok_0, ..d1 },
                WDrv { m: o2->Ok_0, ..d2 })
            &&& o1 is Ok && o2 is Ok && !wr ==> kread_mark(r.1, kitag(d, p))
        }),
{
    hide(kaccess);
    hide(wm_access);
    reveal(kirel);
    let s = d.s;
    let tag = kitag(d, p);
    if p is Tag && p->Tag_0 < d.tags.len() {
        let e = p->Tag_0 as int;
        assert(tag == d.tags[e]);
        assert(ktag_inv(s, tag));
        assert(wptr(d1, p) == WPtr::Bits(kbits_of(tag, 1u8, 2u8)));
        assert(wptr(d2, p) == WPtr::Bits(kbits_of(tag, 2u8, 1u8)));
        lemma_kc_access_known(s, tag, wr);
        let r = kaccess(s, tag, wr, true);
        let o1 = wm_access(d1.m, wptr(d1, p), wr);
        let o2 = wm_access(d2.m, wptr(d2, p), wr);
        if o1 is Ok && o2 is Ok {
            assert forall|i: int| #![trigger d.tags[i]] 0 <= i < d.tags.len() implies {
                &&& ktag_inv(r.1, d.tags[i])
                &&& kis_w(r.1, d.tags[i]) == kis_w(s, d.tags[i])
                &&& kis_t(r.1, d.tags[i]) == kis_t(s, d.tags[i])
            } by {
                lemma_same_wt_k(s, r.1, d.tags[i]);
            }
            assert(kirel(KDrv { s: r.1, ..d }, WDrv { m: o1->Ok_0, ..d1 }, WDrv { m: o2->Ok_0,
                ..d2 }));
        }
    } else {
        assert(tag == WATCHED_UNKNOWN_TAG);
        assert(wptr(d1, p) == WPtr::Unknown);
        assert(wptr(d2, p) == WPtr::Unknown);
        reveal(wm_access);
        lemma_kaccess_unknown(s, wr);
    }
}

// =============================================================================================
// Retags
// =============================================================================================

/// The masks of a fill.
pub proof fn lemma_kfill_bits(b: u8, c: u8, picked: u8, bit: u8)
    requires
        b & !c == 0u8,
        picked & c == 0u8,
        c & bit == 0u8,
        picked & bit != 0u8,
    ensures
        (b | picked) & !(c | picked) == 0u8,
        (b | picked) & bit != 0u8,
{
    assert((b | picked) & !(c | picked) == 0u8 && (b | picked) & bit != 0u8) by (bit_vector)
        requires
            b & !c == 0u8,
            picked & c == 0u8,
            c & bit == 0u8,
            picked & bit != 0u8,
    ;
}

/// An old slot's ancestors stay below the filled slots, and miss the new slot.
pub proof fn lemma_kfill_old(x: u8, c: u8, picked: u8)
    requires
        x & !c == 0u8,
        picked & c == 0u8,
    ensures
        x & !(c | picked) == 0u8,
        x & picked == 0u8,
{
    assert(x & !(c | picked) == 0u8 && x & picked == 0u8) by (bit_vector)
        requires
            x & !c == 0u8,
            picked & c == 0u8,
    ;
}

/// `m6` of two disjunctions.
pub proof fn lemma_m6_or(a0: bool, a1: bool, a2: bool, a3: bool, a4: bool, a5: bool, b0: bool,
    b1: bool, b2: bool, b3: bool, b4: bool, b5: bool)
    ensures
        m6(a0 || b0, a1 || b1, a2 || b2, a3 || b3, a4 || b4, a5 || b5) == m6(a0, a1, a2, a3, a4, a5)
            | m6(b0, b1, b2, b3, b4, b5),
{
    let x0: u8 = if a0 { 1u8 } else { 0u8 };
    let x1: u8 = if a1 { 2u8 } else { 0u8 };
    let x2: u8 = if a2 { 4u8 } else { 0u8 };
    let x3: u8 = if a3 { 8u8 } else { 0u8 };
    let x4: u8 = if a4 { 16u8 } else { 0u8 };
    let x5: u8 = if a5 { 32u8 } else { 0u8 };
    let y0: u8 = if b0 { 1u8 } else { 0u8 };
    let y1: u8 = if b1 { 2u8 } else { 0u8 };
    let y2: u8 = if b2 { 4u8 } else { 0u8 };
    let y3: u8 = if b3 { 8u8 } else { 0u8 };
    let y4: u8 = if b4 { 16u8 } else { 0u8 };
    let y5: u8 = if b5 { 32u8 } else { 0u8 };
    assert((x0 | y0) | (x1 | y1) | (x2 | y2) | (x3 | y3) | (x4 | y4) | (x5 | y5) == (x0 | x1 | x2
        | x3 | x4 | x5) | (y0 | y1 | y2 | y3 | y4 | y5)) by (bit_vector);
    assert((if a0 || b0 { 1u8 } else { 0u8 }) == (x0 | y0)) by {
        assert((0u8 | 0u8) == 0u8 && (1u8 | 0u8) == 1u8 && (0u8 | 1u8) == 1u8 && (1u8 | 1u8) == 1u8)
            by (bit_vector);
    }
    assert((if a1 || b1 { 2u8 } else { 0u8 }) == (x1 | y1)) by {
        assert((0u8 | 0u8) == 0u8 && (2u8 | 0u8) == 2u8 && (0u8 | 2u8) == 2u8 && (2u8 | 2u8) == 2u8)
            by (bit_vector);
    }
    assert((if a2 || b2 { 4u8 } else { 0u8 }) == (x2 | y2)) by {
        assert((0u8 | 0u8) == 0u8 && (4u8 | 0u8) == 4u8 && (0u8 | 4u8) == 4u8 && (4u8 | 4u8) == 4u8)
            by (bit_vector);
    }
    assert((if a3 || b3 { 8u8 } else { 0u8 }) == (x3 | y3)) by {
        assert((0u8 | 0u8) == 0u8 && (8u8 | 0u8) == 8u8 && (0u8 | 8u8) == 8u8 && (8u8 | 8u8) == 8u8)
            by (bit_vector);
    }
    assert((if a4 || b4 { 16u8 } else { 0u8 }) == (x4 | y4)) by {
        assert((0u8 | 0u8) == 0u8 && (16u8 | 0u8) == 16u8 && (0u8 | 16u8) == 16u8 && (16u8 | 16u8)
            == 16u8) by (bit_vector);
    }
    assert((if a5 || b5 { 32u8 } else { 0u8 }) == (x5 | y5)) by {
        assert((0u8 | 0u8) == 0u8 && (32u8 | 0u8) == 32u8 && (0u8 | 32u8) == 32u8 && (32u8 | 32u8)
            == 32u8) by (bit_vector);
    }
}

/// The plan of a retag from a known tag, without wildcard trees.
#[verifier::spinoff_prover]
pub proof fn lemma_knb_plan_known(s0: KState, tag: u8, g: Retag, ch: u8)
    requires
        ksinv(s0),
        ktag_inv(s0, tag),
    ensures
        ({
            let pl = knb_plan(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared,
                g.is_protected, ch, true);
            let b = kbelow(tag);
            &&& !pl.wild && !pl.other && !pl.unknown && !pl.new_tree && !pl.tree_full && !pl.grow
            &&& pl.tree == 0 && pl.below == b
            &&& pl.interior == g_interior(g)
            &&& pl.is_cell == new_is_cell(g)
            &&& pl.fresh
            &&& pl.fresh_ref == !new_is_cell(g)
            &&& pl.pick_w == (!new_is_cell(g) && ch == WATCHED_W && !s0.w.chosen)
            &&& pl.pick_t == (!new_is_cell(g) && ch == WATCHED_T && !s0.t.chosen && g.is_protected)
            &&& pl.pick_e1 ==> !s0.e1.chosen && ch == 2
            &&& pl.pick_e2 ==> !s0.e2.chosen && ch == 3
            &&& pl.pick_e3 ==> !s0.e3.chosen && ch == 4
            &&& pl.pick_e4 ==> !s0.e4.chosen && ch == 5
            &&& pl.picked == m6(pl.pick_w, pl.pick_t, pl.pick_e1, pl.pick_e2, pl.pick_e3,
                pl.pick_e4)
            &&& pl.anc == b | pl.picked
        }),
{
    hide(kchosen);
    hide(m6);
}

/// Two `m6` masks of disjoint conditions do not meet.
pub proof fn lemma_m6_disj(a0: bool, a1: bool, a2: bool, a3: bool, a4: bool, a5: bool, b0: bool,
    b1: bool, b2: bool, b3: bool, b4: bool, b5: bool)
    requires
        !(a0 && b0) && !(a1 && b1) && !(a2 && b2) && !(a3 && b3) && !(a4 && b4) && !(a5 && b5),
    ensures
        m6(a0, a1, a2, a3, a4, a5) & m6(b0, b1, b2, b3, b4, b5) == 0u8,
{
    let x0: u8 = if a0 { 1u8 } else { 0u8 };
    let x1: u8 = if a1 { 2u8 } else { 0u8 };
    let x2: u8 = if a2 { 4u8 } else { 0u8 };
    let x3: u8 = if a3 { 8u8 } else { 0u8 };
    let x4: u8 = if a4 { 16u8 } else { 0u8 };
    let x5: u8 = if a5 { 32u8 } else { 0u8 };
    let y0: u8 = if b0 { 1u8 } else { 0u8 };
    let y1: u8 = if b1 { 2u8 } else { 0u8 };
    let y2: u8 = if b2 { 4u8 } else { 0u8 };
    let y3: u8 = if b3 { 8u8 } else { 0u8 };
    let y4: u8 = if b4 { 16u8 } else { 0u8 };
    let y5: u8 = if b5 { 32u8 } else { 0u8 };
    assert((x0 | x1 | x2 | x3 | x4 | x5) & (y0 | y1 | y2 | y3 | y4 | y5) == 0u8) by (bit_vector)
        requires
            x0 == 0 || x0 == 1,
            x1 == 0 || x1 == 2,
            x2 == 0 || x2 == 4,
            x3 == 0 || x3 == 8,
            x4 == 0 || x4 == 16,
            x5 == 0 || x5 == 32,
            y0 == 0 || y0 == 1,
            y1 == 0 || y1 == 2,
            y2 == 0 || y2 == 4,
            y3 == 0 || y3 == 8,
            y4 == 0 || y4 == 16,
            y5 == 0 || y5 == 32,
            x0 == 0 || y0 == 0,
            x1 == 0 || y1 == 0,
            x2 == 0 || y2 == 0,
            x3 == 0 || y3 == 0,
            x4 == 0 || y4 == 0,
            x5 == 0 || y5 == 0,
    ;
}

/// Ancestors inside the filled slots differ from ancestors that have an unfilled slot.
pub proof fn lemma_kdist_bits(x: u8, c: u8, y: u8, bit: u8)
    requires
        x & !c == 0u8,
        c & bit == 0u8,
        y & bit != 0u8,
    ensures
        x != y,
        x & bit == 0u8,
{
    assert(x != y && x & bit == 0u8) by (bit_vector)
        requires
            x & !c == 0u8,
            c & bit == 0u8,
            y & bit != 0u8,
    ;
}

/// A fill of one slot.
pub proof fn lemma_kfill_slot(x0: WatchedSlot, x: WatchedSlot, pick: bool, anc: u8, g: Retag,
    after: bool)
    requires
        x == fill_fn(x0, pick, anc, 0u8, g.covers && !new_is_cell(g), g_interior(g), g.is_shared
            && !new_is_cell(g), g.is_protected && !new_is_cell(g), g.is_strong, after),
    ensures
        knb_slot_ok(x0, x, pick, anc, g),
{
    if pick && !new_is_cell(g) {
        lemma_slot_fill(x0, g, anc, 0u8, after);
    } else if pick {
        reveal(fill_fn);
    } else {
        lemma_slot_nofill(x0, anc, 0u8, g.covers && !new_is_cell(g), g_interior(g), g.is_shared
            && !new_is_cell(g), g.is_protected && !new_is_cell(g), g.is_strong, after);
    }
}

/// The state after a retag from a known tag, without wildcard trees.
pub proof fn lemma_knb_state_known(s0: KState, tag: u8, g: Retag, ch: u8)
    requires
        ksinv(s0),
        ktag_inv(s0, tag),
    ensures
        ({
            let pl = knb_plan(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared,
                g.is_protected, ch, true);
            let a = s0.any_write;
            let c = new_is_cell(g);
            let cv = g.covers && !c;
            let sh = g.is_shared && !c;
            let pr = g.is_protected && !c;
            let cell_m = if c { 0xFFu8 } else { 0u8 };
            knb_state(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
                g.is_strong, ch, true) == KState {
                w: fill_fn(s0.w, pl.pick_w, pl.anc, 0u8, cv, g_interior(g), sh, pr, g.is_strong, a),
                t: fill_fn(s0.t, pl.pick_t, pl.anc, 0u8, cv, g_interior(g), sh, pr, g.is_strong, a),
                e1: fill_fn(s0.e1, pl.pick_e1, pl.anc, 0u8, cv, g_interior(g), sh, pr, g.is_strong,
                    a),
                e2: fill_fn(s0.e2, pl.pick_e2, pl.anc, 0u8, cv, g_interior(g), sh, pr, g.is_strong,
                    a),
                e3: fill_fn(s0.e3, pl.pick_e3, pl.anc, 0u8, cv, g_interior(g), sh, pr, g.is_strong,
                    a),
                e4: fill_fn(s0.e4, pl.pick_e4, pl.anc, 0u8, cv, g_interior(g), sh, pr, g.is_strong,
                    a),
                cell: (pl.picked & cell_m) | (!pl.picked & s0.cell),
                cexposed: s0.cexposed & !pl.picked,
                ..s0
            }
        }),
{
    hide(knb_plan);
    lemma_knb_plan_known(s0, tag, g, ch);
}

/// A retag fills a slot only with a reference that is not a `Cell`.
pub proof fn lemma_knb_pick_fresh(s0: KState, tag: u8, g: Retag, ch: u8)
    ensures
        ({
            let pl = knb_plan(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared,
                g.is_protected, ch, true);
            &&& pl.pick_w ==> !new_is_cell(g)
            &&& pl.pick_t ==> !new_is_cell(g)
        }),
{
}

/// One slot after a retag from a known tag.
pub open spec fn knb_slot_ok(x0: WatchedSlot, x: WatchedSlot, pick: bool, anc: u8, g: Retag)
    -> bool {
    &&& pick && !new_is_cell(g) ==> slot_node(x) == new_wnode(g) && slot_ok(x) && x.protected
        == g.is_protected
    &&& pick ==> x.chosen && x.anc == anc && x.tree == 0 && !x.exposed
    &&& !pick ==> x == x0
}

/// The slots after a retag from a known tag.
pub open spec fn knb_slots_ok(s0: KState, s: KState, pl: KNbPlan, g: Retag) -> bool {
    &&& knb_slot_ok(s0.w, s.w, pl.pick_w, pl.anc, g)
    &&& knb_slot_ok(s0.t, s.t, pl.pick_t, pl.anc, g)
    &&& knb_slot_ok(s0.e1, s.e1, pl.pick_e1, pl.anc, g)
    &&& knb_slot_ok(s0.e2, s.e2, pl.pick_e2, pl.anc, g)
    &&& knb_slot_ok(s0.e3, s.e3, pl.pick_e3, pl.anc, g)
    &&& knb_slot_ok(s0.e4, s.e4, pl.pick_e4, pl.anc, g)
    &&& s == KState {
        w: s.w,
        t: s.t,
        e1: s.e1,
        e2: s.e2,
        e3: s.e3,
        e4: s.e4,
        cell: s.cell,
        cexposed: s.cexposed,
        ..s0
    }
    &&& s.cell & 3u8 == s0.cell & 3u8
    &&& s.cell == (pl.picked & (if new_is_cell(g) { 0xFFu8 } else { 0u8 })) | (!pl.picked & s0.cell)
    &&& s.cexposed == s0.cexposed & !pl.picked
}

/// The pick of slot `j`.
pub open spec fn kpick(pl: KNbPlan, j: int) -> bool {
    if j == 0 {
        pl.pick_w
    } else if j == 1 {
        pl.pick_t
    } else if j == 2 {
        pl.pick_e1
    } else if j == 3 {
        pl.pick_e2
    } else if j == 4 {
        pl.pick_e3
    } else {
        pl.pick_e4
    }
}

/// Slot `j` after a retag from a known tag.
#[verifier::spinoff_prover]
pub proof fn lemma_knb_slot_j(s0: KState, s: KState, tag: u8, g: Retag, ch: u8, j: int)
    requires
        ksinv(s0),
        ktag_inv(s0, tag),
        s == knb_state(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
            g.is_strong, ch, true),
        0 <= j < 6,
    ensures
        ({
            let pl = knb_plan(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared,
                g.is_protected, ch, true);
            knb_slot_ok(kslot(s0, j), kslot(s, j), kpick(pl, j), pl.anc, g)
        }),
{
    hide(knb_plan);
    hide(knb_state);
    hide(ksinv);
    hide(ktag_inv);
    hide(g_interior);
    hide(knb_slot_ok);
    hide(new_is_cell);
    lemma_knb_pick_fresh(s0, tag, g, ch);
    lemma_knb_state_known(s0, tag, g, ch);
    let pl = knb_plan(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        ch, true);
    lemma_kfill_slot(kslot(s0, j), kslot(s, j), kpick(pl, j), pl.anc, g, s0.any_write);
    reveal(knb_slot_ok);
}

/// The slots after a retag from a known tag.
#[verifier::spinoff_prover]
pub proof fn lemma_knb_slots(s0: KState, s: KState, tag: u8, g: Retag, ch: u8)
    requires
        ksinv(s0),
        ktag_inv(s0, tag),
        s == knb_state(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
            g.is_strong, ch, true),
    ensures
        knb_slots_ok(s0, s, knb_plan(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared,
            g.is_protected, ch, true), g),
{
    hide(knb_plan);
    hide(knb_state);
    hide(knb_slot_ok);
    hide(ksinv);
    hide(ktag_inv);
    lemma_knb_slot_j(s0, s, tag, g, ch, 0);
    lemma_knb_slot_j(s0, s, tag, g, ch, 1);
    lemma_knb_slot_j(s0, s, tag, g, ch, 2);
    lemma_knb_slot_j(s0, s, tag, g, ch, 3);
    lemma_knb_slot_j(s0, s, tag, g, ch, 4);
    lemma_knb_slot_j(s0, s, tag, g, ch, 5);
    lemma_knb_state_known(s0, tag, g, ch);
    // `W` and `T` never hold a `Cell`.
    lemma_knb_plan_known(s0, tag, g, ch);
    lemma_knb_pick_fresh(s0, tag, g, ch);
    let pl = knb_plan(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        ch, true);
    lemma_m6_bit6(pl.pick_w, pl.pick_t, pl.pick_e1, pl.pick_e2, pl.pick_e3, pl.pick_e4);
    reveal(ksinv);
    let pk = pl.picked;
    let cm: u8 = if new_is_cell(g) { 0xFFu8 } else { 0u8 };
    let c0 = s0.cell;
    assert(((pk & cm) | (!pk & c0)) & 3u8 == c0 & 3u8) by (bit_vector)
        requires
            c0 & 3u8 == 0u8,
            cm == 0xFFu8 ==> pk & 1u8 == 0u8 && pk & 2u8 == 0u8,
            cm == 0u8 || cm == 0xFFu8,
    ;
}

/// The filled slots after a retag.
pub proof fn lemma_knb_chosen(s0: KState, s: KState, pl: KNbPlan)
    requires
        pl.picked == m6(pl.pick_w, pl.pick_t, pl.pick_e1, pl.pick_e2, pl.pick_e3, pl.pick_e4),
        s.w.chosen == (s0.w.chosen || pl.pick_w) && s.t.chosen == (s0.t.chosen || pl.pick_t),
        s.e1.chosen == (s0.e1.chosen || pl.pick_e1) && s.e2.chosen == (s0.e2.chosen
            || pl.pick_e2),
        s.e3.chosen == (s0.e3.chosen || pl.pick_e3) && s.e4.chosen == (s0.e4.chosen
            || pl.pick_e4),
        pl.pick_w ==> !s0.w.chosen,
        pl.pick_t ==> !s0.t.chosen,
        pl.pick_e1 ==> !s0.e1.chosen,
        pl.pick_e2 ==> !s0.e2.chosen,
        pl.pick_e3 ==> !s0.e3.chosen,
        pl.pick_e4 ==> !s0.e4.chosen,
    ensures
        kchosen(s) == kchosen(s0) | pl.picked,
        pl.picked & kchosen(s0) == 0u8,
        (pl.picked & 1u8 != 0u8) == pl.pick_w && (pl.picked & 2u8 != 0u8) == pl.pick_t,
        (pl.picked & 4u8 != 0u8) == pl.pick_e1 && (pl.picked & 8u8 != 0u8) == pl.pick_e2,
        (pl.picked & 16u8 != 0u8) == pl.pick_e3 && (pl.picked & 32u8 != 0u8) == pl.pick_e4,
        (kchosen(s0) & 1u8 != 0u8) == s0.w.chosen && (kchosen(s0) & 2u8 != 0u8) == s0.t.chosen,
        (kchosen(s0) & 4u8 != 0u8) == s0.e1.chosen && (kchosen(s0) & 8u8 != 0u8) == s0.e2.chosen,
        (kchosen(s0) & 16u8 != 0u8) == s0.e3.chosen && (kchosen(s0) & 32u8 != 0u8)
            == s0.e4.chosen,
{
    lemma_m6_bit6(s0.w.chosen, s0.t.chosen, s0.e1.chosen, s0.e2.chosen, s0.e3.chosen,
        s0.e4.chosen);
    lemma_m6_bit6(pl.pick_w, pl.pick_t, pl.pick_e1, pl.pick_e2, pl.pick_e3, pl.pick_e4);
    lemma_m6_or(s0.w.chosen, s0.t.chosen, s0.e1.chosen, s0.e2.chosen, s0.e3.chosen, s0.e4.chosen,
        pl.pick_w, pl.pick_t, pl.pick_e1, pl.pick_e2, pl.pick_e3, pl.pick_e4);
    lemma_m6_disj(pl.pick_w, pl.pick_t, pl.pick_e1, pl.pick_e2, pl.pick_e3, pl.pick_e4,
        s0.w.chosen, s0.t.chosen, s0.e1.chosen, s0.e2.chosen, s0.e3.chosen, s0.e4.chosen);
}

/// One slot's ancestors after a fill.
pub proof fn lemma_knb_anc_slot(x0: WatchedSlot, x: WatchedSlot, pick: bool, bit: u8, b: u8,
    anc: u8, c0: u8, picked: u8)
    requires
        kanc_ok(x0, bit, c0),
        pick ==> x.chosen && x.anc == anc && anc == b | picked && picked & bit != 0u8 && c0 & bit
            == 0u8,
        !pick ==> x == x0,
        b & !c0 == 0u8,
        picked & c0 == 0u8,
    ensures
        kanc_ok(x, bit, c0 | picked),
{
    if pick {
        lemma_kfill_bits(b, c0, picked, bit);
    } else if x0.chosen {
        lemma_kfill_old(x0.anc, c0, picked);
        let a = x0.anc;
        assert(a & bit != 0u8 && a & !(c0 | picked) == 0u8);
    }
}

/// `W`'s (or `T`'s) ancestors stay distinct from every other slot's after a fill.
pub proof fn lemma_knb_dist_slot(x0: WatchedSlot, x: WatchedSlot, px: bool, bx: u8, y0: WatchedSlot,
    y: WatchedSlot, py: bool, by: u8, c0: u8, anc: u8)
    requires
        kdist(x0, y0),
        kanc_ok(x0, bx, c0),
        kanc_ok(y0, by, c0),
        !(px && py),
        px ==> x.chosen && x.anc == anc && anc & bx != 0u8 && c0 & bx == 0u8 && !x0.chosen,
        py ==> y.chosen && y.anc == anc && anc & by != 0u8 && c0 & by == 0u8 && !y0.chosen,
        !px ==> x == x0,
        !py ==> y == y0,
    ensures
        kdist(x, y),
{
    if px && y0.chosen {
        lemma_kdist_bits(y0.anc, c0, anc, bx);
    }
    if py && x0.chosen {
        lemma_kdist_bits(x0.anc, c0, anc, by);
    }
}

/// The new state's invariants and views, for a retag from a known tag.
#[verifier::spinoff_prover]
pub proof fn lemma_knb_new_state(s0: KState, s: KState, tag: u8, g: Retag, ch: u8)
    requires
        ksinv(s0),
        ktag_inv(s0, tag),
        s == knb_state(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
            g.is_strong, ch, true),
        g.covers && !new_is_cell(g) ==> kread_mark(s0, tag),
    ensures
        ({
            let pl = knb_plan(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared,
                g.is_protected, ch, true);
            let mb1 = wm_pick(kview_wt(s0), kbits_of(tag, 1u8, 2u8), g, pl.pick_w, pl.pick_t);
            let mb2 = wm_pick(kview_tw(s0), kbits_of(tag, 2u8, 1u8), g, pl.pick_t, pl.pick_w);
            &&& ksinv(s)
            &&& kview_wt(s) == mb1.0
            &&& kview_tw(s) == mb2.0
            &&& kchosen(s) == kchosen(s0) | pl.picked
            &&& pl.picked & kchosen(s0) == 0u8
            &&& knb_slots_ok(s0, s, pl, g)
        }),
{
    hide(knb_plan);
    hide(knb_state);
    hide(m6);
    hide(kchosen);
    hide(knb_slots_ok);
    lemma_knb_plan_known(s0, tag, g, ch);
    lemma_knb_slots(s0, s, tag, g, ch);
    let pl = knb_plan(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        ch, true);
    reveal(knb_slots_ok);
    lemma_knb_chosen(s0, s, pl);
    let b = kbelow(tag);
    let c0 = kchosen(s0);
    let picked = pl.picked;
    let anc = pl.anc;
    lemma_kbelow_chosen(s0, tag);
    lemma_knb_anc_slot(s0.w, s.w, pl.pick_w, 1u8, b, anc, c0, picked);
    lemma_knb_anc_slot(s0.t, s.t, pl.pick_t, 2u8, b, anc, c0, picked);
    lemma_knb_anc_slot(s0.e1, s.e1, pl.pick_e1, 4u8, b, anc, c0, picked);
    lemma_knb_anc_slot(s0.e2, s.e2, pl.pick_e2, 8u8, b, anc, c0, picked);
    lemma_knb_anc_slot(s0.e3, s.e3, pl.pick_e3, 16u8, b, anc, c0, picked);
    lemma_knb_anc_slot(s0.e4, s.e4, pl.pick_e4, 32u8, b, anc, c0, picked);
    let ap = anc;
    assert(ap & 1u8 != 0u8 ==> ap & 1u8 != 0u8);
    assert((anc & 1u8 != 0u8) == (b & 1u8 != 0u8 || picked & 1u8 != 0u8) && (anc & 2u8 != 0u8) == (
    b & 2u8 != 0u8 || picked & 2u8 != 0u8) && (anc & 4u8 != 0u8) == (b & 4u8 != 0u8 || picked & 4u8
        != 0u8) && (anc & 8u8 != 0u8) == (b & 8u8 != 0u8 || picked & 8u8 != 0u8) && (anc & 16u8
        != 0u8) == (b & 16u8 != 0u8 || picked & 16u8 != 0u8) && (anc & 32u8 != 0u8) == (b & 32u8
        != 0u8 || picked & 32u8 != 0u8)) by (bit_vector)
        requires
            anc == b | picked,
    ;
    lemma_knb_dist_slot(s0.w, s.w, pl.pick_w, 1u8, s0.t, s.t, pl.pick_t, 2u8, c0, anc);
    lemma_knb_dist_slot(s0.w, s.w, pl.pick_w, 1u8, s0.e1, s.e1, pl.pick_e1, 4u8, c0, anc);
    lemma_knb_dist_slot(s0.w, s.w, pl.pick_w, 1u8, s0.e2, s.e2, pl.pick_e2, 8u8, c0, anc);
    lemma_knb_dist_slot(s0.w, s.w, pl.pick_w, 1u8, s0.e3, s.e3, pl.pick_e3, 16u8, c0, anc);
    lemma_knb_dist_slot(s0.w, s.w, pl.pick_w, 1u8, s0.e4, s.e4, pl.pick_e4, 32u8, c0, anc);
    lemma_knb_dist_slot(s0.t, s.t, pl.pick_t, 2u8, s0.e1, s.e1, pl.pick_e1, 4u8, c0, anc);
    lemma_knb_dist_slot(s0.t, s.t, pl.pick_t, 2u8, s0.e2, s.e2, pl.pick_e2, 8u8, c0, anc);
    lemma_knb_dist_slot(s0.t, s.t, pl.pick_t, 2u8, s0.e3, s.e3, pl.pick_e3, 16u8, c0, anc);
    lemma_knb_dist_slot(s0.t, s.t, pl.pick_t, 2u8, s0.e4, s.e4, pl.pick_e4, 32u8, c0, anc);
    if pl.pick_w {
        // `T`'s ancestors are filled slots, and `W` was not.
        if s0.t.chosen {
            lemma_kdist_bits(s0.t.anc, c0, anc, 1u8);
        }
    }
    if pl.pick_t {
        if s0.w.chosen {
            lemma_kdist_bits(s0.w.anc, c0, anc, 2u8);
        }
    }
    // The `Cell` exposures stay on filled slots.
    let x0 = s0.cexposed;
    assert((x0 & !picked) & !(c0 | picked) == 0u8 && x0 & !picked == x0) by (bit_vector)
        requires
            x0 & !c0 == 0u8,
            picked & c0 == 0u8,
    ;
    reveal(kchosen);
    assert(ksinv(s));
}

/// The bits of the tags a retag returns.
pub proof fn lemma_knb_tag_bits(tag: u8, anc: u8)
    requires
        anc < 64u8,
        anc != 0u8,
    ensures
        0x40u8 <= (0x40u8 | anc) && (0x40u8 | anc) < 0x80u8,
        kbelow(0x40u8 | anc) == anc,
        0x40u8 <= tag && tag < 0x80u8 ==> 0x80u8 <= (tag + 0x40u8) as u8 && ((tag + 0x40u8) as u8)
            < 0xC0u8 && kbelow((tag + 0x40u8) as u8) == kbelow(tag),
        tag < 0x40u8 ==> kbelow(tag) == tag,
        kbelow(0xC0u8) == 0u8,
        anc & 63u8 == anc,
{
    assert(0x40u8 <= (0x40u8 | anc) && (0x40u8 | anc) < 0x80u8 && (0x40u8 | anc) & 63u8 == anc
        && anc & 63u8 == anc) by (bit_vector)
        requires
            anc < 64u8,
    ;
    if 0x40u8 <= tag && tag < 0x80u8 {
        assert(0x80u8 <= (tag + 0x40u8) as u8 && ((tag + 0x40u8) as u8) < 0xC0u8 && ((tag + 0x40u8)
            as u8) & 63u8 == tag & 63u8) by (bit_vector)
            requires
                0x40u8 <= tag && tag < 0x80u8,
        ;
    }
    if tag < 0x40u8 {
        assert(tag & 63u8 == tag) by (bit_vector)
            requires
                tag < 0x40u8,
        ;
    }
}

/// The ancestors of the new slot are a nonzero mask below 64.
pub proof fn lemma_knb_anc_bits(b: u8, picked: u8)
    requires
        b & !63u8 == 0u8 || b < 64u8,
        picked < 64u8,
    ensures
        (b | picked) & 1u8 != 0u8 == (b & 1u8 != 0u8 || picked & 1u8 != 0u8),
        b < 64u8 ==> (b | picked) < 64u8,
        picked != 0u8 ==> (b | picked) != 0u8,
{
    assert(((b | picked) & 1u8 != 0u8) == (b & 1u8 != 0u8 || picked & 1u8 != 0u8) && (b < 64u8 ==> (
    b | picked) < 64u8) && (picked != 0u8 ==> (b | picked) != 0u8)) by (bit_vector)
        requires
            picked < 64u8,
    ;
}

/// A slot's mask in `kslot_of` when its ancestors are `x`.
pub proof fn lemma_kslot_of_has(s: KState, x: u8)
    ensures
        (s.w.chosen && s.w.anc == x) ==> kslot_of(s, x) != 0u8,
        (s.t.chosen && s.t.anc == x) ==> kslot_of(s, x) != 0u8,
        (s.e1.chosen && s.e1.anc == x) ==> kslot_of(s, x) != 0u8,
        (s.e2.chosen && s.e2.anc == x) ==> kslot_of(s, x) != 0u8,
        (s.e3.chosen && s.e3.anc == x) ==> kslot_of(s, x) != 0u8,
        (s.e4.chosen && s.e4.anc == x) ==> kslot_of(s, x) != 0u8,
        kslot_of(s, x) != 0u8 ==> (s.w.chosen && s.w.anc == x) || (s.t.chosen && s.t.anc == x) || (
        s.e1.chosen && s.e1.anc == x) || (s.e2.chosen && s.e2.anc == x) || (s.e3.chosen && s.e3.anc
            == x) || (s.e4.chosen && s.e4.anc == x),
{
    lemma_m6_bit6(s.w.chosen && s.w.anc == x, s.t.chosen && s.t.anc == x, s.e1.chosen && s.e1.anc
        == x, s.e2.chosen && s.e2.anc == x, s.e3.chosen && s.e3.anc == x, s.e4.chosen && s.e4.anc
        == x);
}

/// A slot of `s0` that a retag does not fill keeps its tag, so `kslot_of` keeps it.
pub proof fn lemma_kslot_of_grow(s0: KState, s: KState, pl: KNbPlan, g: Retag, x: u8)
    requires
        knb_slots_ok(s0, s, pl, g),
        pl.pick_w ==> !s0.w.chosen,
        pl.pick_t ==> !s0.t.chosen,
        pl.pick_e1 ==> !s0.e1.chosen,
        pl.pick_e2 ==> !s0.e2.chosen,
        pl.pick_e3 ==> !s0.e3.chosen,
        pl.pick_e4 ==> !s0.e4.chosen,
        kslot_of(s0, x) != 0u8,
    ensures
        kslot_of(s, x) != 0u8,
{
    hide(kslot_of);
    lemma_kslot_of_has(s0, x);
    lemma_kslot_of_has(s, x);
}

/// The tag a retag from a known tag returns, without wildcard trees.
#[verifier::spinoff_prover]
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_knb_tag_known(s0: KState, s: KState, tag: u8, g: Retag, ch: u8)
    requires
        ksinv(s0),
        ktag_inv(s0, tag),
        ksinv(s),
        ({
            let pl = knb_plan(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared,
                g.is_protected, ch, true);
            &&& knb_slots_ok(s0, s, pl, g)
            &&& kchosen(s) == kchosen(s0) | pl.picked
            &&& pl.picked & kchosen(s0) == 0u8
        }),
    ensures
        ({
            let pl = knb_plan(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared,
                g.is_protected, ch, true);
            let r = knb_tag(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared,
                g.is_protected, ch, true);
            &&& r <= 0xCDu8
            &&& r != WATCHED_UNKNOWN_TAG
            &&& kbelow(r) == pl.anc
            &&& ktag_inv(s, r)
            &&& kis_w(s, r) == pl.pick_w
            &&& kis_t(s, r) == pl.pick_t
        }),
{
    hide(knb_plan);
    hide(knb_slots_ok);
    hide(kslot_of);
    lemma_knb_plan_known(s0, tag, g, ch);
    let pl = knb_plan(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        ch, true);
    let r = knb_tag(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected, ch,
        true);
    let b = kbelow(tag);
    let c0 = kchosen(s0);
    let c = kchosen(s);
    let picked = pl.picked;
    let anc = pl.anc;
    reveal(knb_slots_ok);
    lemma_m6_bit6(pl.pick_w, pl.pick_t, pl.pick_e1, pl.pick_e2, pl.pick_e3, pl.pick_e4);
    assert(b < 64u8) by {
        assert(tag & 63u8 < 64u8) by (bit_vector);
    }
    lemma_knb_anc_bits(b, picked);
    lemma_kbelow_chosen(s0, tag);
    if picked == 0u8 && pl.is_cell {
        assert(!pl.pick_w && !pl.pick_t && !pl.pick_e1 && !pl.pick_e2 && !pl.pick_e3 && !pl.pick_e4);
        let cm: u8 = if new_is_cell(g) { 0xFFu8 } else { 0u8 };
        let c0 = s0.cell;
        let x0 = s0.cexposed;
        assert((0u8 & cm) | (!0u8 & c0) == c0 && x0 & !0u8 == x0) by (bit_vector);
        assert(s == s0);
        lemma_knb_tag_bits(tag, 1u8);
        assert(anc == b) by {
            assert(b | 0u8 == b) by (bit_vector);
        }
        assert(r == kcell_tag(tag));
        if 0x40u8 <= tag && tag < 0x80u8 {
            assert(r == (tag + 0x40u8) as u8);
        } else if tag == 0u8 {
            assert(r == 0x80u8);
            assert(kbelow(0x80u8) == 0u8 && kbelow(0u8) == 0u8) by (bit_vector);
        } else {
            assert(r == tag);
        }
    } else if picked != 0u8 {
        lemma_knb_tag_bits(tag, anc);
        assert(r == (0x40u8 | anc));
        // The picked slot's ancestors are `anc`, so `kslot_of` finds it.
        lemma_kslot_of_has(s, anc);
        assert(kslot_of(s, anc) != 0u8);
        // `anc` is below the filled slots.
        assert(anc & !c == 0u8) by {
            if pl.pick_w {
                assert(kanc_ok(s.w, 1u8, c));
            } else if pl.pick_t {
                assert(kanc_ok(s.t, 2u8, c));
            } else if pl.pick_e1 {
                assert(kanc_ok(s.e1, 4u8, c));
            } else if pl.pick_e2 {
                assert(kanc_ok(s.e2, 8u8, c));
            } else if pl.pick_e3 {
                assert(kanc_ok(s.e3, 16u8, c));
            } else {
                assert(kanc_ok(s.e4, 32u8, c));
            }
        }
        assert((anc & 1u8 != 0u8) == (b & 1u8 != 0u8 || pl.pick_w) && (anc & 2u8 != 0u8) == (b
            & 2u8 != 0u8 || pl.pick_t)) by {
            assert((anc & 1u8 != 0u8) == (b & 1u8 != 0u8 || picked & 1u8 != 0u8) && (anc & 2u8
                != 0u8) == (b & 2u8 != 0u8 || picked & 2u8 != 0u8)) by (bit_vector)
                requires
                    anc == b | picked,
            ;
        }
        assert(ktag_inv(s, r));
    } else {
        assert(!pl.pick_w && !pl.pick_t && !pl.pick_e1 && !pl.pick_e2 && !pl.pick_e3 && !pl.pick_e4);
        let cm: u8 = if new_is_cell(g) { 0xFFu8 } else { 0u8 };
        let c0 = s0.cell;
        let x0 = s0.cexposed;
        assert((0u8 & cm) | (!0u8 & c0) == c0 && x0 & !0u8 == x0) by (bit_vector);
        assert(s == s0);
        assert(anc == b) by {
            assert(b | 0u8 == b) by (bit_vector);
        }
        lemma_knb_tag_bits(b, 1u8);
        if b != 0u8 {
            assert(r == b);
            assert(b < 0x40u8);
        } else {
            assert(r == 0xC0u8) by {
                assert((0xC0u8 + (0u8 % 14u8)) as u8 == 0xC0u8) by (bit_vector);
            }
        }
    }
}

/// The tags of a retag's state: an old tag keeps its invariants and its kind.
#[verifier::spinoff_prover]
pub proof fn lemma_ktag_grow(s0: KState, s: KState, pl: KNbPlan, g: Retag, tag: u8)
    requires
        ksinv(s0),
        ktag_inv(s0, tag),
        knb_slots_ok(s0, s, pl, g),
        kchosen(s) == kchosen(s0) | pl.picked,
        pl.picked & kchosen(s0) == 0u8,
        pl.pick_w ==> !s0.w.chosen,
        pl.pick_t ==> !s0.t.chosen,
        pl.pick_e1 ==> !s0.e1.chosen,
        pl.pick_e2 ==> !s0.e2.chosen,
        pl.pick_e3 ==> !s0.e3.chosen,
        pl.pick_e4 ==> !s0.e4.chosen,
        pl.pick_w ==> pl.anc & 1u8 != 0u8,
        pl.pick_t ==> pl.anc & 2u8 != 0u8,
    ensures
        ktag_inv(s, tag),
        kis_w(s, tag) == kis_w(s0, tag),
        kis_t(s, tag) == kis_t(s0, tag),
{
    hide(knb_slots_ok);
    hide(kslot_of);
    let b = kbelow(tag);
    let c0 = kchosen(s0);
    lemma_kbelow_chosen(s0, tag);
    lemma_m6_bit6(s0.w.chosen, s0.t.chosen, s0.e1.chosen, s0.e2.chosen, s0.e3.chosen,
        s0.e4.chosen);
    lemma_kfill_old(b, c0, pl.picked);
    reveal(knb_slots_ok);
    if 0x40u8 <= tag && tag < 0xC0u8 && tag != 0x80u8 {
        lemma_kslot_of_grow(s0, s, pl, g, b);
    }
    if pl.pick_w {
        assert(b & 1u8 == 0u8);
    }
    if pl.pick_t {
        assert(b & 2u8 == 0u8);
    }
}

/// A retag from a known tag, on the state: the views of the new state are the watched
/// monitor's after `wm_pick`, and the new tag carries the bits `wm_pick` gives its pointer.
#[verifier::spinoff_prover]
pub proof fn lemma_kc_new_known(s0: KState, s: KState, tag: u8, g: Retag, ch: u8)
    requires
        ksinv(s0),
        ktag_inv(s0, tag),
        s == knb_state(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
            g.is_strong, ch, true),
        g.covers && !new_is_cell(g) ==> kread_mark(s0, tag),
    ensures
        ({
            let pl = knb_plan(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared,
                g.is_protected, ch, true);
            let r = knb_tag(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared,
                g.is_protected, ch, true);
            let mb1 = wm_pick(kview_wt(s0), kbits_of(tag, 1u8, 2u8), g, pl.pick_w, pl.pick_t);
            let mb2 = wm_pick(kview_tw(s0), kbits_of(tag, 2u8, 1u8), g, pl.pick_t, pl.pick_w);
            &&& ksinv(s)
            &&& kview_wt(s) == mb1.0
            &&& kview_tw(s) == mb2.0
            &&& mb1.1 == kbits_of(r, 1u8, 2u8)
            &&& mb2.1 == kbits_of(r, 2u8, 1u8)
            &&& ktag_inv(s, r)
            &&& r != WATCHED_UNKNOWN_TAG
            &&& kis_w(s, r) == pl.pick_w
            &&& kis_t(s, r) == pl.pick_t
            &&& pl.pick_w == (s.w.chosen && !s0.w.chosen)
            &&& pl.pick_t == (s.t.chosen && !s0.t.chosen)
            &&& forall|t2: u8| #[trigger] ktag_inv(s0, t2) ==> ktag_inv(s, t2) && kis_w(s, t2)
                == kis_w(s0, t2) && kis_t(s, t2) == kis_t(s0, t2)
        }),
{
    hide(knb_plan);
    hide(knb_state);
    hide(knb_tag);
    hide(knb_slots_ok);
    hide(ksinv);
    hide(ktag_inv);
    hide(kis_w);
    hide(kis_t);
    hide(wm_pick);
    hide(kview_wt);
    hide(kview_tw);
    lemma_knb_plan_known(s0, tag, g, ch);
    lemma_knb_new_state(s0, s, tag, g, ch);
    lemma_knb_tag_known(s0, s, tag, g, ch);
    let pl = knb_plan(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        ch, true);
    let r = knb_tag(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected, ch,
        true);
    let b = kbelow(tag);
    lemma_m6_bit6(pl.pick_w, pl.pick_t, pl.pick_e1, pl.pick_e2, pl.pick_e3, pl.pick_e4);
    reveal(knb_slots_ok);
    assert(pl.pick_w == (s.w.chosen && !s0.w.chosen));
    assert(pl.pick_t == (s.t.chosen && !s0.t.chosen));
    assert((pl.pick_w ==> pl.anc & 1u8 != 0u8) && (pl.pick_t ==> pl.anc & 2u8 != 0u8)) by {
        let anc = pl.anc;
        let picked = pl.picked;
        assert((anc & 1u8 != 0u8) == (b & 1u8 != 0u8 || picked & 1u8 != 0u8) && (anc & 2u8 != 0u8)
            == (b & 2u8 != 0u8 || picked & 2u8 != 0u8)) by (bit_vector)
            requires
                anc == b | picked,
        ;
    }
    assert forall|t2: u8| #[trigger] ktag_inv(s0, t2) implies ktag_inv(s, t2) && kis_w(s, t2)
        == kis_w(s0, t2) && kis_t(s, t2) == kis_t(s0, t2) by {
        reveal(ktag_inv);
        reveal(kis_w);
        reveal(kis_t);
        reveal(ksinv);
        lemma_ktag_grow(s0, s, pl, g, t2);
    }
    // The bits of the new tag.
    reveal(wm_pick);
    reveal(kview_wt);
    reveal(kview_tw);
    let anc = pl.anc;
    let picked = pl.picked;
    assert((anc & 1u8 != 0u8) == (b & 1u8 != 0u8 || picked & 1u8 != 0u8) && (anc & 2u8 != 0u8) == (
    b & 2u8 != 0u8 || picked & 2u8 != 0u8)) by (bit_vector)
        requires
            anc == b | picked,
    ;
    if pl.pick_w {
        reveal(ksinv);
        assert(!s0.w.chosen);
    }
    if pl.pick_t {
        reveal(ksinv);
        assert(!s0.t.chosen);
    }
}

/// A retag from the unknown tag creates no tag and changes no slot.
pub proof fn lemma_knb_unknown(s0: KState, s: KState, g: Retag, ch: u8)
    requires
        ksinv(s0),
        s == knb_state(s0, WATCHED_UNKNOWN_TAG, true, g.covers, g.in_cell, g.freeze, g.is_shared,
            g.is_protected, g.is_strong, ch, true),
    ensures
        s == s0,
        knb_tag(s0, WATCHED_UNKNOWN_TAG, true, g.covers, g.in_cell, g.freeze, g.is_shared,
            g.is_protected, ch, true) == WATCHED_UNKNOWN_TAG,
{
    let pl = knb_plan(s0, WATCHED_UNKNOWN_TAG, true, g.covers, g.in_cell, g.freeze, g.is_shared,
        g.is_protected, ch, true);
    let a = s0.any_write;
    lemma_m6_bit6(pl.pick_w, pl.pick_t, pl.pick_e1, pl.pick_e2, pl.pick_e3, pl.pick_e4);
    let (c0, x0) = (s0.cell, s0.cexposed);
    assert(((0u8 & 0xFFu8) | (!0u8 & c0)) == c0 && ((0u8 & 0u8) | (!0u8 & c0)) == c0 && x0 & !0u8
        == x0) by (bit_vector);
    let c = new_is_cell(g);
    let cv = g.covers && !c;
    let sh = g.is_shared && !c;
    let pr = g.is_protected && !c;
    lemma_slot_nofill(s0.w, pl.anc, pl.tree, cv, pl.interior, sh, pr, g.is_strong, a);
    lemma_slot_nofill(s0.t, pl.anc, pl.tree, cv, pl.interior, sh, pr, g.is_strong, a);
    lemma_slot_nofill(s0.e1, pl.anc, pl.tree, cv, pl.interior, sh, pr, g.is_strong, a);
    lemma_slot_nofill(s0.e2, pl.anc, pl.tree, cv, pl.interior, sh, pr, g.is_strong, a);
    lemma_slot_nofill(s0.e3, pl.anc, pl.tree, cv, pl.interior, sh, pr, g.is_strong, a);
    lemma_slot_nofill(s0.e4, pl.anc, pl.tree, cv, pl.interior, sh, pr, g.is_strong, a);
    lemma_slot_nofill(s0.w, pl.anc, pl.tree, g.covers, pl.interior, g.is_shared, g.is_protected,
        g.is_strong, a);
    lemma_slot_nofill(s0.t, pl.anc, pl.tree, g.covers, pl.interior, g.is_shared, g.is_protected,
        g.is_strong, a);
    lemma_slot_nofill(s0.e1, pl.anc, pl.tree, g.covers, pl.interior, g.is_shared,
        g.is_protected, g.is_strong, a);
    lemma_slot_nofill(s0.e2, pl.anc, pl.tree, g.covers, pl.interior, g.is_shared,
        g.is_protected, g.is_strong, a);
    lemma_slot_nofill(s0.e3, pl.anc, pl.tree, g.covers, pl.interior, g.is_shared,
        g.is_protected, g.is_strong, a);
    lemma_slot_nofill(s0.e4, pl.anc, pl.tree, g.covers, pl.interior, g.is_shared,
        g.is_protected, g.is_strong, a);
}

/// The code's run after the new tag of a retag (`watched_new_borrow`).
pub open spec fn kinew(ch: u8, d: KDrv, p: TPtr, g: Retag, s: KState) -> KDrv {
    let tag = kitag(d, p);
    let pl = knb_plan(d.s, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        ch, true);
    let r = knb_tag(d.s, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected, ch,
        true);
    if r == WATCHED_UNKNOWN_TAG {
        KDrv { s, ..d }
    } else {
        KDrv { s, tags: d.tags.push(r), fw: d.fw.push(pl.pick_w), ft: d.ft.push(pl.pick_t) }
    }
}

/// The new tag of a retag: both views pick as the watched monitor does, when the choices the
/// views make (`pw`, `pt`) are the slots the code fills.
#[verifier::spinoff_prover]
pub proof fn lemma_kc_new(d: KDrv, d1: WDrv, d2: WDrv, p: TPtr, g: Retag, ch: u8, s: KState,
    pw: bool, pt: bool)
    requires
        kirel(d, d1, d2),
        !(p is Int),
        s == knb_state(d.s, kitag(d, p), true, g.covers, g.in_cell, g.freeze, g.is_shared,
            g.is_protected, g.is_strong, ch, true),
        g.covers && !new_is_cell(g) ==> kread_mark(d.s, kitag(d, p)),
        kitag(d, p) != WATCHED_UNKNOWN_TAG ==> pw == knb_plan(d.s, kitag(d, p), true, g.covers,
            g.in_cell, g.freeze, g.is_shared, g.is_protected, ch, true).pick_w && pt == knb_plan(
            d.s, kitag(d, p), true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected, ch,
            true).pick_t,
    ensures
        kirel(kinew(ch, d, p, g, s), drv_new(pw, pt, d1, p, g), drv_new(pt, pw, d2, p, g)),
{
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    reveal(kirel);
    let s0 = d.s;
    let tag = kitag(d, p);
    let n = d.tags.len();
    if p is Tag && p->Tag_0 < d.tags.len() {
        let e = p->Tag_0 as int;
        assert(tag == d.tags[e]);
        assert(ktag_inv(s0, tag));
        assert(wptr(d1, p) == WPtr::Bits(kbits_of(tag, 1u8, 2u8)));
        assert(wptr(d2, p) == WPtr::Bits(kbits_of(tag, 2u8, 1u8)));
        lemma_kc_new_known(s0, s, tag, g, ch);
        let pl = knb_plan(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared,
            g.is_protected, ch, true);
        let r = knb_tag(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
            ch, true);
        let di = kinew(ch, d, p, g, s);
        let e1 = drv_new(pw, pt, d1, p, g);
        let e2 = drv_new(pt, pw, d2, p, g);
        assert(di.tags == d.tags.push(r));
        assert(e1.bits == d1.bits.push(kbits_of(r, 1u8, 2u8)));
        assert(e2.bits == d2.bits.push(kbits_of(r, 2u8, 1u8)));
        assert(e1.wtag == (if pl.pick_w { Some(n) } else { d1.wtag }));
        assert(e1.ttag == (if pl.pick_t { Some(n) } else { d1.ttag }));
        assert(e2.wtag == (if pl.pick_t { Some(n) } else { d2.wtag }));
        assert(e2.ttag == (if pl.pick_w { Some(n) } else { d2.ttag }));
        assert forall|i: int| #![trigger di.tags[i]] 0 <= i < di.tags.len() implies {
            &&& ktag_inv(di.s, di.tags[i])
            &&& e1.bits[i] == kbits_of(di.tags[i], 1u8, 2u8)
            &&& e2.bits[i] == kbits_of(di.tags[i], 2u8, 1u8)
            &&& kis_w(di.s, di.tags[i]) == (e1.wtag == Some(i as nat))
            &&& kis_t(di.s, di.tags[i]) == (e1.ttag == Some(i as nat))
        } by {
            if i < n {
                assert(di.tags[i] == d.tags[i]);
                assert(e1.bits[i] == d1.bits[i]);
                assert(e2.bits[i] == d2.bits[i]);
                assert(ktag_inv(s0, d.tags[i]));
            } else {
                assert(i == n);
                assert(di.tags[i] == r);
                assert(e1.bits[i] == kbits_of(r, 1u8, 2u8));
                assert(e2.bits[i] == kbits_of(r, 2u8, 1u8));
            }
        }
        assert(kirel(di, e1, e2));
    } else {
        assert(tag == WATCHED_UNKNOWN_TAG);
        assert(wptr(d1, p) == WPtr::Unknown);
        assert(wptr(d2, p) == WPtr::Unknown);
        lemma_knb_unknown(s0, s, g, ch);
    }
}

// =============================================================================================
// Protector ends
// =============================================================================================

/// The skipped-end bookkeeping changes only `maybe_disabled`.
pub open spec fn kmd_only(x: WatchedSlot, y: WatchedSlot) -> bool {
    y == (WatchedSlot { maybe_disabled: y.maybe_disabled, ..x })
}

/// The bookkeeping on one slot.
pub proof fn lemma_kskip_slot(x: WatchedSlot, skipped: bool, above: bool, wild: bool)
    ensures
        kmd_only(x, kskip_slot(x, skipped, above, wild)),
        !x.chosen ==> kskip_slot(x, skipped, above, wild) == x,
{
}

/// A slot that changes only `maybe_disabled` looks the same to the views and the invariants.
pub proof fn lemma_kmd_only(x: WatchedSlot, y: WatchedSlot, own: u8)
    requires
        kmd_only(x, y),
        !x.chosen ==> y == x,
    ensures
        slot_node(y) == slot_node(x),
        slot_ok(y) == slot_ok(x),
        wview(y) == wview(x),
        tview(y) == tview(x),
        slot_inv(y, own) == slot_inv(x, own),
        same_e(x, y),
        y.tree == x.tree && y.protected == x.protected && y.strong == x.strong,
{
}

/// Unfilled `W` and `T` are empty.
pub proof fn lemma_ksinv_empty(s: KState)
    requires
        ksinv(s),
    ensures
        !s.w.chosen ==> s.w == slot_empty_fn(),
        !s.t.chosen ==> s.t == slot_empty_fn(),
        !s.w.chosen ==> !s.w.maybe_disabled,
        !s.t.chosen ==> !s.t.maybe_disabled,
{
}

/// Changing only `maybe_disabled` keeps the invariants.
#[verifier::spinoff_prover]
pub proof fn lemma_ksinv_md(s: KState, m0: bool, m1: bool, m2: bool, m3: bool, m4: bool, m5: bool)
    requires
        ksinv(s),
        !s.w.chosen ==> !m0,
        !s.t.chosen ==> !m1,
    ensures
        ({
            let s1 = KState {
                w: WatchedSlot { maybe_disabled: m0, ..s.w },
                t: WatchedSlot { maybe_disabled: m1, ..s.t },
                e1: WatchedSlot { maybe_disabled: m2, ..s.e1 },
                e2: WatchedSlot { maybe_disabled: m3, ..s.e2 },
                e3: WatchedSlot { maybe_disabled: m4, ..s.e3 },
                e4: WatchedSlot { maybe_disabled: m5, ..s.e4 },
                ..s
            };
            &&& ksinv(s1)
            &&& kview_wt(s1) == kview_wt(s)
            &&& kview_tw(s1) == kview_tw(s)
            &&& same_wt_k(s, s1)
            &&& kchosen(s1) == kchosen(s)
        }),
{
    let s1 = KState {
        w: WatchedSlot { maybe_disabled: m0, ..s.w },
        t: WatchedSlot { maybe_disabled: m1, ..s.t },
        e1: WatchedSlot { maybe_disabled: m2, ..s.e1 },
        e2: WatchedSlot { maybe_disabled: m3, ..s.e2 },
        e3: WatchedSlot { maybe_disabled: m4, ..s.e3 },
        e4: WatchedSlot { maybe_disabled: m5, ..s.e4 },
        ..s
    };
    assert(slot_node(s1.w) == slot_node(s.w));
    assert(slot_node(s1.t) == slot_node(s.t));
    assert(same_wt_k(s, s1));
    lemma_kchosen_same(s, s1);
}

/// The invariants carry over to a state whose slots keep their tags and whose `W` and `T`
/// keep their nodes.
#[verifier::spinoff_prover]
pub proof fn lemma_ksinv_transfer(s: KState, s1: KState)
    requires
        ksinv(s),
        s1.lost == s.lost,
        same_wt_k(s, s1),
        slot_inv(s1.w, 1u8),
        slot_inv(s1.t, 2u8),
        slot_node(s1.w) == slot_node(s.w),
        slot_node(s1.t) == slot_node(s.t),
        s1.tree_count == s.tree_count,
        s1.exposed_values == s.exposed_values,
        s1.cell == s.cell,
        s1.cexposed == s.cexposed,
    ensures
        ksinv(s1),
{
    lemma_kchosen_same(s, s1);
}

/// The bookkeeping on one slot keeps its invariant.
pub proof fn lemma_kskip_inv(x: WatchedSlot, skipped: bool, above: bool, wild: bool, own: u8)
    requires
        slot_inv(x, own),
    ensures
        slot_inv(kskip_slot(x, skipped, above, wild), own),
        slot_node(kskip_slot(x, skipped, above, wild)) == slot_node(x),
        same_e(x, kskip_slot(x, skipped, above, wild)),
        wview(kskip_slot(x, skipped, above, wild)) == wview(x),
        tview(kskip_slot(x, skipped, above, wild)) == tview(x),
        kskip_slot(x, skipped, above, wild).tree == x.tree,
{
}

/// The bookkeeping keeps the invariants and the views.
#[verifier::spinoff_prover]
pub proof fn lemma_kend_skip_inv(s: KState, tag: u8)
    requires
        ksinv(s),
    ensures
        ({
            let s1 = kend_skip(s, tag);
            &&& ksinv(s1)
            &&& kview_wt(s1) == kview_wt(s)
            &&& kview_tw(s1) == kview_tw(s)
            &&& same_wt_k(s, s1)
            &&& kchosen(s1) == kchosen(s)
        }),
{
    hide(kend_plan);
    hide(kskip_slot);
    hide(ksinv);
    hide(slot_inv);
    hide(slot_node);
    hide(wview);
    hide(tview);
    let s1 = kend_skip(s, tag);
    let p = kend_plan(s, tag);
    reveal(ksinv);
    lemma_kskip_inv(s.w, p.skipped && s.cell & 1 == 0, p.below & 1 != 0, p.wild_slots & 1 != 0, 1u8);
    lemma_kskip_inv(s.t, p.skipped && s.cell & 2 == 0, p.below & 2 != 0, p.wild_slots & 2 != 0, 2u8);
    lemma_kskip_slot(s.e1, p.skipped && s.cell & 4 == 0, p.below & 4 != 0, p.wild_slots & 4 != 0);
    lemma_kskip_slot(s.e2, p.skipped && s.cell & 8 == 0, p.below & 8 != 0, p.wild_slots & 8 != 0);
    lemma_kskip_slot(s.e3, p.skipped && s.cell & 16 == 0, p.below & 16 != 0, p.wild_slots & 16
        != 0);
    lemma_kskip_slot(s.e4, p.skipped && s.cell & 32 == 0, p.below & 32 != 0, p.wild_slots & 32
        != 0);
    assert(same_e(s.e1, s1.e1) && same_e(s.e2, s1.e2) && same_e(s.e3, s1.e3) && same_e(s.e4,
        s1.e4));
    assert(same_wt_k(s, s1));
    lemma_kchosen_same(s, s1);
    lemma_ksinv_transfer(s, s1);
}

#[verifier::spinoff_prover]
pub proof fn lemma_kend_skip(s: KState, tag: u8)
    requires
        ksinv(s),
        tag <= 0xCDu8,
    ensures
        ({
            let s1 = kend_skip(s, tag);
            &&& kmd_only(s.w, s1.w) && kmd_only(s.t, s1.t) && kmd_only(s.e1, s1.e1)
            &&& kmd_only(s.e2, s1.e2) && kmd_only(s.e3, s1.e3) && kmd_only(s.e4, s1.e4)
            &&& s1 == (KState { w: s1.w, t: s1.t, e1: s1.e1, e2: s1.e2, e3: s1.e3, e4: s1.e4, ..s })
            &&& ksinv(s1)
            &&& kview_wt(s1) == kview_wt(s)
            &&& kview_tw(s1) == kview_tw(s)
            &&& same_wt_k(s, s1)
            &&& kchosen(s1) == kchosen(s)
        }),
{
    hide(ksinv);
    hide(kview_wt);
    hide(kview_tw);
    hide(kchosen);
    hide(same_wt_k);
    hide(kend_plan);
    lemma_kend_skip_inv(s, tag);
}

/// The kinds of a protector end access for `W` and `T`, without wildcard trees.
pub open spec fn kend_go_w(s1: KState, tag: u8) -> bool {
    kis_w(s1, tag) && s1.w.protected && s1.w.initialized && s1.w.valid
}

pub open spec fn kend_go_t(s1: KState, tag: u8) -> bool {
    kis_t(s1, tag) && s1.t.protected && s1.t.initialized && s1.t.valid
}

pub open spec fn kend_wr(s1: KState, tag: u8) -> bool {
    (kend_go_w(s1, tag) && s1.w.active && !s1.w.frozen) || (kend_go_t(s1, tag) && s1.t.active
        && !s1.t.frozen)
}

pub open spec fn kend_lw(s1: KState, tag: u8) -> bool {
    (kend_go_w(s1, tag) && s1.w.chosen) || (kend_go_t(s1, tag) && s1.w.chosen && s1.t.anc & 1u8
        != 0u8)
}

pub open spec fn kend_fw(s1: KState, tag: u8) -> bool {
    kend_go_t(s1, tag) && s1.w.chosen && s1.t.anc & 1u8 == 0u8 && s1.w.anc & 2u8 == 0u8
}

pub open spec fn kend_lt(s1: KState, tag: u8) -> bool {
    (kend_go_t(s1, tag) && s1.t.chosen) || (kend_go_w(s1, tag) && s1.t.chosen && s1.w.anc & 2u8
        != 0u8)
}

pub open spec fn kend_ft(s1: KState, tag: u8) -> bool {
    kend_go_w(s1, tag) && s1.t.chosen && s1.w.anc & 2u8 == 0u8 && s1.t.anc & 1u8 == 0u8
}

/// The slots whose protector ends.
pub proof fn lemma_kend_ends(s: KState, tag: u8)
    requires
        ksinv(s),
        ktag_inv(s, tag),
    ensures
        ({
            let p = kend_plan(s, tag);
            &&& p.is_w == kis_w(s, tag)
            &&& p.is_t == kis_t(s, tag)
            &&& !(p.is_w && p.is_t)
            &&& p.ends & 3u8 == (if p.is_w { 1u8 } else if p.is_t { 2u8 } else { 0u8 })
            &&& p.ends < 64u8
            &&& p.wild_slots == 0u8
        }),
{
    hide(kslot_of);
    let b = kbelow(tag);
    let p = kend_plan(s, tag);
    lemma_kslot_of_bits(s, b);
    if s.w.chosen {
        let a = s.w.anc;
        assert(a & 1u8 != 0u8 ==> a != 0u8) by (bit_vector);
    }
    if s.t.chosen {
        let a = s.t.anc;
        assert(a & 2u8 != 0u8 ==> a != 0u8) by (bit_vector);
    }
    assert(tag <= 0xCDu8 ==> ((tag >> 6u8 == 1u8) == (0x40u8 <= tag && tag < 0x80u8)) && (
    0x40u8 <= tag && tag < 0x80u8 ==> tag < 0xC0u8)) by (bit_vector);
    let e = p.ends;
    assert(e & 3u8 == (if e & 1u8 != 0u8 { if e & 2u8 != 0u8 { 3u8 } else { 1u8 } } else if e & 2u8
        != 0u8 { 2u8 } else { 0u8 })) by (bit_vector);
    lemma_m6_bit6(false, false, false, false, false, false);
}

/// `kslot_of`'s bits.
pub proof fn lemma_kslot_of_bits(s: KState, x: u8)
    ensures
        (kslot_of(s, x) & 1u8 != 0u8) == (s.w.chosen && s.w.anc == x),
        (kslot_of(s, x) & 2u8 != 0u8) == (s.t.chosen && s.t.anc == x),
        (kslot_of(s, x) & 4u8 != 0u8) == (s.e1.chosen && s.e1.anc == x),
        (kslot_of(s, x) & 8u8 != 0u8) == (s.e2.chosen && s.e2.anc == x),
        (kslot_of(s, x) & 16u8 != 0u8) == (s.e3.chosen && s.e3.anc == x),
        (kslot_of(s, x) & 32u8 != 0u8) == (s.e4.chosen && s.e4.anc == x),
        kslot_of(s, x) < 64u8,
{
    lemma_m6_bit6(s.w.chosen && s.w.anc == x, s.t.chosen && s.t.anc == x, s.e1.chosen && s.e1.anc
        == x, s.e2.chosen && s.e2.anc == x, s.e3.chosen && s.e3.anc == x, s.e4.chosen && s.e4.anc
        == x);
}

/// The masks of a protector end access.
pub proof fn lemma_kend_bits(c: u8, a: u8, h: u8, bit: u8)
    ensures
        ((c & !a & !(h & !bit) & !0u8) & 1u8 != 0u8) == (c & 1u8 != 0u8 && a & 1u8 == 0u8 && !(h
            & 1u8 != 0u8 && bit & 1u8 == 0u8)),
        ((c & !a & !(h & !bit) & !0u8) & 2u8 != 0u8) == (c & 2u8 != 0u8 && a & 2u8 == 0u8 && !(h
            & 2u8 != 0u8 && bit & 2u8 == 0u8)),
        ((c & !a & !(h & !bit)) & 1u8 != 0u8) == (c & 1u8 != 0u8 && a & 1u8 == 0u8 && !(h & 1u8
            != 0u8 && bit & 1u8 == 0u8)),
        ((c & !a & !(h & !bit)) & 2u8 != 0u8) == (c & 2u8 != 0u8 && a & 2u8 == 0u8 && !(h & 2u8
            != 0u8 && bit & 2u8 == 0u8)),
{
    assert({
        &&& ((c & !a & !(h & !bit) & !0u8) & 1u8 != 0u8) == (c & 1u8 != 0u8 && a & 1u8 == 0u8 && !(
            h & 1u8 != 0u8 && bit & 1u8 == 0u8))
        &&& ((c & !a & !(h & !bit) & !0u8) & 2u8 != 0u8) == (c & 2u8 != 0u8 && a & 2u8 == 0u8 && !(
            h & 2u8 != 0u8 && bit & 2u8 == 0u8))
        &&& ((c & !a & !(h & !bit)) & 1u8 != 0u8) == (c & 1u8 != 0u8 && a & 1u8 == 0u8 && !(h & 1u8
            != 0u8 && bit & 1u8 == 0u8))
        &&& ((c & !a & !(h & !bit)) & 2u8 != 0u8) == (c & 2u8 != 0u8 && a & 2u8 == 0u8 && !(h & 2u8
            != 0u8 && bit & 2u8 == 0u8))
    }) by (bit_vector);
}

/// `kend_acc` without wildcard trees.
#[verifier::spinoff_prover]
pub proof fn lemma_kend_plan(s: KState, tag: u8)
    requires
        ksinv(s),
        ktag_inv(s, tag),
    ensures
        ({
            let s1 = kend_skip(s, tag);
            let p = kend_plan(s, tag);
            let a = kend_acc(s, s1, tag);
            &&& p.is_w == kis_w(s, tag)
            &&& p.is_t == kis_t(s, tag)
            &&& !a.in_wild_tree && !a.many
            &&& (a.go && a.is_write) == kend_wr(s1, tag)
            &&& (s1.w.chosen && a.local & 1u8 != 0u8) == kend_lw(s1, tag)
            &&& (s1.w.chosen && a.foreign & 1u8 != 0u8) == kend_fw(s1, tag)
            &&& (s1.t.chosen && a.local & 2u8 != 0u8) == kend_lt(s1, tag)
            &&& (s1.t.chosen && a.foreign & 2u8 != 0u8) == kend_ft(s1, tag)
        }),
{
    hide(kend_skip);
    hide(kslot_of);
    lemma_kend_skip(s, tag);
    lemma_kend_ends(s, tag);
    let s1 = kend_skip(s, tag);
    lemma_same_wt_k(s, s1, tag);
    let p = kend_plan(s, tag);
    let a = kend_acc(s, s1, tag);
    let bit = p.ends & 3u8;
    assert(bit & 0u8 == 0u8) by (bit_vector);
    let h = kholders(s1, bit);
    lemma_m6_bit6(s1.w.chosen && s1.w.anc & bit != 0u8, s1.t.chosen && s1.t.anc & bit != 0u8,
        s1.e1.chosen && s1.e1.anc & bit != 0u8, s1.e2.chosen && s1.e2.anc & bit != 0u8,
        s1.e3.chosen && s1.e3.anc & bit != 0u8, s1.e4.chosen && s1.e4.anc & bit != 0u8);
    lemma_m6_bit6(s1.w.chosen, s1.t.chosen, s1.e1.chosen, s1.e2.chosen, s1.e3.chosen,
        s1.e4.chosen);
    let c = kchosen(s1);
    lemma_kend_bits(c, a.anc, h, bit);
    assert((1u8 & 1u8) != 0u8 && (1u8 & 2u8) == 0u8 && (2u8 & 1u8) == 0u8 && (2u8 & 2u8) != 0u8
        && (0u8 & 1u8) == 0u8 && (0u8 & 2u8) == 0u8) by (bit_vector);
    if p.is_w {
        assert(bit == 1u8);
        let wa = s1.w.anc;
        assert(wa & 1u8 != 0u8);
    }
    if p.is_t {
        assert(bit == 2u8);
        let ta = s1.t.anc;
        assert(ta & 2u8 != 0u8);
    }
}

/// `kunprotect`, slot by slot.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_kunprotect_shape(s: KState, ends: u8)
    ensures
        kunprotect(s, ends) == (KState {
            w: unprotect_fn(s.w, ends & 1 != 0),
            t: unprotect_fn(s.t, ends & 2 != 0),
            e1: unprotect_fn(s.e1, ends & 4 != 0),
            e2: unprotect_fn(s.e2, ends & 8 != 0),
            e3: unprotect_fn(s.e3, ends & 16 != 0),
            e4: unprotect_fn(s.e4, ends & 32 != 0),
            ..s
        }),
        same_e(s.e1, kunprotect(s, ends).e1) && same_e(s.e2, kunprotect(s, ends).e2),
        same_e(s.e3, kunprotect(s, ends).e3) && same_e(s.e4, kunprotect(s, ends).e4),
{
}

/// The parts of `kend`.
pub proof fn lemma_kend_parts(s: KState, tag: u8)
    requires
        !s.lost,
    ensures
        ({
            let p = kend_plan(s, tag);
            let s1 = kend_skip(s, tag);
            let a = kend_acc(s, s1, tag);
            let r = kapply(s1, a.local, a.foreign, a.go && a.is_write);
            &&& kend(s, tag).1 == kunprotect(r.1, p.ends)
            &&& !a.in_wild_tree && !a.many && !(p.below != 0 && p.kind == 1 && p.ends == 0) ==> kend(
                s, tag).0 == r.0
        }),
{
    hide(kend_skip);
    hide(kend_plan);
    hide(kend_acc);
    hide(kapply);
    hide(kunprotect);
}

/// `W`'s and `T`'s tags and the fields of `same_rest` are kept.
pub open spec fn keeps_tags(s: KState, s2: KState) -> bool {
    &&& same_rest(s, s2)
    &&& s2.w.chosen == s.w.chosen && s2.w.anc == s.w.anc
    &&& s2.t.chosen == s.t.chosen && s2.t.anc == s.t.anc
}

pub proof fn lemma_keeps_trans(a: KState, b: KState, c: KState)
    requires
        keeps_tags(a, b),
        keeps_tags(b, c),
    ensures
        keeps_tags(a, c),
{
}

pub proof fn lemma_kend_skip_keeps(s: KState, tag: u8)
    ensures
        keeps_tags(s, kend_skip(s, tag)),
{
    hide(kend_plan);
}

pub proof fn lemma_kapply_keeps(s: KState, local: u8, foreign: u8, wr: bool)
    ensures
        keeps_tags(s, kapply(s, local, foreign, wr).1),
{
}

pub proof fn lemma_kunprotect_keeps(s: KState, ends: u8)
    ensures
        keeps_tags(s, kunprotect(s, ends)),
{
}

/// `kend` keeps the fields outside `W` and `T` that the views and the invariants read.
pub proof fn lemma_kend_rest(s: KState, tag: u8)
    ensures
        keeps_tags(s, kend(s, tag).1),
{
    hide(kend);
    hide(kend_skip);
    hide(kend_plan);
    hide(kend_acc);
    hide(kapply);
    hide(kunprotect);
    hide(keeps_tags);
    if s.lost {
        assert(kend(s, tag).1 == s) by {
            reveal(kend);
        }
        assert(keeps_tags(s, s)) by {
            reveal(keeps_tags);
        }
        return;
    }
    lemma_kend_parts(s, tag);
    let s1 = kend_skip(s, tag);
    let p = kend_plan(s, tag);
    let a = kend_acc(s, s1, tag);
    let r = kapply(s1, a.local, a.foreign, a.go && a.is_write);
    lemma_kend_skip_keeps(s, tag);
    lemma_kapply_keeps(s1, a.local, a.foreign, a.go && a.is_write);
    lemma_kunprotect_keeps(r.1, p.ends);
    lemma_keeps_trans(s, s1, r.1);
    lemma_keeps_trans(s, r.1, kunprotect(r.1, p.ends));
}

/// `kend` for a known tag, without wildcard trees: the access it applies to `W` and `T`, after
/// the skipped-end bookkeeping (`s1`).
#[verifier::spinoff_prover]
pub proof fn lemma_kend_shape(s: KState, tag: u8)
    requires
        ksinv(s),
        ktag_inv(s, tag),
    ensures
        ({
            let s1 = kend_skip(s, tag);
            let wr = kend_wr(s1, tag);
            let lw = kend_lw(s1, tag);
            let fw = kend_fw(s1, tag);
            let lt = kend_lt(s1, tag);
            let ft = kend_ft(s1, tag);
            let r = kend(s, tag);
            let ok = r.0 == WATCHED_OK;
            &&& r.0 == check_fn(s1.w, lw, fw, wr)
            &&& r.1.w == unprotect_fn(step_fn(s1.w, lw && ok, fw && ok, wr), kis_w(s, tag))
            &&& r.1.t == unprotect_fn(step_fn(s1.t, lt && ok, ft && ok, wr), kis_t(s, tag))
        }),
{
    hide(kend);
    hide(kend_skip);
    hide(kend_plan);
    hide(kend_acc);
    hide(kapply);
    hide(kunprotect);
    hide(check_fn);
    hide(step_fn);
    hide(unprotect_fn);
    hide(kend_wr);
    hide(kend_lw);
    hide(kend_fw);
    hide(kend_lt);
    hide(kend_ft);
    hide(ksinv);
    hide(ktag_inv);
    hide(kis_w);
    hide(kis_t);
    hide(kchosen);
    assert(!s.lost) by {
        reveal(ksinv);
    }
    lemma_kend_parts(s, tag);
    lemma_kend_plan(s, tag);
    lemma_kend_ends(s, tag);
    let s1 = kend_skip(s, tag);
    let p = kend_plan(s, tag);
    let a = kend_acc(s, s1, tag);
    // `W` and `T` are not `Cell` slots.
    lemma_kend_skip_keeps(s, tag);
    assert(s.cell & 3u8 == 0u8) by {
        reveal(ksinv);
    }
    let c = s1.cell;
    assert(c & 1u8 == 0u8 && c & 2u8 == 0u8) by (bit_vector)
        requires
            c & 3u8 == 0u8,
    ;
    // An own reference names a filled slot: the end is not an orphan.
    assert(!(p.below != 0 && p.kind == 1 && p.ends == 0)) by {
        reveal(ktag_inv);
        reveal(kend_plan);
        assert(tag >> 6u8 == 1u8 ==> 0x40u8 <= tag && tag < 0x80u8) by (bit_vector);
    }
    lemma_kapply_shape(s1, a.local, a.foreign, a.go && a.is_write);
    let r = kapply(s1, a.local, a.foreign, a.go && a.is_write);
    lemma_kunprotect_shape(r.1, p.ends);
    let e = p.ends;
    assert((e & 3u8 == 1u8 ==> e & 1u8 != 0u8 && e & 2u8 == 0u8) && (e & 3u8 == 2u8 ==> e & 1u8
        == 0u8 && e & 2u8 != 0u8) && (e & 3u8 == 0u8 ==> e & 1u8 == 0u8 && e & 2u8 == 0u8))
        by (bit_vector);
}

/// The invariants of a state whose slots keep their tags, given `W`'s and `T`'s invariants.
#[verifier::spinoff_prover]
pub proof fn lemma_ksinv_new(s: KState, s1: KState)
    requires
        ksinv(s),
        s1.lost == s.lost,
        same_wt_k(s, s1),
        slot_inv(s1.w, 1u8),
        slot_inv(s1.t, 2u8),
        s1.tree_count == s.tree_count,
        s1.exposed_values == s.exposed_values,
        s1.cell & 3u8 == 0u8,
        s1.cexposed == s.cexposed,
        s1.w.chosen && s1.w.anc & 2u8 != 0u8 && s1.w.protected ==> anc_ok(slot_node(s1.w),
            slot_node(s1.t)),
        s1.t.chosen && s1.t.anc & 1u8 != 0u8 && s1.t.protected ==> anc_ok(slot_node(s1.t),
            slot_node(s1.w)),
    ensures
        ksinv(s1),
{
    lemma_kchosen_same(s, s1);
}

/// The views read `W`, `T` and the exposure flags only.
pub proof fn lemma_kviews_of(s: KState, s1: KState)
    requires
        same_rest(s, s1),
        s1.w.exposed == s.w.exposed,
        s1.t.exposed == s.t.exposed,
    ensures
        kview_wt(s1) == (WMon { w: wview(s1.w), w_main: s1.w.tree == 0, w_under_t: s1.w.anc & 2u8
            != 0u8, t: tview(s1.t), ..kview_wt(s) }),
        kview_tw(s1) == (WMon { w: wview(s1.t), w_main: s1.t.tree == 0, w_under_t: s1.t.anc & 1u8
            != 0u8, t: tview(s1.w), ..kview_tw(s) }),
{
}

/// The end of `T`'s protector: the first view applies `T`'s protector end access to `w`, the
/// second unprotects its `w` (`T`, which the access does not change).
#[verifier::spinoff_prover]
pub proof fn lemma_kc_end_t(s: KState, tag: u8)
    requires
        ksinv(s),
        ktag_inv(s, tag),
        kis_t(s, tag),
    ensures
        ({
            let r = kend(s, tag);
            let o1 = wm_end(kview_wt(s), kbits_of(tag, 1u8, 2u8), false, true);
            let o2 = wm_end(kview_tw(s), kbits_of(tag, 2u8, 1u8), true, false);
            &&& same_out(r.0, o1)
            &&& !(o1 is Unsup)
            &&& o2 is Ok
            &&& o1 is Ok ==> {
                &&& ksinv(r.1)
                &&& kview_wt(r.1) == o1->Ok_0
                &&& kview_tw(r.1) == o2->Ok_0
                &&& same_wt_k(s, r.1)
            }
        }),
{
    hide(kend);
    hide(kend_skip);
    hide(check_fn);
    hide(step_fn);
    hide(unprotect_fn);
    hide(ksinv);
    lemma_kend_skip(s, tag);
    lemma_kend_shape(s, tag);
    lemma_kend_rest(s, tag);
    let s1 = kend_skip(s, tag);
    let r = kend(s, tag);
    let wr = kend_wr(s1, tag);
    let lw = kend_lw(s1, tag);
    let fw = kend_fw(s1, tag);
    let lt = kend_lt(s1, tag);
    let ft = kend_ft(s1, tag);
    let x = s1.w;
    let y = s1.t;
    reveal(ksinv);
    lemma_same_wt_k(s, s1, tag);
    assert(kdist(s.w, s.t));
    assert(!kis_w(s, tag));
    assert(y.anc == kbelow(tag));
    assert(y.chosen);
    let go = kend_go_t(s1, tag);
    assert(go == (y.protected && y.initialized && y.valid));
    assert(go == (y.protected && y.initialized)) by {
        if y.protected && y.initialized {
            assert(slot_node(y).protected && slot_node(y).initialized);
        }
    }
    assert(wr == (go && slot_perm(y) == Perm::Active));
    assert(!ft);
    assert(lt == go);
    let m1 = kview_wt(s1);
    let m2 = kview_tw(s1);
    let b1 = kbits_of(tag, 1u8, 2u8);
    assert(b1.w == (y.anc & 1u8 != 0u8));
    // `T`'s own step: none.
    if go {
        lemma_end_self_noop(slot_node(y));
        assert(kstep(slot_node(y), K::L, wr) == Some(slot_node(y)));
        lemma_slot_check(y, true, false, wr);
        lemma_slot_step(y, true, false, wr);
    } else {
        lemma_slot_none(y, wr);
    }
    // `W`'s step.
    if x.chosen {
        lemma_slot_check(x, lw, fw, wr);
        if x.anc & 2u8 != 0u8 {
            assert(!lw && !fw);
        }
    } else {
        lemma_slot_none(x, wr);
    }
    if go && x.chosen && x.anc & 2u8 == 0u8 {
        assert(m1.t == TSlot::Open(slot_summ(y), true));
        assert((slot_summ(y) is Written) == wr);
        assert(w_step(slot_node(x), b1.w, wr) == kstep(slot_node(x), kind_of(lw, fw), wr));
    }
    let o1 = wm_end(m1, b1, false, true);
    let o2 = wm_end(m2, kbits_of(tag, 2u8, 1u8), true, false);
    assert(same_out(r.0, o1));
    if o1 is Ok {
        let ok = r.0 == WATCHED_OK;
        assert(ok);
        let y1 = step_fn(y, lt, ft, wr);
        assert(slot_node(y1) == slot_node(y));
        assert(slot_ok(y1));
        lemma_slot_keep(y, lt, ft, wr);
        lemma_slot_unprotect(y1);
        lemma_unprotect_keep(y1, true);
        let x1 = step_fn(x, lw, fw, wr);
        lemma_unprotect_keep(x1, false);
        if x.chosen {
            lemma_slot_keep(x, lw, fw, wr);
            lemma_slot_step(x, lw, fw, wr);
            if x.protected {
                if lw {
                    lemma_end_local_noop(slot_node(y), slot_node(x));
                    assert(slot_node(x1) == slot_node(x));
                } else if fw {
                    lemma_slot_summ(x, lw, fw, wr);
                }
                assert(slot_summ(x1) == slot_summ(x));
            }
            if x.anc & 2u8 != 0u8 && x.protected {
                assert(kstep(slot_node(y), kind_of(lt, ft), wr) == Some(slot_node(y1)));
                lemma_anc_ok_step(slot_node(x), slot_node(y), K::N, kind_of(lt, ft), wr);
                lemma_anc_ok_unprotect(slot_node(x), slot_node(y1));
            }
        } else {
            lemma_slot_keep(x, lw, fw, wr);
        }
        assert(r.1.w == x1);
        assert(r.1.t == unprotect_fn(y1, true));
        lemma_kviews_of(s1, r.1);
        assert(kview_wt(r.1) == o1->Ok_0);
        assert(kview_tw(r.1) == o2->Ok_0);
        assert(same_wt_k(s1, r.1));
        lemma_ksinv_new(s1, r.1);
    }
}

/// The end of `W`'s protector: the first view unprotects `w` (the access does not change it),
/// the second applies the protector end access of its `t` (`W`) to its `w` (`T`).
#[verifier::spinoff_prover]
pub proof fn lemma_kc_end_w(s: KState, tag: u8)
    requires
        ksinv(s),
        ktag_inv(s, tag),
        kis_w(s, tag),
    ensures
        ({
            let r = kend(s, tag);
            let o1 = wm_end(kview_wt(s), kbits_of(tag, 1u8, 2u8), true, false);
            let o2 = wm_end(kview_tw(s), kbits_of(tag, 2u8, 1u8), false, true);
            &&& r.0 == WATCHED_OK
            &&& o1 is Ok
            &&& !(o2 is Unsup)
            &&& o2 is Ok ==> {
                &&& ksinv(r.1)
                &&& kview_wt(r.1) == o1->Ok_0
                &&& kview_tw(r.1) == o2->Ok_0
                &&& same_wt_k(s, r.1)
            }
        }),
{
    hide(kend);
    hide(kend_skip);
    hide(check_fn);
    hide(step_fn);
    hide(unprotect_fn);
    hide(ksinv);
    lemma_kend_skip(s, tag);
    lemma_kend_shape(s, tag);
    lemma_kend_rest(s, tag);
    let s1 = kend_skip(s, tag);
    let r = kend(s, tag);
    let wr = kend_wr(s1, tag);
    let lw = kend_lw(s1, tag);
    let fw = kend_fw(s1, tag);
    let lt = kend_lt(s1, tag);
    let ft = kend_ft(s1, tag);
    let x = s1.w;
    let y = s1.t;
    reveal(ksinv);
    lemma_same_wt_k(s, s1, tag);
    assert(kdist(s.w, s.t));
    assert(!kis_t(s, tag));
    assert(x.anc == kbelow(tag));
    assert(x.chosen);
    let go = kend_go_w(s1, tag);
    assert(go == (x.protected && x.initialized && x.valid));
    assert(go == (x.protected && x.initialized)) by {
        if x.protected && x.initialized {
            assert(slot_node(x).protected && slot_node(x).initialized);
        }
    }
    assert(wr == (go && slot_perm(x) == Perm::Active));
    assert(!fw);
    assert(lw == go);
    let m1 = kview_wt(s1);
    let m2 = kview_tw(s1);
    let b2 = kbits_of(tag, 2u8, 1u8);
    assert(b2.w == (x.anc & 2u8 != 0u8));
    // `W`'s own step: none.
    if go {
        lemma_end_self_noop(slot_node(x));
        assert(kstep(slot_node(x), K::L, wr) == Some(slot_node(x)));
        lemma_slot_check(x, true, false, wr);
        lemma_slot_step(x, true, false, wr);
    } else {
        lemma_slot_none(x, wr);
    }
    // `T`'s step.
    if y.chosen {
        lemma_slot_check(y, lt, ft, wr);
        if y.anc & 1u8 != 0u8 {
            assert(!lt && !ft);
        }
    } else {
        lemma_slot_none(y, wr);
    }
    if go && y.chosen && y.anc & 1u8 == 0u8 {
        assert(m2.t == TSlot::Open(slot_summ(x), true));
        assert((slot_summ(x) is Written) == wr);
        assert(w_step(slot_node(y), b2.w, wr) == kstep(slot_node(y), kind_of(lt, ft), wr));
    }
    let o1 = wm_end(m1, kbits_of(tag, 1u8, 2u8), true, false);
    let o2 = wm_end(m2, b2, false, true);
    assert(r.0 == WATCHED_OK);
    if o2 is Ok {
        let x1 = step_fn(x, lw, fw, wr);
        assert(slot_node(x1) == slot_node(x));
        assert(slot_ok(x1));
        lemma_slot_keep(x, lw, fw, wr);
        lemma_slot_unprotect(x1);
        lemma_unprotect_keep(x1, true);
        let y1 = step_fn(y, lt, ft, wr);
        lemma_unprotect_keep(y1, false);
        if y.chosen {
            lemma_slot_keep(y, lt, ft, wr);
            lemma_slot_step(y, lt, ft, wr);
            if y.protected {
                if lt {
                    lemma_end_local_noop(slot_node(x), slot_node(y));
                    assert(slot_node(y1) == slot_node(y));
                } else if ft {
                    lemma_slot_summ(y, lt, ft, wr);
                }
                assert(slot_summ(y1) == slot_summ(y));
            }
            if y.anc & 1u8 != 0u8 && y.protected {
                assert(kstep(slot_node(x), kind_of(lw, fw), wr) == Some(slot_node(x1)));
                lemma_anc_ok_step(slot_node(y), slot_node(x), K::N, kind_of(lw, fw), wr);
                lemma_anc_ok_unprotect(slot_node(y), slot_node(x1));
            }
        } else {
            lemma_slot_keep(y, lt, ft, wr);
        }
        assert(r.1.w == unprotect_fn(x1, true));
        assert(r.1.t == y1);
        lemma_kviews_of(s1, r.1);
        assert(kview_wt(r.1) == o1->Ok_0);
        assert(kview_tw(r.1) == o2->Ok_0);
        assert(same_wt_k(s1, r.1));
        lemma_ksinv_new(s1, r.1);
    }
}

/// The end of the protector of a tag that is neither `W`'s nor `T`'s own reference: no access
/// reaches them.
#[verifier::spinoff_prover]
pub proof fn lemma_kc_end_none(s: KState, tag: u8)
    requires
        ksinv(s),
        ktag_inv(s, tag),
        !kis_w(s, tag),
        !kis_t(s, tag),
    ensures
        ({
            let r = kend(s, tag);
            &&& r.0 == WATCHED_OK
            &&& wm_end(kview_wt(s), kbits_of(tag, 1u8, 2u8), false, false) == WOut::Ok(kview_wt(s))
            &&& wm_end(kview_tw(s), kbits_of(tag, 2u8, 1u8), false, false) == WOut::Ok(kview_tw(s))
            &&& ksinv(r.1)
            &&& kview_wt(r.1) == kview_wt(s)
            &&& kview_tw(r.1) == kview_tw(s)
            &&& same_wt_k(s, r.1)
        }),
{
    hide(kend);
    hide(kend_skip);
    hide(check_fn);
    hide(step_fn);
    hide(unprotect_fn);
    hide(ksinv);
    lemma_kend_skip(s, tag);
    lemma_kend_shape(s, tag);
    lemma_kend_rest(s, tag);
    let s1 = kend_skip(s, tag);
    let r = kend(s, tag);
    let x = s1.w;
    let y = s1.t;
    let wr = kend_wr(s1, tag);
    lemma_same_wt_k(s, s1, tag);
    assert(!kend_lw(s1, tag) && !kend_fw(s1, tag) && !kend_lt(s1, tag) && !kend_ft(s1, tag));
    lemma_slot_none(x, wr);
    lemma_slot_none(y, wr);
    lemma_unprotect_keep(x, false);
    lemma_unprotect_keep(y, false);
    assert(r.1.w == x);
    assert(r.1.t == y);
    lemma_kviews_of(s1, r.1);
    assert(same_wt_k(s1, r.1));
    reveal(ksinv);
    lemma_ksinv_new(s1, r.1);
}

/// The end of a protector: the code's verdict is the first view's, and both views step as the
/// watched monitor does.
pub proof fn lemma_kc_end(d: KDrv, d1: WDrv, d2: WDrv, t: nat)
    requires
        kirel(d, d1, d2),
        t < d.tags.len(),
    ensures
        ({
            let r = kend(d.s, d.tags[t as int]);
            let o1 = wm_end(d1.m, d1.bits[t as int], d1.wtag == Some(t), d1.ttag == Some(t));
            let o2 = wm_end(d2.m, d2.bits[t as int], d2.wtag == Some(t), d2.ttag == Some(t));
            &&& same_out(r.0, o1)
            &&& !(o1 is Unsup) && !(o2 is Unsup)
            &&& o1 is Ok && o2 is Ok ==> kirel(KDrv { s: r.1, ..d }, WDrv { m: o1->Ok_0, ..d1 },
                WDrv { m: o2->Ok_0, ..d2 })
        }),
{
    hide(kend);
    hide(wm_end);
    reveal(kirel);
    let s = d.s;
    let tag = d.tags[t as int];
    assert(ktag_inv(s, tag));
    assert(d1.bits[t as int] == kbits_of(tag, 1u8, 2u8));
    assert(d2.bits[t as int] == kbits_of(tag, 2u8, 1u8));
    assert((d1.wtag == Some(t)) == kis_w(s, tag));
    assert((d1.ttag == Some(t)) == kis_t(s, tag));
    let r = kend(s, tag);
    if kis_w(s, tag) {
        lemma_kc_end_w(s, tag);
    } else if kis_t(s, tag) {
        lemma_kc_end_t(s, tag);
    } else {
        lemma_kc_end_none(s, tag);
        reveal(wm_end);
    }
    let o1 = wm_end(d1.m, d1.bits[t as int], d1.wtag == Some(t), d1.ttag == Some(t));
    let o2 = wm_end(d2.m, d2.bits[t as int], d2.wtag == Some(t), d2.ttag == Some(t));
    if o1 is Ok && o2 is Ok {
        assert forall|i: int| #![trigger d.tags[i]] 0 <= i < d.tags.len() implies {
            &&& ktag_inv(r.1, d.tags[i])
            &&& kis_w(r.1, d.tags[i]) == kis_w(s, d.tags[i])
            &&& kis_t(r.1, d.tags[i]) == kis_t(s, d.tags[i])
        } by {
            lemma_same_wt_k(s, r.1, d.tags[i]);
        }
        assert(kirel(KDrv { s: r.1, ..d }, WDrv { m: o1->Ok_0, ..d1 }, WDrv { m: o2->Ok_0, ..d2 }));
    }
}

// =============================================================================================
// Deallocation and exposure
// =============================================================================================

/// A deallocation: a write access, then undefined behavior if `w` is strongly protected and
/// initialized.
pub proof fn lemma_kc_dealloc(d: KDrv, d1: WDrv, d2: WDrv, p: TPtr)
    requires
        kirel(d, d1, d2),
        !(p is Int),
    ensures
        ({
            let r = kdealloc(d.s, kitag(d, p), true);
            let o1 = wm_dealloc(d1.m, wptr(d1, p));
            let o2 = wm_dealloc(d2.m, wptr(d2, p));
            &&& same_out(r.0, o1)
            &&& (o2 is Unsup) == (o1 is Unsup)
            &&& o1 is Ok && o2 is Ok ==> kirel(KDrv { s: r.1, ..d }, WDrv { m: o1->Ok_0, ..d1 },
                WDrv { m: o2->Ok_0, ..d2 })
        }),
{
    hide(kaccess);
    lemma_kc_access(d, d1, d2, p, true);
}

/// The invariants carry over to a state whose slots keep their tags and whose `W` and `T`
/// keep their nodes, when only exposures changed.
#[verifier::spinoff_prover]
pub proof fn lemma_ksinv_transfer2(s: KState, s1: KState)
    requires
        ksinv(s),
        s1.lost == s.lost,
        same_tags(s, s1),
        slot_inv(s1.w, 1u8),
        slot_inv(s1.t, 2u8),
        slot_node(s1.w) == slot_node(s.w),
        slot_node(s1.t) == slot_node(s.t),
        s1.w.protected == s.w.protected && s1.t.protected == s.t.protected,
        s1.tree_count == s.tree_count,
        s1.exposed_values == s.exposed_values,
        s1.cell == s.cell,
        s1.cexposed == s.cexposed,
        !s1.e1.chosen ==> !s1.e1.exposed,
        !s1.e2.chosen ==> !s1.e2.exposed,
        !s1.e3.chosen ==> !s1.e3.exposed,
        !s1.e4.chosen ==> !s1.e4.exposed,
    ensures
        ksinv(s1),
{
    lemma_kchosen_same(s, s1);
}

/// The exposure of one slot by a tag whose `below` is `b`.
pub open spec fn kexp_slot_fn(x: WatchedSlot, b: u8) -> WatchedSlot {
    WatchedSlot { exposed: x.exposed || (x.chosen && x.anc == b), ..x }
}

/// `kexpose` of a slot's own reference or `Cell` mark, as a state.
pub open spec fn kexpose_own_state(s: KState, b: u8) -> KState {
    KState {
        w: kexp_slot_fn(s.w, b),
        t: kexp_slot_fn(s.t, b),
        e1: kexp_slot_fn(s.e1, b),
        e2: kexp_slot_fn(s.e2, b),
        e3: kexp_slot_fn(s.e3, b),
        e4: kexp_slot_fn(s.e4, b),
        unknown_exposed: s.unknown_exposed || kslot_of(s, b) == 0u8,
        ..s
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_kexpose_own_shape(s: KState, tag: u8)
    requires
        0x40u8 <= tag && tag < 0x80u8,
    ensures
        kexpose(s, tag, true) == (true, kexpose_own_state(s, tag & 63u8)),
{
}

/// The exposure of one slot.
pub proof fn lemma_kexp_slot(x: WatchedSlot, b: u8, own: u8)
    ensures
        ({
            let y = kexp_slot_fn(x, b);
            &&& slot_inv(x, own) ==> slot_inv(y, own)
            &&& slot_node(y) == slot_node(x)
            &&& wview(y) == wview(x)
            &&& tview(y) == tview(x)
            &&& y.chosen == x.chosen && y.anc == x.anc && y.tree == x.tree
            &&& y.protected == x.protected
            &&& !x.chosen ==> y == x
            &&& x.chosen && x.anc == b ==> y.exposed
        }),
{
}

/// The slots' invariants.
pub proof fn lemma_ksinv_slots(s: KState)
    requires
        ksinv(s),
    ensures
        slot_inv(s.w, 1u8),
        slot_inv(s.t, 2u8),
        !s.e1.chosen ==> !s.e1.exposed,
        !s.e2.chosen ==> !s.e2.exposed,
        !s.e3.chosen ==> !s.e3.exposed,
        !s.e4.chosen ==> !s.e4.exposed,
        s.tree_count == 0 && !s.exposed_values,
{
}

/// The exposure of a slot's own reference or `Cell` mark keeps the invariants.
#[verifier::spinoff_prover]
pub proof fn lemma_kexpose_own_inv(s: KState, b: u8)
    requires
        ksinv(s),
    ensures
        ksinv(kexpose_own_state(s, b)),
        same_tags(s, kexpose_own_state(s, b)),
{
    hide(kexp_slot_fn);
    hide(ksinv);
    hide(slot_inv);
    hide(slot_node);
    hide(wview);
    hide(tview);
    let s2 = kexpose_own_state(s, b);
    lemma_ksinv_slots(s);
    lemma_kexp_slot(s.w, b, 1u8);
    lemma_kexp_slot(s.t, b, 2u8);
    lemma_kexp_slot(s.e1, b, 4u8);
    lemma_kexp_slot(s.e2, b, 8u8);
    lemma_kexp_slot(s.e3, b, 16u8);
    lemma_kexp_slot(s.e4, b, 32u8);
    assert(same_tags(s, s2));
    lemma_ksinv_transfer2(s, s2);
}

/// The exposure of a slot's own reference or `Cell` mark exposes something.
#[verifier::spinoff_prover]
pub proof fn lemma_kexpose_own_views(s: KState, b: u8)
    requires
        kslot_of(s, b) != 0u8,
    ensures
        kview_wt(kexpose_own_state(s, b)) == (WMon { exposed: true, ..kview_wt(s) }),
        kview_tw(kexpose_own_state(s, b)) == (WMon { exposed: true, ..kview_tw(s) }),
{
    hide(kexp_slot_fn);
    hide(kslot_of);
    hide(slot_node);
    hide(wview);
    hide(tview);
    let s2 = kexpose_own_state(s, b);
    lemma_kslot_of_has(s, b);
    lemma_kexp_slot(s.w, b, 1u8);
    lemma_kexp_slot(s.t, b, 2u8);
    lemma_kexp_slot(s.e1, b, 4u8);
    lemma_kexp_slot(s.e2, b, 8u8);
    lemma_kexp_slot(s.e3, b, 16u8);
    lemma_kexp_slot(s.e4, b, 32u8);
    assert(kiexposed(s2));
}

/// The exposure of a slot's own reference or `Cell` mark, on a state.
pub proof fn lemma_kexpose_own_state(s: KState, b: u8)
    requires
        ksinv(s),
        kslot_of(s, b) != 0u8,
    ensures
        ({
            let s2 = kexpose_own_state(s, b);
            &&& ksinv(s2)
            &&& kview_wt(s2) == (WMon { exposed: true, ..kview_wt(s) })
            &&& kview_tw(s2) == (WMon { exposed: true, ..kview_tw(s) })
            &&& same_tags(s, s2)
        }),
{
    hide(kexpose_own_state);
    hide(ksinv);
    hide(kview_wt);
    hide(kview_tw);
    hide(same_tags);
    lemma_kexpose_own_inv(s, b);
    lemma_kexpose_own_views(s, b);
}

/// The exposure of a slot's own reference or `Cell` mark.
pub proof fn lemma_kc_expose_own(s: KState, tag: u8)
    requires
        ksinv(s),
        ktag_inv(s, tag),
        0x40u8 <= tag && tag < 0x80u8,
    ensures
        ({
            let s2 = kexpose(s, tag, true).1;
            &&& kexpose(s, tag, true).0
            &&& ksinv(s2)
            &&& kview_wt(s2) == (WMon { exposed: true, ..kview_wt(s) })
            &&& kview_tw(s2) == (WMon { exposed: true, ..kview_tw(s) })
            &&& same_tags(s, s2)
        }),
{
    hide(kexpose);
    hide(kexpose_own_state);
    lemma_kexpose_own_shape(s, tag);
    assert(kbelow(tag) == tag & 63u8);
    lemma_kexpose_own_state(s, tag & 63u8);
}

/// The exposure of a pointer, when the code does not stop the run (`watched_expose` returns
/// true): something is exposed, and nothing else changes for the views.
#[verifier::spinoff_prover]
pub proof fn lemma_kc_expose_known(s: KState, tag: u8)
    requires
        ksinv(s),
        tag == WATCHED_UNKNOWN_TAG || ktag_inv(s, tag),
        kexpose(s, tag, true).0,
    ensures
        ({
            let s2 = kexpose(s, tag, true).1;
            &&& ksinv(s2)
            &&& kview_wt(s2) == (WMon { exposed: true, ..kview_wt(s) })
            &&& kview_tw(s2) == (WMon { exposed: true, ..kview_tw(s) })
            &&& same_tags(s, s2)
        }),
{
    let s2 = kexpose(s, tag, true).1;
    if tag != WATCHED_UNKNOWN_TAG && 0x40u8 <= tag && tag < 0x80u8 {
        lemma_kc_expose_own(s, tag);
    } else if tag != WATCHED_UNKNOWN_TAG && 0x80u8 <= tag && tag < 0xC0u8 {
        // A `Cell` mark, with no wildcard tree: the slot's `Cell` exposure, or the root's.
        lemma_kc_expose_cell(s, tag);
    } else {
        assert(tag >> 6u8 != 2u8) by (bit_vector)
            requires
                !(0x80u8 <= tag && tag < 0xC0u8),
        ;
        assert(!kcell_mark_first(s, tag));
        if tag == WATCHED_UNKNOWN_TAG {
            assert(s2 == KState { unknown_exposed: true, ..s });
        } else if tag == 0u8 {
            assert(s2 == KState { root_exposed: true, ..s });
        } else {
            assert(tag <= 0xCDu8);
            assert(s2 == KState { many_exposed: true, ..s });
        }
        lemma_kchosen_same(s, s2);
        assert(kiexposed(s2));
    }
}

/// An `m6` mask of stronger conditions is inside the other.
pub proof fn lemma_m6_sub(a0: bool, a1: bool, a2: bool, a3: bool, a4: bool, a5: bool, b0: bool,
    b1: bool, b2: bool, b3: bool, b4: bool, b5: bool)
    requires
        b0 ==> a0,
        b1 ==> a1,
        b2 ==> a2,
        b3 ==> a3,
        b4 ==> a4,
        b5 ==> a5,
    ensures
        m6(b0, b1, b2, b3, b4, b5) & !m6(a0, a1, a2, a3, a4, a5) == 0u8,
{
    let x0: u8 = if a0 { 1u8 } else { 0u8 };
    let x1: u8 = if a1 { 2u8 } else { 0u8 };
    let x2: u8 = if a2 { 4u8 } else { 0u8 };
    let x3: u8 = if a3 { 8u8 } else { 0u8 };
    let x4: u8 = if a4 { 16u8 } else { 0u8 };
    let x5: u8 = if a5 { 32u8 } else { 0u8 };
    let y0: u8 = if b0 { 1u8 } else { 0u8 };
    let y1: u8 = if b1 { 2u8 } else { 0u8 };
    let y2: u8 = if b2 { 4u8 } else { 0u8 };
    let y3: u8 = if b3 { 8u8 } else { 0u8 };
    let y4: u8 = if b4 { 16u8 } else { 0u8 };
    let y5: u8 = if b5 { 32u8 } else { 0u8 };
    assert((y0 | y1 | y2 | y3 | y4 | y5) & !(x0 | x1 | x2 | x3 | x4 | x5) == 0u8) by (bit_vector)
        requires
            x0 == 0 || x0 == 1,
            x1 == 0 || x1 == 2,
            x2 == 0 || x2 == 4,
            x3 == 0 || x3 == 8,
            x4 == 0 || x4 == 16,
            x5 == 0 || x5 == 32,
            y0 == 0 || y0 == 1,
            y1 == 0 || y1 == 2,
            y2 == 0 || y2 == 4,
            y3 == 0 || y3 == 8,
            y4 == 0 || y4 == 16,
            y5 == 0 || y5 == 32,
            y0 == 1 ==> x0 == 1,
            y1 == 2 ==> x1 == 2,
            y2 == 4 ==> x2 == 4,
            y3 == 8 ==> x3 == 8,
            y4 == 16 ==> x4 == 16,
            y5 == 32 ==> x5 == 32,
    ;
}

/// The slot `kslot_of` finds is filled.
pub proof fn lemma_kslot_of_chosen(s: KState, b: u8)
    ensures
        kslot_of(s, b) & !kchosen(s) == 0u8,
{
    lemma_m6_sub(s.w.chosen, s.t.chosen, s.e1.chosen, s.e2.chosen, s.e3.chosen, s.e4.chosen,
        s.w.chosen && s.w.anc == b, s.t.chosen && s.t.anc == b, s.e1.chosen && s.e1.anc == b,
        s.e2.chosen && s.e2.anc == b, s.e3.chosen && s.e3.anc == b, s.e4.chosen && s.e4.anc == b);
}

/// The exposure of a `Cell` mark, without wildcard trees.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_kc_expose_cell(s: KState, tag: u8)
    requires
        ksinv(s),
        ktag_inv(s, tag),
        0x80u8 <= tag && tag < 0xC0u8,
    ensures
        ({
            let s2 = kexpose(s, tag, true).1;
            &&& kexpose(s, tag, true).0
            &&& ksinv(s2)
            &&& kview_wt(s2) == (WMon { exposed: true, ..kview_wt(s) })
            &&& kview_tw(s2) == (WMon { exposed: true, ..kview_tw(s) })
            &&& same_tags(s, s2)
        }),
{
    let b = tag & 63u8;
    assert(tag >> 6u8 == 2u8 && (b != 0u8 ==> tag != 0x80u8)) by (bit_vector)
        requires
            0x80u8 <= tag && tag < 0xC0u8,
            b == tag & 63u8,
    ;
    assert(kbelow(tag) == b);
    assert(kcell_mark_first(s, tag));
    let s2 = kexpose(s, tag, true).1;
    if b == 0u8 {
        assert(s2 == KState { root_exposed: true, ..s });
        lemma_kchosen_same(s, s2);
        assert(kiexposed(s2));
    } else {
        let which = kslot_of(s, b);
        let c = kchosen(s);
        let x0 = s.cexposed;
        lemma_kslot_of_chosen(s, b);
        assert((x0 | which) & !c == 0u8) by (bit_vector)
            requires
                x0 & !c == 0u8,
                which & !c == 0u8,
        ;
        assert(which != 0u8);
        assert(x0 | which != 0u8) by (bit_vector)
            requires
                which != 0u8,
        ;
        assert(s2 == KState { cexposed: x0 | which, ..s });
        lemma_kchosen_same(s, s2);
        assert(kiexposed(s2));
    }
}

/// An exposure: both views record it.
pub proof fn lemma_kc_expose(d: KDrv, d1: WDrv, d2: WDrv, p: TPtr)
    requires
        kirel(d, d1, d2),
        !(p is Int),
        kexpose(d.s, kitag(d, p), true).0,
    ensures
        kirel(KDrv { s: kexpose(d.s, kitag(d, p), true).1, ..d }, WDrv {
            m: wm_expose(d1.m, wptr(d1, p)),
            ..d1
        }, WDrv { m: wm_expose(d2.m, wptr(d2, p)), ..d2 }),
{
    hide(kexpose);
    reveal(kirel);
    let s = d.s;
    let tag = kitag(d, p);
    if p is Tag && p->Tag_0 < d.tags.len() {
        let e = p->Tag_0 as int;
        assert(tag == d.tags[e]);
        assert(ktag_inv(s, tag));
    } else {
        assert(tag == WATCHED_UNKNOWN_TAG);
    }
    lemma_kc_expose_known(s, tag);
    let s2 = kexpose(s, tag, true).1;
    assert forall|i: int| #![trigger d.tags[i]] 0 <= i < d.tags.len() implies {
        &&& ktag_inv(s2, d.tags[i])
        &&& kis_w(s2, d.tags[i]) == kis_w(s, d.tags[i])
        &&& kis_t(s2, d.tags[i]) == kis_t(s, d.tags[i])
    } by {
        lemma_same_wt_k(s, s2, d.tags[i]);
    }
}

// =============================================================================================
// Runs
// =============================================================================================

/// One event of the code, as the instrumentation emits it at the tracked byte, and the code it
/// reports (as `watched_compose.rs`'s `istep`).
pub open spec fn kistep(ch: spec_fn(nat) -> u8, d: KDrv, ev: TEv, code: u8, d2: KDrv) -> bool {
    match ev {
        TEv::Access(p, wr) => {
            let r = kaccess(d.s, kitag(d, p), wr, true);
            code == r.0 && d2 == KDrv { s: r.1, ..d }
        },
        TEv::Retag(p, g) => {
            let tag = kitag(d, p);
            let rd = if g.covers && !new_is_cell(g) {
                kaccess(d.s, tag, false, true)
            } else {
                (WATCHED_OK, d.s)
            };
            let n = d.tags.len();
            &&& code == rd.0
            &&& d2.s == knb_state(rd.1, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared,
                g.is_protected, g.is_strong, ch(n), true)
            &&& d2 == kinew(ch(n), KDrv { s: rd.1, ..d }, p, g, d2.s)
        },
        TEv::EndProt(t) => if t < d.tags.len() {
            let r = kend(d.s, d.tags[t as int]);
            code == r.0 && d2 == KDrv { s: r.1, ..d }
        } else {
            code == WATCHED_OK && d2 == d
        },
        TEv::Dealloc(p) => {
            let r = kdealloc(d.s, kitag(d, p), true);
            code == r.0 && d2 == KDrv { s: r.1, ..d }
        },
        TEv::Expose(p) => {
            let r = kexpose(d.s, kitag(d, p), true);
            r.0 && code == WATCHED_OK && d2 == KDrv { s: r.1, ..d }
        },
    }
}

pub proof fn lemma_kirel_lens(d: KDrv, d1: WDrv, d2: WDrv)
    requires
        kirel(d, d1, d2),
    ensures
        d1.bits.len() == d.tags.len(),
        d2.bits.len() == d.tags.len(),
        d.fw.len() == d.tags.len(),
        d.ft.len() == d.tags.len(),
{
    reveal(kirel);
}

/// The premises of a step lemma.
pub open spec fn kstep_pre(ch: spec_fn(nat) -> u8, pw: spec_fn(nat) -> bool,
    pt: spec_fn(nat) -> bool, d: KDrv, d1: WDrv, d2: WDrv, ev: TEv, code: u8, di: KDrv) -> bool {
    &&& kirel(d, d1, d2)
    &&& kistep(ch, d, ev, code, di)
    &&& no_int_ev(ev)
    &&& di.tags.len() == d.tags.len() + 1 ==> pw(d.tags.len()) == di.fw[d.tags.len() as int]
        && pt(d.tags.len()) == di.ft[d.tags.len() as int]
}

/// The conclusions of a step lemma.
pub open spec fn kstep_post(pw: spec_fn(nat) -> bool, pt: spec_fn(nat) -> bool, d1: WDrv,
    d2: WDrv, ev: TEv, code: u8, di: KDrv) -> bool {
    &&& same_dout(code, drv_step(pw, pt, d1, ev))
    &&& drv_step(pw, pt, d1, ev) is Ok && drv_step(pt, pw, d2, ev) is Ok ==> kirel(di, drv_step(
        pw, pt, d1, ev)->Ok_0, drv_step(pt, pw, d2, ev)->Ok_0)
}

pub proof fn lemma_kc_step_access(ch: spec_fn(nat) -> u8, pw: spec_fn(nat) -> bool,
    pt: spec_fn(nat) -> bool, d: KDrv, d1: WDrv, d2: WDrv, ev: TEv, code: u8, di: KDrv)
    requires
        kstep_pre(ch, pw, pt, d, d1, d2, ev, code, di),
        ev is Access,
    ensures
        kstep_post(pw, pt, d1, d2, ev, code, di),
{
    hide(kaccess);
    lemma_kc_access(d, d1, d2, ev->Access_0, ev->Access_1);
}

pub proof fn lemma_kc_step_end(ch: spec_fn(nat) -> u8, pw: spec_fn(nat) -> bool,
    pt: spec_fn(nat) -> bool, d: KDrv, d1: WDrv, d2: WDrv, ev: TEv, code: u8, di: KDrv)
    requires
        kstep_pre(ch, pw, pt, d, d1, d2, ev, code, di),
        ev is EndProt,
    ensures
        kstep_post(pw, pt, d1, d2, ev, code, di),
{
    hide(kend);
    lemma_kirel_lens(d, d1, d2);
    let t = ev->EndProt_0;
    if t < d.tags.len() {
        lemma_kc_end(d, d1, d2, t);
    } else {
        reveal(kirel);
    }
}

pub proof fn lemma_kc_step_dealloc(ch: spec_fn(nat) -> u8, pw: spec_fn(nat) -> bool,
    pt: spec_fn(nat) -> bool, d: KDrv, d1: WDrv, d2: WDrv, ev: TEv, code: u8, di: KDrv)
    requires
        kstep_pre(ch, pw, pt, d, d1, d2, ev, code, di),
        ev is Dealloc,
    ensures
        kstep_post(pw, pt, d1, d2, ev, code, di),
{
    hide(kdealloc);
    lemma_kc_dealloc(d, d1, d2, ev->Dealloc_0);
}

#[verifier::spinoff_prover]
pub proof fn lemma_kc_step_retag(ch: spec_fn(nat) -> u8, pw: spec_fn(nat) -> bool,
    pt: spec_fn(nat) -> bool, d: KDrv, d1: WDrv, d2: WDrv, ev: TEv, code: u8, di: KDrv)
    requires
        kstep_pre(ch, pw, pt, d, d1, d2, ev, code, di),
        ev is Retag,
    ensures
        kstep_post(pw, pt, d1, d2, ev, code, di),
{
    hide(kaccess);
    hide(kend);
    hide(kdealloc);
    hide(kexpose);
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    let p = ev->Retag_0;
    let g = ev->Retag_1;
    lemma_kirel_lens(d, d1, d2);
    let n = d.tags.len();
    lemma_drv_retag(pw, pt, d1, p, g);
    lemma_drv_retag(pt, pw, d2, p, g);
    let tag = kitag(d, p);
    let rdd = g.covers && !new_is_cell(g);
    let rd = if rdd {
        kaccess(d.s, tag, false, true)
    } else {
        (WATCHED_OK, d.s)
    };
    let o1 = wm_access(d1.m, wptr(d1, p), false);
    let o2 = wm_access(d2.m, wptr(d2, p), false);
    if rdd {
        lemma_kc_access(d, d1, d2, p, false);
    }
    if rd.0 == WATCHED_OK {
        let dm = KDrv { s: rd.1, ..d };
        let e1 = if rdd { WDrv { m: o1->Ok_0, ..d1 } } else { d1 };
        let e2 = if rdd { WDrv { m: o2->Ok_0, ..d2 } } else { d2 };
        if drv_step(pt, pw, d2, ev) is Ok {
            assert(kirel(dm, e1, e2));
            assert(kitag(dm, p) == tag);
            if tag != WATCHED_UNKNOWN_TAG {
                reveal(kirel);
                let e = p->Tag_0 as int;
                assert(tag == dm.tags[e]);
                assert(ktag_inv(rd.1, tag));
                assert(di.tags.len() == n + 1) by {
                    lemma_kc_new_known(rd.1, di.s, tag, g, ch(n));
                }
            }
            lemma_kc_new(dm, e1, e2, p, g, ch(n), di.s, pw(n), pt(n));
        }
    }
}

pub proof fn lemma_kc_step_expose(ch: spec_fn(nat) -> u8, pw: spec_fn(nat) -> bool,
    pt: spec_fn(nat) -> bool, d: KDrv, d1: WDrv, d2: WDrv, ev: TEv, code: u8, di: KDrv)
    requires
        kstep_pre(ch, pw, pt, d, d1, d2, ev, code, di),
        ev is Expose,
    ensures
        kstep_post(pw, pt, d1, d2, ev, code, di),
{
    hide(kexpose);
    lemma_kc_expose(d, d1, d2, ev->Expose_0);
}

/// One event: the code's verdict is the first view's, and both views step as the watched
/// monitor does, when the views' choices are the slots the code fills.
pub proof fn lemma_kc_step(ch: spec_fn(nat) -> u8, pw: spec_fn(nat) -> bool,
    pt: spec_fn(nat) -> bool, d: KDrv, d1: WDrv, d2: WDrv, ev: TEv, code: u8, di: KDrv)
    requires
        kstep_pre(ch, pw, pt, d, d1, d2, ev, code, di),
    ensures
        kstep_post(pw, pt, d1, d2, ev, code, di),
{
    match ev {
        TEv::Access(..) => lemma_kc_step_access(ch, pw, pt, d, d1, d2, ev, code, di),
        TEv::Retag(..) => lemma_kc_step_retag(ch, pw, pt, d, d1, d2, ev, code, di),
        TEv::EndProt(..) => lemma_kc_step_end(ch, pw, pt, d, d1, d2, ev, code, di),
        TEv::Dealloc(..) => lemma_kc_step_dealloc(ch, pw, pt, d, d1, d2, ev, code, di),
        TEv::Expose(..) => lemma_kc_step_expose(ch, pw, pt, d, d1, d2, ev, code, di),
    }
}

/// The code's initial state: `watched_initialize` (with any number of exposure slots), and the
/// root's tag.
pub open spec fn kiinit(d: KDrv) -> bool {
    &&& kinit(d.s, d.s.tracked_object_id, d.s.tracked_offset, d.s.expose_slots)
    &&& d.tags == seq![WATCHED_ROOT_TAG]
    &&& d.fw == seq![false]
    &&& d.ft == seq![false]
}

/// A run of the code on the events `evs` with the choices `ch`: its states and its codes.
pub open spec fn kitrace(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<KDrv>, codes: Seq<u8>)
    -> bool {
    &&& tr.len() == evs.len() + 1
    &&& codes.len() == evs.len()
    &&& kiinit(tr[0])
    &&& forall|k: int|
        0 <= k < evs.len() ==> #[trigger] kistep(ch, tr[k], evs[k], codes[k], tr[k + 1])
}

/// The views' choices are the slots the code fills.
pub open spec fn kchoices_ok(pw: spec_fn(nat) -> bool, pt: spec_fn(nat) -> bool, tr: Seq<KDrv>)
    -> bool {
    forall|k: int, n: int|
        #![trigger tr[k].fw[n]]
        0 <= k < tr.len() && 0 <= n < tr[k].fw.len() && n < tr[k].ft.len() ==> pw(n as nat)
            == tr[k].fw[n] && pt(n as nat) == tr[k].ft[n]
}

/// A step keeps the tags and fills, or adds one of each.
pub proof fn lemma_kistep_lens(ch: spec_fn(nat) -> u8, d: KDrv, ev: TEv, code: u8, di: KDrv)
    requires
        kistep(ch, d, ev, code, di),
    ensures
        (di.tags == d.tags && di.fw == d.fw && di.ft == d.ft) || (di.tags.len() == d.tags.len() + 1
            && di.fw == d.fw.push(di.fw.last()) && di.ft == d.ft.push(di.ft.last())
            && di.tags == d.tags.push(di.tags.last())),
{
    hide(kaccess);
    hide(kend);
    hide(kdealloc);
    hide(kexpose);
    hide(knb_state);
}

pub proof fn lemma_kirel_init(pw: spec_fn(nat) -> bool, pt: spec_fn(nat) -> bool, d: KDrv)
    requires
        kiinit(d),
        !pw(0),
        !pt(0),
    ensures
        kirel(d, drv_init(pw, pt), drv_init(pt, pw)),
{
    reveal(kirel);
    assert(0u8 & 1u8 == 0u8 && 0u8 & 2u8 == 0u8 && 0u8 & 3u8 == 0u8 && 0u8 & 63u8 == 0u8)
        by (bit_vector);
    let s = d.s;
    assert(s.w == slot_empty_fn() && s.t == slot_empty_fn());
    assert(kchosen(s) == 0u8) by {
        lemma_m6_bit6(false, false, false, false, false, false);
    }
    assert(0u8 & !0u8 == 0u8) by (bit_vector);
    assert(drv_init(pw, pt).bits[0] == kbits_of(0u8, 1u8, 2u8));
    assert(drv_init(pt, pw).bits[0] == kbits_of(0u8, 2u8, 1u8));
    assert(d.tags[0] == 0u8);
    assert(ktag_inv(s, 0u8));
    assert(ksinv(s));
}

/// The induction: on every prefix the tree accepts, the code reported `OK` at every event, and
/// its views are the two watched monitors' states.
pub proof fn lemma_kirun(ch: spec_fn(nat) -> u8, pw: spec_fn(nat) -> bool,
    pt: spec_fn(nat) -> bool, evs: Seq<TEv>, tr: Seq<KDrv>, codes: Seq<u8>, k: nat)
    requires
        kitrace(ch, evs, tr, codes),
        no_int(evs),
        kchoices_ok(pw, pt, tr),
        k <= evs.len(),
        tree_ok(evs.take(k as int)),
    ensures
        drv_run(pw, pt, evs.take(k as int)) is Ok,
        drv_run(pt, pw, evs.take(k as int)) is Ok,
        kirel(tr[k as int], drv_run(pw, pt, evs.take(k as int))->Ok_0, drv_run(pt, pw, evs.take(
            k as int))->Ok_0),
        forall|j: int| 0 <= j < k ==> codes[j] == WATCHED_OK,
    decreases k,
{
    hide(kistep);
    if k == 0 {
        assert(evs.take(0) =~= Seq::<TEv>::empty());
        assert(tr[0].fw[0] == false && tr[0].ft[0] == false);
        assert(!pw(0) && !pt(0));
        lemma_kirel_init(pw, pt, tr[0]);
    } else {
        let k1 = (k - 1) as nat;
        let pre = evs.take(k1 as int);
        let cur = evs.take(k as int);
        assert(cur.drop_last() =~= pre);
        assert(cur.last() == evs[k1 as int]);
        lemma_tree_prefix(cur);
        lemma_kirun(ch, pw, pt, evs, tr, codes, k1);
        assert(no_int(cur)) by {
            assert forall|i: int| 0 <= i < cur.len() implies #[trigger] no_int_ev(cur[i]) by {
                assert(cur[i] == evs[i]);
            }
        }
        theorem_exact_noint(pw, pt, cur);
        theorem_exact_noint(pt, pw, cur);
        let d1 = drv_run(pw, pt, pre)->Ok_0;
        let d2 = drv_run(pt, pw, pre)->Ok_0;
        assert(drv_run(pw, pt, cur) == drv_step(pw, pt, d1, evs[k1 as int]));
        assert(drv_run(pt, pw, cur) == drv_step(pt, pw, d2, evs[k1 as int]));
        let d = tr[k1 as int];
        let di = tr[k1 as int + 1];
        assert(di == tr[k as int]);
        assert(kistep(ch, tr[k1 as int], evs[k1 as int], codes[k1 as int], tr[k1 as int + 1]));
        lemma_kistep_lens(ch, d, evs[k1 as int], codes[k1 as int], di);
        lemma_kirel_lens(d, d1, d2);
        if di.tags.len() == d.tags.len() + 1 {
            let n = d.tags.len() as int;
            assert(di.fw[n] == di.fw.last() && di.ft[n] == di.ft.last());
            assert(pw(n as nat) == di.fw[n]);
        }
        assert(no_int_ev(evs[k1 as int]));
        lemma_kc_step(ch, pw, pt, d, d1, d2, evs[k1 as int], codes[k1 as int], di);
    }
}

/// The slots a run of the code fills, as the views' choices.
pub open spec fn kfills_w(tr: Seq<KDrv>) -> spec_fn(nat) -> bool {
    |n: nat| n < tr.last().fw.len() && tr.last().fw[n as int]
}

pub open spec fn kfills_t(tr: Seq<KDrv>) -> spec_fn(nat) -> bool {
    |n: nat| n < tr.last().ft.len() && tr.last().ft[n as int]
}

pub proof fn lemma_kfills_step(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<KDrv>,
    codes: Seq<u8>, k: int)
    requires
        kitrace(ch, evs, tr, codes),
        0 <= k < evs.len(),
    ensures
        tr[k].fw.len() <= tr[k + 1].fw.len(),
        tr[k].ft.len() <= tr[k + 1].ft.len(),
        forall|n: int|
            #![trigger tr[k].fw[n]]
            0 <= n < tr[k].fw.len() ==> tr[k + 1].fw[n] == tr[k].fw[n],
        forall|n: int|
            #![trigger tr[k].ft[n]]
            0 <= n < tr[k].ft.len() ==> tr[k + 1].ft[n] == tr[k].ft[n],
{
    hide(kistep);
    assert(kistep(ch, tr[k], evs[k], codes[k], tr[k + 1]));
    lemma_kistep_lens(ch, tr[k], evs[k], codes[k], tr[k + 1]);
}

pub proof fn lemma_kfills_grow2(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<KDrv>,
    codes: Seq<u8>, k: int, j: int)
    requires
        kitrace(ch, evs, tr, codes),
        0 <= k <= j < tr.len(),
    ensures
        tr[k].fw.len() <= tr[j].fw.len(),
        tr[k].ft.len() <= tr[j].ft.len(),
        forall|n: int|
            #![trigger tr[k].fw[n]]
            0 <= n < tr[k].fw.len() ==> tr[j].fw[n] == tr[k].fw[n],
        forall|n: int|
            #![trigger tr[k].ft[n]]
            0 <= n < tr[k].ft.len() ==> tr[j].ft[n] == tr[k].ft[n],
    decreases j - k,
{
    if j > k {
        lemma_kfills_grow2(ch, evs, tr, codes, k, j - 1);
        lemma_kfills_step(ch, evs, tr, codes, j - 1);
        assert(j - 1 + 1 == j);
        assert forall|n: int| #![trigger tr[k].fw[n]] 0 <= n < tr[k].fw.len() implies tr[j].fw[n]
            == tr[k].fw[n] by {
            assert(tr[j - 1].fw[n] == tr[k].fw[n]);
            assert(tr[j - 1 + 1].fw[n] == tr[j - 1].fw[n]);
        }
        assert forall|n: int| #![trigger tr[k].ft[n]] 0 <= n < tr[k].ft.len() implies tr[j].ft[n]
            == tr[k].ft[n] by {
            assert(tr[j - 1].ft[n] == tr[k].ft[n]);
            assert(tr[j - 1 + 1].ft[n] == tr[j - 1].ft[n]);
        }
    }
}

pub proof fn lemma_kfills_ok(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<KDrv>,
    codes: Seq<u8>)
    requires
        kitrace(ch, evs, tr, codes),
    ensures
        kchoices_ok(kfills_w(tr), kfills_t(tr), tr),
{
    assert forall|k: int, n: int|
        #![trigger tr[k].fw[n]]
        0 <= k < tr.len() && 0 <= n < tr[k].fw.len() && n < tr[k].ft.len() implies kfills_w(tr)(
        n as nat) == tr[k].fw[n] && kfills_t(tr)(n as nat) == tr[k].ft[n] by {
        lemma_kfills_grow2(ch, evs, tr, codes, k, tr.len() - 1);
        assert(tr[tr.len() - 1] == tr.last());
    }
}

// =============================================================================================
// The theorems for the `k`-slot monitor (both its mask code and its boolean code)
// =============================================================================================

/// Theorem 5k (the code follows the watched monitor, for any number of exposure slots). Take
/// any run of the code, on events without pointers created from integers (pointers may be
/// exposed), and any prefix of it that the tree semantics accepts. Then the code reported `OK`
/// at every event of the prefix; its view of `W` and `T` is the state of the watched monitor
/// that watches `W`'s tag as `w` and `T`'s as `t`, with the choices the code made, and its view
/// of `T` and `W` is the state of the monitor that watches them the other way round; at the
/// next event, the code reports what that first monitor reports.
pub proof fn theorem_kcode_follows(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<KDrv>,
    codes: Seq<u8>, k: nat)
    requires
        kitrace(ch, evs, tr, codes),
        no_int(evs),
        k <= evs.len(),
        tree_ok(evs.take(k as int)),
    ensures
        forall|j: int| 0 <= j < k ==> codes[j] == WATCHED_OK,
        drv_run(kfills_w(tr), kfills_t(tr), evs.take(k as int)) is Ok,
        drv_run(kfills_t(tr), kfills_w(tr), evs.take(k as int)) is Ok,
        kview_wt(tr[k as int].s) == drv_run(kfills_w(tr), kfills_t(tr), evs.take(k as int))->Ok_0.m,
        kview_tw(tr[k as int].s) == drv_run(kfills_t(tr), kfills_w(tr), evs.take(k as int))->Ok_0.m,
        k < evs.len() ==> same_dout(codes[k as int], drv_run(kfills_w(tr), kfills_t(tr), evs.take(
            k as int + 1))),
{
    hide(kistep);
    let pw = kfills_w(tr);
    let pt = kfills_t(tr);
    lemma_kfills_ok(ch, evs, tr, codes);
    lemma_kirun(ch, pw, pt, evs, tr, codes, k);
    let d1 = drv_run(pw, pt, evs.take(k as int))->Ok_0;
    let d2 = drv_run(pt, pw, evs.take(k as int))->Ok_0;
    assert(kview_wt(tr[k as int].s) == d1.m && kview_tw(tr[k as int].s) == d2.m) by {
        reveal(kirel);
    }
    if k < evs.len() {
        let cur = evs.take(k as int + 1);
        assert(cur.drop_last() =~= evs.take(k as int));
        assert(cur.last() == evs[k as int]);
        assert(drv_run(pw, pt, cur) == drv_step(pw, pt, d1, evs[k as int]));
        let d = tr[k as int];
        let di = tr[k as int + 1];
        assert(kistep(ch, tr[k as int], evs[k as int], codes[k as int], tr[k as int + 1]));
        lemma_kistep_lens(ch, d, evs[k as int], codes[k as int], di);
        lemma_kirel_lens(d, d1, d2);
        if di.tags.len() == d.tags.len() + 1 {
            let n = d.tags.len() as int;
            assert(di.fw[n] == di.fw.last() && di.ft[n] == di.ft.last());
            assert(pw(n as nat) == di.fw[n]);
        }
        assert(no_int_ev(evs[k as int]));
        lemma_kc_step(ch, pw, pt, d, d1, d2, evs[k as int], codes[k as int], di);
    }
}

/// Theorem 6k (no false alarm): in a run without pointers created from integers, if the tree
/// semantics accepts the run up to and including an event, the code reports `OK` at every
/// event up to it, whatever its choices and however many exposure slots it has.
pub proof fn theorem_kcode_no_false_alarm(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<KDrv>,
    codes: Seq<u8>, k: nat)
    requires
        kitrace(ch, evs, tr, codes),
        no_int(evs),
        k <= evs.len(),
        tree_ok(evs.take(k as int)),
    ensures
        forall|j: int| 0 <= j < k ==> codes[j] == WATCHED_OK,
{
    theorem_kcode_follows(ch, evs, tr, codes, k);
}

/// Theorem 7k (the same event, the same kind): in a run without pointers created from
/// integers, on a prefix the tree semantics accepts, if the code reports the next event as
/// undefined behavior, the tree rejects it as undefined behavior; if as unsupported, the tree
/// rejects it as unsupported; if the tree accepts it, the code reports `OK`.
pub proof fn theorem_kcode_same_event(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<KDrv>,
    codes: Seq<u8>, k: nat)
    requires
        kitrace(ch, evs, tr, codes),
        no_int(evs),
        k < evs.len(),
        tree_ok(evs.take(k as int)),
    ensures
        code_ub(codes[k as int]) ==> tree_run(evs.take(k as int + 1)) is Ub,
        code_unsup(codes[k as int]) ==> tree_run(evs.take(k as int + 1)) is Unsup,
        tree_ok(evs.take(k as int + 1)) ==> codes[k as int] == WATCHED_OK,
{
    let pw = kfills_w(tr);
    let pt = kfills_t(tr);
    theorem_kcode_follows(ch, evs, tr, codes, k);
    let pre = evs.take(k as int);
    let cur = evs.take(k as int + 1);
    assert(cur.drop_last() =~= pre);
    assert(cur.last() == evs[k as int]);
    assert(no_int(pre)) by {
        assert forall|i: int| 0 <= i < pre.len() implies #[trigger] no_int_ev(pre[i]) by {
            assert(pre[i] == evs[i]);
        }
    }
    lemma_sim_run(pw, pt, pre);
    lemma_no_wild_run(pw, pt, pre);
    let a = tree_run(pre)->Ok_0;
    let d = drv_run(pw, pt, pre)->Ok_0;
    assert(no_int_ev(evs[k as int]));
    lemma_noint_step(pw, pt, a, d, evs[k as int]);
    assert(tree_run(cur) == tree_step(a, evs[k as int]));
    assert(drv_run(pw, pt, cur) == drv_step(pw, pt, d, evs[k as int]));
    if tree_ok(cur) {
        theorem_kcode_follows(ch, evs, tr, codes, k + 1);
    }
}

} // verus!
