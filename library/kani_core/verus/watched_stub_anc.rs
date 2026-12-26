// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! The slots' ancestors are closed under ancestors, in every state of the `k`-slot code's run:
//! the ancestors of every filled slot have their ancestors among them (`kanc_closed`), and so do
//! the slots above every tag a variable holds, which are filled (`ktags_closed`). The code makes
//! it so wherever it fills a slot: a new borrow, and a keep, which is one, gives the new slot its
//! parent tag's slots and itself; accesses, protector ends, deallocations and exposures change no
//! slot's ancestors; copies move tags. The stub's havoc and the loop head's fill, which build
//! slots from nondeterministic bits whose checks close them, are in `watched_stub_head_code.rs`,
//! with the link to the loop head's premise (`mclosed`).
//!
//! The invariant is kept next to the state invariant `ksinv`: it needs only `kstruct_ok`, the
//! part of `ksinv` about which slots are filled and their ancestors, which every step keeps.

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_impl::{WatchedSlot, check_fn, step_fn, fill_fn, unprotect_fn, WATCHED_OK,
    WATCHED_UNKNOWN, WATCHED_UNKNOWN_TAG, WATCHED_EXPOSED_TAG, WATCHED_OTHER_TAG};
use crate::watched_kspec::*;
use crate::watched_kcompose::*;
use crate::watched_stub::{Stmt, Call};
use crate::watched_stub_kcode::{KCfg, KOut, kstep_st, krun, ktag, kres};
use crate::watched_stub_kkeep::{KcItem, kkeep, kkeep_state, kkeep_tag, kkeep_unknown, klower,
    kchoice, kown_w};

verus! {

// =============================================================================================
// The invariant
// =============================================================================================

/// Every slot in `b` has its ancestors in `b`.
pub open spec fn kclosed_below(s: KState, b: u8) -> bool {
    &&& (b & 1 == 0) || (s.w.anc & !b == 0)
    &&& (b & 2 == 0) || (s.t.anc & !b == 0)
    &&& (b & 4 == 0) || (s.e1.anc & !b == 0)
    &&& (b & 8 == 0) || (s.e2.anc & !b == 0)
    &&& (b & 16 == 0) || (s.e3.anc & !b == 0)
    &&& (b & 32 == 0) || (s.e4.anc & !b == 0)
}

/// The ancestors of every filled slot are closed under ancestors.
pub open spec fn kanc_closed(s: KState) -> bool {
    &&& s.w.chosen ==> kclosed_below(s, s.w.anc)
    &&& s.t.chosen ==> kclosed_below(s, s.t.anc)
    &&& s.e1.chosen ==> kclosed_below(s, s.e1.anc)
    &&& s.e2.chosen ==> kclosed_below(s, s.e2.anc)
    &&& s.e3.chosen ==> kclosed_below(s, s.e3.anc)
    &&& s.e4.chosen ==> kclosed_below(s, s.e4.anc)
}

/// A tag's slots are filled and closed under ancestors.
pub open spec fn ktag_closed(s: KState, tag: u8) -> bool {
    &&& kbelow(tag) & !kchosen(s) == 0
    &&& kclosed_below(s, kbelow(tag))
}

/// Every tag a variable holds.
pub open spec fn ktags_closed(c: KCfg) -> bool {
    forall|v: nat| c.tags.dom().contains(v) ==> ktag_closed(c.s, #[trigger] c.tags[v])
}

pub open spec fn kclosed_cfg(c: KCfg) -> bool {
    kanc_closed(c.s) && ktags_closed(c)
}

/// The part of `ksinv` about the slots' structure: no exposed values (no wildcard tree), and a
/// filled slot's ancestors are filled slots, itself among them.
pub open spec fn kstruct_ok(s: KState) -> bool {
    let c = kchosen(s);
    &&& s.tree_count == 0
    &&& !s.exposed_values
    &&& kanc_ok(s.w, 1u8, c) && kanc_ok(s.t, 2u8, c) && kanc_ok(s.e1, 4u8, c)
    &&& kanc_ok(s.e2, 8u8, c) && kanc_ok(s.e3, 16u8, c) && kanc_ok(s.e4, 32u8, c)
}

pub proof fn lemma_ksinv_struct(s: KState)
    requires ksinv(s),
    ensures kstruct_ok(s),
{
}

// =============================================================================================
// Steps that change no slot's ancestors
// =============================================================================================

/// The steps that keep which slots are filled and their ancestors keep the invariant, for the
/// state and for every tag.
pub proof fn lemma_same_tags_closed(s: KState, s2: KState)
    requires same_tags(s, s2),
    ensures
        kchosen(s2) == kchosen(s),
        kanc_closed(s2) == kanc_closed(s),
        forall|b: u8| #[trigger] kclosed_below(s2, b) == kclosed_below(s, b),
        forall|t: u8| #[trigger] ktag_closed(s2, t) == ktag_closed(s, t),
{
}

#[verifier::spinoff_prover]
pub proof fn lemma_kapply_tags(s: KState, local: u8, foreign: u8, wr: bool)
    ensures
        same_tags(s, kapply(s, local, foreign, wr).1),
        kapply(s, local, foreign, wr).1.tree_count == s.tree_count,
        kapply(s, local, foreign, wr).1.exposed_values == s.exposed_values,
{
}

proof fn lemma_kwrote_slot(x: WatchedSlot, wrote: bool)
    ensures kwrote_slot(x, wrote).chosen == x.chosen && kwrote_slot(x, wrote).anc == x.anc,
{
}

#[verifier::spinoff_prover]
pub proof fn lemma_kwrote_tags(s: KState, wrote: bool)
    ensures
        same_tags(s, kwrote(s, wrote)),
        kwrote(s, wrote).tree_count == s.tree_count,
        kwrote(s, wrote).exposed_values == s.exposed_values,
{
    hide(kwrote_slot);
    let r = kwrote(s, wrote);
    assert(r.w == kwrote_slot(s.w, wrote) && r.t == kwrote_slot(s.t, wrote));
    assert(r.e1 == kwrote_slot(s.e1, wrote) && r.e2 == kwrote_slot(s.e2, wrote));
    assert(r.e3 == kwrote_slot(s.e3, wrote) && r.e4 == kwrote_slot(s.e4, wrote));
    lemma_kwrote_slot(s.w, wrote);
    lemma_kwrote_slot(s.t, wrote);
    lemma_kwrote_slot(s.e1, wrote);
    lemma_kwrote_slot(s.e2, wrote);
    lemma_kwrote_slot(s.e3, wrote);
    lemma_kwrote_slot(s.e4, wrote);
}

/// An access, in a state without wildcard trees.
#[verifier::spinoff_prover]
pub proof fn lemma_kaccess_tags(s: KState, tag: u8, wr: bool, mw: bool)
    requires kstruct_ok(s),
    ensures
        same_tags(s, kaccess(s, tag, wr, mw).1),
        kaccess(s, tag, wr, mw).1.tree_count == s.tree_count,
        kaccess(s, tag, wr, mw).1.exposed_values == s.exposed_values,
{
    if !s.lost {
        let known = tag <= 0xCD;
        let mask = if known { 63u8 } else { 0u8 };
        let below = kbelow(tag);
        let r = kapply(s, below, !below & mask, wr);
        lemma_kapply_tags(s, below, !below & mask, wr);
        lemma_kwrote_tags(r.1, known && r.0 == WATCHED_OK && wr);
    }
}

pub proof fn lemma_kdealloc_tags(s: KState, tag: u8, mw: bool)
    requires kstruct_ok(s),
    ensures
        same_tags(s, kdealloc(s, tag, mw).1),
        kdealloc(s, tag, mw).1.tree_count == s.tree_count,
        kdealloc(s, tag, mw).1.exposed_values == s.exposed_values,
{
    lemma_kaccess_tags(s, tag, true, mw);
}

pub proof fn lemma_kend_skip_tags(s: KState, tag: u8)
    ensures
        same_tags(s, kend_skip(s, tag)),
        kend_skip(s, tag).tree_count == s.tree_count,
        kend_skip(s, tag).exposed_values == s.exposed_values,
{
    hide(kend_plan);
}

pub proof fn lemma_kunprotect_tags(s: KState, ends: u8)
    ensures
        same_tags(s, kunprotect(s, ends)),
        kunprotect(s, ends).tree_count == s.tree_count,
        kunprotect(s, ends).exposed_values == s.exposed_values,
{
}

pub proof fn lemma_same_tags_trans(a: KState, b: KState, c: KState)
    requires same_tags(a, b), same_tags(b, c),
    ensures same_tags(a, c),
{
}

#[verifier::spinoff_prover]
pub proof fn lemma_kend_tags(s: KState, tag: u8)
    ensures
        same_tags(s, kend(s, tag).1),
        kend(s, tag).1.tree_count == s.tree_count,
        kend(s, tag).1.exposed_values == s.exposed_values,
{
    hide(kend_plan);
    hide(kend_acc);
    hide(kend_skip);
    hide(kapply);
    hide(kunprotect);
    if !s.lost {
        let p = kend_plan(s, tag);
        let s1 = kend_skip(s, tag);
        let a = kend_acc(s, s1, tag);
        let r = kapply(s1, a.local, a.foreign, a.go && a.is_write);
        lemma_kend_skip_tags(s, tag);
        lemma_kapply_tags(s1, a.local, a.foreign, a.go && a.is_write);
        lemma_kunprotect_tags(r.1, p.ends);
        assert(kend(s, tag).1 == kunprotect(r.1, p.ends));
        lemma_same_tags_trans(s, s1, r.1);
        lemma_same_tags_trans(s, r.1, kunprotect(r.1, p.ends));
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_kexpose_tags(s: KState, tag: u8, trk: bool)
    ensures
        same_tags(s, kexpose(s, tag, trk).1),
        kexpose(s, tag, trk).1.tree_count == s.tree_count,
        kexpose(s, tag, trk).1.exposed_values == s.exposed_values,
{
    hide(kslot_of);
    hide(kcell_mark_first);
    hide(same_tags);
    let r = kexpose(s, tag, trk).1;
    if tag == WATCHED_EXPOSED_TAG || tag == WATCHED_OTHER_TAG || tag > 0xCD || tag == 0 {
        assert(r.w == s.w && r.t == s.t && r.e1 == s.e1 && r.e2 == s.e2 && r.e3 == s.e3 && r.e4
            == s.e4);
    } else if tag >= 0x40u8 && tag < 0x80u8 {
        assert(r.w.chosen == s.w.chosen && r.w.anc == s.w.anc && r.t.chosen == s.t.chosen
            && r.t.anc == s.t.anc);
        assert(r.e1.chosen == s.e1.chosen && r.e1.anc == s.e1.anc && r.e2.chosen == s.e2.chosen
            && r.e2.anc == s.e2.anc);
        assert(r.e3.chosen == s.e3.chosen && r.e3.anc == s.e3.anc && r.e4.chosen == s.e4.chosen
            && r.e4.anc == s.e4.anc);
    } else {
        assert(r.w == s.w && r.t == s.t && r.e1 == s.e1 && r.e2 == s.e2 && r.e3 == s.e3 && r.e4
            == s.e4);
    }
    reveal(same_tags);
}

// =============================================================================================
// New borrows
// =============================================================================================

/// A tag at or above `0xC0` (a tree's root, unknown, another allocation's, from an integer) has
/// no slot above it.
pub proof fn lemma_ktag_high(s: KState, t: u8)
    requires t >= 0xC0u8,
    ensures kbelow(t) == 0u8, ktag_closed(s, t),
{
    assert(0u8 & 1 == 0 && 0u8 & 2 == 0 && 0u8 & 4 == 0 && 0u8 & 8 == 0 && 0u8 & 16 == 0
        && 0u8 & 32 == 0 && (0u8 & !kchosen(s)) == 0) by (bit_vector);
}

proof fn lemma_new_bit(x: u8, b: u8, a: u8, k: u8, ch: u8)
    requires
        k == 1u8 || k == 2u8 || k == 4u8 || k == 8u8 || k == 16u8 || k == 32u8,
        x == 1u8 || x == 2u8 || x == 4u8 || x == 8u8 || x == 16u8 || x == 32u8,
        b & !ch == 0,
        x & ch == 0,
    ensures
        // `x`, the new slot, is in no set of filled slots; a set closed for another slot `k` stays
        // closed with `x` added.
        b & x == 0,
        x != k ==> (((b & k == 0) || (a & !b == 0)) ==> (((b | x) & k == 0) || (a & !(b | x) == 0))),
{
    assert(b & x == 0) by (bit_vector)
        requires b & !ch == 0, x & ch == 0;
    assert(x != k ==> (((b & k == 0) || (a & !b == 0)) ==> (((b | x) & k == 0) || (a & !(b | x)
        == 0)))) by (bit_vector)
        requires k == 1u8 || k == 2u8 || k == 4u8 || k == 8u8 || k == 16u8 || k == 32u8, x == 1u8
            || x == 2u8 || x == 4u8 || x == 8u8 || x == 16u8 || x == 32u8;
}

/// The new slot's ancestors are its parent tag's slots and itself: closed, as the parent's are.
/// Every set closed before and without the new slot stays closed.
proof fn lemma_knb_slot_closed(s: KState, s2: KState, b: u8, x: u8)
    requires
        kstruct_ok(s),
        x == 1u8 || x == 2u8 || x == 4u8 || x == 8u8 || x == 16u8 || x == 32u8,
        x & kchosen(s) == 0,
        b & !kchosen(s) == 0,
        kclosed_below(s, b),
        // `s2`: `s` with the slot `x` filled with ancestors `b | x`.
        (x == 1u8 ==> s2.w.anc == (b | x)) && (x != 1u8 ==> s2.w.anc == s.w.anc),
        (x == 2u8 ==> s2.t.anc == (b | x)) && (x != 2u8 ==> s2.t.anc == s.t.anc),
        (x == 4u8 ==> s2.e1.anc == (b | x)) && (x != 4u8 ==> s2.e1.anc == s.e1.anc),
        (x == 8u8 ==> s2.e2.anc == (b | x)) && (x != 8u8 ==> s2.e2.anc == s.e2.anc),
        (x == 16u8 ==> s2.e3.anc == (b | x)) && (x != 16u8 ==> s2.e3.anc == s.e3.anc),
        (x == 32u8 ==> s2.e4.anc == (b | x)) && (x != 32u8 ==> s2.e4.anc == s.e4.anc),
    ensures
        kclosed_below(s2, b | x),
        forall|d: u8| d & !kchosen(s) == 0 && kclosed_below(s, d) ==> #[trigger] kclosed_below(s2, d),
{
    let ch = kchosen(s);
    let bx = b | x;
    assert(bx & !bx == 0) by (bit_vector);
    lemma_new_bit(x, b, s.w.anc, 1u8, ch);
    lemma_new_bit(x, b, s.t.anc, 2u8, ch);
    lemma_new_bit(x, b, s.e1.anc, 4u8, ch);
    lemma_new_bit(x, b, s.e2.anc, 8u8, ch);
    lemma_new_bit(x, b, s.e3.anc, 16u8, ch);
    lemma_new_bit(x, b, s.e4.anc, 32u8, ch);
    assert((x & 1 == 0 || x == 1u8) && (x & 2 == 0 || x == 2u8) && (x & 4 == 0 || x == 4u8) && (x & 8
        == 0 || x == 8u8) && (x & 16 == 0 || x == 16u8) && (x & 32 == 0 || x == 32u8)) by (bit_vector)
        requires x == 1u8 || x == 2u8 || x == 4u8 || x == 8u8 || x == 16u8 || x == 32u8;
    assert((bx & x) != 0 && (x == 1u8 ==> bx & 1 != 0) && (x == 2u8 ==> bx & 2 != 0) && (x == 4u8
        ==> bx & 4 != 0) && (x == 8u8 ==> bx & 8 != 0) && (x == 16u8 ==> bx & 16 != 0) && (x == 32u8
        ==> bx & 32 != 0)) by (bit_vector)
        requires bx == b | x, x == 1u8 || x == 2u8 || x == 4u8 || x == 8u8 || x == 16u8 || x == 32u8;
    assert forall|d: u8| d & !kchosen(s) == 0 && kclosed_below(s, d) implies #[trigger] kclosed_below(
        s2, d) by {
        assert(d & x == 0) by (bit_vector)
            requires d & !ch == 0, x & ch == 0;
        assert(x == 1u8 ==> d & 1 == 0) by (bit_vector)
            requires d & x == 0;
        assert(x == 2u8 ==> d & 2 == 0) by (bit_vector)
            requires d & x == 0;
        assert(x == 4u8 ==> d & 4 == 0) by (bit_vector)
            requires d & x == 0;
        assert(x == 8u8 ==> d & 8 == 0) by (bit_vector)
            requires d & x == 0;
        assert(x == 16u8 ==> d & 16 == 0) by (bit_vector)
            requires d & x == 0;
        assert(x == 32u8 ==> d & 32 == 0) by (bit_vector)
            requires d & x == 0;
    }
    assert(kclosed_below(s2, bx)) by {
        assert(x == 1u8 ==> (bx & 1 != 0 && s2.w.anc & !bx == 0));
        assert(x == 2u8 ==> (bx & 2 != 0 && s2.t.anc & !bx == 0));
        assert(x == 4u8 ==> (bx & 4 != 0 && s2.e1.anc & !bx == 0));
        assert(x == 8u8 ==> (bx & 8 != 0 && s2.e2.anc & !bx == 0));
        assert(x == 16u8 ==> (bx & 16 != 0 && s2.e3.anc & !bx == 0));
        assert(x == 32u8 ==> (bx & 32 != 0 && s2.e4.anc & !bx == 0));
        assert(x == 1u8 || (bx & 1 == 0) || (s2.w.anc & !bx == 0));
        assert(x == 2u8 || (bx & 2 == 0) || (s2.t.anc & !bx == 0));
        assert(x == 4u8 || (bx & 4 == 0) || (s2.e1.anc & !bx == 0));
        assert(x == 8u8 || (bx & 8 == 0) || (s2.e2.anc & !bx == 0));
        assert(x == 16u8 || (bx & 16 == 0) || (s2.e3.anc & !bx == 0));
        assert(x == 32u8 || (bx & 32 == 0) || (s2.e4.anc & !bx == 0));
    }
}


/// The slots filled after one more slot `x`.
proof fn lemma_kchosen_add(s: KState, s2: KState, x: u8)
    requires
        x == 0u8 || x == 1u8 || x == 2u8 || x == 4u8 || x == 8u8 || x == 16u8 || x == 32u8,
        s2.w.chosen == (s.w.chosen || x == 1u8),
        s2.t.chosen == (s.t.chosen || x == 2u8),
        s2.e1.chosen == (s.e1.chosen || x == 4u8),
        s2.e2.chosen == (s.e2.chosen || x == 8u8),
        s2.e3.chosen == (s.e3.chosen || x == 16u8),
        s2.e4.chosen == (s.e4.chosen || x == 32u8),
    ensures
        kchosen(s2) == kchosen(s) | x,
{
    crate::watched_impl_m::lemma_m6_bit(s.w.chosen, s.t.chosen, s.e1.chosen, s.e2.chosen, s.e3.chosen,
        s.e4.chosen);
    crate::watched_impl_m::lemma_m6_bit(s2.w.chosen, s2.t.chosen, s2.e1.chosen, s2.e2.chosen,
        s2.e3.chosen, s2.e4.chosen);
    let c1 = kchosen(s);
    let c2 = kchosen(s2);
    assert(c2 == c1 | x) by (bit_vector)
        requires
            c1 < 64, c2 < 64,
            x == 0u8 || x == 1u8 || x == 2u8 || x == 4u8 || x == 8u8 || x == 16u8 || x == 32u8,
            (c2 & 1 != 0) == (c1 & 1 != 0 || x == 1u8),
            (c2 & 2 != 0) == (c1 & 2 != 0 || x == 2u8),
            (c2 & 4 != 0) == (c1 & 4 != 0 || x == 4u8),
            (c2 & 8 != 0) == (c1 & 8 != 0 || x == 8u8),
            (c2 & 16 != 0) == (c1 & 16 != 0 || x == 16u8),
            (c2 & 32 != 0) == (c1 & 32 != 0 || x == 32u8);
}

/// The slot a new borrow fills, as a bit (0 for none).
pub open spec fn knb_x(p: KNbPlan) -> u8 {
    if p.pick_w {
        1u8
    } else if p.pick_t {
        2u8
    } else if p.pick_e1 {
        4u8
    } else if p.pick_e2 {
        8u8
    } else if p.pick_e3 {
        16u8
    } else if p.pick_e4 {
        32u8
    } else {
        0u8
    }
}

/// A `Cell` mark's slots are its parent tag's.
proof fn lemma_kcell_below(parent: u8)
    ensures kbelow(kcell_tag(parent)) == kbelow(parent),
{
    if parent >= 0x40u8 && parent < 0x80u8 {
        let q = (parent + 0x40u8) as u8;
        assert(q < 0xC0u8 && q & 63 == parent & 63) by (bit_vector)
            requires parent >= 0x40u8, parent < 0x80u8, q == (parent + 0x40u8) as u8;
    } else if parent == 0u8 {
        assert(0x80u8 & 63 == 0u8 && 0u8 & 63 == 0u8) by (bit_vector);
    }
}

/// A slot's fill keeps its tag, or gives it the new ancestors.
proof fn lemma_fill_shape(x: WatchedSlot, pick: bool, anc: u8, tree: u8, covers: bool,
    interior: bool, is_shared: bool, is_protected: bool, is_strong: bool, after_write: bool)
    ensures
        fill_fn(x, pick, anc, tree, covers, interior, is_shared, is_protected, is_strong,
            after_write).chosen == (x.chosen || pick),
        fill_fn(x, pick, anc, tree, covers, interior, is_shared, is_protected, is_strong,
            after_write).anc == (if pick { anc } else { x.anc }),
{
    reveal(fill_fn);
}

/// The new borrow's state, slot by slot: the slot `knb_x` filled with the parent's slots and
/// itself, every other slot's tag as it was.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_knb_shape(s: KState, parent: u8, covers: bool, in_cell: bool, freeze: bool,
    is_shared: bool, is_protected: bool, is_strong: bool, choice: u8, may_wild: bool)
    requires
        kstruct_ok(s),
    ensures
        ({
            let p = knb_plan(s, parent, true, covers, in_cell, freeze, is_shared, is_protected,
                choice, may_wild);
            let s2 = knb_state(s, parent, true, covers, in_cell, freeze, is_shared, is_protected,
                is_strong, choice, may_wild);
            let x = knb_x(p);
            &&& p.below == kbelow(parent)
            &&& p.anc == (p.below | p.picked)
            &&& p.picked == x
            &&& x == 0u8 || x == 1u8 || x == 2u8 || x == 4u8 || x == 8u8 || x == 16u8 || x == 32u8
            &&& x != 0u8 ==> p.fresh && !p.other && !p.unknown && !(p.is_cell && p.wild) && !p.tree_full
            &&& s2.w.chosen == (s.w.chosen || x == 1u8) && s2.t.chosen == (s.t.chosen || x == 2u8)
            &&& s2.e1.chosen == (s.e1.chosen || x == 4u8) && s2.e2.chosen == (s.e2.chosen || x == 8u8)
            &&& s2.e3.chosen == (s.e3.chosen || x == 16u8) && s2.e4.chosen == (s.e4.chosen || x == 32u8)
            &&& (x == 1u8 ==> (s2.w.anc == p.anc && !s.w.chosen)) && (x != 1u8 ==> s2.w.anc == s.w.anc)
            &&& (x == 2u8 ==> (s2.t.anc == p.anc && !s.t.chosen)) && (x != 2u8 ==> s2.t.anc == s.t.anc)
            &&& (x == 4u8 ==> (s2.e1.anc == p.anc && !s.e1.chosen)) && (x != 4u8 ==> s2.e1.anc
                == s.e1.anc)
            &&& (x == 8u8 ==> (s2.e2.anc == p.anc && !s.e2.chosen)) && (x != 8u8 ==> s2.e2.anc
                == s.e2.anc)
            &&& (x == 16u8 ==> (s2.e3.anc == p.anc && !s.e3.chosen)) && (x != 16u8 ==> s2.e3.anc
                == s.e3.anc)
            &&& (x == 32u8 ==> (s2.e4.anc == p.anc && !s.e4.chosen)) && (x != 32u8 ==> s2.e4.anc
                == s.e4.anc)
            &&& s2.tree_count == s.tree_count && s2.exposed_values == s.exposed_values
        }),
{
    let p = knb_plan(s, parent, true, covers, in_cell, freeze, is_shared, is_protected, choice,
        may_wild);
    let s2 = knb_state(s, parent, true, covers, in_cell, freeze, is_shared, is_protected, is_strong,
        choice, may_wild);
    let x = knb_x(p);
    assert(!p.new_tree && !p.grow);
    assert(knew_tree(s, p.grow) == s);
    let cv = covers && !p.is_cell;
    let sh = is_shared && !p.is_cell;
    let pr = is_protected && !p.is_cell;
    let aw = s.any_write;
    assert(s2.w == fill_fn(s.w, p.pick_w, p.anc, p.tree, cv, p.interior, sh, pr, is_strong, aw));
    assert(s2.t == fill_fn(s.t, p.pick_t, p.anc, p.tree, cv, p.interior, sh, pr, is_strong, aw));
    assert(s2.e1 == fill_fn(s.e1, p.pick_e1, p.anc, p.tree, cv, p.interior, sh, pr, is_strong, aw));
    assert(s2.e2 == fill_fn(s.e2, p.pick_e2, p.anc, p.tree, cv, p.interior, sh, pr, is_strong, aw));
    assert(s2.e3 == fill_fn(s.e3, p.pick_e3, p.anc, p.tree, cv, p.interior, sh, pr, is_strong, aw));
    assert(s2.e4 == fill_fn(s.e4, p.pick_e4, p.anc, p.tree, cv, p.interior, sh, pr, is_strong, aw));
    lemma_fill_shape(s.w, p.pick_w, p.anc, p.tree, cv, p.interior, sh, pr, is_strong, aw);
    lemma_fill_shape(s.t, p.pick_t, p.anc, p.tree, cv, p.interior, sh, pr, is_strong, aw);
    lemma_fill_shape(s.e1, p.pick_e1, p.anc, p.tree, cv, p.interior, sh, pr, is_strong, aw);
    lemma_fill_shape(s.e2, p.pick_e2, p.anc, p.tree, cv, p.interior, sh, pr, is_strong, aw);
    lemma_fill_shape(s.e3, p.pick_e3, p.anc, p.tree, cv, p.interior, sh, pr, is_strong, aw);
    lemma_fill_shape(s.e4, p.pick_e4, p.anc, p.tree, cv, p.interior, sh, pr, is_strong, aw);
    crate::watched_impl_m::lemma_m6_bit(p.pick_w, p.pick_t, p.pick_e1, p.pick_e2, p.pick_e3,
        p.pick_e4);
    let pk = p.picked;
    if x == 0u8 {
        assert(pk == 0u8);
    } else {
        assert(pk < 64);
        assert(pk == x) by (bit_vector)
            requires
                pk < 64,
                x == 1u8 || x == 2u8 || x == 4u8 || x == 8u8 || x == 16u8 || x == 32u8,
                (pk & 1 != 0) == (x == 1u8), (pk & 2 != 0) == (x == 2u8), (pk & 4 != 0) == (x
                    == 4u8), (pk & 8 != 0) == (x == 8u8), (pk & 16 != 0) == (x == 16u8), (pk & 32
                    != 0) == (x == 32u8);
    }
}

/// **A new borrow keeps the invariant**: the new slot's ancestors are its parent tag's slots and
/// itself, and the new tag is that slot's own reference, a mark of the parent's slots, the
/// parent's slots, or no slot.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_knb_closed(s: KState, parent: u8, covers: bool, in_cell: bool, freeze: bool,
    is_shared: bool, is_protected: bool, is_strong: bool, choice: u8, may_wild: bool)
    requires
        kstruct_ok(s),
        kanc_closed(s),
        ktag_closed(s, parent),
    ensures
        ({
            let s2 = knb_state(s, parent, true, covers, in_cell, freeze, is_shared, is_protected,
                is_strong, choice, may_wild);
            let t2 = knb_tag(s, parent, true, covers, in_cell, freeze, is_shared, is_protected,
                choice, may_wild);
            &&& kstruct_ok(s2)
            &&& kanc_closed(s2)
            &&& ktag_closed(s2, t2)
            &&& forall|t: u8| ktag_closed(s, t) ==> #[trigger] ktag_closed(s2, t)
        }),
{
    hide(knb_state);
    lemma_knb_shape(s, parent, covers, in_cell, freeze, is_shared, is_protected, is_strong, choice,
        may_wild);
    let p = knb_plan(s, parent, true, covers, in_cell, freeze, is_shared, is_protected, choice,
        may_wild);
    let s2 = knb_state(s, parent, true, covers, in_cell, freeze, is_shared, is_protected, is_strong,
        choice, may_wild);
    let t2 = knb_tag(s, parent, true, covers, in_cell, freeze, is_shared, is_protected, choice,
        may_wild);
    let x = knb_x(p);
    let b = p.below;
    let ch = kchosen(s);
    assert(b < 64) by (bit_vector)
        requires b == kbelow(parent), kbelow(parent) == (if parent < 0xC0u8 { parent & 63u8 } else { 0u8 });
    lemma_kchosen_add(s, s2, x);
    let ch2 = kchosen(s2);
    if x == 0u8 {
        assert(same_tags(s, s2));
        lemma_same_tags_closed(s, s2);
        // The new tag: no slot of its own.
        if p.other || p.unknown || (p.is_cell && p.wild) || p.tree_full {
            lemma_ktag_high(s2, t2);
        } else if p.is_cell {
            lemma_kcell_below(parent);
            assert(t2 == kcell_tag(parent));
        } else if b != 0u8 {
            assert(t2 == b);
            assert(kbelow(b) == b) by (bit_vector)
                requires b < 64, kbelow(b) == (if b < 0xC0u8 { b & 63u8 } else { 0u8 });
        } else {
            let tt = (0xC0u8 + (p.tree % 14)) as u8;
            assert(tt >= 0xC0u8);
            assert(t2 == tt);
            lemma_ktag_high(s2, t2);
        }
    } else {
        // The new slot was free; its ancestors are the parent's slots and itself.
        crate::watched_impl_m::lemma_m6_bit(s.w.chosen, s.t.chosen, s.e1.chosen, s.e2.chosen,
            s.e3.chosen, s.e4.chosen);
        assert(x & ch == 0) by (bit_vector)
            requires
                x == 1u8 || x == 2u8 || x == 4u8 || x == 8u8 || x == 16u8 || x == 32u8,
                x == 1u8 ==> ch & 1 == 0, x == 2u8 ==> ch & 2 == 0, x == 4u8 ==> ch & 4 == 0,
                x == 8u8 ==> ch & 8 == 0, x == 16u8 ==> ch & 16 == 0, x == 32u8 ==> ch & 32 == 0;
        lemma_knb_slot_closed(s, s2, b, x);
        let a2 = b | x;
        assert(a2 < 64 && a2 & x != 0 && a2 & !ch2 == 0) by (bit_vector)
            requires a2 == b | x, b < 64, ch2 == ch | x, b & !ch == 0, x == 1u8 || x == 2u8 || x
                == 4u8 || x == 8u8 || x == 16u8 || x == 32u8;
        assert(forall|y: u8| y & !ch == 0 ==> #[trigger] (y & !ch2) == 0) by {
            assert forall|y: u8| y & !ch == 0 implies #[trigger] (y & !ch2) == 0 by {
                assert(y & !ch2 == 0) by (bit_vector)
                    requires y & !ch == 0, ch2 == ch | x;
            }
        }
        assert(kanc_closed(s2));
        assert(kstruct_ok(s2));
        assert(t2 == (0x40u8 | a2));
        assert(kbelow(0x40u8 | a2) == a2) by (bit_vector)
            requires a2 < 64, kbelow(0x40u8 | a2) == (if (0x40u8 | a2) < 0xC0u8 { (0x40u8 | a2) & 63u8 } else { 0u8 });
        assert(ktag_closed(s2, t2));
    }
}


// =============================================================================================
// The steps of a run, and keeps
// =============================================================================================

/// A variable's tag, with the tags closed: closed (an unset variable's is unknown).
pub proof fn lemma_ktag_of(c: KCfg, v: nat)
    requires ktags_closed(c),
    ensures ktag_closed(c.s, ktag(c, v)),
{
    if !c.tags.dom().contains(v) {
        lemma_ktag_high(c.s, WATCHED_UNKNOWN_TAG);
    }
}

proof fn lemma_ktag_zero(s: KState)
    ensures ktag_closed(s, 0u8),
{
    assert(kbelow(0u8) == 0u8) by (bit_vector)
        requires kbelow(0u8) == (if 0u8 < 0xC0u8 { 0u8 & 63u8 } else { 0u8 });
    assert(0u8 & 1 == 0 && 0u8 & 2 == 0 && 0u8 & 4 == 0 && 0u8 & 8 == 0 && 0u8 & 16 == 0
        && 0u8 & 32 == 0 && (0u8 & !kchosen(s)) == 0) by (bit_vector);
}

/// A state with the same slots' tags keeps the invariant, for the state and its variables.
proof fn lemma_cfg_same_tags(c: KCfg, s2: KState)
    requires
        kstruct_ok(c.s),
        kclosed_cfg(c),
        same_tags(c.s, s2),
        s2.tree_count == c.s.tree_count,
        s2.exposed_values == c.s.exposed_values,
    ensures
        kstruct_ok(s2),
        kclosed_cfg(KCfg { s: s2, ..c }),
{
    lemma_same_tags_closed(c.s, s2);
    let c2 = KCfg { s: s2, ..c };
    assert forall|v: nat| c2.tags.dom().contains(v) implies ktag_closed(c2.s, #[trigger] c2.tags[v]) by {
        assert(ktag_closed(c.s, c.tags[v]));
    }
}

/// **Every step of the code keeps the invariant.**
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_kstep_closed(c: KCfg, st: Stmt, ch: u8)
    requires
        kstruct_ok(c.s),
        kclosed_cfg(c),
        kstep_st(c, st, ch) is Ok,
    ensures
        kstruct_ok(kstep_st(c, st, ch)->Ok_0.s),
        kclosed_cfg(kstep_st(c, st, ch)->Ok_0),
{
    let c2 = kstep_st(c, st, ch)->Ok_0;
    match st {
        Stmt::Acc { v, wr } => {
            lemma_kaccess_tags(c.s, ktag(c, v), wr, true);
            lemma_cfg_same_tags(c, kaccess(c.s, ktag(c, v), wr, true).1);
        },
        Stmt::Retag { dst, src, g } => {
            let p = ktag(c, src);
            lemma_ktag_of(c, src);
            let r = if g.covers && !new_is_cell(g) { kaccess(c.s, p, false, true) } else { (
            WATCHED_OK, c.s) };
            if g.covers && !new_is_cell(g) {
                lemma_kaccess_tags(c.s, p, false, true);
            }
            assert(same_tags(c.s, r.1) && r.1.tree_count == c.s.tree_count && r.1.exposed_values
                == c.s.exposed_values);
            lemma_cfg_same_tags(c, r.1);
            let c1 = KCfg { s: r.1, ..c };
            lemma_same_tags_closed(c.s, r.1);
            assert(ktag_closed(r.1, p));
            lemma_knb_closed(r.1, p, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
                g.is_strong, ch, true);
            assert forall|v: nat| c2.tags.dom().contains(v) implies ktag_closed(c2.s,
                #[trigger] c2.tags[v]) by {
                if v != dst {
                    assert(ktag_closed(c1.s, c1.tags[v]));
                }
            }
        },
        Stmt::End { v } => {
            lemma_kend_tags(c.s, ktag(c, v));
            lemma_cfg_same_tags(c, kend(c.s, ktag(c, v)).1);
        },
        Stmt::Dealloc { v } => {
            lemma_kdealloc_tags(c.s, ktag(c, v), true);
            lemma_cfg_same_tags(c, kdealloc(c.s, ktag(c, v), true).1);
        },
        Stmt::Copy { dst, src } => {
            lemma_ktag_of(c, src);
            assert forall|v: nat| c2.tags.dom().contains(v) implies ktag_closed(c2.s,
                #[trigger] c2.tags[v]) by {
                if v != dst {
                    assert(ktag_closed(c.s, c.tags[v]));
                }
            }
        },
        Stmt::Pass { dst, src } => {
            lemma_ktag_of(c, src);
            assert forall|v: nat| c2.tags.dom().contains(v) implies ktag_closed(c2.s,
                #[trigger] c2.tags[v]) by {
                if v != dst {
                    assert(ktag_closed(c.s, c.tags[v]));
                }
            }
        },
        Stmt::Forget { dst } => {
            lemma_ktag_high(c.s, WATCHED_UNKNOWN_TAG);
            assert forall|v: nat| c2.tags.dom().contains(v) implies ktag_closed(c2.s,
                #[trigger] c2.tags[v]) by {
                if v != dst {
                    assert(ktag_closed(c.s, c.tags[v]));
                }
            }
        },
        Stmt::Root { dst } => {
            lemma_ktag_zero(c.s);
            assert forall|v: nat| c2.tags.dom().contains(v) implies ktag_closed(c2.s,
                #[trigger] c2.tags[v]) by {
                if v != dst {
                    assert(ktag_closed(c.s, c.tags[v]));
                }
            }
        },
        Stmt::Expose { v } => {
            let r = kexpose(c.s, ktag(c, v), true);
            lemma_kexpose_tags(c.s, ktag(c, v), true);
            if r.0 {
                lemma_cfg_same_tags(c, r.1);
            } else {
                let s3 = KState { many_exposed: true, ..c.s };
                assert(same_tags(c.s, s3));
                lemma_cfg_same_tags(c, s3);
            }
        },
        Stmt::Wild => {
            lemma_kaccess_tags(c.s, WATCHED_EXPOSED_TAG, false, true);
            lemma_cfg_same_tags(c, kaccess(c.s, WATCHED_EXPOSED_TAG, false, true).1);
        },
        _ => {},
    }
}

/// **A run of the code keeps the invariant.**
pub proof fn lemma_krun_closed(c: KCfg, ss: Seq<Stmt>, chs: Seq<u8>)
    requires
        kstruct_ok(c.s),
        kclosed_cfg(c),
        chs.len() == ss.len(),
        krun(c, ss, chs) is Ok,
    ensures
        kstruct_ok(krun(c, ss, chs)->Ok_0.s),
        kclosed_cfg(krun(c, ss, chs)->Ok_0),
    decreases ss.len(),
{
    if ss.len() > 0 {
        assert(kstep_st(c, ss[0], chs[0]) is Ok);
        lemma_kstep_closed(c, ss[0], chs[0]);
        lemma_krun_closed(kstep_st(c, ss[0], chs[0])->Ok_0, ss.drop_first(), chs.drop_first());
    }
}

/// `watched_lower` changes no slot's tag.
proof fn lemma_klower_tags(s: KState, perm: u8)
    ensures
        same_tags(s, klower(s, perm)),
        klower(s, perm).tree_count == s.tree_count,
        klower(s, perm).exposed_values == s.exposed_values,
{
}

/// **A keep keeps the invariant**: a keep is a new borrow without an access, which may lower
/// `W`'s permission, or nothing where its source is unknown.
#[verifier::spinoff_prover]
pub proof fn lemma_kkeep_closed(c: KCfg, k: Call, it: KcItem, pick: u8)
    requires
        kstruct_ok(c.s),
        kclosed_cfg(c),
    ensures
        kstruct_ok(kkeep(c, k, it, pick).s),
        kclosed_cfg(kkeep(c, k, it, pick)),
{
    let p = ktag(c, k.av[it.src as int]);
    lemma_ktag_of(c, k.av[it.src as int]);
    let c2 = kkeep(c, k, it, pick);
    let t2 = kkeep_tag(c.s, p, it, pick);
    if kkeep_unknown(c.s, p) || p == WATCHED_OTHER_TAG {
        assert(c2.s == c.s);
        if kkeep_unknown(c.s, p) {
            lemma_ktag_high(c.s, WATCHED_UNKNOWN_TAG);
        } else {
            lemma_ktag_high(c.s, WATCHED_OTHER_TAG);
        }
    } else {
        lemma_knb_closed(c.s, p, it.covers, it.in_cell, it.freeze, it.is_shared, false, false,
            kchoice(pick), false);
        let s1 = knb_state(c.s, p, true, it.covers, it.in_cell, it.freeze, it.is_shared, false, false,
            kchoice(pick), false);
        lemma_klower_tags(s1, it.perm);
        lemma_same_tags_closed(s1, klower(s1, it.perm));
    }
    assert forall|v: nat| c2.tags.dom().contains(v) implies ktag_closed(c2.s, #[trigger] c2.tags[v]) by {
        if v != it.kv {
            assert(ktag_closed(c.s, c.tags[v]));
        }
    }
}

/// The keeps of a stub, one after the other.
pub proof fn lemma_kkeeps_closed(c: KCfg, k: Call, ks: Seq<KcItem>, picks: Seq<u8>)
    requires
        kstruct_ok(c.s),
        kclosed_cfg(c),
        picks.len() == ks.len(),
    ensures
        kstruct_ok(crate::watched_stub_kkeep::kkeeps(c, k, ks, picks).s),
        kclosed_cfg(crate::watched_stub_kkeep::kkeeps(c, k, ks, picks)),
    decreases ks.len(),
{
    if ks.len() > 0 {
        lemma_kkeep_closed(c, k, ks[0], picks[0]);
        lemma_kkeeps_closed(kkeep(c, k, ks[0], picks[0]), k, ks.drop_first(), picks.drop_first());
    }
}

} // verus!
