// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! The exposure bookkeeping, and the exposures after a loop head, in runs without pointers
//! created from integers.
//!
//! After the head of a loop with a contract, an exposure that the slots cannot follow marks the
//! run instead of stopping it (`watched_aliasing_expose` with `WATCHED_PAST_LOOP_HEAD` in
//! `aliasing_watched.rs`): it sets `many_exposed` (`xnext_w`). Every exposure changes only the
//! exposure bookkeeping: the slots' `exposed` flags, `cexposed`, `root_exposed`,
//! `unknown_exposed` and `many_exposed` (`kbx`). Without pointers created from integers and
//! without wildcard trees no other step reads them: from two states that differ only there, a
//! step gives the same verdict and two states that differ only there (`lemma_cnext_bx`).

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_impl::{
    WatchedSlot, check_fn, step_fn, fill_fn, unprotect_fn, slot_empty_fn, WATCHED_OK,
    WATCHED_EXPOSED_TAG, WATCHED_UNKNOWN_TAG, WATCHED_OTHER_TAG,
};
use crate::watched_compose::{no_int, no_int_ev};
use crate::watched_kspec::*;
use crate::watched_kwild::*;
use crate::watched_kinst::*;
use crate::watched_kcontract::*;
use crate::watched_kcontractr::*;
use crate::watched_kcompose::{kpick, lemma_m6_bit6};
use crate::watched_kloopsr::crs;
use crate::watched_kloopr::lemma_knb_slot_j;

verus! {

// =============================================================================================
// States equal but for the exposure bookkeeping
// =============================================================================================

/// Two slots equal but for `exposed`.
pub open spec fn sbx(x: WatchedSlot, y: WatchedSlot) -> bool {
    &&& x.chosen == y.chosen && x.anc == y.anc && x.tree == y.tree
    &&& x.valid == y.valid && x.active == y.active && x.frozen == y.frozen
    &&& x.conflicted == y.conflicted && x.interior == y.interior
    &&& x.protected == y.protected && x.strong == y.strong && x.initialized == y.initialized
    &&& x.maybe_disabled == y.maybe_disabled && x.since_write == y.since_write
    &&& x.after_write == y.after_write
}

/// Two states equal but for the exposure bookkeeping (the slots' `exposed`, `cexposed`,
/// `root_exposed`, `unknown_exposed` and `many_exposed`).
pub open spec fn kbx(s1: KState, s2: KState) -> bool {
    &&& sbx(s1.w, s2.w) && sbx(s1.t, s2.t) && sbx(s1.e1, s2.e1)
    &&& sbx(s1.e2, s2.e2) && sbx(s1.e3, s2.e3) && sbx(s1.e4, s2.e4)
    &&& s1.tracked_object_id == s2.tracked_object_id && s1.tracked_offset == s2.tracked_offset
    &&& s1.expose_slots == s2.expose_slots && s1.cell == s2.cell && s1.any_write == s2.any_write
    &&& s1.exposed_values == s2.exposed_values && s1.lost == s2.lost
    &&& s1.tree_count == s2.tree_count && s1.tree_older == s2.tree_older
}

/// Two states of the check equal but for the exposure bookkeeping.
pub open spec fn xbx(d1: XDrv, d2: XDrv) -> bool {
    &&& kbx(d1.s, d2.s)
    &&& d1.tags == d2.tags
    &&& d1.hold == d2.hold
    &&& d1.roots == d2.roots
}

/// `kbx` is symmetric.
pub proof fn lemma_kbx_sym(s1: KState, s2: KState)
    requires
        kbx(s1, s2),
    ensures
        kbx(s2, s1),
{
}

// =============================================================================================
// Slots
// =============================================================================================

/// A slot's check and step read no `exposed`.
pub proof fn lemma_sbx_step(x: WatchedSlot, y: WatchedSlot, l: bool, f: bool, wr: bool)
    requires
        sbx(x, y),
    ensures
        check_fn(x, l, f, wr) == check_fn(y, l, f, wr),
        sbx(step_fn(x, l, f, wr), step_fn(y, l, f, wr)),
{
}

pub proof fn lemma_sbx_fill(x: WatchedSlot, y: WatchedSlot, pick: bool, anc: u8, tree: u8,
    covers: bool, interior: bool, shared: bool, prot: bool, strong: bool, any: bool, pick2: bool,
    anc2: u8, tree2: u8, covers2: bool, interior2: bool, shared2: bool, prot2: bool, any2: bool)
    requires
        sbx(x, y),
        pick == pick2 && anc == anc2 && tree == tree2 && covers == covers2,
        interior == interior2 && shared == shared2 && prot == prot2 && any == any2,
    ensures
        sbx(fill_fn(x, pick, anc, tree, covers, interior, shared, prot, strong, any), fill_fn(y,
            pick2, anc2, tree2, covers2, interior2, shared2, prot2, strong, any2)),
{
    reveal(fill_fn);
}

pub proof fn lemma_sbx_unprotect(x: WatchedSlot, y: WatchedSlot, end: bool)
    requires
        sbx(x, y),
    ensures
        sbx(unprotect_fn(x, end), unprotect_fn(y, end)),
{
}

pub proof fn lemma_sbx_skip(x: WatchedSlot, y: WatchedSlot, a1: bool, b1: bool, c1: bool,
    a2: bool, b2: bool, c2: bool)
    requires
        sbx(x, y),
        a1 == a2 && b1 == b2 && c1 == c2,
    ensures
        sbx(kskip_slot(x, a1, b1, c1), kskip_slot(y, a2, b2, c2)),
{
}

pub proof fn lemma_sbx_wrote(x: WatchedSlot, y: WatchedSlot, wrote: bool, keep: bool)
    requires
        sbx(x, y),
    ensures
        sbx(kwrote_slot(x, wrote), kwrote_slot(y, wrote)),
        sbx(kkeep_slot(x, keep), kkeep_slot(y, keep)),
{
}

// =============================================================================================
// States
// =============================================================================================

/// `kapply` reads no exposure bookkeeping.
#[verifier::spinoff_prover]
pub proof fn lemma_kapply_bx(s1: KState, s2: KState, l: u8, f: u8, wr: bool)
    requires
        kbx(s1, s2),
    ensures
        kapply(s1, l, f, wr).0 == kapply(s2, l, f, wr).0,
        kbx(kapply(s1, l, f, wr).1, kapply(s2, l, f, wr).1),
{
    hide(step_fn);
    hide(check_fn);
    let lo = l & !s1.cell;
    let fo = f & !s1.cell;
    let lw = s1.w.chosen && lo & 1 != 0;
    let fw = s1.w.chosen && fo & 1 != 0;
    lemma_sbx_step(s1.w, s2.w, lw, fw, wr);
    let ok = check_fn(s1.w, lw, fw, wr) == WATCHED_OK;
    lemma_sbx_step(s1.w, s2.w, lw && ok, fw && ok, wr);
    lemma_sbx_step(s1.t, s2.t, s1.t.chosen && lo & 2 != 0 && ok, s1.t.chosen && fo & 2 != 0 && ok,
        wr);
    lemma_sbx_step(s1.e1, s2.e1, s1.e1.chosen && lo & 4 != 0 && ok, s1.e1.chosen && fo & 4 != 0
        && ok, wr);
    lemma_sbx_step(s1.e2, s2.e2, s1.e2.chosen && lo & 8 != 0 && ok, s1.e2.chosen && fo & 8 != 0
        && ok, wr);
    lemma_sbx_step(s1.e3, s2.e3, s1.e3.chosen && lo & 16 != 0 && ok, s1.e3.chosen && fo & 16 != 0
        && ok, wr);
    lemma_sbx_step(s1.e4, s2.e4, s1.e4.chosen && lo & 32 != 0 && ok, s1.e4.chosen && fo & 32 != 0
        && ok, wr);
}

/// `kwrote` keeps `kbx`.
#[verifier::spinoff_prover]
pub proof fn lemma_kwrote_bx(s1: KState, s2: KState, w: bool)
    requires
        kbx(s1, s2),
    ensures
        kbx(kwrote(s1, w), kwrote(s2, w)),
{
    hide(kwrote_slot);
    hide(kkeep_slot);
    lemma_sbx_wrote(s1.w, s2.w, w, false);
    lemma_sbx_wrote(s1.t, s2.t, w, false);
    lemma_sbx_wrote(s1.e1, s2.e1, w, false);
    lemma_sbx_wrote(s1.e2, s2.e2, w, false);
    lemma_sbx_wrote(s1.e3, s2.e3, w, false);
    lemma_sbx_wrote(s1.e4, s2.e4, w, false);
}

/// `kkeep` keeps `kbx`.
#[verifier::spinoff_prover]
pub proof fn lemma_kkeep_bx(s1: KState, s2: KState, keep: u8)
    requires
        kbx(s1, s2),
    ensures
        kbx(kkeep(s1, keep), kkeep(s2, keep)),
{
    hide(kwrote_slot);
    hide(kkeep_slot);
    lemma_sbx_wrote(s1.w, s2.w, false, keep & 1 != 0);
    lemma_sbx_wrote(s1.t, s2.t, false, keep & 2 != 0);
    lemma_sbx_wrote(s1.e1, s2.e1, false, keep & 4 != 0);
    lemma_sbx_wrote(s1.e2, s2.e2, false, keep & 8 != 0);
    lemma_sbx_wrote(s1.e3, s2.e3, false, keep & 16 != 0);
    lemma_sbx_wrote(s1.e4, s2.e4, false, keep & 32 != 0);
}

/// An access through a tag that is not a pointer created from an integer, without wildcard
/// trees, reads no exposure bookkeeping.
#[verifier::spinoff_prover]
pub proof fn lemma_kaccess_bx(s1: KState, s2: KState, tag: u8, wr: bool, mw: bool)
    requires
        kbx(s1, s2),
        s1.tree_count == 0,
        tag != WATCHED_EXPOSED_TAG,
    ensures
        kaccess(s1, tag, wr, mw).0 == kaccess(s2, tag, wr, mw).0,
        kbx(kaccess(s1, tag, wr, mw).1, kaccess(s2, tag, wr, mw).1),
{
    hide(kapply);
    hide(kwrote);
    let known = tag <= 0xCD;
    let mask = if known { 63u8 } else { 0u8 };
    let below = kbelow(tag);
    lemma_kapply_bx(s1, s2, below, !below & mask, wr);
    let r1 = kapply(s1, below, !below & mask, wr);
    let r2 = kapply(s2, below, !below & mask, wr);
    lemma_kwrote_bx(r1.1, r2.1, known && r1.0 == WATCHED_OK && wr);
}

/// The same for a deallocation.
pub proof fn lemma_kdealloc_bx(s1: KState, s2: KState, tag: u8, mw: bool)
    requires
        kbx(s1, s2),
        s1.tree_count == 0,
        tag != WATCHED_EXPOSED_TAG,
    ensures
        kdealloc(s1, tag, mw).0 == kdealloc(s2, tag, mw).0,
        kbx(kdealloc(s1, tag, mw).1, kdealloc(s2, tag, mw).1),
{
    hide(kaccess);
    lemma_kaccess_bx(s1, s2, tag, true, mw);
}

/// `kend_plan` reads no exposure bookkeeping.
pub proof fn lemma_kend_plan_bx(s1: KState, s2: KState, tag: u8)
    requires
        kbx(s1, s2),
    ensures
        kend_plan(s1, tag) == kend_plan(s2, tag),
{
    assert(kslot_of(s1, kbelow(tag)) == kslot_of(s2, kbelow(tag)));
    assert(kwild_slots(s1) == kwild_slots(s2)) by {
        assert(kchosen(s1) == kchosen(s2));
        assert(ktree_slots(s1, 0) == ktree_slots(s2, 0));
    }
}

/// `kend_skip` keeps `kbx`.
#[verifier::spinoff_prover]
pub proof fn lemma_kend_skip_bx(s1: KState, s2: KState, tag: u8)
    requires
        kbx(s1, s2),
    ensures
        kbx(kend_skip(s1, tag), kend_skip(s2, tag)),
{
    hide(kskip_slot);
    hide(kend_plan);
    lemma_kend_plan_bx(s1, s2, tag);
    let p = kend_plan(s1, tag);
    let q = kend_plan(s2, tag);
    lemma_sbx_skip(s1.w, s2.w, p.skipped && s1.cell & 1 == 0, p.below & 1 != 0, p.wild_slots & 1
        != 0, q.skipped && s2.cell & 1 == 0, q.below & 1 != 0, q.wild_slots & 1 != 0);
    lemma_sbx_skip(s1.t, s2.t, p.skipped && s1.cell & 2 == 0, p.below & 2 != 0, p.wild_slots & 2
        != 0, q.skipped && s2.cell & 2 == 0, q.below & 2 != 0, q.wild_slots & 2 != 0);
    lemma_sbx_skip(s1.e1, s2.e1, p.skipped && s1.cell & 4 == 0, p.below & 4 != 0, p.wild_slots & 4
        != 0, q.skipped && s2.cell & 4 == 0, q.below & 4 != 0, q.wild_slots & 4 != 0);
    lemma_sbx_skip(s1.e2, s2.e2, p.skipped && s1.cell & 8 == 0, p.below & 8 != 0, p.wild_slots & 8
        != 0, q.skipped && s2.cell & 8 == 0, q.below & 8 != 0, q.wild_slots & 8 != 0);
    lemma_sbx_skip(s1.e3, s2.e3, p.skipped && s1.cell & 16 == 0, p.below & 16 != 0, p.wild_slots
        & 16 != 0, q.skipped && s2.cell & 16 == 0, q.below & 16 != 0, q.wild_slots & 16 != 0);
    lemma_sbx_skip(s1.e4, s2.e4, p.skipped && s1.cell & 32 == 0, p.below & 32 != 0, p.wild_slots
        & 32 != 0, q.skipped && s2.cell & 32 == 0, q.below & 32 != 0, q.wild_slots & 32 != 0);
}

/// `kunprotect` keeps `kbx`.
#[verifier::spinoff_prover]
pub proof fn lemma_kunprotect_bx(s1: KState, s2: KState, ends: u8)
    requires
        kbx(s1, s2),
    ensures
        kbx(kunprotect(s1, ends), kunprotect(s2, ends)),
{
    hide(unprotect_fn);
    lemma_sbx_unprotect(s1.w, s2.w, ends & 1 != 0);
    lemma_sbx_unprotect(s1.t, s2.t, ends & 2 != 0);
    lemma_sbx_unprotect(s1.e1, s2.e1, ends & 4 != 0);
    lemma_sbx_unprotect(s1.e2, s2.e2, ends & 8 != 0);
    lemma_sbx_unprotect(s1.e3, s2.e3, ends & 16 != 0);
    lemma_sbx_unprotect(s1.e4, s2.e4, ends & 32 != 0);
}

/// Without wildcard trees, `kend_acc` reads no exposure bookkeeping: its skipped slots are none.
#[verifier::spinoff_prover]
pub proof fn lemma_kend_acc_bx(s1: KState, s2: KState, t1: KState, t2: KState, tag: u8)
    requires
        kbx(s1, s2),
        kbx(t1, t2),
        s1.tree_count == 0,
    ensures
        kend_acc(s1, t1, tag) == kend_acc(s2, t2, tag),
{
    lemma_kend_plan_bx(s1, s2, tag);
    assert(kwild_slots(s1) == 0u8 && kwild_slots(s2) == 0u8);
}

/// A protector end, without wildcard trees, reads no exposure bookkeeping.
#[verifier::spinoff_prover]
pub proof fn lemma_kend_bx(s1: KState, s2: KState, tag: u8)
    requires
        kbx(s1, s2),
        s1.tree_count == 0,
    ensures
        kend(s1, tag).0 == kend(s2, tag).0,
        kbx(kend(s1, tag).1, kend(s2, tag).1),
{
    hide(kend_plan);
    hide(kend_skip);
    hide(kend_acc);
    hide(kapply);
    hide(kunprotect);
    if !s1.lost {
        let p = kend_plan(s1, tag);
        lemma_kend_plan_bx(s1, s2, tag);
        lemma_kend_skip_bx(s1, s2, tag);
        let u1 = kend_skip(s1, tag);
        let u2 = kend_skip(s2, tag);
        assert(u1.tree_count == 0) by {
            reveal(kend_skip);
        }
        lemma_kend_acc_bx(s1, s2, u1, u2, tag);
        let a = kend_acc(s1, u1, tag);
        lemma_kapply_bx(u1, u2, a.local, a.foreign, a.go && a.is_write);
        let r1 = kapply(u1, a.local, a.foreign, a.go && a.is_write);
        let r2 = kapply(u2, a.local, a.foreign, a.go && a.is_write);
        lemma_kunprotect_bx(r1.1, r2.1, p.ends);
    }
}

/// A retag's plan reads no exposure bookkeeping.
pub proof fn lemma_knb_plan_bx(s1: KState, s2: KState, parent: u8, in_object: bool, covers: bool,
    in_cell: bool, freeze: bool, is_shared: bool, is_protected: bool, choice: u8, may_wild: bool)
    requires
        kbx(s1, s2),
    ensures
        knb_plan(s1, parent, in_object, covers, in_cell, freeze, is_shared, is_protected, choice,
            may_wild) == knb_plan(s2, parent, in_object, covers, in_cell, freeze, is_shared,
            is_protected, choice, may_wild),
{
    assert(ktree_of(s1, parent) == ktree_of(s2, parent));
}

/// A retag's tag reads no exposure bookkeeping.
pub proof fn lemma_knb_tag_bx(s1: KState, s2: KState, parent: u8, in_object: bool, covers: bool,
    in_cell: bool, freeze: bool, is_shared: bool, is_protected: bool, choice: u8, may_wild: bool)
    requires
        kbx(s1, s2),
    ensures
        knb_tag(s1, parent, in_object, covers, in_cell, freeze, is_shared, is_protected, choice,
            may_wild) == knb_tag(s2, parent, in_object, covers, in_cell, freeze, is_shared,
            is_protected, choice, may_wild),
{
    hide(knb_plan);
    lemma_knb_plan_bx(s1, s2, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
        choice, may_wild);
}

/// A retag's state: slot `j`.
#[verifier::spinoff_prover]
pub proof fn lemma_knb_slot_bx(s1: KState, s2: KState, parent: u8, in_object: bool, covers: bool,
    in_cell: bool, freeze: bool, is_shared: bool, is_protected: bool, is_strong: bool, choice: u8,
    may_wild: bool, j: int)
    requires
        kbx(s1, s2),
        sbx(kslot(s1, j), kslot(s2, j)),
        0 <= j < 6,
    ensures
        sbx(kslot(knb_state(s1, parent, in_object, covers, in_cell, freeze, is_shared, is_protected, is_strong, choice, may_wild), j), kslot(knb_state(s2, parent, in_object, covers, in_cell, freeze, is_shared, is_protected, is_strong, choice, may_wild), j)),
{
    hide(knb_plan);
    hide(knb_state);
    hide(kbx);
    hide(sbx);
    hide(kslot);
    lemma_knb_plan_bx(s1, s2, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
        choice, may_wild);
    lemma_knb_slot_j(s1, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
        is_strong, choice, may_wild, j);
    lemma_knb_slot_j(s2, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
        is_strong, choice, may_wild, j);
    let p = knb_plan(s1, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
        choice, may_wild);
    let q = knb_plan(s2, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
        choice, may_wild);
    assert(s1.any_write == s2.any_write) by {
        reveal(kbx);
    }
    lemma_sbx_fill(kslot(s1, j), kslot(s2, j), kpick(p, j), p.anc, p.tree, covers && !p.is_cell,
        p.interior, is_shared && !p.is_cell, is_protected && !p.is_cell, is_strong, s1.any_write,
        kpick(q, j), q.anc, q.tree, covers && !q.is_cell, q.interior, is_shared && !q.is_cell,
        is_protected && !q.is_cell, s2.any_write);
}

/// A retag's state: its slots.
#[verifier::spinoff_prover]
pub proof fn lemma_knb_slots_bx(s1: KState, s2: KState, parent: u8, in_object: bool, covers: bool,
    in_cell: bool, freeze: bool, is_shared: bool, is_protected: bool, is_strong: bool, choice: u8,
    may_wild: bool)
    requires
        kbx(s1, s2),
    ensures
        ({
            let r1 = knb_state(s1, parent, in_object, covers, in_cell, freeze, is_shared, is_protected, is_strong, choice, may_wild);
            let r2 = knb_state(s2, parent, in_object, covers, in_cell, freeze, is_shared, is_protected, is_strong, choice, may_wild);
            &&& sbx(r1.w, r2.w) && sbx(r1.t, r2.t) && sbx(r1.e1, r2.e1)
            &&& sbx(r1.e2, r2.e2) && sbx(r1.e3, r2.e3) && sbx(r1.e4, r2.e4)
        }),
{
    hide(knb_state);
    hide(sbx);
    assert(sbx(kslot(s1, 0), kslot(s2, 0)));
    lemma_knb_slot_bx(s1, s2, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
        is_strong, choice, may_wild, 0);
    assert(sbx(kslot(s1, 1), kslot(s2, 1)));
    lemma_knb_slot_bx(s1, s2, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
        is_strong, choice, may_wild, 1);
    assert(sbx(kslot(s1, 2), kslot(s2, 2)));
    lemma_knb_slot_bx(s1, s2, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
        is_strong, choice, may_wild, 2);
    assert(sbx(kslot(s1, 3), kslot(s2, 3)));
    lemma_knb_slot_bx(s1, s2, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
        is_strong, choice, may_wild, 3);
    assert(sbx(kslot(s1, 4), kslot(s2, 4)));
    lemma_knb_slot_bx(s1, s2, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
        is_strong, choice, may_wild, 4);
    assert(sbx(kslot(s1, 5), kslot(s2, 5)));
    lemma_knb_slot_bx(s1, s2, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
        is_strong, choice, may_wild, 5);
}

/// A retag's state: its other fields.
#[verifier::spinoff_prover]
pub proof fn lemma_knb_rest_bx(s1: KState, s2: KState, parent: u8, in_object: bool, covers: bool,
    in_cell: bool, freeze: bool, is_shared: bool, is_protected: bool, is_strong: bool, choice: u8,
    may_wild: bool)
    requires
        kbx(s1, s2),
    ensures
        ({
            let r1 = knb_state(s1, parent, in_object, covers, in_cell, freeze, is_shared, is_protected, is_strong, choice, may_wild);
            let r2 = knb_state(s2, parent, in_object, covers, in_cell, freeze, is_shared, is_protected, is_strong, choice, may_wild);
            &&& r1.cell == r2.cell && r1.lost == r2.lost
            &&& r1.tree_count == r2.tree_count && r1.tree_older == r2.tree_older
            &&& r1.tracked_object_id == r2.tracked_object_id && r1.tracked_offset
                == r2.tracked_offset
            &&& r1.expose_slots == r2.expose_slots && r1.any_write == r2.any_write
            &&& r1.exposed_values == r2.exposed_values
        }),
{
    hide(knb_plan);
    hide(knew_tree);
    lemma_knb_plan_bx(s1, s2, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
        choice, may_wild);
    let p = knb_plan(s1, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
        choice, may_wild);
    let q = knb_plan(s2, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
        choice, may_wild);
    assert(kbx(knew_tree(s1, p.grow), knew_tree(s2, q.grow))) by {
        reveal(knew_tree);
    }
}

/// A retag's state keeps `kbx`.
pub proof fn lemma_knb_state_bx(s1: KState, s2: KState, parent: u8, in_object: bool, covers: bool,
    in_cell: bool, freeze: bool, is_shared: bool, is_protected: bool, is_strong: bool, choice: u8,
    may_wild: bool)
    requires
        kbx(s1, s2),
    ensures
        kbx(knb_state(s1, parent, in_object, covers, in_cell, freeze, is_shared, is_protected, is_strong, choice, may_wild), knb_state(s2, parent, in_object, covers, in_cell, freeze, is_shared, is_protected, is_strong, choice, may_wild)),
{
    hide(knb_state);
    lemma_knb_slots_bx(s1, s2, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
        is_strong, choice, may_wild);
    lemma_knb_rest_bx(s1, s2, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
        is_strong, choice, may_wild);
}

// =============================================================================================
// Events
// =============================================================================================

/// A retag never gives its new tag the tag of a pointer created from an integer.
pub proof fn lemma_knb_tag_not_exposed(s: KState, parent: u8, in_object: bool, covers: bool,
    in_cell: bool, freeze: bool, is_shared: bool, is_protected: bool, choice: u8, may_wild: bool)
    ensures
        knb_tag(s, parent, in_object, covers, in_cell, freeze, is_shared, is_protected, choice,
            may_wild) != WATCHED_EXPOSED_TAG,
{
    let p = knb_plan(s, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
        choice, may_wild);
    let b = parent & 63u8;
    assert(b < 64u8) by (bit_vector)
        requires b == parent & 63u8;
    lemma_m6_bit6(p.pick_w, p.pick_t, p.pick_e1, p.pick_e2, p.pick_e3, p.pick_e4);
    let below = p.below;
    let picked = p.picked;
    assert(below < 64u8);
    assert(picked < 64u8);
    let anc = below | picked;
    assert(anc < 64u8) by (bit_vector)
        requires anc == below | picked, below < 64u8, picked < 64u8;
    let c = 0x40u8 | anc;
    assert(c != 0xFEu8) by (bit_vector)
        requires c == 0x40u8 | anc, anc < 64u8;
    assert(p.anc == anc);
}

/// No tag of the check is the tag of a pointer created from an integer.
pub open spec fn cnoexp_tags(d: XDrv) -> bool {
    forall|q: int| 0 <= q < d.tags.len() ==> #[trigger] d.tags[q] != WATCHED_EXPOSED_TAG
}

/// An event's tag, in a run without pointers created from integers, is not that of one.
pub proof fn lemma_xtag_not_exposed(d: XDrv, p: TPtr)
    requires
        cnoexp_tags(d),
        !(p is Int),
    ensures
        xtag(d, p) != WATCHED_EXPOSED_TAG,
{
}

/// One event other than an exposure, without wildcard trees and without pointers created from
/// integers, reads no exposure bookkeeping.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_xnext_bx(ch: spec_fn(nat) -> u8, d1: XDrv, d2: XDrv, ev: TEv)
    requires
        xbx(d1, d2),
        d1.s.tree_count == 0,
        !(ev is Expose),
        no_int_ev(ev),
        cnoexp_tags(d1),
    ensures
        xnext(ch, d1, ev).0 == xnext(ch, d2, ev).0,
        xbx(xnext(ch, d1, ev).1, xnext(ch, d2, ev).1),
        cnoexp_tags(xnext(ch, d1, ev).1),
{
    hide(kaccess);
    hide(kend);
    hide(kdealloc);
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(kbx);
    match ev {
        TEv::Access(p, wr) => {
            lemma_xtag_not_exposed(d1, p);
            assert(d1.s.tree_count == 0);
            lemma_kaccess_bx(d1.s, d2.s, xtag(d1, p), wr, true);
        },
        TEv::Dealloc(p) => {
            lemma_xtag_not_exposed(d1, p);
            lemma_kdealloc_bx(d1.s, d2.s, xtag(d1, p), true);
        },
        TEv::EndProt(t) => {
            if t < d1.tags.len() {
                lemma_kend_bx(d1.s, d2.s, d1.tags[t as int]);
            }
        },
        TEv::Retag(p, g) => {
            let tag = xtag(d1, p);
            lemma_xtag_not_exposed(d1, p);
            let (rd1, rd2) = if g.covers && !new_is_cell(g) {
                lemma_kaccess_bx(d1.s, d2.s, tag, false, true);
                (kaccess(d1.s, tag, false, true), kaccess(d2.s, tag, false, true))
            } else {
                ((WATCHED_OK, d1.s), (WATCHED_OK, d2.s))
            };
            let n = d1.tags.len() as nat;
            lemma_knb_state_bx(rd1.1, rd2.1, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared,
                g.is_protected, g.is_strong, ch(n), true);
            lemma_knb_plan_bx(rd1.1, rd2.1, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared,
                g.is_protected, ch(n), true);
            lemma_knb_tag_bx(rd1.1, rd2.1, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared,
                g.is_protected, ch(n), true);
            lemma_knb_tag_not_exposed(rd1.1, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared,
                g.is_protected, ch(n), true);
            assert(rd1.1.tree_count == rd2.1.tree_count) by {
                reveal(kbx);
            }
            let e1 = XDrv { s: rd1.1, ..d1 };
            let e2 = XDrv { s: rd2.1, ..d2 };
            assert(xtag(e1, p) == tag && xtag(e2, p) == tag);
            let r1 = xnext(ch, d1, ev).1;
            assert(cnoexp_tags(r1)) by {
                assert forall|q: int| 0 <= q < r1.tags.len() implies #[trigger] r1.tags[q]
                    != WATCHED_EXPOSED_TAG by {
                    if q < d1.tags.len() {
                        assert(r1.tags[q] == d1.tags[q]);
                    }
                }
            }
        },
        TEv::Expose(_) => {},
    }
}

/// The resets keep `xbx`.
pub proof fn lemma_creset_bx(d1: XDrv, d2: XDrv, x1: XDrv, x2: XDrv, ev: TEv)
    requires
        xbx(d1, d2),
        xbx(x1, x2),
        x1.tags.len() >= d1.tags.len(),
    ensures
        xbx(creset(d1, ev), creset(d2, ev)),
        xbx(cunreset(x1, d1, ev), cunreset(x2, d2, ev)),
        cnoexp_tags(d1) ==> cnoexp_tags(creset(d1, ev)),
        cnoexp_tags(d1) && cnoexp_tags(x1) ==> cnoexp_tags(cunreset(x1, d1, ev)),
{
}

/// One step of the check other than an exposure reads no exposure bookkeeping.
#[verifier::spinoff_prover]
pub proof fn lemma_cnext_bx(chk: spec_fn(nat) -> u8, d1: XDrv, d2: XDrv, ev: TEv, rs: bool)
    requires
        xbx(d1, d2),
        d1.s.tree_count == 0,
        !(ev is Expose),
        no_int_ev(ev),
        cnoexp_tags(d1),
    ensures
        cnext_st(chk, d1, ev, rs).0 == cnext_st(chk, d2, ev, rs).0,
        xbx(cnext_st(chk, d1, ev, rs).1, cnext_st(chk, d2, ev, rs).1),
        cnoexp_tags(cnext_st(chk, d1, ev, rs).1),
{
    hide(xnext);
    hide(xbx);
    let dr1 = if rs { creset(d1, ev) } else { d1 };
    let dr2 = if rs { creset(d2, ev) } else { d2 };
    lemma_creset_bx(d1, d2, d1, d2, ev);
    assert(xbx(dr1, dr2) && cnoexp_tags(dr1));
    assert(dr1.s == d1.s);
    lemma_xnext_bx(chk, dr1, dr2, ev);
    lemma_xnext_tags_grow(chk, dr1, ev);
    if rs {
        lemma_creset_bx(d1, d2, xnext(chk, dr1, ev).1, xnext(chk, dr2, ev).1, ev);
    }
}

/// An event keeps the tags it had and adds at most one.
#[verifier::spinoff_prover]
pub proof fn lemma_xnext_tags_grow(ch: spec_fn(nat) -> u8, d: XDrv, ev: TEv)
    ensures
        xnext(ch, d, ev).1.tags.len() >= d.tags.len(),
{
    hide(kaccess);
    hide(kend);
    hide(kdealloc);
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(kexpose);
}

// =============================================================================================
// The exposures after a loop head
// =============================================================================================

/// `watched_aliasing_expose` after the head of a loop with a contract: an exposure that the
/// slots cannot follow sets `many_exposed`.
pub open spec fn xnext_w(ch: spec_fn(nat) -> u8, d: XDrv, ev: TEv) -> (u8, XDrv) {
    if ev is Expose && !xfeasible(d, ev) {
        (WATCHED_OK, XDrv { s: KState { many_exposed: true, ..d.s }, ..d })
    } else {
        xnext(ch, d, ev)
    }
}

/// A step of the check after a loop head, with `rs` when its pointer carries the unknown tag.
pub open spec fn cnext_w(chk: spec_fn(nat) -> u8, d: XDrv, ev: TEv, rs: bool) -> (u8, XDrv) {
    let dr = if rs {
        creset(d, ev)
    } else {
        d
    };
    (xnext_w(chk, dr, ev).0, if rs {
        cunreset(xnext_w(chk, dr, ev).1, d, ev)
    } else {
        xnext_w(chk, dr, ev).1
    })
}

/// Setting a slot's `exposed` keeps the rest.
pub proof fn lemma_sbx_exposed(x: WatchedSlot, b: bool)
    ensures
        sbx(WatchedSlot { exposed: b, ..x }, x),
{
}

/// `kexpose`'s state for a slot's own reference.
pub open spec fn kexpose_own(s: KState, b: u8, trk: bool) -> KState {
    KState {
        w: WatchedSlot { exposed: s.w.exposed || (s.w.chosen && s.w.anc == b), ..s.w },
        t: WatchedSlot { exposed: s.t.exposed || (s.t.chosen && s.t.anc == b), ..s.t },
        e1: WatchedSlot { exposed: s.e1.exposed || (s.e1.chosen && s.e1.anc == b), ..s.e1 },
        e2: WatchedSlot { exposed: s.e2.exposed || (s.e2.chosen && s.e2.anc == b), ..s.e2 },
        e3: WatchedSlot { exposed: s.e3.exposed || (s.e3.chosen && s.e3.anc == b), ..s.e3 },
        e4: WatchedSlot { exposed: s.e4.exposed || (s.e4.chosen && s.e4.anc == b), ..s.e4 },
        unknown_exposed: s.unknown_exposed || (trk && kslot_of(s, b) == 0u8),
        ..s
    }
}

pub proof fn lemma_kexpose_own_w(s: KState, b: u8, trk: bool)
    ensures
        sbx(kexpose_own(s, b, trk).w, s.w),
{
    hide(kslot_of);
}

pub proof fn lemma_kexpose_own_t(s: KState, b: u8, trk: bool)
    ensures
        sbx(kexpose_own(s, b, trk).t, s.t),
{
    hide(kslot_of);
}

pub proof fn lemma_kexpose_own_e1(s: KState, b: u8, trk: bool)
    ensures
        sbx(kexpose_own(s, b, trk).e1, s.e1),
{
    hide(kslot_of);
}

pub proof fn lemma_kexpose_own_e2(s: KState, b: u8, trk: bool)
    ensures
        sbx(kexpose_own(s, b, trk).e2, s.e2),
{
    hide(kslot_of);
}

pub proof fn lemma_kexpose_own_e3(s: KState, b: u8, trk: bool)
    ensures
        sbx(kexpose_own(s, b, trk).e3, s.e3),
{
    hide(kslot_of);
}

pub proof fn lemma_kexpose_own_e4(s: KState, b: u8, trk: bool)
    ensures
        sbx(kexpose_own(s, b, trk).e4, s.e4),
{
    hide(kslot_of);
}

pub proof fn lemma_kexpose_own_rest(s: KState, b: u8, trk: bool)
    ensures
        ({
            let r = kexpose_own(s, b, trk);
            &&& r.tracked_object_id == s.tracked_object_id && r.tracked_offset == s.tracked_offset
            &&& r.expose_slots == s.expose_slots && r.cell == s.cell && r.any_write == s.any_write
            &&& r.exposed_values == s.exposed_values && r.lost == s.lost
            &&& r.tree_count == s.tree_count && r.tree_older == s.tree_older
        }),
{
    hide(kslot_of);
}

/// It changes only `exposed` flags and `unknown_exposed`.
pub proof fn lemma_kexpose_own_kbx(s: KState, b: u8, trk: bool)
    ensures
        kbx(kexpose_own(s, b, trk), s),
{
    hide(kexpose_own);
    lemma_kexpose_own_w(s, b, trk);
    lemma_kexpose_own_t(s, b, trk);
    lemma_kexpose_own_e1(s, b, trk);
    lemma_kexpose_own_e2(s, b, trk);
    lemma_kexpose_own_e3(s, b, trk);
    lemma_kexpose_own_e4(s, b, trk);
    lemma_kexpose_own_rest(s, b, trk);
}

/// An exposure of a slot's own reference is `kexpose_own`.
#[verifier::spinoff_prover]
pub proof fn lemma_kexpose_own_bx(s: KState, tag: u8, trk: bool)
    requires
        tag >= 0x40u8 && tag < 0x80u8,
    ensures
        kbx(kexpose(s, tag, trk).1, s),
{
    hide(kslot_of);
    hide(kexpose_own);
    assert(tag != WATCHED_EXPOSED_TAG && tag != WATCHED_OTHER_TAG && tag <= 0xCD && tag != 0);
    assert(kexpose(s, tag, trk).1 == kexpose_own(s, tag & 63u8, trk)) by {
        reveal(kexpose_own);
    }
    lemma_kexpose_own_kbx(s, tag & 63u8, trk);
}

/// An exposure changes only the exposure bookkeeping.
#[verifier::spinoff_prover]
pub proof fn lemma_kexpose_bx(s: KState, tag: u8, trk: bool)
    ensures
        kbx(kexpose(s, tag, trk).1, s),
{
    hide(kslot_of);
    hide(kcell_mark_first);
    lemma_kbx_refl(s);
    if tag == WATCHED_EXPOSED_TAG || tag == WATCHED_OTHER_TAG {
    } else if tag > 0xCD {
    } else if tag == 0 {
    } else if tag >= 0x40u8 && tag < 0x80u8 {
        lemma_kexpose_own_bx(s, tag, trk);
    } else {
    }
}

/// `kbx` is reflexive.
pub proof fn lemma_kbx_refl(s: KState)
    ensures
        kbx(s, s),
{
}

/// After a loop head, an exposure is always possible, reports nothing and changes only the
/// exposure bookkeeping; any other event is the spec's.
#[verifier::spinoff_prover]
pub proof fn lemma_cnext_w(chk: spec_fn(nat) -> u8, d: XDrv, ev: TEv, rs: bool)
    ensures
        ev is Expose ==> cnext_w(chk, d, ev, rs).0 == WATCHED_OK && xbx(cnext_w(chk, d, ev,
            rs).1, d),
        !(ev is Expose) ==> cnext_w(chk, d, ev, rs) == cnext_st(chk, d, ev, rs),
{
    hide(kexpose);
    hide(kbx);
    if ev is Expose {
        let dr = if rs { creset(d, ev) } else { d };
        assert(dr.s == d.s && dr.hold == d.hold && dr.roots == d.roots);
        lemma_kexpose_bx(dr.s, xtag(dr, ev->Expose_0), true);
        assert(kbx(KState { many_exposed: true, ..dr.s }, dr.s)) by {
            reveal(kbx);
        }
        let x = xnext_w(chk, dr, ev);
        assert(x.0 == WATCHED_OK && kbx(x.1.s, d.s) && x.1.tags == dr.tags && x.1.hold == d.hold
            && x.1.roots == d.roots);
        if rs {
            let y = cunreset(x.1, d, ev);
            assert(y.tags =~= d.tags);
        }
    }
}

/// The check's state after `n` events of `evs[l..]` after a loop head.
pub open spec fn crun_w(chk: spec_fn(nat) -> u8, evs: Seq<TEv>, l: int, rs: Seq<bool>, d0: XDrv,
    n: nat) -> XDrv
    decreases n,
{
    if n == 0 {
        d0
    } else {
        cnext_w(chk, crun_w(chk, evs, l, rs, d0, (n - 1) as nat), evs[l + n - 1], rs[n - 1]).1
    }
}

/// The check's state at `e`, from `d` at `p`, after a loop head.
pub open spec fn cst_w(chk: spec_fn(nat) -> u8, evs: Seq<TEv>, rho: spec_fn(nat) -> bool, p: nat,
    e: nat, d: XDrv) -> XDrv {
    crun_w(chk, evs, p as int, crs(rho, p, (e - p) as nat), d, (e - p) as nat)
}

/// The check's verdict at event `q`, from `d` at `p`, after a loop head.
pub open spec fn ccode_w(chk: spec_fn(nat) -> u8, evs: Seq<TEv>, rho: spec_fn(nat) -> bool, p: nat,
    q: nat, d: XDrv) -> u8 {
    cnext_w(chk, cst_w(chk, evs, rho, p, q, d), evs[q as int], rho(q)).0
}

/// The check from `d` at `p` reports before `e`, after a loop head.
pub open spec fn crep_w(chk: spec_fn(nat) -> u8, evs: Seq<TEv>, rho: spec_fn(nat) -> bool, p: nat,
    e: nat, d: XDrv) -> bool {
    exists|q: nat| p <= q < e && #[trigger] ccode_w(chk, evs, rho, p, q, d) != WATCHED_OK
}

} // verus!
