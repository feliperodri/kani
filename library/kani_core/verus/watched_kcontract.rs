// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Loop contracts, the contract run against the unrolled run, for the
//! fragment without exposure slots (`k = 0`) and without pointers created from integers.
//!
//! Kani checks a loop with a contract by one contract run: the events before the loop, the
//! head (`watched_loop_head`, with nondeterministic choices), one iteration's events in which
//! the pointers the loop writes carry the unknown tag until it writes them, and the latch check.
//! Here the contract run of an iteration is a run of the code from the head state over the
//! unrolled run's events of that iteration, where the tags created by earlier iterations are
//! unknown, and any other use of a pointer may be unknown too (`cstep`, `ctrace`). It reports a
//! violation of the unrolled run at it or before it (`lemma_cseg`): while it reports `OK`, the
//! unrolled run's code reports `OK` too, and the two states stay related (`crel`): the tags it
//! knows have the unrolled run's codes, the slots holding them are the unrolled run's
//! (`ksim`), and a slot holding a tag it does not know is free in it and, in the unrolled run,
//! unprotected or not initialized, so it reports nothing.

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_impl::{
    WatchedSlot, check_fn, step_fn, fill_fn, cand_fn, unprotect_fn, slot_empty_fn, WATCHED_OK,
    WATCHED_EXPOSED_TAG, WATCHED_UNKNOWN_TAG, WATCHED_OTHER_TAG, WATCHED_UNKNOWN,
};
use crate::watched_compose::{slot_perm, slot_node, slot_ok, no_int, no_int_ev, lemma_slot_none};
use crate::watched_wild::*;
use crate::watched_kspec::*;
use crate::watched_kloop::*;
use crate::watched_kwild::*;
use crate::watched_kperm::*;
use crate::watched_kalarm::*;
use crate::watched_kcomplete::*;
use crate::watched_kinst::*;
use crate::watched_knoexp::*;
use crate::watched_kloopr::*;
use crate::watched_kcompose::{lemma_kend_parts, lemma_m6_bit6, kpick, lemma_kapply_shape, lemma_kend_rest};

verus! {

// =============================================================================================
// Slots that behave the same
// =============================================================================================

/// Two slots that behave the same pass the same checks.
pub proof fn lemma_ksim_check(x: WatchedSlot, y: WatchedSlot, l: bool, f: bool, wr: bool)
    requires
        ksim(x, y),
    ensures
        check_fn(y, l, f, wr) == check_fn(x, l, f, wr),
{
}

/// ... and take steps that behave the same.
pub proof fn lemma_ksim_step(x: WatchedSlot, y: WatchedSlot, l: bool, f: bool, wr: bool)
    requires
        ksim(x, y),
    ensures
        ksim(step_fn(x, l, f, wr), step_fn(y, l, f, wr)),
{
}

pub proof fn lemma_ksim_unprotect(x: WatchedSlot, y: WatchedSlot, end: bool)
    requires
        ksim(x, y),
    ensures
        ksim(unprotect_fn(x, end), unprotect_fn(y, end)),
{
}

pub proof fn lemma_ksim_book(x: WatchedSlot, y: WatchedSlot, x2: WatchedSlot, y2: WatchedSlot)
    requires
        ksim(x, y),
        x2 == (WatchedSlot { maybe_disabled: x2.maybe_disabled, exposed: x2.exposed, since_write:
            x2.since_write, after_write: x2.after_write, ..x }),
        y2 == (WatchedSlot { maybe_disabled: y2.maybe_disabled, exposed: y2.exposed, since_write:
            y2.since_write, after_write: y2.after_write, ..y }),
    ensures
        ksim(x2, y2),
{
}

pub proof fn lemma_ksim_refl(x: WatchedSlot)
    ensures
        ksim(x, x),
{
}

/// A filled slot that the fill leaves alone, and a free one that both fill alike.
pub proof fn lemma_ksim_fill(x: WatchedSlot, y: WatchedSlot, pick: bool, anc: u8, tree: u8,
    covers: bool, interior: bool, is_shared: bool, is_protected: bool, is_strong: bool, aw1: bool,
    aw2: bool)
    requires
        ksim(x, y) || pick,
    ensures
        ksim(fill_fn(x, pick, anc, tree, covers, interior, is_shared, is_protected, is_strong, aw1),
            fill_fn(y, pick, anc, tree, covers, interior, is_shared, is_protected, is_strong, aw2)),
{
    reveal(fill_fn);
}

/// The latch check reads only what `ksim` keeps.
pub proof fn lemma_klatch_ksim(x: WatchedSlot, y: WatchedSlot, e: WatchedSlot, common: bool,
    writers: bool, may: bool, init_ok: bool)
    requires
        ksim(x, y),
    ensures
        klatch_slot(y, e, common, writers, may, init_ok) == klatch_slot(x, e, common, writers, may, init_ok),
{
}


// =============================================================================================
// The contract run and its relation to the unrolled run
// =============================================================================================

/// The contract run knows tree tag `q`: its code is not the unknown tag.
pub open spec fn clive(dk: XDrv, q: nat) -> bool {
    q < dk.tags.len() && dk.tags[q as int] != WATCHED_UNKNOWN_TAG
}

/// Slot `j` of the two runs: the same if its tag is known to the contract run; otherwise free
/// in the contract run and, in the unrolled run, unprotected or not initialized.
pub open spec fn crel_v(x: WatchedSlot, y: WatchedSlot, live: bool, hc: nat, hk: nat) -> bool {
    if x.chosen {
        if live {
            y.chosen && hk == hc && ksim(x, y)
        } else {
            !y.chosen && (!x.protected || !x.initialized)
        }
    } else {
        !y.chosen
    }
}

pub open spec fn crel_slot(dc: XDrv, dk: XDrv, j: int) -> bool {
    crel_v(kslot(dc.s, j), kslot(dk.s, j), clive(dk, dc.hold[j]), dc.hold[j], dk.hold[j])
}

/// `kwrote` keeps the relation of a slot.
pub proof fn lemma_crel_v_wrote(x: WatchedSlot, y: WatchedSlot, w1: bool, w2: bool, live: bool,
    hc: nat, hk: nat)
    requires
        crel_v(x, y, live, hc, hk),
    ensures
        crel_v(kwrote_slot(x, w1), kwrote_slot(y, w2), live, hc, hk),
{
}

/// Bookkeeping keeps the relation of a slot.
pub proof fn lemma_crel_v_book(x: WatchedSlot, y: WatchedSlot, x2: WatchedSlot, y2: WatchedSlot,
    live: bool, hc: nat, hk: nat)
    requires
        crel_v(x, y, live, hc, hk),
        x2 == (WatchedSlot { maybe_disabled: x2.maybe_disabled, exposed: x2.exposed, since_write:
            x2.since_write, after_write: x2.after_write, ..x }),
        y2 == (WatchedSlot { maybe_disabled: y2.maybe_disabled, exposed: y2.exposed, since_write:
            y2.since_write, after_write: y2.after_write, ..y }),
    ensures
        crel_v(x2, y2, live, hc, hk),
{
    if x.chosen && live {
        lemma_ksim_book(x, y, x2, y2);
    }
}

/// The unrolled run's state `dc` (tree state `a`) and the contract run's state `dk`.
pub open spec fn crel(a: AbsState, dc: XDrv, dk: XDrv) -> bool {
    &&& dk.tags.len() == dc.tags.len()
    &&& forall|q: int|
        0 <= q < dk.tags.len() ==> #[trigger] dk.tags[q] == dc.tags[q] || dk.tags[q]
            == WATCHED_UNKNOWN_TAG
    &&& forall|q: nat, u: nat|
        q < a.count && clive(dk, q) && #[trigger] a.nodes[q].ancestors.contains(u) ==> clive(dk,
            u)
    &&& crel_slot(dc, dk, 0) && crel_slot(dc, dk, 1)
    &&& forall|j: int| 2 <= j < 6 ==> !(#[trigger] kslot(dc.s, j)).chosen && !kslot(dk.s, j).chosen
    &&& dc.s.tree_count == 0 && dk.s.tree_count == 0 && !dc.s.lost && !dk.s.lost
    &&& dc.s.expose_slots == 0 && dk.s.expose_slots == 0
    &&& dk.s.exposed_values == dc.s.exposed_values
    &&& dk.s.cell & 3u8 == 0u8
}

/// The pointer an event uses.
pub open spec fn evptr(ev: TEv) -> Option<TPtr> {
    match ev {
        TEv::Access(p, _) => Some(p),
        TEv::Retag(p, _) => Some(p),
        TEv::Dealloc(p) => Some(p),
        TEv::Expose(p) => Some(p),
        TEv::EndProt(_) => None,
    }
}

/// The tree tag of the pointer an event uses, if the code knows it.
pub open spec fn evq(d: XDrv, ev: TEv) -> Option<nat> {
    match evptr(ev) {
        Some(TPtr::Tag(q)) => if q < d.tags.len() { Some(q) } else { None },
        _ => None,
    }
}

/// The contract run's view of an event whose pointer it has reset: the pointer's tag unknown.
pub open spec fn creset(d: XDrv, ev: TEv) -> XDrv {
    match evq(d, ev) {
        Some(q) => XDrv { tags: d.tags.update(q as int, WATCHED_UNKNOWN_TAG), ..d },
        None => d,
    }
}

/// After the event, the reset pointer's tag is known again.
pub open spec fn cunreset(d2: XDrv, d: XDrv, ev: TEv) -> XDrv {
    match evq(d, ev) {
        Some(q) => XDrv { tags: d2.tags.update(q as int, d.tags[q as int]), ..d2 },
        None => d2,
    }
}

/// One event of the contract run, with `rs` when its pointer carries the unknown tag (the loop
/// writes it and has not yet).
pub open spec fn cstep(ch: spec_fn(nat) -> u8, d: XDrv, ev: TEv, rs: bool, code: u8, d2: XDrv)
    -> bool {
    let dr = if rs { creset(d, ev) } else { d };
    &&& xfeasible(dr, ev)
    &&& code == xnext(ch, dr, ev).0
    &&& d2 == (if rs { cunreset(xnext(ch, dr, ev).1, d, ev) } else { xnext(ch, dr, ev).1 })
}

/// A contract run over the events `evs[l..l + rs.len()]`, from `d0`, with the resets `rs`.
pub open spec fn ctrace_at(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, l: int, rs: Seq<bool>, d0: XDrv,
    tr: Seq<XDrv>, codes: Seq<u8>) -> bool {
    &&& 0 <= l
    &&& l + rs.len() <= evs.len()
    &&& tr.len() == rs.len() + 1
    &&& codes.len() == rs.len()
    &&& tr[0] == d0
    &&& forall|k: int|
        0 <= k < rs.len() ==> #[trigger] cstep(ch, tr[k], evs[l + k], rs[k], codes[k], tr[k + 1])
}

// ---------------------------------------------------------------------------------------------
// Checks of the slots
// ---------------------------------------------------------------------------------------------

/// A slot no access reaches passes.
pub proof fn lemma_check_none(x: WatchedSlot, wr: bool)
    ensures
        check_fn(x, false, false, wr) == WATCHED_OK,
{
}

/// A foreign access never fails at a slot that is unprotected or not initialized.
pub proof fn lemma_check_dead(x: WatchedSlot, f: bool, wr: bool)
    requires
        !x.protected || !x.initialized,
        x.active ==> x.initialized,
    ensures
        check_fn(x, false, f, wr) == WATCHED_OK,
        (step_fn(x, false, f, wr).protected == x.protected),
        (step_fn(x, false, f, wr).initialized == x.initialized),
        step_fn(x, false, f, wr).chosen == x.chosen,
        step_fn(x, false, f, wr).active ==> step_fn(x, false, f, wr).initialized,
{
}

/// The masks of an access agree on the slots the contract run knows, and reach a slot it does
/// not know only as foreign.
pub open spec fn cmasks(dc: XDrv, dk: XDrv, lc: u8, fc: u8, lk: u8, fk: u8) -> bool {
    &&& forall|j: int|
        0 <= j < 2 && #[trigger] kslot(dc.s, j).chosen && clive(dk, dc.hold[j]) ==> (lc & kbit(j)
            != 0u8) == (lk & kbit(j) != 0u8) && (fc & kbit(j) != 0u8) == (fk & kbit(j) != 0u8)
    &&& forall|j: int|
        0 <= j < 2 && #[trigger] kslot(dc.s, j).chosen && !clive(dk, dc.hold[j]) ==> lc & kbit(j)
            == 0u8
}

/// `kapply`'s verdict on the two runs.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_capply_code(dc: XDrv, dk: XDrv, lc: u8, fc: u8, lk: u8, fk: u8, wr: bool)
    requires
        crel_slot(dc, dk, 0),
        kraw2(dc.s.w),
        cmasks(dc, dk, lc, fc, lk, fk),
        dc.s.cell & 1u8 == 0u8 && dk.s.cell & 1u8 == 0u8,
        kapply(dk.s, lk, fk, wr).0 == WATCHED_OK,
    ensures
        kapply(dc.s, lc, fc, wr).0 == WATCHED_OK,
{
    hide(step_fn);
    hide(check_fn);
    hide(ksim);
    hide(kapply);
    lemma_kapply_shape(dc.s, lc, fc, wr);
    lemma_kapply_shape(dk.s, lk, fk, wr);
    assert(kbit(0) == 1u8);
    let w = dc.s.w;
    let wk = dk.s.w;
    assert(kslot(dc.s, 0) == w);
    if w.chosen {
        if clive(dk, dc.hold[0]) {
            lemma_ksim_check(w, wk, w.chosen && lc & 1 != 0, w.chosen && fc & 1 != 0, wr);
        } else {
            reveal(check_fn);
            reveal(step_fn);
            lemma_check_dead(w, w.chosen && fc & 1 != 0, wr);
            lemma_check_none(wk, wr);
        }
    } else {
        reveal(check_fn);
        lemma_check_none(w, wr);
        lemma_check_none(wk, wr);
    }
}

/// `kapply` keeps slot `j`'s relation, when both runs accept the access.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_capply_slot(dc: XDrv, dk: XDrv, lc: u8, fc: u8, lk: u8, fk: u8, wr: bool,
    j: int)
    requires
        0 <= j < 2,
        crel_slot(dc, dk, j),
        kraw2(kslot(dc.s, j)),
        cmasks(dc, dk, lc, fc, lk, fk),
        dc.s.cell & kbit(j) == 0u8 && dk.s.cell & kbit(j) == 0u8,
        kapply(dk.s, lk, fk, wr).0 == WATCHED_OK,
        kapply(dc.s, lc, fc, wr).0 == WATCHED_OK,
    ensures
        crel_v(kslot(kapply(dc.s, lc, fc, wr).1, j), kslot(kapply(dk.s, lk, fk, wr).1, j), clive(
            dk, dc.hold[j]), dc.hold[j], dk.hold[j]),
{
    hide(step_fn);
    hide(check_fn);
    hide(ksim);
    hide(kapply);
    let x = kslot(dc.s, j);
    let y = kslot(dk.s, j);
    lemma_kapply_j(dc.s, lc, fc, wr, j);
    lemma_kapply_j(dk.s, lk, fk, wr, j);
    if x.chosen && clive(dk, dc.hold[j]) {
        lemma_ksim_step(x, y, x.chosen && lc & kbit(j) != 0u8, x.chosen && fc & kbit(j) != 0u8,
            wr);
        reveal(step_fn);
    } else if x.chosen {
        reveal(step_fn);
        reveal(check_fn);
        lemma_check_dead(x, x.chosen && fc & kbit(j) != 0u8, wr);
    } else {
        reveal(step_fn);
    }
}

/// `kapply` keeps the exposure slots empty.
pub proof fn lemma_capply_e(s: KState, l: u8, f: u8, wr: bool)
    requires
        forall|j: int| 2 <= j < 6 ==> !(#[trigger] kslot(s, j)).chosen,
    ensures
        forall|j: int| 2 <= j < 6 ==> !(#[trigger] kslot(kapply(s, l, f, wr).1, j)).chosen,
        kraw2(s.w) ==> kraw2(kapply(s, l, f, wr).1.w),
        kraw2(s.t) ==> kraw2(kapply(s, l, f, wr).1.t),
{
    hide(step_fn);
    hide(kapply);
    assert forall|j: int| 2 <= j < 6 implies !(#[trigger] kslot(kapply(s, l, f, wr).1, j)).chosen
        by {
        lemma_kapply_j(s, l, f, wr, j);
        reveal(step_fn);
    }
    lemma_kfwd_apply(s, l, f, wr);
    assert(kfwj(s, kapply(s, l, f, wr).1, 0u8, 0) && kfwj(s, kapply(s, l, f, wr).1, 0u8, 1));
    lemma_kbit_nonzero(0u8, 0);
    lemma_kbit_nonzero(0u8, 1);
}


// ---------------------------------------------------------------------------------------------
// Events
// ---------------------------------------------------------------------------------------------

/// The facts the unrolled run gives at an event.
pub open spec fn cctx(a: AbsState, dc: XDrv) -> bool {
    &&& xrel(a, dc)
    &&& all_main(a)
    &&& kall_raw2(dc.s)
}

/// An access through a tag the contract run knows: the masks agree.
pub proof fn lemma_cmasks_access(a: AbsState, dc: XDrv, dk: XDrv, q: nat)
    requires
        cctx(a, dc),
        crel(a, dc, dk),
        q < a.count,
        clive(dk, q),
    ensures
        ({
            let below = kbelow(dc.tags[q as int]);
            let mask = if dc.tags[q as int] <= 0xCDu8 { 63u8 } else { 0u8 };
            cmasks(dc, dk, below, !below & mask, below, !below & mask)
        }),
{
    lemma_xstr_get(a, dc);
    assert(xtag_ok(a, dc, q));
    let x = eff(a, q);
    reveal(ti);
    assert(a.nodes[q].ancestors.contains(q));
    if a.nodes[q].cell {
        assert(cell_ok(a, q));
    }
    assert(a.nodes[q].ancestors.contains(x));
    assert(clive(dk, x));
    let below = kbelow(dc.tags[q as int]);
    assert forall|j: int| 0 <= j < 2 && #[trigger] kslot(dc.s, j).chosen && !clive(dk, dc.hold[j])
        implies below & kbit(j) == 0u8 by {
        if below & kbit(j) != 0u8 {
            assert(a.nodes[x].ancestors.contains(dc.hold[j]));
        }
    }
}

/// The contract run accepts an access only through a tag it knows.
pub proof fn lemma_kaccess_unknown_tag(s: KState, wr: bool)
    requires
        !s.lost,
        s.tree_count == 0,
    ensures
        kaccess(s, WATCHED_UNKNOWN_TAG, wr, true).0 != WATCHED_OK,
{
    hide(kapply);
}

/// `kapply` and `kwrote` change only the slots and `any_write`.
pub proof fn lemma_kapply_flags(s: KState, l: u8, f: u8, wr: bool)
    ensures
        ({
            let s2 = kapply(s, l, f, wr).1;
            &&& s2.lost == s.lost && s2.tree_count == s.tree_count && s2.expose_slots
                == s.expose_slots
            &&& s2.exposed_values == s.exposed_values && s2.unknown_exposed == s.unknown_exposed
            &&& s2.cell == s.cell && s2.cexposed == s.cexposed
        }),
{
    hide(step_fn);
    hide(check_fn);
}

pub proof fn lemma_kwrote_flags(s: KState, w: bool)
    ensures
        ({
            let s2 = kwrote(s, w);
            &&& s2.lost == s.lost && s2.tree_count == s.tree_count && s2.expose_slots
                == s.expose_slots
            &&& s2.exposed_values == s.exposed_values && s2.unknown_exposed == s.unknown_exposed
            &&& s2.cell == s.cell && s2.cexposed == s.cexposed
        }),
{
    hide(kwrote_slot);
}

/// The main access of the two runs: what the access lemmas need.
pub open spec fn cacc_pre(dc: XDrv, dk: XDrv, c: u8, wr: bool) -> bool {
    &&& crel_slot(dc, dk, 0)
    &&& crel_slot(dc, dk, 1)
    &&& kraw2(dc.s.w) && kraw2(dc.s.t)
    &&& !dc.s.lost && !dk.s.lost && dc.s.tree_count == 0 && dk.s.tree_count == 0
    &&& c <= 0xCDu8
    &&& cmasks(dc, dk, kbelow(c), !kbelow(c) & 63u8, kbelow(c), !kbelow(c) & 63u8)
    &&& kaccess(dk.s, c, wr, true).0 == WATCHED_OK
    &&& dc.s.cell & 3u8 == 0u8 && dk.s.cell & 3u8 == 0u8
}

/// Neither run's `W` or `T` holds a `Cell`.
pub proof fn lemma_cell3_of(a: AbsState, dc: XDrv, dk: XDrv)
    requires
        cctx(a, dc),
        crel(a, dc, dk),
    ensures
        dc.s.cell & 3u8 == 0u8 && dk.s.cell & 3u8 == 0u8,
        dc.s.cell & 1u8 == 0u8 && dc.s.cell & 2u8 == 0u8,
        dk.s.cell & 1u8 == 0u8 && dk.s.cell & 2u8 == 0u8,
        dc.s.cell & kbit(0) == 0u8 && dc.s.cell & kbit(1) == 0u8,
        dk.s.cell & kbit(0) == 0u8 && dk.s.cell & kbit(1) == 0u8,
{
    lemma_xstr_get(a, dc);
    lemma_xwt_nocell(a, dc);
    let c = dc.s.cell;
    assert(c & 3u8 == 0u8) by (bit_vector)
        requires
            c & 1u8 == 0u8,
            c & 2u8 == 0u8,
    ;
    lemma_cell3(dk.s.cell);
}

/// The code's `W` and `T` hold no `Cell`.
pub proof fn lemma_cctx_cell3(a: AbsState, d: XDrv)
    requires
        cctx(a, d),
    ensures
        d.s.cell & 3u8 == 0u8,
{
    lemma_xwt_nocell(a, d);
    let c = d.s.cell;
    assert(c & 3u8 == 0u8) by (bit_vector)
        requires
            c & 1u8 == 0u8,
            c & 2u8 == 0u8,
    ;
}

/// `W`'s and `T`'s bits of a `cell` mask without them.
pub proof fn lemma_cell3(c: u8)
    requires
        c & 3u8 == 0u8,
    ensures
        c & 1u8 == 0u8,
        c & 2u8 == 0u8,
        c & kbit(0) == 0u8,
        c & kbit(1) == 0u8,
{
    assert(c & 1u8 == 0u8 && c & 2u8 == 0u8) by (bit_vector)
        requires
            c & 3u8 == 0u8,
    ;
    assert(kbit(0) == 1u8 && kbit(1) == 2u8);
}

/// `kaccess` through a known tag is `kapply` then `kwrote`.
pub proof fn lemma_kaccess_known_form(s: KState, c: u8, wr: bool)
    requires
        !s.lost,
        s.tree_count == 0,
        c <= 0xCDu8,
    ensures
        kaccess(s, c, wr, true).0 == kapply(s, kbelow(c), !kbelow(c) & 63u8, wr).0,
        kaccess(s, c, wr, true).1 == kwrote(kapply(s, kbelow(c), !kbelow(c) & 63u8, wr).1, kapply(
            s, kbelow(c), !kbelow(c) & 63u8, wr).0 == WATCHED_OK && wr),
{
    hide(kapply);
    hide(kwrote);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_crel_kaccess_code(dc: XDrv, dk: XDrv, c: u8, wr: bool)
    requires
        cacc_pre(dc, dk, c, wr),
    ensures
        kaccess(dc.s, c, wr, true).0 == WATCHED_OK,
        kapply(dc.s, kbelow(c), !kbelow(c) & 63u8, wr).0 == WATCHED_OK,
        kapply(dk.s, kbelow(c), !kbelow(c) & 63u8, wr).0 == WATCHED_OK,
{
    hide(kaccess);
    hide(kapply);
    hide(kwrote);
    hide(crel_slot);
    hide(cmasks);
    let below = kbelow(c);
    let m = !below & 63u8;
    lemma_kaccess_known_form(dc.s, c, wr);
    lemma_kaccess_known_form(dk.s, c, wr);
    reveal(crel_slot);
    lemma_cell3(dc.s.cell);
    lemma_cell3(dk.s.cell);
    lemma_capply_code(dc, dk, below, m, below, m, wr);
}

/// Slot `j` after the main access of the two runs.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_crel_kaccess_slot(dc: XDrv, dk: XDrv, c: u8, wr: bool, j: int)
    requires
        0 <= j < 2,
        crel_slot(dc, dk, j),
        kraw2(kslot(dc.s, j)),
        cmasks(dc, dk, kbelow(c), !kbelow(c) & 63u8, kbelow(c), !kbelow(c) & 63u8),
        kapply(dc.s, kbelow(c), !kbelow(c) & 63u8, wr).0 == WATCHED_OK,
        kapply(dk.s, kbelow(c), !kbelow(c) & 63u8, wr).0 == WATCHED_OK,
        dc.s.cell & 3u8 == 0u8 && dk.s.cell & 3u8 == 0u8,
    ensures
        crel_v(kslot(kwrote(kapply(dc.s, kbelow(c), !kbelow(c) & 63u8, wr).1, wr), j), kslot(
            kwrote(kapply(dk.s, kbelow(c), !kbelow(c) & 63u8, wr).1, wr), j), clive(dk,
            dc.hold[j]), dc.hold[j], dk.hold[j]),
{
    hide(kapply);
    hide(kwrote);
    hide(cmasks);
    hide(ksim);
    hide(crel_v);
    hide(crel_slot);
    let below = kbelow(c);
    let m = !below & 63u8;
    let rc = kapply(dc.s, below, m, wr);
    let rk = kapply(dk.s, below, m, wr);
    lemma_cell3(dc.s.cell);
    lemma_cell3(dk.s.cell);
    lemma_capply_slot(dc, dk, below, m, below, m, wr, j);
    lemma_kwrote_j(rc.1, wr, j);
    lemma_kwrote_j(rk.1, wr, j);
    let x = kslot(rc.1, j);
    let y = kslot(rk.1, j);
    reveal(crel_v);
    lemma_crel_v_wrote(x, y, wr, wr, clive(dk, dc.hold[j]), dc.hold[j], dk.hold[j]);
}

/// The main access of the two runs, through a tag both know: the same verdict, and `W` and `T`
/// stay related.
pub proof fn lemma_crel_kaccess(dc: XDrv, dk: XDrv, c: u8, wr: bool)
    requires
        cacc_pre(dc, dk, c, wr),
    ensures
        kaccess(dc.s, c, wr, true).0 == WATCHED_OK,
        crel_slot(XDrv { s: kaccess(dc.s, c, wr, true).1, ..dc }, XDrv { s: kaccess(dk.s, c, wr,
            true).1, ..dk }, 0),
        crel_slot(XDrv { s: kaccess(dc.s, c, wr, true).1, ..dc }, XDrv { s: kaccess(dk.s, c, wr,
            true).1, ..dk }, 1),
{
    hide(kaccess);
    hide(kapply);
    hide(kwrote);
    hide(crel_slot);
    hide(cmasks);
    lemma_crel_kaccess_code(dc, dk, c, wr);
    lemma_kaccess_known_form(dc.s, c, wr);
    lemma_kaccess_known_form(dk.s, c, wr);
    reveal(crel_slot);
    lemma_crel_kaccess_slot(dc, dk, c, wr, 0);
    lemma_crel_kaccess_slot(dc, dk, c, wr, 1);
    let sc = kaccess(dc.s, c, wr, true).1;
    let sk = kaccess(dk.s, c, wr, true).1;
    assert(sc == kwrote(kapply(dc.s, kbelow(c), !kbelow(c) & 63u8, wr).1, wr));
    assert(sk == kwrote(kapply(dk.s, kbelow(c), !kbelow(c) & 63u8, wr).1, wr));
}


// ---------------------------------------------------------------------------------------------
// Protector ends
// ---------------------------------------------------------------------------------------------

/// Two masks of six slots with the same bits are equal.
pub proof fn lemma_mask_eq(x: u8, y: u8)
    requires
        x < 64,
        y < 64,
        forall|j: int| 0 <= j < 6 ==> (x & #[trigger] kbit(j) != 0u8) == (y & kbit(j) != 0u8),
    ensures
        x == y,
{
    assert(kbit(0) == 1u8 && kbit(1) == 2u8 && kbit(2) == 4u8 && kbit(3) == 8u8 && kbit(4)
        == 16u8 && kbit(5) == 32u8);
    assert((x & 1u8 != 0u8) == (y & 1u8 != 0u8) && (x & 2u8 != 0u8) == (y & 2u8 != 0u8));
    assert((x & 4u8 != 0u8) == (y & 4u8 != 0u8) && (x & 8u8 != 0u8) == (y & 8u8 != 0u8));
    assert((x & 16u8 != 0u8) == (y & 16u8 != 0u8) && (x & 32u8 != 0u8) == (y & 32u8 != 0u8));
    assert(x < 64 && y < 64 && (x & 1u8 != 0u8) == (y & 1u8 != 0u8) && (x & 2u8 != 0u8) == (y
        & 2u8 != 0u8) && (x & 4u8 != 0u8) == (y & 4u8 != 0u8) && (x & 8u8 != 0u8) == (y & 8u8
        != 0u8) && (x & 16u8 != 0u8) == (y & 16u8 != 0u8) && (x & 32u8 != 0u8) == (y & 32u8
        != 0u8) ==> x == y) by (bit_vector);
}

/// The bits of `kslot_of`.
pub proof fn lemma_kslot_of_j(s: KState, b: u8, j: int)
    requires
        0 <= j < 6,
    ensures
        (kslot_of(s, b) & kbit(j) != 0u8) == (kslot(s, j).chosen && kslot(s, j).anc == b),
        kslot_of(s, b) < 64,
{
    lemma_m6_kbit(s.w.chosen && s.w.anc == b, s.t.chosen && s.t.anc == b, s.e1.chosen && s.e1.anc
        == b, s.e2.chosen && s.e2.anc == b, s.e3.chosen && s.e3.anc == b, s.e4.chosen && s.e4.anc
        == b, j);
    lemma_m6_bit6(s.w.chosen && s.w.anc == b, s.t.chosen && s.t.anc == b, s.e1.chosen && s.e1.anc
        == b, s.e2.chosen && s.e2.anc == b, s.e3.chosen && s.e3.anc == b, s.e4.chosen && s.e4.anc
        == b);
}

/// The end of a tag the code does not know does nothing.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_kend_unknown_tag(s: KState)
    requires
        !s.lost,
    ensures
        kend(s, WATCHED_UNKNOWN_TAG).0 == WATCHED_OK,
        kend(s, WATCHED_UNKNOWN_TAG).1 == s,
{
    hide(kend);
    hide(kapply);
    hide(kunprotect);
    hide(kend_acc);
    hide(kend_skip);
    hide(kskip_slot);
    let c = WATCHED_UNKNOWN_TAG;
    let p = kend_plan(s, c);
    assert(kbelow(c) == 0u8);
    let cc = s.cell;
    assert(0u8 & 1u8 == 0u8 && 0u8 & 2u8 == 0u8 && 0u8 & !3u8 == 0u8 && 0u8 & !3u8 & !cc == 0u8)
        by (bit_vector);
    assert(p.ends == 0u8 && !p.skipped && !p.is_w && !p.is_t);
    lemma_kend_skip_same(s, c);
    lemma_kend_parts(s, c);
    reveal(kend_acc);
    let a = kend_acc(s, s, c);
    assert(!a.applies && !a.go && a.local == 0u8 && a.foreign == 0u8);
    assert(!a.in_wild_tree && !a.many);
    lemma_kapply_zero(s);
    reveal(kunprotect);
    assert(0u8 & 4u8 == 0u8 && 0u8 & 8u8 == 0u8 && 0u8 & 16u8 == 0u8 && 0u8 & 32u8 == 0u8)
        by (bit_vector);
    assert(kunprotect(s, 0u8) == s);
}

/// An end that is neither `W`'s nor `T`'s own does not apply its access.
pub proof fn lemma_kend_acc_noapply(s: KState, s1: KState, c: u8)
    requires
        !kend_plan(s, c).is_w,
        !kend_plan(s, c).is_t,
    ensures
        ({
            let a = kend_acc(s, s1, c);
            &&& !a.applies && !a.go && a.local == 0u8 && a.foreign == 0u8
            &&& !a.in_wild_tree && !a.many
        }),
{
    hide(kend_plan);
    hide(kholders);
    hide(kexposed);
    hide(kskipped);
    hide(kchosen);
}

/// The skipped-end bookkeeping changes only the slots' `maybe_disabled`.
pub proof fn lemma_kend_skip_flags(s: KState, c: u8)
    ensures
        kend_skip(s, c).lost == s.lost && kend_skip(s, c).tree_count == s.tree_count,
        kend_skip(s, c).exposed_values == s.exposed_values && kend_skip(s, c).expose_slots
            == s.expose_slots,
        kend_skip(s, c).cell == s.cell,
{
    hide(kskip_slot);
    hide(kend_plan);
}

/// The end of a tag that is not a slot's own reference: no access, only bookkeeping.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_kend_noown_ok(s: KState, c: u8)
    requires
        !s.lost,
        !(kbelow(c) != 0 && kend_plan(s, c).kind == 1),
    ensures
        kend(s, c).0 == WATCHED_OK,
        forall|j: int| 0 <= j < 6 ==> #[trigger] kslot(kend(s, c).1, j) == kskip_slot(kslot(s, j),
            kend_plan(s, c).skipped && s.cell & kbit(j) == 0u8, kend_plan(s, c).below & kbit(j)
            != 0u8, kend_plan(s, c).wild_slots & kbit(j) != 0u8),
        kend(s, c).1.lost == s.lost && kend(s, c).1.tree_count == s.tree_count,
{
    hide(kend);
    hide(kapply);
    hide(kunprotect);
    hide(kskip_slot);
    hide(kend_acc);
    hide(kend_skip);
    let p = kend_plan(s, c);
    assert(p.ends == 0u8);
    assert(0u8 & 1u8 == 0u8 && 0u8 & 2u8 == 0u8) by (bit_vector);
    assert(!p.is_w && !p.is_t);
    lemma_kend_parts(s, c);
    let s1 = kend_skip(s, c);
    lemma_kend_acc_noapply(s, s1, c);
    let a = kend_acc(s, s1, c);
    lemma_kapply_zero(s1);
    reveal(kunprotect);
    assert(0u8 & 4u8 == 0u8 && 0u8 & 8u8 == 0u8 && 0u8 & 16u8 == 0u8 && 0u8 & 32u8 == 0u8)
        by (bit_vector);
    assert(kunprotect(s1, 0u8) == s1);
    assert forall|j: int| 0 <= j < 6 implies #[trigger] kslot(kend(s, c).1, j) == kskip_slot(kslot(
        s, j), p.skipped && s.cell & kbit(j) == 0u8, p.below & kbit(j) != 0u8, p.wild_slots & kbit(
        j) != 0u8) by {
        lemma_kend_skip_j(s, c, j);
    }
    lemma_kend_skip_flags(s, c);
}


/// The end of `W`'s or `T`'s own reference (slot `i`), with no wildcard tree: its access and the
/// unprotect of the slot.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_kend_own_form(s: KState, c: u8, i: int)
    requires
        !s.lost,
        s.tree_count == 0,
        0 <= i < 2,
        kend_plan(s, c).ends == kbit(i),
    ensures
        ({
            let x = kslot(s, i);
            let applies = x.protected && x.initialized && x.valid;
            let is_write = x.active && !x.frozen;
            let desc = kholders(s, kbit(i)) & !kbit(i);
            let local = if applies { x.anc } else { 0u8 };
            let foreign = if applies { kchosen(s) & !x.anc & !desc } else { 0u8 };
            let r = kapply(s, local, foreign, applies && is_write);
            &&& kend(s, c).0 == r.0
            &&& kend(s, c).1 == kunprotect(r.1, kbit(i))
        }),
{
    hide(kend);
    hide(kapply);
    hide(kunprotect);
    hide(kskip_slot);
    hide(kholders);
    hide(kexposed);
    hide(kskipped);
    hide(kchosen);
    let p = kend_plan(s, c);
    assert(kbit(0) == 1u8 && kbit(1) == 2u8);
    assert(1u8 & 1u8 != 0u8 && 1u8 & 2u8 == 0u8 && 2u8 & 1u8 == 0u8 && 2u8 & 2u8 != 0u8 && 1u8
        & !3u8 == 0u8 && 2u8 & !3u8 == 0u8 && 1u8 & 3u8 == 1u8 && 2u8 & 3u8 == 2u8) by (bit_vector);
    assert(p.is_w == (i == 0) && p.is_t == (i == 1));
    assert(p.ends & !3u8 == 0u8);
    let cc = s.cell;
    let pe = p.ends;
    assert(pe & !3u8 & !cc == 0u8) by (bit_vector)
        requires
            pe & !3u8 == 0u8,
    ;
    assert(p.kind == 1u8 ==> !p.skipped);
    assert(p.wild_slots == 0u8);
    let sk = (p.below != 0 && p.kind == 0) || (p.known && p.kind == 3) || (p.ends & !3u8 & !s.cell
        != 0);
    assert(p.skipped == sk);
    // An own reference has kind 1, and so the end is not skipped.
    assert(p.ends != 0u8 ==> p.below != 0 && p.kind == 1) by {
        assert(0u8 & 1u8 == 0u8 && 0u8 & 2u8 == 0u8) by (bit_vector);
    }
    assert(!p.skipped);
    lemma_kend_skip_same(s, c);
    lemma_kend_parts(s, c);
    let a = kend_acc(s, s, c);
    let x = kslot(s, i);
    assert(a.applies == (x.protected && x.initialized && x.valid));
    assert(a.is_write == (x.active && !x.frozen));
    assert(a.anc == x.anc);
    assert(1u8 & 0u8 == 0u8 && 2u8 & 0u8 == 0u8) by (bit_vector);
    assert(!a.in_wild_tree && !a.many);
    assert(a.skip == 0u8);
    assert(p.ends & 3u8 == kbit(i));
    let desc = kholders(s, kbit(i)) & !kbit(i);
    let f0 = kchosen(s) & !x.anc & !desc;
    assert(f0 & !0u8 == f0) by (bit_vector);
    assert(a.descendants == desc);
    assert(a.foreign == (if a.go { f0 } else { 0u8 }));
}


/// The relation of a slot after the end's unprotect.
pub proof fn lemma_crel_v_unprotect(x: WatchedSlot, y: WatchedSlot, end: bool, live: bool, hc: nat,
    hk: nat)
    requires
        crel_v(x, y, live, hc, hk),
        end ==> x.chosen && live,
    ensures
        crel_v(unprotect_fn(x, end), unprotect_fn(y, end), live, hc, hk),
{
    if x.chosen && live {
        lemma_ksim_unprotect(x, y, end);
    }
}

/// The masks of the end of a live own reference (slot `i`) agree.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cmasks_end(a: AbsState, dc: XDrv, dk: XDrv, t: nat, i: int)
    requires
        cctx(a, dc),
        crel(a, dc, dk),
        0 <= i < 2,
        kslot(dc.s, i).chosen,
        dc.hold[i] == t,
        t < a.count,
        clive(dk, t),
    ensures
        ({
            let x = kslot(dc.s, i);
            let y = kslot(dk.s, i);
            let dsc = kholders(dc.s, kbit(i)) & !kbit(i);
            let dsk = kholders(dk.s, kbit(i)) & !kbit(i);
            let fc = kchosen(dc.s) & !x.anc & !dsc;
            let fk = kchosen(dk.s) & !y.anc & !dsk;
            cmasks(dc, dk, x.anc, fc, y.anc, fk)
        }),
{
    hide(crel_slot);
    hide(ksim);
    lemma_xstr_get(a, dc);
    let x = kslot(dc.s, i);
    let y = kslot(dk.s, i);
    reveal(crel_slot);
    reveal(ksim);
    assert(y.anc == x.anc);
    let bi = kbit(i);
    let dsc = kholders(dc.s, bi) & !bi;
    let dsk = kholders(dk.s, bi) & !bi;
    let fc = kchosen(dc.s) & !x.anc & !dsc;
    let fk = kchosen(dk.s) & !y.anc & !dsk;
    assert forall|j: int|
        0 <= j < 2 && #[trigger] kslot(dc.s, j).chosen && clive(dk, dc.hold[j]) implies (x.anc
        & kbit(j) != 0u8) == (y.anc & kbit(j) != 0u8) && (fc & kbit(j) != 0u8) == (fk & kbit(j)
        != 0u8) by {
        lemma_kholders_j(dc.s, bi, j);
        lemma_kholders_j(dk.s, bi, j);
        lemma_kmasks_j(dc.s, j);
        lemma_kmasks_j(dk.s, j);
        assert(crel_slot(dc, dk, j));
        let b = kbit(j);
        let cc = kchosen(dc.s);
        let ck = kchosen(dk.s);
        let hc = kholders(dc.s, bi);
        let hk = kholders(dk.s, bi);
        let an = x.anc;
        assert(((cc & !an & !(hc & !bi)) & b != 0u8) == (cc & b != 0u8 && an & b == 0u8 && !(hc
            & b != 0u8 && bi & b == 0u8))) by (bit_vector)
            requires
                b == 1u8 || b == 2u8 || b == 4u8 || b == 8u8 || b == 16u8 || b == 32u8,
        ;
        assert(((ck & !an & !(hk & !bi)) & b != 0u8) == (ck & b != 0u8 && an & b == 0u8 && !(hk
            & b != 0u8 && bi & b == 0u8))) by (bit_vector)
            requires
                b == 1u8 || b == 2u8 || b == 4u8 || b == 8u8 || b == 16u8 || b == 32u8,
        ;
    }
    assert forall|j: int|
        0 <= j < 2 && #[trigger] kslot(dc.s, j).chosen && !clive(dk, dc.hold[j]) implies x.anc
        & kbit(j) == 0u8 by {
        assert(xanc_ok(a, dc, i, j));
        if x.anc & kbit(j) != 0u8 {
            assert(a.nodes[t].ancestors.contains(dc.hold[j]));
        }
    }
}


/// The two runs' ends of a live own reference (slot `i`) have the same plan.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_kend_plan_same(a: AbsState, dc: XDrv, dk: XDrv, t: nat, i: int)
    requires
        cctx(a, dc),
        crel(a, dc, dk),
        0 <= i < 2,
        t < a.count,
        clive(dk, t),
        kslot(dc.s, i).chosen,
        dc.hold[i] == t,
        kslot_of(dc.s, kbelow(dc.tags[t as int])) == kbit(i),
        0x40u8 <= dc.tags[t as int] < 0x80u8,
        kbelow(dc.tags[t as int]) != 0u8,
    ensures
        kend_plan(dk.s, dk.tags[t as int]).ends == kbit(i),
        kend_plan(dc.s, dc.tags[t as int]).ends == kbit(i),
{
    hide(crel_slot);
    hide(ksim);
    lemma_xstr_get(a, dc);
    let c = dc.tags[t as int];
    assert(dk.tags[t as int] == c);
    let b = kbelow(c);
    lemma_kend_plan_own(dc.s, c, i);
    assert(c >> 6u8 == 1u8) by (bit_vector)
        requires
            0x40u8 <= c < 0x80u8,
    ;
    assert forall|j: int| 0 <= j < 6 implies (kslot_of(dk.s, b) & #[trigger] kbit(j) != 0u8) == (
        kslot_of(dc.s, b) & kbit(j) != 0u8) by {
        lemma_kslot_of_j(dk.s, b, j);
        lemma_kslot_of_j(dc.s, b, j);
        if j < 2 {
            reveal(crel_slot);
            reveal(ksim);
            assert(crel_slot(dc, dk, j));
            if kslot(dc.s, j).chosen && !clive(dk, dc.hold[j]) {
                // A slot the contract run does not know is not the own slot of `t`.
                if kslot(dc.s, j).anc == b {
                    lemma_kslot_of_j(dc.s, b, j);
                    assert(kslot_of(dc.s, b) & kbit(j) != 0u8);
                    assert(kbit(i) & kbit(j) != 0u8);
                    assert(i == j) by {
                        assert(kbit(0) == 1u8 && kbit(1) == 2u8);
                        assert(1u8 & 2u8 == 0u8 && 2u8 & 1u8 == 0u8) by (bit_vector);
                    }
                }
            }
        } else {
            assert(!kslot(dc.s, j).chosen && !kslot(dk.s, j).chosen);
        }
    }
    lemma_kslot_of_j(dk.s, b, 0);
    lemma_kslot_of_j(dc.s, b, 0);
    lemma_mask_eq(kslot_of(dk.s, b), kslot_of(dc.s, b));
}

/// The facts the end of a live own reference of slot `i` needs.
pub open spec fn cend_pre(a: AbsState, dc: XDrv, dk: XDrv, t: nat, i: int) -> bool {
    &&& cctx(a, dc)
    &&& crel(a, dc, dk)
    &&& 0 <= i < 2
    &&& t < a.count
    &&& clive(dk, t)
    &&& kslot(dc.s, i).chosen
    &&& dc.hold[i] == t
    &&& kslot_of(dc.s, kbelow(dc.tags[t as int])) == kbit(i)
    &&& 0x40u8 <= dc.tags[t as int] < 0x80u8
    &&& kbelow(dc.tags[t as int]) != 0u8
}

/// The end access of slot `i` on the two runs: the masks, as `lemma_kend_own_form` gives them.
pub open spec fn cend_masks(s: KState, i: int) -> (u8, u8, bool) {
    let x = kslot(s, i);
    let applies = x.protected && x.initialized && x.valid;
    let is_write = x.active && !x.frozen;
    let desc = kholders(s, kbit(i)) & !kbit(i);
    (if applies { x.anc } else { 0u8 }, if applies { kchosen(s) & !x.anc & !desc } else { 0u8 },
        applies && is_write)
}

/// The end access masks of the two runs agree.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cend_masks(a: AbsState, dc: XDrv, dk: XDrv, t: nat, i: int)
    requires
        cend_pre(a, dc, dk, t, i),
    ensures
        cmasks(dc, dk, cend_masks(dc.s, i).0, cend_masks(dc.s, i).1, cend_masks(dk.s, i).0,
            cend_masks(dk.s, i).1),
        cend_masks(dc.s, i).2 == cend_masks(dk.s, i).2,
{
    hide(crel_slot);
    hide(ksim);
    hide(cmasks);
    hide(kholders);
    hide(kchosen);
    let x = kslot(dc.s, i);
    let y = kslot(dk.s, i);
    reveal(crel_slot);
    reveal(ksim);
    assert(crel_slot(dc, dk, i));
    let applies = x.protected && x.initialized && x.valid;
    assert((y.protected && y.initialized && y.valid) == applies);
    if applies {
        lemma_cmasks_end(a, dc, dk, t, i);
    } else {
        reveal(cmasks);
        assert forall|j: int| 0 <= j < 2 implies 0u8 & #[trigger] kbit(j) == 0u8 by {
            lemma_kbit_nonzero(0u8, j);
        }
    }
}

/// The two runs' ends of a live own reference of slot `i`: the same verdict.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_crel_kend_own_code(a: AbsState, dc: XDrv, dk: XDrv, t: nat, i: int)
    requires
        cend_pre(a, dc, dk, t, i),
        kend(dk.s, dk.tags[t as int]).0 == WATCHED_OK,
    ensures
        kend(dc.s, dc.tags[t as int]).0 == WATCHED_OK,
        kapply(dc.s, cend_masks(dc.s, i).0, cend_masks(dc.s, i).1, cend_masks(dc.s, i).2).0
            == WATCHED_OK,
        kapply(dk.s, cend_masks(dk.s, i).0, cend_masks(dk.s, i).1, cend_masks(dk.s, i).2).0
            == WATCHED_OK,
{
    hide(kend);
    hide(kapply);
    hide(kunprotect);
    hide(crel_slot);
    hide(cmasks);
    hide(cend_masks);
    hide(crel);
    let c = dc.tags[t as int];
    reveal(crel);
    assert(dk.tags[t as int] == c);
    lemma_kend_plan_same(a, dc, dk, t, i);
    lemma_kend_own_form(dc.s, c, i);
    lemma_kend_own_form(dk.s, c, i);
    reveal(cend_masks);
    lemma_cend_masks(a, dc, dk, t, i);
    reveal(crel_slot);
    lemma_cell3_of(a, dc, dk);
    lemma_capply_code(dc, dk, cend_masks(dc.s, i).0, cend_masks(dc.s, i).1, cend_masks(dk.s, i).0,
        cend_masks(dk.s, i).1, cend_masks(dc.s, i).2);
}

/// What `cend_pre` gives the end's slot lemmas.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_cend_pre_get(a: AbsState, dc: XDrv, dk: XDrv, t: nat, i: int)
    requires
        cend_pre(a, dc, dk, t, i),
    ensures
        dk.tags[t as int] == dc.tags[t as int],
        crel_slot(dc, dk, 0) && crel_slot(dc, dk, 1),
        kraw2(kslot(dc.s, 0)) && kraw2(kslot(dc.s, 1)),
        !dc.s.lost && dc.s.tree_count == 0 && !dk.s.lost && dk.s.tree_count == 0,
        kend_plan(dk.s, dk.tags[t as int]).ends == kbit(i),
        kend_plan(dc.s, dc.tags[t as int]).ends == kbit(i),
        clive(dk, dc.hold[i]),
        kslot(dc.s, i).chosen,
        0 <= i < 2,
        dc.s.cell & 3u8 == 0u8 && dk.s.cell & 3u8 == 0u8,
{
    hide(crel_slot);
    lemma_kend_plan_same(a, dc, dk, t, i);
    lemma_cell3_of(a, dc, dk);
}

/// `kapply` keeps which slots are filled.
pub proof fn lemma_kapply_chosen(s: KState, l: u8, f: u8, wr: bool, j: int)
    requires
        0 <= j < 6,
    ensures
        kslot(kapply(s, l, f, wr).1, j).chosen == kslot(s, j).chosen,
{
    hide(kapply);
    lemma_kapply_j(s, l, f, wr, j);
}

/// The end of an own reference of slot `i`, on slot `j`: the access, then the unprotect.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_kend_own_j(s: KState, c: u8, i: int, j: int)
    requires
        !s.lost,
        s.tree_count == 0,
        0 <= i < 2,
        0 <= j < 6,
        kend_plan(s, c).ends == kbit(i),
    ensures
        kslot(kend(s, c).1, j) == unprotect_fn(kslot(kapply(s, cend_masks(s, i).0, cend_masks(
            s, i).1, cend_masks(s, i).2).1, j), kbit(i) & kbit(j) != 0u8),
        kend(s, c).0 == kapply(s, cend_masks(s, i).0, cend_masks(s, i).1, cend_masks(s, i).2).0,
{
    hide(kend);
    hide(kapply);
    hide(kunprotect);
    hide(unprotect_fn);
    lemma_kend_own_form(s, c, i);
    let m = cend_masks(s, i);
    lemma_kunprotect_j(kapply(s, m.0, m.1, m.2).1, kbit(i), j);
}

/// The two runs' ends of a live own reference of slot `i`: slot `j` stays related.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_crel_kend_own_slot(a: AbsState, dc: XDrv, dk: XDrv, t: nat, i: int, j: int)
    requires
        cend_pre(a, dc, dk, t, i),
        0 <= j < 2,
        kend(dk.s, dk.tags[t as int]).0 == WATCHED_OK,
    ensures
        crel_v(kslot(kend(dc.s, dc.tags[t as int]).1, j), kslot(kend(dk.s, dk.tags[t as int]).1,
            j), clive(dk, dc.hold[j]), dc.hold[j], dk.hold[j]),
{
    hide(kend);
    hide(kapply);
    hide(kunprotect);
    hide(unprotect_fn);
    hide(crel_v);
    hide(crel_slot);
    hide(cmasks);
    hide(cend_masks);
    hide(cend_pre);
    hide(kslot);
    let c = dc.tags[t as int];
    lemma_cend_pre_get(a, dc, dk, t, i);
    lemma_crel_kend_own_code(a, dc, dk, t, i);
    lemma_cend_masks(a, dc, dk, t, i);
    let mc = cend_masks(dc.s, i);
    let mk = cend_masks(dk.s, i);
    lemma_kend_own_j(dc.s, c, i, j);
    lemma_kend_own_j(dk.s, c, i, j);
    assert(mc.2 == mk.2);
    assert(kraw2(kslot(dc.s, j))) by {
        assert(j == 0 || j == 1);
    }
    assert(crel_slot(dc, dk, j)) by {
        assert(j == 0 || j == 1);
    }
    lemma_cell3(dc.s.cell);
    lemma_cell3(dk.s.cell);
    lemma_capply_slot(dc, dk, mc.0, mc.1, mk.0, mk.1, mc.2, j);
    let rc = kapply(dc.s, mc.0, mc.1, mc.2);
    let rk = kapply(dk.s, mk.0, mk.1, mk.2);
    let end = kbit(i) & kbit(j) != 0u8;
    if end {
        assert(i == j) by {
            assert(kbit(0) == 1u8 && kbit(1) == 2u8) by {
                reveal(kslot);
            }
            assert(1u8 & 2u8 == 0u8 && 2u8 & 1u8 == 0u8) by (bit_vector);
        }
        lemma_kapply_chosen(dc.s, mc.0, mc.1, mc.2, i);
    }
    lemma_crel_v_unprotect(kslot(rc.1, j), kslot(rk.1, j), end, clive(dk, dc.hold[j]),
        dc.hold[j], dk.hold[j]);
}

// ---------------------------------------------------------------------------------------------
// The relation after an event
// ---------------------------------------------------------------------------------------------

/// What `crel` needs of the code's states `sc`, `sk` after an event that changes only them.
pub open spec fn crel_res(dc: XDrv, dk: XDrv, sc: KState, sk: KState) -> bool {
    &&& crel_slot(XDrv { s: sc, ..dc }, XDrv { s: sk, ..dk }, 0)
    &&& crel_slot(XDrv { s: sc, ..dc }, XDrv { s: sk, ..dk }, 1)
    &&& forall|j: int| 2 <= j < 6 ==> !(#[trigger] kslot(sc, j)).chosen && !kslot(sk, j).chosen
    &&& sc.tree_count == 0 && sk.tree_count == 0 && !sc.lost && !sk.lost
    &&& sc.expose_slots == 0 && sk.expose_slots == 0
    &&& sk.exposed_values == sc.exposed_values
    &&& sk.cell & 3u8 == 0u8
}

/// The tree's step keeps every tag's ancestors (`a2`).
pub open spec fn canc_kept(a: AbsState, a2: AbsState) -> bool {
    &&& a.count <= a2.count
    &&& forall|y: nat| y < a.count ==> #[trigger] a2.nodes[y].ancestors == a.nodes[y].ancestors
}

/// `crel` after an event that changes only the code's states and the tree's permissions.
pub proof fn lemma_crel_state(a: AbsState, a2: AbsState, dc: XDrv, dk: XDrv, sc: KState,
    sk: KState)
    requires
        crel(a, dc, dk),
        canc_kept(a, a2),
        a2.count == a.count,
        crel_res(dc, dk, sc, sk),
    ensures
        crel(a2, XDrv { s: sc, ..dc }, XDrv { s: sk, ..dk }),
{
    hide(crel_slot);
    assert forall|q: nat, u: nat|
        q < a2.count && clive(dk, q) && #[trigger] a2.nodes[q].ancestors.contains(u) implies clive(
        dk, u) by {
        assert(a2.nodes[q].ancestors == a.nodes[q].ancestors);
        assert(a.nodes[q].ancestors.contains(u));
    }
}

/// A tree step that is not a retag keeps every tag's ancestors.
pub proof fn lemma_step_anc(a: AbsState, ev: TEv)
    requires
        ti(a),
        tree_step(a, ev) is Ok,
        !(ev is Retag),
    ensures
        canc_kept(a, tree_step(a, ev)->Ok_0),
        tree_step(a, ev)->Ok_0.count == a.count,
{
    hide(tree_access);
    let b = tree_step(a, ev)->Ok_0;
    match ev {
        TEv::Access(p, wr) => {
            lemma_access_tshape(a, p, wr);
        },
        TEv::Dealloc(p) => {
            assert(tree_access(a, p, true) is Ok);
            assert(b == tree_access(a, p, true)->Ok_0);
            lemma_access_tshape(a, p, true);
        },
        TEv::EndProt(t) => {
            lemma_end_tshape(a, t);
        },
        TEv::Expose(p) => {
            match p {
                TPtr::Tag(e) => {
                    if e < a.count {
                        lemma_main_sets(a, e, e);
                    }
                },
                _ => {},
            }
        },
        TEv::Retag(p, g) => {},
    }
    assert forall|y: nat| y < a.count implies #[trigger] b.nodes[y].ancestors
        == a.nodes[y].ancestors by {
        match ev {
            TEv::Access(p, wr) => {
                assert(same_shape(b.nodes[y], a.nodes[y]));
            },
            TEv::Dealloc(p) => {
                assert(same_shape(b.nodes[y], a.nodes[y]));
            },
            TEv::EndProt(t) => {
                assert(same_shape(b.nodes[y], a.nodes[y]));
            },
            _ => {},
        }
    }
}

// ---------------------------------------------------------------------------------------------
// The other protector ends
// ---------------------------------------------------------------------------------------------

/// `kend` keeps the flags `crel` reads.
pub proof fn lemma_kend_flags(s: KState, c: u8)
    requires
        !s.lost,
    ensures
        kend(s, c).1.lost == s.lost && kend(s, c).1.tree_count == s.tree_count,
        kend(s, c).1.expose_slots == s.expose_slots && kend(s, c).1.exposed_values
            == s.exposed_values,
        kend(s, c).1.cell == s.cell,
{
    hide(kend);
    hide(kapply);
    hide(kunprotect);
    hide(kend_skip);
    hide(kend_acc);
    lemma_kend_parts(s, c);
    let s1 = kend_skip(s, c);
    let a = kend_acc(s, s1, c);
    lemma_kend_skip_flags(s, c);
    lemma_kapply_flags(s1, a.local, a.foreign, a.go && a.is_write);
    reveal(kunprotect);
}

/// `kend` keeps which slots are filled.
pub proof fn lemma_kend_chosen(s: KState, c: u8, j: int)
    requires
        !s.lost,
        0 <= j < 6,
    ensures
        kslot(kend(s, c).1, j).chosen == kslot(s, j).chosen,
{
    hide(kend);
    hide(kapply);
    hide(kunprotect);
    hide(kend_skip);
    hide(kend_acc);
    hide(unprotect_fn);
    lemma_kend_parts(s, c);
    let p = kend_plan(s, c);
    let s1 = kend_skip(s, c);
    let a = kend_acc(s, s1, c);
    let r = kapply(s1, a.local, a.foreign, a.go && a.is_write);
    lemma_kunprotect_j(r.1, p.ends, j);
    lemma_kapply_chosen(s1, a.local, a.foreign, a.go && a.is_write, j);
    lemma_kend_skip_j(s, c, j);
    reveal(unprotect_fn);
}

/// The end of a tag that is not a slot's own reference: no access, only bookkeeping.
pub proof fn lemma_kend_noown_book(s: KState, c: u8, j: int)
    requires
        !s.lost,
        !(kbelow(c) != 0 && kend_plan(s, c).kind == 1),
        0 <= j < 6,
    ensures
        kend(s, c).0 == WATCHED_OK,
        kslot(kend(s, c).1, j) == (WatchedSlot {
            maybe_disabled: kslot(kend(s, c).1, j).maybe_disabled,
            exposed: kslot(kend(s, c).1, j).exposed,
            since_write: kslot(kend(s, c).1, j).since_write,
            after_write: kslot(kend(s, c).1, j).after_write,
            ..kslot(s, j)
        }),
{
    hide(kend);
    lemma_kend_noown_ok(s, c);
}

/// The end of a tag the contract run does not know, held by slot `i` in the unrolled run: that
/// slot is unprotected or not initialized, so the end does no access; it unprotects the slot.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_csim_end_dead_own(a: AbsState, dc: XDrv, dk: XDrv, t: nat, j: int)
    requires
        cctx(a, dc),
        crel(a, dc, dk),
        t < a.count,
        !clive(dk, t),
        0x40u8 <= dc.tags[t as int] < 0x80u8,
        0 <= j < 2,
    ensures
        kend(dc.s, dc.tags[t as int]).0 == WATCHED_OK,
        crel_v(kslot(kend(dc.s, dc.tags[t as int]).1, j), kslot(dk.s, j), clive(dk, dc.hold[j]),
            dc.hold[j], dk.hold[j]),
{
    hide(kend);
    hide(kapply);
    hide(kunprotect);
    hide(unprotect_fn);
    hide(crel_v);
    hide(cend_masks);
    let c = dc.tags[t as int];
    let i = lemma_kend_own(a, dc, t);
    assert(i < 2) by {
        if i >= 2 {
            assert(!kslot(dc.s, i).chosen);
        }
    }
    assert(crel_slot(dc, dk, i));
    assert(crel_slot(dc, dk, j));
    let x = kslot(dc.s, i);
    reveal(crel_v);
    assert(!x.protected || !x.initialized);
    lemma_kend_plan_own(dc.s, c, i);
    lemma_kend_own_j(dc.s, c, i, j);
    reveal(cend_masks);
    assert(cend_masks(dc.s, i) == (0u8, 0u8, false));
    lemma_kapply_zero(dc.s);
    reveal(unprotect_fn);
    assert(kbit(0) == 1u8 && kbit(1) == 2u8);
    assert(1u8 & 1u8 != 0u8 && 1u8 & 2u8 == 0u8 && 2u8 & 1u8 == 0u8 && 2u8 & 2u8 != 0u8)
        by (bit_vector);
}

/// The end in the two runs of tag `t` (or of no tag, `t` too large).
pub open spec fn cend_r(d: XDrv, t: nat) -> (u8, KState) {
    if t < d.tags.len() {
        kend(d.s, d.tags[t as int])
    } else {
        (WATCHED_OK, d.s)
    }
}

/// Every tag of the unrolled run has a code the code knows (no pointer created from an integer).
#[verifier::spinoff_prover]
pub proof fn lemma_ccode_known(a: AbsState, dc: XDrv, t: nat)
    requires
        cctx(a, dc),
        t < a.count,
    ensures
        dc.tags[t as int] <= 0xCDu8,
        t < dc.tags.len(),
{
    lemma_xstr_get(a, dc);
    assert(xtag_ok(a, dc, t));
    lemma_main_sets(a, t, t);
    assert(a.nodes[eff(a, t)].main);
}

/// What `crel` says of tag `q` and of the slots.
pub proof fn lemma_crel_get(a: AbsState, dc: XDrv, dk: XDrv, q: nat)
    requires
        crel(a, dc, dk),
    ensures
        dk.tags.len() == dc.tags.len(),
        q < dk.tags.len() ==> dk.tags[q as int] == dc.tags[q as int] || dk.tags[q as int]
            == WATCHED_UNKNOWN_TAG,
        crel_slot(dc, dk, 0) && crel_slot(dc, dk, 1),
        !dc.s.lost && !dk.s.lost && dc.s.tree_count == 0 && dk.s.tree_count == 0,
        forall|j: int| 2 <= j < 6 ==> !(#[trigger] kslot(dc.s, j)).chosen && !kslot(dk.s, j).chosen,
        dc.s.expose_slots == 0 && dk.s.expose_slots == 0,
        dk.s.exposed_values == dc.s.exposed_values,
        dk.s.cell & 3u8 == 0u8,
{
    hide(crel_slot);
}

/// What `cctx` says of the sizes and the slots.
pub proof fn lemma_cctx_get(a: AbsState, dc: XDrv)
    requires
        cctx(a, dc),
    ensures
        dc.tags.len() == a.count,
        dc.hold.len() == 6,
        kall_raw2(dc.s),
        ti(a),
        all_main(a),
        xrel(a, dc),
        forall|j: int| 0 <= j < 6 && #[trigger] kslot(dc.s, j).chosen ==> dc.hold[j] < a.count,
{
    lemma_xstr_get(a, dc);
    assert forall|j: int| 0 <= j < 6 && #[trigger] kslot(dc.s, j).chosen implies dc.hold[j]
        < a.count by {
        assert(xslot_ok(a, dc, j));
    }
}

/// A known code outside `0x40..0x80` is no slot's own reference.
pub proof fn lemma_noown_plan(s: KState, c: u8)
    requires
        c <= 0xCDu8,
        !(0x40u8 <= c < 0x80u8),
    ensures
        !(kbelow(c) != 0 && kend_plan(s, c).kind == 1),
{
    assert((c < 0x40u8 || c >= 0x80u8) && c <= 0xCDu8 ==> c >> 6u8 != 1u8) by (bit_vector);
}

/// The end of a tag that is not a slot's own reference, on slot `j`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_csim_end_noown(a: AbsState, dc: XDrv, dk: XDrv, t: nat, j: int)
    requires
        cctx(a, dc),
        crel(a, dc, dk),
        t < a.count,
        !(0x40u8 <= dc.tags[t as int] < 0x80u8),
        0 <= j < 2,
        cend_r(dk, t).0 == WATCHED_OK,
    ensures
        cend_r(dc, t).0 == WATCHED_OK,
        crel_v(kslot(cend_r(dc, t).1, j), kslot(cend_r(dk, t).1, j), clive(dk, dc.hold[j]),
            dc.hold[j], dk.hold[j]),
{
    hide(kend);
    hide(crel_v);
    hide(cctx);
    hide(crel);
    hide(kend_plan);
    hide(crel_slot);
    hide(kslot);
    let c = dc.tags[t as int];
    lemma_ccode_known(a, dc, t);
    lemma_crel_get(a, dc, dk, t);
    lemma_noown_plan(dc.s, c);
    lemma_kend_noown_book(dc.s, c, j);
    assert(crel_slot(dc, dk, j)) by {
        assert(j == 0 || j == 1);
    }
    reveal(crel_slot);
    let x = kslot(dc.s, j);
    let y = kslot(dk.s, j);
    let x2 = kslot(kend(dc.s, c).1, j);
    if clive(dk, t) {
        assert(dk.tags[t as int] == c);
        lemma_noown_plan(dk.s, c);
        lemma_kend_noown_book(dk.s, c, j);
        lemma_crel_v_book(x, y, x2, kslot(kend(dk.s, c).1, j), clive(dk, dc.hold[j]), dc.hold[j],
            dk.hold[j]);
    } else {
        assert(dk.tags[t as int] == WATCHED_UNKNOWN_TAG);
        lemma_kend_unknown_tag(dk.s);
        lemma_crel_v_book(x, y, x2, y, clive(dk, dc.hold[j]), dc.hold[j], dk.hold[j]);
    }
}

/// The protector end of `t` in the two runs: the contract run's `OK` gives the unrolled run's,
/// and the states stay related.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_csim_end(a: AbsState, dc: XDrv, dk: XDrv, t: nat)
    requires
        cctx(a, dc),
        crel(a, dc, dk),
        cend_r(dk, t).0 == WATCHED_OK,
    ensures
        cend_r(dc, t).0 == WATCHED_OK,
        crel_res(dc, dk, cend_r(dc, t).1, cend_r(dk, t).1),
{
    hide(kend);
    hide(crel_v);
    hide(cctx);
    hide(crel);
    hide(crel_slot);
    hide(cend_pre);
    lemma_crel_get(a, dc, dk, t);
    lemma_cctx_get(a, dc);
    if t < dc.tags.len() {
        let c = dc.tags[t as int];
        let ck = dk.tags[t as int];
        lemma_kend_flags(dc.s, c);
        lemma_kend_flags(dk.s, ck);
        lemma_kend_rest(dk.s, ck);
        assert forall|j: int| 2 <= j < 6 implies !(#[trigger] kslot(cend_r(dc, t).1, j)).chosen
            && !kslot(cend_r(dk, t).1, j).chosen by {
            lemma_kend_chosen(dc.s, c, j);
            lemma_kend_chosen(dk.s, ck, j);
        }
        if 0x40u8 <= c < 0x80u8 {
            if clive(dk, t) {
                let i = lemma_kend_own(a, dc, t);
                assert(i < 2) by {
                    if i >= 2 {
                        assert(!kslot(dc.s, i).chosen);
                    }
                }
                reveal(cend_pre);
                assert(cend_pre(a, dc, dk, t, i));
                lemma_crel_kend_own_code(a, dc, dk, t, i);
                lemma_crel_kend_own_slot(a, dc, dk, t, i, 0);
                lemma_crel_kend_own_slot(a, dc, dk, t, i, 1);
            } else {
                assert(ck == WATCHED_UNKNOWN_TAG);
                lemma_kend_unknown_tag(dk.s);
                lemma_csim_end_dead_own(a, dc, dk, t, 0);
                lemma_csim_end_dead_own(a, dc, dk, t, 1);
            }
        } else {
            lemma_csim_end_noown(a, dc, dk, t, 0);
            lemma_csim_end_noown(a, dc, dk, t, 1);
        }
        let sc = cend_r(dc, t).1;
        let sk = cend_r(dk, t).1;
        assert(crel_v(kslot(sc, 0), kslot(sk, 0), clive(dk, dc.hold[0]), dc.hold[0], dk.hold[0]));
        assert(crel_v(kslot(sc, 1), kslot(sk, 1), clive(dk, dc.hold[1]), dc.hold[1], dk.hold[1]));
        reveal(crel_slot);
        assert(crel_slot(XDrv { s: sc, ..dc }, XDrv { s: sk, ..dk }, 0));
        assert(crel_slot(XDrv { s: sc, ..dc }, XDrv { s: sk, ..dk }, 1));
        assert(sc.tree_count == 0 && sk.tree_count == 0 && !sc.lost && !sk.lost);
        assert(sc.expose_slots == 0 && sk.expose_slots == 0);
        assert(sk.exposed_values == sc.exposed_values);
        assert(crel_res(dc, dk, sc, sk));
    } else {
        assert(cend_r(dc, t) == (WATCHED_OK, dc.s));
        assert(cend_r(dk, t) == (WATCHED_OK, dk.s));
        assert(XDrv { s: dc.s, ..dc } == dc);
        assert(XDrv { s: dk.s, ..dk } == dk);
        reveal(crel_slot);
        assert(crel_res(dc, dk, dc.s, dk.s));
    }
}

// ---------------------------------------------------------------------------------------------
// Accesses, deallocations and exposures
// ---------------------------------------------------------------------------------------------

/// `kaccess` through a known code keeps which slots are filled and the flags `crel` reads.
pub proof fn lemma_kaccess_known_keep(s: KState, c: u8, wr: bool, j: int)
    requires
        !s.lost,
        s.tree_count == 0,
        c <= 0xCDu8,
        0 <= j < 6,
    ensures
        kslot(kaccess(s, c, wr, true).1, j).chosen == kslot(s, j).chosen,
        kaccess(s, c, wr, true).1.lost == s.lost,
        kaccess(s, c, wr, true).1.tree_count == s.tree_count,
        kaccess(s, c, wr, true).1.expose_slots == s.expose_slots,
        kaccess(s, c, wr, true).1.exposed_values == s.exposed_values,
        kaccess(s, c, wr, true).1.cell == s.cell,
{
    hide(kaccess);
    hide(kapply);
    hide(kwrote);
    hide(kwrote_slot);
    lemma_kaccess_known_form(s, c, wr);
    let l = kbelow(c);
    let f = !kbelow(c) & 63u8;
    let r = kapply(s, l, f, wr);
    lemma_kapply_chosen(s, l, f, wr, j);
    lemma_kapply_flags(s, l, f, wr);
    lemma_kwrote_j(r.1, r.0 == WATCHED_OK && wr, j);
    lemma_kwrote_flags(r.1, r.0 == WATCHED_OK && wr);
    reveal(kwrote_slot);
}

/// A free `W` stays unprotected through an access.
pub proof fn lemma_kaccess_w_free(s: KState, c: u8, wr: bool)
    requires
        !s.lost,
        s.tree_count == 0,
        c <= 0xCDu8,
        !s.w.chosen,
        kraw2(s.w),
    ensures
        !kaccess(s, c, wr, true).1.w.protected,
{
    hide(kaccess);
    hide(kapply);
    hide(kwrote);
    hide(step_fn);
    lemma_kaccess_known_form(s, c, wr);
    let l = kbelow(c);
    let f = !kbelow(c) & 63u8;
    let r = kapply(s, l, f, wr);
    lemma_kapply_j(s, l, f, wr, 0);
    lemma_slot_none(s.w, wr);
    lemma_kwrote_j(r.1, r.0 == WATCHED_OK && wr, 0);
}

/// The code of the contract run's pointer: the unrolled run's, or the unknown tag.
pub open spec fn cptr_ok(dk: XDrv, p: TPtr, ck: u8) -> bool {
    &&& !(p is Int)
    &&& ck == xtag(dk, p) || ck == WATCHED_UNKNOWN_TAG
}

/// An access in the two runs, where the contract run's pointer has code `ck`: the contract
/// run's `OK` gives the unrolled run's, and the states stay related.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_csim_access(a: AbsState, dc: XDrv, dk: XDrv, p: TPtr, wr: bool, ck: u8)
    requires
        cctx(a, dc),
        crel(a, dc, dk),
        cptr_ok(dk, p, ck),
        kaccess(dk.s, ck, wr, true).0 == WATCHED_OK,
    ensures
        kaccess(dc.s, xtag(dc, p), wr, true).0 == WATCHED_OK,
        ck == xtag(dc, p),
        ck <= 0xCDu8,
        p is Tag && p->Tag_0 < a.count && clive(dk, p->Tag_0),
        crel_res(dc, dk, kaccess(dc.s, xtag(dc, p), wr, true).1, kaccess(dk.s, ck, wr, true).1),
{
    hide(kaccess);
    hide(cctx);
    hide(crel);
    hide(crel_slot);
    hide(cmasks);
    lemma_crel_get(a, dc, dk, 0);
    lemma_cctx_get(a, dc);
    lemma_kaccess_kshape(dk.s, ck, wr, true);
    if ck == WATCHED_UNKNOWN_TAG {
        lemma_kaccess_unknown_tag(dk.s, wr);
    } else {
        assert(p is Tag);
        let q = p->Tag_0;
        assert(q < dk.tags.len());
        lemma_crel_get(a, dc, dk, q);
        assert(clive(dk, q));
        let c = dc.tags[q as int];
        assert(ck == c);
        lemma_ccode_known(a, dc, q);
        lemma_cmasks_access(a, dc, dk, q);
        lemma_cell3_of(a, dc, dk);
        assert(cacc_pre(dc, dk, c, wr)) by {
            reveal(crel_slot);
        }
        lemma_crel_kaccess(dc, dk, c, wr);
        let sc = kaccess(dc.s, c, wr, true).1;
        let sk = kaccess(dk.s, c, wr, true).1;
        assert forall|j: int| 2 <= j < 6 implies !(#[trigger] kslot(sc, j)).chosen && !kslot(sk,
            j).chosen by {
            lemma_kaccess_known_keep(dc.s, c, wr, j);
            lemma_kaccess_known_keep(dk.s, c, wr, j);
        }
        lemma_kaccess_known_keep(dc.s, c, wr, 0);
        lemma_kaccess_known_keep(dk.s, c, wr, 0);
        assert(crel_res(dc, dk, sc, sk));
    }
}

/// A deallocation in the two runs.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_csim_dealloc(a: AbsState, dc: XDrv, dk: XDrv, p: TPtr, ck: u8)
    requires
        cctx(a, dc),
        crel(a, dc, dk),
        cptr_ok(dk, p, ck),
        kdealloc(dk.s, ck, true).0 == WATCHED_OK,
    ensures
        kdealloc(dc.s, xtag(dc, p), true).0 == WATCHED_OK,
        crel_res(dc, dk, kdealloc(dc.s, xtag(dc, p), true).1, kdealloc(dk.s, ck, true).1),
{
    hide(kaccess);
    hide(cctx);
    hide(crel);
    hide(crel_slot);
    hide(crel_res);
    hide(ksim);
    let rk = kaccess(dk.s, ck, true, true);
    assert(rk.0 == WATCHED_OK);
    lemma_csim_access(a, dc, dk, p, true, ck);
    let c = xtag(dc, p);
    let rc = kaccess(dc.s, c, true, true);
    reveal(crel_res);
    reveal(crel_slot);
    let x = rc.1.w;
    let y = rk.1.w;
    assert(crel_v(kslot(rc.1, 0), kslot(rk.1, 0), clive(dk, dc.hold[0]), dc.hold[0], dk.hold[0]));
    assert(!(y.protected && y.strong && y.initialized));
    if x.chosen {
        if clive(dk, dc.hold[0]) {
            reveal(ksim);
        }
    } else {
        lemma_crel_get(a, dc, dk, 0);
        lemma_cctx_get(a, dc);
        assert(!kslot(dc.s, 0).chosen) by {
            lemma_kaccess_known_keep(dc.s, c, true, 0);
        }
        lemma_kaccess_w_free(dc.s, c, true);
    }
    assert(!(x.protected && x.strong && x.initialized));
}

/// `x2` is `x` up to the bookkeeping fields (`exposed`, `maybe_disabled`, `since_write`,
/// `after_write`).
pub open spec fn kbook(x: WatchedSlot, x2: WatchedSlot) -> bool {
    &&& x2.chosen == x.chosen && x2.anc == x.anc && x2.tree == x.tree && x2.valid == x.valid
    &&& x2.interior == x.interior && x2.protected == x.protected && x2.strong == x.strong
    &&& x2.initialized == x.initialized && x2.frozen == x.frozen && x2.conflicted == x.conflicted
    &&& x2.active == x.active
}

/// Bookkeeping keeps the relation of a slot.
pub proof fn lemma_crel_v_kbook(x: WatchedSlot, y: WatchedSlot, x2: WatchedSlot, y2: WatchedSlot,
    live: bool, hc: nat, hk: nat)
    requires
        crel_v(x, y, live, hc, hk),
        kbook(x, x2),
        kbook(y, y2),
    ensures
        crel_v(x2, y2, live, hc, hk),
{
}

pub proof fn lemma_kbook_exposed(x: WatchedSlot, v: bool)
    ensures
        kbook(x, WatchedSlot { exposed: v, ..x }),
{
}

pub proof fn lemma_kbook_refl(x: WatchedSlot)
    ensures
        kbook(x, x),
{
}

/// `kexpose` changes only the slots' `exposed` and the exposure flags.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_kexpose_book(s: KState, tag: u8)
    ensures
        kbook(s.w, kexpose(s, tag, true).1.w),
        kbook(s.t, kexpose(s, tag, true).1.t),
{
    hide(kbook);
    hide(kexpose);
    let s2 = kexpose(s, tag, true).1;
    if tag >= 0x40u8 && tag < 0x80u8 {
        lemma_kexpose_own_slots(s, tag, true);
        let b = tag & 63u8;
        lemma_kbook_exposed(s.w, s.w.exposed || (s.w.chosen && s.w.anc == b));
        lemma_kbook_exposed(s.t, s.t.exposed || (s.t.chosen && s.t.anc == b));
    } else {
        lemma_kexpose_other_slots(s, tag, true);
        assert(s2.w == s.w && s2.t == s.t);
        lemma_kbook_refl(s.w);
        lemma_kbook_refl(s.t);
    }
}

/// `kexpose` keeps the exposure slots free and the flags `crel` reads.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_kexpose_keep(s: KState, tag: u8)
    ensures
        ({
            let s2 = kexpose(s, tag, true).1;
            &&& s2.e1.chosen == s.e1.chosen && s2.e2.chosen == s.e2.chosen
            &&& s2.e3.chosen == s.e3.chosen && s2.e4.chosen == s.e4.chosen
            &&& s2.lost == s.lost && s2.tree_count == s.tree_count
            &&& s2.expose_slots == s.expose_slots && s2.exposed_values == s.exposed_values
            &&& s2.cell == s.cell
        }),
{
}

/// An exposure in the two runs, with any codes: the states stay related.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_csim_expose(a: AbsState, dc: XDrv, dk: XDrv, c: u8, ck: u8)
    requires
        crel(a, dc, dk),
    ensures
        crel_res(dc, dk, kexpose(dc.s, c, true).1, kexpose(dk.s, ck, true).1),
{
    hide(kexpose);
    hide(crel);
    hide(crel_v);
    hide(crel_slot);
    hide(kslot_of);
    hide(m6);
    lemma_crel_get(a, dc, dk, 0);
    let sc = kexpose(dc.s, c, true).1;
    let sk = kexpose(dk.s, ck, true).1;
    lemma_kexpose_book(dc.s, c);
    lemma_kexpose_book(dk.s, ck);
    lemma_kexpose_keep(dc.s, c);
    lemma_kexpose_keep(dk.s, ck);
    lemma_kexpose_kplace(dk.s, ck);
    assert(kslot(sc, 0) == sc.w && kslot(sc, 1) == sc.t && kslot(dc.s, 0) == dc.s.w && kslot(dc.s,
        1) == dc.s.t);
    assert(kslot(sk, 0) == sk.w && kslot(sk, 1) == sk.t && kslot(dk.s, 0) == dk.s.w && kslot(dk.s,
        1) == dk.s.t);
    reveal(crel_slot);
    lemma_crel_v_kbook(dc.s.w, dk.s.w, sc.w, sk.w, clive(dk, dc.hold[0]), dc.hold[0], dk.hold[0]);
    lemma_crel_v_kbook(dc.s.t, dk.s.t, sc.t, sk.t, clive(dk, dc.hold[1]), dc.hold[1], dk.hold[1]);
    assert forall|j: int| 2 <= j < 6 implies !(#[trigger] kslot(sc, j)).chosen && !kslot(sk,
        j).chosen by {
        assert(kslot(dc.s, j).chosen == false);
        assert(kslot(dk.s, j).chosen == false);
    }
    assert(crel_res(dc, dk, sc, sk));
}

// ---------------------------------------------------------------------------------------------
// Retags
// ---------------------------------------------------------------------------------------------

pub open spec fn cnb_plan(s1: KState, ck: u8, g: Retag, chn: u8) -> KNbPlan {
    knb_plan(s1, ck, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected, chn, true)
}

pub open spec fn cnb_state(s1: KState, ck: u8, g: Retag, chn: u8) -> KState {
    knb_state(s1, ck, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected, g.is_strong,
        chn, true)
}

pub open spec fn cnb_tag(s1: KState, ck: u8, g: Retag, chn: u8) -> u8 {
    knb_tag(s1, ck, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected, chn, true)
}

/// A retag from the state `s1` after its read, with parent code `ck` (`xnew`, with the code
/// given).
pub open spec fn cnew(chn: u8, d: XDrv, ck: u8, p: TPtr, g: Retag, s1: KState) -> XDrv {
    let pl = cnb_plan(s1, ck, g, chn);
    let n = d.tags.len() as nat;
    XDrv {
        s: cnb_state(s1, ck, g, chn),
        tags: if xadds(d, p, g) {
            d.tags.push(cnb_tag(s1, ck, g, chn))
        } else {
            d.tags
        },
        hold: Seq::new(6, |j: int| if kpick(pl, j) { n } else { d.hold[j] }),
        roots: if pl.grow {
            d.roots.update((s1.tree_count + 1) as int, n)
        } else {
            d.roots
        },
    }
}

/// The choice of the contract run at a retag: the unrolled run's if it fills a slot, else one
/// that fills none.
pub open spec fn cchoice(s1c: KState, c: u8, g: Retag, chc: u8) -> u8 {
    if cnb_plan(s1c, c, g, chc).picked != 0u8 {
        chc
    } else {
        6u8
    }
}

/// The parts of `cnew`.
pub proof fn lemma_cnew_parts(chn: u8, d: XDrv, ck: u8, p: TPtr, g: Retag, s1: KState)
    ensures
        ({
            let d2 = cnew(chn, d, ck, p, g, s1);
            let pl = cnb_plan(s1, ck, g, chn);
            &&& d2.s == cnb_state(s1, ck, g, chn)
            &&& d2.tags == (if xadds(d, p, g) {
                d.tags.push(cnb_tag(s1, ck, g, chn))
            } else {
                d.tags
            })
            &&& d2.hold.len() == 6
            &&& forall|j: int| 0 <= j < 6 ==> #[trigger] d2.hold[j] == (if kpick(pl, j) {
                d.tags.len() as nat
            } else {
                d.hold[j]
            })
        }),
{
}

/// `kbook` for a slot a retag does not fill.
pub proof fn lemma_kbook_fill_none(x: WatchedSlot, anc: u8, tree: u8, covers: bool,
    interior: bool, is_shared: bool, is_protected: bool, is_strong: bool, aw: bool)
    ensures
        kbook(x, fill_fn(x, false, anc, tree, covers, interior, is_shared, is_protected, is_strong,
            aw)),
{
    reveal(fill_fn);
}

/// A filled slot: filled, and initialized only if the retag reads.
pub proof fn lemma_fill_pick(x: WatchedSlot, anc: u8, tree: u8, covers: bool, interior: bool,
    is_shared: bool, is_protected: bool, is_strong: bool, aw: bool)
    ensures
        fill_fn(x, true, anc, tree, covers, interior, is_shared, is_protected, is_strong,
            aw).chosen,
        fill_fn(x, true, anc, tree, covers, interior, is_shared, is_protected, is_strong,
            aw).initialized == covers,
{
    reveal(fill_fn);
}

/// The plan of a retag with a known parent code: no wildcard, nothing lost, only `W` and `T`
/// may be filled (no exposure slots), and a known new code.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_cnb_known(s1: KState, c: u8, g: Retag, chn: u8)
    requires
        c <= 0xCDu8,
        s1.tree_count == 0,
        s1.expose_slots == 0,
        !s1.lost,
    ensures
        ({
            let pl = cnb_plan(s1, c, g, chn);
            let s2 = cnb_state(s1, c, g, chn);
            &&& !pl.wild && !pl.other && !pl.unknown && !pl.tree_full && !pl.grow
            &&& pl.tree == 0u8
            &&& !pl.pick_e1 && !pl.pick_e2 && !pl.pick_e3 && !pl.pick_e4
            &&& pl.fresh
            &&& pl.fresh_ref == !pl.is_cell
            &&& pl.is_cell == new_is_cell(g)
            &&& pl.pick_w == (pl.fresh_ref && chn == 0u8 && !s1.w.chosen)
            &&& pl.pick_t == (pl.fresh_ref && chn == 1u8 && !s1.t.chosen && g.is_protected)
            &&& !s2.lost && s2.tree_count == 0 && s2.expose_slots == 0
            &&& s2.exposed_values == s1.exposed_values
            &&& cnb_tag(s1, c, g, chn) <= 0xCDu8
        }),
{
    let pl = cnb_plan(s1, c, g, chn);
    assert(pl.anc < 64u8) by {
        lemma_m6_bit6(pl.pick_w, pl.pick_t, pl.pick_e1, pl.pick_e2, pl.pick_e3, pl.pick_e4);
        let b = pl.below;
        let m = pl.picked;
        assert(b == (if c >= 0xC0u8 { 0u8 } else { c & 63u8 }));
        assert(c & 63u8 < 64u8) by (bit_vector);
        assert(b < 64u8 && m < 64u8 ==> b | m < 64u8) by (bit_vector);
    }
    let t = cnb_tag(s1, c, g, chn);
    assert(t <= 0xCDu8) by {
        let a = pl.anc;
        assert(a < 64u8 ==> 0x40u8 | a < 0x80u8) by (bit_vector);
        assert(pl.below < 64u8) by {
            assert(c & 63u8 < 64u8) by (bit_vector);
        }
        if pl.picked != 0u8 {
            assert(t == 0x40u8 | pl.anc);
        } else if pl.is_cell {
            assert(t == kcell_tag(c));
        } else if pl.below != 0u8 {
            assert(t == pl.below);
        } else {
            assert(pl.tree == 0u8);
            assert(t == (0xC0u8 + (pl.tree % 14)) as u8);
        }
    }
}

/// The plan of a retag with the unknown parent code: nothing filled, nothing changed, the
/// unknown new code.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_cnb_unknown(s1: KState, g: Retag, chn: u8)
    requires
        s1.tree_count == 0,
        !s1.lost,
    ensures
        ({
            let pl = cnb_plan(s1, WATCHED_UNKNOWN_TAG, g, chn);
            let s2 = cnb_state(s1, WATCHED_UNKNOWN_TAG, g, chn);
            &&& !pl.fresh && !pl.grow
            &&& pl.is_cell == new_is_cell(g)
            &&& !pl.pick_w && !pl.pick_t && !pl.pick_e1 && !pl.pick_e2 && !pl.pick_e3
                && !pl.pick_e4
            &&& !s2.lost && s2.tree_count == 0 && s2.expose_slots == s1.expose_slots
            &&& s2.exposed_values == s1.exposed_values
            &&& cnb_tag(s1, WATCHED_UNKNOWN_TAG, g, chn) == WATCHED_UNKNOWN_TAG
        }),
{
}

/// The two runs' plans of a retag with the same known parent code `c`, with the contract run's
/// choice `cchoice`: the same slots filled, with the same ancestors and the same new code.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_cnb_same(s1c: KState, s1k: KState, c: u8, g: Retag, chc: u8)
    requires
        c <= 0xCDu8,
        s1c.tree_count == 0 && s1k.tree_count == 0,
        s1c.expose_slots == 0 && s1k.expose_slots == 0,
        !s1c.lost && !s1k.lost,
        s1k.exposed_values == s1c.exposed_values,
        !s1c.w.chosen ==> !s1k.w.chosen,
        !s1c.t.chosen ==> !s1k.t.chosen,
    ensures
        ({
            let chk = cchoice(s1c, c, g, chc);
            let pc = cnb_plan(s1c, c, g, chc);
            let pk = cnb_plan(s1k, c, g, chk);
            &&& forall|j: int| 0 <= j < 6 ==> #[trigger] kpick(pk, j) == kpick(pc, j)
            &&& pk.anc == pc.anc && pk.tree == pc.tree && pk.interior == pc.interior
            &&& cnb_tag(s1k, c, g, chk) == cnb_tag(s1c, c, g, chc)
        }),
{
    let chk = cchoice(s1c, c, g, chc);
    let pc = cnb_plan(s1c, c, g, chc);
    let pk = cnb_plan(s1k, c, g, chk);
    lemma_cnb_known(s1c, c, g, chc);
    lemma_cnb_known(s1k, c, g, chk);
    lemma_m6_bit6(pc.pick_w, pc.pick_t, pc.pick_e1, pc.pick_e2, pc.pick_e3, pc.pick_e4);
    assert(pc.picked == m6(pc.pick_w, pc.pick_t, false, false, false, false));
    assert(m6(false, false, false, false, false, false) == 0u8) by (compute);
    assert(m6(true, false, false, false, false, false) == 1u8) by (compute);
    assert(m6(false, true, false, false, false, false) == 2u8) by (compute);
    assert(pk.pick_w == pc.pick_w && pk.pick_t == pc.pick_t);
    assert(pk.picked == pc.picked);
}

/// A slot filled alike in the two runs, or by neither.
pub proof fn lemma_crel_v_fill(x: WatchedSlot, y: WatchedSlot, pick: bool, anc: u8, tree: u8,
    covers: bool, interior: bool, is_shared: bool, is_protected: bool, is_strong: bool, awc: bool,
    awk: bool, live: bool, live2: bool, hc: nat, hk: nat, n: nat)
    requires
        crel_v(x, y, live, hc, hk),
        pick ==> live2,
        !pick && x.chosen ==> live2 == live,
    ensures
        crel_v(fill_fn(x, pick, anc, tree, covers, interior, is_shared, is_protected, is_strong,
            awc), fill_fn(y, pick, anc, tree, covers, interior, is_shared, is_protected, is_strong,
            awk), live2, if pick { n } else { hc }, if pick { n } else { hk }),
{
    hide(ksim);
    if pick {
        lemma_ksim_fill(x, y, true, anc, tree, covers, interior, is_shared, is_protected,
            is_strong, awc, awk);
        lemma_fill_pick(x, anc, tree, covers, interior, is_shared, is_protected, is_strong, awc);
        lemma_fill_pick(y, anc, tree, covers, interior, is_shared, is_protected, is_strong, awk);
    } else {
        let x2 = fill_fn(x, false, anc, tree, covers, interior, is_shared, is_protected, is_strong,
            awc);
        let y2 = fill_fn(y, false, anc, tree, covers, interior, is_shared, is_protected, is_strong,
            awk);
        lemma_kbook_fill_none(x, anc, tree, covers, interior, is_shared, is_protected, is_strong,
            awc);
        lemma_kbook_fill_none(y, anc, tree, covers, interior, is_shared, is_protected, is_strong,
            awk);
        lemma_crel_v_kbook(x, y, x2, y2, live, hc, hk);
    }
}

/// Slot `j` after a retag whose parent both runs know (code `c`).
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_cnb_slot_known(dc: XDrv, dk: XDrv, s1c: KState, s1k: KState, c: u8, p: TPtr,
    g: Retag, chc: u8, j: int)
    requires
        crel_res(dc, dk, s1c, s1k),
        dk.tags.len() == dc.tags.len(),
        kslot(s1c, j).chosen ==> dc.hold[j] < dc.tags.len(),
        c <= 0xCDu8,
        xadds(dc, p, g),
        0 <= j < 2,
    ensures
        ({
            let chk = cchoice(s1c, c, g, chc);
            let dc2 = cnew(chc, dc, c, p, g, s1c);
            let dk2 = cnew(chk, dk, c, p, g, s1k);
            crel_v(kslot(dc2.s, j), kslot(dk2.s, j), clive(dk2, dc2.hold[j]), dc2.hold[j],
                dk2.hold[j])
        }),
{
    hide(crel_v);
    hide(ksim);
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(cchoice);
    hide(cnew);
    hide(crel_res);
    hide(clive);
    let chk = cchoice(s1c, c, g, chc);
    let dc2 = cnew(chc, dc, c, p, g, s1c);
    let dk2 = cnew(chk, dk, c, p, g, s1k);
    lemma_cnew_parts(chc, dc, c, p, g, s1c);
    lemma_cnew_parts(chk, dk, c, p, g, s1k);
    let pc = cnb_plan(s1c, c, g, chc);
    let pk = cnb_plan(s1k, c, g, chk);
    let x = kslot(s1c, j);
    let y = kslot(s1k, j);
    let n = dc.tags.len() as nat;
    assert(crel_slot(XDrv { s: s1c, ..dc }, XDrv { s: s1k, ..dk }, 0)) by {
        reveal(crel_res);
    }
    assert(crel_slot(XDrv { s: s1c, ..dc }, XDrv { s: s1k, ..dk }, 1)) by {
        reveal(crel_res);
    }
    assert(s1c.tree_count == 0 && s1k.tree_count == 0 && s1c.expose_slots == 0
        && s1k.expose_slots == 0 && !s1c.lost && !s1k.lost && s1k.exposed_values
        == s1c.exposed_values) by {
        reveal(crel_res);
    }
    let live = clive(dk, dc.hold[j]);
    assert(crel_v(x, y, live, dc.hold[j], dk.hold[j])) by {
        reveal(clive);
        assert(clive(XDrv { s: s1k, ..dk }, dc.hold[j]) == live);
        assert(j == 0 || j == 1);
    }
    assert(!s1c.w.chosen ==> !s1k.w.chosen) by {
        reveal(crel_v);
    }
    assert(!s1c.t.chosen ==> !s1k.t.chosen) by {
        reveal(crel_v);
    }
    lemma_cnb_same(s1c, s1k, c, g, chc);
    lemma_cnb_known(s1c, c, g, chc);
    lemma_knb_slot_j(s1c, c, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        g.is_strong, chc, true, j);
    lemma_knb_slot_j(s1k, c, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        g.is_strong, chk, true, j);
    assert(pk.is_cell == pc.is_cell) by {
        reveal(knb_plan);
    }
    let pick = kpick(pc, j);
    assert(kpick(pk, j) == pick);
    assert(xadds(dk, p, g));
    let tk = cnb_tag(s1k, c, g, chk);
    assert(dk2.tags == dk.tags.push(tk));
    let h = dc2.hold[j];
    let live2 = clive(dk2, h);
    assert(pick ==> live2) by {
        reveal(clive);
        if pick {
            assert(h == n);
            assert(dk2.tags[n as int] == tk);
        }
    }
    assert(!pick && x.chosen ==> live2 == live) by {
        reveal(clive);
        if !pick && x.chosen {
            assert(h == dc.hold[j]);
            assert(dk2.tags[dc.hold[j] as int] == dk.tags[dc.hold[j] as int]);
        }
    }
    lemma_crel_v_fill(x, y, pick, pc.anc, pc.tree, g.covers && !pc.is_cell, pc.interior, g.is_shared && !pc.is_cell,
        g.is_protected && !pc.is_cell, g.is_strong, s1c.any_write, s1k.any_write, live, live2, dc.hold[j],
        dk.hold[j], n);
}

/// Slot `j` after a retag whose parent the contract run does not know (it reads nothing, or it
/// would have reported): a slot the unrolled run fills holds a tag the contract run does not
/// know, not initialized.
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
pub proof fn lemma_cnb_slot_unknown(dc: XDrv, dk: XDrv, s1c: KState, s1k: KState, c: u8, p: TPtr,
    g: Retag, chc: u8, chk: u8, j: int)
    requires
        crel_res(dc, dk, s1c, s1k),
        dk.tags.len() == dc.tags.len(),
        kslot(s1c, j).chosen ==> dc.hold[j] < dc.tags.len(),
        c <= 0xCDu8 || c == WATCHED_UNKNOWN_TAG,
        c != WATCHED_UNKNOWN_TAG ==> xadds(dc, p, g),
        !(g.covers && !new_is_cell(g)),
        0 <= j < 2,
    ensures
        ({
            let dc2 = cnew(chc, dc, c, p, g, s1c);
            let dk2 = cnew(chk, dk, WATCHED_UNKNOWN_TAG, p, g, s1k);
            crel_v(kslot(dc2.s, j), kslot(dk2.s, j), clive(dk2, dc2.hold[j]), dc2.hold[j],
                dk2.hold[j])
        }),
{
    hide(crel_v);
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(cnew);
    hide(crel_res);
    let u = WATCHED_UNKNOWN_TAG;
    let dc2 = cnew(chc, dc, c, p, g, s1c);
    let dk2 = cnew(chk, dk, u, p, g, s1k);
    lemma_cnew_parts(chc, dc, c, p, g, s1c);
    lemma_cnew_parts(chk, dk, u, p, g, s1k);
    let pc = cnb_plan(s1c, c, g, chc);
    let pk = cnb_plan(s1k, u, g, chk);
    let x = kslot(s1c, j);
    let y = kslot(s1k, j);
    let n = dc.tags.len() as nat;
    let live = clive(dk, dc.hold[j]);
    assert(crel_slot(XDrv { s: s1c, ..dc }, XDrv { s: s1k, ..dk }, j)) by {
        reveal(crel_res);
        assert(j == 0 || j == 1);
    }
    assert(s1c.tree_count == 0 && s1k.tree_count == 0 && s1c.expose_slots == 0
        && s1k.expose_slots == 0 && !s1c.lost && !s1k.lost) by {
        reveal(crel_res);
    }
    assert(crel_v(x, y, live, dc.hold[j], dk.hold[j]));
    lemma_cnb_unknown(s1k, g, chk);
    if c == u {
        lemma_cnb_unknown(s1c, g, chc);
    } else {
        lemma_cnb_known(s1c, c, g, chc);
    }
    lemma_knb_slot_j(s1c, c, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        g.is_strong, chc, true, j);
    lemma_knb_slot_j(s1k, u, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        g.is_strong, chk, true, j);
    lemma_knb_pick_free(s1c, c, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        chc, true, j);
    assert(!kpick(pk, j));
    let x2 = kslot(dc2.s, j);
    let y2 = kslot(dk2.s, j);
    lemma_kbook_fill_none(y, pk.anc, pk.tree, g.covers && !pk.is_cell, pk.interior, g.is_shared && !pk.is_cell, g.is_protected && !pk.is_cell,
        g.is_strong, s1k.any_write);
    assert(dk2.hold[j] == dk.hold[j]);
    if kpick(pc, j) {
        assert(c != u);
        assert(pc.fresh && !pc.is_cell);
        assert(!g.covers);
        lemma_fill_pick(x, pc.anc, pc.tree, g.covers && !pc.is_cell, pc.interior, g.is_shared && !pc.is_cell, g.is_protected && !pc.is_cell,
            g.is_strong, s1c.any_write);
        assert(dc2.hold[j] == n);
        assert(xadds(dk, p, g));
        assert(dk2.tags == dk.tags.push(u));
        assert(!clive(dk2, n));
        reveal(crel_v);
    } else {
        lemma_kbook_fill_none(x, pc.anc, pc.tree, g.covers && !pc.is_cell, pc.interior, g.is_shared && !pc.is_cell,
            g.is_protected && !pc.is_cell, g.is_strong, s1c.any_write);
        assert(dc2.hold[j] == dc.hold[j]);
        if x.chosen {
            assert(dk2.tags[dc.hold[j] as int] == dk.tags[dc.hold[j] as int]);
            assert(clive(dk2, dc.hold[j]) == live);
        }
        lemma_crel_v_kbook(x, y, x2, y2, live, dc.hold[j], dk.hold[j]);
        reveal(crel_v);
    }
}

/// The tags after a retag, and their ancestors.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_cnb_tags(a: AbsState, b: AbsState, dc: XDrv, dk: XDrv, s1c: KState,
    s1k: KState, c: u8, ck: u8, p: TPtr, g: Retag, chc: u8, chk: u8)
    requires
        crel(a, dc, dk),
        dc.tags.len() == a.count,
        ti(b),
        b.count == a.count,
        forall|y: nat| y < a.count ==> #[trigger] b.nodes[y].ancestors == a.nodes[y].ancestors,
        !(p is Int),
        ck != WATCHED_UNKNOWN_TAG ==> p is Tag && p->Tag_0 < dk.tags.len() && clive(dk,
            p->Tag_0),
        cnb_tag(s1k, ck, g, chk) == cnb_tag(s1c, c, g, chc) || cnb_tag(s1k, ck, g, chk)
            == WATCHED_UNKNOWN_TAG,
        ck == WATCHED_UNKNOWN_TAG ==> cnb_tag(s1k, ck, g, chk) == WATCHED_UNKNOWN_TAG,
    ensures
        ({
            let dc2 = cnew(chc, dc, c, p, g, s1c);
            let dk2 = cnew(chk, dk, ck, p, g, s1k);
            let a2 = tree_new_tag(b, p, g);
            &&& dk2.tags.len() == dc2.tags.len()
            &&& dc2.tags.len() == a2.count
            &&& forall|q: int|
                0 <= q < dk2.tags.len() ==> #[trigger] dk2.tags[q] == dc2.tags[q] || dk2.tags[q]
                    == WATCHED_UNKNOWN_TAG
            &&& forall|q: nat, u: nat|
                q < a2.count && clive(dk2, q) && #[trigger] a2.nodes[q].ancestors.contains(u)
                    ==> clive(dk2, u)
            &&& forall|q: int|
                0 <= q < dk.tags.len() ==> #[trigger] dk2.tags[q] == dk.tags[q] && dc2.tags[q]
                    == dc.tags[q]
        }),
{
    hide(cnew);
    hide(knb_tag);
    hide(knb_plan);
    hide(knb_state);
    hide(crel_slot);
    let dc2 = cnew(chc, dc, c, p, g, s1c);
    let dk2 = cnew(chk, dk, ck, p, g, s1k);
    let a2 = tree_new_tag(b, p, g);
    lemma_cnew_parts(chc, dc, c, p, g, s1c);
    lemma_cnew_parts(chk, dk, ck, p, g, s1k);
    lemma_new_tag_tree(b, p, g);
    let n = a.count;
    let tc = cnb_tag(s1c, c, g, chc);
    let tk = cnb_tag(s1k, ck, g, chk);
    let adds = xadds(dc, p, g);
    assert(xadds(dk, p, g) == adds);
    assert(adds == (a2.count == a.count + 1)) by {
        match p {
            TPtr::Tag(q) => {},
            TPtr::Int => {},
            TPtr::Unknown => {},
        }
    }
    assert forall|q: int| 0 <= q < dk2.tags.len() implies #[trigger] dk2.tags[q] == dc2.tags[q]
        || dk2.tags[q] == WATCHED_UNKNOWN_TAG by {
        if q < dk.tags.len() {
            assert(dk.tags[q] == dc.tags[q] || dk.tags[q] == WATCHED_UNKNOWN_TAG);
        }
    }
    assert forall|q: nat, u: nat|
        q < a2.count && clive(dk2, q) && #[trigger] a2.nodes[q].ancestors.contains(u) implies clive(
        dk2, u) by {
        if q < a.count {
            assert(a2.nodes[q] == b.nodes[q]);
            assert(a.nodes[q].ancestors.contains(u));
            assert(dk2.tags[q as int] == dk.tags[q as int]);
            assert(clive(dk, q));
            assert(clive(dk, u));
            assert(dk2.tags[u as int] == dk.tags[u as int]);
        } else {
            assert(q == n);
            assert(adds);
            assert(dk2.tags[n as int] == tk);
            assert(ck != WATCHED_UNKNOWN_TAG);
            let qp = p->Tag_0;
            assert(a2 == add_node(b, new_node(b, Some(qp), b.count, g)));
            assert(a2.nodes[n] == new_node(b, Some(qp), n, g));
            assert(a2.nodes[n].ancestors == b.nodes[qp].ancestors.insert(n));
            if u != n {
                assert(b.nodes[qp].ancestors.contains(u));
                assert(a.nodes[qp].ancestors.contains(u));
                assert(clive(dk, u));
                assert(dk2.tags[u as int] == dk.tags[u as int]);
            }
        }
    }
}

/// A retag puts no `Cell` in `W` or `T`.
pub proof fn lemma_cnb_cell3(s1: KState, c: u8, g: Retag, chn: u8)
    requires
        s1.cell & 3u8 == 0u8,
    ensures
        cnb_state(s1, c, g, chn).cell & 3u8 == 0u8,
{
    hide(knb_plan);
    let pl = cnb_plan(s1, c, g, chn);
    assert(pl.picked == m6(pl.pick_w, pl.pick_t, pl.pick_e1, pl.pick_e2, pl.pick_e3, pl.pick_e4)
        && (pl.pick_w ==> pl.fresh_ref) && (pl.pick_t ==> pl.fresh_ref) && (pl.fresh_ref
        ==> !pl.is_cell)) by {
        reveal(knb_plan);
    }
    lemma_m6_bit6(pl.pick_w, pl.pick_t, pl.pick_e1, pl.pick_e2, pl.pick_e3, pl.pick_e4);
    let pk = pl.picked;
    let cm: u8 = if pl.is_cell { 0xFFu8 } else { 0u8 };
    let c0 = s1.cell;
    assert(((pk & cm) | (!pk & c0)) & 3u8 == 0u8) by (bit_vector)
        requires
            c0 & 3u8 == 0u8,
            cm == 0xFFu8 ==> pk & 1u8 == 0u8 && pk & 2u8 == 0u8,
            cm == 0u8 || cm == 0xFFu8,
    ;
}

/// The slots after a retag that fills no exposure slot.
pub proof fn lemma_cnb_e(s1: KState, ck: u8, g: Retag, chn: u8, j: int)
    requires
        2 <= j < 6,
        s1.expose_slots == 0,
    ensures
        kslot(cnb_state(s1, ck, g, chn), j).chosen == kslot(s1, j).chosen,
{
    hide(knb_state);
    hide(knb_plan);
    let pl = cnb_plan(s1, ck, g, chn);
    lemma_knb_slot_j(s1, ck, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        g.is_strong, chn, true, j);
    assert(!kpick(pl, j)) by {
        reveal(knb_plan);
    }
    lemma_kbook_fill_none(kslot(s1, j), pl.anc, pl.tree, g.covers && !pl.is_cell, pl.interior, g.is_shared && !pl.is_cell,
        g.is_protected && !pl.is_cell, g.is_strong, s1.any_write);
}

/// The facts of a retag in the two runs, after the read (`s1c`, `s1k`; `b` the tree after the
/// read): the parent codes `c` and `ck`, the choices `chc` and `chk`.
pub open spec fn cnb_pre(a: AbsState, b: AbsState, dc: XDrv, dk: XDrv, s1c: KState, s1k: KState,
    c: u8, ck: u8, p: TPtr, g: Retag, chc: u8, chk: u8) -> bool {
    &&& cctx(a, dc)
    &&& crel(a, dc, dk)
    &&& crel_res(dc, dk, s1c, s1k)
    &&& forall|j: int| 0 <= j < 2 && #[trigger] kslot(s1c, j).chosen ==> kslot(dc.s, j).chosen
    &&& ti(b) && b.count == a.count
    &&& forall|y: nat| y < a.count ==> #[trigger] b.nodes[y].ancestors == a.nodes[y].ancestors
    &&& !(p is Int)
    &&& c == xtag(dc, p)
    &&& ck == xtag(dk, p) || ck == WATCHED_UNKNOWN_TAG
    &&& ck == WATCHED_UNKNOWN_TAG ==> !(g.covers && !new_is_cell(g))
    &&& ck != WATCHED_UNKNOWN_TAG ==> chk == cchoice(s1c, c, g, chc)
}

/// What the slot lemmas of a retag need.
pub proof fn lemma_cnb_pre_get(a: AbsState, b: AbsState, dc: XDrv, dk: XDrv, s1c: KState,
    s1k: KState, c: u8, ck: u8, p: TPtr, g: Retag, chc: u8, chk: u8)
    requires
        cnb_pre(a, b, dc, dk, s1c, s1k, c, ck, p, g, chc, chk),
    ensures
        dk.tags.len() == dc.tags.len(),
        dc.tags.len() == a.count,
        kslot(s1c, 0).chosen ==> dc.hold[0] < dc.tags.len(),
        kslot(s1c, 1).chosen ==> dc.hold[1] < dc.tags.len(),
        ck != WATCHED_UNKNOWN_TAG ==> ck == c && c <= 0xCDu8 && p is Tag && p->Tag_0
            < dk.tags.len() && clive(dk, p->Tag_0) && xadds(dc, p, g),
        c <= 0xCDu8 || c == WATCHED_UNKNOWN_TAG,
        c != WATCHED_UNKNOWN_TAG ==> xadds(dc, p, g),
{
    hide(crel_slot);
    hide(crel_res);
    lemma_cctx_get(a, dc);
    lemma_crel_get(a, dc, dk, 0);
    match p {
        TPtr::Tag(q) => {
            if q < dc.tags.len() {
                lemma_crel_get(a, dc, dk, q);
                lemma_ccode_known(a, dc, q);
            }
        },
        _ => {},
    }
}

/// `crel` after a retag.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_csim_nb(a: AbsState, b: AbsState, dc: XDrv, dk: XDrv, s1c: KState,
    s1k: KState, c: u8, ck: u8, p: TPtr, g: Retag, chc: u8, chk: u8)
    requires
        cnb_pre(a, b, dc, dk, s1c, s1k, c, ck, p, g, chc, chk),
    ensures
        crel(tree_new_tag(b, p, g), cnew(chc, dc, c, p, g, s1c), cnew(chk, dk, ck, p, g, s1k)),
{
    hide(cnew);
    hide(knb_tag);
    hide(knb_plan);
    hide(knb_state);
    hide(crel_slot);
    hide(crel_v);
    hide(cctx);
    hide(crel_res);
    hide(cchoice);
    let dc2 = cnew(chc, dc, c, p, g, s1c);
    let dk2 = cnew(chk, dk, ck, p, g, s1k);
    let a2 = tree_new_tag(b, p, g);
    lemma_cnew_parts(chc, dc, c, p, g, s1c);
    lemma_cnew_parts(chk, dk, ck, p, g, s1k);
    lemma_cnb_pre_get(a, b, dc, dk, s1c, s1k, c, ck, p, g, chc, chk);
    assert(s1c.tree_count == 0 && s1k.tree_count == 0 && s1c.expose_slots == 0
        && s1k.expose_slots == 0 && !s1c.lost && !s1k.lost && s1k.exposed_values
        == s1c.exposed_values) by {
        reveal(crel_res);
    }
    if ck != WATCHED_UNKNOWN_TAG {
        reveal(cchoice);
        assert(!s1c.w.chosen ==> !s1k.w.chosen) by {
            reveal(crel_res);
            reveal(crel_slot);
            reveal(crel_v);
        }
        assert(!s1c.t.chosen ==> !s1k.t.chosen) by {
            reveal(crel_res);
            reveal(crel_slot);
            reveal(crel_v);
        }
        lemma_cnb_same(s1c, s1k, c, g, chc);
        lemma_cnb_known(s1c, c, g, chc);
        lemma_cnb_known(s1k, c, g, chk);
        lemma_cnb_slot_known(dc, dk, s1c, s1k, c, p, g, chc, 0);
        lemma_cnb_slot_known(dc, dk, s1c, s1k, c, p, g, chc, 1);
    } else {
        lemma_cnb_unknown(s1k, g, chk);
        if c == WATCHED_UNKNOWN_TAG {
            lemma_cnb_unknown(s1c, g, chc);
        } else {
            lemma_cnb_known(s1c, c, g, chc);
        }
        lemma_cnb_slot_unknown(dc, dk, s1c, s1k, c, p, g, chc, chk, 0);
        lemma_cnb_slot_unknown(dc, dk, s1c, s1k, c, p, g, chc, chk, 1);
    }
    lemma_cnb_tags(a, b, dc, dk, s1c, s1k, c, ck, p, g, chc, chk);
    assert(s1k.cell & 3u8 == 0u8) by {
        reveal(crel_res);
    }
    lemma_cnb_cell3(s1k, ck, g, chk);
    assert forall|j: int| 2 <= j < 6 implies !(#[trigger] kslot(dc2.s, j)).chosen && !kslot(
        dk2.s, j).chosen by {
        lemma_cnb_e(s1c, c, g, chc, j);
        lemma_cnb_e(s1k, ck, g, chk, j);
        assert(!kslot(s1c, j).chosen && !kslot(s1k, j).chosen) by {
            reveal(crel_res);
        }
    }
    reveal(crel_slot);
    assert(crel(a2, dc2, dk2));
}

// ---------------------------------------------------------------------------------------------
// The events of the two runs
// ---------------------------------------------------------------------------------------------

/// The code of the contract run's pointer at an event: the unknown tag if it is reset.
pub open spec fn cptag(d: XDrv, p: TPtr, rs: bool) -> u8 {
    if rs && p is Tag && p->Tag_0 < d.tags.len() {
        WATCHED_UNKNOWN_TAG
    } else {
        xtag(d, p)
    }
}

/// A retag's read.
pub open spec fn cread(s: KState, c: u8, g: Retag) -> (u8, KState) {
    if g.covers && !new_is_cell(g) {
        kaccess(s, c, false, true)
    } else {
        (WATCHED_OK, s)
    }
}

/// The reset of an event's pointer, and its undoing.
pub proof fn lemma_creset_parts(d: XDrv, ev: TEv, p: TPtr)
    requires
        evptr(ev) == Some(p),
    ensures
        creset(d, ev).s == d.s,
        creset(d, ev).hold == d.hold,
        creset(d, ev).roots == d.roots,
        creset(d, ev).tags.len() == d.tags.len(),
        xtag(creset(d, ev), p) == cptag(d, p, true),
        forall|d2: XDrv|
            #![trigger cunreset(d2, d, ev)]
            d2.tags.len() >= d.tags.len() ==> cunreset(d2, d, ev).s == d2.s && cunreset(d2, d,
                ev).hold == d2.hold && cunreset(d2, d, ev).roots == d2.roots && cunreset(d2, d,
                ev).tags.len() == d2.tags.len(),
{
}

/// Undoing a reset of `XDrv { s, ..creset(d, ev) }`, or of a push onto it, gives `d`'s tags.
pub proof fn lemma_cunreset_tags(d: XDrv, ev: TEv, p: TPtr, x: Option<u8>)
    requires
        evptr(ev) == Some(p),
    ensures
        ({
            let tr = creset(d, ev).tags;
            let t2 = match x {
                Some(v) => tr.push(v),
                None => tr,
            };
            let d2 = XDrv { tags: t2, ..d };
            let want = match x {
                Some(v) => d.tags.push(v),
                None => d.tags,
            };
            cunreset(d2, d, ev).tags =~= want
        }),
{
}

/// The contract run's step on an access, a deallocation, an exposure or a protector end.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_cstep_plain(chk: spec_fn(nat) -> u8, d: XDrv, ev: TEv, rs: bool, code: u8,
    d2: XDrv)
    requires
        cstep(chk, d, ev, rs, code, d2),
        !(ev is Retag),
    ensures
        match ev {
            TEv::Access(p, wr) => code == kaccess(d.s, cptag(d, p, rs), wr, true).0 && d2 == XDrv {
                s: kaccess(d.s, cptag(d, p, rs), wr, true).1,
                ..d
            },
            TEv::Dealloc(p) => code == kdealloc(d.s, cptag(d, p, rs), true).0 && d2 == XDrv {
                s: kdealloc(d.s, cptag(d, p, rs), true).1,
                ..d
            },
            TEv::Expose(p) => code == WATCHED_OK && d2 == XDrv {
                s: kexpose(d.s, cptag(d, p, rs), true).1,
                ..d
            },
            TEv::EndProt(t) => code == cend_r(d, t).0 && d2 == XDrv { s: cend_r(d, t).1, ..d },
            TEv::Retag(_, _) => true,
        },
{
    hide(kaccess);
    hide(kdealloc);
    hide(kexpose);
    hide(kend);
    match ev {
        TEv::EndProt(t) => {
            assert(evq(d, ev) is None);
            if t >= d.tags.len() {
                assert(XDrv { s: d.s, ..d } == d);
            }
        },
        _ => {
            let p = evptr(ev)->Some_0;
            if rs && evq(d, ev) is Some {
                let q = p->Tag_0;
                lemma_creset_parts(d, ev, p);
                lemma_cunreset_tags(d, ev, p, None);
            }
        },
    }
}

/// `xnew` is `cnew` with the run's code of the parent.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_xnew_cnew(chn: u8, d: XDrv, p: TPtr, g: Retag, s1: KState)
    ensures
        xnew(chn, XDrv { s: s1, ..d }, p, g, cnb_state(s1, xtag(d, p), g, chn)) == cnew(chn, d,
            xtag(d, p), p, g, s1),
{
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    let x = xnew(chn, XDrv { s: s1, ..d }, p, g, cnb_state(s1, xtag(d, p), g, chn));
    let y = cnew(chn, d, xtag(d, p), p, g, s1);
    assert(x.hold =~= y.hold);
    assert(x.tags =~= y.tags);
}

/// The contract run's step on a retag: `cnew` from its read, with the pointer's code (unknown if
/// reset).
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_cstep_retag(chk: spec_fn(nat) -> u8, d: XDrv, p: TPtr, g: Retag, rs: bool,
    code: u8, d2: XDrv)
    requires
        cstep(chk, d, TEv::Retag(p, g), rs, code, d2),
    ensures
        ({
            let ck = cptag(d, p, rs);
            let rd = cread(d.s, ck, g);
            &&& code == rd.0
            &&& d2 == cnew(chk(d.tags.len() as nat), d, ck, p, g, rd.1)
        }),
{
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(kaccess);
    hide(cnew);
    let ev = TEv::Retag(p, g);
    let n = d.tags.len() as nat;
    let ck = cptag(d, p, rs);
    let rd = cread(d.s, ck, g);
    if rs && evq(d, ev) is Some {
        let dr = creset(d, ev);
        lemma_creset_parts(d, ev, p);
        assert(dr.tags.len() as nat == n);
        assert(xtag(dr, p) == ck);
        lemma_xnew_cnew(chk(n), dr, p, g, rd.1);
        let x = cnew(chk(n), dr, ck, p, g, rd.1);
        let y = cnew(chk(n), d, ck, p, g, rd.1);
        assert(xnext(chk, dr, ev).1 == x);
        reveal(cnew);
        let q = p->Tag_0;
        assert(xadds(dr, p, g) == xadds(d, p, g));
        assert(cunreset(x, d, ev).tags =~= y.tags);
        assert(cunreset(x, d, ev).hold =~= y.hold);
        assert(cunreset(x, d, ev) == y);
    } else {
        assert(rs ==> creset(d, ev) == d);
        assert(rs ==> cunreset(xnext(chk, d, ev).1, d, ev) == xnext(chk, d, ev).1);
        assert(xtag(d, p) == ck);
        lemma_xnew_cnew(chk(n), d, p, g, rd.1);
    }
}

/// The unrolled run's step on a retag.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_xstep_retag(ch: spec_fn(nat) -> u8, d: XDrv, p: TPtr, g: Retag, code: u8,
    d2: XDrv)
    requires
        xstep(ch, d, TEv::Retag(p, g), code, d2),
    ensures
        ({
            let c = xtag(d, p);
            let rd = cread(d.s, c, g);
            &&& code == rd.0
            &&& d2 == cnew(ch(d.tags.len() as nat), d, c, p, g, rd.1)
        }),
{
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(kaccess);
    hide(cnew);
    let n = d.tags.len() as nat;
    let c = xtag(d, p);
    let rd = cread(d.s, c, g);
    lemma_xnew_cnew(ch(n), d, p, g, rd.1);
}

/// `crel` gives `crel_res` of the states themselves.
pub proof fn lemma_crel_res_refl(a: AbsState, dc: XDrv, dk: XDrv)
    requires
        crel(a, dc, dk),
    ensures
        crel_res(dc, dk, dc.s, dk.s),
{
    assert(XDrv { s: dc.s, ..dc } == dc);
    assert(XDrv { s: dk.s, ..dk } == dk);
}

/// The facts every event lemma takes.
pub open spec fn cev_pre(ch: spec_fn(nat) -> u8, chk: spec_fn(nat) -> u8, a: AbsState, dc: XDrv,
    dk: XDrv, ev: TEv, rs: bool, codec: u8, dc2: XDrv, codek: u8, dk2: XDrv) -> bool {
    &&& cctx(a, dc)
    &&& crel(a, dc, dk)
    &&& no_int_ev(ev)
    &&& xstep(ch, dc, ev, codec, dc2)
    &&& cstep(chk, dk, ev, rs, codek, dk2)
    &&& codek == WATCHED_OK
    &&& ev is Retag && xadds(dc, ev->Retag_0, ev->Retag_1) ==> chk(dc.tags.len() as nat)
        == cchoice(cread(dc.s, xtag(dc, ev->Retag_0), ev->Retag_1).1, xtag(dc, ev->Retag_0),
        ev->Retag_1, ch(dc.tags.len() as nat))
}

/// What an event lemma gives.
pub open spec fn cev_post(a: AbsState, dc: XDrv, dk: XDrv, ev: TEv, codec: u8, dc2: XDrv,
    dk2: XDrv) -> bool {
    &&& codec == WATCHED_OK
    &&& tree_step(a, ev) is Ok ==> crel(tree_step(a, ev)->Ok_0, dc2, dk2)
    &&& dk.tags.len() <= dk2.tags.len()
    &&& forall|q: int| 0 <= q < dk.tags.len() ==> #[trigger] dk2.tags[q] == dk.tags[q]
}

/// An event that is not a retag changes only the code's states (and, for the tree, only
/// permissions).
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_csim_plain_post(a: AbsState, dc: XDrv, dk: XDrv, ev: TEv, sc: KState,
    sk: KState)
    requires
        cctx(a, dc),
        crel(a, dc, dk),
        !(ev is Retag),
        crel_res(dc, dk, sc, sk),
    ensures
        cev_post(a, dc, dk, ev, WATCHED_OK, XDrv { s: sc, ..dc }, XDrv { s: sk, ..dk }),
{
    hide(crel);
    hide(cctx);
    hide(crel_res);
    lemma_cctx_get(a, dc);
    if tree_step(a, ev) is Ok {
        lemma_step_anc(a, ev);
        lemma_crel_state(a, tree_step(a, ev)->Ok_0, dc, dk, sc, sk);
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_csim_ev_access(ch: spec_fn(nat) -> u8, chk: spec_fn(nat) -> u8, a: AbsState,
    dc: XDrv, dk: XDrv, ev: TEv, rs: bool, codec: u8, dc2: XDrv, codek: u8, dk2: XDrv)
    requires
        cev_pre(ch, chk, a, dc, dk, ev, rs, codec, dc2, codek, dk2),
        ev is Access,
    ensures
        cev_post(a, dc, dk, ev, codec, dc2, dk2),
{
    hide(kaccess);
    hide(crel);
    hide(cctx);
    hide(crel_res);
    hide(cev_post);
    let p = ev->Access_0;
    let wr = ev->Access_1;
    lemma_cstep_plain(chk, dk, ev, rs, codek, dk2);
    let ck = cptag(dk, p, rs);
    lemma_csim_access(a, dc, dk, p, wr, ck);
    lemma_csim_plain_post(a, dc, dk, ev, kaccess(dc.s, xtag(dc, p), wr, true).1, kaccess(dk.s, ck,
        wr, true).1);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_csim_ev_dealloc(ch: spec_fn(nat) -> u8, chk: spec_fn(nat) -> u8, a: AbsState,
    dc: XDrv, dk: XDrv, ev: TEv, rs: bool, codec: u8, dc2: XDrv, codek: u8, dk2: XDrv)
    requires
        cev_pre(ch, chk, a, dc, dk, ev, rs, codec, dc2, codek, dk2),
        ev is Dealloc,
    ensures
        cev_post(a, dc, dk, ev, codec, dc2, dk2),
{
    hide(kdealloc);
    hide(crel);
    hide(cctx);
    hide(crel_res);
    hide(cev_post);
    let p = ev->Dealloc_0;
    lemma_cstep_plain(chk, dk, ev, rs, codek, dk2);
    let ck = cptag(dk, p, rs);
    lemma_csim_dealloc(a, dc, dk, p, ck);
    lemma_csim_plain_post(a, dc, dk, ev, kdealloc(dc.s, xtag(dc, p), true).1, kdealloc(dk.s, ck,
        true).1);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_csim_ev_expose(ch: spec_fn(nat) -> u8, chk: spec_fn(nat) -> u8, a: AbsState,
    dc: XDrv, dk: XDrv, ev: TEv, rs: bool, codec: u8, dc2: XDrv, codek: u8, dk2: XDrv)
    requires
        cev_pre(ch, chk, a, dc, dk, ev, rs, codec, dc2, codek, dk2),
        ev is Expose,
    ensures
        cev_post(a, dc, dk, ev, codec, dc2, dk2),
{
    hide(kexpose);
    hide(crel);
    hide(cctx);
    hide(crel_res);
    hide(cev_post);
    let p = ev->Expose_0;
    lemma_cstep_plain(chk, dk, ev, rs, codek, dk2);
    let ck = cptag(dk, p, rs);
    lemma_csim_expose(a, dc, dk, xtag(dc, p), ck);
    lemma_csim_plain_post(a, dc, dk, ev, kexpose(dc.s, xtag(dc, p), true).1, kexpose(dk.s, ck,
        true).1);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_csim_ev_end(ch: spec_fn(nat) -> u8, chk: spec_fn(nat) -> u8, a: AbsState,
    dc: XDrv, dk: XDrv, ev: TEv, rs: bool, codec: u8, dc2: XDrv, codek: u8, dk2: XDrv)
    requires
        cev_pre(ch, chk, a, dc, dk, ev, rs, codec, dc2, codek, dk2),
        ev is EndProt,
    ensures
        cev_post(a, dc, dk, ev, codec, dc2, dk2),
{
    hide(kend);
    hide(crel);
    hide(cctx);
    hide(crel_res);
    hide(cev_post);
    let t = ev->EndProt_0;
    lemma_cstep_plain(chk, dk, ev, rs, codek, dk2);
    lemma_csim_end(a, dc, dk, t);
    if t >= dc.tags.len() {
        assert(dc2 == XDrv { s: dc.s, ..dc });
    }
    lemma_csim_plain_post(a, dc, dk, ev, cend_r(dc, t).1, cend_r(dk, t).1);
}

/// The tree after a retag's read: the same tags with the same ancestors.
pub proof fn lemma_cread_tree(a: AbsState, b: AbsState, p: TPtr, g: Retag)
    requires
        ti(a),
        tree_step(a, TEv::Retag(p, g)) is Ok,
        b == (if g.covers && !new_is_cell(g) {
            tree_access(a, p, false)->Ok_0
        } else {
            a
        }),
    ensures
        ti(b),
        b.count == a.count,
        forall|y: nat| y < a.count ==> #[trigger] b.nodes[y].ancestors == a.nodes[y].ancestors,
        tree_step(a, TEv::Retag(p, g))->Ok_0 == tree_new_tag(b, p, g),
{
    hide(tree_access);
    if g.covers && !new_is_cell(g) {
        assert(tree_access(a, p, false) is Ok);
        lemma_access_tshape(a, p, false);
        lemma_access_ti(a, p, false);
        assert forall|y: nat| y < a.count implies #[trigger] b.nodes[y].ancestors
            == a.nodes[y].ancestors by {
            assert(same_shape(b.nodes[y], a.nodes[y]));
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_csim_ev_retag(ch: spec_fn(nat) -> u8, chk: spec_fn(nat) -> u8, a: AbsState,
    dc: XDrv, dk: XDrv, ev: TEv, rs: bool, codec: u8, dc2: XDrv, codek: u8, dk2: XDrv)
    requires
        cev_pre(ch, chk, a, dc, dk, ev, rs, codec, dc2, codek, dk2),
        ev is Retag,
    ensures
        cev_post(a, dc, dk, ev, codec, dc2, dk2),
{
    hide(kaccess);
    hide(crel);
    hide(cctx);
    hide(crel_res);
    hide(cnew);
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(cchoice);
    hide(cnb_pre);
    hide(tree_access);
    let p = ev->Retag_0;
    let g = ev->Retag_1;
    let n = dc.tags.len() as nat;
    lemma_crel_get(a, dc, dk, 0);
    lemma_cctx_get(a, dc);
    lemma_xstep_retag(ch, dc, p, g, codec, dc2);
    lemma_cstep_retag(chk, dk, p, g, rs, codek, dk2);
    let c = xtag(dc, p);
    let ck = cptag(dk, p, rs);
    let rc = cread(dc.s, c, g);
    let rk = cread(dk.s, ck, g);
    let rd = g.covers && !new_is_cell(g);
    assert(ck == xtag(dk, p) || ck == WATCHED_UNKNOWN_TAG);
    if rd {
        if ck == WATCHED_UNKNOWN_TAG {
            lemma_kaccess_unknown_tag(dk.s, false);
        }
        lemma_csim_access(a, dc, dk, p, false, ck);
        lemma_kaccess_known_keep(dc.s, c, false, 0);
        lemma_kaccess_known_keep(dc.s, c, false, 1);
    } else {
        lemma_crel_res_refl(a, dc, dk);
    }
    assert(codec == WATCHED_OK);
    lemma_cnew_parts(chk(n), dk, ck, p, g, rk.1);
    if tree_step(a, ev) is Ok {
        let b = if rd {
            tree_access(a, p, false)->Ok_0
        } else {
            a
        };
        lemma_cread_tree(a, b, p, g);
        assert forall|j: int| 0 <= j < 2 && #[trigger] kslot(rc.1, j).chosen implies kslot(dc.s,
            j).chosen by {
            if rd {
                lemma_kaccess_known_keep(dc.s, c, false, j);
            }
        }
        assert(crel_res(dc, dk, rc.1, rk.1));
        assert(ck == WATCHED_UNKNOWN_TAG ==> !rd);
        assert(ck != WATCHED_UNKNOWN_TAG ==> xadds(dc, p, g));
        assert(ck != WATCHED_UNKNOWN_TAG ==> chk(n) == cchoice(rc.1, c, g, ch(n)));
        assert(ev == TEv::Retag(p, g));
        assert(!(p is Int));
        assert(ti(b) && b.count == a.count);
        assert(forall|y: nat| y < a.count ==> #[trigger] b.nodes[y].ancestors
            == a.nodes[y].ancestors);
        assert(cctx(a, dc) && crel(a, dc, dk));
        assert(cnb_pre(a, b, dc, dk, rc.1, rk.1, c, ck, p, g, ch(n), chk(n))) by {
            reveal(cnb_pre);
        }
        lemma_csim_nb(a, b, dc, dk, rc.1, rk.1, c, ck, p, g, ch(n), chk(n));
    }
}

/// One event of the two runs: the contract run's `OK` gives the unrolled run's, and, when the
/// tree accepts the event, the two states stay related.
pub proof fn lemma_csim_step(ch: spec_fn(nat) -> u8, chk: spec_fn(nat) -> u8, a: AbsState,
    dc: XDrv, dk: XDrv, ev: TEv, rs: bool, codec: u8, dc2: XDrv, codek: u8, dk2: XDrv)
    requires
        cev_pre(ch, chk, a, dc, dk, ev, rs, codec, dc2, codek, dk2),
    ensures
        cev_post(a, dc, dk, ev, codec, dc2, dk2),
{
    hide(cev_pre);
    hide(cev_post);
    match ev {
        TEv::Access(_, _) => lemma_csim_ev_access(ch, chk, a, dc, dk, ev, rs, codec, dc2, codek,
            dk2),
        TEv::Dealloc(_) => lemma_csim_ev_dealloc(ch, chk, a, dc, dk, ev, rs, codec, dc2, codek,
            dk2),
        TEv::Expose(_) => lemma_csim_ev_expose(ch, chk, a, dc, dk, ev, rs, codec, dc2, codek,
            dk2),
        TEv::EndProt(_) => lemma_csim_ev_end(ch, chk, a, dc, dk, ev, rs, codec, dc2, codek, dk2),
        TEv::Retag(_, _) => lemma_csim_ev_retag(ch, chk, a, dc, dk, ev, rs, codec, dc2, codek,
            dk2),
    }
}

} // verus!
