// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Loops with contracts in runs with pointers created from integers: the check's step after a
//! loop head, and its relation to theorem 19's instance.
//!
//! After the head of a loop with a contract the wrappers fail closed on what pointers created
//! from integers read (`WATCHED_PAST_LOOP_HEAD` in `aliasing_watched.rs`): an exposure that the
//! slots cannot follow sets `many_exposed`, a protector end runs as with `many_exposed`, and a
//! retag into the tracked allocation through a pointer created from an integer, through a tag of
//! a wildcard tree, or through the unknown tag while the allocation has a wildcard tree, sets
//! `lost` (`xnext_i`). Before the first head the check is the instance.
//! From the first head on, the check is related to the instance (`crel_i`) as in theorem 22,
//! with the exposure slots compared only on what they hold (their permissions are the check's
//! own after a head, and no verdict of `W` reads them before the first access or retag through a
//! pointer created from an integer or through a tag of a wildcard tree).

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_impl::{
    WatchedSlot, check_fn, step_fn, fill_fn, cand_fn, unprotect_fn, slot_empty_fn, WATCHED_OK,
    WATCHED_EXPOSED_TAG, WATCHED_UNKNOWN_TAG, WATCHED_OTHER_TAG, WATCHED_UNKNOWN,
};
use crate::watched_compose::{slot_perm, slot_node, slot_ok, no_int, no_int_ev};
use crate::watched_wild::*;
use crate::watched_kspec::*;
use crate::watched_kloop::*;
use crate::watched_kwild::*;
use crate::watched_kperm::*;
use crate::watched_kinst::*;
use crate::watched_kloopr::*;
use crate::watched_kcontract::*;
use crate::watched_kbook::*;
use crate::watched_kloopsr::crs;
use crate::watched_kcompose::{lemma_kapply_shape, lemma_m6_bit6};

verus! {

// =============================================================================================
// The check's step after a loop head
// =============================================================================================

/// The retag's parent is a pointer created from an integer, a tag of a wildcard tree, or the
/// unknown tag while the allocation has a wildcard tree (a tag the head forgot may be one of that
/// tree): the retags after which the check sets `lost` past a loop head.
pub open spec fn kwild_parent(s: KState, tag: u8) -> bool {
    ||| tag == WATCHED_EXPOSED_TAG
    ||| (tag < WATCHED_OTHER_TAG && s.tree_count != 0 && ktree_of(s, tag) != 0)
    ||| (tag == WATCHED_UNKNOWN_TAG && s.tree_count != 0)
}

/// The check's step after the head of a loop with a contract (`xnext_w`, with the protector end
/// run as with `many_exposed`, which it restores, and `lost` set after a retag through a parent
/// `kwild_parent` names).
pub open spec fn xnext_i(ch: spec_fn(nat) -> u8, d: XDrv, ev: TEv) -> (u8, XDrv) {
    match ev {
        TEv::EndProt(t) => if t < d.tags.len() {
            let r = kend(KState { many_exposed: true, ..d.s }, d.tags[t as int]);
            (r.0, XDrv { s: KState { many_exposed: d.s.many_exposed, ..r.1 }, ..d })
        } else {
            (WATCHED_OK, d)
        },
        TEv::Retag(p, g) => {
            let r = xnext(ch, d, ev);
            if kwild_parent(d.s, xtag(d, p)) {
                (r.0, XDrv { s: KState { lost: true, ..r.1.s }, ..r.1 })
            } else {
                r
            }
        },
        _ => xnext_w(ch, d, ev),
    }
}

/// A step of the check after a loop head, with `rs` when its pointer carries the unknown tag.
pub open spec fn cnext_i(chk: spec_fn(nat) -> u8, d: XDrv, ev: TEv, rs: bool) -> (u8, XDrv) {
    let dr = if rs {
        creset(d, ev)
    } else {
        d
    };
    (xnext_i(chk, dr, ev).0, if rs {
        cunreset(xnext_i(chk, dr, ev).1, d, ev)
    } else {
        xnext_i(chk, dr, ev).1
    })
}

/// The check's run after a loop head over `evs[l..l + n]`, with the resets `rs`.
pub open spec fn crun_i(chk: spec_fn(nat) -> u8, evs: Seq<TEv>, l: int, rs: Seq<bool>, d0: XDrv,
    n: nat) -> XDrv
    decreases n,
{
    if n == 0 {
        d0
    } else {
        cnext_i(chk, crun_i(chk, evs, l, rs, d0, (n - 1) as nat), evs[l + n - 1], rs[n - 1]).1
    }
}

/// The check's state at `e`, from `d` at `p`, after a loop head.
pub open spec fn cst_i(chk: spec_fn(nat) -> u8, evs: Seq<TEv>, rho: spec_fn(nat) -> bool, p: nat,
    e: nat, d: XDrv) -> XDrv {
    crun_i(chk, evs, p as int, crs(rho, p, (e - p) as nat), d, (e - p) as nat)
}

/// The check's verdict at event `q`, from `d` at `p`, after a loop head.
pub open spec fn ccode_i(chk: spec_fn(nat) -> u8, evs: Seq<TEv>, rho: spec_fn(nat) -> bool, p: nat,
    q: nat, d: XDrv) -> u8 {
    cnext_i(chk, cst_i(chk, evs, rho, p, q, d), evs[q as int], rho(q)).0
}

/// The check from `d` at `p` reports before `e`, after a loop head.
pub open spec fn crep_i(chk: spec_fn(nat) -> u8, evs: Seq<TEv>, rho: spec_fn(nat) -> bool, p: nat,
    e: nat, d: XDrv) -> bool {
    exists|q: nat| p <= q < e && #[trigger] ccode_i(chk, evs, rho, p, q, d) != WATCHED_OK
}

// =============================================================================================
// The relation to the instance
// =============================================================================================

/// `ksim` with only `W`'s and `T`'s bits of `anc`: after a loop head the instance may hold an
/// exposure slot that the check's head left free, so the ancestors of the slots filled later
/// may differ in the exposure slots' bits, which no check of `W` or `T` reads.
pub open spec fn ksim_w(x: WatchedSlot, y: WatchedSlot) -> bool {
    &&& y.chosen == x.chosen && y.anc & 3u8 == x.anc & 3u8 && y.tree == x.tree
    &&& y.valid == x.valid && y.interior == x.interior && y.protected == x.protected
    &&& y.strong == x.strong && y.initialized == x.initialized
    &&& x.valid ==> y.frozen == x.frozen && y.conflicted == x.conflicted
    &&& x.valid && (!x.frozen || x.interior) ==> y.active == x.active
}

/// Slot `W` or `T` of the two runs (`crel_v` with `ksim_w`).
pub open spec fn crel_vw(x: WatchedSlot, y: WatchedSlot, live: bool, hc: nat, hk: nat) -> bool {
    if x.chosen {
        if live {
            y.chosen && hk == hc && ksim_w(x, y)
        } else {
            !y.chosen && (!x.protected || !x.initialized)
        }
    } else {
        !y.chosen
    }
}

pub open spec fn crel_slotw(dc: XDrv, dk: XDrv, j: int) -> bool {
    crel_vw(kslot(dc.s, j), kslot(dk.s, j), clive(dk, dc.hold[j]), dc.hold[j], dk.hold[j])
}

/// Exposure slot `j` of the two runs: an exposure slot the check holds is one the instance
/// holds, with the same tag, ancestors, tree and permissions (it was filled before the first
/// loop entry); an exposure slot of a wildcard tree in the instance is one the check holds.
pub open spec fn crel_ew(x: WatchedSlot, y: WatchedSlot, live: bool, hc: nat, hk: nat) -> bool {
    &&& y.chosen ==> x.chosen && live && hk == hc && y.anc == x.anc && y.tree == x.tree && ksim_w(
        x, y)
    &&& x.chosen && x.tree != 0 ==> y.chosen
}

pub open spec fn crel_eslotw(dc: XDrv, dk: XDrv, j: int) -> bool {
    crel_ew(kslot(dc.s, j), kslot(dk.s, j), clive(dk, dc.hold[j]), dc.hold[j], dk.hold[j])
}

/// A slot of the instance whose tag the check does not know holds a tag of the allocation's own
/// tree: the check forgets only the tags made after a loop's entry, and none of those is in a
/// wildcard tree before the first retag through a pointer created from an integer.
pub open spec fn cdead_main(dc: XDrv, dk: XDrv, j: int) -> bool {
    kslot(dc.s, j).chosen && !clive(dk, dc.hold[j]) ==> kslot(dc.s, j).tree == 0
}

/// Code `c` is the own reference of `W` (or of `T`) in `s`.
pub open spec fn kown_w(s: KState, c: u8) -> bool {
    0x40u8 <= c < 0x80u8 && kbelow(c) != 0u8 && kslot_of(s, kbelow(c)) & 1u8 != 0u8
}

pub open spec fn kown_t(s: KState, c: u8) -> bool {
    0x40u8 <= c < 0x80u8 && kbelow(c) != 0u8 && kslot_of(s, kbelow(c)) & 2u8 != 0u8
}

/// The check's slots: `W`, `T` and the exposure slots it holds (filled before the first loop
/// entry: it fills none after it).
pub open spec fn kmk(s: KState) -> u8 {
    3u8 | (kchosen(s) & 60u8)
}

/// Every slot code `c` names is filled and in tree `tr`.
pub open spec fn cnamed(s: KState, c: u8, tr: u8) -> bool {
    forall|j: int|
        0 <= j < 6 && (kbelow(c) & #[trigger] kbit(j)) != 0u8 ==> kslot(s, j).chosen && kslot(s,
            j).tree == tr
}

/// The check's code `ck` of a tag whose instance code is `cc`: the unknown tag, or a code that
/// acts alike on the check's slots (the instance's slots above the tag among the check's, the
/// same tree, the own reference of the same of `W` and `T`) and names only filled slots of that
/// tree; a code of a wildcard tree is the instance's.
pub open spec fn ccode_rel(sc: KState, cc: u8, sk: KState, ck: u8) -> bool {
    ck == WATCHED_UNKNOWN_TAG || {
        &&& ck <= 0xCDu8 && cc <= 0xCDu8
        &&& kbelow(ck) == kbelow(cc) & kmk(sk)
        &&& kbelow(ck) & 3u8 == kbelow(cc) & 3u8
        &&& ktree_of(sk, ck) == ktree_of(sc, cc)
        &&& cnamed(sk, ck, ktree_of(sc, cc))
        &&& kown_w(sk, ck) == kown_w(sc, cc) && kown_t(sk, ck) == kown_t(sc, cc)
        &&& 0x40u8 <= ck < 0x80u8 ==> ck == cc || kown_w(sk, ck) || kown_t(sk, ck)
        &&& ktree_of(sc, cc) != 0 && sc.tree_count != 0 ==> ck == cc
    }
}

/// The ancestors of every filled slot of `s` are filled slots.
pub open spec fn kanc_closed(s: KState) -> bool {
    forall|j: int| 0 <= j < 6 && #[trigger] kslot(s, j).chosen ==> kslot(s, j).anc & !kchosen(s)
        == 0u8
}

/// The instance's state `dc` (tree state `a`) and the check's state `dk` after a loop head:
/// theorem 22's `crel` with codes and ancestors compared on the check's slots (`kmk`), the
/// exposure slots compared where the check holds them, and the wildcard trees, `lost` and the
/// number of exposure slots the instance's. The check chose `unknown_exposed` at the head.
pub open spec fn crel_i(a: AbsState, dc: XDrv, dk: XDrv) -> bool {
    &&& dk.tags.len() == dc.tags.len()
    &&& forall|q: int|
        0 <= q < dk.tags.len() ==> #[trigger] ccode_rel(dc.s, dc.tags[q], dk.s, dk.tags[q])
    &&& forall|q: nat, j: int|
        #![trigger kslot(dc.s, j), a.nodes[q].ancestors.contains(dc.hold[j])]
        q < a.count && 0 <= j < 6 && clive(dk, q) && kslot(dc.s, j).chosen && a.nodes[q].ancestors.contains(
            dc.hold[j]) ==> clive(dk, dc.hold[j])
    &&& crel_slotw(dc, dk, 0) && crel_slotw(dc, dk, 1)
    &&& forall|j: int|
        0 <= j < 2 && #[trigger] kslot(dk.s, j).chosen ==> kslot(dk.s, j).anc == kslot(dc.s, j).anc
            & kmk(dk.s)
    &&& forall|j: int| 2 <= j < 6 ==> #[trigger] crel_eslotw(dc, dk, j)
    &&& forall|j: int| 0 <= j < 6 ==> #[trigger] cdead_main(dc, dk, j)
    &&& dk.s.cell & 3u8 == 0u8 && dc.s.cell & 3u8 == 0u8
    &&& forall|j: int|
        2 <= j < 6 && #[trigger] kslot(dk.s, j).chosen ==> dk.s.cell & kbit(j) == dc.s.cell
            & kbit(j)
    &&& dk.s.tree_count == dc.s.tree_count && dk.s.tree_older == dc.s.tree_older
    &&& dk.roots == dc.roots
    &&& dk.s.lost == dc.s.lost
    &&& dk.s.expose_slots == dc.s.expose_slots
    &&& dk.s.exposed_values == dc.s.exposed_values
    &&& dk.s.tracked_object_id == dc.s.tracked_object_id
    &&& dk.s.tracked_offset == dc.s.tracked_offset
    &&& dk.s.unknown_exposed
    &&& kanc_closed(dk.s)
    &&& forall|j: int| 0 <= j < 6 && #[trigger] kslot(dk.s, j).chosen ==> kown_code(dk, j)
}

/// Slot `j` of the check holds a tag whose code is the slot's own reference.
pub open spec fn kown_code(dk: XDrv, j: int) -> bool {
    dk.hold[j] < dk.tags.len() && dk.tags[dk.hold[j] as int] == (0x40u8 | kslot(dk.s, j).anc)
}

// =============================================================================================
// Slots that behave the same on `W` and `T`
// =============================================================================================

pub proof fn lemma_ksimw_check(x: WatchedSlot, y: WatchedSlot, l: bool, f: bool, wr: bool)
    requires
        ksim_w(x, y),
    ensures
        check_fn(y, l, f, wr) == check_fn(x, l, f, wr),
{
}

pub proof fn lemma_ksimw_step(x: WatchedSlot, y: WatchedSlot, l: bool, f: bool, wr: bool)
    requires
        ksim_w(x, y),
    ensures
        ksim_w(step_fn(x, l, f, wr), step_fn(y, l, f, wr)),
{
}

pub proof fn lemma_ksimw_unprotect(x: WatchedSlot, y: WatchedSlot, end: bool)
    requires
        ksim_w(x, y),
    ensures
        ksim_w(unprotect_fn(x, end), unprotect_fn(y, end)),
{
}

/// Bookkeeping keeps `ksim_w`.
pub proof fn lemma_ksimw_book(x: WatchedSlot, y: WatchedSlot, x2: WatchedSlot, y2: WatchedSlot)
    requires
        ksim_w(x, y),
        kbook(x, x2),
        kbook(y, y2),
    ensures
        ksim_w(x2, y2),
{
}

/// The skipped-end bookkeeping keeps `ksim_w`.
pub proof fn lemma_ksimw_skip(x: WatchedSlot, y: WatchedSlot, s1: bool, a1: bool, w1: bool,
    s2: bool, a2: bool, w2: bool)
    requires
        ksim_w(x, y),
    ensures
        ksim_w(kskip_slot(x, s1, a1, w1), kskip_slot(y, s2, a2, w2)),
{
}

/// `kwrote_slot` keeps `ksim_w`.
pub proof fn lemma_ksimw_wrote(x: WatchedSlot, y: WatchedSlot, w1: bool, w2: bool)
    requires
        ksim_w(x, y),
    ensures
        ksim_w(kwrote_slot(x, w1), kwrote_slot(y, w2)),
{
}

/// The relation of a slot after the end's unprotect.
pub proof fn lemma_crel_vw_unprotect(x: WatchedSlot, y: WatchedSlot, end: bool, live: bool,
    hc: nat, hk: nat)
    requires
        crel_vw(x, y, live, hc, hk),
        end ==> x.chosen && live,
    ensures
        crel_vw(unprotect_fn(x, end), unprotect_fn(y, end), live, hc, hk),
{
    if x.chosen && live {
        lemma_ksimw_unprotect(x, y, end);
    }
}

/// `kwrote` keeps the relation of a slot.
pub proof fn lemma_crel_vw_wrote(x: WatchedSlot, y: WatchedSlot, w1: bool, w2: bool, live: bool,
    hc: nat, hk: nat)
    requires
        crel_vw(x, y, live, hc, hk),
    ensures
        crel_vw(kwrote_slot(x, w1), kwrote_slot(y, w2), live, hc, hk),
{
}

/// Bookkeeping keeps the relation of a slot.
pub proof fn lemma_crel_vw_kbook(x: WatchedSlot, y: WatchedSlot, x2: WatchedSlot, y2: WatchedSlot,
    live: bool, hc: nat, hk: nat)
    requires
        crel_vw(x, y, live, hc, hk),
        kbook(x, x2),
        kbook(y, y2),
    ensures
        crel_vw(x2, y2, live, hc, hk),
{
}

/// `kapply`'s verdict on the two runs.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_capply_code_w(dc: XDrv, dk: XDrv, lc: u8, fc: u8, lk: u8, fk: u8, wr: bool)
    requires
        crel_slotw(dc, dk, 0),
        kraw2(dc.s.w),
        cmasks(dc, dk, lc, fc, lk, fk),
        dc.s.cell & 1u8 == 0u8 && dk.s.cell & 1u8 == 0u8,
        kapply(dk.s, lk, fk, wr).0 == WATCHED_OK,
    ensures
        kapply(dc.s, lc, fc, wr).0 == WATCHED_OK,
{
    hide(step_fn);
    hide(check_fn);
    hide(ksim_w);
    hide(kapply);
    lemma_kapply_shape(dc.s, lc, fc, wr);
    lemma_kapply_shape(dk.s, lk, fk, wr);
    assert(kbit(0) == 1u8);
    let w = dc.s.w;
    let wk = dk.s.w;
    assert(kslot(dc.s, 0) == w);
    if w.chosen {
        if clive(dk, dc.hold[0]) {
            lemma_ksimw_check(w, wk, w.chosen && lc & 1 != 0, w.chosen && fc & 1 != 0, wr);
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

/// `kapply` keeps slot `j`'s relation (`W` or `T`), when both runs accept the access.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_capply_slot_w(dc: XDrv, dk: XDrv, lc: u8, fc: u8, lk: u8, fk: u8, wr: bool,
    j: int)
    requires
        0 <= j < 2,
        crel_slotw(dc, dk, j),
        kraw2(kslot(dc.s, j)),
        cmasks(dc, dk, lc, fc, lk, fk),
        dc.s.cell & kbit(j) == 0u8 && dk.s.cell & kbit(j) == 0u8,
        kapply(dk.s, lk, fk, wr).0 == WATCHED_OK,
        kapply(dc.s, lc, fc, wr).0 == WATCHED_OK,
    ensures
        crel_vw(kslot(kapply(dc.s, lc, fc, wr).1, j), kslot(kapply(dk.s, lk, fk, wr).1, j), clive(
            dk, dc.hold[j]), dc.hold[j], dk.hold[j]),
{
    hide(step_fn);
    hide(check_fn);
    hide(ksim_w);
    hide(kapply);
    let x = kslot(dc.s, j);
    let y = kslot(dk.s, j);
    lemma_kapply_j(dc.s, lc, fc, wr, j);
    lemma_kapply_j(dk.s, lk, fk, wr, j);
    if x.chosen && clive(dk, dc.hold[j]) {
        lemma_ksimw_step(x, y, x.chosen && lc & kbit(j) != 0u8, x.chosen && fc & kbit(j) != 0u8,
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

/// Slot `j` (`W` or `T`) after the main access of the two runs, with their own masks.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_crel_kaccess_slot_w(dc: XDrv, dk: XDrv, lc: u8, fc: u8, lk: u8, fk: u8,
    wr: bool, j: int)
    requires
        0 <= j < 2,
        crel_slotw(dc, dk, j),
        kraw2(kslot(dc.s, j)),
        cmasks(dc, dk, lc, fc, lk, fk),
        kapply(dc.s, lc, fc, wr).0 == WATCHED_OK,
        kapply(dk.s, lk, fk, wr).0 == WATCHED_OK,
        dc.s.cell & 3u8 == 0u8 && dk.s.cell & 3u8 == 0u8,
    ensures
        crel_vw(kslot(kwrote(kapply(dc.s, lc, fc, wr).1, wr), j), kslot(kwrote(kapply(dk.s, lk, fk,
            wr).1, wr), j), clive(dk, dc.hold[j]), dc.hold[j], dk.hold[j]),
{
    hide(kapply);
    hide(kwrote);
    hide(cmasks);
    hide(ksim_w);
    hide(crel_vw);
    hide(crel_slotw);
    let rc = kapply(dc.s, lc, fc, wr);
    let rk = kapply(dk.s, lk, fk, wr);
    lemma_cell3(dc.s.cell);
    lemma_cell3(dk.s.cell);
    lemma_capply_slot_w(dc, dk, lc, fc, lk, fk, wr, j);
    lemma_kwrote_j(rc.1, wr, j);
    lemma_kwrote_j(rk.1, wr, j);
    let x = kslot(rc.1, j);
    let y = kslot(rk.1, j);
    reveal(crel_vw);
    lemma_crel_vw_wrote(x, y, wr, wr, clive(dk, dc.hold[j]), dc.hold[j], dk.hold[j]);
}

/// The bits of the check's slots mask.
pub proof fn lemma_kmk_bit(s: KState, j: int)
    requires
        0 <= j < 6,
    ensures
        (kmk(s) & kbit(j) != 0u8) == (j < 2 || kslot(s, j).chosen),
        kmk(s) & 3u8 == 3u8,
        kmk(s) < 64,
{
    hide(kchosen);
    lemma_kmasks_j(s, j);
    let c = kchosen(s);
    let b = kbit(j);
    assert(kbit(0) == 1u8 && kbit(1) == 2u8 && kbit(2) == 4u8 && kbit(3) == 8u8 && kbit(4) == 16u8
        && kbit(5) == 32u8);
    assert(c < 64) by {
        reveal(kchosen);
        lemma_m6_bit6(s.w.chosen, s.t.chosen, s.e1.chosen, s.e2.chosen, s.e3.chosen, s.e4.chosen);
    }
    assert((3u8 | (c & 60u8)) & 3u8 == 3u8 && (3u8 | (c & 60u8)) < 64) by (bit_vector)
        requires
            c < 64,
    ;
    if j < 2 {
        assert(((3u8 | (c & 60u8)) & b != 0u8)) by (bit_vector)
            requires
                b == 1u8 || b == 2u8,
        ;
    } else {
        assert(((3u8 | (c & 60u8)) & b != 0u8) == (c & b != 0u8)) by (bit_vector)
            requires
                b == 4u8 || b == 8u8 || b == 16u8 || b == 32u8,
        ;
    }
}

/// States with the same filled exposure slots have the same mask of the check's slots.
pub proof fn lemma_kmk_same(s1: KState, s2: KState)
    requires
        forall|j: int| 2 <= j < 6 ==> #[trigger] kslot(s2, j).chosen == kslot(s1, j).chosen,
    ensures
        kmk(s2) == kmk(s1),
{
    hide(kchosen);
    let a = kchosen(s1);
    let b = kchosen(s2);
    lemma_kmasks_j(s1, 2);
    lemma_kmasks_j(s1, 3);
    lemma_kmasks_j(s1, 4);
    lemma_kmasks_j(s1, 5);
    lemma_kmasks_j(s2, 2);
    lemma_kmasks_j(s2, 3);
    lemma_kmasks_j(s2, 4);
    lemma_kmasks_j(s2, 5);
    assert(kslot(s2, 2).chosen == kslot(s1, 2).chosen && kslot(s2, 3).chosen == kslot(s1, 3).chosen
        && kslot(s2, 4).chosen == kslot(s1, 4).chosen && kslot(s2, 5).chosen == kslot(s1,
        5).chosen);
    assert(kbit(2) == 4u8 && kbit(3) == 8u8 && kbit(4) == 16u8 && kbit(5) == 32u8);
    assert(3u8 | (a & 60u8) == 3u8 | (b & 60u8)) by (bit_vector)
        requires
            (a & 4u8 != 0u8) == (b & 4u8 != 0u8),
            (a & 8u8 != 0u8) == (b & 8u8 != 0u8),
            (a & 16u8 != 0u8) == (b & 16u8 != 0u8),
            (a & 32u8 != 0u8) == (b & 32u8 != 0u8),
    ;
}

} // verus!
