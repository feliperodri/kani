// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Loop contracts with exposure slots (`k >= 1`), without pointers created from integers: one
//! event of the contract run against the unrolled run (`watched_kcontract.rs` for `k = 0`).
//!
//! The unrolled run here is the instance whose exposure slots hold the tags the contract run
//! can see exposed (built on a virtual run, `watched_kcontract6r.rs`), so its exposure slots
//! hold tags the contract run knows, and the two runs fill them alike (`crel_e`): the same tag,
//! ancestors and exposure. An exposure slot reports nothing, so its permission may differ.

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
use crate::watched_kcontract::*;
use crate::watched_kcompose::{lemma_kend_parts, lemma_m6_bit6, kpick};

verus! {

// =============================================================================================
// The relation
// =============================================================================================

/// An exposure slot of the two runs: filled alike, with a tag the contract run knows, with the
/// same ancestors and the same exposure.
pub open spec fn crel_e(x: WatchedSlot, y: WatchedSlot, live: bool, hc: nat, hk: nat) -> bool {
    &&& y.chosen == x.chosen
    &&& x.chosen ==> live && hk == hc && y.anc == x.anc && y.exposed == x.exposed
}

pub open spec fn crel_eslot(dc: XDrv, dk: XDrv, j: int) -> bool {
    crel_e(kslot(dc.s, j), kslot(dk.s, j), clive(dk, dc.hold[j]), dc.hold[j], dk.hold[j])
}

/// `crel` with exposure slots.
pub open spec fn crel6(a: AbsState, dc: XDrv, dk: XDrv) -> bool {
    &&& dk.tags.len() == dc.tags.len()
    &&& forall|q: int|
        0 <= q < dk.tags.len() ==> #[trigger] dk.tags[q] == dc.tags[q] || dk.tags[q]
            == WATCHED_UNKNOWN_TAG
    &&& forall|q: nat, u: nat|
        q < a.count && clive(dk, q) && #[trigger] a.nodes[q].ancestors.contains(u) ==> clive(dk,
            u)
    &&& crel_slot(dc, dk, 0) && crel_slot(dc, dk, 1)
    &&& forall|j: int| 2 <= j < 6 ==> #[trigger] crel_eslot(dc, dk, j)
    &&& dc.s.tree_count == 0 && dk.s.tree_count == 0 && !dc.s.lost && !dk.s.lost
    &&& dk.s.expose_slots == dc.s.expose_slots
    &&& dk.s.exposed_values == dc.s.exposed_values
    &&& dk.s.cell & 3u8 == 0u8
}

/// Neither run's `W` or `T` holds a `Cell`.
pub proof fn lemma_cell3_of6(a: AbsState, dc: XDrv, dk: XDrv)
    requires
        cctx(a, dc),
        crel6(a, dc, dk),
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

/// What `crel6` says of tag `q` and of the slots.
pub proof fn lemma_crel6_get(a: AbsState, dc: XDrv, dk: XDrv, q: nat)
    requires
        crel6(a, dc, dk),
    ensures
        dk.tags.len() == dc.tags.len(),
        q < dk.tags.len() ==> dk.tags[q as int] == dc.tags[q as int] || dk.tags[q as int]
            == WATCHED_UNKNOWN_TAG,
        crel_slot(dc, dk, 0) && crel_slot(dc, dk, 1),
        !dc.s.lost && !dk.s.lost && dc.s.tree_count == 0 && dk.s.tree_count == 0,
        forall|j: int| 2 <= j < 6 ==> #[trigger] crel_eslot(dc, dk, j),
        dk.s.expose_slots == dc.s.expose_slots,
        dk.s.exposed_values == dc.s.exposed_values,
        dk.s.cell & 3u8 == 0u8,
{
    hide(crel_slot);
    hide(crel_eslot);
}

/// What `crel6` needs of the code's states `sc`, `sk` after an event that changes only them.
pub open spec fn crel_res6(dc: XDrv, dk: XDrv, sc: KState, sk: KState) -> bool {
    &&& crel_slot(XDrv { s: sc, ..dc }, XDrv { s: sk, ..dk }, 0)
    &&& crel_slot(XDrv { s: sc, ..dc }, XDrv { s: sk, ..dk }, 1)
    &&& forall|j: int| 2 <= j < 6 ==> #[trigger] crel_eslot(XDrv { s: sc, ..dc }, XDrv { s: sk, ..dk }, j)
    &&& sc.tree_count == 0 && sk.tree_count == 0 && !sc.lost && !sk.lost
    &&& sk.expose_slots == sc.expose_slots
    &&& sk.exposed_values == sc.exposed_values
    &&& sk.cell & 3u8 == 0u8
}

/// `crel6` after an event that changes only the code's states and the tree's permissions.
pub proof fn lemma_crel6_state(a: AbsState, a2: AbsState, dc: XDrv, dk: XDrv, sc: KState,
    sk: KState)
    requires
        crel6(a, dc, dk),
        canc_kept(a, a2),
        a2.count == a.count,
        crel_res6(dc, dk, sc, sk),
    ensures
        crel6(a2, XDrv { s: sc, ..dc }, XDrv { s: sk, ..dk }),
{
    hide(crel_slot);
    hide(crel_eslot);
    assert forall|q: nat, u: nat|
        q < a2.count && clive(dk, q) && #[trigger] a2.nodes[q].ancestors.contains(u) implies clive(
        dk, u) by {
        assert(a2.nodes[q].ancestors == a.nodes[q].ancestors);
        assert(a.nodes[q].ancestors.contains(u));
    }
}

/// A slot whose filling, ancestors and exposure an event keeps.
pub open spec fn ekeep(x: WatchedSlot, x2: WatchedSlot) -> bool {
    x2.chosen == x.chosen && x2.anc == x.anc && x2.exposed == x.exposed
}

pub proof fn lemma_crel_e_keep(x: WatchedSlot, y: WatchedSlot, x2: WatchedSlot, y2: WatchedSlot,
    live: bool, hc: nat, hk: nat)
    requires
        crel_e(x, y, live, hc, hk),
        ekeep(x, x2),
        ekeep(y, y2),
    ensures
        crel_e(x2, y2, live, hc, hk),
{
}

/// `kapply` and `kwrote` keep every slot's filling, ancestors and exposure.
pub proof fn lemma_kapply_ekeep(s: KState, l: u8, f: u8, wr: bool, j: int)
    requires
        0 <= j < 6,
    ensures
        ekeep(kslot(s, j), kslot(kapply(s, l, f, wr).1, j)),
{
    hide(kapply);
    hide(step_fn);
    lemma_kapply_j(s, l, f, wr, j);
    reveal(step_fn);
}

pub proof fn lemma_kwrote_ekeep(s: KState, w: bool, j: int)
    requires
        0 <= j < 6,
    ensures
        ekeep(kslot(s, j), kslot(kwrote(s, w), j)),
{
    hide(kwrote);
    lemma_kwrote_j(s, w, j);
}

/// `kaccess` through a known code or the unknown tag keeps every slot's filling, ancestors and
/// exposure.
pub proof fn lemma_kaccess_ekeep(s: KState, c: u8, wr: bool, j: int)
    requires
        !s.lost,
        s.tree_count == 0,
        c <= 0xCDu8 || c == WATCHED_UNKNOWN_TAG,
        0 <= j < 6,
    ensures
        ekeep(kslot(s, j), kslot(kaccess(s, c, wr, true).1, j)),
{
    hide(kapply);
    hide(kwrote);
    hide(ekeep);
    let known = c <= 0xCDu8;
    let mask = if known { 63u8 } else { 0u8 };
    let l = kbelow(c);
    let f = !kbelow(c) & mask;
    let r = kapply(s, l, f, wr);
    assert(kaccess(s, c, wr, true).1 == kwrote(r.1, known && r.0 == WATCHED_OK && wr));
    lemma_kapply_ekeep(s, l, f, wr, j);
    lemma_kwrote_ekeep(r.1, known && r.0 == WATCHED_OK && wr, j);
    reveal(ekeep);
}

/// `kend` keeps every slot's filling, ancestors and exposure.
pub proof fn lemma_kend_ekeep(s: KState, c: u8, j: int)
    requires
        !s.lost,
        0 <= j < 6,
    ensures
        ekeep(kslot(s, j), kslot(kend(s, c).1, j)),
{
    hide(kend);
    hide(kapply);
    hide(kunprotect);
    hide(kend_skip);
    hide(kend_acc);
    hide(unprotect_fn);
    hide(ekeep);
    lemma_kend_parts(s, c);
    let p = kend_plan(s, c);
    let s1 = kend_skip(s, c);
    let a = kend_acc(s, s1, c);
    let r = kapply(s1, a.local, a.foreign, a.go && a.is_write);
    lemma_kunprotect_j(r.1, p.ends, j);
    lemma_kapply_ekeep(s1, a.local, a.foreign, a.go && a.is_write, j);
    lemma_kend_skip_j(s, c, j);
    reveal(unprotect_fn);
    reveal(ekeep);
}

// =============================================================================================
// Accesses, deallocations, exposures
// =============================================================================================

/// An access through a tag the contract run knows: the masks agree.
pub proof fn lemma_cmasks_access6(a: AbsState, dc: XDrv, dk: XDrv, q: nat)
    requires
        cctx(a, dc),
        crel6(a, dc, dk),
        q < a.count,
        clive(dk, q),
    ensures
        ({
            let below = kbelow(dc.tags[q as int]);
            let mask = if dc.tags[q as int] <= 0xCDu8 { 63u8 } else { 0u8 };
            cmasks(dc, dk, below, !below & mask, below, !below & mask)
        }),
{
    hide(crel_eslot);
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

/// The exposure slots after steps that keep them.
pub proof fn lemma_crel_res6_e(dc: XDrv, dk: XDrv, sc: KState, sk: KState)
    requires
        forall|j: int| 2 <= j < 6 ==> #[trigger] crel_eslot(dc, dk, j),
        forall|j: int| 2 <= j < 6 ==> ekeep(#[trigger] kslot(dc.s, j), kslot(sc, j)) && ekeep(
            kslot(dk.s, j), kslot(sk, j)),
    ensures
        forall|j: int| 2 <= j < 6 ==> #[trigger] crel_eslot(XDrv { s: sc, ..dc }, XDrv { s: sk, ..dk }, j),
{
    hide(ekeep);
    hide(crel_e);
    assert forall|j: int| 2 <= j < 6 implies #[trigger] crel_eslot(XDrv { s: sc, ..dc }, XDrv {
        s: sk,
        ..dk
    }, j) by {
        assert(crel_eslot(dc, dk, j));
        assert(ekeep(kslot(dc.s, j), kslot(sc, j)) && ekeep(kslot(dk.s, j), kslot(sk, j)));
        lemma_crel_e_keep(kslot(dc.s, j), kslot(dk.s, j), kslot(sc, j), kslot(sk, j), clive(dk,
            dc.hold[j]), dc.hold[j], dk.hold[j]);
    }
}

/// An access in the two runs, where the contract run's pointer has code `ck`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_csim_access6(a: AbsState, dc: XDrv, dk: XDrv, p: TPtr, wr: bool, ck: u8)
    requires
        cctx(a, dc),
        crel6(a, dc, dk),
        cptr_ok(dk, p, ck),
        kaccess(dk.s, ck, wr, true).0 == WATCHED_OK,
    ensures
        kaccess(dc.s, xtag(dc, p), wr, true).0 == WATCHED_OK,
        ck == xtag(dc, p),
        ck <= 0xCDu8,
        p is Tag && p->Tag_0 < a.count && clive(dk, p->Tag_0),
        crel_res6(dc, dk, kaccess(dc.s, xtag(dc, p), wr, true).1, kaccess(dk.s, ck, wr, true).1),
{
    hide(kaccess);
    hide(cctx);
    hide(crel6);
    hide(crel_slot);
    hide(crel_eslot);
    hide(cmasks);
    hide(ekeep);
    lemma_crel6_get(a, dc, dk, 0);
    lemma_cctx_get(a, dc);
    if ck == WATCHED_UNKNOWN_TAG {
        lemma_kaccess_unknown_tag(dk.s, wr);
    } else {
        assert(p is Tag);
        let q = p->Tag_0;
        assert(q < dk.tags.len());
        lemma_crel6_get(a, dc, dk, q);
        assert(clive(dk, q));
        let c = dc.tags[q as int];
        assert(ck == c);
        lemma_ccode_known(a, dc, q);
        lemma_cmasks_access6(a, dc, dk, q);
        lemma_cell3_of6(a, dc, dk);
        assert(cacc_pre(dc, dk, c, wr)) by {
            reveal(crel_slot);
        }
        lemma_crel_kaccess(dc, dk, c, wr);
        let sc = kaccess(dc.s, c, wr, true).1;
        let sk = kaccess(dk.s, c, wr, true).1;
        assert forall|j: int| 2 <= j < 6 implies ekeep(#[trigger] kslot(dc.s, j), kslot(sc, j))
            && ekeep(kslot(dk.s, j), kslot(sk, j)) by {
            lemma_kaccess_ekeep(dc.s, c, wr, j);
            lemma_kaccess_ekeep(dk.s, c, wr, j);
        }
        lemma_crel_res6_e(dc, dk, sc, sk);
        lemma_kaccess_known_keep(dc.s, c, wr, 0);
        lemma_kaccess_known_keep(dk.s, c, wr, 0);
        assert(crel_res6(dc, dk, sc, sk));
    }
}

/// A deallocation in the two runs.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_csim_dealloc6(a: AbsState, dc: XDrv, dk: XDrv, p: TPtr, ck: u8)
    requires
        cctx(a, dc),
        crel6(a, dc, dk),
        cptr_ok(dk, p, ck),
        kdealloc(dk.s, ck, true).0 == WATCHED_OK,
    ensures
        kdealloc(dc.s, xtag(dc, p), true).0 == WATCHED_OK,
        crel_res6(dc, dk, kdealloc(dc.s, xtag(dc, p), true).1, kdealloc(dk.s, ck, true).1),
{
    hide(kaccess);
    hide(cctx);
    hide(crel6);
    hide(crel_slot);
    hide(crel_res6);
    hide(ksim);
    let rk = kaccess(dk.s, ck, true, true);
    assert(rk.0 == WATCHED_OK);
    lemma_csim_access6(a, dc, dk, p, true, ck);
    let c = xtag(dc, p);
    let rc = kaccess(dc.s, c, true, true);
    reveal(crel_res6);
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
        lemma_crel6_get(a, dc, dk, 0);
        lemma_cctx_get(a, dc);
        assert(!kslot(dc.s, 0).chosen) by {
            lemma_kaccess_known_keep(dc.s, c, true, 0);
        }
        lemma_kaccess_w_free(dc.s, c, true);
    }
    assert(!(x.protected && x.strong && x.initialized));
}

/// `kexpose` on the exposure slots: an own reference or a `Cell` of one marks the slots with its
/// ancestors; nothing else changes them.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_kexpose_e1(s: KState, c: u8)
    ensures
        ({
            let s2 = kexpose(s, c, true).1;
            let mark = 0x40u8 <= c < 0x80u8;
            let b = c & 63u8;
            &&& s2.e1.chosen == s.e1.chosen && s2.e1.anc == s.e1.anc
            &&& s2.e1.exposed == (s.e1.exposed || (mark && s.e1.chosen && s.e1.anc == b))
        }),
{
    hide(kslot_of);
    hide(m6);
    hide(kexpose);
    let s2 = kexpose(s, c, true).1;
    if 0x40u8 <= c && c < 0x80u8 {
        lemma_kexpose_own_slots(s, c, true);
    } else {
        lemma_kexpose_other_slots(s, c, true);
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_kexpose_e2(s: KState, c: u8)
    ensures
        ({
            let s2 = kexpose(s, c, true).1;
            let mark = 0x40u8 <= c < 0x80u8;
            let b = c & 63u8;
            &&& s2.e2.chosen == s.e2.chosen && s2.e2.anc == s.e2.anc
            &&& s2.e2.exposed == (s.e2.exposed || (mark && s.e2.chosen && s.e2.anc == b))
        }),
{
    hide(kslot_of);
    hide(m6);
    hide(kexpose);
    let s2 = kexpose(s, c, true).1;
    if 0x40u8 <= c && c < 0x80u8 {
        lemma_kexpose_own_slots(s, c, true);
    } else {
        lemma_kexpose_other_slots(s, c, true);
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_kexpose_e3(s: KState, c: u8)
    ensures
        ({
            let s2 = kexpose(s, c, true).1;
            let mark = 0x40u8 <= c < 0x80u8;
            let b = c & 63u8;
            &&& s2.e3.chosen == s.e3.chosen && s2.e3.anc == s.e3.anc
            &&& s2.e3.exposed == (s.e3.exposed || (mark && s.e3.chosen && s.e3.anc == b))
        }),
{
    hide(kslot_of);
    hide(m6);
    hide(kexpose);
    let s2 = kexpose(s, c, true).1;
    if 0x40u8 <= c && c < 0x80u8 {
        lemma_kexpose_own_slots(s, c, true);
    } else {
        lemma_kexpose_other_slots(s, c, true);
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_kexpose_e4(s: KState, c: u8)
    ensures
        ({
            let s2 = kexpose(s, c, true).1;
            let mark = 0x40u8 <= c < 0x80u8;
            let b = c & 63u8;
            &&& s2.e4.chosen == s.e4.chosen && s2.e4.anc == s.e4.anc
            &&& s2.e4.exposed == (s.e4.exposed || (mark && s.e4.chosen && s.e4.anc == b))
        }),
{
    hide(kslot_of);
    hide(m6);
    hide(kexpose);
    let s2 = kexpose(s, c, true).1;
    if 0x40u8 <= c && c < 0x80u8 {
        lemma_kexpose_own_slots(s, c, true);
    } else {
        lemma_kexpose_other_slots(s, c, true);
    }
}

pub proof fn lemma_kexpose_e(s: KState, c: u8, j: int)
    requires
        2 <= j < 6,
    ensures
        ({
            let x = kslot(s, j);
            let x2 = kslot(kexpose(s, c, true).1, j);
            &&& x2.chosen == x.chosen && x2.anc == x.anc
            &&& x2.exposed == (x.exposed || (0x40u8 <= c < 0x80u8 && x.chosen && x.anc == c & 63u8))
        }),
{
    hide(kexpose);
    lemma_kexpose_e1(s, c);
    lemma_kexpose_e2(s, c);
    lemma_kexpose_e3(s, c);
    lemma_kexpose_e4(s, c);
}

/// An exposure with the same code in the two runs.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_csim_expose6(a: AbsState, dc: XDrv, dk: XDrv, c: u8)
    requires
        crel6(a, dc, dk),
    ensures
        crel_res6(dc, dk, kexpose(dc.s, c, true).1, kexpose(dk.s, c, true).1),
{
    hide(kexpose);
    hide(crel6);
    hide(crel_v);
    hide(crel_slot);
    hide(crel_eslot);
    hide(kslot_of);
    hide(m6);
    lemma_crel6_get(a, dc, dk, 0);
    let sc = kexpose(dc.s, c, true).1;
    let sk = kexpose(dk.s, c, true).1;
    lemma_kexpose_book(dc.s, c);
    lemma_kexpose_book(dk.s, c);
    lemma_kexpose_keep(dc.s, c);
    lemma_kexpose_keep(dk.s, c);
    assert(kslot(sc, 0) == sc.w && kslot(sc, 1) == sc.t && kslot(dc.s, 0) == dc.s.w && kslot(dc.s,
        1) == dc.s.t);
    assert(kslot(sk, 0) == sk.w && kslot(sk, 1) == sk.t && kslot(dk.s, 0) == dk.s.w && kslot(dk.s,
        1) == dk.s.t);
    reveal(crel_slot);
    lemma_crel_v_kbook(dc.s.w, dk.s.w, sc.w, sk.w, clive(dk, dc.hold[0]), dc.hold[0], dk.hold[0]);
    lemma_crel_v_kbook(dc.s.t, dk.s.t, sc.t, sk.t, clive(dk, dc.hold[1]), dc.hold[1], dk.hold[1]);
    assert forall|j: int| 2 <= j < 6 implies #[trigger] crel_eslot(XDrv { s: sc, ..dc }, XDrv {
        s: sk,
        ..dk
    }, j) by {
        assert(crel_eslot(dc, dk, j));
        lemma_kexpose_e(dc.s, c, j);
        lemma_kexpose_e(dk.s, c, j);
        reveal(crel_eslot);
    }
    assert(crel_res6(dc, dk, sc, sk));
}

/// An exposure the contract run sees through the unknown tag, where the unrolled run (on the
/// virtual run) does nothing.
pub proof fn lemma_csim_mixed6(a: AbsState, dc: XDrv, dk: XDrv)
    requires
        crel6(a, dc, dk),
    ensures
        crel6(a, dc, XDrv { s: kexpose(dk.s, WATCHED_UNKNOWN_TAG, true).1, ..dk }),
        kexpose(dk.s, WATCHED_UNKNOWN_TAG, true).0,
{
    let s2 = kexpose(dk.s, WATCHED_UNKNOWN_TAG, true).1;
    assert(s2 == KState { unknown_exposed: true, ..dk.s });
    assert forall|j: int| 0 <= j < 6 implies #[trigger] kslot(s2, j) == kslot(dk.s, j) by {}
    assert(crel_slot(dc, XDrv { s: s2, ..dk }, 0) == crel_slot(dc, dk, 0));
    assert(crel_slot(dc, XDrv { s: s2, ..dk }, 1) == crel_slot(dc, dk, 1));
    assert forall|j: int| 2 <= j < 6 implies #[trigger] crel_eslot(dc, XDrv { s: s2, ..dk }, j) by {
        assert(crel_eslot(dc, dk, j));
    }
}

// =============================================================================================
// Protector ends
// =============================================================================================

/// Two slot bits share a bit only for the same slot.
pub proof fn lemma_kbit_distinct(i: int, j: int)
    requires
        0 <= i < 6,
        0 <= j < 6,
        kbit(i) & kbit(j) != 0u8,
    ensures
        i == j,
{
    assert(1u8 & 2u8 == 0u8 && 1u8 & 4u8 == 0u8 && 1u8 & 8u8 == 0u8 && 1u8 & 16u8 == 0u8 && 1u8
        & 32u8 == 0u8) by (bit_vector);
    assert(2u8 & 1u8 == 0u8 && 2u8 & 4u8 == 0u8 && 2u8 & 8u8 == 0u8 && 2u8 & 16u8 == 0u8 && 2u8
        & 32u8 == 0u8) by (bit_vector);
    assert(4u8 & 1u8 == 0u8 && 4u8 & 2u8 == 0u8 && 4u8 & 8u8 == 0u8 && 4u8 & 16u8 == 0u8 && 4u8
        & 32u8 == 0u8) by (bit_vector);
    assert(8u8 & 1u8 == 0u8 && 8u8 & 2u8 == 0u8 && 8u8 & 4u8 == 0u8 && 8u8 & 16u8 == 0u8 && 8u8
        & 32u8 == 0u8) by (bit_vector);
    assert(16u8 & 1u8 == 0u8 && 16u8 & 2u8 == 0u8 && 16u8 & 4u8 == 0u8 && 16u8 & 8u8 == 0u8
        && 16u8 & 32u8 == 0u8) by (bit_vector);
    assert(32u8 & 1u8 == 0u8 && 32u8 & 2u8 == 0u8 && 32u8 & 4u8 == 0u8 && 32u8 & 8u8 == 0u8
        && 32u8 & 16u8 == 0u8) by (bit_vector);
}

/// The masks of the end of a live own reference (slot `i`) agree.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cmasks_end6(a: AbsState, dc: XDrv, dk: XDrv, t: nat, i: int)
    requires
        cctx(a, dc),
        crel6(a, dc, dk),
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
pub proof fn lemma_kend_plan_same6(a: AbsState, dc: XDrv, dk: XDrv, t: nat, i: int)
    requires
        cctx(a, dc),
        crel6(a, dc, dk),
        0 <= i < 6,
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
    hide(crel_eslot);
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
                        lemma_kbit_distinct(i, j);
                    }
                }
            }
        } else {
            assert(crel_eslot(dc, dk, j));
            reveal(crel_eslot);
        }
    }
    lemma_kslot_of_j(dk.s, b, 0);
    lemma_kslot_of_j(dc.s, b, 0);
    lemma_mask_eq(kslot_of(dk.s, b), kslot_of(dc.s, b));
}

/// The facts the end of a live own reference of slot `i` needs.
pub open spec fn cend_pre6(a: AbsState, dc: XDrv, dk: XDrv, t: nat, i: int) -> bool {
    &&& cctx(a, dc)
    &&& crel6(a, dc, dk)
    &&& 0 <= i < 2
    &&& t < a.count
    &&& clive(dk, t)
    &&& kslot(dc.s, i).chosen
    &&& dc.hold[i] == t
    &&& kslot_of(dc.s, kbelow(dc.tags[t as int])) == kbit(i)
    &&& 0x40u8 <= dc.tags[t as int] < 0x80u8
    &&& kbelow(dc.tags[t as int]) != 0u8
}

/// The end access masks of the two runs agree.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cend_masks6(a: AbsState, dc: XDrv, dk: XDrv, t: nat, i: int)
    requires
        cend_pre6(a, dc, dk, t, i),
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
        lemma_cmasks_end6(a, dc, dk, t, i);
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
pub proof fn lemma_crel_kend_own_code6(a: AbsState, dc: XDrv, dk: XDrv, t: nat, i: int)
    requires
        cend_pre6(a, dc, dk, t, i),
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
    hide(crel6);
    let c = dc.tags[t as int];
    reveal(crel6);
    assert(dk.tags[t as int] == c);
    lemma_kend_plan_same6(a, dc, dk, t, i);
    lemma_kend_own_form(dc.s, c, i);
    lemma_kend_own_form(dk.s, c, i);
    reveal(cend_masks);
    lemma_cend_masks6(a, dc, dk, t, i);
    reveal(crel_slot);
    lemma_cell3_of6(a, dc, dk);
    lemma_capply_code(dc, dk, cend_masks(dc.s, i).0, cend_masks(dc.s, i).1, cend_masks(dk.s, i).0,
        cend_masks(dk.s, i).1, cend_masks(dc.s, i).2);
}

/// What `cend_pre` gives the end's slot lemmas.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_cend_pre6_get(a: AbsState, dc: XDrv, dk: XDrv, t: nat, i: int)
    requires
        cend_pre6(a, dc, dk, t, i),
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
    lemma_kend_plan_same6(a, dc, dk, t, i);
    lemma_cell3_of6(a, dc, dk);
}

/// The two runs' ends of a live own reference of slot `i`: slot `j` stays related.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_crel_kend_own_slot6(a: AbsState, dc: XDrv, dk: XDrv, t: nat, i: int, j: int)
    requires
        cend_pre6(a, dc, dk, t, i),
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
    hide(cend_pre6);
    hide(kslot);
    let c = dc.tags[t as int];
    lemma_cend_pre6_get(a, dc, dk, t, i);
    lemma_crel_kend_own_code6(a, dc, dk, t, i);
    lemma_cend_masks6(a, dc, dk, t, i);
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

/// The end of a tag the contract run does not know, held by slot `i` in the unrolled run: that
/// slot is unprotected or not initialized, so the end does no access; it unprotects the slot.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_csim_end_dead_own6(a: AbsState, dc: XDrv, dk: XDrv, t: nat, j: int)
    requires
        cctx(a, dc),
        crel6(a, dc, dk),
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
            assert(crel_eslot(dc, dk, i));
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

/// The end of a tag that is not a slot's own reference, on slot `j`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_csim_end_noown6(a: AbsState, dc: XDrv, dk: XDrv, t: nat, j: int)
    requires
        cctx(a, dc),
        crel6(a, dc, dk),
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
    hide(crel6);
    hide(kend_plan);
    hide(crel_slot);
    hide(kslot);
    let c = dc.tags[t as int];
    lemma_ccode_known(a, dc, t);
    lemma_crel6_get(a, dc, dk, t);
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


/// The end of an exposure slot's own reference: no access, the bookkeeping of a skipped end, and
/// the unprotect of that slot.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_kend_eown(s: KState, c: u8, i: int)
    requires
        !s.lost,
        s.tree_count == 0,
        2 <= i < 6,
        kend_plan(s, c).ends == kbit(i),
    ensures
        kend(s, c).0 == WATCHED_OK,
        kbook(s.w, kend(s, c).1.w),
        kbook(s.t, kend(s, c).1.t),
{
    hide(kend);
    hide(kapply);
    hide(kunprotect);
    hide(kskip_slot);
    hide(kend_acc);
    hide(kend_skip);
    hide(kend_plan);
    let p = kend_plan(s, c);
    assert(kbit(i) & 1u8 == 0u8 && kbit(i) & 2u8 == 0u8) by {
        assert(4u8 & 1u8 == 0u8 && 4u8 & 2u8 == 0u8 && 8u8 & 1u8 == 0u8 && 8u8 & 2u8 == 0u8
            && 16u8 & 1u8 == 0u8 && 16u8 & 2u8 == 0u8 && 32u8 & 1u8 == 0u8 && 32u8 & 2u8 == 0u8)
            by (bit_vector);
    }
    assert(!p.is_w && !p.is_t) by {
        reveal(kend_plan);
    }
    lemma_kend_parts(s, c);
    let s1 = kend_skip(s, c);
    lemma_kend_acc_noapply(s, s1, c);
    let a = kend_acc(s, s1, c);
    lemma_kapply_zero(s1);
    assert(p.ends != 0u8) by {
        assert(kbit(i) != 0u8);
    }
    assert(!(p.below != 0 && p.kind == 1 && p.ends == 0));
    assert(kend(s, c).0 == WATCHED_OK);
    lemma_kend_skip_j(s, c, 0);
    lemma_kend_skip_j(s, c, 1);
    lemma_kunprotect_j(s1, p.ends, 0);
    lemma_kunprotect_j(s1, p.ends, 1);
    reveal(kskip_slot);
    reveal(unprotect_fn);
}

/// The end in the two runs of a live own reference of exposure slot `i`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_csim_end_eown6(a: AbsState, dc: XDrv, dk: XDrv, t: nat, i: int, j: int)
    requires
        cctx(a, dc),
        crel6(a, dc, dk),
        2 <= i < 6,
        t < a.count,
        clive(dk, t),
        kslot(dc.s, i).chosen,
        dc.hold[i] == t,
        kslot_of(dc.s, kbelow(dc.tags[t as int])) == kbit(i),
        0x40u8 <= dc.tags[t as int] < 0x80u8,
        kbelow(dc.tags[t as int]) != 0u8,
        0 <= j < 2,
    ensures
        kend(dc.s, dc.tags[t as int]).0 == WATCHED_OK,
        kend(dk.s, dk.tags[t as int]).0 == WATCHED_OK,
        crel_v(kslot(kend(dc.s, dc.tags[t as int]).1, j), kslot(kend(dk.s, dk.tags[t as int]).1,
            j), clive(dk, dc.hold[j]), dc.hold[j], dk.hold[j]),
{
    hide(kend);
    hide(crel_v);
    hide(cctx);
    hide(crel6);
    hide(kbook);
    hide(crel_slot);
    let c = dc.tags[t as int];
    lemma_crel6_get(a, dc, dk, t);
    assert(dk.tags[t as int] == c);
    lemma_kend_plan_same6(a, dc, dk, t, i);
    lemma_kend_eown(dc.s, c, i);
    lemma_kend_eown(dk.s, c, i);
    assert(crel_slot(dc, dk, j)) by {
        assert(j == 0 || j == 1);
    }
    reveal(crel_slot);
    let x = kslot(dc.s, j);
    let y = kslot(dk.s, j);
    assert(kslot(kend(dc.s, c).1, 0) == kend(dc.s, c).1.w && kslot(kend(dc.s, c).1, 1) == kend(
        dc.s, c).1.t);
    assert(kslot(kend(dk.s, c).1, 0) == kend(dk.s, c).1.w && kslot(kend(dk.s, c).1, 1) == kend(
        dk.s, c).1.t);
    assert(kbook(x, kslot(kend(dc.s, c).1, j)) && kbook(y, kslot(kend(dk.s, c).1, j)));
    lemma_crel_v_kbook(x, y, kslot(kend(dc.s, c).1, j), kslot(kend(dk.s, c).1, j), clive(dk,
        dc.hold[j]), dc.hold[j], dk.hold[j]);
}

/// The protector end of `t` in the two runs, with exposure slots.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_csim_end6(a: AbsState, dc: XDrv, dk: XDrv, t: nat)
    requires
        cctx(a, dc),
        crel6(a, dc, dk),
        cend_r(dk, t).0 == WATCHED_OK,
    ensures
        cend_r(dc, t).0 == WATCHED_OK,
        crel_res6(dc, dk, cend_r(dc, t).1, cend_r(dk, t).1),
{
    hide(kend);
    hide(crel_v);
    hide(cctx);
    hide(crel6);
    hide(crel_slot);
    hide(crel_eslot);
    hide(cend_pre6);
    hide(ekeep);
    lemma_crel6_get(a, dc, dk, t);
    lemma_cctx_get(a, dc);
    if t < dc.tags.len() {
        let c = dc.tags[t as int];
        let ck = dk.tags[t as int];
        lemma_kend_flags(dc.s, c);
        lemma_kend_flags(dk.s, ck);
        let sc = cend_r(dc, t).1;
        let sk = cend_r(dk, t).1;
        assert forall|j: int| 2 <= j < 6 implies ekeep(#[trigger] kslot(dc.s, j), kslot(sc, j))
            && ekeep(kslot(dk.s, j), kslot(sk, j)) by {
            lemma_kend_ekeep(dc.s, c, j);
            lemma_kend_ekeep(dk.s, ck, j);
        }
        lemma_crel_res6_e(dc, dk, sc, sk);
        if 0x40u8 <= c < 0x80u8 {
            let i = lemma_kend_own(a, dc, t);
            if clive(dk, t) {
                if i < 2 {
                    reveal(cend_pre6);
                    assert(cend_pre6(a, dc, dk, t, i));
                    lemma_crel_kend_own_code6(a, dc, dk, t, i);
                    lemma_crel_kend_own_slot6(a, dc, dk, t, i, 0);
                    lemma_crel_kend_own_slot6(a, dc, dk, t, i, 1);
                } else {
                    lemma_csim_end_eown6(a, dc, dk, t, i, 0);
                    lemma_csim_end_eown6(a, dc, dk, t, i, 1);
                }
            } else {
                assert(ck == WATCHED_UNKNOWN_TAG);
                lemma_kend_unknown_tag(dk.s);
                lemma_csim_end_dead_own6(a, dc, dk, t, 0);
                lemma_csim_end_dead_own6(a, dc, dk, t, 1);
            }
        } else {
            lemma_csim_end_noown6(a, dc, dk, t, 0);
            lemma_csim_end_noown6(a, dc, dk, t, 1);
        }
        assert(crel_v(kslot(sc, 0), kslot(sk, 0), clive(dk, dc.hold[0]), dc.hold[0], dk.hold[0]));
        assert(crel_v(kslot(sc, 1), kslot(sk, 1), clive(dk, dc.hold[1]), dc.hold[1], dk.hold[1]));
        reveal(crel_slot);
        assert(crel_slot(XDrv { s: sc, ..dc }, XDrv { s: sk, ..dk }, 0));
        assert(crel_slot(XDrv { s: sc, ..dc }, XDrv { s: sk, ..dk }, 1));
        assert(sc.tree_count == 0 && sk.tree_count == 0 && !sc.lost && !sk.lost);
        assert(sk.expose_slots == sc.expose_slots);
        assert(sk.exposed_values == sc.exposed_values);
        assert(crel_res6(dc, dk, sc, sk));
    } else {
        assert(cend_r(dc, t) == (WATCHED_OK, dc.s));
        assert(cend_r(dk, t) == (WATCHED_OK, dk.s));
        assert(XDrv { s: dc.s, ..dc } == dc);
        assert(XDrv { s: dk.s, ..dk } == dk);
        reveal(crel_slot);
        reveal(crel_eslot);
        assert(crel_res6(dc, dk, dc.s, dk.s));
    }
}

// =============================================================================================
// Retags
// =============================================================================================

/// The plan of a retag with a known parent code, with exposure slots: no wildcard, nothing lost,
/// a known new code.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_cnb_known6(s1: KState, c: u8, g: Retag, chn: u8)
    requires
        c <= 0xCDu8,
        s1.tree_count == 0,
        !s1.lost,
    ensures
        ({
            let pl = cnb_plan(s1, c, g, chn);
            let s2 = cnb_state(s1, c, g, chn);
            &&& !pl.wild && !pl.other && !pl.unknown && !pl.tree_full && !pl.grow
            &&& pl.tree == 0u8
            &&& pl.fresh
            &&& pl.fresh_ref == !pl.is_cell
            &&& pl.is_cell == new_is_cell(g)
            &&& pl.pick_w == (pl.fresh_ref && chn == 0u8 && !s1.w.chosen)
            &&& pl.pick_t == (pl.fresh_ref && chn == 1u8 && !s1.t.chosen && g.is_protected)
            &&& !s2.lost && s2.tree_count == 0 && s2.expose_slots == s1.expose_slots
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

/// The two runs' plans of a retag with the same known parent code `c`, with exposure slots:
/// the same slots filled (the contract run's choice is `cchoice`), the same ancestors and code.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cnb_same6(s1c: KState, s1k: KState, c: u8, g: Retag, chc: u8)
    requires
        c <= 0xCDu8,
        s1c.tree_count == 0 && s1k.tree_count == 0,
        s1k.expose_slots == s1c.expose_slots,
        !s1c.lost && !s1k.lost,
        s1k.exposed_values == s1c.exposed_values,
        !s1c.w.chosen ==> !s1k.w.chosen,
        !s1c.t.chosen ==> !s1k.t.chosen,
        s1k.e1.chosen == s1c.e1.chosen && s1k.e2.chosen == s1c.e2.chosen,
        s1k.e3.chosen == s1c.e3.chosen && s1k.e4.chosen == s1c.e4.chosen,
    ensures
        ({
            let chk = cchoice(s1c, c, g, chc);
            let pc = cnb_plan(s1c, c, g, chc);
            let pk = cnb_plan(s1k, c, g, chk);
            &&& forall|j: int| 0 <= j < 6 ==> #[trigger] kpick(pk, j) == kpick(pc, j)
            &&& pk.picked == pc.picked
            &&& pk.anc == pc.anc && pk.tree == pc.tree && pk.interior == pc.interior
            &&& cnb_tag(s1k, c, g, chk) == cnb_tag(s1c, c, g, chc)
        }),
{
    let chk = cchoice(s1c, c, g, chc);
    let pc = cnb_plan(s1c, c, g, chc);
    let pk = cnb_plan(s1k, c, g, chk);
    lemma_cnb_known6(s1c, c, g, chc);
    lemma_cnb_known6(s1k, c, g, chk);
    lemma_m6_bit6(pc.pick_w, pc.pick_t, pc.pick_e1, pc.pick_e2, pc.pick_e3, pc.pick_e4);
    lemma_cpicked6(pc);
    if pc.picked != 0u8 {
        assert(chk == chc);
    } else {
        assert(chk == 6u8);
        assert(!pc.pick_w && !pc.pick_t && !pc.pick_e1 && !pc.pick_e2 && !pc.pick_e3
            && !pc.pick_e4);
    }
    assert(pk.pick_w == pc.pick_w && pk.pick_t == pc.pick_t && pk.pick_e1 == pc.pick_e1);
    assert(pk.pick_e2 == pc.pick_e2 && pk.pick_e3 == pc.pick_e3 && pk.pick_e4 == pc.pick_e4);
    assert(pk.picked == pc.picked);
}

/// A plan picks a slot iff its mask of picks is not empty.
pub proof fn lemma_cpicked6(pl: KNbPlan)
    requires
        pl.picked == m6(pl.pick_w, pl.pick_t, pl.pick_e1, pl.pick_e2, pl.pick_e3, pl.pick_e4),
    ensures
        (pl.picked == 0u8) == (!pl.pick_w && !pl.pick_t && !pl.pick_e1 && !pl.pick_e2
            && !pl.pick_e3 && !pl.pick_e4),
{
    assert(m6(false, false, false, false, false, false) == 0u8) by (compute);
    lemma_m6_bit6(pl.pick_w, pl.pick_t, pl.pick_e1, pl.pick_e2, pl.pick_e3, pl.pick_e4);
    assert forall|j: int| 0 <= j < 6 implies ((pl.picked & #[trigger] kbit(j) != 0u8) == kpick(pl,
        j)) by {
        lemma_m6_kbit(pl.pick_w, pl.pick_t, pl.pick_e1, pl.pick_e2, pl.pick_e3, pl.pick_e4, j);
    }
    if pl.picked == 0u8 {
        assert forall|j: int| 0 <= j < 6 implies !kpick(pl, j) by {
            lemma_kbit_nonzero(pl.picked, j);
        }
        assert(!kpick(pl, 0) && !kpick(pl, 1) && !kpick(pl, 2) && !kpick(pl, 3) && !kpick(pl, 4)
            && !kpick(pl, 5));
    }
}

/// The exposure slots' filling, from `crel_res6`.
pub proof fn lemma_crel_res6_echosen(dc: XDrv, dk: XDrv, s1c: KState, s1k: KState)
    requires
        crel_res6(dc, dk, s1c, s1k),
    ensures
        s1k.e1.chosen == s1c.e1.chosen && s1k.e2.chosen == s1c.e2.chosen,
        s1k.e3.chosen == s1c.e3.chosen && s1k.e4.chosen == s1c.e4.chosen,
{
    hide(crel_slot);
    assert(crel_eslot(XDrv { s: s1c, ..dc }, XDrv { s: s1k, ..dk }, 2));
    assert(crel_eslot(XDrv { s: s1c, ..dc }, XDrv { s: s1k, ..dk }, 3));
    assert(crel_eslot(XDrv { s: s1c, ..dc }, XDrv { s: s1k, ..dk }, 4));
    assert(crel_eslot(XDrv { s: s1c, ..dc }, XDrv { s: s1k, ..dk }, 5));
}

/// A plan that fills no exposure slot.
pub open spec fn cnoe(pl: KNbPlan) -> bool {
    !pl.pick_e1 && !pl.pick_e2 && !pl.pick_e3 && !pl.pick_e4
}

/// A slot a retag fills: filled, with the plan's ancestors, not exposed; one it does not fill
/// keeps its filling, ancestors and exposure.
pub proof fn lemma_fill_e(x: WatchedSlot, pick: bool, anc: u8, tree: u8, covers: bool,
    interior: bool, is_shared: bool, is_protected: bool, is_strong: bool, aw: bool)
    ensures
        ({
            let x2 = fill_fn(x, pick, anc, tree, covers, interior, is_shared, is_protected,
                is_strong, aw);
            &&& pick ==> x2.chosen && x2.anc == anc && !x2.exposed
            &&& !pick ==> ekeep(x, x2)
        }),
{
    reveal(fill_fn);
}

/// Slot `j` after a retag whose parent both runs know (code `c`).
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_cnb_slot_known6(dc: XDrv, dk: XDrv, s1c: KState, s1k: KState, c: u8, p: TPtr,
    g: Retag, chc: u8, j: int)
    requires
        crel_res6(dc, dk, s1c, s1k),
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
    hide(crel_res6);
    hide(clive);
    hide(crel_eslot);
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
        reveal(crel_res6);
    }
    assert(crel_slot(XDrv { s: s1c, ..dc }, XDrv { s: s1k, ..dk }, 1)) by {
        reveal(crel_res6);
    }
    assert(s1c.tree_count == 0 && s1k.tree_count == 0 && s1k.expose_slots == s1c.expose_slots
        && !s1c.lost && !s1k.lost && s1k.exposed_values == s1c.exposed_values) by {
        reveal(crel_res6);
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
    lemma_crel_res6_echosen(dc, dk, s1c, s1k);
    lemma_cnb_same6(s1c, s1k, c, g, chc);
    lemma_cnb_known6(s1c, c, g, chc);
    lemma_cnb_known6(s1k, c, g, chk);
    lemma_knb_slot_j(s1c, c, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        g.is_strong, chc, true, j);
    lemma_knb_slot_j(s1k, c, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        g.is_strong, chk, true, j);
    assert(pk.is_cell == pc.is_cell);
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
#[verifier::rlimit(80)]
pub proof fn lemma_cnb_slot_unknown6(dc: XDrv, dk: XDrv, s1c: KState, s1k: KState, c: u8, p: TPtr,
    g: Retag, chc: u8, chk: u8, j: int)
    requires
        crel_res6(dc, dk, s1c, s1k),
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
    hide(crel_res6);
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
        reveal(crel_res6);
        assert(j == 0 || j == 1);
    }
    assert(s1c.tree_count == 0 && s1k.tree_count == 0 && s1k.expose_slots == s1c.expose_slots
        && !s1c.lost && !s1k.lost) by {
        reveal(crel_res6);
    }
    assert(crel_v(x, y, live, dc.hold[j], dk.hold[j]));
    lemma_cnb_unknown(s1k, g, chk);
    if c == u {
        lemma_cnb_unknown(s1c, g, chc);
    } else {
        lemma_cnb_known6(s1c, c, g, chc);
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
pub proof fn lemma_cnb_tags6(a: AbsState, b: AbsState, dc: XDrv, dk: XDrv, s1c: KState,
    s1k: KState, c: u8, ck: u8, p: TPtr, g: Retag, chc: u8, chk: u8)
    requires
        crel6(a, dc, dk),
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

/// The facts of a retag in the two runs, after the read (`s1c`, `s1k`; `b` the tree after the
/// read): the parent codes `c` and `ck`, the choices `chc` and `chk`.
pub open spec fn cnb_pre6(a: AbsState, b: AbsState, dc: XDrv, dk: XDrv, s1c: KState, s1k: KState,
    c: u8, ck: u8, p: TPtr, g: Retag, chc: u8, chk: u8) -> bool {
    &&& cctx(a, dc)
    &&& crel6(a, dc, dk)
    &&& crel_res6(dc, dk, s1c, s1k)
    &&& forall|j: int| 0 <= j < 6 && #[trigger] kslot(s1c, j).chosen ==> kslot(dc.s, j).chosen
    &&& ti(b) && b.count == a.count
    &&& forall|y: nat| y < a.count ==> #[trigger] b.nodes[y].ancestors == a.nodes[y].ancestors
    &&& !(p is Int)
    &&& c == xtag(dc, p)
    &&& ck == xtag(dk, p) || ck == WATCHED_UNKNOWN_TAG
    &&& ck == WATCHED_UNKNOWN_TAG ==> !(g.covers && !new_is_cell(g))
    &&& ck != WATCHED_UNKNOWN_TAG ==> chk == cchoice(s1c, c, g, chc)
    &&& ck == WATCHED_UNKNOWN_TAG ==> cnoe(cnb_plan(s1c, c, g, chc))
}

/// What the slot lemmas of a retag need.
pub proof fn lemma_cnb_pre6_get(a: AbsState, b: AbsState, dc: XDrv, dk: XDrv, s1c: KState,
    s1k: KState, c: u8, ck: u8, p: TPtr, g: Retag, chc: u8, chk: u8)
    requires
        cnb_pre6(a, b, dc, dk, s1c, s1k, c, ck, p, g, chc, chk),
    ensures
        dk.tags.len() == dc.tags.len(),
        dc.tags.len() == a.count,
        kslot(s1c, 0).chosen ==> dc.hold[0] < dc.tags.len(),
        kslot(s1c, 1).chosen ==> dc.hold[1] < dc.tags.len(),
        forall|j: int| 0 <= j < 6 && #[trigger] kslot(s1c, j).chosen ==> dc.hold[j]
            < dc.tags.len(),
        ck != WATCHED_UNKNOWN_TAG ==> ck == c && c <= 0xCDu8 && p is Tag && p->Tag_0
            < dk.tags.len() && clive(dk, p->Tag_0) && xadds(dc, p, g),
        c <= 0xCDu8 || c == WATCHED_UNKNOWN_TAG,
        c != WATCHED_UNKNOWN_TAG ==> xadds(dc, p, g),
{
    hide(crel_slot);
    hide(crel_res6);
    lemma_cctx_get(a, dc);
    lemma_crel6_get(a, dc, dk, 0);
    match p {
        TPtr::Tag(q) => {
            if q < dc.tags.len() {
                lemma_crel6_get(a, dc, dk, q);
                lemma_ccode_known(a, dc, q);
            }
        },
        _ => {},
    }
}

/// `crel` after a retag.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_csim_nb6(a: AbsState, b: AbsState, dc: XDrv, dk: XDrv, s1c: KState,
    s1k: KState, c: u8, ck: u8, p: TPtr, g: Retag, chc: u8, chk: u8)
    requires
        cnb_pre6(a, b, dc, dk, s1c, s1k, c, ck, p, g, chc, chk),
    ensures
        crel6(tree_new_tag(b, p, g), cnew(chc, dc, c, p, g, s1c), cnew(chk, dk, ck, p, g, s1k)),
{
    hide(cnew);
    hide(knb_tag);
    hide(knb_plan);
    hide(knb_state);
    hide(crel_slot);
    hide(crel_v);
    hide(cctx);
    hide(crel_res6);
    hide(cchoice);
    let dc2 = cnew(chc, dc, c, p, g, s1c);
    let dk2 = cnew(chk, dk, ck, p, g, s1k);
    let a2 = tree_new_tag(b, p, g);
    lemma_cnew_parts(chc, dc, c, p, g, s1c);
    lemma_cnew_parts(chk, dk, ck, p, g, s1k);
    lemma_cnb_pre6_get(a, b, dc, dk, s1c, s1k, c, ck, p, g, chc, chk);
    assert(s1c.tree_count == 0 && s1k.tree_count == 0 && s1k.expose_slots == s1c.expose_slots
        && !s1c.lost && !s1k.lost && s1k.exposed_values == s1c.exposed_values) by {
        reveal(crel_res6);
    }
    if ck != WATCHED_UNKNOWN_TAG {
        reveal(cchoice);
        assert(!s1c.w.chosen ==> !s1k.w.chosen) by {
            reveal(crel_res6);
            reveal(crel_slot);
            reveal(crel_v);
        }
        assert(!s1c.t.chosen ==> !s1k.t.chosen) by {
            reveal(crel_res6);
            reveal(crel_slot);
            reveal(crel_v);
        }
        lemma_crel_res6_echosen(dc, dk, s1c, s1k);
        lemma_cnb_same6(s1c, s1k, c, g, chc);
        lemma_cnb_known6(s1c, c, g, chc);
        lemma_cnb_known6(s1k, c, g, chk);
        lemma_cnb_slot_known6(dc, dk, s1c, s1k, c, p, g, chc, 0);
        lemma_cnb_slot_known6(dc, dk, s1c, s1k, c, p, g, chc, 1);
    } else {
        lemma_cnb_unknown(s1k, g, chk);
        if c == WATCHED_UNKNOWN_TAG {
            lemma_cnb_unknown(s1c, g, chc);
        } else {
            lemma_cnb_known6(s1c, c, g, chc);
        }
        lemma_cnb_slot_unknown6(dc, dk, s1c, s1k, c, p, g, chc, chk, 0);
        lemma_cnb_slot_unknown6(dc, dk, s1c, s1k, c, p, g, chc, chk, 1);
    }
    lemma_cnb_tags6(a, b, dc, dk, s1c, s1k, c, ck, p, g, chc, chk);
    assert(s1k.cell & 3u8 == 0u8) by {
        reveal(crel_res6);
    }
    lemma_cnb_cell3(s1k, ck, g, chk);
    assert forall|j: int| 2 <= j < 6 implies #[trigger] crel_eslot(dc2, dk2, j) by {
        lemma_cnb_e6(a, b, dc, dk, s1c, s1k, c, ck, p, g, chc, chk, j);
    }
    reveal(crel_slot);
    assert(crel6(a2, dc2, dk2));
}

/// An exposure slot filled alike in the two runs, or by neither.
pub proof fn lemma_crel_e_fill(x: WatchedSlot, y: WatchedSlot, pick: bool, ancc: u8, anck: u8,
    tc: u8, tk: u8, covers: bool, ic: bool, ik: bool, is_shared: bool, is_protected: bool,
    is_strong: bool, awc: bool, awk: bool, live: bool, live2: bool, hc: nat, hk: nat, n: nat)
    requires
        crel_e(x, y, live, hc, hk),
        pick ==> live2 && ancc == anck,
        !pick && x.chosen ==> live2 == live,
    ensures
        crel_e(fill_fn(x, pick, ancc, tc, covers, ic, is_shared, is_protected, is_strong, awc),
            fill_fn(y, pick, anck, tk, covers, ik, is_shared, is_protected, is_strong, awk), live2,
            if pick { n } else { hc }, if pick { n } else { hk }),
{
    reveal(fill_fn);
}

/// `lemma_crel_e_fill` without a pick, where the two fills may differ in their arguments.
pub proof fn lemma_crel_e_nofill(x: WatchedSlot, y: WatchedSlot, ancc: u8, anck: u8, tc: u8,
    tk: u8, cc: bool, ck: bool, ic: bool, ik: bool, shc: bool, shk: bool, prc: bool, prk: bool,
    is_strong: bool, awc: bool, awk: bool, live: bool, live2: bool, hc: nat, hk: nat)
    requires
        crel_e(x, y, live, hc, hk),
        x.chosen ==> live2 == live,
    ensures
        crel_e(fill_fn(x, false, ancc, tc, cc, ic, shc, prc, is_strong, awc),
            fill_fn(y, false, anck, tk, ck, ik, shk, prk, is_strong, awk), live2, hc, hk),
{
    reveal(fill_fn);
}

/// Exposure slot `j` after a retag whose parent both runs know.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cnb_e6_known(dc: XDrv, dk: XDrv, s1c: KState, s1k: KState, c: u8, p: TPtr,
    g: Retag, chc: u8, j: int)
    requires
        crel_res6(dc, dk, s1c, s1k),
        dk.tags.len() == dc.tags.len(),
        kslot(s1c, j).chosen ==> dc.hold[j] < dc.tags.len(),
        c <= 0xCDu8,
        xadds(dc, p, g),
        2 <= j < 6,
    ensures
        crel_eslot(cnew(chc, dc, c, p, g, s1c), cnew(cchoice(s1c, c, g, chc), dk, c, p, g, s1k), j),
{
    hide(cnew);
    hide(knb_tag);
    hide(knb_plan);
    hide(knb_state);
    hide(crel_slot);
    hide(crel_v);
    hide(crel_res6);
    hide(cchoice);
    hide(clive);
    hide(crel_e);
    hide(crel_eslot);
    let chk = cchoice(s1c, c, g, chc);
    let dc2 = cnew(chc, dc, c, p, g, s1c);
    let dk2 = cnew(chk, dk, c, p, g, s1k);
    lemma_cnew_parts(chc, dc, c, p, g, s1c);
    lemma_cnew_parts(chk, dk, c, p, g, s1k);
    let n = dc.tags.len() as nat;
    let pc = cnb_plan(s1c, c, g, chc);
    let pk = cnb_plan(s1k, c, g, chk);
    let x = kslot(s1c, j);
    let y = kslot(s1k, j);
    let live = clive(dk, dc.hold[j]);
    assert(crel_e(x, y, live, dc.hold[j], dk.hold[j]) && s1c.tree_count == 0 && s1k.tree_count
        == 0 && !s1c.lost && !s1k.lost && s1k.expose_slots == s1c.expose_slots
        && s1k.exposed_values == s1c.exposed_values) by {
        reveal(crel_res6);
        reveal(clive);
        reveal(crel_eslot);
        assert(crel_eslot(XDrv { s: s1c, ..dc }, XDrv { s: s1k, ..dk }, j));
    }
    assert((!s1c.w.chosen ==> !s1k.w.chosen) && (!s1c.t.chosen ==> !s1k.t.chosen)) by {
        reveal(crel_res6);
        reveal(crel_slot);
        reveal(crel_v);
        reveal(clive);
    }
    lemma_crel_res6_echosen(dc, dk, s1c, s1k);
    lemma_cnb_same6(s1c, s1k, c, g, chc);
    lemma_cnb_known6(s1c, c, g, chc);
    lemma_cnb_known6(s1k, c, g, chk);
    lemma_knb_slot_j(s1c, c, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        g.is_strong, chc, true, j);
    lemma_knb_slot_j(s1k, c, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        g.is_strong, chk, true, j);
    assert(pk.is_cell == pc.is_cell);
    let pick = kpick(pc, j);
    assert(kpick(pk, j) == pick);
    let hc2 = dc2.hold[j];
    let live2 = clive(dk2, hc2);
    assert(xadds(dk, p, g));
    assert(pick ==> live2) by {
        reveal(clive);
        if pick {
            assert(hc2 == n);
            assert(dk2.tags[n as int] == cnb_tag(s1k, c, g, chk));
        }
    }
    assert(!pick && x.chosen ==> live2 == live) by {
        reveal(clive);
        if !pick && x.chosen {
            assert(hc2 == dc.hold[j]);
            assert(dk2.tags[dc.hold[j] as int] == dk.tags[dc.hold[j] as int]);
        }
    }
    lemma_crel_e_fill(x, y, pick, pc.anc, pk.anc, pc.tree, pk.tree, g.covers && !pc.is_cell,
        pc.interior, pk.interior, g.is_shared && !pc.is_cell, g.is_protected && !pc.is_cell,
        g.is_strong, s1c.any_write, s1k.any_write, live, live2, dc.hold[j], dk.hold[j], n);
    reveal(crel_eslot);
}

/// Exposure slot `j` after a retag whose parent the contract run does not know (the unrolled
/// run fills no exposure slot then).
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cnb_e6_unknown(dc: XDrv, dk: XDrv, s1c: KState, s1k: KState, c: u8, p: TPtr,
    g: Retag, chc: u8, chk: u8, j: int)
    requires
        crel_res6(dc, dk, s1c, s1k),
        dk.tags.len() == dc.tags.len(),
        kslot(s1c, j).chosen ==> dc.hold[j] < dc.tags.len(),
        cnoe(cnb_plan(s1c, c, g, chc)),
        2 <= j < 6,
    ensures
        crel_eslot(cnew(chc, dc, c, p, g, s1c), cnew(chk, dk, WATCHED_UNKNOWN_TAG, p, g, s1k), j),
{
    hide(cnew);
    hide(knb_tag);
    hide(knb_plan);
    hide(knb_state);
    hide(crel_slot);
    hide(crel_v);
    hide(crel_res6);
    hide(clive);
    hide(crel_e);
    hide(crel_eslot);
    let u = WATCHED_UNKNOWN_TAG;
    let dc2 = cnew(chc, dc, c, p, g, s1c);
    let dk2 = cnew(chk, dk, u, p, g, s1k);
    lemma_cnew_parts(chc, dc, c, p, g, s1c);
    lemma_cnew_parts(chk, dk, u, p, g, s1k);
    let pc = cnb_plan(s1c, c, g, chc);
    let pk = cnb_plan(s1k, u, g, chk);
    let x = kslot(s1c, j);
    let y = kslot(s1k, j);
    let live = clive(dk, dc.hold[j]);
    assert(crel_e(x, y, live, dc.hold[j], dk.hold[j]) && s1k.tree_count == 0 && !s1k.lost) by {
        reveal(crel_res6);
        reveal(clive);
        reveal(crel_eslot);
        assert(crel_eslot(XDrv { s: s1c, ..dc }, XDrv { s: s1k, ..dk }, j));
    }
    lemma_cnb_unknown(s1k, g, chk);
    lemma_knb_slot_j(s1c, c, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        g.is_strong, chc, true, j);
    lemma_knb_slot_j(s1k, u, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        g.is_strong, chk, true, j);
    assert(!kpick(pc, j) && !kpick(pk, j));
    let hc2 = dc2.hold[j];
    let live2 = clive(dk2, hc2);
    assert(x.chosen ==> live2 == live) by {
        reveal(clive);
        if x.chosen {
            assert(hc2 == dc.hold[j]);
            assert(dk2.tags[dc.hold[j] as int] == dk.tags[dc.hold[j] as int]);
        }
    }
    lemma_crel_e_nofill(x, y, pc.anc, pk.anc, pc.tree, pk.tree, g.covers && !pc.is_cell,
        g.covers && !pk.is_cell, pc.interior, pk.interior, g.is_shared && !pc.is_cell,
        g.is_shared && !pk.is_cell, g.is_protected && !pc.is_cell, g.is_protected && !pk.is_cell,
        g.is_strong, s1c.any_write, s1k.any_write, live, live2, dc.hold[j], dk.hold[j]);
    reveal(crel_eslot);
}

/// Exposure slot `j` after a retag.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_cnb_e6(a: AbsState, b: AbsState, dc: XDrv, dk: XDrv, s1c: KState, s1k: KState,
    c: u8, ck: u8, p: TPtr, g: Retag, chc: u8, chk: u8, j: int)
    requires
        cnb_pre6(a, b, dc, dk, s1c, s1k, c, ck, p, g, chc, chk),
        2 <= j < 6,
    ensures
        crel_eslot(cnew(chc, dc, c, p, g, s1c), cnew(chk, dk, ck, p, g, s1k), j),
{
    hide(cnew);
    hide(cnb_pre6);
    hide(crel_res6);
    hide(crel_eslot);
    hide(cchoice);
    lemma_cnb_pre6_get(a, b, dc, dk, s1c, s1k, c, ck, p, g, chc, chk);
    assert(crel_res6(dc, dk, s1c, s1k)) by {
        reveal(cnb_pre6);
    }
    if ck != WATCHED_UNKNOWN_TAG {
        assert(chk == cchoice(s1c, c, g, chc)) by {
            reveal(cnb_pre6);
        }
        lemma_cnb_e6_known(dc, dk, s1c, s1k, c, p, g, chc, j);
    } else {
        assert(cnoe(cnb_plan(s1c, c, g, chc))) by {
            reveal(cnb_pre6);
        }
        lemma_cnb_e6_unknown(dc, dk, s1c, s1k, c, p, g, chc, chk, j);
    }
}

// =============================================================================================
// The events of the two runs
// =============================================================================================

/// `crel6` gives `crel_res6` of the states themselves.
pub proof fn lemma_crel_res6_refl(a: AbsState, dc: XDrv, dk: XDrv)
    requires
        crel6(a, dc, dk),
    ensures
        crel_res6(dc, dk, dc.s, dk.s),
{
    hide(crel_slot);
    hide(crel_eslot);
    assert(XDrv { s: dc.s, ..dc } == dc);
    assert(XDrv { s: dk.s, ..dk } == dk);
}

/// The facts every event lemma takes.
pub open spec fn cev_pre6(ch: spec_fn(nat) -> u8, chk: spec_fn(nat) -> u8, a: AbsState, dc: XDrv,
    dk: XDrv, ev: TEv, rs: bool, codec: u8, dc2: XDrv, codek: u8, dk2: XDrv) -> bool {
    &&& cctx(a, dc)
    &&& crel6(a, dc, dk)
    &&& no_int_ev(ev)
    &&& xstep(ch, dc, ev, codec, dc2)
    &&& cstep(chk, dk, ev, rs, codek, dk2)
    &&& codek == WATCHED_OK
    &&& ev is Retag && xadds(dc, ev->Retag_0, ev->Retag_1) ==> chk(dc.tags.len() as nat)
        == cchoice(cread(dc.s, xtag(dc, ev->Retag_0), ev->Retag_1).1, xtag(dc, ev->Retag_0),
        ev->Retag_1, ch(dc.tags.len() as nat))
    &&& ev is Retag && cptag(dk, ev->Retag_0, rs) == WATCHED_UNKNOWN_TAG ==> cnoe(cnb_plan(cread(
        dc.s, xtag(dc, ev->Retag_0), ev->Retag_1).1, xtag(dc, ev->Retag_0), ev->Retag_1, ch(
        dc.tags.len() as nat)))
    &&& ev is Expose ==> cptag(dk, ev->Expose_0, rs) == xtag(dc, ev->Expose_0)
}

/// What an event lemma gives.
pub open spec fn cev_post6(a: AbsState, dc: XDrv, dk: XDrv, ev: TEv, codec: u8, dc2: XDrv,
    dk2: XDrv) -> bool {
    &&& codec == WATCHED_OK
    &&& tree_step(a, ev) is Ok ==> crel6(tree_step(a, ev)->Ok_0, dc2, dk2)
    &&& dk.tags.len() <= dk2.tags.len()
    &&& forall|q: int| 0 <= q < dk.tags.len() ==> #[trigger] dk2.tags[q] == dk.tags[q]
}

/// An event that is not a retag changes only the code's states (and, for the tree, only
/// permissions).
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_csim_plain_post6(a: AbsState, dc: XDrv, dk: XDrv, ev: TEv, sc: KState,
    sk: KState)
    requires
        cctx(a, dc),
        crel6(a, dc, dk),
        !(ev is Retag),
        crel_res6(dc, dk, sc, sk),
    ensures
        cev_post6(a, dc, dk, ev, WATCHED_OK, XDrv { s: sc, ..dc }, XDrv { s: sk, ..dk }),
{
    hide(crel6);
    hide(cctx);
    hide(crel_res6);
    lemma_cctx_get(a, dc);
    if tree_step(a, ev) is Ok {
        lemma_step_anc(a, ev);
        lemma_crel6_state(a, tree_step(a, ev)->Ok_0, dc, dk, sc, sk);
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_csim_ev_access6(ch: spec_fn(nat) -> u8, chk: spec_fn(nat) -> u8, a: AbsState,
    dc: XDrv, dk: XDrv, ev: TEv, rs: bool, codec: u8, dc2: XDrv, codek: u8, dk2: XDrv)
    requires
        cev_pre6(ch, chk, a, dc, dk, ev, rs, codec, dc2, codek, dk2),
        ev is Access,
    ensures
        cev_post6(a, dc, dk, ev, codec, dc2, dk2),
{
    hide(kaccess);
    hide(crel6);
    hide(cctx);
    hide(crel_res6);
    hide(cev_post6);
    let p = ev->Access_0;
    let wr = ev->Access_1;
    lemma_cstep_plain(chk, dk, ev, rs, codek, dk2);
    let ck = cptag(dk, p, rs);
    lemma_csim_access6(a, dc, dk, p, wr, ck);
    lemma_csim_plain_post6(a, dc, dk, ev, kaccess(dc.s, xtag(dc, p), wr, true).1, kaccess(dk.s, ck,
        wr, true).1);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_csim_ev_dealloc6(ch: spec_fn(nat) -> u8, chk: spec_fn(nat) -> u8, a: AbsState,
    dc: XDrv, dk: XDrv, ev: TEv, rs: bool, codec: u8, dc2: XDrv, codek: u8, dk2: XDrv)
    requires
        cev_pre6(ch, chk, a, dc, dk, ev, rs, codec, dc2, codek, dk2),
        ev is Dealloc,
    ensures
        cev_post6(a, dc, dk, ev, codec, dc2, dk2),
{
    hide(kdealloc);
    hide(crel6);
    hide(cctx);
    hide(crel_res6);
    hide(cev_post6);
    let p = ev->Dealloc_0;
    lemma_cstep_plain(chk, dk, ev, rs, codek, dk2);
    let ck = cptag(dk, p, rs);
    lemma_csim_dealloc6(a, dc, dk, p, ck);
    lemma_csim_plain_post6(a, dc, dk, ev, kdealloc(dc.s, xtag(dc, p), true).1, kdealloc(dk.s, ck,
        true).1);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_csim_ev_expose6(ch: spec_fn(nat) -> u8, chk: spec_fn(nat) -> u8, a: AbsState,
    dc: XDrv, dk: XDrv, ev: TEv, rs: bool, codec: u8, dc2: XDrv, codek: u8, dk2: XDrv)
    requires
        cev_pre6(ch, chk, a, dc, dk, ev, rs, codec, dc2, codek, dk2),
        ev is Expose,
    ensures
        cev_post6(a, dc, dk, ev, codec, dc2, dk2),
{
    hide(kexpose);
    hide(crel6);
    hide(cctx);
    hide(crel_res6);
    hide(cev_post6);
    let p = ev->Expose_0;
    lemma_cstep_plain(chk, dk, ev, rs, codek, dk2);
    let ck = cptag(dk, p, rs);
    assert(ck == xtag(dc, p));
    lemma_csim_expose6(a, dc, dk, ck);
    lemma_csim_plain_post6(a, dc, dk, ev, kexpose(dc.s, xtag(dc, p), true).1, kexpose(dk.s, ck,
        true).1);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_csim_ev_end6(ch: spec_fn(nat) -> u8, chk: spec_fn(nat) -> u8, a: AbsState,
    dc: XDrv, dk: XDrv, ev: TEv, rs: bool, codec: u8, dc2: XDrv, codek: u8, dk2: XDrv)
    requires
        cev_pre6(ch, chk, a, dc, dk, ev, rs, codec, dc2, codek, dk2),
        ev is EndProt,
    ensures
        cev_post6(a, dc, dk, ev, codec, dc2, dk2),
{
    hide(kend);
    hide(crel6);
    hide(cctx);
    hide(crel_res6);
    hide(cev_post6);
    let t = ev->EndProt_0;
    lemma_cstep_plain(chk, dk, ev, rs, codek, dk2);
    lemma_csim_end6(a, dc, dk, t);
    if t >= dc.tags.len() {
        assert(dc2 == XDrv { s: dc.s, ..dc });
    }
    lemma_csim_plain_post6(a, dc, dk, ev, cend_r(dc, t).1, cend_r(dk, t).1);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_csim_ev_retag6(ch: spec_fn(nat) -> u8, chk: spec_fn(nat) -> u8, a: AbsState,
    dc: XDrv, dk: XDrv, ev: TEv, rs: bool, codec: u8, dc2: XDrv, codek: u8, dk2: XDrv)
    requires
        cev_pre6(ch, chk, a, dc, dk, ev, rs, codec, dc2, codek, dk2),
        ev is Retag,
    ensures
        cev_post6(a, dc, dk, ev, codec, dc2, dk2),
{
    hide(kaccess);
    hide(crel6);
    hide(cctx);
    hide(crel_res6);
    hide(cnew);
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(cchoice);
    hide(cnb_pre6);
    hide(tree_access);
    let p = ev->Retag_0;
    let g = ev->Retag_1;
    let n = dc.tags.len() as nat;
    lemma_crel6_get(a, dc, dk, 0);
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
        lemma_csim_access6(a, dc, dk, p, false, ck);
        lemma_kaccess_known_keep(dc.s, c, false, 0);
        lemma_kaccess_known_keep(dc.s, c, false, 1);
    } else {
        lemma_crel_res6_refl(a, dc, dk);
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
        assert forall|j: int| 0 <= j < 6 && #[trigger] kslot(rc.1, j).chosen implies kslot(dc.s,
            j).chosen by {
            if rd {
                lemma_kaccess_known_keep(dc.s, c, false, j);
            }
        }
        assert(crel_res6(dc, dk, rc.1, rk.1));
        assert(ck == WATCHED_UNKNOWN_TAG ==> cnoe(cnb_plan(rc.1, c, g, ch(n))));
        assert(ck == WATCHED_UNKNOWN_TAG ==> !rd);
        assert(ck != WATCHED_UNKNOWN_TAG ==> xadds(dc, p, g));
        assert(ck != WATCHED_UNKNOWN_TAG ==> chk(n) == cchoice(rc.1, c, g, ch(n)));
        assert(ev == TEv::Retag(p, g));
        assert(!(p is Int));
        assert(ti(b) && b.count == a.count);
        assert(forall|y: nat| y < a.count ==> #[trigger] b.nodes[y].ancestors
            == a.nodes[y].ancestors);
        assert(cctx(a, dc) && crel6(a, dc, dk));
        assert(cnb_pre6(a, b, dc, dk, rc.1, rk.1, c, ck, p, g, ch(n), chk(n))) by {
            reveal(cnb_pre6);
        }
        lemma_csim_nb6(a, b, dc, dk, rc.1, rk.1, c, ck, p, g, ch(n), chk(n));
    }
}

/// One event of the two runs: the contract run's `OK` gives the unrolled run's, and, when the
/// tree accepts the event, the two states stay related.
pub proof fn lemma_csim_step6(ch: spec_fn(nat) -> u8, chk: spec_fn(nat) -> u8, a: AbsState,
    dc: XDrv, dk: XDrv, ev: TEv, rs: bool, codec: u8, dc2: XDrv, codek: u8, dk2: XDrv)
    requires
        cev_pre6(ch, chk, a, dc, dk, ev, rs, codec, dc2, codek, dk2),
    ensures
        cev_post6(a, dc, dk, ev, codec, dc2, dk2),
{
    hide(cev_pre6);
    hide(cev_post6);
    match ev {
        TEv::Access(_, _) => lemma_csim_ev_access6(ch, chk, a, dc, dk, ev, rs, codec, dc2, codek,
            dk2),
        TEv::Dealloc(_) => lemma_csim_ev_dealloc6(ch, chk, a, dc, dk, ev, rs, codec, dc2, codek,
            dk2),
        TEv::Expose(_) => lemma_csim_ev_expose6(ch, chk, a, dc, dk, ev, rs, codec, dc2, codek,
            dk2),
        TEv::EndProt(_) => lemma_csim_ev_end6(ch, chk, a, dc, dk, ev, rs, codec, dc2, codek, dk2),
        TEv::Retag(_, _) => lemma_csim_ev_retag6(ch, chk, a, dc, dk, ev, rs, codec, dc2, codek,
            dk2),
    }
}

} // verus!
