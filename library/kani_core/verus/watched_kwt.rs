// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Two instances that watch the same tags in `W` and `T` but differ in their exposure slots
//! (one without, `k = 0`, on the run; one with, on the virtual run of `watched_kvirt.rs`): their
//! `W` and `T` take the same steps and their verdicts are the same (`lemma_cwt_run`). An
//! exposure slot reports nothing and changes no access's effect on `W` and `T`.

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
use crate::watched_kcontractr::*;
use crate::watched_kvirt::*;
use crate::watched_kcontract6::*;
use crate::watched_kcompose::{lemma_kend_parts, lemma_m6_bit6, kpick};

verus! {

/// The permission fields of a slot (all but its ancestors' exposure-slot bits and its
/// bookkeeping).
pub open spec fn wtp(x: WatchedSlot, y: WatchedSlot) -> bool {
    &&& x.valid == y.valid && x.active == y.active && x.frozen == y.frozen
    &&& x.conflicted == y.conflicted && x.initialized == y.initialized
    &&& x.protected == y.protected && x.strong == y.strong && x.interior == y.interior
    &&& x.tree == y.tree
}

pub open spec fn cwt_slot(x: WatchedSlot, y: WatchedSlot, h0: nat, h1: nat) -> bool {
    &&& y.chosen == x.chosen
    &&& wtp(x, y)
    &&& x.chosen ==> h1 == h0
}

/// `W` and `T` of the two runs: the same tags and the same permissions.
pub open spec fn cwt(d0: XDrv, d1: XDrv) -> bool {
    &&& d1.tags.len() == d0.tags.len()
    &&& cwt_slot(d0.s.w, d1.s.w, d0.hold[0], d1.hold[0])
    &&& cwt_slot(d0.s.t, d1.s.t, d0.hold[1], d1.hold[1])
    &&& d1.s.any_write == d0.s.any_write
}

/// Slot `j` ends with the protector of `t` exactly if it holds `t`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_kends_holds(a: AbsState, d: XDrv, t: nat, j: int)
    requires
        xrel(a, d),
        all_main(a),
        t < a.count,
        0 <= j < 6,
    ensures
        (kend_plan(d.s, d.tags[t as int]).ends & kbit(j) != 0u8) == (kslot(d.s, j).chosen
            && d.hold[j] == t),
{
    hide(kslot_of);
    let c = d.tags[t as int];
    lemma_xstr_get(a, d);
    lemma_kbit_nonzero(0u8, j);
    if 0x40u8 <= c < 0x80u8 {
        let i = lemma_kend_own(a, d, t);
        lemma_kend_plan_own(d.s, c, i);
    } else {
        assert(c >> 6u8 != 1u8 || kbelow(c) == 0u8) by {
            assert(!(0x40u8 <= c < 0x80u8) ==> c >> 6u8 != 1u8) by (bit_vector);
        }
        assert(kend_plan(d.s, c).ends == 0u8);
        if kslot(d.s, j).chosen && d.hold[j] == t {
            assert(xslot_ok(a, d, j));
            let an = kslot(d.s, j).anc;
            assert(c == 0x40u8 | an);
            assert(an < 64u8 ==> 0x40u8 <= 0x40u8 | an && 0x40u8 | an < 0x80u8) by (bit_vector);
        }
    }
}

/// The bits of `W` and `T` in the code of a tag, in both runs.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_cwt_bits(a0: AbsState, a1: AbsState, d0: XDrv, d1: XDrv, q: nat, j: int)
    requires
        xrel(a0, d0),
        xrel(a1, d1),
        all_main(a0),
        all_main(a1),
        tsim(a1, a0),
        cwt(d0, d1),
        q < a0.count,
        0 <= j < 2,
    ensures
        d0.tags[q as int] <= 0xCDu8,
        d1.tags[q as int] <= 0xCDu8,
        (kbelow(d0.tags[q as int]) & kbit(j) != 0u8) == (kbelow(d1.tags[q as int]) & kbit(j)
            != 0u8),
{
    lemma_xstr_get(a0, d0);
    lemma_xstr_get(a1, d1);
    assert(xtag_ok(a0, d0, q));
    assert(xtag_ok(a1, d1, q));
    lemma_main_sets(a0, q, q);
    lemma_main_sets(a1, q, q);
    assert(nsim(a1.nodes[q], a0.nodes[q]));
    let x = eff(a0, q);
    assert(eff(a1, q) == x);
    assert(nsim(a1.nodes[x], a0.nodes[x])) by {
        if a0.nodes[q].cell {
            reveal(ti);
            assert(cell_ok(a0, q));
        }
    }
    assert(kslot(d0.s, j).chosen == kslot(d1.s, j).chosen && (kslot(d0.s, j).chosen ==> d0.hold[j]
        == d1.hold[j]));
}

/// `W` and `T` of two code states: filled alike, with the same permissions.
pub open spec fn cwt_s(s0: KState, s1: KState) -> bool {
    &&& s1.w.chosen == s0.w.chosen && wtp(s0.w, s1.w)
    &&& s1.t.chosen == s0.t.chosen && wtp(s0.t, s1.t)
    &&& s1.any_write == s0.any_write
}

/// Masks that agree on `W` and `T`.
pub open spec fn cwt_m(l0: u8, l1: u8) -> bool {
    (l0 & 1u8 != 0u8) == (l1 & 1u8 != 0u8) && (l0 & 2u8 != 0u8) == (l1 & 2u8 != 0u8)
}

/// Steps keep equal permissions.
pub proof fn lemma_wtp_step(x: WatchedSlot, y: WatchedSlot, l: bool, f: bool, wr: bool)
    requires
        wtp(x, y),
    ensures
        wtp(step_fn(x, l, f, wr), step_fn(y, l, f, wr)),
        check_fn(x, l, f, wr) == check_fn(y, l, f, wr),
        step_fn(x, l, f, wr).chosen == x.chosen,
        step_fn(y, l, f, wr).chosen == y.chosen,
{
}

pub proof fn lemma_wtp_wrote(x: WatchedSlot, y: WatchedSlot, w: bool)
    requires
        wtp(x, y),
    ensures
        wtp(kwrote_slot(x, w), kwrote_slot(y, w)),
        kwrote_slot(x, w).chosen == x.chosen,
        kwrote_slot(y, w).chosen == y.chosen,
{
}

/// `kapply` with masks that agree on `W` and `T`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_cwt_kapply(s0: KState, s1: KState, l0: u8, f0: u8, l1: u8, f1: u8, wr: bool)
    requires
        cwt_s(s0, s1),
        cwt_m(l0, l1),
        cwt_m(f0, f1),
        s0.cell & 1u8 == 0u8 && s0.cell & 2u8 == 0u8,
        s1.cell & 1u8 == 0u8 && s1.cell & 2u8 == 0u8,
    ensures
        kapply(s1, l1, f1, wr).0 == kapply(s0, l0, f0, wr).0,
        cwt_s(kapply(s0, l0, f0, wr).1, kapply(s1, l1, f1, wr).1),
{
    hide(step_fn);
    hide(check_fn);
    hide(kapply);
    hide(wtp);
    assert(kbit(0) == 1u8 && kbit(1) == 2u8);
    lemma_kapply_j(s0, l0, f0, wr, 0);
    lemma_kapply_j(s1, l1, f1, wr, 0);
    lemma_kapply_j(s0, l0, f0, wr, 1);
    lemma_kapply_j(s1, l1, f1, wr, 1);
    let lw = s0.w.chosen && l0 & 1 != 0;
    let fw = s0.w.chosen && f0 & 1 != 0;
    lemma_wtp_step(s0.w, s1.w, lw, fw, wr);
    let r0 = kapply(s0, l0, f0, wr);
    let r1 = kapply(s1, l1, f1, wr);
    assert(r1.0 == r0.0);
    let ok = r0.0 == WATCHED_OK;
    lemma_wtp_step(s0.w, s1.w, lw && ok, fw && ok, wr);
    lemma_wtp_step(s0.t, s1.t, s0.t.chosen && l0 & 2 != 0 && ok, s0.t.chosen && f0 & 2 != 0 && ok,
        wr);
}

pub proof fn lemma_kw_w(s0: KState, s1: KState, w: bool)
    requires
        s1.w.chosen == s0.w.chosen && wtp(s0.w, s1.w),
    ensures
        kwrote(s1, w).w.chosen == kwrote(s0, w).w.chosen && wtp(kwrote(s0, w).w, kwrote(s1, w).w),
{
}

pub proof fn lemma_kw_t(s0: KState, s1: KState, w: bool)
    requires
        s1.t.chosen == s0.t.chosen && wtp(s0.t, s1.t),
    ensures
        kwrote(s1, w).t.chosen == kwrote(s0, w).t.chosen && wtp(kwrote(s0, w).t, kwrote(s1, w).t),
{
}

pub proof fn lemma_kw_any(s0: KState, w: bool)
    ensures
        kwrote(s0, w).any_write == s0.any_write,
{
}

/// `kwrote` keeps `cwt_s`.
pub proof fn lemma_cwt_kwrote(s0: KState, s1: KState, w: bool)
    requires
        cwt_s(s0, s1),
    ensures
        cwt_s(kwrote(s0, w), kwrote(s1, w)),
{
    hide(kwrote);
    hide(wtp);
    lemma_kw_w(s0, s1, w);
    lemma_kw_t(s0, s1, w);
    lemma_kw_any(s0, w);
    lemma_kw_any(s1, w);
}

/// An access through the same pointer in both runs.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_cwt_access(a0: AbsState, a1: AbsState, d0: XDrv, d1: XDrv, p: TPtr, wr: bool)
    requires
        xrel(a0, d0),
        xrel(a1, d1),
        all_main(a0),
        all_main(a1),
        tsim(a1, a0),
        cwt(d0, d1),
        !d0.s.lost && !d1.s.lost,
        d0.s.tree_count == 0 && d1.s.tree_count == 0,
        !(p is Int),
    ensures
        kaccess(d1.s, xtag(d1, p), wr, true).0 == kaccess(d0.s, xtag(d0, p), wr, true).0,
        cwt_s(kaccess(d0.s, xtag(d0, p), wr, true).1, kaccess(d1.s, xtag(d1, p), wr, true).1),
{
    hide(kapply);
    hide(kwrote);
    hide(cwt_s);
    hide(cwt_m);
    lemma_xstr_get(a0, d0);
    lemma_xwt_nocell(a0, d0);
    lemma_xwt_nocell(a1, d1);
    assert(cwt_s(d0.s, d1.s)) by {
        reveal(cwt_s);
    }
    let c0 = xtag(d0, p);
    let c1 = xtag(d1, p);
    let known = p is Tag && p->Tag_0 < d0.tags.len();
    if known {
        let q = p->Tag_0;
        lemma_cwt_bits(a0, a1, d0, d1, q, 0);
        lemma_cwt_bits(a0, a1, d0, d1, q, 1);
        lemma_kaccess_known_form(d0.s, c0, wr);
        lemma_kaccess_known_form(d1.s, c1, wr);
        let b0 = kbelow(c0);
        let b1 = kbelow(c1);
        assert(kbit(0) == 1u8 && kbit(1) == 2u8);
        assert(cwt_m(b0, b1)) by {
            reveal(cwt_m);
        }
        assert(cwt_m(!b0 & 63u8, !b1 & 63u8)) by {
            reveal(cwt_m);
            assert(((b0 & 1u8 != 0u8) == (b1 & 1u8 != 0u8)) ==> ((!b0 & 63u8) & 1u8 != 0u8) == ((
                !b1 & 63u8) & 1u8 != 0u8)) by (bit_vector);
            assert(((b0 & 2u8 != 0u8) == (b1 & 2u8 != 0u8)) ==> ((!b0 & 63u8) & 2u8 != 0u8) == ((
                !b1 & 63u8) & 2u8 != 0u8)) by (bit_vector);
        }
        lemma_cwt_kapply(d0.s, d1.s, b0, !b0 & 63u8, b1, !b1 & 63u8, wr);
        let r0 = kapply(d0.s, b0, !b0 & 63u8, wr);
        let r1 = kapply(d1.s, b1, !b1 & 63u8, wr);
        reveal(cwt_s);
        lemma_cwt_kwrote(r0.1, r1.1, r0.0 == WATCHED_OK && wr);
    } else {
        assert(c0 == WATCHED_UNKNOWN_TAG && c1 == WATCHED_UNKNOWN_TAG);
        assert(kbelow(WATCHED_UNKNOWN_TAG) == 0u8);
        assert(cwt_m(0u8, 0u8) && cwt_m(!0u8 & 0u8, !0u8 & 0u8)) by {
            reveal(cwt_m);
            assert(0u8 & 1u8 == 0u8 && 0u8 & 2u8 == 0u8 && !0u8 & 0u8 == 0u8) by (bit_vector);
        }
        lemma_cwt_kapply(d0.s, d1.s, 0u8, !0u8 & 0u8, 0u8, !0u8 & 0u8, wr);
        let r0 = kapply(d0.s, 0u8, !0u8 & 0u8, wr);
        let r1 = kapply(d1.s, 0u8, !0u8 & 0u8, wr);
        assert(kaccess(d0.s, c0, wr, true).1 == kwrote(r0.1, false));
        assert(kaccess(d1.s, c1, wr, true).1 == kwrote(r1.1, false));
        lemma_cwt_kwrote(r0.1, r1.1, false);
    }
}

/// `kbook` keeps `wtp`.
pub proof fn lemma_wtp_kbook(x: WatchedSlot, y: WatchedSlot, x2: WatchedSlot, y2: WatchedSlot)
    requires
        wtp(x, y),
        kbook(x, x2),
        kbook(y, y2),
    ensures
        wtp(x2, y2),
{
}

/// `kbook` on `W` and `T` keeps `cwt_s`.
pub proof fn lemma_cwt_kbook(s0: KState, s1: KState, s2: KState, s3: KState)
    requires
        cwt_s(s0, s1),
        kbook(s0.w, s2.w) && kbook(s0.t, s2.t),
        kbook(s1.w, s3.w) && kbook(s1.t, s3.t),
        s2.any_write == s0.any_write && s3.any_write == s1.any_write,
    ensures
        cwt_s(s2, s3),
{
    lemma_wtp_kbook(s0.w, s1.w, s2.w, s3.w);
    lemma_wtp_kbook(s0.t, s1.t, s2.t, s3.t);
}

/// The end of a tag neither `W` nor `T` holds, nor an orphan: no access, only bookkeeping.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_kend_nowt(s: KState, c: u8)
    requires
        !s.lost,
        s.tree_count == 0,
        kend_plan(s, c).ends & 1u8 == 0u8,
        kend_plan(s, c).ends & 2u8 == 0u8,
        !(kend_plan(s, c).below != 0 && kend_plan(s, c).kind == 1 && kend_plan(s, c).ends == 0),
    ensures
        kend(s, c).0 == WATCHED_OK,
        kbook(s.w, kend(s, c).1.w),
        kbook(s.t, kend(s, c).1.t),
        kend(s, c).1.any_write == s.any_write,
{
    hide(kend);
    hide(kapply);
    hide(kunprotect);
    hide(kskip_slot);
    hide(kend_acc);
    hide(kend_skip);
    hide(kend_plan);
    let p = kend_plan(s, c);
    assert(!p.is_w && !p.is_t) by {
        reveal(kend_plan);
    }
    lemma_kend_parts(s, c);
    let s1 = kend_skip(s, c);
    lemma_kend_acc_noapply(s, s1, c);
    lemma_kapply_zero(s1);
    assert(p.wild_slots == 0u8) by {
        reveal(kend_plan);
    }
    assert(kend(s, c).0 == WATCHED_OK) by {
        reveal(kend);
        reveal(kend_acc);
    }
    lemma_kend_skip_j(s, c, 0);
    lemma_kend_skip_j(s, c, 1);
    let s2 = kunprotect(s1, p.ends);
    assert(kend(s, c).1 == s2);
    lemma_kunprotect_j(s1, p.ends, 0);
    lemma_kunprotect_j(s1, p.ends, 1);
    assert(kbit(0) == 1u8 && kbit(1) == 2u8);
    lemma_kbook_skip(s.w, p.skipped && s.cell & kbit(0) == 0u8, p.below & kbit(0) != 0u8,
        p.wild_slots & kbit(0) != 0u8);
    lemma_kbook_skip(s.t, p.skipped && s.cell & kbit(1) == 0u8, p.below & kbit(1) != 0u8,
        p.wild_slots & kbit(1) != 0u8);
    assert(kslot(s, 0) == s.w && kslot(s, 1) == s.t && kslot(s2, 0) == s2.w && kslot(s2, 1)
        == s2.t);
}

/// A slot a protector end skips and does not unprotect keeps its bookkeeping.
pub proof fn lemma_kbook_skip(x: WatchedSlot, skipped: bool, above: bool, wild: bool)
    ensures
        kbook(x, unprotect_fn(kskip_slot(x, skipped, above, wild), false)),
{
    reveal(unprotect_fn);
}

/// The masks of the end of `W`'s or `T`'s own reference (slot `i`) agree on `W` and `T`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cwt_endmasks(a0: AbsState, a1: AbsState, d0: XDrv, d1: XDrv, i: int)
    requires
        xrel(a0, d0),
        xrel(a1, d1),
        tsim(a1, a0),
        cwt(d0, d1),
        0 <= i < 2,
        kslot(d0.s, i).chosen,
    ensures
        cwt_m(cend_masks(d0.s, i).0, cend_masks(d1.s, i).0),
        cwt_m(cend_masks(d0.s, i).1, cend_masks(d1.s, i).1),
        cend_masks(d0.s, i).2 == cend_masks(d1.s, i).2,
{
    hide(kholders);
    hide(kchosen);
    lemma_xstr_get(a0, d0);
    lemma_xstr_get(a1, d1);
    let x0 = kslot(d0.s, i);
    let x1 = kslot(d1.s, i);
    let bi = kbit(i);
    assert(kbit(0) == 1u8 && kbit(1) == 2u8);
    assert forall|jj: int| 0 <= jj < 2 implies (x0.anc & #[trigger] kbit(jj) != 0u8) == (x1.anc
        & kbit(jj) != 0u8) && (cend_masks(d0.s, i).1 & kbit(jj) != 0u8) == (cend_masks(d1.s, i).1
        & kbit(jj) != 0u8) by {
        assert(xanc_ok(a0, d0, i, jj));
        assert(xanc_ok(a1, d1, i, jj));
        assert(xanc_ok(a0, d0, jj, i));
        assert(xanc_ok(a1, d1, jj, i));
        assert(nsim(a1.nodes[d0.hold[i]], a0.nodes[d0.hold[i]])) by {
            assert(xslot_ok(a0, d0, i));
        }
        if kslot(d0.s, jj).chosen {
            assert(nsim(a1.nodes[d0.hold[jj]], a0.nodes[d0.hold[jj]])) by {
                assert(xslot_ok(a0, d0, jj));
            }
        }
        lemma_kholders_j(d0.s, bi, jj);
        lemma_kholders_j(d1.s, bi, jj);
        lemma_kmasks_j(d0.s, jj);
        lemma_kmasks_j(d1.s, jj);
        let b = kbit(jj);
        let c0 = kchosen(d0.s);
        let c1 = kchosen(d1.s);
        let h0 = kholders(d0.s, bi);
        let h1 = kholders(d1.s, bi);
        let n0 = x0.anc;
        let n1 = x1.anc;
        assert(((c0 & !n0 & !(h0 & !bi)) & b != 0u8) == (c0 & b != 0u8 && n0 & b == 0u8 && !(h0 & b
            != 0u8 && bi & b == 0u8))) by (bit_vector)
            requires
                b == 1u8 || b == 2u8,
        ;
        assert(((c1 & !n1 & !(h1 & !bi)) & b != 0u8) == (c1 & b != 0u8 && n1 & b == 0u8 && !(h1 & b
            != 0u8 && bi & b == 0u8))) by (bit_vector)
            requires
                b == 1u8 || b == 2u8,
        ;
        lemma_kbit_nonzero(0u8, jj);
    }
    reveal(cwt_m);
}

/// The end of `t`'s protector in both runs.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cwt_end(a0: AbsState, a1: AbsState, d0: XDrv, d1: XDrv, t: nat)
    requires
        xrel(a0, d0),
        xrel(a1, d1),
        all_main(a0),
        all_main(a1),
        tsim(a1, a0),
        cwt(d0, d1),
        !d0.s.lost && !d1.s.lost,
        d0.s.tree_count == 0 && d1.s.tree_count == 0,
        t < a0.count,
    ensures
        kend(d1.s, d1.tags[t as int]).0 == kend(d0.s, d0.tags[t as int]).0,
        cwt_s(kend(d0.s, d0.tags[t as int]).1, kend(d1.s, d1.tags[t as int]).1),
{
    hide(kend);
    hide(kapply);
    hide(kunprotect);
    hide(cwt_s);
    hide(cwt_m);
    hide(cend_masks);
    hide(kend_plan);
    hide(wtp);
    let c0 = d0.tags[t as int];
    let c1 = d1.tags[t as int];
    lemma_xstr_get(a0, d0);
    lemma_xstr_get(a1, d1);
    lemma_xwt_nocell(a0, d0);
    lemma_xwt_nocell(a1, d1);
    assert(cwt_s(d0.s, d1.s)) by {
        reveal(cwt_s);
    }
    lemma_kends_holds(a0, d0, t, 0);
    lemma_kends_holds(a0, d0, t, 1);
    lemma_kends_holds(a1, d1, t, 0);
    lemma_kends_holds(a1, d1, t, 1);
    assert(kbit(0) == 1u8 && kbit(1) == 2u8);
    let held = (kslot(d0.s, 0).chosen && d0.hold[0] == t) || (kslot(d0.s, 1).chosen && d0.hold[1]
        == t);
    if held {
        let i = if kslot(d0.s, 0).chosen && d0.hold[0] == t { 0int } else { 1int };
        assert(kslot(d1.s, i).chosen && d1.hold[i] == t);
        lemma_xslot_own_code(a0, d0, t, i);
        lemma_xslot_own_code(a1, d1, t, i);
        let i0 = lemma_kend_own(a0, d0, t);
        let i1 = lemma_kend_own(a1, d1, t);
        lemma_kbit_pair(i0, i);
        lemma_kbit_pair(i1, i);
        assert(i0 == i && i1 == i);
        lemma_kend_plan_own(d0.s, c0, i);
        lemma_kend_plan_own(d1.s, c1, i);
        lemma_kend_own_form(d0.s, c0, i);
        lemma_kend_own_form(d1.s, c1, i);
        lemma_cwt_endmasks(a0, a1, d0, d1, i);
        reveal(cend_masks);
        let m0 = cend_masks(d0.s, i);
        let m1 = cend_masks(d1.s, i);
        lemma_cwt_kapply(d0.s, d1.s, m0.0, m0.1, m1.0, m1.1, m0.2);
        let r0 = kapply(d0.s, m0.0, m0.1, m0.2);
        let r1 = kapply(d1.s, m1.0, m1.1, m1.2);
        lemma_cwt_unprotect(r0.1, r1.1, kbit(i));
    } else {
        lemma_kend_nowt_ok(a0, d0, t);
        lemma_kend_nowt_ok(a1, d1, t);
        lemma_kend_nowt(d0.s, c0);
        lemma_kend_nowt(d1.s, c1);
        lemma_cwt_kbook(d0.s, d1.s, kend(d0.s, c0).1, kend(d1.s, c1).1);
    }
}

/// The code of the tag a slot holds is that slot's own reference.
pub proof fn lemma_xslot_own_code(a: AbsState, d: XDrv, t: nat, i: int)
    requires
        xrel(a, d),
        0 <= i < 6,
        kslot(d.s, i).chosen,
        d.hold[i] == t,
    ensures
        0x40u8 <= d.tags[t as int] < 0x80u8,
{
    lemma_xstr_get(a, d);
    assert(xslot_ok(a, d, i));
    let an = kslot(d.s, i).anc;
    assert(an < 64u8 ==> 0x40u8 <= 0x40u8 | an && 0x40u8 | an < 0x80u8) by (bit_vector);
}

/// An end no slot of `W` and `T` holds is not an orphan, and ends neither.
pub proof fn lemma_kend_nowt_ok(a: AbsState, d: XDrv, t: nat)
    requires
        xrel(a, d),
        all_main(a),
        t < a.count,
    ensures
        ({
            let p = kend_plan(d.s, d.tags[t as int]);
            !(p.below != 0 && p.kind == 1 && p.ends == 0)
        }),
{
    hide(kslot_of);
    let c = d.tags[t as int];
    if 0x40u8 <= c < 0x80u8 {
        let i = lemma_kend_own(a, d, t);
        lemma_kend_plan_own(d.s, c, i);
        lemma_kbit_nonzero(kbit(i), i);
        assert(kbit(i) != 0u8) by {
            assert(kbit(0) == 1u8 && kbit(1) == 2u8 && kbit(2) == 4u8 && kbit(3) == 8u8 && kbit(4)
                == 16u8 && kbit(5) == 32u8);
        }
    } else {
        assert(!(0x40u8 <= c < 0x80u8) ==> c >> 6u8 != 1u8) by (bit_vector);
    }
}

/// `kunprotect` of the same slots keeps `cwt_s`.
pub proof fn lemma_cwt_unprotect(s0: KState, s1: KState, ends: u8)
    requires
        cwt_s(s0, s1),
    ensures
        cwt_s(kunprotect(s0, ends), kunprotect(s1, ends)),
{
}

/// A fill keeps equal permissions, or sets the same ones.
pub proof fn lemma_wtp_fill(x: WatchedSlot, y: WatchedSlot, pick: bool, ax: u8, ay: u8, tree: u8,
    covers: bool, interior: bool, is_shared: bool, is_protected: bool, is_strong: bool, awx: bool,
    awy: bool)
    requires
        !pick ==> wtp(x, y),
    ensures
        wtp(fill_fn(x, pick, ax, tree, covers, interior, is_shared, is_protected, is_strong, awx),
            fill_fn(y, pick, ay, tree, covers, interior, is_shared, is_protected, is_strong, awy)),
        fill_fn(x, pick, ax, tree, covers, interior, is_shared, is_protected, is_strong,
            awx).chosen == (x.chosen || pick),
        fill_fn(y, pick, ay, tree, covers, interior, is_shared, is_protected, is_strong,
            awy).chosen == (y.chosen || pick),
{
    reveal(fill_fn);
}

/// The facts of a retag's fill in both runs.
pub open spec fn cwt_fill_pre(d0: XDrv, d1: XDrv, s0: KState, s1: KState, k0: u8, k1: u8,
    h0: u8, h1: u8) -> bool {
    &&& cwt(d0, d1)
    &&& cwt_s(s0, s1)
    &&& !s0.lost && !s1.lost && s0.tree_count == 0 && s1.tree_count == 0
    &&& (k0 <= 0xCDu8 && k1 <= 0xCDu8) || (k0 == WATCHED_UNKNOWN_TAG && k1 == WATCHED_UNKNOWN_TAG)
    &&& (h0 == 0u8) == (h1 == 0u8)
    &&& (h0 == 1u8) == (h1 == 1u8)
    &&& s0.w.chosen ==> d0.s.w.chosen
    &&& s0.t.chosen ==> d0.s.t.chosen
}

/// Slot `j` (`W` or `T`) after a retag's fill in both runs.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cwt_fill_slot(d0: XDrv, d1: XDrv, s0: KState, s1: KState, k0: u8, k1: u8,
    p: TPtr, g: Retag, h0: u8, h1: u8, j: int)
    requires
        cwt_fill_pre(d0, d1, s0, s1, k0, k1, h0, h1),
        0 <= j < 2,
    ensures
        cwt_slot(kslot(cnew(h0, d0, k0, p, g, s0).s, j), kslot(cnew(h1, d1, k1, p, g, s1).s, j),
            cnew(h0, d0, k0, p, g, s0).hold[j], cnew(h1, d1, k1, p, g, s1).hold[j]),
{
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(cnew);
    hide(cwt_s);
    hide(wtp);
    hide(cwt);
    let pl0 = cnb_plan(s0, k0, g, h0);
    let pl1 = cnb_plan(s1, k1, g, h1);
    if k0 <= 0xCDu8 {
        lemma_cnb_known6(s0, k0, g, h0);
        lemma_cnb_known6(s1, k1, g, h1);
    } else {
        lemma_cnb_unknown(s0, g, h0);
        lemma_cnb_unknown(s1, g, h1);
    }
    assert(pl0.fresh == pl1.fresh && pl0.interior == pl1.interior && pl0.tree == pl1.tree) by {
        reveal(knb_plan);
    }
    let x = kslot(s0, j);
    let y = kslot(s1, j);
    assert(y.chosen == x.chosen && wtp(x, y) && s0.any_write == s1.any_write) by {
        reveal(cwt_s);
    }
    assert(x.chosen ==> d0.hold[j] == d1.hold[j] && d0.tags.len() == d1.tags.len()) by {
        reveal(cwt);
    }
    assert(d0.tags.len() == d1.tags.len()) by {
        reveal(cwt);
    }
    let pick = kpick(pl0, j);
    assert(kpick(pl1, j) == pick);
    lemma_cnew_parts(h0, d0, k0, p, g, s0);
    lemma_cnew_parts(h1, d1, k1, p, g, s1);
    lemma_knb_slot_j(s0, k0, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        g.is_strong, h0, true, j);
    lemma_knb_slot_j(s1, k1, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        g.is_strong, h1, true, j);
    lemma_wtp_fill(x, y, pick, pl0.anc, pl1.anc, pl0.tree, g.covers && !pl0.is_cell, pl0.interior, g.is_shared && !pl0.is_cell,
        g.is_protected && !pl0.is_cell, g.is_strong, s0.any_write, s1.any_write);
}

/// The fill of a retag in both runs, after the read.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_cwt_fill(d0: XDrv, d1: XDrv, s0: KState, s1: KState, k0: u8, k1: u8, p: TPtr,
    g: Retag, h0: u8, h1: u8)
    requires
        cwt_fill_pre(d0, d1, s0, s1, k0, k1, h0, h1),
    ensures
        cwt(cnew(h0, d0, k0, p, g, s0), cnew(h1, d1, k1, p, g, s1)),
{
    hide(cnew);
    hide(cwt_slot);
    hide(cwt_fill_pre);
    hide(cwt_s);
    lemma_cwt_fill_slot(d0, d1, s0, s1, k0, k1, p, g, h0, h1, 0);
    lemma_cwt_fill_slot(d0, d1, s0, s1, k0, k1, p, g, h0, h1, 1);
    lemma_cnew_parts(h0, d0, k0, p, g, s0);
    lemma_cnew_parts(h1, d1, k1, p, g, s1);
    lemma_xnb_any(s0, k0, g, h0);
    lemma_xnb_any(s1, k1, g, h1);
    assert(d0.tags.len() == d1.tags.len() && s0.any_write == s1.any_write) by {
        reveal(cwt_fill_pre);
        reveal(cwt_s);
    }
    assert(xadds(d0, p, g) == xadds(d1, p, g));
}

/// A retag keeps `any_write`.
pub proof fn lemma_xnb_any(s1: KState, ck: u8, g: Retag, chn: u8)
    ensures
        cnb_state(s1, ck, g, chn).any_write == s1.any_write,
{
    hide(fill_fn);
}

/// A retag in both runs.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cwt_retag(ch0: spec_fn(nat) -> u8, ch1: spec_fn(nat) -> u8, a0: AbsState,
    a1: AbsState, d0: XDrv, d1: XDrv, p: TPtr, g: Retag, c0: u8, e0: XDrv, c1: u8, e1: XDrv)
    requires
        xrel(a0, d0),
        xrel(a1, d1),
        all_main(a0),
        all_main(a1),
        tsim(a1, a0),
        cwt(d0, d1),
        !d0.s.lost && !d1.s.lost,
        d0.s.tree_count == 0 && d1.s.tree_count == 0,
        !(p is Int),
        xstep(ch0, d0, TEv::Retag(p, g), c0, e0),
        xstep(ch1, d1, TEv::Retag(p, g), c1, e1),
        (ch0(d0.tags.len() as nat) == 0u8) == (ch1(d0.tags.len() as nat) == 0u8),
        (ch0(d0.tags.len() as nat) == 1u8) == (ch1(d0.tags.len() as nat) == 1u8),
    ensures
        c1 == c0,
        cwt(e0, e1),
{
    hide(kaccess);
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(cnew);
    hide(cwt_s);
    hide(wtp);
    hide(xstep);
    hide(xnew);
    hide(cwt);
    let n = d0.tags.len() as nat;
    lemma_xstr_get(a0, d0);
    lemma_xstep_retag(ch0, d0, p, g, c0, e0);
    lemma_xstep_retag(ch1, d1, p, g, c1, e1);
    let k0 = xtag(d0, p);
    let k1 = xtag(d1, p);
    let r0 = cread(d0.s, k0, g);
    let r1 = cread(d1.s, k1, g);
    let known = p is Tag && p->Tag_0 < d0.tags.len();
    assert(d1.tags.len() == d0.tags.len()) by {
        reveal(cwt);
    }
    if known {
        lemma_cwt_bits(a0, a1, d0, d1, p->Tag_0, 0);
    } else {
        assert(k0 == WATCHED_UNKNOWN_TAG && k1 == WATCHED_UNKNOWN_TAG);
    }
    if g.covers && !new_is_cell(g) {
        lemma_cwt_access(a0, a1, d0, d1, p, false);
        lemma_kaccess_keep(d0.s, k0, false, 0);
        lemma_kaccess_keep(d1.s, k1, false, 0);
        lemma_kaccess_keep(d0.s, k0, false, 1);
    } else {
        assert(cwt_s(d0.s, d1.s)) by {
            reveal(cwt_s);
            reveal(cwt);
        }
    }
    assert(n == d1.tags.len());
    assert(cwt_fill_pre(d0, d1, r0.1, r1.1, k0, k1, ch0(n), ch1(n))) by {
        reveal(cwt);
    }
    lemma_cwt_fill(d0, d1, r0.1, r1.1, k0, k1, p, g, ch0(n), ch1(n));
}

/// A slot no retag fills keeps whether it is filled.
pub proof fn lemma_kfill_none_chosen(x: WatchedSlot, anc: u8, tree: u8, covers: bool,
    interior: bool, is_shared: bool, is_protected: bool, is_strong: bool, aw: bool)
    ensures
        fill_fn(x, false, anc, tree, covers, interior, is_shared, is_protected, is_strong,
            aw).chosen == x.chosen,
{
    reveal(fill_fn);
}

/// What the two runs need at each event.
pub open spec fn cwt_pre(a0: AbsState, a1: AbsState, d0: XDrv, d1: XDrv) -> bool {
    &&& xrel(a0, d0)
    &&& xrel(a1, d1)
    &&& all_main(a0)
    &&& all_main(a1)
    &&& tsim(a1, a0)
    &&& cwt(d0, d1)
    &&& !d0.s.lost && !d1.s.lost
    &&& d0.s.tree_count == 0 && d1.s.tree_count == 0
}

/// The two runs' choices agree on `W` and `T`.
pub open spec fn cwt_ch(ch0: spec_fn(nat) -> u8, ch1: spec_fn(nat) -> u8) -> bool {
    forall|n: nat| ((#[trigger] ch0(n)) == 0u8) == (ch1(n) == 0u8) && (ch0(n) == 1u8) == (ch1(n)
        == 1u8)
}

/// The event of the virtual run is the run's, or no event in place of an exposure.
pub open spec fn cwt_ev(ev0: TEv, ev1: TEv, n: nat) -> bool {
    ev1 == ev0 || (ev0 is Expose && ev1 == TEv::EndProt(n))
}

/// The facts of one event of the two runs.
pub open spec fn cwt_ev_pre(ch0: spec_fn(nat) -> u8, ch1: spec_fn(nat) -> u8, a0: AbsState,
    a1: AbsState, d0: XDrv, d1: XDrv, ev0: TEv, ev1: TEv, n: nat, c0: u8, e0: XDrv, c1: u8,
    e1: XDrv) -> bool {
    &&& cwt_pre(a0, a1, d0, d1)
    &&& cwt_ch(ch0, ch1)
    &&& cwt_ev(ev0, ev1, n)
    &&& n >= d1.tags.len()
    &&& no_int_ev(ev0)
    &&& xstep(ch0, d0, ev0, c0, e0)
    &&& xstep(ch1, d1, ev1, c1, e1)
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cwt_ev_noop(ch0: spec_fn(nat) -> u8, ch1: spec_fn(nat) -> u8, a0: AbsState,
    a1: AbsState, d0: XDrv, d1: XDrv, ev0: TEv, ev1: TEv, n: nat, c0: u8, e0: XDrv, c1: u8,
    e1: XDrv)
    requires
        cwt_ev_pre(ch0, ch1, a0, a1, d0, d1, ev0, ev1, n, c0, e0, c1, e1),
        ev1 != ev0,
    ensures
        c1 == c0,
        cwt(e0, e1),
{
    hide(kexpose);
    hide(cwt_s);
    hide(wtp);
    hide(xstep);
    assert(d1.tags.len() == d0.tags.len());
    assert(ev0 is Expose && ev1 == TEv::EndProt(n));
    let p = ev0->Expose_0;
    assert(e1 == d1 && c1 == WATCHED_OK) by {
        reveal(xstep);
    }
    assert(e0 == XDrv { s: kexpose(d0.s, xtag(d0, p), true).1, ..d0 } && c0 == WATCHED_OK) by {
        reveal(xstep);
    }
    lemma_kexpose_book(d0.s, xtag(d0, p));
    lemma_kexpose_keep(d0.s, xtag(d0, p));
    lemma_kexpose_any(d0.s, xtag(d0, p));
    assert(cwt_s(d0.s, d1.s)) by {
        reveal(cwt_s);
    }
    lemma_cwt_s_sym(d0.s, d1.s);
    lemma_kbook_refl(d1.s.w);
    lemma_kbook_refl(d1.s.t);
    lemma_cwt_kbook(d1.s, d0.s, d1.s, e0.s);
    lemma_cwt_s_sym(d1.s, e0.s);
    assert(e0.s.w.chosen == d0.s.w.chosen && e0.s.t.chosen == d0.s.t.chosen) by {
        reveal(kbook);
    }
    reveal(cwt_s);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cwt_ev_access(ch0: spec_fn(nat) -> u8, ch1: spec_fn(nat) -> u8, a0: AbsState,
    a1: AbsState, d0: XDrv, d1: XDrv, ev0: TEv, ev1: TEv, n: nat, c0: u8, e0: XDrv, c1: u8,
    e1: XDrv)
    requires
        cwt_ev_pre(ch0, ch1, a0, a1, d0, d1, ev0, ev1, n, c0, e0, c1, e1),
        ev1 == ev0,
        ev0 is Access || ev0 is Dealloc,
    ensures
        c1 == c0,
        cwt(e0, e1),
{
    hide(kaccess);
    hide(kdealloc);
    hide(cwt_s);
    hide(wtp);
    hide(xstep);
    hide(cwt_pre);
    assert(cwt_pre(a0, a1, d0, d1));
    reveal(cwt_pre);
    let (p, wr) = if ev0 is Access { (ev0->Access_0, ev0->Access_1) } else { (ev0->Dealloc_0, true) };
    lemma_cwt_access(a0, a1, d0, d1, p, wr);
    lemma_cwt_tag_kind(a0, d0, p);
    lemma_kaccess_keep(d0.s, xtag(d0, p), wr, 0);
    lemma_kaccess_keep(d0.s, xtag(d0, p), wr, 1);
    let r0 = kaccess(d0.s, xtag(d0, p), wr, true);
    let r1 = kaccess(d1.s, xtag(d1, p), wr, true);
    if ev0 is Access {
        assert(e0 == XDrv { s: r0.1, ..d0 } && c0 == r0.0 && e1 == XDrv { s: r1.1, ..d1 } && c1
            == r1.0) by {
            reveal(xstep);
        }
    } else {
        reveal(kdealloc);
        assert(e0 == XDrv { s: r0.1, ..d0 } && e1 == XDrv { s: r1.1, ..d1 }) by {
            reveal(xstep);
        }
        assert(r0.1.w.protected == r1.1.w.protected && r0.1.w.strong == r1.1.w.strong
            && r0.1.w.initialized == r1.1.w.initialized) by {
            reveal(cwt_s);
            reveal(wtp);
        }
        assert(c0 == kdealloc(d0.s, xtag(d0, p), true).0 && c1 == kdealloc(d1.s, xtag(d1, p),
            true).0) by {
            reveal(xstep);
        }
    }
    reveal(cwt_s);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cwt_ev_expose(ch0: spec_fn(nat) -> u8, ch1: spec_fn(nat) -> u8, a0: AbsState,
    a1: AbsState, d0: XDrv, d1: XDrv, ev0: TEv, ev1: TEv, n: nat, c0: u8, e0: XDrv, c1: u8,
    e1: XDrv)
    requires
        cwt_ev_pre(ch0, ch1, a0, a1, d0, d1, ev0, ev1, n, c0, e0, c1, e1),
        ev1 == ev0,
        ev0 is Expose,
    ensures
        c1 == c0,
        cwt(e0, e1),
{
    hide(kexpose);
    hide(cwt_s);
    hide(wtp);
    hide(xstep);
    let p = ev0->Expose_0;
    assert(e0 == XDrv { s: kexpose(d0.s, xtag(d0, p), true).1, ..d0 } && c0 == WATCHED_OK) by {
        reveal(xstep);
    }
    assert(e1 == XDrv { s: kexpose(d1.s, xtag(d1, p), true).1, ..d1 } && c1 == WATCHED_OK) by {
        reveal(xstep);
    }
    lemma_kexpose_book(d0.s, xtag(d0, p));
    lemma_kexpose_book(d1.s, xtag(d1, p));
    lemma_kexpose_any(d0.s, xtag(d0, p));
    lemma_kexpose_any(d1.s, xtag(d1, p));
    assert(cwt_s(d0.s, d1.s)) by {
        reveal(cwt_s);
    }
    lemma_cwt_kbook(d0.s, d1.s, e0.s, e1.s);
    assert(e0.s.w.chosen == d0.s.w.chosen && e0.s.t.chosen == d0.s.t.chosen) by {
        reveal(kbook);
    }
    reveal(cwt_s);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cwt_ev_end(ch0: spec_fn(nat) -> u8, ch1: spec_fn(nat) -> u8, a0: AbsState,
    a1: AbsState, d0: XDrv, d1: XDrv, ev0: TEv, ev1: TEv, n: nat, c0: u8, e0: XDrv, c1: u8,
    e1: XDrv)
    requires
        cwt_ev_pre(ch0, ch1, a0, a1, d0, d1, ev0, ev1, n, c0, e0, c1, e1),
        ev1 == ev0,
        ev0 is EndProt,
    ensures
        c1 == c0,
        cwt(e0, e1),
{
    hide(kend);
    hide(cwt_s);
    hide(wtp);
    hide(xstep);
    hide(cwt_pre);
    assert(cwt_pre(a0, a1, d0, d1));
    reveal(cwt_pre);
    lemma_xstr_get(a0, d0);
    let t = ev0->EndProt_0;
    if t < d0.tags.len() {
        lemma_cwt_end(a0, a1, d0, d1, t);
        lemma_kend_chosen(d0.s, d0.tags[t as int], 0);
        lemma_kend_chosen(d0.s, d0.tags[t as int], 1);
        assert(e0 == XDrv { s: kend(d0.s, d0.tags[t as int]).1, ..d0 } && c0 == kend(d0.s,
            d0.tags[t as int]).0) by {
            reveal(xstep);
        }
        assert(e1 == XDrv { s: kend(d1.s, d1.tags[t as int]).1, ..d1 } && c1 == kend(d1.s,
            d1.tags[t as int]).0) by {
            reveal(xstep);
        }
        reveal(cwt_s);
    } else {
        assert(e0 == d0 && e1 == d1 && c0 == WATCHED_OK && c1 == WATCHED_OK) by {
            reveal(xstep);
        }
    }
}

/// One event of the two runs: the same verdict, `W` and `T` still alike.
pub proof fn lemma_cwt_step(ch0: spec_fn(nat) -> u8, ch1: spec_fn(nat) -> u8, a0: AbsState,
    a1: AbsState, d0: XDrv, d1: XDrv, ev0: TEv, ev1: TEv, n: nat, c0: u8, e0: XDrv, c1: u8,
    e1: XDrv)
    requires
        cwt_ev_pre(ch0, ch1, a0, a1, d0, d1, ev0, ev1, n, c0, e0, c1, e1),
    ensures
        c1 == c0,
        cwt(e0, e1),
{
    hide(cwt_ev_pre);
    hide(cwt);
    if ev1 != ev0 {
        lemma_cwt_ev_noop(ch0, ch1, a0, a1, d0, d1, ev0, ev1, n, c0, e0, c1, e1);
    } else {
        match ev0 {
            TEv::Access(_, _) => lemma_cwt_ev_access(ch0, ch1, a0, a1, d0, d1, ev0, ev1, n, c0, e0,
                c1, e1),
            TEv::Dealloc(_) => lemma_cwt_ev_access(ch0, ch1, a0, a1, d0, d1, ev0, ev1, n, c0, e0,
                c1, e1),
            TEv::Expose(_) => lemma_cwt_ev_expose(ch0, ch1, a0, a1, d0, d1, ev0, ev1, n, c0, e0,
                c1, e1),
            TEv::EndProt(_) => lemma_cwt_ev_end(ch0, ch1, a0, a1, d0, d1, ev0, ev1, n, c0, e0, c1,
                e1),
            TEv::Retag(p, g) => {
                reveal(cwt_ev_pre);
                assert(cwt_pre(a0, a1, d0, d1));
                assert(d0.tags.len() == d1.tags.len()) by {
                    reveal(cwt);
                }
                assert(cwt_ch(ch0, ch1));
                let nn = d0.tags.len() as nat;
                assert((ch0(nn) == 0u8) == (ch1(nn) == 0u8) && (ch0(nn) == 1u8) == (ch1(nn)
                    == 1u8));
                lemma_cwt_retag(ch0, ch1, a0, a1, d0, d1, p, g, c0, e0, c1, e1);
            },
        }
    }
}

pub proof fn lemma_kexpose_any(s: KState, c: u8)
    ensures
        kexpose(s, c, true).1.any_write == s.any_write,
{
    hide(kslot_of);
    hide(m6);
}

pub proof fn lemma_cwt_s_sym(s0: KState, s1: KState)
    requires
        cwt_s(s0, s1),
    ensures
        cwt_s(s1, s0),
{
}

/// The code of a pointer of an event: known, or the unknown tag.
pub proof fn lemma_cwt_tag_kind(a: AbsState, d: XDrv, p: TPtr)
    requires
        xrel(a, d),
        all_main(a),
        !(p is Int),
    ensures
        xtag(d, p) <= 0xCDu8 || xtag(d, p) == WATCHED_UNKNOWN_TAG,
{
    lemma_xstr_get(a, d);
    match p {
        TPtr::Tag(q) => {
            if q < d.tags.len() {
                assert(xtag_ok(a, d, q));
                lemma_main_sets(a, q, q);
            }
        },
        _ => {},
    }
}

// =============================================================================================
// Along the runs
// =============================================================================================

/// Without pointers created from integers, no event sets `lost`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_nolost_step(ch: spec_fn(nat) -> u8, a: AbsState, d: XDrv, ev: TEv, code: u8,
    d2: XDrv)
    requires
        xrel(a, d),
        all_main(a),
        no_int_ev(ev),
        xstep(ch, d, ev, code, d2),
        !d.s.lost,
    ensures
        !d2.s.lost,
{
    hide(kaccess);
    hide(kdealloc);
    hide(kexpose);
    hide(kend);
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(cnew);
    lemma_tc0(a, d);
    let s = d.s;
    match ev {
        TEv::Access(p, wr) => {
            lemma_cwt_tag_kind(a, d, p);
            lemma_kaccess_keep(s, xtag(d, p), wr, 0);
        },
        TEv::Dealloc(p) => {
            lemma_cwt_tag_kind(a, d, p);
            reveal(kdealloc);
            lemma_kaccess_keep(s, xtag(d, p), true, 0);
        },
        TEv::Expose(p) => {
            lemma_kexpose_keep(s, xtag(d, p));
        },
        TEv::EndProt(t) => {
            if t < d.tags.len() {
                lemma_kend_flags(s, d.tags[t as int]);
            }
        },
        TEv::Retag(p, g) => {
            lemma_cwt_tag_kind(a, d, p);
            let c = xtag(d, p);
            let n = d.tags.len() as nat;
            lemma_xstep_retag(ch, d, p, g, code, d2);
            let s1 = cread(s, c, g).1;
            assert(!s1.lost && s1.tree_count == 0) by {
                if g.covers && !new_is_cell(g) {
                    lemma_kaccess_keep(s, c, false, 0);
                }
            }
            lemma_cnew_parts(ch(n), d, c, p, g, s1);
            if c == WATCHED_UNKNOWN_TAG {
                lemma_cnb_unknown(s1, g, ch(n));
            } else {
                lemma_cnb_known6(s1, c, g, ch(n));
            }
        },
    }
}

/// Without pointers created from integers, the run never sets `lost` and has no wildcard tree.
pub proof fn lemma_nolost_run(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, m: nat)
    requires
        xtrace(ch, evs, tr, codes),
        no_int(evs),
        m <= evs.len(),
        tree_ok(evs.take(m as int)),
    ensures
        !tr[m as int].s.lost,
        tr[m as int].s.tree_count == 0,
    decreases m,
{
    lemma_cctx_run(ch, evs, tr, codes, m);
    lemma_cctx_get(tree_run(evs.take(m as int))->Ok_0, tr[m as int]);
    lemma_tc0(tree_run(evs.take(m as int))->Ok_0, tr[m as int]);
    if m == 0 {
        let s0 = tr[0].s;
        assert(kinit(KState { exposed_values: false, ..s0 }, s0.tracked_object_id,
            s0.tracked_offset, s0.expose_slots));
    } else {
        let k = (m - 1) as nat;
        let cur = evs.take(m as int);
        assert(cur.drop_last() =~= evs.take(k as int));
        lemma_tree_prefix(cur);
        lemma_nolost_run(ch, evs, tr, codes, k);
        lemma_cctx_run(ch, evs, tr, codes, k);
        lemma_cctx_get(tree_run(evs.take(k as int))->Ok_0, tr[k as int]);
        assert(xstep(ch, tr[k as int], evs[k as int], codes[k as int], tr[k + 1 as int]));
        assert(no_int_ev(evs[k as int]));
        lemma_nolost_step(ch, tree_run(evs.take(k as int))->Ok_0, tr[k as int], evs[k as int],
            codes[k as int], tr[m as int]);
    }
}

/// At the start, `W` and `T` are empty in both runs.
pub proof fn lemma_cwt_init(d0: XDrv, d1: XDrv)
    requires
        xinit(d0),
        xinit(d1),
    ensures
        cwt(d0, d1),
{
    let s0 = d0.s;
    let s1 = d1.s;
    assert(kinit(KState { exposed_values: false, ..s0 }, s0.tracked_object_id, s0.tracked_offset,
        s0.expose_slots));
    assert(kinit(KState { exposed_values: false, ..s1 }, s1.tracked_object_id, s1.tracked_offset,
        s1.expose_slots));
    reveal(slot_empty_fn);
}

/// The two runs along their events: the same verdicts, `W` and `T` alike.
pub proof fn lemma_cwt_run(ch0: spec_fn(nat) -> u8, ch1: spec_fn(nat) -> u8, evs: Seq<TEv>,
    keep: spec_fn(int) -> bool, n: nat, e0: Seq<TEv>, tr0: Seq<XDrv>, codes0: Seq<u8>,
    e1: Seq<TEv>, tr1: Seq<XDrv>, codes1: Seq<u8>, t: nat)
    requires
        no_int(evs),
        n > evs.len(),
        e0.len() <= evs.len(),
        e1.len() <= evs.len(),
        e0 == evs.take(e0.len() as int),
        e1 == cvirt(evs, keep, n).take(e1.len() as int),
        xtrace(ch0, e0, tr0, codes0),
        xtrace(ch1, e1, tr1, codes1),
        cwt_ch(ch0, ch1),
        t <= e0.len(),
        t <= e1.len(),
        tree_ok(evs.take(t as int)),
    ensures
        cwt(tr0[t as int], tr1[t as int]),
        forall|q: int| 0 <= q < t ==> #[trigger] codes1[q] == codes0[q],
    decreases t,
{
    hide(cwt);
    hide(xstep);
    let v = cvirt(evs, keep, n);
    if t == 0 {
        lemma_cwt_init(tr0[0], tr1[0]);
    } else {
        let u = (t - 1) as nat;
        let cur = evs.take(t as int);
        assert(cur.drop_last() =~= evs.take(u as int));
        lemma_tree_prefix(cur);
        lemma_cwt_run(ch0, ch1, evs, keep, n, e0, tr0, codes0, e1, tr1, codes1, u);
        lemma_tsim_run(evs, keep, n, u as int);
        assert(e0.take(u as int) =~= evs.take(u as int));
        assert(e1.take(u as int) =~= v.take(u as int));
        lemma_no_int_take(evs, e0.len() as int);
        lemma_cvirt_no_int(evs, keep, n);
        lemma_no_int_take(v, e1.len() as int);
        let a0 = tree_run(evs.take(u as int))->Ok_0;
        let a1 = tree_run(v.take(u as int))->Ok_0;
        theorem_kstruct(ch0, e0, tr0, codes0, u);
        theorem_kstruct(ch1, e1, tr1, codes1, u);
        lemma_no_int_take(evs, u as int);
        lemma_no_int_take(v, u as int);
        lemma_noint_main(evs.take(u as int));
        lemma_noint_main(v.take(u as int));
        lemma_nolost_run(ch0, e0, tr0, codes0, u);
        lemma_nolost_run(ch1, e1, tr1, codes1, u);
        lemma_xstr_get(a1, tr1[u as int]);
        lemma_count_bound(v.take(u as int));
        assert(e0[u as int] == evs[u as int]);
        assert(e1[u as int] == v[u as int]);
        assert(no_int_ev(evs[u as int]));
        assert(xstep(ch0, tr0[u as int], e0[u as int], codes0[u as int], tr0[u + 1 as int]));
        assert(xstep(ch1, tr1[u as int], e1[u as int], codes1[u as int], tr1[u + 1 as int]));
        assert(cwt_ev_pre(ch0, ch1, a0, a1, tr0[u as int], tr1[u as int], evs[u as int],
            v[u as int], n, codes0[u as int], tr0[u + 1 as int], codes1[u as int], tr1[u
            + 1 as int]));
        lemma_cwt_step(ch0, ch1, a0, a1, tr0[u as int], tr1[u as int], evs[u as int], v[u as int],
            n, codes0[u as int], tr0[u + 1 as int], codes1[u as int], tr1[u + 1 as int]);
    }
}

} // verus!
