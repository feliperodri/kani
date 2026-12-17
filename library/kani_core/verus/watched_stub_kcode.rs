// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! The stub theorem for the code Kani runs: the
//! `k`-slot monitor's events (`watched_kspec.rs`: `kaccess`, `knb_state`/`knb_tag`, `kend`,
//! `kdealloc`), which the mask code computes on the view `mview` (`watched_impl_m.rs`), are the
//! steps of the stub proof's instance model (`watched_stub.rs`) on the view `kvm` of slots `W`
//! and `T`, up to the first violation of either slot. So Kani's runs of a program and of the
//! same program with a footprint stub relate as the model's runs do.
//!
//! In runs without pointers created from integers (`ksinv`'s `!exposed_values`, as the code
//! theorems of `watched_kcompose.rs`) and without exposures at the tracked byte.

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::{Perm};
use crate::{WNode, WMon, WOut, WBits, WPtr, TSlot, K, kstep, w_local, w_foreign, w_step, wn_ok,
    anc_ok, new_wnode, new_is_cell, Retag, wm_access, wm_pick, wm_end, wm_end_access, wm_unprot,
    w_unprotect, strong_init};
use crate::watched_impl::{WatchedSlot, check_fn, step_fn, WATCHED_OK, WATCHED_UNKNOWN,
    WATCHED_UNKNOWN_TAG, WATCHED_EXPOSED_TAG, WATCHED_OTHER_TAG, WATCHED_PROTECTED_DEALLOC,
    WATCHED_UNKNOWN_WILDCARD, WATCHED_UNKNOWN_MANY_EXPOSED};
use crate::watched_compose::{slot_node, slot_ok, wview, same_out, code_ub, code_unsup};
use crate::watched_kspec::*;
use crate::watched_kcompose::*;
use crate::watched_stub::{SMon, SPtr, Own, SOut, SOut2, Cfg, Stmt, Ch, get, sstep, run, sacc,
    sapply, srej, sadv, bk, sfill, send, sdealloc, sretag, plain, failed, kani_fails, is_own_w,
    is_own_t, s_end, s_end_write, kt_of_w_end, kw_of_t_end, unprot_w, unprot_t, mk, set,
    strong_init as sstrong_init, Call, Entry, seg_e, seg_a, seg_f, seg_p, call_body, call_stub,
    call_wf, proof_ok, prot_closed, stmts_ok, init_cfg, args_known, theorem_stub_sound, pbody,
    proof_inst_ok, havoc_ok, nos};

verus! {

// =============================================================================================
// The view of the code's state, and of its tags
// =============================================================================================

/// The model's monitor, read off the code's state: `W` and `T` with their nodes, and which is
/// above the other.
pub open spec fn kvm(s: KState) -> SMon {
    SMon {
        w: wview(s.w),
        t: wview(s.t),
        tw: s.w.chosen && s.t.chosen && s.w.anc & 2u8 != 0u8,
        wt: s.w.chosen && s.t.chosen && s.t.anc & 1u8 != 0u8,
    }
}

/// The model's pointer for a code tag: the slots above it, and whether it is `W`'s or `T`'s own
/// reference; a tag above `0xE0` (unknown, another allocation's, created from an integer) is
/// unknown.
pub open spec fn kptr(s: KState, tag: u8) -> SPtr {
    if tag <= 0xE0u8 {
        SPtr::Tag {
            w: kbelow(tag) & 1u8 != 0u8,
            t: kbelow(tag) & 2u8 != 0u8,
            own: if kis_w(s, tag) { Own::W } else if kis_t(s, tag) { Own::T } else { Own::No },
        }
    } else {
        SPtr::Unknown
    }
}

/// The model's views of the two watched monitors are its slots.
pub proof fn lemma_kvm_views(s: KState)
    requires ksinv(s),
    ensures
        kview_wt(s).w == kvm(s).w,
        kview_tw(s).w == kvm(s).t,
        kvm(s).tw == (kview_wt(s).w_under_t && kvm(s).w is Some),
        kvm(s).wt == (kview_tw(s).w_under_t && kvm(s).t is Some),
{
}

/// An access through a tag above `0xE0` is undecided.
pub proof fn lemma_k_unknown_access(s: KState, tag: u8, wr: bool)
    requires ksinv(s), tag > 0xE0u8,
    ensures kaccess(s, tag, wr, true).0 == WATCHED_UNKNOWN, kdealloc(s, tag, true).0 == WATCHED_UNKNOWN,
{
    hide(kwild);
    hide(kapply);
    hide(kwrote);
    assert(kbelow(tag) == 0u8);
}

/// No bit of zero survives a mask.
pub proof fn lemma_zero_masked(c: u8)
    ensures (0u8 & !3u8 & !c) == 0u8, (0u8 & !c) == 0u8, (0u8 & c) == 0u8,
{
    assert((0u8 & !3u8 & !c) == 0u8 && (0u8 & !c) == 0u8 && (0u8 & c) == 0u8) by (bit_vector);
}

/// A new borrow that fills no slot keeps the `Cell` slots and the exposed `Cell`s
/// (`knb_state`'s `cell` and `cexposed` with nothing picked).
pub proof fn lemma_nb_cell_none(cell: u8, cexp: u8, m: u8)
    ensures (0u8 & m) | (!0u8 & cell) == cell, cexp & !0u8 == cexp,
{
    assert((0u8 & m) | (!0u8 & cell) == cell && cexp & !0u8 == cexp) by (bit_vector);
}

/// The invariant's facts about `Cell` slots: `W` and `T` are none, and only chosen slots have an
/// exposed `Cell`.
pub proof fn lemma_ksinv_cells(s: KState)
    requires ksinv(s),
    ensures s.cell & 3u8 == 0u8, s.cexposed & !kchosen(s) == 0u8,
{
    reveal(ksinv);
}

/// A new borrow that is no `Cell` and fills `W` keeps them: `W` is no `Cell` slot, and a slot no
/// one chose has no exposed `Cell`.
pub proof fn lemma_nb_cell_w(cell: u8, cexp: u8, c: u8)
    requires cell & 3u8 == 0u8, cexp & !c == 0u8, c & 1u8 == 0u8,
    ensures (1u8 & 0u8) | (!1u8 & cell) == cell, cexp & !1u8 == cexp,
{
    assert((1u8 & 0u8) | (!1u8 & cell) == cell) by (bit_vector)
        requires cell & 3u8 == 0u8;
    assert(cexp & !1u8 == cexp) by (bit_vector)
        requires cexp & !c == 0u8, c & 1u8 == 0u8;
}

pub proof fn lemma_kend_plan_unknown(s: KState, tag: u8)
    requires tag > 0xE0u8,
    ensures ({
        let p = kend_plan(s, tag);
        !p.known && p.below == 0u8 && p.ends == 0u8 && !p.is_w && !p.is_t && !p.skipped
    }),
{
    hide(kwild_slots);
    hide(kslot_of);
    assert((0u8 & !3u8) == 0u8 && (0u8 & 1u8) == 0u8 && (0u8 & 2u8) == 0u8) by (bit_vector);
    lemma_zero_masked(s.cell);
    assert(kbelow(tag) == 0u8);
}

pub proof fn lemma_kend_acc_unknown(s: KState, s1: KState, tag: u8)
    requires tag > 0xE0u8,
    ensures ({
        let a = kend_acc(s, s1, tag);
        !a.go && a.local == 0u8 && a.foreign == 0u8 && !a.in_wild_tree && !a.many
    }),
{
    hide(kwild_slots);
    hide(kslot_of);
    hide(kholders);
    hide(kskipped);
    hide(kexposed);
    hide(kchosen);
    lemma_kend_plan_unknown(s, tag);
}

/// The bits of 0.
pub proof fn lemma_zero_bits()
    ensures
        (0u8 & 1u8) == 0u8, (0u8 & 2u8) == 0u8, (0u8 & 4u8) == 0u8, (0u8 & 8u8) == 0u8,
        (0u8 & 16u8) == 0u8, (0u8 & 32u8) == 0u8, (0u8 & 3u8) == 0u8, (0u8 & !3u8) == 0u8,
{
    assert((0u8 & 1u8) == 0u8 && (0u8 & 2u8) == 0u8 && (0u8 & 4u8) == 0u8 && (0u8 & 8u8) == 0u8
        && (0u8 & 16u8) == 0u8 && (0u8 & 32u8) == 0u8 && (0u8 & 3u8) == 0u8 && (0u8 & !3u8) == 0u8)
        by (bit_vector);
}

/// The end of a protector through a tag above `0xE0` changes neither `W` nor `T`.
#[verifier::spinoff_prover]
pub proof fn lemma_k_unknown_end(s: KState, tag: u8)
    requires ksinv(s), tag > 0xE0u8,
    ensures
        kend(s, tag).0 == WATCHED_OK,
        kvm(kend(s, tag).1) == kvm(s),
        ksinv(kend(s, tag).1),
        same_wt_k(s, kend(s, tag).1),
{
    hide(kapply);
    hide(kunprotect);
    hide(ksinv);
    hide(kend_skip);
    hide(kend_acc);
    hide(kend_plan);
    hide(kview_wt);
    hide(kview_tw);
    hide(step_fn);
    hide(crate::watched_impl::unprotect_fn);
    lemma_zero_bits();
    lemma_kend_plan_unknown(s, tag);
    lemma_kend_skip_inv(s, tag);
    let p = kend_plan(s, tag);
    let s1 = kend_skip(s, tag);
    lemma_kend_acc_unknown(s, s1, tag);
    let a = kend_acc(s, s1, tag);
    let r = kapply(s1, a.local, a.foreign, a.go && a.is_write);
    assert(!(a.go && a.is_write));
    lemma_kapply_shape(s1, 0u8, 0u8, false);
    lemma_kapply_same(s1, 0u8, 0u8, false);
    crate::watched_compose::lemma_slot_none(s1.w, false);
    crate::watched_compose::lemma_slot_none(s1.t, false);
    assert(r.0 == WATCHED_OK);
    assert(r.1.w == s1.w && r.1.t == s1.t);
    let f = kunprotect(r.1, p.ends);
    lemma_kunprotect_shape(r.1, 0u8);
    lemma_kunprotect_keeps(r.1, 0u8);
    crate::watched_compose::lemma_unprotect_keep(r.1.w, false);
    crate::watched_compose::lemma_unprotect_keep(r.1.t, false);
    assert(f.w == s1.w && f.t == s1.t);
    // Nothing is lost (`lost`), and an unknown tag names no slot, so it is no orphan.
    assert(!s.lost) by {
        reveal(ksinv);
    }
    assert(!(p.below != 0u8 && p.kind == 1u8 && p.ends == 0u8));
    assert(kend(s, tag) == (r.0, f));
    reveal(kview_wt);
    reveal(kview_tw);
    assert(kvm(f) == kvm(s1));
    assert(kvm(s1) == kvm(s)) by {
        assert(kview_wt(s1).w == kview_wt(s).w);
        assert(kview_tw(s1).w == kview_tw(s).w);
    }
    assert(same_wt_k(s1, f));
    reveal(ksinv);
    lemma_ksinv_transfer(s1, f);
}

// =============================================================================================
// Accesses and deallocations through known tags
// =============================================================================================

/// A watched monitor's access, on its slot: rejected exactly when the model's slot rejects it.
pub proof fn lemma_view_acc(m: WMon, b: WBits, wr: bool)
    requires !b.wild, m.w is Some ==> !m.w->Some_0.cell,
    ensures
        (wm_access(m, WPtr::Bits(b), wr) is Ub) == srej(m.w, bk(b.w), wr),
        wm_access(m, WPtr::Bits(b), wr) is Ok ==> wm_access(m, WPtr::Bits(b), wr)->Ok_0.w == sadv(
            m.w, bk(b.w), wr),
        !(wm_access(m, WPtr::Bits(b), wr) is Unsup),
{
    crate::watched_compose::lemma_wm_access_bits(m, b, wr);
}

/// The model's access step, from the two watched monitors' steps.
pub proof fn lemma_sacc_views(m: SMon, o1: WOut, o2: WOut, m1: WMon, m2: WMon, bw: bool, bt: bool,
    wr: bool)
    requires
        m1.w == m.w,
        m2.w == m.t,
        (o1 is Ub) == srej(m.w, bk(bw), wr),
        (o2 is Ub) == srej(m.t, bk(bt), wr),
        !(o1 is Unsup) && !(o2 is Unsup),
        o1 is Ok ==> o1->Ok_0.w == sadv(m.w, bk(bw), wr),
        o2 is Ok ==> o2->Ok_0.w == sadv(m.t, bk(bt), wr),
    ensures
        (sacc(m, bw, bt, wr) is Ok) == (o1 is Ok && o2 is Ok),
        sacc(m, bw, bt, wr) is Ok ==> (sacc(m, bw, bt, wr)->Ok_0 == SMon { w: o1->Ok_0.w, t: o2->Ok_0.w,
            ..m }),
        sacc(m, bw, bt, wr) == SOut2::Ub(true) ==> o1 is Ub,
        sacc(m, bw, bt, wr) == SOut2::Ub(false) ==> o1 is Ok,
{
}

/// An access through a known tag: the code's verdict is `W`'s, and when neither slot rejects
/// it, the code's new state is the model's.
#[verifier::spinoff_prover]
pub proof fn lemma_k_acc(s: KState, tag: u8, wr: bool)
    requires ksinv(s), ktag_inv(s, tag),
    ensures ({
        let r = kaccess(s, tag, wr, true);
        let o = sacc(kvm(s), kbelow(tag) & 1u8 != 0u8, kbelow(tag) & 2u8 != 0u8, wr);
        &&& o is Ok ==> (r.0 == WATCHED_OK && ksinv(r.1) && kvm(r.1) == o->Ok_0 && same_wt_k(s,
            r.1) && (!wr ==> kread_mark(r.1, tag)))
        &&& o == SOut2::Ub(true) ==> code_ub(r.0)
        &&& o == SOut2::Ub(false) ==> r.0 == WATCHED_OK
        &&& o is Ok ==> ((r.1.w.protected && r.1.w.strong && r.1.w.initialized) == (kvm(r.1).w is Some
            && strong_init(kvm(r.1).w->Some_0)))
    }),
{
    hide(kaccess);
    hide(kview_wt);
    hide(kview_tw);
    lemma_kc_access_known(s, tag, wr);
    let r = kaccess(s, tag, wr, true);
    let b1 = kbits_of(tag, 1u8, 2u8);
    let b2 = kbits_of(tag, 2u8, 1u8);
    let o1 = wm_access(kview_wt(s), WPtr::Bits(b1), wr);
    let o2 = wm_access(kview_tw(s), WPtr::Bits(b2), wr);
    reveal(kview_wt);
    reveal(kview_tw);
    lemma_view_acc(kview_wt(s), b1, wr);
    lemma_view_acc(kview_tw(s), b2, wr);
    let m = kvm(s);
    lemma_sacc_views(m, o1, o2, kview_wt(s), kview_tw(s), b1.w, b2.w, wr);
    assert(b2.w == (kbelow(tag) & 2u8 != 0u8));
    assert(b1.w == (kbelow(tag) & 1u8 != 0u8));
    let o = sacc(m, b1.w, b2.w, wr);
    if o is Ok {
        assert(kview_wt(r.1).w == o1->Ok_0.w);
        assert(kview_tw(r.1).w == o2->Ok_0.w);
        assert(kvm(r.1) == o->Ok_0);
    }
}

/// A deallocation through a known tag.
#[verifier::spinoff_prover]
pub proof fn lemma_k_dealloc(s: KState, tag: u8)
    requires ksinv(s), ktag_inv(s, tag),
    ensures ({
        let r = kdealloc(s, tag, true);
        let a = sacc(kvm(s), kbelow(tag) & 1u8 != 0u8, kbelow(tag) & 2u8 != 0u8, true);
        let o: SOut2 = match a {
            SOut2::Ub(x) => SOut2::Ub(x),
            SOut2::Ok(m1) => if sstrong_init(m1.w) || sstrong_init(m1.t) {
                SOut2::Ub(sstrong_init(m1.w))
            } else {
                SOut2::Ok(m1)
            },
        };
        &&& o is Ok ==> (r.0 == WATCHED_OK && ksinv(r.1) && kvm(r.1) == o->Ok_0 && same_wt_k(s, r.1))
        &&& o == SOut2::Ub(true) ==> code_ub(r.0)
    }),
{
    hide(kaccess);
    lemma_k_acc(s, tag, true);
    let ra = kaccess(s, tag, true, true);
    if ra.1.w.chosen {
        assert(!slot_node(ra.1.w).cell);
    }
    assert(kdealloc(s, tag, true) == (if ra.0 != WATCHED_OK { ra } else if ra.1.w.protected
        && ra.1.w.strong && ra.1.w.initialized { (WATCHED_PROTECTED_DEALLOC, ra.1) } else { (
    WATCHED_OK, ra.1) }));
}

// =============================================================================================
// Retags through known tags
// =============================================================================================

/// The model's choice for a code choice: `W` (0), `T` (1), none (an exposure slot or nothing).
pub open spec fn mch(ch: u8) -> Ch {
    if ch == 0 { Ch::W } else if ch == 1 { Ch::T } else { Ch::No }
}

/// The code's choice for a model choice.
pub open spec fn kch(ch: Ch) -> u8 {
    match ch {
        Ch::W => 0u8,
        Ch::T => 1u8,
        Ch::No => 6u8,
    }
}

pub proof fn lemma_mch_kch(ch: Ch)
    ensures mch(kch(ch)) == ch,
{
}

/// The new tag of a retag from a known tag (after its read): the model's fill on the view.
#[verifier::spinoff_prover]
pub proof fn lemma_k_nb(s0: KState, tag: u8, g: Retag, ch: u8)
    requires
        ksinv(s0),
        ktag_inv(s0, tag),
        g.covers && !new_is_cell(g) ==> kread_mark(s0, tag),
    ensures ({
        let s = knb_state(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
            g.is_strong, ch, true);
        let r = knb_tag(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
            ch, true);
        let bw = kbelow(tag) & 1u8 != 0u8;
        let bt = kbelow(tag) & 2u8 != 0u8;
        &&& ksinv(s)
        &&& ktag_inv(s, r)
        &&& !new_is_cell(g) ==> (kvm(s) == sfill(kvm(s0), bw, bt, g, mch(ch)).0 && kptr(s, r) == sfill(
            kvm(s0), bw, bt, g, mch(ch)).1)
        &&& new_is_cell(g) ==> (kvm(s) == kvm(s0) && kptr(s, r) == SPtr::Tag { w: bw, t: bt, own: Own::No })
        &&& forall|t2: u8| #[trigger] ktag_inv(s0, t2) ==> ktag_inv(s, t2) && kptr(s, t2) == kptr(s0, t2)
    }),
{
    hide(knb_state);
    hide(knb_tag);
    hide(ksinv);
    hide(kview_wt);
    hide(kview_tw);
    lemma_kc_new_known(s0, knb_state(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared,
        g.is_protected, g.is_strong, ch, true), tag, g, ch);
    let s = knb_state(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        g.is_strong, ch, true);
    let r = knb_tag(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected, ch,
        true);
    let pl = knb_plan(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected, ch,
        true);
    let b1 = kbits_of(tag, 1u8, 2u8);
    let b2 = kbits_of(tag, 2u8, 1u8);
    let mb1 = wm_pick(kview_wt(s0), b1, g, pl.pick_w, pl.pick_t);
    let mb2 = wm_pick(kview_tw(s0), b2, g, pl.pick_t, pl.pick_w);
    reveal(kview_wt);
    reveal(kview_tw);
    reveal(ksinv);
    assert(ktag_inv(s0, tag));
    assert(pl.pick_w == (!new_is_cell(g) && ch == 0 && !s0.w.chosen));
    assert(pl.pick_t == (!new_is_cell(g) && ch == 1 && !s0.t.chosen && g.is_protected));
    assert(kview_wt(s).w == mb1.0.w);
    assert(kview_tw(s).w == mb2.0.w);
    assert(kbits_of(r, 1u8, 2u8) == mb1.1);
    if pl.pick_w {
        assert(s0.t.anc & 1u8 == 0u8);
    }
    if pl.pick_t {
        assert(s0.w.anc & 2u8 == 0u8);
    }
    assert forall|t2: u8| #[trigger] ktag_inv(s0, t2) implies ktag_inv(s, t2) && kptr(s, t2) == kptr(s0,
        t2) by {
        assert(ktag_inv(s, t2) && kis_w(s, t2) == kis_w(s0, t2) && kis_t(s, t2) == kis_t(s0, t2));
    }
}

// =============================================================================================
// Protector ends
// =============================================================================================

/// The monitor part of the model's protector end (`send`).
pub open spec fn send_m(m: SMon, p: SPtr) -> SOut2 {
    match p {
        SPtr::Tag { own: Own::W, .. } => if m.w is None {
            SOut2::Ok(m)
        } else if s_end(m.w->Some_0) {
            match sapply(m, K::L, kt_of_w_end(m), s_end_write(m.w->Some_0)) {
                SOut2::Ub(x) => SOut2::Ub(x),
                SOut2::Ok(m1) => SOut2::Ok(unprot_w(m1)),
            }
        } else {
            SOut2::Ok(unprot_w(m))
        },
        SPtr::Tag { own: Own::T, .. } => if m.t is None {
            SOut2::Ok(m)
        } else if s_end(m.t->Some_0) {
            match sapply(m, kw_of_t_end(m), K::L, s_end_write(m.t->Some_0)) {
                SOut2::Ub(x) => SOut2::Ub(x),
                SOut2::Ok(m1) => SOut2::Ok(unprot_t(m1)),
            }
        } else {
            SOut2::Ok(unprot_t(m))
        },
        _ => SOut2::Ok(m),
    }
}

pub proof fn lemma_send_m(c: Cfg, v: nat)
    ensures
        send(c, v) == (match send_m(c.m, get(c.env, v)) {
            SOut2::Ok(m2) => SOut::Ok(mk(m2, c.env)),
            SOut2::Ub(x) => SOut::Ub(x),
        }),
{
}

/// The other slot at the end of a slot's own protector, in the view that watches it as `w`.
pub proof fn lemma_end_other_view(m: WMon, b: WBits, n: WNode, k: K, wr: bool)
    requires
        !b.wild,
        m.w is Some ==> !m.w->Some_0.cell,
        m.w_main,
        m.t == TSlot::Open(if n.perm == Perm::Active { crate::Summ::Written } else if n.initialized {
            crate::Summ::Read } else { crate::Summ::Nothing }, true),
        n.initialized,
        wr == (n.perm == Perm::Active),
        m.w is Some ==> (k == (if m.w_under_t { K::N } else if b.w { K::L } else { K::F })),
    ensures
        m.w is None ==> wm_end(m, b, false, true) == WOut::Ok(wm_unprot(m, false, true)),
        m.w is Some ==> (wm_end(m, b, false, true) is Ub) == (kstep(m.w->Some_0, k, wr) is None),
        m.w is Some ==> !(wm_end(m, b, false, true) is Unsup),
        (m.w is Some && wm_end(m, b, false, true) is Ok) ==> wm_end(m, b, false, true)->Ok_0.w == Some(
            kstep(m.w->Some_0, k, wr)->Some_0),
{
}

/// The end of `W`'s own reference's protector.
#[verifier::spinoff_prover]
pub proof fn lemma_k_end_w(s: KState, tag: u8)
    requires ksinv(s), ktag_inv(s, tag), kis_w(s, tag),
    ensures ({
        let r = kend(s, tag);
        let o = send_m(kvm(s), kptr(s, tag));
        &&& o is Ok ==> (r.0 == WATCHED_OK && ksinv(r.1) && kvm(r.1) == o->Ok_0 && same_wt_k(s, r.1))
        &&& !(o == SOut2::Ub(true))
    }),
{
    hide(kend);
    hide(ksinv);
    hide(wm_end);
    lemma_kc_end_w(s, tag);
    let r = kend(s, tag);
    let b1 = kbits_of(tag, 1u8, 2u8);
    let b2 = kbits_of(tag, 2u8, 1u8);
    let vw = kview_wt(s);
    let vt = kview_tw(s);
    let o1 = wm_end(vw, b1, true, false);
    let o2 = wm_end(vt, b2, false, true);
    reveal(ksinv);
    let m = kvm(s);
    let nw = slot_node(s.w);
    assert(kptr(s, tag) is Tag && kptr(s, tag)->Tag_own is W);
    assert(m.w == Some(nw));
    reveal(wm_end);
    assert(o1 == WOut::Ok(wm_unprot(vw, true, false)));
    crate::watched_stub::lemma_sn_unprotect(nw);
    if s_end(nw) {
        crate::watched_stub::lemma_end_self(nw);
        let wr = s_end_write(nw);
        let k = kt_of_w_end(m);
        assert(kbelow(tag) == s.w.anc);
        assert(b2.w == (s.w.anc & 2u8 != 0u8));
        lemma_end_other_view(vt, b2, nw, k, wr);
        if m.t is Some {
            assert(vt.w == m.t);
        }
    } else {
        assert(vt.t is Closed || vt.t == TSlot::Open(crate::Summ::Nothing, true));
    }
}

/// The end of `T`'s own reference's protector.
#[verifier::spinoff_prover]
pub proof fn lemma_k_end_t(s: KState, tag: u8)
    requires ksinv(s), ktag_inv(s, tag), kis_t(s, tag),
    ensures ({
        let r = kend(s, tag);
        let o = send_m(kvm(s), kptr(s, tag));
        &&& o is Ok ==> (r.0 == WATCHED_OK && ksinv(r.1) && kvm(r.1) == o->Ok_0 && same_wt_k(s, r.1))
        &&& o == SOut2::Ub(true) ==> code_ub(r.0)
    }),
{
    hide(kend);
    hide(ksinv);
    hide(wm_end);
    lemma_kc_end_t(s, tag);
    let r = kend(s, tag);
    let b1 = kbits_of(tag, 1u8, 2u8);
    let b2 = kbits_of(tag, 2u8, 1u8);
    let vw = kview_wt(s);
    let vt = kview_tw(s);
    let o1 = wm_end(vw, b1, false, true);
    let o2 = wm_end(vt, b2, true, false);
    reveal(ksinv);
    let m = kvm(s);
    let nt = slot_node(s.t);
    assert(!kis_w(s, tag));
    assert(kptr(s, tag) is Tag && kptr(s, tag)->Tag_own is T);
    assert(m.t == Some(nt));
    reveal(wm_end);
    assert(o2 == WOut::Ok(wm_unprot(vt, true, false)));
    crate::watched_stub::lemma_sn_unprotect(nt);
    if s_end(nt) {
        crate::watched_stub::lemma_end_self(nt);
        let wr = s_end_write(nt);
        let k = kw_of_t_end(m);
        assert(kbelow(tag) == s.t.anc);
        assert(b1.w == (s.t.anc & 1u8 != 0u8));
        lemma_end_other_view(vw, b1, nt, k, wr);
        if m.w is Some {
            assert(vw.w == m.w);
        }
    } else {
        assert(vw.t is Closed || vw.t == TSlot::Open(crate::Summ::Nothing, true));
    }
}

/// The end of a protector through a known tag that is neither slot's own reference.
pub proof fn lemma_k_end_none(s: KState, tag: u8)
    requires ksinv(s), ktag_inv(s, tag), !kis_w(s, tag), !kis_t(s, tag),
    ensures ({
        let r = kend(s, tag);
        &&& send_m(kvm(s), kptr(s, tag)) == SOut2::Ok(kvm(s))
        &&& r.0 == WATCHED_OK && ksinv(r.1) && kvm(r.1) == kvm(s) && same_wt_k(s, r.1)
    }),
{
    hide(kend);
    lemma_kc_end_none(s, tag);
}

/// Every protector end.
pub proof fn lemma_k_end(s: KState, tag: u8)
    requires ksinv(s), tag <= 0xE0u8 ==> ktag_inv(s, tag),
    ensures ({
        let r = kend(s, tag);
        let o = send_m(kvm(s), kptr(s, tag));
        &&& o is Ok ==> (r.0 == WATCHED_OK && ksinv(r.1) && kvm(r.1) == o->Ok_0 && same_wt_k(s, r.1))
        &&& o == SOut2::Ub(true) ==> code_ub(r.0)
    }),
{
    if tag > 0xE0u8 {
        lemma_k_unknown_end(s, tag);
    } else if kis_w(s, tag) {
        lemma_k_end_w(s, tag);
    } else if kis_t(s, tag) {
        lemma_k_end_t(s, tag);
    } else {
        lemma_k_end_none(s, tag);
    }
}

/// The plan of a retag from a tag above `0xE0`: nothing is filled.
pub proof fn lemma_k_nb_unknown_plan(s0: KState, tag: u8, g: Retag, ch: u8)
    requires !s0.exposed_values, tag > 0xE0u8,
    ensures ({
        let pl = knb_plan(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
            ch, true);
        &&& !pl.fresh && !pl.grow && !pl.pick_w && !pl.pick_t && !pl.pick_e1 && !pl.pick_e2
            && !pl.pick_e3 && !pl.pick_e4
        &&& pl.other || pl.unknown
        &&& pl.other == (tag == WATCHED_OTHER_TAG)
        &&& !pl.tree_full
        &&& pl.picked == 0u8
    }),
{
    hide(ktree_of);
    assert((0u8 | 0u8 | 0u8 | 0u8 | 0u8 | 0u8) == 0u8) by (bit_vector);
}

/// A retag from a tag above `0xE0` fills nothing, changes neither slot, and gives a tag above
/// `0xE0`.
#[verifier::spinoff_prover]
pub proof fn lemma_k_nb_unknown(s0: KState, tag: u8, g: Retag, ch: u8)
    requires ksinv(s0), tag > 0xE0u8,
    ensures ({
        let s = knb_state(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
            g.is_strong, ch, true);
        &&& s.w == s0.w && s.t == s0.t
        &&& ksinv(s)
        &&& same_wt_k(s0, s)
        &&& knb_tag(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected, ch,
            true) > 0xE0u8
        &&& knb_tag(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected, ch,
            true) != WATCHED_EXPOSED_TAG
        &&& tag == WATCHED_UNKNOWN_TAG ==> knb_tag(s0, tag, true, g.covers, g.in_cell, g.freeze,
            g.is_shared, g.is_protected, ch, true) == WATCHED_UNKNOWN_TAG
    }),
{
    hide(knb_plan);
    hide(ktree_of);
    lemma_k_nb_unknown_plan(s0, tag, g, ch);
    let pl = knb_plan(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        ch, true);
    let a = s0.any_write;
    // The fill's arguments as `knb_state` passes them (a `Cell` is no reference's slot).
    let cv = g.covers && !pl.is_cell;
    let sh = g.is_shared && !pl.is_cell;
    let pr = g.is_protected && !pl.is_cell;
    crate::watched_compose::lemma_slot_nofill(s0.w, pl.anc, pl.tree, cv, pl.interior, sh, pr,
        g.is_strong, a);
    crate::watched_compose::lemma_slot_nofill(s0.t, pl.anc, pl.tree, cv, pl.interior, sh, pr,
        g.is_strong, a);
    crate::watched_compose::lemma_slot_nofill(s0.e1, pl.anc, pl.tree, cv, pl.interior, sh, pr,
        g.is_strong, a);
    crate::watched_compose::lemma_slot_nofill(s0.e2, pl.anc, pl.tree, cv, pl.interior, sh, pr,
        g.is_strong, a);
    crate::watched_compose::lemma_slot_nofill(s0.e3, pl.anc, pl.tree, cv, pl.interior, sh, pr,
        g.is_strong, a);
    crate::watched_compose::lemma_slot_nofill(s0.e4, pl.anc, pl.tree, cv, pl.interior, sh, pr,
        g.is_strong, a);
    // Nothing is picked from an unknown parent.
    lemma_nb_cell_none(s0.cell, s0.cexposed, if pl.is_cell { 0xFFu8 } else { 0u8 });
    let s = knb_state(s0, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        g.is_strong, ch, true);
    assert(knew_tree(s0, false) == s0);
    assert(s.w == s0.w && s.t == s0.t && s.e1 == s0.e1 && s.e2 == s0.e2 && s.e3 == s0.e3
        && s.e4 == s0.e4);
    assert(s.tree_count == s0.tree_count && s.exposed_values == s0.exposed_values);
    assert(same_wt_k(s0, s));
    // No wildcard tree is full here, so the retag loses nothing (`lost`).
    assert(s.lost == s0.lost);
    lemma_ksinv_transfer(s0, s);
}

// =============================================================================================
// The code's runs
// =============================================================================================

/// The code's configuration: its monitor's state and the tag local of each pointer variable.
pub struct KCfg {
    pub s: KState,
    pub tags: Map<nat, u8>,
    /// A footprint stub has begun (`watched_fp_stub_begin`): from here on an exposure the run's
    /// slots cannot follow marks the state instead of stopping the run (`fp_expose_stop`).
    pub stubbed: bool,
}

pub open spec fn ktag(c: KCfg, v: nat) -> u8 {
    if c.tags.dom().contains(v) { c.tags[v] } else { WATCHED_UNKNOWN_TAG }
}

/// A step of the code: the run goes on, a check fails (Kani reports it), or the run stops (an
/// exposure this run's slots cannot follow, which another run's can: `assume(false)`).
pub enum KOut {
    Ok(KCfg),
    Fail,
    Stop,
}

pub open spec fn kres(code: u8, c: KCfg, s2: KState) -> KOut {
    if code == WATCHED_OK { KOut::Ok(KCfg { s: s2, ..c }) } else { KOut::Fail }
}

/// The events Kani's instrumentation emits for a statement at the tracked byte: an access
/// (`watched_access_hint`), a retag (its read, then `watched_new_borrow_hint` with the code's
/// choice), a protector end, a deallocation; tag locals move with the pointers (a raw pointer
/// argument passes its tag byte); a pointer created from an integer has the tag
/// `WATCHED_EXPOSED_TAG`.
pub open spec fn kstep_st(c: KCfg, st: Stmt, ch: u8) -> KOut {
    match st {
        Stmt::Acc { v, wr } => {
            let r = kaccess(c.s, ktag(c, v), wr, true);
            kres(r.0, c, r.1)
        },
        Stmt::Retag { dst, src, g } => {
            let p = ktag(c, src);
            let r = if g.covers && !new_is_cell(g) { kaccess(c.s, p, false, true) } else { (
            WATCHED_OK, c.s) };
            if r.0 != WATCHED_OK {
                KOut::Fail
            } else {
                KOut::Ok(KCfg {
                    s: knb_state(r.1, p, true, g.covers, g.in_cell, g.freeze, g.is_shared,
                        g.is_protected, g.is_strong, ch, true),
                    tags: c.tags.insert(dst, knb_tag(r.1, p, true, g.covers, g.in_cell, g.freeze,
                        g.is_shared, g.is_protected, ch, true)),
                    stubbed: c.stubbed,
                })
            }
        },
        Stmt::End { v } => {
            let r = kend(c.s, ktag(c, v));
            kres(r.0, c, r.1)
        },
        Stmt::Dealloc { v } => {
            let r = kdealloc(c.s, ktag(c, v), true);
            kres(r.0, c, r.1)
        },
        Stmt::Copy { dst, src } => KOut::Ok(KCfg { tags: c.tags.insert(dst, ktag(c, src)), ..c }),
        Stmt::Pass { dst, src } => KOut::Ok(KCfg { tags: c.tags.insert(dst, ktag(c, src)), ..c }),
        Stmt::Forget { dst } => KOut::Ok(KCfg { tags: c.tags.insert(dst, WATCHED_UNKNOWN_TAG), ..c }),
        Stmt::Root { dst } => KOut::Ok(KCfg { tags: c.tags.insert(dst, 0u8), ..c }),
        Stmt::Expose { v } => {
            let r = kexpose(c.s, ktag(c, v), true);
            if r.0 {
                KOut::Ok(KCfg { s: r.1, ..c })
            } else if c.stubbed {
                KOut::Ok(KCfg { s: KState { many_exposed: true, ..c.s }, ..c })
            } else {
                KOut::Stop
            }
        },
        Stmt::Wild => {
            let r = kaccess(c.s, WATCHED_EXPOSED_TAG, false, true);
            kres(r.0, c, r.1)
        },
        Stmt::Check { v, on } => if on && ktag(c, v) > 0xE0u8 { KOut::Fail } else { KOut::Ok(c) },
        // Keeps are outside these code theorems' fragment (`kst_ok`; `watched_stub_kkeep.rs`).
        Stmt::Keep { .. } => KOut::Fail,
        _ => KOut::Ok(c),
    }
}

/// The code's run, stopped at the first failed check.
pub open spec fn krun(c: KCfg, ss: Seq<Stmt>, chs: Seq<u8>) -> KOut
    decreases ss.len(),
{
    if ss.len() == 0 {
        KOut::Ok(c)
    } else {
        match kstep_st(c, ss[0], chs[0]) {
            KOut::Ok(c2) => krun(c2, ss.drop_first(), chs.drop_first()),
            KOut::Fail => KOut::Fail,
            KOut::Stop => KOut::Stop,
        }
    }
}

/// A variable of the code and of the model: the code's tag satisfies the invariants (or is the
/// unknown tag), and the model's pointer is the tag's view (or, outside protector variables, the
/// view without its own reference, as the model passes raw pointer arguments).
pub open spec fn kvar(s: KState, tag: u8, p: SPtr, inpv: bool) -> bool {
    &&& tag <= 0xE0u8 ==> ktag_inv(s, tag)
    &&& tag <= 0xE0u8 || tag == WATCHED_UNKNOWN_TAG
    &&& p == kptr(s, tag) || (!inpv && p == plain(kptr(s, tag)))
}

pub open spec fn kvar_at(kc: KCfg, c: Cfg, pv: ISet<nat>, v: nat) -> bool {
    kvar(kc.s, ktag(kc, v), get(c.env, v), pv.contains(v))
}

pub open spec fn kcorr(kc: KCfg, c: Cfg, pv: ISet<nat>) -> bool {
    &&& ksinv(kc.s)
    &&& kvm(kc.s) == c.m
    &&& forall|v: nat| #[trigger] kvar_at(kc, c, pv, v)
}

/// The statements this part covers: protector ends through protector variables, which no copy
/// writes (the instrumentation's).
pub open spec fn kst_ok(st: Stmt, pv: ISet<nat>) -> bool {
    &&& st matches Stmt::End { v } ==> pv.contains(v)
    &&& st matches Stmt::Copy { dst, .. } ==> !pv.contains(dst)
    &&& st matches Stmt::Pass { dst, .. } ==> !pv.contains(dst)
    &&& !(st is Keep)
}

pub open spec fn kst_oks(ss: Seq<Stmt>, pv: ISet<nat>) -> bool {
    forall|i: int| 0 <= i < ss.len() ==> kst_ok(#[trigger] ss[i], pv)
}

/// No exposure: the caller's prefix (Kani's check: no exposure into the tracked allocation
/// before a stub's gate).
pub open spec fn noexp(ss: Seq<Stmt>) -> bool {
    forall|i: int| 0 <= i < ss.len() ==> !(#[trigger] ss[i] is Expose)
}


// =============================================================================================
// One step
// =============================================================================================

/// The tags the invariants hold for keep them, and their views.
pub open spec fn tags_keep(s: KState, s2: KState) -> bool {
    forall|t2: u8| #[trigger] ktag_inv(s, t2) ==> ktag_inv(s2, t2) && kptr(s2, t2) == kptr(s, t2)
}

pub proof fn lemma_tags_keep(s: KState, s2: KState)
    requires same_tags(s, s2),
    ensures tags_keep(s, s2),
{
    assert forall|t2: u8| #[trigger] ktag_inv(s, t2) implies ktag_inv(s2, t2) && kptr(s2, t2) == kptr(
        s, t2) by {
        lemma_same_wt_k(s, s2, t2);
    }
}

pub proof fn lemma_same_keep(s: KState, s2: KState)
    requires same_wt_k(s, s2),
    ensures tags_keep(s, s2),
{
    assert forall|t2: u8| #[trigger] ktag_inv(s, t2) implies ktag_inv(s2, t2) && kptr(s2, t2) == kptr(
        s, t2) by {
        lemma_same_wt_k(s, s2, t2);
    }
}

/// The correspondence after a step that changes the state only.
pub proof fn lemma_kcorr_keep(kc: KCfg, c: Cfg, pv: ISet<nat>, s2: KState, m2: SMon)
    requires kcorr(kc, c, pv), ksinv(s2), tags_keep(kc.s, s2), kvm(s2) == m2,
    ensures kcorr(KCfg { s: s2, ..kc }, mk(m2, c.env), pv),
{
    let kc2 = KCfg { s: s2, ..kc };
    assert forall|v: nat| #[trigger] kvar_at(kc2, mk(m2, c.env), pv, v) by {
        assert(kvar_at(kc, c, pv, v));
        let t = ktag(kc, v);
        if t <= 0xE0u8 {
            assert(ktag_inv(kc.s, t));
        }
    }
}

/// The correspondence after a step that sets a variable.
pub proof fn lemma_kcorr_set(kc: KCfg, c: Cfg, pv: ISet<nat>, dst: nat, tag: u8, p: SPtr)
    requires kcorr(kc, c, pv), kvar(kc.s, tag, p, pv.contains(dst)),
    ensures kcorr(KCfg { tags: kc.tags.insert(dst, tag), ..kc }, set(c, dst, p), pv),
{
    let kc2 = KCfg { tags: kc.tags.insert(dst, tag), ..kc };
    assert forall|v: nat| #[trigger] kvar_at(kc2, set(c, dst, p), pv, v) by {
        if v != dst {
            assert(kvar_at(kc, c, pv, v));
            assert(ktag(kc2, v) == ktag(kc, v));
            assert(get(set(c, dst, p).env, v) == get(c.env, v));
        } else {
            assert(ktag(kc2, v) == tag);
            assert(get(set(c, dst, p).env, v) == p);
        }
    }
}

/// How a step of the code and the model's step relate: both go on with the correspondence, a
/// failed check of the code is a failure of the model, a failure Kani reports in the model is a
/// failed check of the code, and the code's run stops only at an exposure before any stub.
pub open spec fn kstep_rel(kc: KCfg, st: Stmt, k: KOut, o: SOut, pv: ISet<nat>) -> bool {
    &&& (k is Ok && o is Ok) ==> kcorr(k->Ok_0, o->Ok_0, pv)
    &&& k is Ok ==> k->Ok_0.stubbed == kc.stubbed
    &&& k is Fail ==> !(o is Ok)
    &&& kani_fails(o) ==> k is Fail
    &&& k is Stop ==> (!kc.stubbed && st is Expose)
}

pub proof fn lemma_zero_and(x: u8)
    ensures (0u8 & x) == 0u8, kbelow(0u8) == 0u8,
{
    assert((0u8 & x) == 0u8) by (bit_vector);
    assert((0u8 & 63u8) == 0u8) by (bit_vector);
}

/// A variable's pointer: unknown exactly for a tag above `0xE0`, and the bits of its tag.
pub proof fn lemma_kvar_ptr(s: KState, tag: u8, p: SPtr, inpv: bool)
    requires kvar(s, tag, p, inpv),
    ensures
        (p is Unknown) == (tag > 0xE0u8),
        p matches SPtr::Tag { w, t, .. } ==> (w == (kbelow(tag) & 1u8 != 0u8) && t == (kbelow(tag)
            & 2u8 != 0u8)),
        inpv ==> p == kptr(s, tag),
{
}

/// An access.
#[verifier::spinoff_prover]
pub proof fn lemma_kst_acc(kc: KCfg, c: Cfg, pv: ISet<nat>, v: nat, wr: bool, ch: u8)
    requires kcorr(kc, c, pv),
    ensures kstep_rel(kc, Stmt::Acc { v, wr }, kstep_st(kc, Stmt::Acc { v, wr }, ch), sstep(c,
        Stmt::Acc { v, wr }, mch(ch)), pv),
{
    hide(kexpose);
    hide(kaccess);
    hide(ksinv);
    hide(kdealloc);
    hide(kend);
    hide(knb_state);
    hide(knb_tag);
    let t = ktag(kc, v);
    assert(kvar_at(kc, c, pv, v));
    lemma_kvar_ptr(kc.s, t, get(c.env, v), pv.contains(v));
    if t > 0xE0u8 {
        lemma_k_unknown_access(kc.s, t, wr);
    } else {
        lemma_k_acc(kc.s, t, wr);
        let r = kaccess(kc.s, t, wr, true);
        let o = sacc(kvm(kc.s), kbelow(t) & 1u8 != 0u8, kbelow(t) & 2u8 != 0u8, wr);
        if o is Ok {
            lemma_same_keep(kc.s, r.1);
            lemma_kcorr_keep(kc, c, pv, r.1, o->Ok_0);
            assert(sstep(c, Stmt::Acc { v, wr }, mch(ch)) == SOut::Ok(mk(o->Ok_0, c.env)));
            assert(kstep_st(kc, Stmt::Acc { v, wr }, ch) == KOut::Ok(KCfg { s: r.1, ..kc }));
        }
    }
}

/// A deallocation.
#[verifier::spinoff_prover]
pub proof fn lemma_kst_dealloc(kc: KCfg, c: Cfg, pv: ISet<nat>, v: nat, ch: u8)
    requires kcorr(kc, c, pv),
    ensures kstep_rel(kc, Stmt::Dealloc { v }, kstep_st(kc, Stmt::Dealloc { v }, ch), sstep(c,
        Stmt::Dealloc { v }, mch(ch)), pv),
{
    hide(kexpose);
    hide(kdealloc);
    hide(kaccess);
    let t = ktag(kc, v);
    assert(kvar_at(kc, c, pv, v));
    lemma_kvar_ptr(kc.s, t, get(c.env, v), pv.contains(v));
    if t > 0xE0u8 {
        lemma_k_unknown_access(kc.s, t, true);
    } else {
        lemma_k_dealloc(kc.s, t);
        let r = kdealloc(kc.s, t, true);
        let a = sacc(kvm(kc.s), kbelow(t) & 1u8 != 0u8, kbelow(t) & 2u8 != 0u8, true);
        if let SOut2::Ok(m1) = a {
            if !(sstrong_init(m1.w) || sstrong_init(m1.t)) {
                lemma_same_keep(kc.s, r.1);
                lemma_kcorr_keep(kc, c, pv, r.1, m1);
            }
        }
    }
}

/// A protector end, through a variable whose pointer is the tag's view.
#[verifier::spinoff_prover]
pub proof fn lemma_kst_end(kc: KCfg, c: Cfg, pv: ISet<nat>, v: nat, ch: u8)
    requires kcorr(kc, c, pv), pv.contains(v),
    ensures kstep_rel(kc, Stmt::End { v }, kstep_st(kc, Stmt::End { v }, ch), sstep(c, Stmt::End {
        v }, mch(ch)), pv),
{
    hide(kexpose);
    hide(kend);
    let t = ktag(kc, v);
    assert(kvar_at(kc, c, pv, v));
    lemma_kvar_ptr(kc.s, t, get(c.env, v), pv.contains(v));
    lemma_k_end(kc.s, t);
    lemma_send_m(c, v);
    let r = kend(kc.s, t);
    let o = send_m(kvm(kc.s), kptr(kc.s, t));
    if o is Ok {
        lemma_same_keep(kc.s, r.1);
        lemma_kcorr_keep(kc, c, pv, r.1, o->Ok_0);
    }
}

/// A retag from a tag above `0xE0`.
#[verifier::spinoff_prover]
pub proof fn lemma_kst_retag_unknown(kc: KCfg, c: Cfg, pv: ISet<nat>, dst: nat, src: nat, g: Retag,
    ch: u8)
    requires kcorr(kc, c, pv), ktag(kc, src) > 0xE0u8,
    ensures kstep_rel(kc, Stmt::Retag { dst, src, g }, kstep_st(kc, Stmt::Retag { dst, src, g }, ch),
        sstep(c, Stmt::Retag { dst, src, g }, mch(ch)), pv),
{
    hide(kexpose);
    hide(kaccess);
    hide(knb_state);
    hide(knb_tag);
    let t = ktag(kc, src);
    assert(kvar_at(kc, c, pv, src));
    lemma_kvar_ptr(kc.s, t, get(c.env, src), pv.contains(src));
    lemma_k_unknown_access(kc.s, t, false);
    if !(g.covers && !new_is_cell(g)) {
        lemma_k_nb_unknown(kc.s, t, g, ch);
        let s2 = knb_state(kc.s, t, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
            g.is_strong, ch, true);
        let r = knb_tag(kc.s, t, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
            ch, true);
        assert(kvm(s2) == kvm(kc.s));
        lemma_same_keep(kc.s, s2);
        lemma_kcorr_keep(kc, c, pv, s2, c.m);
        let kc1 = KCfg { s: s2, ..kc };
        assert(mk(c.m, c.env) == c);
        lemma_kcorr_set(kc1, c, pv, dst, r, SPtr::Unknown);
    }
}

/// A retag from a tag the invariants hold for.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
pub proof fn lemma_kst_retag_known(kc: KCfg, c: Cfg, pv: ISet<nat>, dst: nat, src: nat, g: Retag,
    ch: u8)
    requires kcorr(kc, c, pv), ktag(kc, src) <= 0xE0u8,
    ensures kstep_rel(kc, Stmt::Retag { dst, src, g }, kstep_st(kc, Stmt::Retag { dst, src, g }, ch),
        sstep(c, Stmt::Retag { dst, src, g }, mch(ch)), pv),
{
    hide(kexpose);
    hide(kaccess);
    hide(knb_state);
    hide(knb_tag);
    hide(ksinv);
    let t = ktag(kc, src);
    assert(kvar_at(kc, c, pv, src));
    lemma_kvar_ptr(kc.s, t, get(c.env, src), pv.contains(src));
    let bw = kbelow(t) & 1u8 != 0u8;
    let bt = kbelow(t) & 2u8 != 0u8;
    let reads = g.covers && !new_is_cell(g);
    let r = if reads { kaccess(kc.s, t, false, true) } else { (WATCHED_OK, kc.s) };
    let a = if reads { sacc(c.m, bw, bt, false) } else { SOut2::Ok(c.m) };
    if reads {
        lemma_k_acc(kc.s, t, false);
    }
    if let SOut2::Ok(m1) = a {
        assert(r.0 == WATCHED_OK && ksinv(r.1) && kvm(r.1) == m1 && same_wt_k(kc.s, r.1));
        lemma_same_keep(kc.s, r.1);
        lemma_kcorr_keep(kc, c, pv, r.1, m1);
        let kc1 = KCfg { s: r.1, ..kc };
        let c1 = mk(m1, c.env);
        lemma_same_wt_k(kc.s, r.1, t);
        lemma_k_nb(r.1, t, g, ch);
        let s2 = knb_state(r.1, t, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
            g.is_strong, ch, true);
        let nt = knb_tag(r.1, t, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
            ch, true);
        let m2 = if new_is_cell(g) { m1 } else { sfill(m1, bw, bt, g, mch(ch)).0 };
        let p = if new_is_cell(g) { SPtr::Tag { w: bw, t: bt, own: Own::No } } else { sfill(m1, bw,
            bt, g, mch(ch)).1 };
        assert(kvm(s2) == m2);
        assert(kptr(s2, nt) == p);
        lemma_kcorr_keep(kc1, c1, pv, s2, m2);
        let kc2 = KCfg { s: s2, ..kc };
        lemma_kcorr_set(kc2, mk(m2, c.env), pv, dst, nt, p);
        assert(set(mk(m2, c.env), dst, p) == mk(m2, c.env.insert(dst, p)));
        assert(sstep(c, Stmt::Retag { dst, src, g }, mch(ch)) == SOut::Ok(mk(m2, c.env.insert(dst,
            p))));
        assert(kstep_st(kc, Stmt::Retag { dst, src, g }, ch) == KOut::Ok(KCfg { s: s2, tags:
            kc.tags.insert(dst, nt), stubbed: kc.stubbed }));
    } else {
        assert(reads);
    }
}

/// Every step the fragment covers.
pub proof fn lemma_kstep_corr(kc: KCfg, c: Cfg, pv: ISet<nat>, st: Stmt, ch: u8)
    requires kcorr(kc, c, pv), kst_ok(st, pv),
    ensures kstep_rel(kc, st, kstep_st(kc, st, ch), sstep(c, st, mch(ch)), pv),
{
    match st {
        Stmt::Acc { v, wr } => lemma_kst_acc(kc, c, pv, v, wr, ch),
        Stmt::Retag { dst, src, g } => if ktag(kc, src) > 0xE0u8 {
            lemma_kst_retag_unknown(kc, c, pv, dst, src, g, ch);
        } else {
            lemma_kst_retag_known(kc, c, pv, dst, src, g, ch);
        },
        Stmt::End { v } => lemma_kst_end(kc, c, pv, v, ch),
        Stmt::Dealloc { v } => lemma_kst_dealloc(kc, c, pv, v, ch),
        Stmt::Copy { dst, src } => {
            assert(kvar_at(kc, c, pv, src));
            lemma_kcorr_set(kc, c, pv, dst, ktag(kc, src), get(c.env, src));
        },
        Stmt::Pass { dst, src } => {
            assert(kvar_at(kc, c, pv, src));
            lemma_kcorr_set(kc, c, pv, dst, ktag(kc, src), plain(get(c.env, src)));
        },
        Stmt::Forget { dst } => {
            lemma_kcorr_set(kc, c, pv, dst, WATCHED_UNKNOWN_TAG, SPtr::Unknown);
        },
        Stmt::Root { dst } => {
            lemma_zero_and(!kchosen(kc.s));
            lemma_zero_bits();
            assert(ktag_inv(kc.s, 0u8));
            assert(kptr(kc.s, 0u8) == SPtr::Tag { w: false, t: false, own: Own::No });
            lemma_kcorr_set(kc, c, pv, dst, 0u8, SPtr::Tag { w: false, t: false, own: Own::No });
        },
        Stmt::Wild => {
            lemma_k_unknown_access(kc.s, WATCHED_EXPOSED_TAG, false);
        },
        Stmt::Expose { v } => lemma_kst_expose(kc, c, pv, v, ch),
        Stmt::Check { v, on } => {
            assert(kvar_at(kc, c, pv, v));
            lemma_kvar_ptr(kc.s, ktag(kc, v), get(c.env, v), pv.contains(v));
        },
        Stmt::Indirect => {},
        Stmt::Keep { .. } => {},
    }
}

/// An exposure: the model's slots do not change, nor does the code's view of them; the code's
/// run stops only before a stub, where another run follows the exposure.
#[verifier::spinoff_prover]
pub proof fn lemma_kst_expose(kc: KCfg, c: Cfg, pv: ISet<nat>, v: nat, ch: u8)
    requires kcorr(kc, c, pv),
    ensures kstep_rel(kc, Stmt::Expose { v }, kstep_st(kc, Stmt::Expose { v }, ch), sstep(c,
        Stmt::Expose { v }, mch(ch)), pv),
{
    hide(kexpose);
    hide(kview_wt);
    hide(kview_tw);
    let t = ktag(kc, v);
    assert(kvar_at(kc, c, pv, v));
    let r = kexpose(kc.s, t, true);
    if r.0 {
        lemma_kc_expose_known(kc.s, t);
        lemma_kvm_views(kc.s);
        lemma_kvm_views(r.1);
        assert(kview_wt(r.1).w == kview_wt(kc.s).w);
        assert(kview_tw(r.1).w == kview_tw(kc.s).w);
        assert(kvm(r.1) == kvm(kc.s));
        lemma_tags_keep(kc.s, r.1);
        lemma_kcorr_keep(kc, c, pv, r.1, c.m);
        assert(mk(c.m, c.env) == c);
    } else if kc.stubbed {
        let s2 = KState { many_exposed: true, ..kc.s };
        assert(ksinv(s2));
        assert(kvm(s2) == kvm(kc.s));
        assert(same_wt_k(kc.s, s2));
        lemma_same_keep(kc.s, s2);
        lemma_kcorr_keep(kc, c, pv, s2, c.m);
        assert(mk(c.m, c.env) == c);
    }
}


// =============================================================================================
// Runs
// =============================================================================================

/// The model's choices for the code's, and the code's for the model's.
pub open spec fn mchs(chs: Seq<u8>) -> Seq<Ch> {
    Seq::new(chs.len(), |i: int| mch(chs[i]))
}

pub open spec fn kchs(chs: Seq<Ch>) -> Seq<u8> {
    Seq::new(chs.len(), |i: int| kch(chs[i]))
}

pub proof fn lemma_mchs_kchs(chs: Seq<Ch>)
    ensures mchs(kchs(chs)) == chs, kchs(chs).len() == chs.len(),
{
    assert forall|i: int| 0 <= i < chs.len() implies mchs(kchs(chs))[i] == chs[i] by {
        lemma_mch_kch(chs[i]);
    }
    assert(mchs(kchs(chs)) =~= chs);
}

/// The code's run and the model's run with the code's choices: a failed check of the code is a
/// failure of the model; and where the code's run cannot stop (after a stub has begun, or
/// without exposures), a failure Kani reports in the model is a failed check of the code, and
/// where the model's run goes on, the code's does, with the correspondence.
pub proof fn lemma_krun_corr(kc: KCfg, c: Cfg, pv: ISet<nat>, ss: Seq<Stmt>, chs: Seq<u8>)
    requires kcorr(kc, c, pv), kst_oks(ss, pv), chs.len() == ss.len(),
    ensures
        krun(kc, ss, chs) is Fail ==> failed(run(c, ss, mchs(chs))),
        (kc.stubbed || noexp(ss)) ==> (kani_fails(run(c, ss, mchs(chs))) ==> krun(kc, ss, chs) is Fail),
        (kc.stubbed || noexp(ss)) ==> (run(c, ss, mchs(chs)) is Ok ==> (krun(kc, ss, chs) is Ok
            && kcorr(krun(kc, ss, chs)->Ok_0, run(c, ss, mchs(chs))->Ok_0, pv) && krun(kc, ss,
            chs)->Ok_0.stubbed == kc.stubbed)),
    decreases ss.len(),
{
    if ss.len() > 0 {
        assert(kst_ok(ss[0], pv));
        lemma_kstep_corr(kc, c, pv, ss[0], chs[0]);
        let mc = mchs(chs);
        assert(mc[0] == mch(chs[0]));
        assert(mc.drop_first() =~= mchs(chs.drop_first()));
        if noexp(ss) {
            assert(!(ss[0] is Expose));
            assert forall|i: int| 0 <= i < ss.drop_first().len() implies !(
                #[trigger] ss.drop_first()[i] is Expose) by {
                assert(!(ss[i + 1] is Expose));
            }
        }
        match kstep_st(kc, ss[0], chs[0]) {
            KOut::Ok(kc2) => match sstep(c, ss[0], mch(chs[0])) {
                SOut::Ok(c2) => {
                    assert forall|i: int| 0 <= i < ss.drop_first().len() implies kst_ok(
                        #[trigger] ss.drop_first()[i], pv) by {
                        assert(kst_ok(ss[i + 1], pv));
                    }
                    lemma_krun_corr(kc2, c2, pv, ss.drop_first(), chs.drop_first());
                },
                _ => {},
            },
            _ => {},
        }
    }
}

pub proof fn lemma_kst_oks_add(a: Seq<Stmt>, b: Seq<Stmt>, pv: ISet<nat>)
    requires kst_oks(a, pv), kst_oks(b, pv),
    ensures kst_oks(a + b, pv),
{
    assert forall|i: int| 0 <= i < (a + b).len() implies kst_ok(#[trigger] (a + b)[i], pv) by {
        if i < a.len() {
            assert((a + b)[i] == a[i]);
            assert(kst_ok(a[i], pv));
        } else {
            assert((a + b)[i] == b[i - a.len()]);
            assert(kst_ok(b[i - a.len()], pv));
        }
    }
}

/// The stub's own statements: accesses and forgotten tags.
pub proof fn lemma_kst_oks_stub(k: Call, pv: ISet<nat>)
    ensures kst_oks(seg_a(k), pv), kst_oks(seg_f(k), pv),
{
}

/// The call's statements and the rest of each program, from the parts.
pub proof fn lemma_kst_oks_progs(k: Call, body: Seq<Stmt>, pv: ISet<nat>, pre: Seq<Stmt>,
    cont: Seq<Stmt>)
    requires
        kst_oks(pre, pv),
        kst_oks(seg_e(k), pv),
        kst_oks(body, pv),
        kst_oks(seg_p(k), pv),
        kst_oks(cont, pv),
    ensures
        kst_oks(pre + (call_body(k, body) + cont), pv),
        kst_oks(call_stub(k) + cont, pv),
        kst_oks(pre + (call_stub(k) + cont), pv),
{
    lemma_kst_oks_add(seg_e(k), body, pv);
    lemma_kst_oks_add(seg_e(k) + body, seg_p(k), pv);
    lemma_kst_oks_add(call_body(k, body), cont, pv);
    lemma_kst_oks_add(pre, call_body(k, body) + cont, pv);
    lemma_kst_oks_stub(k, pv);
    lemma_kst_oks_add(seg_e(k), seg_a(k), pv);
    lemma_kst_oks_add(seg_e(k) + seg_a(k), seg_f(k), pv);
    lemma_kst_oks_add(seg_e(k) + seg_a(k) + seg_f(k), seg_p(k), pv);
    lemma_kst_oks_add(call_stub(k), cont, pv);
    lemma_kst_oks_add(pre, call_stub(k) + cont, pv);
}

/// The code's run of a sequence, split.
pub proof fn lemma_krun_append(c: KCfg, a: Seq<Stmt>, b: Seq<Stmt>, cha: Seq<u8>, chb: Seq<u8>)
    requires cha.len() == a.len(),
    ensures
        krun(c, a + b, cha + chb) == (match krun(c, a, cha) {
            KOut::Ok(c1) => krun(c1, b, chb),
            o => o,
        }),
    decreases a.len(),
{
    hide(kstep_st);
    if a.len() > 0 {
        assert((a + b)[0] == a[0]);
        assert((cha + chb)[0] == cha[0]);
        assert((a + b).drop_first() == a.drop_first() + b);
        assert((cha + chb).drop_first() == cha.drop_first() + chb);
        if let KOut::Ok(c2) = kstep_st(c, a[0], cha[0]) {
            lemma_krun_append(c2, a.drop_first(), b, cha.drop_first(), chb);
        }
    } else {
        assert(a + b =~= b);
        assert(cha + chb =~= chb);
    }
}

/// A run without retags fills no slot.
pub proof fn lemma_run_noretag(c: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>)
    requires
        forall|i: int| 0 <= i < ss.len() ==> !(#[trigger] ss[i] is Retag) && !(ss[i] is Keep),
        c.m.w is None && c.m.t is None,
    ensures
        run(c, ss, chs) is Ok ==> (run(c, ss, chs)->Ok_0.m.w is None && run(c, ss, chs)->Ok_0.m.t
            is None),
    decreases ss.len(),
{
    if ss.len() > 0 {
        assert(!(ss[0] is Retag) && !(ss[0] is Keep));
        if let SOut::Ok(c2) = sstep(c, ss[0], chs[0]) {
            assert(c2.m.w is None && c2.m.t is None);
            assert forall|i: int| 0 <= i < ss.drop_first().len() implies !(
                #[trigger] ss.drop_first()[i] is Retag) && !(ss.drop_first()[i] is Keep) by {
                assert(!(ss[i + 1] is Retag) && !(ss[i + 1] is Keep));
            }
            lemma_run_noretag(c2, ss.drop_first(), chs.drop_first());
        }
    }
}

// =============================================================================================
// The theorem for the code
// =============================================================================================

/// The code's configuration at the start: `watched_initialize`'s state, no pointer yet, no stub.
pub open spec fn kcfg0(s: KState) -> KCfg {
    KCfg { s, tags: Map::empty(), stubbed: false }
}

/// The same, as if a stub had begun (`st0`): for a program in which an earlier call is a stub
/// and nothing is exposed before it, the runs are those with the flag set from the start.
pub open spec fn kcfgs(s: KState, st0: bool) -> KCfg {
    KCfg { s, tags: Map::empty(), stubbed: st0 }
}

pub proof fn lemma_kinit_corr(s: KState, obj: usize, off: usize, ne: u8, pv: ISet<nat>)
    requires kinit(s, obj, off, ne),
    ensures kcorr(kcfg0(s), init_cfg(), pv), kcorr(kcfgs(s, true), init_cfg(), pv),
{
    lemma_zero_bits();
    lemma_zero_masked(kchosen(s));
    assert(ksinv(s));
    assert(kvm(s) == init_cfg().m);
    assert forall|v: nat| #[trigger] kvar_at(kcfg0(s), init_cfg(), pv, v) by {
        assert(ktag(kcfg0(s), v) == WATCHED_UNKNOWN_TAG);
        assert(get(init_cfg().env, v) == SPtr::Unknown);
    }
    assert forall|v: nat| #[trigger] kvar_at(kcfgs(s, true), init_cfg(), pv, v) by {
        assert(ktag(kcfgs(s, true), v) == WATCHED_UNKNOWN_TAG);
        assert(get(init_cfg().env, v) == SPtr::Unknown);
    }
}

pub proof fn lemma_kcfgs(s: KState, st0: bool)
    ensures kcfgs(s, st0) == (if st0 { kcfgs(s, true) } else { kcfg0(s) }),
{
}

/// Every argument that is not an output has a tag the checks know.
pub open spec fn kargs_known(k: Call, kc: KCfg) -> bool {
    forall|i: int| 0 <= i < k.cv.len() ==> (#[trigger] k.entry[i] is Out || ktag(kc, k.cv[i])
        <= 0xE0u8)
}

/// The program with the stub as Kani runs it: the caller's prefix; the stub's gate, here its
/// fail-closed check that every argument into the tracked object has a tag the checks know (a
/// failed check where one does not); the stub, from which on an exposure no longer stops the run
/// (`fp_expose_stop`); the rest of the caller.
pub open spec fn krun_stub(kc0: KCfg, k: Call, pre: Seq<Stmt>, cont: Seq<Stmt>, chs: Seq<u8>) -> KOut {
    match krun(kc0, pre, chs.subrange(0, pre.len() as int)) {
        KOut::Ok(kc) => if !kargs_known(k, kc) {
            KOut::Fail
        } else {
            krun(KCfg { stubbed: true, ..kc }, call_stub(k) + cont, chs.subrange(pre.len() as int,
                chs.len() as int))
        },
        o => o,
    }
}

/// The theorem for the code, with the hypothesis at the call on the model's run.
pub proof fn lemma_kcode_core(k: Call, body: Seq<Stmt>, fresh: bool, pv: ISet<nat>, ev: ISet<nat>,
    pre: Seq<Stmt>, cont: Seq<Stmt>, s0: KState, obj: usize, off: usize, ne: u8, chs: Seq<u8>, st0: bool)
    requires
        call_wf(k, body, pv),
        proof_ok(k, body, fresh),
        prot_closed(body),
        stmts_ok(cont, pv),
        kst_oks(pre, ev),
        st0 || noexp(pre),
        kst_oks(seg_e(k), ev),
        kst_oks(body, ev),
        kst_oks(seg_p(k), ev),
        kst_oks(cont, ev),
        kinit(s0, obj, off, ne),
        chs.len() == pre.len() + call_body(k, body).len() + cont.len(),
        krun(kcfgs(s0, st0), pre + (call_body(k, body) + cont), chs) is Fail,
        run(init_cfg(), pre, mchs(chs.subrange(0, pre.len() as int))) is Ok ==> ({
            let c = run(init_cfg(), pre, mchs(chs.subrange(0, pre.len() as int)))->Ok_0;
            args_known(k, c) && (fresh ==> (c.m.w is None && c.m.t is None))
        }),
    ensures
        exists|chs2: Seq<u8>| chs2.len() == pre.len() + call_stub(k).len() + cont.len() && (
            #[trigger] krun_stub(kcfgs(s0, st0), k, pre, cont, chs2)) is Fail,
{
    let kc0 = kcfgs(s0, st0);
    let c0 = init_cfg();
    let n = pre.len() as int;
    lemma_kinit_corr(s0, obj, off, ne, ev);
    lemma_kcfgs(s0, st0);
    let sb = pre + (call_body(k, body) + cont);
    let rest = call_stub(k) + cont;
    lemma_kst_oks_progs(k, body, ev, pre, cont);
    lemma_krun_corr(kc0, c0, ev, sb, chs);
    let mc = mchs(chs);
    assert(mc.subrange(0, n) =~= mchs(chs.subrange(0, n)));
    theorem_stub_sound(k, body, fresh, pv, pre, cont, mc);
    let chs2m = choose|chs2: Seq<Ch>| chs2.len() == pre.len() + call_stub(k).len() + cont.len()
        && kani_fails(#[trigger] run(init_cfg(), pre + (call_stub(k) + cont), chs2));
    lemma_mchs_kchs(chs2m);
    let chs2 = kchs(chs2m);
    let chp = chs2.subrange(0, n);
    let chr = chs2.subrange(n, chs2.len() as int);
    assert(chs2m =~= mchs(chp) + mchs(chr));
    crate::watched_stub::lemma_run_append(c0, pre, rest, mchs(chp), mchs(chr));
    lemma_krun_corr(kc0, c0, ev, pre, chp);
    if let SOut::Ok(c1) = run(c0, pre, mchs(chp)) {
        let kc1 = krun(kc0, pre, chp)->Ok_0;
        if kargs_known(k, kc1) {
            let kcs = KCfg { stubbed: true, ..kc1 };
            assert forall|v: nat| #[trigger] kvar_at(kcs, c1, ev, v) by {
                assert(kvar_at(kc1, c1, ev, v));
                assert(ktag(kcs, v) == ktag(kc1, v));
            }
            assert(kcorr(kcs, c1, ev));
            lemma_krun_corr(kcs, c1, ev, rest, chr);
        }
    }
    assert(krun_stub(kc0, k, pre, cont, chs2) is Fail);
}

/// **Stub soundness for the code.** Kani's runs of a program with `f`'s body and with
/// `f`'s footprint stub, through the `k`-slot monitor (`watched_kspec.rs`, which the mask code
/// computes on its view: `watched_stub_mcode.rs`): if some run of the program with the body
/// fails a check, some run of the program with the stub fails a check, the stub's gate being the
/// check that every argument into the tracked object has a known tag. The hypotheses: those
/// of `theorem_stub_sound` on the call, the fragment (`kst_oks`: protector ends go through
/// variables, `ev`, that only retags, forgotten tags and root tags write, the tag locals of the
/// entry retags; by `ksinv`, no pointer created from an integer is used), no exposure before the
/// call (`noexp(pre)`) unless the run is already after a stub (`st0`: an earlier call is a stub,
/// and nothing is exposed before it), and, at memory the body allocates (`fresh`), no retag of
/// it before the call. Exposures in the body and after the call are allowed.
pub proof fn theorem_stub_sound_kcode(k: Call, body: Seq<Stmt>, fresh: bool, pv: ISet<nat>,
    ev: ISet<nat>, pre: Seq<Stmt>, cont: Seq<Stmt>, s0: KState, obj: usize, off: usize, ne: u8,
    chs: Seq<u8>, st0: bool)
    requires
        call_wf(k, body, pv),
        proof_ok(k, body, fresh),
        prot_closed(body),
        stmts_ok(cont, pv),
        kst_oks(pre, ev),
        st0 || noexp(pre),
        kst_oks(seg_e(k), ev),
        kst_oks(body, ev),
        kst_oks(seg_p(k), ev),
        kst_oks(cont, ev),
        fresh ==> forall|i: int| 0 <= i < pre.len() ==> !(#[trigger] pre[i] is Retag),
        kinit(s0, obj, off, ne),
        chs.len() == pre.len() + call_body(k, body).len() + cont.len(),
        krun(kcfgs(s0, st0), pre + (call_body(k, body) + cont), chs) is Fail,
    ensures
        exists|chs2: Seq<u8>| chs2.len() == pre.len() + call_stub(k).len() + cont.len() && (
            #[trigger] krun_stub(kcfgs(s0, st0), k, pre, cont, chs2)) is Fail,
{
    let kc0 = kcfgs(s0, st0);
    let c0 = init_cfg();
    lemma_kinit_corr(s0, obj, off, ne, ev);
    lemma_kcfgs(s0, st0);
    let n = pre.len() as int;
    let chp = chs.subrange(0, n);
    lemma_krun_corr(kc0, c0, ev, pre, chp);
    if krun(kc0, pre, chp) is Ok && !kargs_known(k, krun(kc0, pre, chp)->Ok_0) {
        // The check fails, with the body's choices in the prefix.
        let chs2 = chp + Seq::new((call_stub(k) + cont).len(), |i: int| 6u8);
        assert(chs2.subrange(0, n) =~= chp);
        assert(krun_stub(kc0, k, pre, cont, chs2) is Fail);
    } else {
        // At the call the model's run is the code's, so the hypotheses of `theorem_stub_sound`
        // hold.
        if run(c0, pre, mchs(chp)) is Ok {
            let c = run(c0, pre, mchs(chp))->Ok_0;
            let kc = krun(kc0, pre, chp)->Ok_0;
            assert(kargs_known(k, kc));
            assert forall|i: int| 0 <= i < k.cv.len() implies (#[trigger] k.entry[i] is Out || get(
                c.env, k.cv[i]) is Tag) by {
                assert(kvar_at(kc, c, ev, k.cv[i]));
                if !(k.entry[i] is Out) {
                    lemma_kvar_ptr(kc.s, ktag(kc, k.cv[i]), get(c.env, k.cv[i]), ev.contains(
                        k.cv[i]));
                }
            }
            if fresh {
                assert forall|i: int| 0 <= i < pre.len() implies !(#[trigger] pre[i] is Retag) && !(
                    pre[i] is Keep) by {
                    assert(kst_ok(pre[i], ev));
                }
                lemma_run_noretag(c0, pre, mchs(chp));
            }
        }
        lemma_kcode_core(k, body, fresh, pv, ev, pre, cont, s0, obj, off, ne, chs, st0);
    }
}

// =============================================================================================
// A body whose proof passed exposes nothing at the byte
// =============================================================================================

pub open spec fn p0() -> SPtr {
    SPtr::Tag { w: false, t: false, own: Own::No }
}

/// The arguments' variables, each with a tag no slot is above.
pub open spec fn env0(cv: Seq<nat>) -> Map<nat, SPtr>
    decreases cv.len(),
{
    if cv.len() == 0 {
        Map::empty()
    } else {
        env0(cv.drop_last()).insert(cv.last(), p0())
    }
}

pub proof fn lemma_env0(cv: Seq<nat>)
    ensures
        forall|i: int| 0 <= i < cv.len() ==> get(env0(cv), #[trigger] cv[i]) == p0(),
        forall|v: nat| env0(cv).dom().contains(v) ==> #[trigger] env0(cv)[v] == p0(),
    decreases cv.len(),
{
    if cv.len() > 0 {
        lemma_env0(cv.drop_last());
        assert forall|i: int| 0 <= i < cv.len() implies get(env0(cv), #[trigger] cv[i]) == p0() by {
            if i < cv.len() - 1 {
                assert(cv.drop_last()[i] == cv[i]);
            }
        }
    }
}

/// A run that goes on has no undecided access through a pointer created from an integer.
pub proof fn lemma_ok_no_wild(c: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>)
    requires run(c, ss, chs) is Ok,
    ensures forall|i: int| 0 <= i < ss.len() ==> !(#[trigger] ss[i] is Wild),
    decreases ss.len(),
{
    if ss.len() > 0 {
        assert(!(ss[0] is Wild));
        let c2 = sstep(c, ss[0], chs[0])->Ok_0;
        lemma_ok_no_wild(c2, ss.drop_first(), chs.drop_first());
        assert forall|i: int| 0 <= i < ss.len() implies !(#[trigger] ss[i] is Wild) by {
            if i > 0 {
                assert(ss.drop_first()[i - 1] == ss[i]);
            }
        }
    }
}

/// **The body of a footprint whose proof passed has no exposure, no call through a function
/// pointer or `dyn`, and no deallocation of memory that existed at the call** (at the byte, in
/// the model): the proof's instance with no slot filled runs the body to its end, and the proof
/// makes each of them undecided (exposures, indirect calls, deallocations of memory that
/// existed at the call).
pub proof fn lemma_proof_no_expose(k: Call, body: Seq<Stmt>, fresh: bool, pv: ISet<nat>)
    requires call_wf(k, body, pv), proof_ok(k, body, fresh),
    ensures
        forall|n: int| 0 <= n < body.len() ==> !(#[trigger] body[n] is Expose),
        forall|n: int| 0 <= n < body.len() ==> !(#[trigger] body[n] is Indirect),
        forall|n: int| 0 <= n < body.len() ==> (!fresh ==> !(#[trigger] body[n] is Dealloc)),
{
    let c0 = Cfg { m: SMon { w: None, t: None, tw: false, wt: false }, env: env0(k.cv) };
    lemma_env0(k.cv);
    assert(havoc_ok(k, c0, fresh));
    let che = nos(k.cv.len());
    let chb = nos(body.len());
    assert(proof_inst_ok(k, body, fresh, c0, che, chb));
    assert(seg_e(k).len() == k.cv.len());
    crate::watched_stub::lemma_empty_run(c0, seg_e(k));
    let c1 = run(c0, seg_e(k), che)->Ok_0;
    crate::watched_stub::lemma_empty_run(c1, seg_a(k));
    assert(seg_a(k).len() == k.fp.len());
    let pb = pbody(body, fresh);
    assert(pb.len() == body.len());
    crate::watched_stub::lemma_empty_run(c1, pb);
    assert(run(c1, pb, chb) is Ok);
    lemma_ok_no_wild(c1, pb, chb);
    assert forall|n: int| 0 <= n < body.len() implies !(#[trigger] body[n] is Expose) && !(
        body[n] is Indirect) && (!fresh ==> !(body[n] is Dealloc)) by {
        assert(!(pb[n] is Wild));
    }
}

} // verus!
