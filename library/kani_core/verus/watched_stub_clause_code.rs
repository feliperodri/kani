// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! The code's clauses of a loop that carries pointers against the model's (`lclause`,
//! `watched_stub_head_clauses.rs`): on a mask state whose view is the model's monitor
//! (`sview`), and a tag whose pointer is the model's (`kptr`), each function the head assumes
//! and the latch checks computes the model's clause.
//!
//! - `lemma_fusable`: a carried pointer's `usable` (`watched_fp_usable`) is `Usable` with both
//!   masks set.
//! - `lemma_musable`: the plain monitor's `usable` (`watched_loop_usable`) is `Usable` with `W`'s
//!   mask set where `W` was filled where the loop started and its check passed there, and `T`'s
//!   clear; where `W` is free in the state but was filled at the start, the code's clause passing
//!   still gives the model's.
//! - `lemma_frel`, `lemma_fcons`: the relation between two pointers' keys (`fp_loop_rel`, with the
//!   keys of `watched_fp_loop_key`) is `Rel` with the start's masks where both keys name slots,
//!   and holds otherwise; the roots' consistency (`fp_loop_consistent`) is `Consistent` with the
//!   roots' masks on the slots filled at the start, for a tag of the allocation's own tree other
//!   than the root tag, and implies it for the root tag.
//! - `lemma_head_rep`: the head's tag for each pointer its monitor admits (`tag_rep`: as
//!   `lemma_loop_tag_complete`'s, but `WATCHED_TREE_TAG` for a pointer with no slot above it) is
//!   accepted, has the pointer as its model pointer, and is of the own tree and not the root tag.
//! - `lemma_latch_clauses`, `lemma_head_clauses`: where Kani's state corresponds to the model's
//!   (`kcorr`), a code clause that passes on a variable's tag gives the model's clause; where the
//!   head's view meets the model's clause, the head's state meets the code's, with the tags above.
//!
//! The clause functions read only `W` and `T`: the exposure slots, which the model does not have,
//! are masked out of the slots they test, of the slots filled at the start and of the tags'
//! slots, so the lemmas hold whatever exposure slots are filled.
//!
//! Needs `--cfg watched_annot` and `--cfg fp_annot`.

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::Perm;
use crate::{WNode, wn_ok};
use crate::watched_impl::{WatchedSlot, check_fn};
use crate::watched_compose::{slot_node, slot_ok, slot_perm};
use crate::watched_kspec::kbelow;
use crate::watched_impl_m::*;
use crate::watched_stub::{SMon, SPtr, Own};
use crate::watched_stub_kcode::kptr;
use crate::watched_stub_code::*;
use crate::watched_stub_alias::slot_usable;
use crate::watched_stub::Cfg;
use crate::watched_stub_head_clauses::{LClause, usable_b, rel_b, consistent_b, lclause, lclause_wf};
use crate::watched_stub::get;
use crate::watched_compose::slot_inv;
use crate::watched_kspec::KState;
use crate::watched_stub_on_path::onpath_b;

verus! {

// =============================================================================================
// One slot
// =============================================================================================

/// A filled slot's `usable` test on its bits is the model's: the node lets a local access of the
/// kind through.
pub proof fn lemma_slot_usable(x: WatchedSlot, wr: bool)
    requires
        slot_ok(x),
    ensures
        slot_usable(Some(slot_node(x)), wr) == (x.valid && !(wr && x.frozen) && !(wr && x.protected
            && x.conflicted)),
{
}

/// The `usable` test of `watched_fp_usable` on the bits of `W` and `T`.
proof fn lemma_usable_bits(below: u8, v: u8, f: u8, p: u8, cf: u8, wr: bool)
    requires
        below < 4,
    ensures
        ({
            let wm: u8 = if wr { 0xFF } else { 0 };
            let bad = (below & !v) | (wm & below & v & f) | (wm & below & p & cf);
            (bad == 0) == ((below & 1 == 0 || (v & 1 != 0 && !(wr && f & 1 != 0) && !(wr && p & 1
                != 0 && cf & 1 != 0))) && (below & 2 == 0 || (v & 2 != 0 && !(wr && f & 2 != 0) && !(
            wr && p & 2 != 0 && cf & 2 != 0))))
        }),
{
    let wm: u8 = if wr { 0xFF } else { 0 };
    let bad = (below & !v) | (wm & below & v & f) | (wm & below & p & cf);
    if wr {
        assert((bad == 0) == ((below & 1 == 0 || (v & 1 != 0 && !(f & 1 != 0) && !(p & 1 != 0 && cf
            & 1 != 0))) && (below & 2 == 0 || (v & 2 != 0 && !(f & 2 != 0) && !(p & 2 != 0 && cf & 2
            != 0))))) by (bit_vector)
            requires
                below < 4,
                wm == 0xFFu8,
                bad == (below & !v) | (wm & below & v & f) | (wm & below & p & cf),
        ;
    } else {
        assert((bad == 0) == ((below & 1 == 0 || v & 1 != 0) && (below & 2 == 0 || v & 2 != 0)))
            by (bit_vector)
            requires
                below < 4,
                wm == 0u8,
                bad == (below & !v) | (wm & below & v & f) | (wm & below & p & cf),
        ;
    }
}

// =============================================================================================
// `usable`
// =============================================================================================

/// **A carried pointer's `usable` is the model's** (`watched_fp_usable`): every filled slot above
/// the pointer lets the access through; a tag outside the allocation's own tree has no slot above
/// it the checks know, as the model's unknown pointer.
pub proof fn lemma_fusable(s: WatchedState, tag: u8, wr: bool)
    requires
        s.tree_count == 0,
        s.chosen & 1 != 0 ==> mok(s, 1),
        s.chosen & 2 != 0 ==> mok(s, 2),
    ensures
        fusable_fn(s, tag, wr) == usable_b(sview(s), kptr(mview(s), tag), wr, true, true),
{
    let c = s.chosen;
    let b = kbelow(tag);
    let below = b & c & 3;
    assert(below < 4) by (bit_vector)
        requires below == b & c & 3u8;
    lemma_usable_bits(below, s.valid, s.frozen, s.protected, s.conflicted, wr);
    assert((below & 1 != 0) == (b & 1 != 0 && c & 1 != 0) && (below & 2 != 0) == (b & 2 != 0 && c
        & 2 != 0)) by (bit_vector)
        requires below == b & c & 3u8;
    let m = sview(s);
    // Each slot's part: the model's test on the view is the code's on the bits.
    let uw = below & 1 == 0 || (s.valid & 1 != 0 && !(wr && s.frozen & 1 != 0) && !(wr && s.protected
        & 1 != 0 && s.conflicted & 1 != 0));
    let ut = below & 2 == 0 || (s.valid & 2 != 0 && !(wr && s.frozen & 2 != 0) && !(wr && s.protected
        & 2 != 0 && s.conflicted & 2 != 0));
    if c & 1 != 0 {
        lemma_slot_usable(mslot(s, 1, 0, 0), wr);
        assert(m.w == Some(mnode(s, 1)));
        assert((b & 1 != 0 ==> slot_usable(m.w, wr)) == uw);
    } else {
        assert(m.w is None);
        assert(uw);
    }
    if c & 2 != 0 {
        lemma_slot_usable(mslot(s, 2, 0, 0), wr);
        assert(m.t == Some(mnode(s, 2)));
        assert((b & 2 != 0 ==> slot_usable(m.t, wr)) == ut);
    } else {
        assert(m.t is None);
        assert(ut);
    }
    if tag < 0xC0 {
        assert(fown_tag_fn(s, tag));
        assert(tag <= 0xE0);
        assert(kptr(mview(s), tag) is Tag);
        assert(kptr(mview(s), tag)->Tag_w == (b & 1 != 0));
        assert(kptr(mview(s), tag)->Tag_t == (b & 2 != 0));
        assert(fusable_fn(s, tag, wr) == (uw && ut));
    } else {
        assert(b == 0);
        assert(below == 0 && b & 1 == 0 && b & 2 == 0) by (bit_vector)
            requires below == b & c & 3u8, b == 0u8;
        assert(fusable_fn(s, tag, wr));
    }
}

/// **The plain monitor's `usable` is the model's** (`watched_loop_usable`), with `W`'s mask set
/// where `W` was filled at the start `e` and its check passed there: the code's clause passing
/// gives the model's, and where `W` filled at the start is filled in `s`, the two are the same.
pub proof fn lemma_musable(s: WatchedState, e: WatchedState, tag: u8, wr: bool)
    requires
        s.tree_count == 0,
        s.chosen & 1 != 0 ==> mok(s, 1),
        e.chosen & 1 != 0 ==> mok(e, 1),
    ensures
        ({
            let mw = e.chosen & 1 != 0 && slot_usable(sview(e).w, wr);
            let model = usable_b(sview(s), kptr(mview(s), tag), wr, mw, false);
            &&& musable_fn(s, e, tag, wr) == WATCHED_OK ==> model
            &&& (e.chosen & 1 != 0 ==> s.chosen & 1 != 0) ==> ((musable_fn(s, e, tag, wr)
                == WATCHED_OK) == model)
        }),
{
    if e.chosen & 1 != 0 {
        lemma_slot_usable(mslot(e, 1, 0, 0), wr);
    }
    if s.chosen & 1 != 0 {
        lemma_slot_usable(mslot(s, 1, 0, 0), wr);
    }
    if tag >= 0xC0 {
        assert(kbelow(tag) == 0);
        assert(kbelow(tag) & 1 == 0) by (bit_vector)
            requires kbelow(tag) == 0u8;
    }
    assert(WATCHED_INVALIDATED != WATCHED_OK && WATCHED_WRITE_FROZEN != WATCHED_OK && WATCHED_PROTECTOR
        != WATCHED_OK);
    let (sp, sc, ep, ec) = (s.protected, s.conflicted, e.protected, e.conflicted);
    assert((sp & sc & 1 != 0) == (sp & 1 != 0 && sc & 1 != 0)) by (bit_vector);
    assert((ep & ec & 1 != 0) == (ep & 1 != 0 && ec & 1 != 0)) by (bit_vector);
}

// =============================================================================================
// The relations and the roots' consistency
// =============================================================================================

/// The model's relation clause of `watched_fp_loop_rel_clause`: the masks of the start, where the
/// relation held there.
pub open spec fn frel_cl(e: WatchedState, v: nat, u: nat, held: bool, with_w: bool) -> LClause {
    LClause::Rel { v, u, mw: held && (e.chosen & 1 != 0 || with_w), mt: held && e.chosen & 2 != 0 }
}

/// The model's consistency clause of `watched_fp_loop_consistent`: the roots' masks on the slots
/// filled at the start.
pub open spec fn fcons_cl(e: WatchedState, v: nat, common: u8, writers: u8, actives: u8, wr: bool,
    ex: bool) -> LClause {
    let f = e.chosen;
    LClause::Consistent {
        v,
        wr,
        cw: common & f & 1 != 0,
        ct: common & f & 2 != 0,
        ww: writers & f & 1 != 0,
        wt: writers & f & 2 != 0,
        aw: f & 1 == 0 || actives & 1 != 0,
        at: f & 2 == 0 || actives & 2 != 0,
        ex,
    }
}

/// The two clauses' constants read `T` only where `T` is filled at the start.
pub proof fn lemma_fcl_wf(ce: Cfg, e: WatchedState, v: nat, u: nat, held: bool, with_w: bool,
    common: u8, writers: u8, actives: u8, wr: bool, ex: bool)
    requires
        ce.m == sview(e),
    ensures
        lclause_wf(ce, frel_cl(e, v, u, held, with_w)),
        lclause_wf(ce, fcons_cl(e, v, common, writers, actives, wr, ex)),
{
    let f = e.chosen;
    if f & 2 == 0 {
        assert(common & f & 2 == 0 && writers & f & 2 == 0) by (bit_vector)
            requires f & 2 == 0u8;
    }
}

/// A key is the slots above the pointer, or 0x40 (in every relation) for a pointer outside the
/// tracked object or a tag outside the allocation's own tree.
pub proof fn lemma_fkey(s: WatchedState, tag: u8, in_tracked: bool)
    ensures
        fkey_fn(s, tag, in_tracked) < 0x40 ==> fkey_fn(s, tag, in_tracked) == kbelow(tag)
            && in_tracked && fown_tag_fn(s, tag),
        in_tracked && fown_tag_fn(s, tag) ==> fkey_fn(s, tag, in_tracked) < 0x40,
{
    let b = kbelow(tag);
    assert(b < 0x40) by (bit_vector)
        requires b == (if tag < 0xC0u8 { tag & 63u8 } else { 0u8 });
}

/// **The relation is the model's** (`fp_loop_rel` behind `watched_fp_loop_rel_clause`): where both
/// keys name slots, the code's clause is `Rel` with the start's masks, and otherwise it holds.
pub proof fn lemma_frel(e: WatchedState, k: KState, held: bool, a_tag: u8, b_tag: u8, a: u8, b: u8,
    with_w: bool)
    requires
        a < 0x40 ==> a == kbelow(a_tag) && a_tag <= 0xE0,
        b < 0x40 ==> b == kbelow(b_tag) && b_tag <= 0xE0,
    ensures
        a < 0x40 && b < 0x40 ==> ((!held || frel_fn(e, a, b, with_w)) == rel_b(kptr(k, a_tag),
            kptr(k, b_tag), held && (e.chosen & 1 != 0 || with_w), held && e.chosen & 2 != 0)),
        !(a < 0x40 && b < 0x40) ==> (!held || frel_fn(e, a, b, with_w)),
{
    let c = e.chosen;
    let x: u8 = if with_w { 1u8 } else { 0u8 };
    let m = (c & 3) | x;
    if a < 0x40 && b < 0x40 {
        assert((a & !b & m == 0) == (!(a & 1 != 0 && m & 1 != 0 && b & 1 == 0) && !(a & 2 != 0 && m
            & 2 != 0 && b & 2 == 0))) by (bit_vector)
            requires x < 2, m == (c & 3u8) | x;
        assert((m & 1 != 0) == (c & 1 != 0 || x == 1) && (m & 2 != 0) == (c & 2 != 0))
            by (bit_vector)
            requires x < 2, m == (c & 3u8) | x;
    }
}

/// The slots below the pointer among `W` and `T`, on the start's ancestors (`watched_holders` of
/// the pointer's `W` and `T` bits): `W` holds it where it is below `W`, or below `T` with `T` above
/// `W` (and the same for `T`).
proof fn lemma_holders_wt(e: WatchedState, below: u8)
    requires
        below < 4,
        e.chosen & 1 != 0 ==> e.anc_w & 1 != 0 && e.anc_w & !e.chosen == 0,
        e.chosen & 2 != 0 ==> e.anc_t & 2 != 0 && e.anc_t & !e.chosen == 0,
        e.chosen & 1 == 0 ==> e.anc_w == 0,
        e.chosen & 2 == 0 ==> e.anc_t == 0,
    ensures
        ({
            let h = mholders_fn(e, below);
            let w = below & 1 != 0;
            let t = below & 2 != 0;
            let me = sview(e);
            &&& (h & 1 != 0) == (e.chosen & 1 != 0 && (w || (me.tw && t)))
            &&& (h & 2 != 0) == (e.chosen & 2 != 0 && (t || (me.wt && w)))
            &&& h & !e.chosen == 0
        }),
{
    let c = e.chosen;
    let aw = e.anc_w;
    let at = e.anc_t;
    let h = mholders_fn(e, below);
    let bw: u8 = (aw & below != 0) as u8;
    let bt: u8 = (at & below != 0) as u8;
    let b1: u8 = (e.anc_e1 & below != 0) as u8;
    let b2: u8 = (e.anc_e2 & below != 0) as u8;
    let b3: u8 = (e.anc_e3 & below != 0) as u8;
    let b4: u8 = (e.anc_e4 & below != 0) as u8;
    assert(h == c & (bw | (bt << 1u8) | (b1 << 2u8) | (b2 << 3u8) | (b3 << 4u8) | (b4 << 5u8)));
    assert((h & 1 != 0) == (c & 1 != 0 && bw == 1) && (h & 2 != 0) == (c & 2 != 0 && bt == 1) && h
        & !c == 0) by (bit_vector)
        requires
            h == c & (bw | (bt << 1u8) | (b1 << 2u8) | (b2 << 3u8) | (b3 << 4u8) | (b4 << 5u8)),
            bw < 2, bt < 2, b1 < 2, b2 < 2, b3 < 2, b4 < 2;
    if c & 1 != 0 {
        assert((aw & below != 0) == ((below & 1 != 0) || (aw & 2 != 0 && below & 2 != 0)))
            by (bit_vector)
            requires aw & 1 != 0, below < 4;
        if aw & 2 != 0 {
            assert(c & 2 != 0) by (bit_vector)
                requires aw & 2 != 0, aw & !c == 0;
            assert(c & 3 == 3) by (bit_vector)
                requires c & 1 != 0, c & 2 != 0;
        }
    }
    if c & 2 != 0 {
        assert((at & below != 0) == ((below & 2 != 0) || (at & 1 != 0 && below & 1 != 0)))
            by (bit_vector)
            requires at & 2 != 0, below < 4;
        if at & 1 != 0 {
            assert(c & 1 != 0) by (bit_vector)
                requires at & 1 != 0, at & !c == 0;
            assert(c & 3 == 3) by (bit_vector)
                requires c & 1 != 0, c & 2 != 0;
        }
    }
}

/// **The roots' consistency is the model's** (`fp_loop_consistent`): for a tag of the allocation's
/// own tree, of an exact root or other than the root tag, the code's clause is `Consistent` with
/// the roots' masks on the slots filled at the start; for the root tag of a root that is not exact
/// it implies it (the code also asks, for a write, that every slot filled at the start may become
/// active); for the unknown tag and another allocation's it holds, as for the model's unknown
/// pointer.
pub proof fn lemma_fcons(s: WatchedState, e: WatchedState, k: KState, common: u64, writers: u64,
    actives: u64, tag: u8, wr: bool, exact: bool)
    requires
        s.tree_count == 0,
        e.chosen & 1 != 0 ==> e.anc_w & 1 != 0 && e.anc_w & !e.chosen == 0,
        e.chosen & 2 != 0 ==> e.anc_t & 2 != 0 && e.anc_t & !e.chosen == 0,
        e.chosen & 1 == 0 ==> e.anc_w == 0,
        e.chosen & 2 == 0 ==> e.anc_t == 0,
    ensures
        ({
            let cl = fcons_cl(e, 0, common as u8, writers as u8, actives as u8, wr, exact);
            let model = consistent_b(sview(e), kptr(k, tag), wr, cl->Consistent_cw, cl->Consistent_ct,
                cl->Consistent_ww, cl->Consistent_wt, cl->Consistent_aw, cl->Consistent_at, exact);
            &&& fcons_fn(s, e, common, writers, actives, tag, wr, exact) ==> model
            &&& fown_tag_fn(s, tag) && (tag != WATCHED_ROOT_TAG || exact) ==> (fcons_fn(s, e, common,
                writers, actives, tag, wr, exact) == model)
            &&& tag > 0xE0 ==> fcons_fn(s, e, common, writers, actives, tag, wr, exact)
                || !fown_tag_fn(s, tag)
        }),
{
    let c = e.chosen;
    let f = c & 3;
    let (cm, wm, am) = (common as u8, writers as u8, actives as u8);
    let below = kbelow(tag);
    assert(below < 0x40) by (bit_vector)
        requires below == (if tag < 0xC0u8 { tag & 63u8 } else { 0u8 });
    let w = below & 1 != 0;
    let t = below & 2 != 0;
    // The tests of the code on `W`'s and `T`'s bits.
    assert((cm & !below & f == 0) == (!(cm & c & 1 != 0 && !w) && !(cm & c & 2 != 0 && !t)))
        by (bit_vector)
        requires f == c & 3u8, w == (below & 1 != 0), t == (below & 2 != 0);
    assert((wm & !below & f == 0) == (!(wm & c & 1 != 0 && !w) && !(wm & c & 2 != 0 && !t)))
        by (bit_vector)
        requires f == c & 3u8, w == (below & 1 != 0), t == (below & 2 != 0);
    if fown_tag_fn(s, tag) && tag != WATCHED_UNKNOWN_TAG && tag != WATCHED_OTHER_TAG {
        assert(tag <= 0xE0);
        assert(kptr(k, tag) is Tag && kptr(k, tag)->Tag_w == w && kptr(k, tag)->Tag_t == t);
        let b3 = below & 3;
        assert(b3 < 4 && (b3 & 1 != 0) == w && (b3 & 2 != 0) == t) by (bit_vector)
            requires b3 == below & 3u8, w == (below & 1 != 0), t == (below & 2 != 0);
        if exact {
            assert((b3 & !am & f == 0) == (!(w && c & 1 != 0 && am & 1 == 0) && !(t && c & 2 != 0
                && am & 2 == 0))) by (bit_vector)
                requires f == c & 3u8, b3 < 4, w == (b3 & 1 != 0), t == (b3 & 2 != 0);
        } else if tag == WATCHED_ROOT_TAG {
            assert(below == 0) by (bit_vector)
                requires below == (if tag < 0xC0u8 { tag & 63u8 } else { 0u8 }), tag == 0u8;
            assert(!w && !t) by (bit_vector)
                requires below == 0u8, w == (below & 1 != 0), t == (below & 2 != 0);
        } else {
            let h = mholders_fn(e, b3);
            lemma_holders_wt(e, b3);
            assert((h & !am & f == 0) == (!(h & 1 != 0 && am & 1 == 0) && !(h & 2 != 0 && am & 2
                == 0))) by (bit_vector)
                requires f == c & 3u8, h & !c == 0;
        }
    }
}

// =============================================================================================
// The tags at the head and at the latch
// =============================================================================================

/// The model's monitor of a mask state, read off the slots, is the one the `k`-slot link reads
/// off its view (`kvm`, which `kcorr` relates to the model's run).
pub proof fn lemma_sview_kvm(s: WatchedState)
    ensures sview(s) == crate::watched_stub_kcode::kvm(mview(s)),
{
    let c = s.chosen;
    assert((c & 3 == 3) == (c & 1 != 0 && c & 2 != 0)) by (bit_vector);
    let k = mview(s);
    assert(slot_node(k.w) == mnode(s, 1) && slot_node(k.t) == mnode(s, 2));
}

/// **The head's tag for a pointer with no slot above it** (`watched_fp_loop_tag` with `raw >> 6
/// == 3`): `WATCHED_TREE_TAG`, which the head always accepts, of the allocation's own tree, the
/// model's pointer with no slot and no own reference, meeting the tag invariants. Its clauses are
/// the model's (`lemma_fusable`, `lemma_musable`, `lemma_fcons` with a tag other than the root
/// tag), where the root tag's consistency clause asks more.
pub proof fn lemma_loop_tag_tree(e: WatchedState, s: WatchedState, fill: bool, anc: u8, k: KState)
    ensures
        floop_tag_fn(e, fill, anc, 0xC0) == (WATCHED_TREE_TAG, true),
        fown_tag_fn(s, WATCHED_TREE_TAG),
        WATCHED_TREE_TAG != WATCHED_ROOT_TAG,
        kptr(k, WATCHED_TREE_TAG) == (SPtr::Tag { w: false, t: false, own: Own::No }),
        crate::watched_kcompose::ktag_inv(k, WATCHED_TREE_TAG),
        crate::watched_stub_anc::ktag_closed(k, WATCHED_TREE_TAG),
{
    assert(0xC0u8 >> 6u8 == 3u8) by (bit_vector);
    crate::watched_stub_anc::lemma_ktag_high(k, WATCHED_TREE_TAG);
    assert(kbelow(0xC0u8) == 0u8);
    assert(0u8 & 1u8 == 0u8 && 0u8 & 2u8 == 0u8 && (0u8 & !crate::watched_kspec::kchosen(k)) == 0u8)
        by (bit_vector);
}

/// Two pointers with the same slots above them, or both unknown: the clauses read nothing else.
pub open spec fn same_wt(p: SPtr, q: SPtr) -> bool {
    match (p, q) {
        (SPtr::Tag { w: pw, t: pt, .. }, SPtr::Tag { w: qw, t: qt, .. }) => pw == qw && pt == qt,
        (SPtr::Unknown, SPtr::Unknown) => true,
        _ => false,
    }
}

/// The model's clauses read only the slots above the pointers (not whether one is a slot's own
/// reference).
pub proof fn lemma_clauses_wt(m: SMon, me: SMon, p: SPtr, q: SPtr, p2: SPtr, q2: SPtr, wr: bool,
    mw: bool, mt: bool, cw: bool, ct: bool, ww: bool, wt: bool, aw: bool, at: bool, ex: bool)
    requires
        same_wt(p, p2),
        same_wt(q, q2),
    ensures
        usable_b(m, p, wr, mw, mt) == usable_b(m, p2, wr, mw, mt),
        rel_b(p, q, mw, mt) == rel_b(p2, q2, mw, mt),
        consistent_b(me, p, wr, cw, ct, ww, wt, aw, at, ex) == consistent_b(me, p2, wr, cw, ct, ww,
            wt, aw, at, ex),
{
}

/// A code tag's model pointer and the one `kcorr` gives a variable (the tag's, or without its
/// own reference) have the same slots.
pub proof fn lemma_kvar_wt(k: KState, tag: u8, p: SPtr, inpv: bool)
    requires
        crate::watched_stub_kcode::kvar(k, tag, p, inpv),
    ensures
        same_wt(kptr(k, tag), p),
{
}

/// The head's tag for each carried pointer: the one `lemma_loop_tag_complete` gives, but
/// `WATCHED_TREE_TAG` for a plain pointer with no slot above it.
pub open spec fn tag_rep(e: WatchedState, fill: bool, anc: u8, p: SPtr) -> u8 {
    if p == (SPtr::Tag { w: false, t: false, own: Own::No }) {
        0xC0u8
    } else {
        crate::watched_stub_head_code::tag_raw(e, fill, anc, p)
    }
}

/// **The head's tags**: for every pointer the head's monitor admits, the head accepts the tag of
/// `tag_rep`, whose model pointer is the pointer, which meets the tag invariant, is of the
/// allocation's own tree and is not the root tag; so each of its clauses is the model's
/// (`lemma_fusable`, `lemma_musable`, `lemma_frel`, `lemma_fcons`).
pub proof fn lemma_head_rep(e: WatchedState, s2: WatchedState, fill: bool, anc: u8, p: SPtr)
    requires
        crate::watched_stub_head_code::tag_pre(e, s2, fill, anc),
        s2.tree_count == 0,
        p is Tag,
        crate::watched_stub::ptr_ok(sview(s2), p),
    ensures
        ({
            let r = floop_tag_fn(e, fill, anc, tag_rep(e, fill, anc, p));
            &&& r.1
            &&& kptr(mview(s2), r.0) == p
            &&& crate::watched_kcompose::ktag_inv(mview(s2), r.0)
            &&& fown_tag_fn(s2, r.0)
            &&& r.0 != WATCHED_ROOT_TAG
            &&& r.0 <= 0xC0
        }),
{
    if p == (SPtr::Tag { w: false, t: false, own: Own::No }) {
        lemma_loop_tag_tree(e, s2, fill, anc, mview(s2));
    } else {
        crate::watched_stub_head_code::lemma_loop_tag_complete(e, s2, fill, anc, p);
        let raw = crate::watched_stub_head_code::tag_raw(e, fill, anc, p);
        let r = floop_tag_fn(e, fill, anc, raw);
        let slots = fmain_slots_fn(e) | (if fill { 1u8 } else { 0u8 });
        let below = raw & WATCHED_ALL_SLOTS & slots;
        assert(below < 64 && (0x40u8 | below) < 0x80 && (0x80u8 | below) < 0xC0) by (bit_vector)
            requires below == raw & 63u8 & slots;
        assert(r.0 <= 0xC0);
        if r.0 == 0 {
            assert(kbelow(0u8) == 0u8 && 0u8 & 1u8 == 0u8 && 0u8 & 2u8 == 0u8) by (bit_vector)
                requires kbelow(0u8) == (if 0u8 < 0xC0u8 { 0u8 & 63u8 } else { 0u8 });
            assert(!crate::watched_kcompose::kis_w(mview(s2), 0u8));
            assert(!crate::watched_kcompose::kis_t(mview(s2), 0u8));
        }
    }
}

/// **The clauses at the latch**: where Kani's state `s` and its tags correspond to the model's
/// state `c` (`kcorr`), each code clause that passes on a variable's tag gives the model's clause
/// on the variable (for the relation and the consistency, where the pointers are in the tracked
/// object and their tags of the allocation's own tree, which `known` gives a carried pointer; a
/// key of 0x40 or a pointer outside the tracked object makes the code's clause true at the next
/// head as well).
pub proof fn lemma_latch_clauses(s: WatchedState, e: WatchedState, kc: crate::watched_stub_kcode::KCfg,
    ce: Cfg, c: Cfg, pv: ISet<nat>, v: nat, u: nat, wr: bool, held: bool, with_w: bool, common: u64,
    writers: u64, actives: u64, exact: bool)
    requires
        crate::watched_stub_kcode::kcorr(kc, c, pv),
        mview(s) == kc.s,
        minv(s),
        minv(e),
        crate::watched_kcompose::ksinv(mview(e)),
        ce.m == sview(e),
    ensures
        fusable_fn(s, crate::watched_stub_kcode::ktag(kc, v), wr) ==> lclause(ce, c, LClause::Usable {
            v, wr, mw: true, mt: true }),
        musable_fn(s, e, crate::watched_stub_kcode::ktag(kc, v), wr) == WATCHED_OK ==> lclause(ce, c,
            LClause::Usable { v, wr, mw: e.chosen & 1 != 0 && slot_usable(sview(e).w, wr), mt: false }),
        ({
            let tv = crate::watched_stub_kcode::ktag(kc, v);
            let tu = crate::watched_stub_kcode::ktag(kc, u);
            fown_tag_fn(s, tv) && fown_tag_fn(s, tu) && (!held || frel_fn(e, kbelow(tv), kbelow(tu),
                with_w)) ==> lclause(ce, c, frel_cl(e, v, u, held, with_w))
        }),
        fcons_fn(s, e, common, writers, actives, crate::watched_stub_kcode::ktag(kc, v), wr, exact)
            ==> lclause(ce, c, fcons_cl(e, v, common as u8, writers as u8, actives as u8, wr, exact)),
{
    let k = kc.s;
    crate::watched_impl_m::lemma_mview_masks(s);
    lemma_sview_kvm(s);
    assert(c.m == sview(s));
    let tv = crate::watched_stub_kcode::ktag(kc, v);
    let tu = crate::watched_stub_kcode::ktag(kc, u);
    assert(crate::watched_stub_kcode::kvar_at(kc, c, pv, v));
    assert(crate::watched_stub_kcode::kvar_at(kc, c, pv, u));
    lemma_kvar_wt(k, tv, get(c.env, v), pv.contains(v));
    lemma_kvar_wt(k, tu, get(c.env, u), pv.contains(u));
    assert(crate::watched_kcompose::ksinv(k));
    assert(slot_inv(k.w, 1u8) && slot_inv(k.t, 2u8));
    assert(s.tree_count == 0);
    assert(s.chosen & 1 != 0 ==> mok(s, 1));
    assert(s.chosen & 2 != 0 ==> mok(s, 2));
    crate::watched_stub_head_code::lemma_entry_masks(e);
    let ke = mview(e);
    crate::watched_impl_m::lemma_mview_masks(e);
    assert(e.chosen & 1 != 0 ==> mok(e, 1)) by {
        assert(slot_inv(ke.w, 1u8));
    }
    // `usable`.
    lemma_fusable(s, tv, wr);
    lemma_musable(s, e, tv, wr);
    lemma_clauses_wt(c.m, ce.m, kptr(k, tv), kptr(k, tu), get(c.env, v), get(c.env, u), wr, true,
        true, false, false, false, false, false, false, exact);
    lemma_clauses_wt(c.m, ce.m, kptr(k, tv), kptr(k, tu), get(c.env, v), get(c.env, u), wr, e.chosen
        & 1 != 0 && slot_usable(sview(e).w, wr), false, false, false, false, false, false, false, exact);
    // The relation.
    if fown_tag_fn(s, tv) && fown_tag_fn(s, tu) {
        lemma_fkey(s, tv, true);
        lemma_fkey(s, tu, true);
        lemma_frel(e, k, held, tv, tu, kbelow(tv), kbelow(tu), with_w);
        let cl = frel_cl(e, v, u, held, with_w);
        lemma_clauses_wt(c.m, ce.m, kptr(k, tv), kptr(k, tu), get(c.env, v), get(c.env, u), wr,
            cl->Rel_mw, cl->Rel_mt, false, false, false, false, false, false, exact);
    }
    // The consistency.
    lemma_fcons(s, e, k, common, writers, actives, tv, wr, exact);
    let cl = fcons_cl(e, v, common as u8, writers as u8, actives as u8, wr, exact);
    lemma_clauses_wt(c.m, ce.m, kptr(k, tv), kptr(k, tu), get(c.env, v), get(c.env, u), wr, false,
        false, cl->Consistent_cw, cl->Consistent_ct, cl->Consistent_ww, cl->Consistent_wt,
        cl->Consistent_aw, cl->Consistent_at, exact);
    assert(fcons_cl(e, 0, common as u8, writers as u8, actives as u8, wr, exact)->Consistent_cw
        == cl->Consistent_cw);
}

/// **The clauses at the head**: where the head's view of the real state `hv` meets the model's
/// clauses, the head's state `s2` meets the code's, with tags whose model pointers have the
/// variables' slots (the head's tags of `lemma_head_rep` for the carried pointers, the unchanged
/// ones for the others). For the consistency, the tag is not the root tag (`tag_rep` gives
/// `WATCHED_TREE_TAG` for a pointer with no slot); for the relation, a key of 0x40 (a pointer
/// outside the tracked object, or a tag outside the allocation's own tree) makes the code's
/// clause true (`lemma_frel`).
pub proof fn lemma_head_clauses(s2: WatchedState, e: WatchedState, ce: Cfg, hv: Cfg, v: nat, u: nat,
    tv: u8, tu: u8, wr: bool, held: bool, with_w: bool, common: u64, writers: u64, actives: u64,
    exact: bool)
    requires
        minv(s2),
        crate::watched_kcompose::ksinv(mview(s2)),
        s2.chosen & e.chosen == e.chosen,
        minv(e),
        crate::watched_kcompose::ksinv(mview(e)),
        ce.m == sview(e),
        hv.m == sview(s2),
        same_wt(kptr(mview(s2), tv), get(hv.env, v)),
        same_wt(kptr(mview(s2), tu), get(hv.env, u)),
    ensures
        lclause(ce, hv, LClause::Usable { v, wr, mw: true, mt: true }) ==> fusable_fn(s2, tv, wr),
        lclause(ce, hv, LClause::Usable { v, wr, mw: e.chosen & 1 != 0 && slot_usable(sview(e).w, wr),
            mt: false }) ==> musable_fn(s2, e, tv, wr) == WATCHED_OK,
        fown_tag_fn(s2, tv) && fown_tag_fn(s2, tu) && lclause(ce, hv, frel_cl(e, v, u, held, with_w))
            ==> (!held || frel_fn(e, kbelow(tv), kbelow(tu), with_w)),
        fown_tag_fn(s2, tv) && (tv != WATCHED_ROOT_TAG || exact) && lclause(ce, hv, fcons_cl(e, v,
            common as u8, writers as u8, actives as u8, wr, exact)) ==> fcons_fn(s2, e, common, writers,
            actives, tv, wr, exact),
{
    let k = mview(s2);
    crate::watched_impl_m::lemma_mview_masks(s2);
    assert(slot_inv(k.w, 1u8) && slot_inv(k.t, 2u8));
    assert(s2.tree_count == 0);
    assert(s2.chosen & 1 != 0 ==> mok(s2, 1));
    assert(s2.chosen & 2 != 0 ==> mok(s2, 2));
    crate::watched_stub_head_code::lemma_entry_masks(e);
    let ke = mview(e);
    crate::watched_impl_m::lemma_mview_masks(e);
    assert(e.chosen & 1 != 0 ==> mok(e, 1)) by {
        assert(slot_inv(ke.w, 1u8));
    }
    let (c2, c) = (s2.chosen, e.chosen);
    assert(c & 1 != 0 ==> c2 & 1 != 0) by (bit_vector)
        requires c2 & c == c;
    lemma_fusable(s2, tv, wr);
    lemma_musable(s2, e, tv, wr);
    lemma_clauses_wt(hv.m, ce.m, kptr(k, tv), kptr(k, tu), get(hv.env, v), get(hv.env, u), wr, true,
        true, false, false, false, false, false, false, exact);
    lemma_clauses_wt(hv.m, ce.m, kptr(k, tv), kptr(k, tu), get(hv.env, v), get(hv.env, u), wr,
        e.chosen & 1 != 0 && slot_usable(sview(e).w, wr), false, false, false, false, false, false,
        false, exact);
    if fown_tag_fn(s2, tv) && fown_tag_fn(s2, tu) {
        lemma_fkey(s2, tv, true);
        lemma_fkey(s2, tu, true);
        lemma_frel(e, k, held, tv, tu, kbelow(tv), kbelow(tu), with_w);
        let cl = frel_cl(e, v, u, held, with_w);
        lemma_clauses_wt(hv.m, ce.m, kptr(k, tv), kptr(k, tu), get(hv.env, v), get(hv.env, u), wr,
            cl->Rel_mw, cl->Rel_mt, false, false, false, false, false, false, exact);
    }
    lemma_fcons(s2, e, k, common, writers, actives, tv, wr, exact);
    let cl = fcons_cl(e, v, common as u8, writers as u8, actives as u8, wr, exact);
    lemma_clauses_wt(hv.m, ce.m, kptr(k, tv), kptr(k, tu), get(hv.env, v), get(hv.env, u), wr, false,
        false, cl->Consistent_cw, cl->Consistent_ct, cl->Consistent_ww, cl->Consistent_wt,
        cl->Consistent_aw, cl->Consistent_at, exact);
}

// =============================================================================================
// `kani::alias::on_path` and `above`
// =============================================================================================

/// A tag of the allocation's own tree is a pointer with the slots of its `below`.
pub proof fn lemma_kptr_own(s: WatchedState, tag: u8)
    requires
        s.tree_count == 0,
        fown_tag_fn(s, tag),
    ensures
        kptr(mview(s), tag) is Tag,
        kptr(mview(s), tag)->Tag_w == (kbelow(tag) & 1 != 0),
        kptr(mview(s), tag)->Tag_t == (kbelow(tag) & 2 != 0),
{
    if tag >= 0xC0 {
        assert(tag == WATCHED_TREE_TAG);
        assert(kbelow(tag) == 0);
    }
}

/// `on_path` reads only the slots above the pointer.
pub proof fn lemma_onpath_wt(m: SMon, p: SPtr, p2: SPtr)
    requires
        same_wt(p, p2),
    ensures
        onpath_b(m, p) == onpath_b(m, p2),
{
}

/// **The code's `on_path` is the model's** (`watched_fp_on_path`, which `fp_alias_value` runs for
/// a tag of the allocation's own tree), on `W` and `T`.
pub proof fn lemma_fonpath(s: WatchedState, tag: u8)
    requires
        s.tree_count == 0,
        s.chosen & 1 != 0 ==> mok(s, 1),
        s.chosen & 2 != 0 ==> mok(s, 2),
        fown_tag_fn(s, tag),
    ensures
        fonpath_fn(s, tag) == onpath_b(sview(s), kptr(mview(s), tag)),
{
    let c = s.chosen;
    let v = s.valid;
    let b = kbelow(tag);
    assert((c & v & !b & 3 == 0) == ((c & 1 != 0 && v & 1 != 0 ==> b & 1 != 0) && (c & 2 != 0 && v
        & 2 != 0 ==> b & 2 != 0))) by (bit_vector);
    lemma_kptr_own(s, tag);
    let m = sview(s);
    if c & 1 != 0 {
        lemma_slot_usable(mslot(s, 1, 0, 0), false);
        assert(m.w == Some(mnode(s, 1)));
        assert((m.w->Some_0.perm != Perm::Disabled) == (v & 1 != 0));
    } else {
        assert(m.w is None);
    }
    if c & 2 != 0 {
        lemma_slot_usable(mslot(s, 2, 0, 0), false);
        assert(m.t == Some(mnode(s, 2)));
        assert((m.t->Some_0.perm != Perm::Disabled) == (v & 2 != 0));
    } else {
        assert(m.t is None);
    }
}

/// **The code's `above` is the relation** (`watched_fp_above`, for tags of the allocation's own
/// tree) on the filled slots among `W` and `T`.
pub proof fn lemma_fabove(s: WatchedState, a: u8, b: u8)
    requires
        s.tree_count == 0,
        fown_tag_fn(s, a),
        fown_tag_fn(s, b),
    ensures
        fabove_fn(s, a, b) == rel_b(kptr(mview(s), a), kptr(mview(s), b), s.chosen & 1 != 0,
            s.chosen & 2 != 0),
{
    let c = s.chosen;
    let ba = kbelow(a);
    let bb = kbelow(b);
    assert((ba & c & !bb & 3 == 0) == ((ba & 1 != 0 && c & 1 != 0 ==> bb & 1 != 0) && (ba & 2 != 0
        && c & 2 != 0 ==> bb & 2 != 0))) by (bit_vector);
    lemma_kptr_own(s, a);
    lemma_kptr_own(s, b);
}

/// The model's clause of `above` between the pointers in `v` and `u`: the relation on `W`, and on
/// `T` where `T` was filled at the start `e`.
pub open spec fn fabove_cl(e: WatchedState, v: nat, u: nat) -> LClause {
    LClause::Rel { v, u, mw: true, mt: e.chosen & 2 != 0 }
}

/// The clause's constants read `T` only where `T` is filled at the start.
pub proof fn lemma_fabove_wf(ce: Cfg, e: WatchedState, v: nat, u: nat)
    requires
        ce.m == sview(e),
    ensures
        lclause_wf(ce, fabove_cl(e, v, u)),
{
}

/// **`on_path` and `above` at a latch**: where the code's predicate passes on the variables' tags in
/// Kani's state, which corresponds to the model's (`kcorr`), the model's holds; for `above`, with
/// the slots filled at the start `e` still filled.
pub proof fn lemma_latch_alias(s: WatchedState, e: WatchedState, kc: crate::watched_stub_kcode::KCfg,
    ce: Cfg, c: Cfg, pv: ISet<nat>, v: nat, u: nat)
    requires
        crate::watched_stub_kcode::kcorr(kc, c, pv),
        mview(s) == kc.s,
        minv(s),
        ce.m == sview(e),
    ensures
        ({
            let tv = crate::watched_stub_kcode::ktag(kc, v);
            fown_tag_fn(s, tv) && fonpath_fn(s, tv) ==> onpath_b(c.m, get(c.env, v))
        }),
        ({
            let tv = crate::watched_stub_kcode::ktag(kc, v);
            let tu = crate::watched_stub_kcode::ktag(kc, u);
            fown_tag_fn(s, tv) && fown_tag_fn(s, tu) && s.chosen & e.chosen == e.chosen && fabove_fn(s,
                tv, tu) ==> lclause(ce, c, fabove_cl(e, v, u))
        }),
{
    let k = kc.s;
    crate::watched_impl_m::lemma_mview_masks(s);
    lemma_sview_kvm(s);
    assert(c.m == sview(s));
    let tv = crate::watched_stub_kcode::ktag(kc, v);
    let tu = crate::watched_stub_kcode::ktag(kc, u);
    assert(crate::watched_stub_kcode::kvar_at(kc, c, pv, v));
    assert(crate::watched_stub_kcode::kvar_at(kc, c, pv, u));
    lemma_kvar_wt(k, tv, get(c.env, v), pv.contains(v));
    lemma_kvar_wt(k, tu, get(c.env, u), pv.contains(u));
    assert(crate::watched_kcompose::ksinv(k));
    assert(slot_inv(k.w, 1u8) && slot_inv(k.t, 2u8));
    assert(s.tree_count == 0);
    assert(s.chosen & 1 != 0 ==> mok(s, 1));
    assert(s.chosen & 2 != 0 ==> mok(s, 2));
    if fown_tag_fn(s, tv) {
        lemma_fonpath(s, tv);
        lemma_onpath_wt(c.m, kptr(k, tv), get(c.env, v));
    }
    if fown_tag_fn(s, tv) && fown_tag_fn(s, tu) && s.chosen & e.chosen == e.chosen && fabove_fn(s,
        tv, tu) {
        lemma_fabove(s, tv, tu);
        lemma_clauses_wt(c.m, ce.m, kptr(k, tv), kptr(k, tu), get(c.env, v), get(c.env, u), false,
            true, e.chosen & 2 != 0, false, false, false, false, false, false, false);
        lemma_clauses_wt(c.m, ce.m, kptr(k, tv), kptr(k, tu), get(c.env, v), get(c.env, u), false,
            s.chosen & 1 != 0, s.chosen & 2 != 0, false, false, false, false, false, false, false);
        // The pointer's slots are filled (`ktag_inv`), and `T` filled at the start is filled here.
        let (bv, cs, ce2) = (kbelow(tv), s.chosen, e.chosen);
        assert(crate::watched_kcompose::ktag_inv(k, tv));
        assert(bv & !cs == 0);
        assert(bv & 1 != 0 ==> cs & 1 != 0) by (bit_vector)
            requires bv & !cs == 0u8;
        assert(ce2 & 2 != 0 ==> cs & 2 != 0) by (bit_vector)
            requires cs & ce2 == ce2;
        lemma_kptr_own(s, tv);
        lemma_kptr_own(s, tu);
    }
}

/// **`on_path` and `above` at the head**: where the head's view of the real state `hv` meets the
/// model's predicate, the head's state `s2` meets the code's, with tags whose model pointers have
/// the variables' slots; for `above`, with `T` filled at the head exactly where it was at the
/// start (the head fills only `W`).
pub proof fn lemma_head_alias(s2: WatchedState, e: WatchedState, ce: Cfg, hv: Cfg, v: nat, u: nat,
    tv: u8, tu: u8)
    requires
        minv(s2),
        crate::watched_kcompose::ksinv(mview(s2)),
        ce.m == sview(e),
        hv.m == sview(s2),
        same_wt(kptr(mview(s2), tv), get(hv.env, v)),
        same_wt(kptr(mview(s2), tu), get(hv.env, u)),
    ensures
        fown_tag_fn(s2, tv) && onpath_b(hv.m, get(hv.env, v)) ==> fonpath_fn(s2, tv),
        fown_tag_fn(s2, tv) && fown_tag_fn(s2, tu) && s2.chosen & 2 == e.chosen & 2 && lclause(ce, hv,
            fabove_cl(e, v, u)) ==> fabove_fn(s2, tv, tu),
{
    let k = mview(s2);
    crate::watched_impl_m::lemma_mview_masks(s2);
    assert(slot_inv(k.w, 1u8) && slot_inv(k.t, 2u8));
    assert(s2.tree_count == 0);
    assert(s2.chosen & 1 != 0 ==> mok(s2, 1));
    assert(s2.chosen & 2 != 0 ==> mok(s2, 2));
    if fown_tag_fn(s2, tv) {
        lemma_fonpath(s2, tv);
        lemma_onpath_wt(hv.m, kptr(k, tv), get(hv.env, v));
    }
    if fown_tag_fn(s2, tv) && fown_tag_fn(s2, tu) && s2.chosen & 2 == e.chosen & 2 {
        lemma_fabove(s2, tv, tu);
        lemma_clauses_wt(hv.m, ce.m, kptr(k, tv), kptr(k, tu), get(hv.env, v), get(hv.env, u), false,
            true, e.chosen & 2 != 0, false, false, false, false, false, false, false);
        lemma_clauses_wt(hv.m, ce.m, kptr(k, tv), kptr(k, tu), get(hv.env, v), get(hv.env, u), false,
            s2.chosen & 1 != 0, s2.chosen & 2 != 0, false, false, false, false, false, false, false);
        let (c2, c) = (s2.chosen, e.chosen);
        assert((c2 & 2 != 0) == (c & 2 != 0)) by (bit_vector)
            requires c2 & 2 == c & 2;
    }
}

} // verus!
