// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Several loops and nested loops. A path of Kani's contract check through a loop that is not
//! the first one it enters takes the loop's snapshot from its own state, not from the unrolled
//! run's. This module builds the pieces for those paths:
//!
//! - `theorem_khead_cover_rel` (theorem 21 for a snapshot of the check): the head state that a
//!   snapshot `e2` of the check gives, with the choices of the unrolled run's state `x`, passes
//!   the head's check and stands for `x` on every slot `e2` fills, when `e2`'s filled slots are
//!   those of the unrolled run's snapshot up to `ksim` and satisfy the head's consistency
//!   conditions (`khc`).
//! - `lemma_khwd_xstep`: one event of the code changes a filled slot it disables only in its
//!   validity, its `initialized` and its `active` (`khw`); with the unrolled run's slot after
//!   the event, `lemma_khc_next` gives the head's consistency of the check's slot after it.

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_impl::{WatchedSlot, slot_empty_fn, step_fn, fill_fn, unprotect_fn, WATCHED_OK,
    WATCHED_EXPOSED_TAG};
use crate::watched_compose::{slot_ok, slot_node, slot_perm, lemma_slot_nofill};
use crate::watched_kspec::*;
use crate::watched_kloop::*;
use crate::watched_kloopr::*;
use crate::watched_kwild::*;
use crate::watched_kperm::{lemma_kapply_j, lemma_kkeep_j, lemma_kwrote_j, lemma_kend_skip_j,
    lemma_kunprotect_j};
use crate::watched_kcompose::{lemma_kend_parts, kpick};
use crate::watched_compose::no_int;
use crate::watched_wild::*;
use crate::watched_kinst::*;
use crate::watched_kcontract::*;
use crate::watched_kcontractr::*;
use crate::watched_impl::WATCHED_UNKNOWN_TAG;
use crate::watched_knoexp::all_main;
use crate::watched_compose::no_int_ev;
use crate::watched_kframes::lemma_run_step;

verus! {

// =============================================================================================
// Theorem 21 for a snapshot of the check
// =============================================================================================

/// The consistency a filled slot of the check needs for the head's check: what `slot_ok` says
/// of its permission bits whether or not it is valid, and `kraw2`'s `active` rule.
pub open spec fn khc(y: WatchedSlot) -> bool {
    &&& y.conflicted ==> y.protected && !y.active && !y.frozen
    &&& y.interior && !y.active ==> !y.frozen
    &&& y.active ==> y.initialized
}

/// A filled slot that `slot_ok` and `kraw_ok` describe has the head's consistency.
pub proof fn lemma_khc_raw(y: WatchedSlot)
    requires
        y.chosen,
        kraw_ok(y),
    ensures
        khc(y),
{
}

/// One slot: the snapshot slot `e2` of the check stands for the unrolled run's snapshot slot `a`
/// (`ksim`), which moved to `x`; if the latch check of `x` against `e2` passes, the head slot
/// from `e2` with `x`'s choices passes the head's check and stands for `x`.
pub proof fn lemma_khead_slot_rel(a: WatchedSlot, e2: WatchedSlot, x: WatchedSlot, common: bool,
    writers: bool, may: bool, init_ok: bool)
    requires
        e2.chosen,
        ksim(a, e2),
        khc(e2),
        kraw_ok(a),
        kraw_ok(x),
        kmono2(a, x),
        klatch_slot(x, e2, common, writers, may, init_ok),
    ensures
        ({
            let h = khead_slot(e2, common, writers, may, init_ok, x.valid, x.valid && x.active, x.valid
                && x.frozen, x.valid && x.conflicted, x.initialized);
            &&& khead_ok(e2, h)
            &&& ksim(x, h)
            &&& khc(h)
        }),
{
    let h = khead_slot(e2, common, writers, may, init_ok, x.valid, x.valid && x.active, x.valid
        && x.frozen, x.valid && x.conflicted, x.initialized);
    assert(a.chosen);
    if x.valid {
        assert(a.valid && e2.valid);
        assert(e2.frozen == a.frozen && e2.conflicted == a.conflicted);
        if !a.frozen || a.interior {
            assert(e2.active == a.active);
        }
        assert(h.valid);
        assert(h.frozen == x.frozen);
        assert(h.conflicted == x.conflicted);
        if !x.frozen || x.interior {
            assert(h.active == x.active);
        }
    } else {
        assert(!h.valid);
    }
    assert(khead_ok(e2, h));
    assert(ksim(x, h));
}

/// Slot `j` of the head state `khv(e, x)`.
pub proof fn lemma_khv_j(e: KState, x: KState, common: u8, writers: u8, may: u8, inits: u8, j: int)
    requires
        0 <= j < 6,
    ensures
        ({
            let xj = kslot(x, j);
            kslot(khv(e, x, common, writers, may, inits), j) == khead_slot(kslot(e, j), common & kbit(j)
                != 0, writers & kbit(j) != 0, may & kbit(j) != 0, inits & kbit(j) != 0, xj.valid, xj.valid && xj.active,
                xj.valid && xj.frozen, xj.valid && xj.conflicted, xj.initialized)
        }),
{
    hide(khead_slot);
    hide(khv);
    hide(m6);
    hide(kvalid);
    hide(kv_active);
    hide(kv_frozen);
    hide(kv_conflicted);
    hide(kv_init);
    lemma_khv_fields(e, x, common, writers, may, inits);
    lemma_kv_bits(x);
}

/// Slot `j` of the latch check.
pub proof fn lemma_klatch_j(s: KState, e: KState, common: u8, writers: u8, may: u8, inits: u8, j: int)
    requires
        0 <= j < 6,
        klatch(s, e, common, writers, may, inits),
    ensures
        klatch_slot(kslot(s, j), kslot(e, j), common & kbit(j) != 0, writers & kbit(j) != 0, may
            & kbit(j) != 0, inits
            & kbit(j) != 0),
{
    hide(klatch_slot);
}

/// The head's check of a slot, from the slots of `khead_result`.
pub proof fn lemma_khead_result_of(e: KState, h: KState)
    requires
        forall|j: int| 0 <= j < 6 ==> khead_ok(#[trigger] kslot(e, j), kslot(h, j)),
    ensures
        khead_result(e, h),
{
    assert(khead_ok(kslot(e, 0), kslot(h, 0)));
    assert(khead_ok(kslot(e, 1), kslot(h, 1)));
    assert(khead_ok(kslot(e, 2), kslot(h, 2)));
    assert(khead_ok(kslot(e, 3), kslot(h, 3)));
    assert(khead_ok(kslot(e, 4), kslot(h, 4)));
    assert(khead_ok(kslot(e, 5), kslot(h, 5)));
}

/// What theorem 21 for a snapshot of the check needs of one slot.
pub open spec fn khrel_j(e: KState, e2: KState, x: KState, j: int) -> bool {
    &&& kslot(e2, j).chosen ==> ksim(kslot(e, j), kslot(e2, j)) && khc(kslot(e2, j)) && kraw_ok(
        kslot(e, j)) && kraw_ok(kslot(x, j)) && kmono2(kslot(e, j), kslot(x, j))
    &&& !kslot(e2, j).chosen ==> kslot(e2, j) == slot_empty_fn()
}

/// Theorem 21 for one slot of a snapshot of the check.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_cover_rel_j(e: KState, e2: KState, x: KState, common: u8, writers: u8,
    may: u8, inits: u8, j: int)
    requires
        0 <= j < 6,
        khrel_j(e, e2, x, j),
        klatch(x, e2, common, writers, may, inits),
    ensures
        ({
            let h = khv(e2, x, common, writers, may, inits);
            &&& khead_ok(kslot(e2, j), kslot(h, j))
            &&& kslot(e2, j).chosen ==> ksim(kslot(x, j), kslot(h, j)) && khc(kslot(h, j))
            &&& !kslot(e2, j).chosen ==> kslot(h, j) == kslot(e2, j)
        }),
{
    hide(khead_slot);
    hide(khead_ok);
    hide(kraw_ok);
    hide(kmono2);
    hide(klatch_slot);
    hide(ksim);
    hide(khv);
    hide(klatch);
    let c = common & kbit(j) != 0;
    let w = writers & kbit(j) != 0;
    let m = may & kbit(j) != 0;
    let ib = inits & kbit(j) != 0;
    lemma_khv_j(e2, x, common, writers, may, inits, j);
    lemma_klatch_j(x, e2, common, writers, may, inits, j);
    let e2j = kslot(e2, j);
    let xj = kslot(x, j);
    if e2j.chosen {
        lemma_khead_slot_rel(kslot(e, j), e2j, xj, c, w, m, ib);
    } else {
        reveal(khead_slot);
        reveal(khead_ok);
    }
}

/// Theorem 24 (theorem 21 for a snapshot of the check). Take a snapshot `e2` of the check whose
/// filled slots stand for those of the unrolled run's snapshot `e` (`ksim`) and have the head's
/// consistency (`khc`), and whose other slots are free, and the unrolled run's state `x`, to
/// which every slot filled in `e` moved forward (`kmono2`). If the latch check of `x` against
/// `e2` passes, the head state from `e2` with `x`'s choices passes the head's check, its slots
/// that `e2` fills stand for `x`'s (and keep the head's consistency), its other slots are `e2`'s,
/// and its `lost` is `x`'s.
pub proof fn theorem_khead_cover_rel(e: KState, e2: KState, x: KState, common: u8, writers: u8,
    may: u8, inits: u8)
    requires
        forall|j: int| 0 <= j < 6 ==> #[trigger] khrel_j(e, e2, x, j),
        e2.lost ==> x.lost,
        klatch(x, e2, common, writers, may, inits),
    ensures
        ({
            let h = khv(e2, x, common, writers, may, inits);
            &&& khead_result(e2, h)
            &&& forall|j: int|
                0 <= j < 6 && #[trigger] kslot(e2, j).chosen ==> ksim(kslot(x, j), kslot(h, j))
                    && khc(kslot(h, j))
            &&& forall|j: int|
                0 <= j < 6 && !(#[trigger] kslot(e2, j)).chosen ==> kslot(h, j) == kslot(e2, j)
            &&& h.lost == x.lost
            &&& h.unknown_exposed == (e2.unknown_exposed || x.unknown_exposed)
            &&& h.expose_slots == e2.expose_slots && h.tree_count == e2.tree_count
        }),
{
    hide(khead_slot);
    hide(khead_ok);
    hide(kraw_ok);
    hide(kmono2);
    hide(klatch_slot);
    hide(ksim);
    hide(khv);
    hide(khrel_j);
    let h = khv(e2, x, common, writers, may, inits);
    assert forall|j: int| 0 <= j < 6 implies khead_ok(#[trigger] kslot(e2, j), kslot(h, j)) && (
    kslot(e2, j).chosen ==> ksim(kslot(x, j), kslot(h, j)) && khc(kslot(h, j))) && (!kslot(e2,
        j).chosen ==> kslot(h, j) == kslot(e2, j)) by {
        assert(khrel_j(e, e2, x, j));
        lemma_cover_rel_j(e, e2, x, common, writers, may, inits, j);
    }
    lemma_khead_result_of(e2, h);
    lemma_khv_fields(e2, x, common, writers, may, inits);
}

// =============================================================================================
// The head's consistency along the check's runs
// =============================================================================================

/// The bits of a slot the head's consistency reads, and its validity.
pub open spec fn kpb_eq(y: WatchedSlot, y2: WatchedSlot) -> bool {
    &&& y2.chosen == y.chosen && y2.valid == y.valid && y2.frozen == y.frozen
    &&& y2.interior == y.interior && y2.conflicted == y.conflicted && y2.protected == y.protected
    &&& y2.active == y.active
}

/// One event of the code: a filled slot it leaves disabled keeps its `frozen`, its interior
/// mutability, its `active` and, while conflicted, its conflict and protector; a slot it fills
/// is valid.
pub open spec fn khw(y: WatchedSlot, y2: WatchedSlot) -> bool {
    &&& y.chosen && !y2.valid ==> y2.frozen == y.frozen && y2.interior == y.interior && (
    y2.conflicted ==> y.conflicted && y2.protected == y.protected) && (y.active ==> y2.active)
    &&& !y.chosen && y2.chosen ==> y2.valid
    &&& y.chosen ==> y2.chosen
}

pub open spec fn khwj(s: KState, s2: KState, j: int) -> bool {
    khw(kslot(s, j), kslot(s2, j))
}

pub open spec fn khwd(s: KState, s2: KState) -> bool {
    forall|j: int| 0 <= j < 6 ==> #[trigger] khwj(s, s2, j)
}

pub open spec fn kpbj(s: KState, s2: KState, j: int) -> bool {
    kpb_eq(kslot(s, j), kslot(s2, j))
}

pub open spec fn kpbd(s: KState, s2: KState) -> bool {
    forall|j: int| 0 <= j < 6 ==> #[trigger] kpbj(s, s2, j)
}

pub proof fn lemma_khw_of_pb(y: WatchedSlot, y2: WatchedSlot)
    requires
        kpb_eq(y, y2),
    ensures
        khw(y, y2),
{
}

pub proof fn lemma_khw_pb_after(y: WatchedSlot, y1: WatchedSlot, y2: WatchedSlot)
    requires
        khw(y, y1),
        kpb_eq(y1, y2),
    ensures
        khw(y, y2),
{
}

pub proof fn lemma_khw_pb_before(y: WatchedSlot, y1: WatchedSlot, y2: WatchedSlot)
    requires
        kpb_eq(y, y1),
        khw(y1, y2),
    ensures
        khw(y, y2),
{
}

pub proof fn lemma_khw_unprotect(y: WatchedSlot, y1: WatchedSlot, end: bool)
    requires
        khw(y, y1),
    ensures
        khw(y, unprotect_fn(y1, end)),
{
}

pub proof fn lemma_khw_step(y: WatchedSlot, l: bool, f: bool, wr: bool)
    requires
        !y.chosen ==> !l && !f,
    ensures
        khw(y, step_fn(y, l, f, wr)),
{
}

pub proof fn lemma_khw_fill(y: WatchedSlot, pick: bool, anc: u8, tree: u8, covers: bool,
    interior: bool, is_shared: bool, is_protected: bool, is_strong: bool, after_write: bool)
    requires
        pick ==> !y.chosen,
    ensures
        khw(y, fill_fn(y, pick, anc, tree, covers, interior, is_shared, is_protected, is_strong,
            after_write)),
{
    reveal(fill_fn);
}

pub proof fn lemma_kpbd_refl(s: KState)
    ensures
        kpbd(s, s),
        khwd(s, s),
{
    assert forall|j: int| 0 <= j < 6 implies #[trigger] khwj(s, s, j) by {
        lemma_khw_of_pb(kslot(s, j), kslot(s, j));
    }
}

pub proof fn lemma_khwd_pb_after(s: KState, s1: KState, s2: KState)
    requires
        khwd(s, s1),
        kpbd(s1, s2),
    ensures
        khwd(s, s2),
{
    hide(khw);
    hide(kpb_eq);
    assert forall|j: int| 0 <= j < 6 implies #[trigger] khwj(s, s2, j) by {
        assert(khwj(s, s1, j));
        assert(kpbj(s1, s2, j));
        lemma_khw_pb_after(kslot(s, j), kslot(s1, j), kslot(s2, j));
    }
}

pub proof fn lemma_khwd_apply(s: KState, l: u8, f: u8, wr: bool)
    ensures
        khwd(s, kapply(s, l, f, wr).1),
{
    hide(step_fn);
    hide(khw);
    let r = kapply(s, l, f, wr);
    assert forall|j: int| 0 <= j < 6 implies #[trigger] khwj(s, r.1, j) by {
        lemma_kapply_j(s, l, f, wr, j);
        let x = kslot(s, j);
        let ok = r.0 == WATCHED_OK;
        let nc = s.cell & kbit(j) == 0u8;
        lemma_khw_step(x, x.chosen && l & kbit(j) != 0u8 && nc && ok, x.chosen && f & kbit(j)
            != 0u8 && nc && ok, wr);
    }
}

/// `kpbd` from its six slots.
pub proof fn lemma_kpbd_of6(s: KState, s2: KState)
    requires
        kpb_eq(s.w, s2.w) && kpb_eq(s.t, s2.t) && kpb_eq(s.e1, s2.e1),
        kpb_eq(s.e2, s2.e2) && kpb_eq(s.e3, s2.e3) && kpb_eq(s.e4, s2.e4),
    ensures
        kpbd(s, s2),
{
    hide(kpb_eq);
    assert forall|j: int| 0 <= j < 6 implies #[trigger] kpbj(s, s2, j) by {}
}

/// `khwd` from `kpbd`.
pub proof fn lemma_khwd_of_pbd(s: KState, s2: KState)
    requires
        kpbd(s, s2),
    ensures
        khwd(s, s2),
{
    hide(kpb_eq);
    hide(khw);
    assert forall|j: int| 0 <= j < 6 implies #[trigger] khwj(s, s2, j) by {
        assert(kpbj(s, s2, j));
        lemma_khw_of_pb(kslot(s, j), kslot(s2, j));
    }
}

pub proof fn lemma_kpb_keep(x: WatchedSlot, keep: bool)
    ensures
        kpb_eq(x, kkeep_slot(x, keep)),
{
}

pub proof fn lemma_kpb_wrote(x: WatchedSlot, w: bool)
    ensures
        kpb_eq(x, kwrote_slot(x, w)),
{
}

pub proof fn lemma_kpb_exposed(x: WatchedSlot, v: bool)
    ensures
        kpb_eq(x, WatchedSlot { exposed: v, ..x }),
{
}

#[verifier::spinoff_prover]
pub proof fn lemma_kpbd_keep(s: KState, keep: u8)
    ensures
        kpbd(s, kkeep(s, keep)),
{
    hide(kkeep_slot);
    hide(kpb_eq);
    hide(kpbd);
    let s2 = kkeep(s, keep);
    lemma_kpb_keep(s.w, keep & 1 != 0);
    lemma_kpb_keep(s.t, keep & 2 != 0);
    lemma_kpb_keep(s.e1, keep & 4 != 0);
    lemma_kpb_keep(s.e2, keep & 8 != 0);
    lemma_kpb_keep(s.e3, keep & 16 != 0);
    lemma_kpb_keep(s.e4, keep & 32 != 0);
    lemma_kpbd_of6(s, s2);
}

#[verifier::spinoff_prover]
pub proof fn lemma_kpbd_wrote(s: KState, w: bool)
    ensures
        kpbd(s, kwrote(s, w)),
{
    hide(kwrote_slot);
    hide(kpb_eq);
    hide(kpbd);
    let s2 = kwrote(s, w);
    lemma_kpb_wrote(s.w, w);
    lemma_kpb_wrote(s.t, w);
    lemma_kpb_wrote(s.e1, w);
    lemma_kpb_wrote(s.e2, w);
    lemma_kpb_wrote(s.e3, w);
    lemma_kpb_wrote(s.e4, w);
    lemma_kpbd_of6(s, s2);
}

pub proof fn lemma_khwd_wild(s: KState, wr: bool, own: u8, older: u8, has_older: bool,
    local0: u8, foreign0: u8)
    ensures
        khwd(s, kwild(s, wr, own, older, has_older, local0, foreign0).1),
{
    hide(kapply);
    hide(kwild_pre);
    hide(kwild_local);
    hide(kwild_foreign);
    hide(kkept);
    hide(kcands);
    hide(kkeep);
    hide(khwd);
    hide(kpbd);
    let pre = kwild_pre(s, wr, own, older, has_older);
    let go = pre == WATCHED_OK;
    let gom: u8 = if go { 0xFFu8 } else { 0u8 };
    let l = (local0 | kwild_local(s, wr, own)) & gom;
    let f = (foreign0 | kwild_foreign(s, wr, own, older, has_older)) & gom;
    let r = kapply(s, l, f, wr && go);
    lemma_khwd_apply(s, l, f, wr && go);
    lemma_kpbd_keep(r.1, kkept(s, wr, local0));
    lemma_khwd_pb_after(s, r.1, kkeep(r.1, kkept(s, wr, local0)));
}

pub proof fn lemma_khwd_access(s: KState, tag: u8, wr: bool)
    ensures
        khwd(s, kaccess(s, tag, wr, true).1),
{
    hide(kapply);
    hide(kwild);
    hide(kwrote);
    hide(khwd);
    if s.lost {
        lemma_kpbd_refl(s);
    } else if s.exposed_values && tag == WATCHED_EXPOSED_TAG {
        if s.unknown_exposed {
            lemma_kpbd_refl(s);
        } else {
            lemma_khwd_wild(s, wr, 0, 0, false, 0, 0);
        }
    } else {
        let known = tag <= 0xCD;
        let mask = if known { 63u8 } else { 0u8 };
        let below = kbelow(tag);
        if s.tree_count == 0 || !known || ktree_of(s, tag) == 0 {
            let r = kapply(s, below, !below & mask, wr);
            lemma_khwd_apply(s, below, !below & mask, wr);
            lemma_kpbd_wrote(r.1, known && r.0 == WATCHED_OK && wr);
            lemma_khwd_pb_after(s, r.1, kwrote(r.1, known && r.0 == WATCHED_OK && wr));
        } else if s.unknown_exposed {
            lemma_kpbd_refl(s);
        } else {
            let tree = ktree_of(s, tag);
            let own = ktree_slots(s, tree);
            let older = if tree < 14 { s.tree_older[tree as int] } else { 0u8 };
            lemma_khwd_wild(s, wr, own, older, true, below, own & !below);
        }
    }
}

pub proof fn lemma_khwd_dealloc(s: KState, tag: u8)
    ensures
        khwd(s, kdealloc(s, tag, true).1),
{
    hide(kaccess);
    lemma_khwd_access(s, tag, true);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_khwd_expose(s: KState, tag: u8, trk: bool)
    ensures
        khwd(s, kexpose(s, tag, trk).1),
{
    hide(kexpose);
    hide(kslot_of);
    hide(kpb_eq);
    hide(kpbd);
    hide(khwd);
    let s2 = kexpose(s, tag, trk).1;
    if 0x40u8 <= tag && tag < 0x80u8 {
        lemma_kexpose_own_slots(s, tag, trk);
        let b = tag & 63u8;
        lemma_kpb_exposed(s.w, s.w.exposed || (s.w.chosen && s.w.anc == b));
        lemma_kpb_exposed(s.t, s.t.exposed || (s.t.chosen && s.t.anc == b));
        lemma_kpb_exposed(s.e1, s.e1.exposed || (s.e1.chosen && s.e1.anc == b));
        lemma_kpb_exposed(s.e2, s.e2.exposed || (s.e2.chosen && s.e2.anc == b));
        lemma_kpb_exposed(s.e3, s.e3.exposed || (s.e3.chosen && s.e3.anc == b));
        lemma_kpb_exposed(s.e4, s.e4.exposed || (s.e4.chosen && s.e4.anc == b));
    } else {
        lemma_kexpose_other_slots(s, tag, trk);
        lemma_kpb_exposed(s.w, s.w.exposed);
        lemma_kpb_exposed(s.t, s.t.exposed);
        lemma_kpb_exposed(s.e1, s.e1.exposed);
        lemma_kpb_exposed(s.e2, s.e2.exposed);
        lemma_kpb_exposed(s.e3, s.e3.exposed);
        lemma_kpb_exposed(s.e4, s.e4.exposed);
        assert(s2.w == s.w && s2.t == s.t && s2.e1 == s.e1);
        assert(s2.e2 == s.e2 && s2.e3 == s.e3 && s2.e4 == s.e4);
    }
    lemma_kpbd_of6(s, s2);
    lemma_khwd_of_pbd(s, s2);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_khwd_nb(s: KState, parent: u8, in_object: bool, covers: bool, in_cell: bool,
    freeze: bool, is_shared: bool, is_protected: bool, is_strong: bool, choice: u8, may_wild: bool)
    ensures
        khwd(s, knb_state(s, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
            is_strong, choice, may_wild)),
{
    hide(khw);
    hide(knb_plan);
    hide(knb_state);
    let s2 = knb_state(s, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
        is_strong, choice, may_wild);
    let p = knb_plan(s, parent, in_object, covers, in_cell, freeze, is_shared, is_protected, choice,
        may_wild);
    assert forall|j: int| 0 <= j < 6 implies #[trigger] khwj(s, s2, j) by {
        let x = kslot(s, j);
        lemma_knb_pick_free(s, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
            choice, may_wild, j);
        lemma_knb_slot_j(s, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
            is_strong, choice, may_wild, j);
        lemma_khw_fill(x, kpick(p, j), p.anc, p.tree, covers && !p.is_cell, p.interior, is_shared
            && !p.is_cell, is_protected && !p.is_cell, is_strong, s.any_write);
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_khwd_end(s: KState, tag: u8)
    ensures
        khwd(s, kend(s, tag).1),
{
    hide(kapply);
    hide(kend_plan);
    hide(kend_acc);
    hide(kskip_slot);
    hide(kunprotect);
    hide(khw);
    hide(khwd);
    hide(kpbd);
    if s.lost {
        lemma_kpbd_refl(s);
        return;
    }
    lemma_kend_parts(s, tag);
    let p = kend_plan(s, tag);
    let s1 = kend_skip(s, tag);
    reveal(kpbd);
    assert forall|j: int| 0 <= j < 6 implies #[trigger] kpbj(s, s1, j) by {
        lemma_kend_skip_j(s, tag, j);
        reveal(kskip_slot);
    }
    let a = kend_acc(s, s1, tag);
    let r = kapply(s1, a.local, a.foreign, a.go && a.is_write);
    lemma_khwd_apply(s1, a.local, a.foreign, a.go && a.is_write);
    let s3 = kunprotect(r.1, p.ends);
    assert(kend(s, tag).1 == s3);
    reveal(khwd);
    assert forall|j: int| 0 <= j < 6 implies #[trigger] khwj(s, s3, j) by {
        assert(kpbj(s, s1, j));
        assert(khwj(s1, r.1, j));
        lemma_khw_pb_before(kslot(s, j), kslot(s1, j), kslot(r.1, j));
        lemma_kunprotect_j(r.1, p.ends, j);
        lemma_khw_unprotect(kslot(s, j), kslot(r.1, j), p.ends & kbit(j) != 0u8);
    }
}

/// The state of `xnew` is its argument.
pub proof fn lemma_xnew_state(ch: u8, d: XDrv, p: TPtr, g: Retag, s: KState)
    ensures
        xnew(ch, d, p, g, s).s == s,
{
}

/// The state after a retag of the code.
pub proof fn lemma_xstep_retag_state(ch: spec_fn(nat) -> u8, d: XDrv, p: TPtr, g: Retag,
    code: u8, d2: XDrv)
    requires
        xstep(ch, d, TEv::Retag(p, g), code, d2),
    ensures
        ({
            let tag = xtag(d, p);
            let n = d.tags.len() as nat;
            let s1 = if g.covers && !new_is_cell(g) {
                kaccess(d.s, tag, false, true).1
            } else {
                d.s
            };
            d2.s == knb_state(s1, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared,
                g.is_protected, g.is_strong, ch(n), true)
        }),
{
    hide(kaccess);
    hide(knb_state);
    hide(xnew);
    let tag = xtag(d, p);
    let n = d.tags.len() as nat;
    let rd = if g.covers && !new_is_cell(g) {
        kaccess(d.s, tag, false, true)
    } else {
        (WATCHED_OK, d.s)
    };
    lemma_xnew_state(ch(n), XDrv { s: rd.1, ..d }, p, g, knb_state(rd.1, tag, true, g.covers,
        g.in_cell, g.freeze, g.is_shared, g.is_protected, g.is_strong, ch(n), true));
}

/// One slot of a retag's fills after its read access.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_khw_retag_j(s: KState, s1: KState, tag: u8, g: Retag, chn: u8, j: int)
    requires
        0 <= j < 6,
        khwj(s, s1, j),
        kslot_same(kslot(s, j), kslot(s1, j)),
    ensures
        khwj(s, knb_state(s1, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared,
            g.is_protected, g.is_strong, chn, true), j),
{
    hide(knb_state);
    hide(knb_plan);
    let s2 = knb_state(s1, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        g.is_strong, chn, true);
    let pl = knb_plan(s1, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        chn, true);
    let y = kslot(s, j);
    let y1 = kslot(s1, j);
    let y2 = kslot(s2, j);
    lemma_khwd_nb(s1, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        g.is_strong, chn, true);
    assert(khwj(s1, s2, j));
    lemma_knb_pick_free(s1, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        chn, true, j);
    lemma_knb_slot_j(s1, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        g.is_strong, chn, true, j);
    if y1.chosen {
        lemma_slot_nofill(y1, pl.anc, pl.tree, g.covers && !pl.is_cell, pl.interior, g.is_shared
            && !pl.is_cell, g.is_protected && !pl.is_cell, g.is_strong, s1.any_write);
    }
    lemma_khw_compose_nb(y, y1, y2);
}

/// A retag of the code moves every slot as `khw` says.
pub proof fn lemma_khwd_retag(ch: spec_fn(nat) -> u8, d: XDrv, p: TPtr, g: Retag, code: u8,
    d2: XDrv)
    requires
        xstep(ch, d, TEv::Retag(p, g), code, d2),
    ensures
        khwd(d.s, d2.s),
{
    hide(kaccess);
    hide(knb_state);
    hide(knb_plan);
    hide(khwd);
    hide(khw);
    hide(kpb_eq);
    hide(kpbd);
    hide(kshape);
    hide(xstep);
    hide(xnew);
    lemma_xstep_retag_state(ch, d, p, g, code, d2);
    let tag = xtag(d, p);
    let n = d.tags.len() as nat;
    let s1 = if g.covers && !new_is_cell(g) {
        kaccess(d.s, tag, false, true).1
    } else {
        d.s
    };
    if g.covers && !new_is_cell(g) {
        lemma_khwd_access(d.s, tag, false);
        lemma_kaccess_kshape(d.s, tag, false, true);
    } else {
        lemma_kpbd_refl(d.s);
        lemma_kshape_refl(d.s);
    }
    reveal(khwd);
    assert forall|j: int| 0 <= j < 6 implies #[trigger] khwj(d.s, d2.s, j) by {
        assert(khwj(d.s, s1, j));
        lemma_kshape_slot(d.s, s1, j);
        lemma_khw_retag_j(d.s, s1, tag, g, ch(n), j);
    }
}

/// One event of the code moves every slot as `khw` says.
pub proof fn lemma_khwd_xstep(ch: spec_fn(nat) -> u8, d: XDrv, ev: TEv, code: u8, d2: XDrv)
    requires
        xstep(ch, d, ev, code, d2),
    ensures
        khwd(d.s, d2.s),
{
    hide(kaccess);
    hide(kend);
    hide(kexpose);
    hide(knb_state);
    hide(kdealloc);
    hide(khwd);
    match ev {
        TEv::Access(p, wr) => lemma_khwd_access(d.s, xtag(d, p), wr),
        TEv::Dealloc(p) => lemma_khwd_dealloc(d.s, xtag(d, p)),
        TEv::Expose(p) => lemma_khwd_expose(d.s, xtag(d, p), true),
        TEv::EndProt(t) => {
            if t < d.tags.len() {
                lemma_khwd_end(d.s, d.tags[t as int]);
            } else {
                lemma_kpbd_refl(d.s);
            }
        },
        TEv::Retag(p, g) => lemma_khwd_retag(ch, d, p, g, code, d2),
    }
}

/// Slot `j` of two states of the same shape.
pub proof fn lemma_kshape_slot(s: KState, s2: KState, j: int)
    requires
        kshape(s, s2),
        0 <= j < 6,
    ensures
        kslot_same(kslot(s, j), kslot(s2, j)),
{
}

/// A read access then a retag's fills: the access moves a slot as `khw` says, and the fills
/// change only slots that the access left free.
pub proof fn lemma_khw_compose_nb(y: WatchedSlot, y1: WatchedSlot, y2: WatchedSlot)
    requires
        khw(y, y1),
        khw(y1, y2),
        y1.chosen ==> kpb_eq(y1, y2),
        !y.chosen ==> !y1.chosen,
    ensures
        khw(y, y2),
{
}

/// The check's slot after an event: if it is filled, the unrolled run's slot after the event
/// (which has the encoding's invariants) stands for it (`ksim`), and the event moved it as
/// `khw` says from a slot that was free or had the head's consistency, it has the head's
/// consistency.
pub proof fn lemma_khc_next(y: WatchedSlot, y2: WatchedSlot, x2: WatchedSlot)
    requires
        y2.chosen,
        y.chosen ==> khc(y),
        khw(y, y2),
        kraw2(y2),
        x2.chosen,
        slot_ok(x2),
        ksim(x2, y2),
    ensures
        khc(y2),
{
    if y2.valid {
        assert(x2.valid);
        assert(y2.conflicted == x2.conflicted && y2.frozen == x2.frozen);
        if !x2.frozen || x2.interior {
            assert(y2.active == x2.active);
        }
    } else {
        assert(y.chosen);
        assert(!x2.valid);
        assert(slot_perm(x2) == Perm::Disabled);
        assert(!(x2.protected && x2.initialized));
    }
}

/// The check's state keeps `kall_raw2` and the head's consistency of its filled slots.
pub open spec fn ckhc(d: XDrv) -> bool {
    &&& kall_raw2(d.s)
    &&& forall|j: int| 0 <= j < 6 && #[trigger] kslot(d.s, j).chosen ==> khc(kslot(d.s, j))
}

/// A step of the check moves its slots as `khw` and `kfwd` say.
pub proof fn lemma_cstep_moves(chk: spec_fn(nat) -> u8, d: XDrv, ev: TEv, rs: bool, code: u8,
    d2: XDrv)
    requires
        cstep(chk, d, ev, rs, code, d2),
        kall_raw2(d.s),
    ensures
        khwd(d.s, d2.s),
        kall_raw2(d2.s),
{
    hide(xstep);
    hide(xnext);
    hide(khwd);
    hide(kfwd);
    let dr = if rs {
        creset(d, ev)
    } else {
        d
    };
    assert(dr.s == d.s);
    lemma_xnext_step(chk, dr, ev);
    let n = xnext(chk, dr, ev);
    lemma_khwd_xstep(chk, dr, ev, n.0, n.1);
    lemma_kfwd_xstep(chk, dr, ev, n.0, n.1);
    lemma_kfwd_raw(dr.s, n.1.s, xends(dr, ev));
    assert(d2.s == n.1.s);
}

/// One step of the check, related to the unrolled run's (`crel` after it, and the unrolled
/// run's state after it has the encoding's invariants), keeps `ckhc`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_ckhc_step(chk: spec_fn(nat) -> u8, a2: AbsState, dc2: XDrv, d: XDrv, ev: TEv,
    rs: bool, code: u8, d2: XDrv)
    requires
        ckhc(d),
        cstep(chk, d, ev, rs, code, d2),
        crel(a2, dc2, d2),
        kall_raw_ok(dc2.s),
    ensures
        ckhc(d2),
{
    hide(khwd);
    hide(khw);
    hide(khc);
    hide(cstep);
    hide(crel_v);
    hide(ksim);
    hide(kraw_ok);
    lemma_cstep_moves(chk, d, ev, rs, code, d2);
    assert forall|j: int| 0 <= j < 6 && #[trigger] kslot(d2.s, j).chosen implies khc(kslot(d2.s,
        j)) by {
        let y = kslot(d.s, j);
        let y2 = kslot(d2.s, j);
        let x2 = kslot(dc2.s, j);
        reveal(khwd);
        assert(khwj(d.s, d2.s, j));
        assert(kraw2(y2));
        if j < 2 {
            assert(crel_slot(dc2, d2, j));
            reveal(crel_v);
            assert(x2.chosen && ksim(x2, y2));
            reveal(kraw_ok);
            assert(slot_ok(x2));
            lemma_khc_next(y, y2, x2);
        } else {
            assert(!kslot(d2.s, j).chosen);
        }
    }
}

/// The check's contract run of a segment keeps `ckhc` while it reports `OK`.
pub proof fn lemma_ckhc_seg(ch: spec_fn(nat) -> u8, chk: spec_fn(nat) -> u8, evs: Seq<TEv>,
    tr: Seq<XDrv>, codes: Seq<u8>, l: nat, rs: Seq<bool>, d0: XDrv, ctr: Seq<XDrv>,
    ccodes: Seq<u8>, k: nat)
    requires
        xtrace(ch, evs, tr, codes),
        no_int(evs),
        a5_frames(evs),
        l <= k <= l + rs.len(),
        tree_ok(evs.take(k as int)),
        forall|q: int| 0 <= q < l ==> #[trigger] codes[q] == WATCHED_OK,
        ctrace_at(chk, evs, l as int, rs, d0, ctr, ccodes),
        crel(tree_run(evs.take(l as int))->Ok_0, tr[l as int], d0),
        forall|q: int| 0 <= q < k - l ==> #[trigger] ccodes[q] == WATCHED_OK,
        cagree(ch, chk, evs, tr, l as int, k as int),
        ckhc(d0),
    ensures
        ckhc(ctr[k - l]),
    decreases k - l,
{
    hide(crel);
    hide(ckhc);
    hide(cstep);
    if k > l {
        let m = (k - 1) as nat;
        lemma_tree_take_ok(evs, m as int, k as int);
        assert(cagree(ch, chk, evs, tr, l as int, m as int));
        lemma_ckhc_seg(ch, chk, evs, tr, codes, l, rs, d0, ctr, ccodes, m);
        lemma_cseg(ch, chk, evs, tr, codes, l, rs, d0, ctr, ccodes, k);
        assert forall|q: int| 0 <= q < k implies #[trigger] codes[q] == WATCHED_OK by {
            if q >= l {
                assert(l <= q < k);
            }
        }
        lemma_kraw_ok_run(ch, evs, tr, codes, k);
        let q = m - l;
        assert(cstep(chk, ctr[q], evs[l + q], rs[q], ccodes[q], ctr[q + 1]));
        assert(q + 1 == k - l);
        lemma_ckhc_step(chk, tree_run(evs.take(k as int))->Ok_0, tr[k as int], ctr[q], evs[l + q],
            rs[q], ccodes[q], ctr[q + 1]);
    }
}

// =============================================================================================
// The head of a loop whose snapshot is a state of the check, along runs
// =============================================================================================

/// A tree step keeps every tag's ancestors.
pub proof fn lemma_step_canc(a: AbsState, ev: TEv)
    requires
        ti(a),
        tree_step(a, ev) is Ok,
    ensures
        canc_kept(a, tree_step(a, ev)->Ok_0),
{
    hide(tree_access);
    match ev {
        TEv::Retag(p, g) => {
            let b = if g.covers && !new_is_cell(g) {
                tree_access(a, p, false)->Ok_0
            } else {
                a
            };
            lemma_cread_tree(a, b, p, g);
            match p {
                TPtr::Tag(q) => {
                    if q < b.count {
                        lemma_add_node_ti_shape(b, Some(q), g);
                    }
                },
                TPtr::Int => {
                    if !new_is_cell(g) {
                        lemma_add_node_ti_shape(b, None, g);
                    }
                },
                TPtr::Unknown => {},
            }
        },
        _ => lemma_step_anc(a, ev),
    }
}

/// Along an accepted run, every tag keeps its ancestors.
pub proof fn lemma_canc_run(evs: Seq<TEv>, b: int, l: int)
    requires
        0 <= b <= l <= evs.len(),
        tree_ok(evs.take(l)),
    ensures
        canc_kept(tree_run(evs.take(b))->Ok_0, tree_run(evs.take(l))->Ok_0),
    decreases l - b,
{
    if l > b {
        let cur = evs.take(l);
        assert(cur.drop_last() =~= evs.take(l - 1));
        assert(cur.last() == evs[l - 1]);
        lemma_tree_prefix(cur);
        lemma_canc_run(evs, b, l - 1);
        lemma_ti_run(evs.take(l - 1));
        lemma_step_canc(tree_run(evs.take(l - 1))->Ok_0, evs[l - 1]);
    }
}

/// The contract run's start at the head `dh` (the unrolled run's state there) of a loop whose
/// snapshot `de` is a state of the check: the head state from `de.s` with `dh.s`'s choices; the
/// check's codes for the tags older than the loop (`nb` tags at its entry), the others unknown.
pub open spec fn chead_g(de: XDrv, dh: XDrv, nb: nat, common: u8, writers: u8, may: u8, inits: u8) -> XDrv {
    XDrv {
        s: khv(de.s, dh.s, common, writers, may, inits),
        tags: Seq::new(
            dh.tags.len(),
            |q: int|
                if q < nb {
                    de.tags[q]
                } else {
                    WATCHED_UNKNOWN_TAG
                },
        ),
        hold: dh.hold,
        roots: dh.roots,
    }
}

/// No slot dead at the entry `b` (filled in the unrolled run, free in the check's snapshot `de`)
/// is protected and initialized at the head `l`.
pub open spec fn cnorevive(tr: Seq<XDrv>, de: XDrv, b: nat, l: nat) -> bool {
    forall|j: int|
        0 <= j < 2 && #[trigger] kslot(tr[b as int].s, j).chosen && !kslot(de.s, j).chosen ==> !kslot(
            tr[l as int].s, j).protected || !kslot(tr[l as int].s, j).initialized
}

/// What the unrolled run gives at the head: the slots filled at the entry moved forward, and the
/// encoding's invariants at both.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_chead_rel_run(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, b: nat, l: nat)
    requires
        xtrace(ch, evs, tr, codes),
        no_int(evs),
        a5_frames(evs),
        b <= l <= evs.len(),
        tree_ok(evs.take(l as int)),
        forall|q: int| 0 <= q < l ==> #[trigger] codes[q] == WATCHED_OK,
        cl2(evs, b, l),
    ensures
        kall_raw_ok(tr[b as int].s),
        kall_raw_ok(tr[l as int].s),
        forall|j: int|
            0 <= j < 6 && #[trigger] kslot(tr[b as int].s, j).chosen ==> kmono2(kslot(
                tr[b as int].s, j), kslot(tr[l as int].s, j)),
{
    hide(kraw_ok);
    hide(kmono2);
    lemma_tree_take_ok(evs, b as int, l as int);
    lemma_kraw_ok_run(ch, evs, tr, codes, b);
    lemma_kraw_ok_run(ch, evs, tr, codes, l);
    let e = tr[b as int].s;
    assert forall|j: int| 0 <= j < 6 && #[trigger] kslot(e, j).chosen implies kmono2(kslot(e, j),
        kslot(tr[l as int].s, j)) by {
        assert forall|m: int| b <= m < l implies #[trigger] xends(tr[m], evs[m]) & kbit(j) == 0u8
            by {
            lemma_tree_take_ok(evs, m, l as int);
            lemma_xends_late(ch, evs, tr, codes, b, m as nat, j);
        }
        lemma_kfw_run(ch, evs, tr, codes, b, l, j);
    }
}

/// Without exposure slots, `crel` leaves the exposure slots free.
pub proof fn lemma_crel_efree(a: AbsState, dc: XDrv, dk: XDrv, j: int)
    requires
        crel(a, dc, dk),
        2 <= j < 6,
    ensures
        !kslot(dc.s, j).chosen && !kslot(dk.s, j).chosen,
{
    hide(crel_slot);
}

/// `kall_raw_ok` slot by slot.
pub proof fn lemma_kraw_ok_j(s: KState, j: int)
    requires
        kall_raw_ok(s),
        0 <= j < 6,
    ensures
        kraw_ok(kslot(s, j)),
{
}

/// The head of a loop whose snapshot `de` is a state of the check related to the unrolled run at
/// the entry `b`: at a head `l` where the latch check of the unrolled run's state against `de`
/// passes, with L2 and L4, and where no slot dead at the entry came back (`cnorevive`), the
/// head state passes the head's check, is related to the unrolled run at `l`, and keeps `ckhc`.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_chead_rel(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    b: nat, l: nat, de: XDrv, common: u8, writers: u8, may: u8, inits: u8)
    requires
        xtrace(ch, evs, tr, codes),
        no_int(evs),
        a5_frames(evs),
        b <= l <= evs.len(),
        tree_ok(evs.take(l as int)),
        forall|q: int| 0 <= q < l ==> #[trigger] codes[q] == WATCHED_OK,
        tr[0].s.expose_slots == 0,
        cl2(evs, b, l),
        cl4(evs, b, l),
        crel(tree_run(evs.take(b as int))->Ok_0, tr[b as int], de),
        ckhc(de),
        klatch(tr[l as int].s, de.s, common, writers, may, inits),
        cnorevive(tr, de, b, l),
    ensures
        ({
            let dk = chead_g(de, tr[l as int], tr[b as int].tags.len() as nat, common, writers,
                may, inits);
            &&& khead_result(de.s, dk.s)
            &&& crel(tree_run(evs.take(l as int))->Ok_0, tr[l as int], dk)
            &&& ckhc(dk)
        }),
{
    hide(khv);
    hide(ksim);
    hide(crel_v);
    hide(cctx);
    hide(khead_result);
    hide(klatch);
    hide(kmono2);
    hide(kraw_ok);
    hide(khc);
    hide(khrel_j);
    let nb = tr[b as int].tags.len() as nat;
    let dc = tr[l as int];
    let dk = chead_g(de, dc, nb, common, writers, may, inits);
    let e = tr[b as int].s;
    let x = dc.s;
    let hs = dk.s;
    let ab = tree_run(evs.take(b as int))->Ok_0;
    let a = tree_run(evs.take(l as int))->Ok_0;
    lemma_tree_take_ok(evs, b as int, l as int);
    lemma_chead_rel_run(ch, evs, tr, codes, b, l);
    lemma_ck0_run(ch, evs, tr, codes, b);
    lemma_ck0_run(ch, evs, tr, codes, l);
    lemma_cctx_run(ch, evs, tr, codes, l);
    lemma_cctx_get(a, dc);
    lemma_cctx_run(ch, evs, tr, codes, b);
    lemma_cctx_get(ab, tr[b as int]);
    lemma_canc_run(evs, b as int, l as int);
    lemma_crel_get(ab, tr[b as int], de, 0);
    assert(crel_slot(tr[b as int], de, 0) && crel_slot(tr[b as int], de, 1));
    // The head (theorem 24).
    assert forall|j: int| 0 <= j < 6 implies #[trigger] khrel_j(e, de.s, x, j) by {
        reveal(khrel_j);
        let yj = kslot(de.s, j);
        assert(kraw2(yj));
        if yj.chosen {
            if j < 2 {
                reveal(crel_v);
                assert(crel_slot(tr[b as int], de, j));
            } else {
                lemma_crel_efree(ab, tr[b as int], de, j);
            }
            lemma_kraw_ok_j(e, j);
            lemma_kraw_ok_j(x, j);
        }
    }
    theorem_khead_cover_rel(e, de.s, x, common, writers, may, inits);
    lemma_khv_flags(de.s, x, common, writers, may, inits);
    // The tags.
    assert(dk.tags.len() == dc.tags.len());
    assert forall|q: int| 0 <= q < dk.tags.len() implies #[trigger] dk.tags[q] == dc.tags[q]
        || dk.tags[q] == WATCHED_UNKNOWN_TAG by {
        if q < nb {
            lemma_xtags_run(ch, evs, tr, codes, b, l, q as nat);
            assert(de.tags[q] == tr[b as int].tags[q] || de.tags[q] == WATCHED_UNKNOWN_TAG);
        }
    }
    assert forall|q: nat, u: nat|
        q < a.count && clive(dk, q) && #[trigger] a.nodes[q].ancestors.contains(u) implies clive(
        dk, u) by {
        assert(q < nb);
        assert(clive(de, q));
        assert(q < ab.count);
        assert(a.nodes[q].ancestors == ab.nodes[q].ancestors);
        assert(ab.nodes[q].ancestors.contains(u));
        assert(clive(de, u));
    }
    // The slots.
    assert forall|j: int| 0 <= j < 2 implies #[trigger] crel_slot(dc, dk, j) by {
        lemma_chead_hold(ch, evs, tr, codes, b, l, j);
        lemma_xhold_run(ch, evs, tr, codes, b, l, j);
        let ej = kslot(e, j);
        let xj = kslot(x, j);
        let yj = kslot(hs, j);
        let dj = kslot(de.s, j);
        let h = dc.hold[j];
        let live = clive(dk, h);
        assert(crel_slot(tr[b as int], de, j));
        reveal(crel_v);
        if dj.chosen {
            assert(ej.chosen && clive(de, tr[b as int].hold[j]));
            assert(h == tr[b as int].hold[j]);
            assert(live);
            assert(ksim(xj, yj));
            reveal(ksim);
            assert(yj.chosen);
            assert(dk.hold[j] == h);
        } else {
            assert(yj == dj);
            assert(!yj.chosen);
            if xj.chosen {
                if ej.chosen {
                    assert(!clive(de, tr[b as int].hold[j]));
                    assert(!live);
                } else {
                    assert(nb <= h);
                    assert(!live);
                }
            }
        }
    }
    assert forall|j: int| 2 <= j < 6 implies !(#[trigger] kslot(x, j)).chosen && !kslot(hs,
        j).chosen by {
        assert(!kslot(de.s, j).chosen);
        assert(kslot(hs, j) == kslot(de.s, j));
    }
    assert(crel_slot(dc, dk, 0) && crel_slot(dc, dk, 1));
    assert(crel(a, dc, dk));
    // The head's consistency of the head state.
    assert forall|j: int| 0 <= j < 6 && #[trigger] kslot(hs, j).chosen implies khc(kslot(hs, j))
        by {
        if !kslot(de.s, j).chosen {
            assert(kslot(hs, j) == kslot(de.s, j));
        }
    }
    assert(kall_raw2(hs)) by {
        assert forall|j: int| 0 <= j < 6 implies kraw2(#[trigger] kslot(hs, j)) by {
            reveal(khc);
            if kslot(de.s, j).chosen {
                lemma_khv_j(de.s, x, common, writers, may, inits, j);
                assert(kslot(hs, j).chosen);
            } else {
                assert(kslot(hs, j) == kslot(de.s, j));
            }
        }
        assert(kraw2(kslot(hs, 0)) && kraw2(kslot(hs, 1)) && kraw2(kslot(hs, 2)));
        assert(kraw2(kslot(hs, 3)) && kraw2(kslot(hs, 4)) && kraw2(kslot(hs, 5)));
    }
}

// =============================================================================================
// A slot dead at the entry that comes back
// =============================================================================================

/// The event `ev` reaches tag `t` locally through a pointer: an access, a deallocation, or a
/// retag that reads, through a tag that has `t` as an ancestor.
pub open spec fn finit_ev(a: AbsState, ev: TEv, t: nat) -> bool {
    match ev {
        TEv::Access(TPtr::Tag(q), _) => q < a.count && a.nodes[q].ancestors.contains(t),
        TEv::Dealloc(TPtr::Tag(q)) => q < a.count && a.nodes[q].ancestors.contains(t),
        TEv::Retag(TPtr::Tag(q), g) => g.covers && !new_is_cell(g) && q < a.count
            && a.nodes[q].ancestors.contains(t),
        _ => false,
    }
}

/// An access through a tag of the allocation's tree initializes `t` only if `t` is an ancestor
/// of the tag it goes through.
pub proof fn lemma_access_init(a: AbsState, e: nat, wr: bool, t: nat)
    requires
        ti(a),
        all_main(a),
        e < a.count,
        tree_access(a, TPtr::Tag(e), wr) is Ok,
        t < a.count,
        !a.nodes[t].initialized,
        tree_access(a, TPtr::Tag(e), wr)->Ok_0.nodes[t].initialized,
    ensures
        a.nodes[e].ancestors.contains(t),
{
    let x = eff(a, e);
    if a.nodes[e].cell {
        assert(cell_ok(a, e)) by {
            reveal(ti);
        }
    }
    assert(x < a.count);
    let l = local_set(a, x);
    let f = foreign_set(a, x);
    lemma_tapply(a, l, f, wr);
    assert(a.nodes[x].main);
    let b = tapply(a, l, f, wr)->Some_0;
    assert(b.nodes[t] == apply_step(a, l, f, t, wr)->Some_0);
    if !l.contains(t) {
        if f.contains(t) {
            assert(b.nodes[t].initialized == a.nodes[t].initialized);
        }
        assert(false);
    }
    assert(a.nodes[x].ancestors.contains(t));
    if a.nodes[e].cell {
        assert(cell_ok(a, e)) by {
            reveal(ti);
        }
        assert(a.nodes[e].ancestors.contains(x));
        assert(a.nodes[e].ancestors.contains(t)) by {
            reveal(ti);
        }
    }
}

/// The first initialization of a tag that is not a `Cell`, in a run without pointers created
/// from integers, is an event that reaches it locally through a pointer (`finit_ev`): a
/// protector end access needs the ended tag initialized, and a protected initialized tag's
/// ancestors are initialized (`ti`).
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_first_init(a: AbsState, ev: TEv, t: nat)
    requires
        ti(a),
        all_main(a),
        no_int_ev(ev),
        tree_step(a, ev) is Ok,
        t < a.count,
        !a.nodes[t].cell,
        !a.nodes[t].initialized,
        tree_step(a, ev)->Ok_0.nodes[t].initialized,
    ensures
        finit_ev(a, ev, t),
{
    hide(tree_access);
    match ev {
        TEv::Access(p, wr) => {
            match p {
                TPtr::Tag(e) => {
                    assert(e < a.count) by {
                        reveal(tree_access);
                    }
                    lemma_access_init(a, e, wr, t);
                },
                _ => {
                    reveal(tree_access);
                },
            }
        },
        TEv::Dealloc(p) => {
            match p {
                TPtr::Tag(e) => {
                    assert(tree_access(a, p, true) is Ok);
                    assert(e < a.count) by {
                        reveal(tree_access);
                    }
                    lemma_access_init(a, e, true, t);
                },
                _ => {
                    reveal(tree_access);
                },
            }
        },
        TEv::Retag(p, g) => {
            let rd = g.covers && !new_is_cell(g);
            let c = if rd {
                tree_access(a, p, false)->Ok_0
            } else {
                a
            };
            lemma_cread_tree(a, c, p, g);
            let b = tree_new_tag(c, p, g);
            assert(tree_step(a, ev)->Ok_0 == b);
            match p {
                TPtr::Tag(q) => {
                    if q < c.count {
                        lemma_add_node_ti_shape(c, Some(q), g);
                    }
                },
                TPtr::Int => {},
                TPtr::Unknown => {},
            }
            assert(b.nodes[t] == c.nodes[t]);
            if rd {
                match p {
                    TPtr::Tag(e) => {
                        assert(e < a.count) by {
                            reveal(tree_access);
                        }
                        lemma_access_init(a, e, false, t);
                    },
                    _ => {
                        reveal(tree_access);
                    },
                }
            }
        },
        TEv::EndProt(d) => {
            if d >= a.count {
                assert(tree_step(a, ev)->Ok_0 == a);
            } else if !end_cond(a.nodes[d]) {
                assert(tree_step(a, ev)->Ok_0 == set_node(a, d, unprotect(a.nodes[d])));
                assert(tree_step(a, ev)->Ok_0.nodes[t].initialized == a.nodes[t].initialized);
            }
            if d < a.count && end_cond(a.nodes[d]) {
                let l = local_set(a, d);
                let f = end_foreign(a, d);
                let k = a.nodes[d].perm == Perm::Active;
                lemma_tapply(a, l, f, k);
                assert(a.nodes[d].main);
                let b = tapply(a, l, f, k)->Some_0;
                assert(tree_step(a, ev)->Ok_0 == set_node(b, d, unprotect(b.nodes[d])));
                assert(b.nodes[t] == apply_step(a, l, f, t, k)->Some_0);
                if t == d {
                    assert(a.nodes[t].initialized);
                } else if l.contains(t) {
                    assert(a.nodes[d].ancestors.contains(t));
                    assert(anc_ok(of_node(a.nodes[d]), of_node(a.nodes[t]))) by {
                        reveal(ti);
                    }
                    assert(a.nodes[t].initialized);
                } else if f.contains(t) {
                    assert(b.nodes[t].initialized == a.nodes[t].initialized);
                }
            }
        },
        TEv::Expose(p) => {
            match p {
                TPtr::Tag(e) => {
                    if e < a.count {
                        assert(tree_step(a, ev)->Ok_0 == set_node(a, e, Node {
                            exposed: true,
                            ..a.nodes[e]
                        }));
                    }
                },
                _ => {},
            }
            assert(tree_step(a, ev)->Ok_0.nodes[t].initialized == a.nodes[t].initialized);
        },
    }
}

/// An access through the unknown tag does not report `OK`.
pub proof fn lemma_kaccess_unknown_code(s: KState, wr: bool)
    ensures
        kaccess(s, WATCHED_UNKNOWN_TAG, wr, true).0 != WATCHED_OK,
{
    hide(kwild);
    hide(kapply);
    hide(kwrote);
}

/// An event that reaches memory through a pointer whose tag the check does not know reports.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_cstep_unknown(chk: spec_fn(nat) -> u8, d: XDrv, ev: TEv, rs: bool, code: u8,
    d2: XDrv, q: nat)
    requires
        cstep(chk, d, ev, rs, code, d2),
        q < d.tags.len(),
        d.tags[q as int] == WATCHED_UNKNOWN_TAG,
        ev == TEv::Access(TPtr::Tag(q), ev->Access_1) || ev == TEv::Dealloc(TPtr::Tag(q)) || (
        ev is Retag && ev->Retag_0 == TPtr::Tag(q) && ev->Retag_1.covers && !new_is_cell(
            ev->Retag_1)),
    ensures
        code != WATCHED_OK,
{
    hide(kaccess);
    hide(kdealloc);
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(xnew);
    hide(kexpose);
    hide(kend);
    let dr = if rs {
        creset(d, ev)
    } else {
        d
    };
    assert(xtag(dr, TPtr::Tag(q)) == WATCHED_UNKNOWN_TAG);
    assert(code == xnext(chk, dr, ev).0);
    match ev {
        TEv::Access(p, wr) => {
            lemma_kaccess_unknown_code(dr.s, wr);
        },
        TEv::Dealloc(p) => {
            lemma_kaccess_unknown_code(dr.s, true);
            reveal(kdealloc);
        },
        TEv::Retag(p, g) => {
            lemma_kaccess_unknown_code(dr.s, false);
        },
        _ => {},
    }
}

/// The tree's steps keep every tag's place: ancestors, tree, alias and `Cell` flag.
pub open spec fn cshape_kept(a: AbsState, a2: AbsState) -> bool {
    &&& a.count <= a2.count
    &&& forall|y: nat| y < a.count ==> #[trigger] same_shape(a2.nodes[y], a.nodes[y])
}

pub proof fn lemma_step_shape(a: AbsState, ev: TEv)
    requires
        ti(a),
        tree_step(a, ev) is Ok,
    ensures
        cshape_kept(a, tree_step(a, ev)->Ok_0),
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
                        assert(b == set_node(a, e, Node { exposed: true, ..a.nodes[e] }));
                    }
                },
                _ => {},
            }
        },
        TEv::Retag(p, g) => {
            let rd = g.covers && !new_is_cell(g);
            let c = if rd {
                tree_access(a, p, false)->Ok_0
            } else {
                a
            };
            if rd {
                lemma_access_tshape(a, p, false);
            }
            lemma_cread_tree(a, c, p, g);
            match p {
                TPtr::Tag(q) => {
                    if q < c.count {
                        lemma_add_node_ti_shape(c, Some(q), g);
                    }
                },
                TPtr::Int => {
                    if !new_is_cell(g) {
                        lemma_add_node_ti_shape(c, None, g);
                    }
                },
                TPtr::Unknown => {},
            }
        },
    }
}

/// Along an accepted run, every tag keeps its place.
pub proof fn lemma_shape_run(evs: Seq<TEv>, b: int, l: int)
    requires
        0 <= b <= l <= evs.len(),
        tree_ok(evs.take(l)),
    ensures
        cshape_kept(tree_run(evs.take(b))->Ok_0, tree_run(evs.take(l))->Ok_0),
    decreases l - b,
{
    if l > b {
        let cur = evs.take(l);
        assert(cur.drop_last() =~= evs.take(l - 1));
        assert(cur.last() == evs[l - 1]);
        lemma_tree_prefix(cur);
        lemma_shape_run(evs, b, l - 1);
        lemma_ti_run(evs.take(l - 1));
        lemma_step_shape(tree_run(evs.take(l - 1))->Ok_0, evs[l - 1]);
        let ab = tree_run(evs.take(b))->Ok_0;
        let am = tree_run(evs.take(l - 1))->Ok_0;
        let al = tree_run(evs.take(l))->Ok_0;
        assert forall|y: nat| y < ab.count implies #[trigger] same_shape(al.nodes[y], ab.nodes[y])
            by {
            assert(same_shape(am.nodes[y], ab.nodes[y]));
            assert(same_shape(al.nodes[y], am.nodes[y]));
        }
    }
}

/// The event at which tag `t`, not initialized at `l` and initialized at `k`, is first
/// initialized.
pub proof fn lemma_first_init_at(evs: Seq<TEv>, l: int, k: int, t: nat) -> (p: int)
    requires
        0 <= l <= k <= evs.len(),
        tree_ok(evs.take(k)),
        t < tree_run(evs.take(l))->Ok_0.count,
        !tree_run(evs.take(l))->Ok_0.nodes[t].initialized,
        tree_run(evs.take(k))->Ok_0.nodes[t].initialized,
    ensures
        l <= p < k,
        tree_ok(evs.take(p + 1)),
        t < tree_run(evs.take(p))->Ok_0.count,
        !tree_run(evs.take(p))->Ok_0.nodes[t].initialized,
        tree_run(evs.take(p + 1))->Ok_0.nodes[t].initialized,
    decreases k - l,
{
    if l == k {
        assert(false);
    }
    let u = k - 1;
    lemma_tree_take_ok(evs, u, k);
    lemma_count_grows(evs, l, u);
    if tree_run(evs.take(u))->Ok_0.nodes[t].initialized {
        lemma_first_init_at(evs, l, u, t)
    } else {
        u
    }
}

/// A slot dead at the entry that comes back: a contract run that does not know tag `t` (not a
/// `Cell`), from a state related to the unrolled run at `l`, where `t` is not initialized, over
/// events to `k`, where it is, reports before `k`: the first event that initializes `t` reaches
/// it through a pointer whose tag the contract run does not know either.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_crevive_seg(ch: spec_fn(nat) -> u8, chk: spec_fn(nat) -> u8, evs: Seq<TEv>,
    tr: Seq<XDrv>, codes: Seq<u8>, l: nat, rs: Seq<bool>, d0: XDrv, ctr: Seq<XDrv>,
    ccodes: Seq<u8>, k: nat, t: nat)
    requires
        xtrace(ch, evs, tr, codes),
        no_int(evs),
        l <= k <= l + rs.len(),
        tree_ok(evs.take(k as int)),
        ctrace_at(chk, evs, l as int, rs, d0, ctr, ccodes),
        crel(tree_run(evs.take(l as int))->Ok_0, tr[l as int], d0),
        cagree(ch, chk, evs, tr, l as int, k as int),
        t < d0.tags.len(),
        d0.tags[t as int] == WATCHED_UNKNOWN_TAG,
        t < tree_run(evs.take(l as int))->Ok_0.count,
        !tree_run(evs.take(l as int))->Ok_0.nodes[t].cell,
        !tree_run(evs.take(l as int))->Ok_0.nodes[t].initialized,
        tree_run(evs.take(k as int))->Ok_0.nodes[t].initialized,
    ensures
        exists|q: int| 0 <= q < k - l && #[trigger] ccodes[q] != WATCHED_OK,
{
    hide(crel);
    hide(cctx);
    hide(cstep);
    hide(xstep);
    hide(cagree);
    let p = lemma_first_init_at(evs, l as int, k as int, t);
    if forall|q: int| 0 <= q < p - l ==> #[trigger] ccodes[q] == WATCHED_OK {
        lemma_tree_take_ok(evs, p, k as int);
        assert(cagree(ch, chk, evs, tr, l as int, p)) by {
            reveal(cagree);
        }
        lemma_cseg(ch, chk, evs, tr, codes, l, rs, d0, ctr, ccodes, p as nat);
        let ap = tree_run(evs.take(p))->Ok_0;
        let dk = ctr[p - l];
        lemma_cctx_run(ch, evs, tr, codes, p as nat);
        lemma_cctx_get(ap, tr[p]);
        lemma_shape_run(evs, l as int, p);
        assert(same_shape(ap.nodes[t], tree_run(evs.take(l as int))->Ok_0.nodes[t]));
        lemma_run_step(evs, p);
        assert(no_int_ev(evs[p]));
        lemma_first_init(ap, evs[p], t);
        assert(dk.tags[t as int] == WATCHED_UNKNOWN_TAG);
        assert(!clive(dk, t));
        let ev = evs[p];
        let q: nat = match ev {
            TEv::Access(TPtr::Tag(q), _) => q,
            TEv::Dealloc(TPtr::Tag(q)) => q,
            TEv::Retag(TPtr::Tag(q), _) => q,
            _ => 0,
        };
        assert(q < ap.count && ap.nodes[q].ancestors.contains(t));
        assert(!clive(dk, q)) by {
            reveal(crel);
        }
        assert(q < dk.tags.len() && dk.tags[q as int] == WATCHED_UNKNOWN_TAG) by {
            reveal(crel);
        }
        let i = p - l;
        assert(cstep(chk, ctr[i], evs[l + i], rs[i], ccodes[i], ctr[i + 1]));
        assert(l + i == p);
        lemma_cstep_unknown(chk, ctr[i], ev, rs[i], ccodes[i], ctr[i + 1], q);
        assert(ccodes[i] != WATCHED_OK);
    }
}

} // verus!
