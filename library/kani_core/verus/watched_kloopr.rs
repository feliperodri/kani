// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Theorem 21 along runs. In any run of the code, the slots filled when a
//! loop starts move only forward until the protector of their tag ends (`lemma_kfw_run`, the
//! code's steps alone), so at the end of an iteration whose latch check passes, theorem 21
//! (`theorem_khead_cover`) applies: the head state `khv` stands for the state where the
//! iteration ends (`theorem_kloop_cover`). With theorem 16 at that event, the head state's
//! slots filled at entry are their tags' nodes, as in the run.

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_impl::{
    WatchedSlot, check_fn, step_fn, fill_fn, cand_fn, unprotect_fn, slot_empty_fn, WATCHED_OK,
    WATCHED_EXPOSED_TAG, WATCHED_UNKNOWN_TAG, WATCHED_UNKNOWN, WATCHED_OTHER_TAG,
};
use crate::watched_compose::{slot_perm, slot_node, slot_ok};
use crate::watched_wild::*;
use crate::watched_kspec::*;
use crate::watched_kloop::*;
use crate::watched_kwild::*;
use crate::watched_kperm::*;
use crate::watched_kalarm::*;
use crate::watched_kcomplete::*;
use crate::watched_kinst::*;
use crate::watched_kcompose::{lemma_kend_parts, lemma_m6_bit6, kpick};

verus! {

// =============================================================================================
// The code moves slots forward
// =============================================================================================

/// What the code keeps of every slot: `active` only with `initialized`, and an empty slot is
/// empty.
pub open spec fn kraw2(x: WatchedSlot) -> bool {
    &&& x.active ==> x.initialized
    &&& !x.chosen ==> x == slot_empty_fn()
}

pub open spec fn kall_raw2(s: KState) -> bool {
    &&& kraw2(s.w) && kraw2(s.t) && kraw2(s.e1)
    &&& kraw2(s.e2) && kraw2(s.e3) && kraw2(s.e4)
}

/// The code moved slot `x` to `y` forward: it keeps `kraw2`, and a filled slot moves as
/// `kmono2` says, unless (`end`) its protector ends.
pub open spec fn kfw(x: WatchedSlot, y: WatchedSlot, end: bool) -> bool {
    &&& kraw2(x) ==> kraw2(y)
    &&& x.chosen ==> y.chosen
    &&& x.chosen && !end ==> kmono2(x, y)
}

/// A step of the code: every slot moves forward, except that the slots of `ends` may lose their
/// protectors; `lost` and `unknown_exposed` are only set.
pub open spec fn kfwj(s: KState, s2: KState, ends: u8, j: int) -> bool {
    kfw(kslot(s, j), kslot(s2, j), ends & kbit(j) != 0u8)
}

pub open spec fn kfwd(s: KState, s2: KState, ends: u8) -> bool {
    &&& forall|j: int| 0 <= j < 6 ==> #[trigger] kfwj(s, s2, ends, j)
    &&& s.lost ==> s2.lost
    &&& s.unknown_exposed ==> s2.unknown_exposed
}

pub proof fn lemma_kfw_step(x: WatchedSlot, l: bool, f: bool, wr: bool)
    requires
        !x.chosen ==> !l && !f,
    ensures
        kfw(x, step_fn(x, l, f, wr), false),
{
}

pub proof fn lemma_kfw_keep(x: WatchedSlot, keep: bool)
    requires
        !x.chosen ==> !keep,
    ensures
        kfw(x, kkeep_slot(x, keep), false),
{
}

pub proof fn lemma_kfw_wrote(x: WatchedSlot, w: bool)
    ensures
        kfw(x, kwrote_slot(x, w), false),
{
}

pub proof fn lemma_kfw_skip(x: WatchedSlot, skipped: bool, above: bool, wild: bool)
    ensures
        kfw(x, kskip_slot(x, skipped, above, wild), false),
{
}

pub proof fn lemma_kfw_unprotect(x: WatchedSlot, end: bool)
    requires
        end ==> x.chosen,
    ensures
        kfw(x, unprotect_fn(x, end), end),
{
}

pub proof fn lemma_kfw_fill(x: WatchedSlot, pick: bool, anc: u8, tree: u8, covers: bool,
    interior: bool, is_shared: bool, is_protected: bool, is_strong: bool, after_write: bool)
    requires
        pick ==> !x.chosen,
    ensures
        kfw(x, fill_fn(x, pick, anc, tree, covers, interior, is_shared, is_protected, is_strong,
            after_write), false),
{
    reveal(fill_fn);
}

pub proof fn lemma_kfw_trans(x: WatchedSlot, y: WatchedSlot, z: WatchedSlot, e1: bool, e2: bool)
    requires
        kfw(x, y, e1),
        kfw(y, z, e2),
    ensures
        kfw(x, z, e1 || e2),
{
    lemma_kmono2_refl_trans(x, y, z);
}

/// `kfwd` composes.
pub proof fn lemma_kfwd_trans(s1: KState, s2: KState, s3: KState, e1: u8, e2: u8)
    requires
        kfwd(s1, s2, e1),
        kfwd(s2, s3, e2),
    ensures
        kfwd(s1, s3, e1 | e2),
{
    assert forall|j: int| 0 <= j < 6 implies #[trigger] kfwj(s1, s3, e1 | e2, j) by {
        assert(kfwj(s1, s2, e1, j));
        assert(kfwj(s2, s3, e2, j));
        let b = kbit(j);
        assert(((e1 | e2) & b != 0u8) == (e1 & b != 0u8 || e2 & b != 0u8)) by (bit_vector);
        lemma_kfw_trans(kslot(s1, j), kslot(s2, j), kslot(s3, j), e1 & b != 0u8, e2 & b != 0u8);
    }
}

pub proof fn lemma_kfwd_refl(s: KState)
    ensures
        kfwd(s, s, 0u8),
{
    assert forall|j: int| 0 <= j < 6 implies #[trigger] kfwj(s, s, 0u8, j) by {
        lemma_kbit_nonzero(0u8, j);
        lemma_kmono2_refl_trans(kslot(s, j), kslot(s, j), kslot(s, j));
    }
}

// ---------------------------------------------------------------------------------------------
// The code's functions
// ---------------------------------------------------------------------------------------------

pub proof fn lemma_kfwd_apply(s: KState, l: u8, f: u8, wr: bool)
    ensures
        kfwd(s, kapply(s, l, f, wr).1, 0u8),
{
    hide(step_fn);
    hide(kfw);
    let r = kapply(s, l, f, wr);
    assert forall|j: int| 0 <= j < 6 implies #[trigger] kfwj(s, r.1, 0u8, j) by {
        lemma_kapply_j(s, l, f, wr, j);
        let x = kslot(s, j);
        let ok = r.0 == WATCHED_OK;
        let nc = s.cell & kbit(j) == 0u8;
        lemma_kfw_step(x, x.chosen && l & kbit(j) != 0u8 && nc && ok, x.chosen && f & kbit(j)
            != 0u8 && nc && ok, wr);
        lemma_kbit_nonzero(0u8, j);
        reveal(step_fn);
    }
}

pub proof fn lemma_kfwd_keep(s: KState, keep: u8)
    requires
        keep & !kchosen(s) == 0u8,
    ensures
        kfwd(s, kkeep(s, keep), 0u8),
{
    hide(kfw);
    hide(kkeep_slot);
    assert forall|j: int| 0 <= j < 6 implies #[trigger] kfwj(s, kkeep(s, keep), 0u8, j) by {
        lemma_kkeep_j(s, keep, j);
        let x = kslot(s, j);
        lemma_kmasks_j(s, j);
        let b = kbit(j);
        let c = kchosen(s);
        assert(keep & !c == 0u8 && keep & b != 0u8 ==> c & b != 0u8) by (bit_vector);
        lemma_kfw_keep(x, keep & b != 0u8);
        lemma_kbit_nonzero(0u8, j);
        reveal(kkeep_slot);
    }
}

pub proof fn lemma_kfwd_wrote(s: KState, w: bool)
    ensures
        kfwd(s, kwrote(s, w), 0u8),
{
    hide(kfw);
    hide(kwrote_slot);
    assert forall|j: int| 0 <= j < 6 implies #[trigger] kfwj(s, kwrote(s, w), 0u8, j) by {
        lemma_kwrote_j(s, w, j);
        lemma_kfw_wrote(kslot(s, j), w);
        lemma_kbit_nonzero(0u8, j);
        reveal(kwrote_slot);
    }
}


/// The slots `kkept` keeps are filled.
pub proof fn lemma_kkept_chosen(s: KState, s2: KState, wr: bool, local0: u8)
    requires
        kall_raw2(s),
        forall|j: int| 0 <= j < 6 && #[trigger] kslot(s, j).chosen ==> kslot(s2, j).chosen,
    ensures
        kkept(s, wr, local0) & !kchosen(s2) == 0u8,
{
    let k = kkept(s, wr, local0);
    let c = kchosen(s2);
    assert forall|j: int| 0 <= j < 6 implies (k & !c) & #[trigger] kbit(j) == 0u8 by {
        lemma_kkept_j(s, wr, local0, j);
        lemma_kmasks_j(s2, j);
        let b = kbit(j);
        assert(kraw2(kslot(s, j)));
        assert((k & b != 0u8 ==> c & b != 0u8) ==> (k & !c) & b == 0u8) by (bit_vector)
            requires
                b == 1u8 || b == 2u8 || b == 4u8 || b == 8u8 || b == 16u8 || b == 32u8,
        ;
    }
    let md = kmaybe_disabled(s);
    let ap = kact_prot(s);
    lemma_m6_bit6(s.w.maybe_disabled, s.t.maybe_disabled, s.e1.maybe_disabled,
        s.e2.maybe_disabled, s.e3.maybe_disabled, s.e4.maybe_disabled);
    assert(md < 64 ==> ((md & ap & local0) & !c) < 64) by (bit_vector);
    assert(wr ==> k == 0u8);
    assert(!wr ==> k == md & ap & local0);
    assert(0u8 & !c == 0u8) by (bit_vector);
    lemma_bits6_zero(k & !c);
}

/// A mask whose six slot bits are clear, and whose other bits are clear, is 0.
pub proof fn lemma_bits6_zero(x: u8)
    requires
        forall|j: int| 0 <= j < 6 ==> x & #[trigger] kbit(j) == 0u8,
        x < 64,
    ensures
        x == 0u8,
{
    assert(kbit(0) == 1u8 && kbit(1) == 2u8 && kbit(2) == 4u8 && kbit(3) == 8u8 && kbit(4)
        == 16u8 && kbit(5) == 32u8);
    assert(x & 1u8 == 0u8 && x & 2u8 == 0u8 && x & 4u8 == 0u8);
    assert(x & 8u8 == 0u8 && x & 16u8 == 0u8 && x & 32u8 == 0u8);
    assert(x < 64 && x & 1u8 == 0u8 && x & 2u8 == 0u8 && x & 4u8 == 0u8 && x & 8u8 == 0u8 && x
        & 16u8 == 0u8 && x & 32u8 == 0u8 ==> x == 0u8) by (bit_vector);
}

pub proof fn lemma_kfwd_wild(s: KState, wr: bool, own: u8, older: u8, has_older: bool, local0: u8,
    foreign0: u8)
    requires
        kall_raw2(s),
    ensures
        kfwd(s, kwild(s, wr, own, older, has_older, local0, foreign0).1, 0u8),
{
    hide(kapply);
    hide(kwild_pre);
    hide(kwild_local);
    hide(kwild_foreign);
    hide(kkept);
    hide(kcands);
    hide(kkeep);
    hide(kfwd);
    let pre = kwild_pre(s, wr, own, older, has_older);
    let go = pre == WATCHED_OK;
    let gom: u8 = if go { 0xFFu8 } else { 0u8 };
    let l = (local0 | kwild_local(s, wr, own)) & gom;
    let f = (foreign0 | kwild_foreign(s, wr, own, older, has_older)) & gom;
    let r = kapply(s, l, f, wr && go);
    lemma_kfwd_apply(s, l, f, wr && go);
    reveal(kfwd);
    assert forall|j: int| 0 <= j < 6 && #[trigger] kslot(s, j).chosen implies kslot(r.1, j).chosen
        by {
        assert(kfwj(s, r.1, 0u8, j));
    }
    lemma_kkept_chosen(s, r.1, wr, local0);
    lemma_kmasks_chosen_kept(s, r.1);
    lemma_kfwd_keep(r.1, kkept(s, wr, local0));
    lemma_kfwd_trans(s, r.1, kkeep(r.1, kkept(s, wr, local0)), 0u8, 0u8);
    assert(0u8 | 0u8 == 0u8) by (bit_vector);
}

/// `kchosen` only grows along `kfwd`'s filled slots.
pub proof fn lemma_kmasks_chosen_kept(s: KState, s2: KState)
    requires
        forall|j: int| 0 <= j < 6 && #[trigger] kslot(s, j).chosen ==> kslot(s2, j).chosen,
    ensures
        kchosen(s) & !kchosen(s2) == 0u8,
{
    let c = kchosen(s);
    let c2 = kchosen(s2);
    assert forall|j: int| 0 <= j < 6 implies (c & !c2) & #[trigger] kbit(j) == 0u8 by {
        lemma_kmasks_j(s, j);
        lemma_kmasks_j(s2, j);
        let b = kbit(j);
        assert((c & b != 0u8 ==> c2 & b != 0u8) ==> (c & !c2) & b == 0u8) by (bit_vector)
            requires
                b == 1u8 || b == 2u8 || b == 4u8 || b == 8u8 || b == 16u8 || b == 32u8,
        ;
    }
    lemma_m6_bit6(s.w.chosen, s.t.chosen, s.e1.chosen, s.e2.chosen, s.e3.chosen, s.e4.chosen);
    assert(c < 64 ==> (c & !c2) < 64) by (bit_vector);
    lemma_bits6_zero(c & !c2);
}


pub proof fn lemma_kfwd_raw(s: KState, s2: KState, ends: u8)
    requires
        kfwd(s, s2, ends),
        kall_raw2(s),
    ensures
        kall_raw2(s2),
{
    assert(kfwj(s, s2, ends, 0) && kfwj(s, s2, ends, 1) && kfwj(s, s2, ends, 2));
    assert(kfwj(s, s2, ends, 3) && kfwj(s, s2, ends, 4) && kfwj(s, s2, ends, 5));
}

pub proof fn lemma_kfwd_access(s: KState, tag: u8, wr: bool)
    requires
        kall_raw2(s),
    ensures
        kfwd(s, kaccess(s, tag, wr, true).1, 0u8),
{
    hide(kapply);
    hide(kwild);
    hide(kwrote);
    hide(kfwd);
    lemma_klost(s);
    if s.lost {
        lemma_kfwd_refl(s);
    } else if s.exposed_values && tag == WATCHED_EXPOSED_TAG {
        if s.unknown_exposed {
            lemma_kfwd_refl(s);
        } else {
            lemma_kfwd_wild(s, wr, 0, 0, false, 0, 0);
        }
    } else {
        let known = tag <= 0xCD;
        let mask = if known { 63u8 } else { 0u8 };
        let below = kbelow(tag);
        if s.tree_count == 0 || !known || ktree_of(s, tag) == 0 {
            let r = kapply(s, below, !below & mask, wr);
            lemma_kfwd_apply(s, below, !below & mask, wr);
            lemma_kfwd_wrote(r.1, known && r.0 == WATCHED_OK && wr);
            lemma_kfwd_trans(s, r.1, kwrote(r.1, known && r.0 == WATCHED_OK && wr), 0u8, 0u8);
            assert(0u8 | 0u8 == 0u8) by (bit_vector);
        } else if s.unknown_exposed {
            lemma_kfwd_refl(s);
        } else {
            let tree = ktree_of(s, tag);
            let own = ktree_slots(s, tree);
            let older = if tree < 14 { s.tree_older[tree as int] } else { 0u8 };
            lemma_kfwd_wild(s, wr, own, older, true, below, own & !below);
        }
    }
}

pub proof fn lemma_kfwd_dealloc(s: KState, tag: u8)
    requires
        kall_raw2(s),
    ensures
        kfwd(s, kdealloc(s, tag, true).1, 0u8),
{
    hide(kaccess);
    lemma_kfwd_access(s, tag, true);
}

pub proof fn lemma_kfw_exposed(x: WatchedSlot, v: bool)
    requires
        !x.chosen ==> v == x.exposed,
    ensures
        kfw(x, WatchedSlot { exposed: v, ..x }, false),
{
}

/// An exposure of a tag that is not a slot's own reference changes no slot.
#[verifier::spinoff_prover]
pub proof fn lemma_kexpose_other_slots(s: KState, tag: u8, trk: bool)
    requires
        !(0x40u8 <= tag && tag < 0x80u8),
    ensures
        ({
            let s2 = kexpose(s, tag, trk).1;
            &&& s2.w == s.w && s2.t == s.t && s2.e1 == s.e1
            &&& s2.e2 == s.e2 && s2.e3 == s.e3 && s2.e4 == s.e4
            &&& s2.lost == s.lost
            &&& s.unknown_exposed ==> s2.unknown_exposed
        }),
{
    hide(kslot_of);
    hide(kcell_mark_first);
    let s2 = kexpose(s, tag, trk).1;
    if tag == WATCHED_EXPOSED_TAG || tag == WATCHED_OTHER_TAG {
    } else if tag > 0xCD {
    } else if tag == 0 {
    } else if kcell_mark_first(s, tag) {
        if tag & 63u8 == 0u8 {
        } else {
            assert(s2 == KState {
                cexposed: s.cexposed | kslot_of(s, tag & 63u8),
                unknown_exposed: s.unknown_exposed || (trk && kslot_of(s, tag & 63u8) == 0u8),
                ..s
            });
        }
    } else if !trk {
    } else {
    }
}

/// An exposure keeps which slots are filled and protected.
pub proof fn lemma_kexpose_cp(s: KState, tag: u8, trk: bool)
    ensures
        ({
            let s2 = kexpose(s, tag, trk).1;
            &&& s2.w.chosen == s.w.chosen && s2.w.protected == s.w.protected
            &&& s2.t.chosen == s.t.chosen && s2.t.protected == s.t.protected
            &&& s2.e1.chosen == s.e1.chosen && s2.e1.protected == s.e1.protected
            &&& s2.e2.chosen == s.e2.chosen && s2.e2.protected == s.e2.protected
            &&& s2.e3.chosen == s.e3.chosen && s2.e3.protected == s.e3.protected
            &&& s2.e4.chosen == s.e4.chosen && s2.e4.protected == s.e4.protected
        }),
{
    hide(kexpose);
    if 0x40u8 <= tag && tag < 0x80u8 {
        lemma_kexpose_own_slots(s, tag, trk);
    } else {
        lemma_kexpose_other_slots(s, tag, trk);
    }
}

/// An exposure of a slot's own reference only exposes slots.
#[verifier::spinoff_prover]
pub proof fn lemma_kexpose_own_slots(s: KState, tag: u8, trk: bool)
    requires
        0x40u8 <= tag && tag < 0x80u8,
    ensures
        ({
            let s2 = kexpose(s, tag, trk).1;
            let b = tag & 63u8;
            &&& s2.w == WatchedSlot { exposed: s.w.exposed || (s.w.chosen && s.w.anc == b), ..s.w }
            &&& s2.t == WatchedSlot { exposed: s.t.exposed || (s.t.chosen && s.t.anc == b), ..s.t }
            &&& s2.e1 == WatchedSlot {
                exposed: s.e1.exposed || (s.e1.chosen && s.e1.anc == b),
                ..s.e1
            }
            &&& s2.e2 == WatchedSlot {
                exposed: s.e2.exposed || (s.e2.chosen && s.e2.anc == b),
                ..s.e2
            }
            &&& s2.e3 == WatchedSlot {
                exposed: s.e3.exposed || (s.e3.chosen && s.e3.anc == b),
                ..s.e3
            }
            &&& s2.e4 == WatchedSlot {
                exposed: s.e4.exposed || (s.e4.chosen && s.e4.anc == b),
                ..s.e4
            }
            &&& s2.lost == s.lost
            &&& s.unknown_exposed ==> s2.unknown_exposed
        }),
{
    hide(kslot_of);
    hide(kcell_mark_first);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_kfwd_expose(s: KState, tag: u8, trk: bool)
    ensures
        kfwd(s, kexpose(s, tag, trk).1, 0u8),
{
    hide(kfw);
    hide(kexpose);
    hide(kslot_of);
    let s2 = kexpose(s, tag, trk).1;
    if tag >= 0x40u8 && tag < 0x80u8 && !(tag == WATCHED_EXPOSED_TAG || tag == WATCHED_OTHER_TAG)
        && !(tag > 0xCD) && tag != 0 {
        lemma_kexpose_own_slots(s, tag, trk);
        let b = tag & 63u8;
        lemma_kfw_exposed(s.w, s.w.exposed || (s.w.chosen && s.w.anc == b));
        lemma_kfw_exposed(s.t, s.t.exposed || (s.t.chosen && s.t.anc == b));
        lemma_kfw_exposed(s.e1, s.e1.exposed || (s.e1.chosen && s.e1.anc == b));
        lemma_kfw_exposed(s.e2, s.e2.exposed || (s.e2.chosen && s.e2.anc == b));
        lemma_kfw_exposed(s.e3, s.e3.exposed || (s.e3.chosen && s.e3.anc == b));
        lemma_kfw_exposed(s.e4, s.e4.exposed || (s.e4.chosen && s.e4.anc == b));
    } else {
        lemma_kexpose_other_slots(s, tag, trk);
        lemma_kfw_exposed(s.w, s.w.exposed);
        lemma_kfw_exposed(s.t, s.t.exposed);
        lemma_kfw_exposed(s.e1, s.e1.exposed);
        lemma_kfw_exposed(s.e2, s.e2.exposed);
        lemma_kfw_exposed(s.e3, s.e3.exposed);
        lemma_kfw_exposed(s.e4, s.e4.exposed);
        assert(s2.w == s.w && s2.t == s.t && s2.e1 == s.e1);
        assert(s2.e2 == s.e2 && s2.e3 == s.e3 && s2.e4 == s.e4);
    }
    assert forall|j: int| 0 <= j < 6 implies #[trigger] kfwj(s, s2, 0u8, j) by {
        lemma_kbit_nonzero(0u8, j);
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_kfwd_nb(s: KState, parent: u8, in_object: bool, covers: bool, in_cell: bool,
    freeze: bool, is_shared: bool, is_protected: bool, is_strong: bool, choice: u8, may_wild: bool)
    ensures
        kfwd(s, knb_state(s, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
            is_strong, choice, may_wild), 0u8),
{
    hide(kfw);
    hide(knb_plan);
    hide(knb_state);
    lemma_knb_flags(s, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
        is_strong, choice, may_wild);
    let s2 = knb_state(s, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
        is_strong, choice, may_wild);
    let p = knb_plan(s, parent, in_object, covers, in_cell, freeze, is_shared, is_protected, choice,
        may_wild);
    assert forall|j: int| 0 <= j < 6 implies #[trigger] kfwj(s, s2, 0u8, j) by {
        lemma_kbit_nonzero(0u8, j);
        let x = kslot(s, j);
        lemma_knb_pick_free(s, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
            choice, may_wild, j);
        lemma_knb_slot_j(s, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
            is_strong, choice, may_wild, j);
        lemma_kfw_fill(x, kpick(p, j), p.anc, p.tree, covers && !p.is_cell, p.interior, is_shared
            && !p.is_cell, is_protected && !p.is_cell, is_strong, s.any_write);
    }
}


/// A retag only sets `lost`, and keeps `unknown_exposed`.
pub proof fn lemma_knb_flags(s: KState, parent: u8, in_object: bool, covers: bool, in_cell: bool,
    freeze: bool, is_shared: bool, is_protected: bool, is_strong: bool, choice: u8, may_wild: bool)
    ensures
        ({
            let s2 = knb_state(s, parent, in_object, covers, in_cell, freeze, is_shared,
                is_protected, is_strong, choice, may_wild);
            &&& s.lost ==> s2.lost
            &&& s2.unknown_exposed == s.unknown_exposed
        }),
{
    hide(knb_plan);
}

/// A retag picks only a free slot.
pub proof fn lemma_knb_pick_free(s: KState, parent: u8, in_object: bool, covers: bool,
    in_cell: bool, freeze: bool, is_shared: bool, is_protected: bool, choice: u8, may_wild: bool,
    j: int)
    requires
        0 <= j < 6,
    ensures
        kpick(knb_plan(s, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
            choice, may_wild), j) ==> !kslot(s, j).chosen,
{
}

/// `knb_state`'s slot `j`.
pub proof fn lemma_knb_slot_j(s: KState, parent: u8, in_object: bool, covers: bool, in_cell: bool,
    freeze: bool, is_shared: bool, is_protected: bool, is_strong: bool, choice: u8, may_wild: bool,
    j: int)
    requires
        0 <= j < 6,
    ensures
        ({
            let p = knb_plan(s, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
                choice, may_wild);
            kslot(knb_state(s, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
                is_strong, choice, may_wild), j) == fill_fn(kslot(s, j), kpick(p, j), p.anc, p.tree,
                covers && !p.is_cell, p.interior, is_shared && !p.is_cell, is_protected
                && !p.is_cell, is_strong, s.any_write)
        }),
{
    hide(knb_plan);
}

pub proof fn lemma_kfwd_end(s: KState, tag: u8)
    requires
        kall_raw2(s),
    ensures
        kfwd(s, kend(s, tag).1, kend_plan(s, tag).ends),
{
    hide(kapply);
    hide(kend_plan);
    hide(kend_acc);
    hide(kskip_slot);
    hide(kunprotect);
    hide(kfw);
    hide(kfwd);
    lemma_klost(s);
    if s.lost {
        lemma_kfwd_refl(s);
        reveal(kfwd);
        assert forall|j: int| 0 <= j < 6 implies #[trigger] kfwj(s, s, kend_plan(s, tag).ends, j)
            by {
            assert(kfwj(s, s, 0u8, j));
            reveal(kfw);
        }
        return;
    }
    lemma_kend_parts(s, tag);
    let p = kend_plan(s, tag);
    let s1 = kend_skip(s, tag);
    reveal(kfwd);
    assert forall|j: int| 0 <= j < 6 implies #[trigger] kfwj(s, s1, 0u8, j) by {
        lemma_kend_skip_j(s, tag, j);
        lemma_kfw_skip(kslot(s, j), p.skipped && s.cell & kbit(j) == 0u8, p.below & kbit(j)
            != 0u8, p.wild_slots & kbit(j) != 0u8);
        lemma_kbit_nonzero(0u8, j);
    }
    lemma_kend_skip_kshape(s, tag);
    let a = kend_acc(s, s1, tag);
    let r = kapply(s1, a.local, a.foreign, a.go && a.is_write);
    lemma_kfwd_apply(s1, a.local, a.foreign, a.go && a.is_write);
    lemma_kfwd_trans(s, s1, r.1, 0u8, 0u8);
    let s3 = kunprotect(r.1, p.ends);
    assert(kend(s, tag).1 == s3);
    lemma_kend_ends_chosen(s, tag);
    assert forall|j: int| 0 <= j < 6 implies #[trigger] kfwj(r.1, s3, p.ends, j) by {
        lemma_kunprotect_j(r.1, p.ends, j);
        assert(kfwj(s, r.1, 0u8 | 0u8, j));
        reveal(kfw);
        lemma_kfw_unprotect(kslot(r.1, j), p.ends & kbit(j) != 0u8);
    }
    reveal(kunprotect);
    lemma_kfwd_trans(s, r.1, s3, 0u8 | 0u8, p.ends);
    assert((0u8 | 0u8) | p.ends == p.ends) by (bit_vector);
}


/// The slots an end unprotects are filled.
pub proof fn lemma_kend_ends_chosen(s: KState, tag: u8)
    ensures
        forall|j: int| 0 <= j < 6 && (kend_plan(s, tag).ends & #[trigger] kbit(j)) != 0u8
            ==> kslot(s, j).chosen,
{
    let p = kend_plan(s, tag);
    let below = kbelow(tag);
    lemma_m6_bit6(s.w.chosen && s.w.anc == below, s.t.chosen && s.t.anc == below, s.e1.chosen
        && s.e1.anc == below, s.e2.chosen && s.e2.anc == below, s.e3.chosen && s.e3.anc == below,
        s.e4.chosen && s.e4.anc == below);
    assert(kbit(0) == 1u8 && kbit(1) == 2u8 && kbit(2) == 4u8 && kbit(3) == 8u8 && kbit(4) == 16u8
        && kbit(5) == 32u8);
    assert(0u8 & 1u8 == 0u8 && 0u8 & 2u8 == 0u8 && 0u8 & 4u8 == 0u8 && 0u8 & 8u8 == 0u8 && 0u8
        & 16u8 == 0u8 && 0u8 & 32u8 == 0u8) by (bit_vector);
}


// =============================================================================================
// Along runs
// =============================================================================================

/// The slots whose protectors an event ends.
pub open spec fn xends(d: XDrv, ev: TEv) -> u8 {
    match ev {
        TEv::EndProt(t) => if t < d.tags.len() {
            kend_plan(d.s, d.tags[t as int]).ends
        } else {
            0u8
        },
        _ => 0u8,
    }
}

/// One event of the code moves every slot forward (`kfwd`).
pub proof fn lemma_kfwd_xstep(ch: spec_fn(nat) -> u8, d: XDrv, ev: TEv, code: u8, d2: XDrv)
    requires
        kall_raw2(d.s),
        xstep(ch, d, ev, code, d2),
    ensures
        kfwd(d.s, d2.s, xends(d, ev)),
{
    hide(kaccess);
    hide(kend);
    hide(kexpose);
    hide(knb_state);
    hide(kdealloc);
    hide(kfwd);
    match ev {
        TEv::Access(p, wr) => lemma_kfwd_access(d.s, xtag(d, p), wr),
        TEv::Dealloc(p) => lemma_kfwd_dealloc(d.s, xtag(d, p)),
        TEv::Expose(p) => lemma_kfwd_expose(d.s, xtag(d, p), true),
        TEv::EndProt(t) => {
            if t < d.tags.len() {
                lemma_kfwd_end(d.s, d.tags[t as int]);
            } else {
                lemma_kfwd_refl(d.s);
            }
        },
        TEv::Retag(p, g) => {
            let tag = xtag(d, p);
            let n = d.tags.len() as nat;
            if g.covers && !new_is_cell(g) {
                lemma_kfwd_access(d.s, tag, false);
                let s1 = kaccess(d.s, tag, false, true).1;
                lemma_kfwd_raw(d.s, s1, 0u8);
                lemma_kfwd_nb(s1, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared,
                    g.is_protected, g.is_strong, ch(n), true);
                lemma_kfwd_trans(d.s, s1, d2.s, 0u8, 0u8);
                assert(0u8 | 0u8 == 0u8) by (bit_vector);
            } else {
                lemma_kfwd_nb(d.s, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared,
                    g.is_protected, g.is_strong, ch(n), true);
            }
        },
    }
}

/// Every state of a run keeps `kall_raw2`.
pub proof fn theorem_kraw2_run(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, k: nat)
    requires
        xtrace(ch, evs, tr, codes),
        k <= evs.len(),
    ensures
        kall_raw2(tr[k as int].s),
    decreases k,
{
    if k == 0 {
        let s0 = tr[0].s;
        assert(kinit(KState { exposed_values: false, ..s0 }, s0.tracked_object_id,
            s0.tracked_offset, s0.expose_slots));
    } else {
        theorem_kraw2_run(ch, evs, tr, codes, (k - 1) as nat);
        let j = (k - 1) as int;
        assert(xstep(ch, tr[j], evs[j], codes[j], tr[j + 1]));
        assert(j + 1 == k as int);
        lemma_kfwd_xstep(ch, tr[j], evs[j], codes[j], tr[k as int]);
        lemma_kfwd_raw(tr[j].s, tr[k as int].s, xends(tr[j], evs[j]));
    }
}

/// A slot filled at `b` moves only forward until `k`, if no event between ends its protector.
pub proof fn lemma_kfw_run(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    b: nat, k: nat, j: int)
    requires
        xtrace(ch, evs, tr, codes),
        b <= k <= evs.len(),
        0 <= j < 6,
        kslot(tr[b as int].s, j).chosen,
        forall|m: int| b <= m < k ==> #[trigger] xends(tr[m], evs[m]) & kbit(j) == 0u8,
    ensures
        kmono2(kslot(tr[b as int].s, j), kslot(tr[k as int].s, j)),
        kslot(tr[k as int].s, j).chosen,
    decreases k - b,
{
    if k == b {
        lemma_kmono2_refl_trans(kslot(tr[b as int].s, j), kslot(tr[b as int].s, j), kslot(
            tr[b as int].s, j));
    } else {
        let m = (k - 1) as int;
        lemma_kfw_run(ch, evs, tr, codes, b, (k - 1) as nat, j);
        theorem_kraw2_run(ch, evs, tr, codes, m as nat);
        assert(xstep(ch, tr[m], evs[m], codes[m], tr[m + 1]));
        assert(m + 1 == k as int);
        lemma_kfwd_xstep(ch, tr[m], evs[m], codes[m], tr[k as int]);
        assert(kfwj(tr[m].s, tr[k as int].s, xends(tr[m], evs[m]), j));
        assert(xends(tr[m], evs[m]) & kbit(j) == 0u8);
        lemma_kmono2_refl_trans(kslot(tr[b as int].s, j), kslot(tr[m].s, j), kslot(tr[k as int].s,
            j));
    }
}

/// `lost` and `unknown_exposed` are only set along a run.
pub proof fn lemma_kflags_run(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, b: nat, k: nat)
    requires
        xtrace(ch, evs, tr, codes),
        b <= k <= evs.len(),
    ensures
        tr[b as int].s.lost ==> tr[k as int].s.lost,
        tr[b as int].s.unknown_exposed ==> tr[k as int].s.unknown_exposed,
    decreases k - b,
{
    if k > b {
        let m = (k - 1) as int;
        lemma_kflags_run(ch, evs, tr, codes, b, (k - 1) as nat);
        theorem_kraw2_run(ch, evs, tr, codes, m as nat);
        assert(xstep(ch, tr[m], evs[m], codes[m], tr[m + 1]));
        assert(m + 1 == k as int);
        lemma_kfwd_xstep(ch, tr[m], evs[m], codes[m], tr[k as int]);
    }
}

/// The end of a tag created after `b` ends no slot filled at `b`.
pub proof fn lemma_xends_late(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, b: nat, m: nat, j: int)
    requires
        xtrace(ch, evs, tr, codes),
        b <= m < evs.len(),
        tree_ok(evs.take(m as int)),
        forall|q: int| 0 <= q < m ==> #[trigger] codes[q] == WATCHED_OK,
        0 <= j < 6,
        kslot(tr[b as int].s, j).chosen,
        evs[m as int] is EndProt ==> evs[m as int]->EndProt_0 >= tree_run(evs.take(
            b as int))->Ok_0.count,
    ensures
        xends(tr[m as int], evs[m as int]) & kbit(j) == 0u8,
{
    lemma_kbit_nonzero(0u8, j);
    if evs[m as int] is EndProt {
        let t = evs[m as int]->EndProt_0;
        let d = tr[m as int];
        let a = tree_run(evs.take(m as int))->Ok_0;
        theorem_kstruct(ch, evs, tr, codes, m);
        lemma_xstr_get(a, d);
        if t < d.tags.len() {
            // Slot `j` still holds its tag of `b`, older than `t`.
            lemma_xchosen_persist(ch, evs, tr, codes, b, m, j);
            lemma_tree_take_ok(evs, b as int, m as int);
            theorem_kstruct(ch, evs, tr, codes, b);
            lemma_xstr_get(tree_run(evs.take(b as int))->Ok_0, tr[b as int]);
            assert(xslot_ok(tree_run(evs.take(b as int))->Ok_0, tr[b as int], j));
            assert(d.hold[j] != t);
            let c = d.tags[t as int];
            if 0x40u8 <= c && c < 0x80u8 {
                let i = lemma_kend_own(a, d, t);
                lemma_kend_plan_own(d.s, c, i);
                assert((kbit(i) & kbit(j)) == 0u8);
                assert(xends(d, evs[m as int]) == kbit(i));
            } else {
                lemma_kend_noown(a, d, t);
                lemma_kend_plan_noown(a, d, t);
            }
        }
    }
}

// =============================================================================================
// Theorem 21 along runs
// =============================================================================================

/// The bits the head needs of a slot of a run state: its encoding's invariants (theorem 16) and
/// `kall_raw2`.
pub proof fn lemma_kraw_ok_run(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, k: nat)
    requires
        xtrace(ch, evs, tr, codes),
        a5_frames(evs),
        k <= evs.len(),
        tree_ok(evs.take(k as int)),
        forall|q: int| 0 <= q < k ==> #[trigger] codes[q] == WATCHED_OK,
    ensures
        kall_raw_ok(tr[k as int].s),
{
    theorem_kraw2_run(ch, evs, tr, codes, k);
    let pend = theorem_kperm(ch, evs, tr, codes, k);
    let a = tree_run(evs.take(k as int))->Ok_0;
    let d = tr[k as int];
    lemma_xprel_get(a, d, pend);
    assert(xperm_j(a, d, pend, 0) && xperm_j(a, d, pend, 1) && xperm_j(a, d, pend, 2));
    assert(xperm_j(a, d, pend, 3) && xperm_j(a, d, pend, 4) && xperm_j(a, d, pend, 5));
}

/// Theorem 21 along a run. Take any run of the code (any choices of the slots), a loop that it
/// enters at event `b`, and the end of an iteration at event `k`, on a prefix the tree accepts
/// with every verdict `OK`, where no event between ends the protector of a tag that existed at
/// `b` (those protectors belong to frames that outlive the loop). If the latch check passes at
/// `k`, the head state `khv` that the snapshot `tr[b]` and `tr[k]`'s slots give passes the head's
/// check and stands for `tr[k]` (theorem 21): every slot filled at `b` has `tr[k]`'s tag and
/// node (which theorem 16 relates to the tag's node in the tree), the others are free, and `lost`
/// and `unknown_exposed` are `tr[k]`'s.
pub proof fn theorem_kloop_cover(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, b: nat, k: nat, common: u8, writers: u8, may: u8, inits: u8)
    requires
        xtrace(ch, evs, tr, codes),
        a5_frames(evs),
        b <= k <= evs.len(),
        tree_ok(evs.take(k as int)),
        forall|q: int| 0 <= q < k ==> #[trigger] codes[q] == WATCHED_OK,
        forall|m: int|
            b <= m < k && #[trigger] evs[m] is EndProt ==> evs[m]->EndProt_0 >= tree_run(evs.take(
                b as int))->Ok_0.count,
        klatch(tr[k as int].s, tr[b as int].s, common, writers, may, inits),
    ensures
        ({
            let e = tr[b as int].s;
            let x = tr[k as int].s;
            let h = khv(e, x, common, writers, may, inits);
            &&& khead_result(e, h)
            &&& e.w.chosen ==> kseq(x.w, h.w) && ksim(x.w, h.w)
            &&& e.t.chosen ==> kseq(x.t, h.t) && ksim(x.t, h.t)
            &&& e.e1.chosen ==> kseq(x.e1, h.e1) && ksim(x.e1, h.e1)
            &&& e.e2.chosen ==> kseq(x.e2, h.e2) && ksim(x.e2, h.e2)
            &&& e.e3.chosen ==> kseq(x.e3, h.e3) && ksim(x.e3, h.e3)
            &&& e.e4.chosen ==> kseq(x.e4, h.e4) && ksim(x.e4, h.e4)
            &&& !e.w.chosen ==> h.w == e.w
            &&& !e.t.chosen ==> h.t == e.t
            &&& !e.e1.chosen ==> h.e1 == e.e1
            &&& !e.e2.chosen ==> h.e2 == e.e2
            &&& !e.e3.chosen ==> h.e3 == e.e3
            &&& !e.e4.chosen ==> h.e4 == e.e4
            &&& h.lost == x.lost
            &&& h.unknown_exposed == x.unknown_exposed
        }),
{
    hide(kraw_ok);
    hide(kmono2);
    lemma_tree_take_ok(evs, b as int, k as int);
    lemma_kraw_ok_run(ch, evs, tr, codes, b);
    lemma_kraw_ok_run(ch, evs, tr, codes, k);
    lemma_kflags_run(ch, evs, tr, codes, b, k);
    let e = tr[b as int].s;
    let x = tr[k as int].s;
    assert forall|j: int| 0 <= j < 6 && #[trigger] kslot(e, j).chosen implies kmono2(kslot(e, j),
        kslot(x, j)) by {
        assert forall|m: int| b <= m < k implies #[trigger] xends(tr[m], evs[m]) & kbit(j) == 0u8
            by {
            lemma_tree_take_ok(evs, m, k as int);
            lemma_xends_late(ch, evs, tr, codes, b, m as nat, j);
        }
        lemma_kfw_run(ch, evs, tr, codes, b, k, j);
    }
    assert(kslot(e, 0).chosen ==> kmono2(e.w, x.w));
    assert(kslot(e, 1).chosen ==> kmono2(e.t, x.t));
    assert(kslot(e, 2).chosen ==> kmono2(e.e1, x.e1));
    assert(kslot(e, 3).chosen ==> kmono2(e.e2, x.e2));
    assert(kslot(e, 4).chosen ==> kmono2(e.e3, x.e3));
    assert(kslot(e, 5).chosen ==> kmono2(e.e4, x.e4));
    theorem_khead_cover(e, x, common, writers, may, inits);
}

} // verus!
