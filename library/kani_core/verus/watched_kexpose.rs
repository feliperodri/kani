// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! The `k + 1` rule (`watched_expose` in `aliasing_watched_monitor_k.rs`) at code level, for any
//! number of exposure slots and in every run, with pointers created from integers too: every tag
//! a run exposed is the root (and `root_exposed` is set), the own reference of a filled slot that
//! is exposed, a `Cell` mark of a filled slot whose `cexposed` is set (a `Cell` of the root:
//! `root_exposed`), or `many_exposed` is set. So while `many_exposed` is false, the exposed
//! slots, the slots' `Cell` exposures and the root account for all the exposed tags of the
//! allocation (`theorem_kexposed`), the first fact the wildcard decision needs.

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_impl::{
    WatchedSlot, check_fn, step_fn, fill_fn, unprotect_fn, slot_empty_fn, WATCHED_OK,
    WATCHED_ROOT_TAG, WATCHED_UNKNOWN_TAG, WATCHED_EXPOSED_TAG, WATCHED_OTHER_TAG,
};
use crate::watched_compose::{lemma_slot_keep, lemma_slot_nofill, lemma_unprotect_keep};
use crate::watched_kspec::*;
use crate::watched_kcompose::*;

verus! {

/// The tags the first `k` events of a run expose (tag `e` existed when it was exposed).
pub open spec fn kexposed_at(evs: Seq<TEv>, tr: Seq<KDrv>, k: int, e: nat) -> bool {
    exists|j: int| 0 <= j < k && evs[j] == TEv::Expose(TPtr::Tag(e)) && e < tr[j].tags.len()
}

/// An exposed tag is accounted for: the root by `root_exposed`, a slot's own reference by the
/// slot's `exposed`, a `Cell` mark by the slot's `cexposed` (a `Cell` of the root by
/// `root_exposed`) or by `many_exposed`, any other tag by `many_exposed`.
pub open spec fn kexp_tag_ok(s: KState, t: u8) -> bool {
    if t == WATCHED_ROOT_TAG {
        s.root_exposed
    } else if t > 0xCD {
        true
    } else if 0x40u8 <= t && t < 0x80u8 {
        kslot_of(s, kbelow(t)) & kexposed(s) != 0u8
    } else if t == 0x80u8 {
        s.root_exposed || s.many_exposed
    } else if 0x80u8 < t && t < 0xC0u8 {
        kslot_of(s, kbelow(t)) & s.cexposed != 0u8 || s.many_exposed
    } else {
        s.many_exposed
    }
}

/// The slots only grow: a filled slot stays filled with its ancestors and its exposure, and
/// the exposure flags stay set.
pub open spec fn kgrow(s: KState, s2: KState) -> bool {
    &&& s.w.chosen ==> s2.w.chosen && s2.w.anc == s.w.anc && (s.w.exposed ==> s2.w.exposed)
    &&& s.t.chosen ==> s2.t.chosen && s2.t.anc == s.t.anc && (s.t.exposed ==> s2.t.exposed)
    &&& s.e1.chosen ==> s2.e1.chosen && s2.e1.anc == s.e1.anc && (s.e1.exposed ==> s2.e1.exposed)
    &&& s.e2.chosen ==> s2.e2.chosen && s2.e2.anc == s.e2.anc && (s.e2.exposed ==> s2.e2.exposed)
    &&& s.e3.chosen ==> s2.e3.chosen && s2.e3.anc == s.e3.anc && (s.e3.exposed ==> s2.e3.exposed)
    &&& s.e4.chosen ==> s2.e4.chosen && s2.e4.anc == s.e4.anc && (s.e4.exposed ==> s2.e4.exposed)
    &&& s.root_exposed ==> s2.root_exposed
    &&& s.many_exposed ==> s2.many_exposed
    &&& (s.cexposed & kchosen(s)) & !s2.cexposed == 0u8
}

/// The `Cell` exposures of the filled slots stay when `cexposed` only grows.
pub proof fn lemma_cx_grow(c: u8, kc: u8, c2: u8)
    requires
        c & !c2 == 0u8,
    ensures
        (c & kc) & !c2 == 0u8,
{
    assert((c & kc) & !c2 == 0u8) by (bit_vector)
        requires
            c & !c2 == 0u8,
    ;
}

/// Same `cexposed`.
pub proof fn lemma_cx_same(c: u8)
    ensures
        c & !c == 0u8,
{
    assert(c & !c == 0u8) by (bit_vector);
}

/// Two `m6` masks of exclusive conditions are disjoint.
pub proof fn lemma_m6_disj(a0: bool, a1: bool, a2: bool, a3: bool, a4: bool, a5: bool, b0: bool,
    b1: bool, b2: bool, b3: bool, b4: bool, b5: bool)
    requires
        !(a0 && b0),
        !(a1 && b1),
        !(a2 && b2),
        !(a3 && b3),
        !(a4 && b4),
        !(a5 && b5),
    ensures
        m6(a0, a1, a2, a3, a4, a5) & m6(b0, b1, b2, b3, b4, b5) == 0u8,
{
    lemma_m6_bit6(a0, a1, a2, a3, a4, a5);
    lemma_m6_bit6(b0, b1, b2, b3, b4, b5);
    let x = m6(a0, a1, a2, a3, a4, a5);
    let y = m6(b0, b1, b2, b3, b4, b5);
    assert(x & y == 0u8) by (bit_vector)
        requires
            x < 64u8,
            y < 64u8,
            !(x & 1u8 != 0u8 && y & 1u8 != 0u8),
            !(x & 2u8 != 0u8 && y & 2u8 != 0u8),
            !(x & 4u8 != 0u8 && y & 4u8 != 0u8),
            !(x & 8u8 != 0u8 && y & 8u8 != 0u8),
            !(x & 16u8 != 0u8 && y & 16u8 != 0u8),
            !(x & 32u8 != 0u8 && y & 32u8 != 0u8),
    ;
}

/// The slots only grow: the slots `kslot_of` finds stay found.
pub proof fn lemma_kslot_of_sub(s: KState, s2: KState, b: u8)
    requires
        kgrow(s, s2),
    ensures
        kslot_of(s, b) & !kslot_of(s2, b) == 0u8,
{
    lemma_m6_sub(s2.w.chosen && s2.w.anc == b, s2.t.chosen && s2.t.anc == b, s2.e1.chosen
        && s2.e1.anc == b, s2.e2.chosen && s2.e2.anc == b, s2.e3.chosen && s2.e3.anc == b,
        s2.e4.chosen && s2.e4.anc == b, s.w.chosen && s.w.anc == b, s.t.chosen && s.t.anc == b,
        s.e1.chosen && s.e1.anc == b, s.e2.chosen && s.e2.anc == b, s.e3.chosen && s.e3.anc == b,
        s.e4.chosen && s.e4.anc == b);
}

pub proof fn lemma_kgrow_trans(a: KState, b: KState, c: KState)
    requires
        kgrow(a, b),
        kgrow(b, c),
    ensures
        kgrow(a, c),
{
    // The filled slots of `a` are filled in `b`.
    lemma_m6_sub(b.w.chosen, b.t.chosen, b.e1.chosen, b.e2.chosen, b.e3.chosen, b.e4.chosen,
        a.w.chosen, a.t.chosen, a.e1.chosen, a.e2.chosen, a.e3.chosen, a.e4.chosen);
    let ca = a.cexposed;
    let cb = b.cexposed;
    let cc = c.cexposed;
    let ka = kchosen(a);
    let kb = kchosen(b);
    assert((ca & ka) & !cc == 0u8) by (bit_vector)
        requires
            (ca & ka) & !cb == 0u8,
            (cb & kb) & !cc == 0u8,
            ka & !kb == 0u8,
    ;
}

/// An accounted tag stays accounted when the slots grow.
pub proof fn lemma_kexp_grow(s: KState, s2: KState, t: u8)
    requires
        kexp_tag_ok(s, t),
        kgrow(s, s2),
    ensures
        kexp_tag_ok(s2, t),
{
    let b = kbelow(t);
    if 0x80u8 < t && t < 0xC0u8 && !s.many_exposed {
        let x = kslot_of(s, b);
        let x2 = kslot_of(s2, b);
        let c = s.cexposed;
        let c2 = s2.cexposed;
        let kc = kchosen(s);
        lemma_kslot_of_chosen(s, b);
        lemma_kslot_of_sub(s, s2, b);
        assert(x2 & c2 != 0u8) by (bit_vector)
            requires
                x & c != 0u8,
                x & !kc == 0u8,
                (c & kc) & !c2 == 0u8,
                x & !x2 == 0u8,
        ;
        return;
    }
    lemma_kslot_of_bits(s, b);
    lemma_kslot_of_bits(s2, b);
    lemma_m6_bit6(s.w.exposed, s.t.exposed, s.e1.exposed, s.e2.exposed, s.e3.exposed,
        s.e4.exposed);
    lemma_m6_bit6(s2.w.exposed, s2.t.exposed, s2.e1.exposed, s2.e2.exposed, s2.e3.exposed,
        s2.e4.exposed);
    let x = kslot_of(s, b);
    let y = kexposed(s);
    let x2 = kslot_of(s2, b);
    let y2 = kexposed(s2);
    assert((x & y != 0u8) == ((x & 1u8 != 0u8 && y & 1u8 != 0u8) || (x & 2u8 != 0u8 && y & 2u8
        != 0u8) || (x & 4u8 != 0u8 && y & 4u8 != 0u8) || (x & 8u8 != 0u8 && y & 8u8 != 0u8) || (x
        & 16u8 != 0u8 && y & 16u8 != 0u8) || (x & 32u8 != 0u8 && y & 32u8 != 0u8))) by (bit_vector)
        requires
            x < 64u8,
    ;
    assert((x2 & y2 != 0u8) == ((x2 & 1u8 != 0u8 && y2 & 1u8 != 0u8) || (x2 & 2u8 != 0u8 && y2
        & 2u8 != 0u8) || (x2 & 4u8 != 0u8 && y2 & 4u8 != 0u8) || (x2 & 8u8 != 0u8 && y2 & 8u8
        != 0u8) || (x2 & 16u8 != 0u8 && y2 & 16u8 != 0u8) || (x2 & 32u8 != 0u8 && y2 & 32u8
        != 0u8))) by (bit_vector)
        requires
            x2 < 64u8,
    ;
}

/// Every transition but an exposure only grows the slots.
pub proof fn lemma_kapply_grow(s: KState, local: u8, foreign: u8, wr: bool)
    ensures
        kgrow(s, kapply(s, local, foreign, wr).1),
{
    lemma_cx_same(s.cexposed);
    lemma_cx_grow(s.cexposed, kchosen(s), s.cexposed);
}

/// A state grows into itself.
pub proof fn lemma_kgrow_refl(s: KState)
    ensures
        kgrow(s, s),
{
    lemma_cx_same(s.cexposed);
    lemma_cx_grow(s.cexposed, kchosen(s), s.cexposed);
}

pub proof fn lemma_kwild_grow(s: KState, wr: bool, own: u8, older: u8, has_older: bool,
    local0: u8, foreign0: u8)
    ensures
        kgrow(s, kwild(s, wr, own, older, has_older, local0, foreign0).1),
{
    hide(kapply);
    hide(kwild_pre);
    hide(kwild_local);
    hide(kwild_foreign);
    let pre = kwild_pre(s, wr, own, older, has_older);
    let go = pre == WATCHED_OK;
    let gom: u8 = if go { 0xFFu8 } else { 0u8 };
    lemma_kapply_grow(s, (local0 | kwild_local(s, wr, own)) & gom, (foreign0 | kwild_foreign(s, wr,
        own, older, has_older)) & gom, wr && go);
}

pub proof fn lemma_kaccess_grow(s: KState, tag: u8, wr: bool, mw: bool)
    ensures
        kgrow(s, kaccess(s, tag, wr, mw).1),
{
    hide(kapply);
    hide(kwild);
    hide(ktree_of);
    hide(ktree_slots);
    let known = tag <= 0xCD;
    let mask = if known { 63u8 } else { 0u8 };
    let below = kbelow(tag);
    lemma_kapply_grow(s, below, !below & mask, wr);
    lemma_kgrow_refl(s);
    let tree = ktree_of(s, tag);
    let own = ktree_slots(s, tree);
    let older = if tree < 14 { s.tree_older[tree as int] } else { 0u8 };
    lemma_kwild_grow(s, wr, 0, 0, false, 0, 0);
    lemma_kwild_grow(s, wr, own, older, true, below, own & !below);
}

pub proof fn lemma_kdealloc_grow(s: KState, tag: u8, mw: bool)
    ensures
        kgrow(s, kdealloc(s, tag, mw).1),
{
    hide(kaccess);
    lemma_kaccess_grow(s, tag, true, mw);
}

pub proof fn lemma_kend_grow(s: KState, tag: u8)
    ensures
        kgrow(s, kend(s, tag).1),
{
    hide(kend);
    hide(kend_skip);
    hide(kend_plan);
    hide(kend_acc);
    hide(kapply);
    hide(kunprotect);
    lemma_kgrow_refl(s);
    if s.lost {
        assert(kend(s, tag).1 == s) by {
            reveal(kend);
        }
        assert(kgrow(s, s));
        return;
    }
    lemma_kend_parts(s, tag);
    let s1 = kend_skip(s, tag);
    let p = kend_plan(s, tag);
    let a = kend_acc(s, s1, tag);
    let r = kapply(s1, a.local, a.foreign, a.go && a.is_write);
    assert(kgrow(s, s1)) by {
        reveal(kend_skip);
        lemma_cx_same(s.cexposed);
        lemma_cx_grow(s.cexposed, kchosen(s), s.cexposed);
    }
    lemma_kapply_grow(s1, a.local, a.foreign, a.go && a.is_write);
    assert(kgrow(r.1, kunprotect(r.1, p.ends))) by {
        reveal(kunprotect);
        lemma_cx_same(r.1.cexposed);
        lemma_cx_grow(r.1.cexposed, kchosen(r.1), r.1.cexposed);
    }
    lemma_kgrow_trans(s, s1, r.1);
    lemma_kgrow_trans(s, r.1, kunprotect(r.1, p.ends));
}

/// A fill does not change a filled slot.
pub proof fn lemma_kfill_grow(x: WatchedSlot, pick: bool, anc: u8, tree: u8, covers: bool,
    interior: bool, is_shared: bool, is_protected: bool, is_strong: bool, after: bool)
    requires
        pick ==> !x.chosen,
    ensures
        x.chosen ==> fill_fn(x, pick, anc, tree, covers, interior, is_shared, is_protected,
            is_strong, after) == x,
{
    if x.chosen {
        lemma_slot_nofill(x, anc, tree, covers, interior, is_shared, is_protected, is_strong, after);
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_knb_grow(s: KState, parent: u8, in_object: bool, covers: bool, in_cell: bool,
    freeze: bool, is_shared: bool, is_protected: bool, is_strong: bool, choice: u8,
    may_wild: bool)
    ensures
        kgrow(s, knb_state(s, parent, in_object, covers, in_cell, freeze, is_shared, is_protected,
            is_strong, choice, may_wild)),
{
    hide(knb_plan);
    hide(knew_tree);
    let p = knb_plan(s, parent, in_object, covers, in_cell, freeze, is_shared, is_protected, choice,
        may_wild);
    assert((p.pick_w ==> !s.w.chosen) && (p.pick_t ==> !s.t.chosen) && (p.pick_e1
        ==> !s.e1.chosen) && (p.pick_e2 ==> !s.e2.chosen) && (p.pick_e3 ==> !s.e3.chosen) && (
    p.pick_e4 ==> !s.e4.chosen)) by {
        reveal(knb_plan);
    }
    let a = s.any_write;
    // A `Cell` fill sets no covers, shared or protected bit.
    let c = p.is_cell;
    let cv = covers && !c;
    let sh = is_shared && !c;
    let pr = is_protected && !c;
    lemma_kfill_grow(s.w, p.pick_w, p.anc, p.tree, cv, p.interior, sh, pr, is_strong, a);
    lemma_kfill_grow(s.t, p.pick_t, p.anc, p.tree, cv, p.interior, sh, pr, is_strong, a);
    lemma_kfill_grow(s.e1, p.pick_e1, p.anc, p.tree, cv, p.interior, sh, pr, is_strong, a);
    lemma_kfill_grow(s.e2, p.pick_e2, p.anc, p.tree, cv, p.interior, sh, pr, is_strong, a);
    lemma_kfill_grow(s.e3, p.pick_e3, p.anc, p.tree, cv, p.interior, sh, pr, is_strong, a);
    lemma_kfill_grow(s.e4, p.pick_e4, p.anc, p.tree, cv, p.interior, sh, pr, is_strong, a);
    assert(knew_tree(s, p.grow).root_exposed == s.root_exposed && knew_tree(s, p.grow).many_exposed
        == s.many_exposed && knew_tree(s, p.grow).cexposed == s.cexposed) by {
        reveal(knew_tree);
    }
    // The picked slots were empty: `cexposed` keeps the filled ones.
    lemma_m6_disj(s.w.chosen, s.t.chosen, s.e1.chosen, s.e2.chosen, s.e3.chosen, s.e4.chosen,
        p.pick_w, p.pick_t, p.pick_e1, p.pick_e2, p.pick_e3, p.pick_e4);
    assert(p.picked == m6(p.pick_w, p.pick_t, p.pick_e1, p.pick_e2, p.pick_e3, p.pick_e4)) by {
        reveal(knb_plan);
    }
    let c = s.cexposed;
    let kc = kchosen(s);
    let pk = p.picked;
    assert((c & kc) & !(c & !pk) == 0u8) by (bit_vector)
        requires
            kc & pk == 0u8,
    ;
}

#[verifier::spinoff_prover]
pub proof fn lemma_kexpose_grow(s: KState, tag: u8, trk: bool)
    ensures
        kgrow(s, kexpose(s, tag, trk).1),
{
    let s2 = kexpose(s, tag, trk).1;
    let c = s.cexposed;
    let w = kslot_of(s, tag & 63u8);
    assert(c & !(c | w) == 0u8) by (bit_vector);
    lemma_cx_same(c);
    if s2.cexposed == c | w {
        lemma_cx_grow(c, kchosen(s), c | w);
    } else {
        assert(s2.cexposed == c);
        lemma_cx_grow(c, kchosen(s), c);
    }
}

/// Every own reference and `Cell` mark of a run names a filled slot (a `Cell` of the root
/// excepted), and no tag is above `0xCD`.
pub open spec fn kname_inv(d: KDrv) -> bool {
    forall|e: int|
        #![trigger d.tags[e]]
        0 <= e < d.tags.len() ==> d.tags[e] <= 0xCDu8 && (0x40u8 <= d.tags[e] && d.tags[e] < 0xC0u8
            && d.tags[e] != 0x80u8 ==> kslot_of(d.s, kbelow(d.tags[e])) != 0u8)
}

/// A slot the state names keeps being named when the slots grow.
pub proof fn lemma_kslot_of_kgrow(s: KState, s2: KState, b: u8)
    requires
        kgrow(s, s2),
        kslot_of(s, b) != 0u8,
    ensures
        kslot_of(s2, b) != 0u8,
{
    lemma_kslot_of_has(s, b);
    lemma_kslot_of_has(s2, b);
}

/// The tag a retag returns names a slot if it is an own reference or a `Cell` mark, and is not
/// above `0xCD` unless it is the unknown tag.
#[verifier::spinoff_prover]
pub proof fn lemma_knb_tag_names(s: KState, parent: u8, g: Retag, ch: u8)
    requires
        parent <= 0xCDu8 || parent == WATCHED_UNKNOWN_TAG || parent == WATCHED_EXPOSED_TAG,
        0x40u8 <= parent && parent < 0xC0u8 && parent != 0x80u8 ==> kslot_of(s, kbelow(parent))
            != 0u8,
    ensures
        ({
            let s2 = knb_state(s, parent, true, g.covers, g.in_cell, g.freeze, g.is_shared,
                g.is_protected, g.is_strong, ch, true);
            let r = knb_tag(s, parent, true, g.covers, g.in_cell, g.freeze, g.is_shared,
                g.is_protected, ch, true);
            &&& r != WATCHED_UNKNOWN_TAG ==> r <= 0xCDu8
            &&& 0x40u8 <= r && r < 0xC0u8 && r != 0x80u8 ==> kslot_of(s2, kbelow(r)) != 0u8
        }),
{
    hide(knb_state);
    hide(kslot_of);
    let p = knb_plan(s, parent, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        ch, true);
    let s2 = knb_state(s, parent, true, g.covers, g.in_cell, g.freeze, g.is_shared,
        g.is_protected, g.is_strong, ch, true);
    let r = knb_tag(s, parent, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        ch, true);
    lemma_knb_grow(s, parent, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        g.is_strong, ch, true);
    lemma_m6_bit6(p.pick_w, p.pick_t, p.pick_e1, p.pick_e2, p.pick_e3, p.pick_e4);
    let b = p.below;
    let pk = p.picked;
    assert(b < 64u8) by {
        assert(parent & 63u8 < 64u8) by (bit_vector);
    }
    assert((b | pk) < 64u8 && (pk != 0u8 ==> (b | pk) != 0u8)) by (bit_vector)
        requires
            b < 64u8,
            pk < 64u8,
    ;
    let anc = p.anc;
    if p.other {
    } else if p.unknown || (p.is_cell && p.wild) || p.tree_full {
    } else if pk != 0u8 {
        assert(0x40u8 <= (0x40u8 | anc) && (0x40u8 | anc) < 0x80u8 && (0x40u8 | anc) & 63u8 == anc)
            by (bit_vector)
            requires
                anc < 64u8,
        ;
        // The picked slot (a `Cell`'s too) has `anc` as its ancestors.
        reveal(knb_state);
        reveal(fill_fn);
        lemma_kslot_of_has(s2, anc);
    } else if p.is_cell {
        if 0x40u8 <= parent && parent < 0x80u8 {
            assert(0x80u8 <= (parent + 0x40u8) as u8 && ((parent + 0x40u8) as u8) < 0xC0u8 && ((
            parent + 0x40u8) as u8) & 63u8 == parent & 63u8) by (bit_vector)
                requires
                    0x40u8 <= parent && parent < 0x80u8,
            ;
            assert(parent != 0x80u8);
            lemma_kslot_of_kgrow(s, s2, kbelow(parent));
        } else if 0x80u8 <= parent && parent < 0xC0u8 {
            if parent != 0x80u8 {
                lemma_kslot_of_kgrow(s, s2, kbelow(parent));
            }
        }
    } else if b != 0u8 {
    } else {
        let t = p.tree;
        assert(((0xC0u8 + (t % 14u8)) as u8) <= 0xCDu8 && 0xC0u8 <= ((0xC0u8 + (t % 14u8)) as u8))
            by (bit_vector);
    }
}

/// Exposing a `Cell` mark accounts for it: on the slot's `cexposed` (on the root for a `Cell`
/// of the root) when no wildcard tree was created after the slot, by the `k + 1` rule otherwise.
#[verifier::spinoff_prover]
pub proof fn lemma_kexpose_cell_ok(s: KState, t: u8)
    requires
        0x80u8 <= t && t < 0xC0u8,
        t != 0x80u8 ==> kslot_of(s, kbelow(t)) != 0u8,
        kexpose(s, t, true).0,
    ensures
        kexp_tag_ok(kexpose(s, t, true).1, t),
{
    let b = t & 63u8;
    assert(t >> 6u8 == 2u8 && ((b == 0u8) == (t == 0x80u8))) by (bit_vector)
        requires
            0x80u8 <= t && t < 0xC0u8,
            b == t & 63u8,
    ;
    assert(kbelow(t) == b);
    let s2 = kexpose(s, t, true).1;
    if kcell_mark_first(s, t) {
        if b == 0u8 {
            assert(s2.root_exposed);
        } else {
            let which = kslot_of(s, b);
            let c = s.cexposed;
            assert(s2 == KState {
                cexposed: c | which,
                unknown_exposed: s.unknown_exposed || which == 0u8,
                ..s
            });
            assert(kslot_of(s2, b) == which);
            assert(which & (c | which) != 0u8) by (bit_vector)
                requires
                    which != 0u8,
            ;
        }
    } else {
        assert(s2.many_exposed);
    }
}

/// Exposing an own reference accounts for it.
#[verifier::spinoff_prover]
pub proof fn lemma_kexpose_own_ok(s: KState, t: u8)
    requires
        0x40u8 <= t && t < 0x80u8,
        kslot_of(s, kbelow(t)) != 0u8,
    ensures
        kexp_tag_ok(kexpose(s, t, true).1, t),
        kexpose(s, t, true).0,
{
    hide(kexpose);
    hide(kslot_of);
    hide(kexp_slot_fn);
    lemma_kexpose_own_shape(s, t);
    let b = kbelow(t);
    assert(b == t & 63u8);
    let s2 = kexpose_own_state(s, b);
    lemma_kslot_of_has(s, b);
    assert(s2.w == kexp_slot_fn(s.w, b) && s2.t == kexp_slot_fn(s.t, b) && s2.e1 == kexp_slot_fn(
        s.e1, b) && s2.e2 == kexp_slot_fn(s.e2, b) && s2.e3 == kexp_slot_fn(s.e3, b) && s2.e4
        == kexp_slot_fn(s.e4, b));
    lemma_kexp_slot_fact(s.w, b);
    lemma_kexp_slot_fact(s.t, b);
    lemma_kexp_slot_fact(s.e1, b);
    lemma_kexp_slot_fact(s.e2, b);
    lemma_kexp_slot_fact(s.e3, b);
    lemma_kexp_slot_fact(s.e4, b);
    lemma_kslot_of_has(s2, b);
    lemma_kslot_of_bits(s2, b);
    lemma_m6_bit6(s2.w.exposed, s2.t.exposed, s2.e1.exposed, s2.e2.exposed, s2.e3.exposed,
        s2.e4.exposed);
    let x2 = kslot_of(s2, b);
    let y2 = kexposed(s2);
    assert((x2 & y2 != 0u8) == ((x2 & 1u8 != 0u8 && y2 & 1u8 != 0u8) || (x2 & 2u8 != 0u8 && y2
        & 2u8 != 0u8) || (x2 & 4u8 != 0u8 && y2 & 4u8 != 0u8) || (x2 & 8u8 != 0u8 && y2 & 8u8
        != 0u8) || (x2 & 16u8 != 0u8 && y2 & 16u8 != 0u8) || (x2 & 32u8 != 0u8 && y2 & 32u8
        != 0u8))) by (bit_vector)
        requires
            x2 < 64u8,
    ;
}

/// The exposure of one slot keeps its tag and exposes it if it is the slot `b` names.
pub proof fn lemma_kexp_slot_fact(x: WatchedSlot, b: u8)
    ensures
        kexp_slot_fn(x, b).chosen == x.chosen && kexp_slot_fn(x, b).anc == x.anc,
        x.chosen && x.anc == b ==> kexp_slot_fn(x, b).exposed,
{
}

/// The naming invariant after a step that grows the slots and keeps the tags.
pub proof fn lemma_kname_keep(d: KDrv, d2: KDrv)
    requires
        kname_inv(d),
        kgrow(d.s, d2.s),
        d2.tags == d.tags,
    ensures
        kname_inv(d2),
{
    hide(kslot_of);
    assert forall|e: int| #![trigger d2.tags[e]] 0 <= e < d2.tags.len() implies d2.tags[e]
        <= 0xCDu8 && (0x40u8 <= d2.tags[e] && d2.tags[e] < 0xC0u8 && d2.tags[e] != 0x80u8
        ==> kslot_of(d2.s, kbelow(d2.tags[e])) != 0u8) by {
        assert(d.tags[e] == d2.tags[e]);
        if 0x40u8 <= d2.tags[e] && d2.tags[e] < 0xC0u8 && d2.tags[e] != 0x80u8 {
            lemma_kslot_of_kgrow(d.s, d2.s, kbelow(d2.tags[e]));
        }
    }
}

/// The step facts every event gives.
pub open spec fn kexp_post(ev: TEv, d: KDrv, d2: KDrv) -> bool {
    &&& kname_inv(d2)
    &&& kgrow(d.s, d2.s)
    &&& d.tags.len() <= d2.tags.len()
    &&& forall|e: int| 0 <= e < d.tags.len() ==> #[trigger] d2.tags[e] == d.tags[e]
    &&& forall|e: nat| ev == TEv::Expose(TPtr::Tag(e)) && e < d.tags.len() ==> kexp_tag_ok(d2.s,
        #[trigger] d.tags[e as int])
}

#[verifier::spinoff_prover]
pub proof fn lemma_kexp_step_retag(ch: spec_fn(nat) -> u8, d: KDrv, ev: TEv, code: u8, d2: KDrv)
    requires
        kistep(ch, d, ev, code, d2),
        kname_inv(d),
        ev is Retag,
    ensures
        kexp_post(ev, d, d2),
{
    hide(kaccess);
    hide(knb_state);
    hide(knb_tag);
    hide(knb_plan);
    hide(kslot_of);
    hide(kgrow);
    let p = ev->Retag_0;
    let g = ev->Retag_1;
    let tag = kitag(d, p);
    let rd = if g.covers && !new_is_cell(g) {
        kaccess(d.s, tag, false, true)
    } else {
        (WATCHED_OK, d.s)
    };
    let n = d.tags.len();
    lemma_kaccess_grow(d.s, tag, false, true);
    lemma_kgrow_refl(d.s);
    assert(kgrow(d.s, rd.1));
    lemma_knb_grow(rd.1, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        g.is_strong, ch(n), true);
    lemma_kgrow_trans(d.s, rd.1, d2.s);
    if p is Tag && p->Tag_0 < d.tags.len() {
        assert(tag == d.tags[p->Tag_0 as int]);
        if 0x40u8 <= tag && tag < 0xC0u8 && tag != 0x80u8 {
            lemma_kslot_of_kgrow(d.s, rd.1, kbelow(tag));
        }
    }
    lemma_knb_tag_names(rd.1, tag, g, ch(n));
    let r = knb_tag(rd.1, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        ch(n), true);
    assert forall|e: int| #![trigger d2.tags[e]] 0 <= e < d2.tags.len() implies d2.tags[e]
        <= 0xCDu8 && (0x40u8 <= d2.tags[e] && d2.tags[e] < 0xC0u8 && d2.tags[e] != 0x80u8
        ==> kslot_of(d2.s, kbelow(d2.tags[e])) != 0u8) by {
        if e < n {
            assert(d.tags[e] == d2.tags[e]);
            if 0x40u8 <= d2.tags[e] && d2.tags[e] < 0xC0u8 && d2.tags[e] != 0x80u8 {
                lemma_kslot_of_kgrow(d.s, d2.s, kbelow(d2.tags[e]));
            }
        } else {
            assert(d2.tags[e] == r);
        }
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_kexp_step_expose(ch: spec_fn(nat) -> u8, d: KDrv, ev: TEv, code: u8, d2: KDrv)
    requires
        kistep(ch, d, ev, code, d2),
        kname_inv(d),
        ev is Expose,
    ensures
        kexp_post(ev, d, d2),
{
    hide(kexpose);
    hide(kslot_of);
    let p = ev->Expose_0;
    let tag = kitag(d, p);
    lemma_kexpose_grow(d.s, tag, true);
    lemma_kname_keep(d, d2);
    assert forall|e: nat| ev == TEv::Expose(TPtr::Tag(e)) && e < d.tags.len() implies kexp_tag_ok(
        d2.s, #[trigger] d.tags[e as int]) by {
        let t = d.tags[e as int];
        assert(tag == t);
        if 0x40u8 <= t && t < 0x80u8 {
            lemma_kexpose_own_ok(d.s, t);
        } else if 0x80u8 <= t && t < 0xC0u8 {
            lemma_kexpose_cell_ok(d.s, t);
        } else {
            assert(t >> 6u8 != 2u8) by (bit_vector)
                requires
                    !(0x80u8 <= t && t < 0xC0u8),
            ;
            reveal(kexpose);
        }
    }
}

/// One event keeps the naming invariant and every accounted exposure, and accounts for the
/// tag it exposes.
pub proof fn lemma_kexp_step(ch: spec_fn(nat) -> u8, d: KDrv, ev: TEv, code: u8, d2: KDrv)
    requires
        kistep(ch, d, ev, code, d2),
        kname_inv(d),
    ensures
        kexp_post(ev, d, d2),
{
    hide(kaccess);
    hide(kend);
    hide(kdealloc);
    hide(kexpose);
    hide(knb_state);
    hide(kname_inv);
    lemma_kgrow_refl(d.s);
    match ev {
        TEv::Access(p, wr) => {
            lemma_kaccess_grow(d.s, kitag(d, p), wr, true);
            lemma_kname_keep(d, d2);
        },
        TEv::Dealloc(p) => {
            lemma_kdealloc_grow(d.s, kitag(d, p), true);
            lemma_kname_keep(d, d2);
        },
        TEv::EndProt(t) => {
            if t < d.tags.len() {
                lemma_kend_grow(d.s, d.tags[t as int]);
            }
            lemma_kname_keep(d, d2);
        },
        TEv::Expose(_) => {
            lemma_kexp_step_expose(ch, d, ev, code, d2);
        },
        TEv::Retag(..) => {
            lemma_kexp_step_retag(ch, d, ev, code, d2);
        },
    }
}

/// The tags of an earlier state are a prefix of a later one's.
pub proof fn lemma_ktags_prefix(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<KDrv>,
    codes: Seq<u8>, j: int, k: int)
    requires
        kitrace(ch, evs, tr, codes),
        0 <= j <= k <= evs.len(),
    ensures
        tr[j].tags.len() <= tr[k].tags.len(),
        forall|e: int| 0 <= e < tr[j].tags.len() ==> #[trigger] tr[k].tags[e] == tr[j].tags[e],
    decreases k - j,
{
    hide(kistep);
    if j < k {
        lemma_ktags_prefix(ch, evs, tr, codes, j, k - 1);
        assert(kistep(ch, tr[k - 1], evs[k - 1], codes[k - 1], tr[k - 1 + 1]));
        lemma_kistep_lens(ch, tr[k - 1], evs[k - 1], codes[k - 1], tr[k - 1 + 1]);
        assert(tr[k - 1 + 1] == tr[k]);
        assert forall|e: int| 0 <= e < tr[j].tags.len() implies #[trigger] tr[k].tags[e]
            == tr[j].tags[e] by {
            assert(tr[k - 1].tags[e] == tr[j].tags[e]);
        }
    }
}

/// The `k + 1` rule (theorem 13k). In every run of the code, for any number of exposure slots
/// and with pointers created from integers too, every tag the run exposed is accounted for:
/// the root by `root_exposed`, the own reference of a slot by that slot's `exposed`, a `Cell`
/// mark by its slot's `cexposed` (a `Cell` of the root by `root_exposed`) or by `many_exposed`,
/// and any other tag of the allocation by `many_exposed`. So while `many_exposed` is false,
/// every exposed tag other than the root is a slot's own reference, of an exposed slot, or a
/// `Cell` mark recorded on its slot or on the root.
pub proof fn theorem_kexposed(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<KDrv>,
    codes: Seq<u8>, k: nat)
    requires
        kitrace(ch, evs, tr, codes),
        k <= evs.len(),
    ensures
        kname_inv(tr[k as int]),
        forall|e: nat| #[trigger] kexposed_at(evs, tr, k as int, e) ==> e < tr[k as int].tags.len()
            && kexp_tag_ok(tr[k as int].s, tr[k as int].tags[e as int]),
    decreases k,
{
    hide(kistep);
    hide(kexp_tag_ok);
    if k == 0 {
        assert(tr[0].tags[0] == WATCHED_ROOT_TAG);
        assert(kname_inv(tr[0]));
        assert forall|e: nat| #[trigger] kexposed_at(evs, tr, 0, e) implies e < tr[0].tags.len()
            && kexp_tag_ok(tr[0].s, tr[0].tags[e as int]) by {
            assert(!kexposed_at(evs, tr, 0, e));
        }
    } else {
        let k1 = (k - 1) as nat;
        theorem_kexposed(ch, evs, tr, codes, k1);
        let d = tr[k1 as int];
        let d2 = tr[k as int];
        assert(tr[k1 as int + 1] == d2);
        assert(kistep(ch, d, evs[k1 as int], codes[k1 as int], tr[k1 as int + 1]));
        lemma_kexp_step(ch, d, evs[k1 as int], codes[k1 as int], d2);
        assert forall|e: nat| #[trigger] kexposed_at(evs, tr, k as int, e) implies e < tr[
            k as int].tags.len() && kexp_tag_ok(tr[k as int].s, tr[k as int].tags[e as int]) by {
            let j = choose|j: int| 0 <= j < k && evs[j] == TEv::Expose(TPtr::Tag(e)) && e
                < tr[j].tags.len();
            lemma_ktags_prefix(ch, evs, tr, codes, j, k1 as int);
            assert(e < d.tags.len());
            assert(d2.tags[e as int] == d.tags[e as int]);
            if j < k1 {
                assert(kexposed_at(evs, tr, k1 as int, e));
                assert(kexp_tag_ok(d.s, d.tags[e as int]));
                reveal(kexp_tag_ok);
                lemma_kexp_grow(d.s, d2.s, d.tags[e as int]);
            } else {
                assert(j == k1);
                assert(evs[k1 as int] == TEv::Expose(TPtr::Tag(e)));
            }
        }
    }
}

} // verus!
