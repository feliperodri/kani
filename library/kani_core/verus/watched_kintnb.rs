// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Loops with contracts in runs with pointers created from integers: retags after a loop head.
//!
//! A retag through a tag of the allocation's own tree, which the check knows: both runs read
//! alike (`lemma_ci_access`), the check fills `W` or `T` where the instance does (`cchoice_w`)
//! and no exposure slot, and the new tags' codes act alike on `W` and `T`. A retag through a tag
//! the check does not know: the check fills nothing and gives the new tag the unknown tag; while
//! the allocation has a wildcard tree, it sets `lost` (`kwild_parent`), and otherwise the slots
//! the instance fills hold a tag of the allocation's own tree, not initialized (the check reads
//! nothing through the unknown tag without reporting).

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
use crate::watched_kint::*;
use crate::watched_kintev::*;
use crate::watched_kcompose::{lemma_m6_bit6, kpick};

verus! {

// =============================================================================================
// The plans
// =============================================================================================

/// The check's choice at a retag after a loop head: the instance's if it fills `W` or `T`, else
/// one that fills no slot.
pub open spec fn cchoice_w(s1c: KState, c: u8, g: Retag, chc: u8) -> u8 {
    if cnb_plan(s1c, c, g, chc).pick_w || cnb_plan(s1c, c, g, chc).pick_t {
        chc
    } else {
        6u8
    }
}

/// The plan of a retag through a code of the allocation's own tree: no wildcard, no new tree,
/// the new slot in the allocation's own tree, and the new code from the parent's slots and the
/// slot filled.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_cnb_main(s1: KState, c: u8, g: Retag, chn: u8)
    requires
        c <= 0xCDu8,
        ktree_of(s1, c) == 0,
    ensures
        ({
            let pl = cnb_plan(s1, c, g, chn);
            &&& !pl.wild && !pl.other && !pl.unknown && !pl.new_tree && !pl.tree_full && !pl.grow
            &&& pl.fresh && pl.fresh_ref == !pl.is_cell
            &&& pl.is_cell == new_is_cell(g)
            &&& pl.tree == 0u8
            &&& pl.below == kbelow(c)
            &&& pl.anc == pl.below | pl.picked
            &&& pl.picked == m6(pl.pick_w, pl.pick_t, pl.pick_e1, pl.pick_e2, pl.pick_e3,
                pl.pick_e4)
            &&& pl.pick_w == (!pl.is_cell && chn == 0u8 && !s1.w.chosen)
            &&& pl.pick_t == (!pl.is_cell && chn == 1u8 && !s1.t.chosen && g.is_protected)
            &&& pl.pick_e1 ==> chn == 2u8
            &&& pl.pick_e2 ==> chn == 3u8
            &&& pl.pick_e3 ==> chn == 4u8
            &&& pl.pick_e4 ==> chn == 5u8
            &&& cnb_tag(s1, c, g, chn) == (if pl.picked != 0u8 {
                0x40u8 | pl.anc
            } else if pl.is_cell {
                kcell_tag(c)
            } else if pl.below != 0u8 {
                pl.below
            } else {
                0xC0u8
            })
        }),
{
}

/// A retag through a code of the allocation's own tree changes only the slots and the `Cell`
/// and exposure bookkeeping.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_cnb_main_state(s1: KState, c: u8, g: Retag, chn: u8)
    requires
        c <= 0xCDu8,
        ktree_of(s1, c) == 0,
    ensures
        ({
            let s2 = cnb_state(s1, c, g, chn);
            &&& s2.lost == s1.lost && s2.tree_count == s1.tree_count
            &&& s2.tree_older == s1.tree_older
            &&& s2.expose_slots == s1.expose_slots && s2.exposed_values == s1.exposed_values
            &&& s2.unknown_exposed == s1.unknown_exposed && s2.many_exposed == s1.many_exposed
            &&& s2.tracked_object_id == s1.tracked_object_id
            &&& s2.tracked_offset == s1.tracked_offset
        }),
{
    hide(knb_plan);
    lemma_cnb_main(s1, c, g, chn);
}

/// The two runs' plans of a retag through codes of the allocation's own tree that agree on `W`
/// and `T`, with the check's choice `cchoice_w`: the same `W` and `T` filled, with the same bits
/// of `W` and `T` in the ancestors, and no exposure slot filled in the check.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cnb_wt_i(s1c: KState, s1k: KState, cc: u8, ck: u8, g: Retag, chc: u8)
    requires
        cc <= 0xCDu8 && ck <= 0xCDu8,
        ktree_of(s1c, cc) == 0 && ktree_of(s1k, ck) == 0,
        kbelow(cc) & 3u8 == kbelow(ck) & 3u8,
        !s1c.w.chosen ==> !s1k.w.chosen,
        !s1c.t.chosen ==> !s1k.t.chosen,
    ensures
        ({
            let chk = cchoice_w(s1c, cc, g, chc);
            let pc = cnb_plan(s1c, cc, g, chc);
            let pk = cnb_plan(s1k, ck, g, chk);
            &&& pk.pick_w == pc.pick_w && pk.pick_t == pc.pick_t
            &&& !pk.pick_e1 && !pk.pick_e2 && !pk.pick_e3 && !pk.pick_e4
            &&& pk.picked == pc.picked & 3u8
            &&& pk.anc & 3u8 == pc.anc & 3u8
            &&& pk.tree == pc.tree && pk.is_cell == pc.is_cell && pk.interior == pc.interior
            &&& pk.picked != 0u8 ==> pc.picked == pk.picked
        }),
{
    hide(knb_plan);
    let chk = cchoice_w(s1c, cc, g, chc);
    let pc = cnb_plan(s1c, cc, g, chc);
    let pk = cnb_plan(s1k, ck, g, chk);
    lemma_cnb_main(s1c, cc, g, chc);
    lemma_cnb_main(s1k, ck, g, chk);
    assert(pk.interior == pc.interior) by {
        reveal(knb_plan);
    }
    assert(pk.pick_w == pc.pick_w && pk.pick_t == pc.pick_t);
    assert(!pk.pick_e1 && !pk.pick_e2 && !pk.pick_e3 && !pk.pick_e4) by {
        reveal(knb_plan);
    }
    lemma_m6_bit6(pc.pick_w, pc.pick_t, pc.pick_e1, pc.pick_e2, pc.pick_e3, pc.pick_e4);
    lemma_m6_bit6(pk.pick_w, pk.pick_t, pk.pick_e1, pk.pick_e2, pk.pick_e3, pk.pick_e4);
    let mc = pc.picked;
    let mk = pk.picked;
    let bc = pc.below;
    let bk = pk.below;
    assert(mk == m6(pc.pick_w, pc.pick_t, false, false, false, false));
    assert(mk == (if pc.pick_w { 1u8 } else { 0u8 }) | (if pc.pick_t { 2u8 } else { 0u8 })) by {
        let x: u8 = if pc.pick_w { 1u8 } else { 0u8 };
        let y: u8 = if pc.pick_t { 2u8 } else { 0u8 };
        assert(x | y | 0u8 | 0u8 | 0u8 | 0u8 == x | y) by (bit_vector);
    }
    // At most one slot is filled: the choice names one.
    assert(pc.pick_w ==> !pc.pick_t && !pc.pick_e1 && !pc.pick_e2 && !pc.pick_e3 && !pc.pick_e4);
    assert(pc.pick_t ==> !pc.pick_w && !pc.pick_e1 && !pc.pick_e2 && !pc.pick_e3 && !pc.pick_e4);
    assert(mk == mc & 3u8) by {
        let w = pc.pick_w;
        let t = pc.pick_t;
        let x: u8 = if w { 1u8 } else { 0u8 };
        let y: u8 = if t { 2u8 } else { 0u8 };
        assert((mc & 1u8 != 0u8) == w && (mc & 2u8 != 0u8) == t);
        assert(mk == x | y);
        assert(x | y == mc & 3u8) by (bit_vector)
            requires
                (mc & 1u8 != 0u8) == (x == 1u8),
                (mc & 2u8 != 0u8) == (y == 2u8),
                x == 1u8 || x == 0u8,
                y == 2u8 || y == 0u8,
        ;
    }
    assert(pk.anc & 3u8 == pc.anc & 3u8) by {
        assert(bc & 3u8 == bk & 3u8);
        assert((bk | mk) & 3u8 == (bc | mc) & 3u8) by (bit_vector)
            requires
                bc & 3u8 == bk & 3u8,
                mk == mc & 3u8,
        ;
    }
    assert(mk != 0u8 ==> mc == mk) by {
        if mk != 0u8 {
            assert(pc.pick_w || pc.pick_t);
            assert(!pc.pick_e1 && !pc.pick_e2 && !pc.pick_e3 && !pc.pick_e4);
            assert(mc == m6(pc.pick_w, pc.pick_t, false, false, false, false));
        }
    }
}

// =============================================================================================
// The instance's codes and slots
// =============================================================================================

/// A mask below 64 whose bits are all in `ch` has none outside it.
pub proof fn lemma_sub_mask(x: u8, ch: u8)
    requires
        x < 64,
        x & 1u8 != 0u8 ==> ch & 1u8 != 0u8,
        x & 2u8 != 0u8 ==> ch & 2u8 != 0u8,
        x & 4u8 != 0u8 ==> ch & 4u8 != 0u8,
        x & 8u8 != 0u8 ==> ch & 8u8 != 0u8,
        x & 16u8 != 0u8 ==> ch & 16u8 != 0u8,
        x & 32u8 != 0u8 ==> ch & 32u8 != 0u8,
    ensures
        x & !ch == 0u8,
{
    assert(x & !ch == 0u8) by (bit_vector)
        requires
            x < 64,
            x & 1u8 != 0u8 ==> ch & 1u8 != 0u8,
            x & 2u8 != 0u8 ==> ch & 2u8 != 0u8,
            x & 4u8 != 0u8 ==> ch & 4u8 != 0u8,
            x & 8u8 != 0u8 ==> ch & 8u8 != 0u8,
            x & 16u8 != 0u8 ==> ch & 16u8 != 0u8,
            x & 32u8 != 0u8 ==> ch & 32u8 != 0u8,
    ;
}

/// The ancestors of the instance's filled slots are filled slots.
pub proof fn lemma_xanc_closed(a: AbsState, dc: XDrv)
    requires
        cctx_i(a, dc),
    ensures
        kanc_closed(dc.s),
{
    hide(kchosen);
    lemma_xstr_get(a, dc);
    assert forall|j: int| 0 <= j < 6 && #[trigger] kslot(dc.s, j).chosen implies kslot(dc.s, j).anc
        & !kchosen(dc.s) == 0u8 by {
        let x = kslot(dc.s, j).anc;
        let ch = kchosen(dc.s);
        assert(xslot_ok(a, dc, j));
        assert(kbit(0) == 1u8 && kbit(1) == 2u8 && kbit(2) == 4u8 && kbit(3) == 8u8 && kbit(4)
            == 16u8 && kbit(5) == 32u8);
        assert forall|i: int| 0 <= i < 6 implies (x & #[trigger] kbit(i) != 0u8 ==> ch & kbit(i)
            != 0u8) by {
            assert(xanc_ok(a, dc, j, i));
            lemma_kmasks_j(dc.s, i);
        }
        assert(x & kbit(0) != 0u8 ==> ch & kbit(0) != 0u8);
        assert(x & kbit(1) != 0u8 ==> ch & kbit(1) != 0u8);
        assert(x & kbit(2) != 0u8 ==> ch & kbit(2) != 0u8);
        assert(x & kbit(3) != 0u8 ==> ch & kbit(3) != 0u8);
        assert(x & kbit(4) != 0u8 ==> ch & kbit(4) != 0u8);
        assert(x & kbit(5) != 0u8 ==> ch & kbit(5) != 0u8);
        lemma_sub_mask(x, ch);
    }
}

/// The instance's code of a tag names only filled slots.
pub proof fn lemma_xnamed_chosen(a: AbsState, dc: XDrv, e: nat, j: int)
    requires
        cctx_i(a, dc),
        e < a.count,
        dc.tags[e as int] <= 0xCDu8,
        0 <= j < 6,
        kbelow(dc.tags[e as int]) & kbit(j) != 0u8,
    ensures
        kslot(dc.s, j).chosen,
        dc.hold[j] < a.count,
        a.nodes[e].ancestors.contains(dc.hold[j]),
{
    lemma_cctx_i_get(a, dc);
    assert(xtag_ok(a, dc, e));
}

/// The instance's code of a tag of the allocation's own tree names only filled slots of that
/// tree.
pub proof fn lemma_xnamed_main(a: AbsState, dc: XDrv, e: nat)
    requires
        cctx_i(a, dc),
        e < a.count,
        dc.tags[e as int] <= 0xCDu8,
        ktree_of(dc.s, dc.tags[e as int]) == 0,
    ensures
        cnamed(dc.s, dc.tags[e as int], 0u8),
{
    lemma_cctx_i_get(a, dc);
    let c = dc.tags[e as int];
    assert(xtag_ok(a, dc, e));
    reveal(ti);
    let x = eff(a, e);
    assert(a.nodes[x].main);
    assert(a.nodes[e].main) by {
        if a.nodes[e].cell {
            assert(cell_ok(a, e));
        }
    }
    assert forall|j: int| 0 <= j < 6 && (kbelow(c) & #[trigger] kbit(j)) != 0u8 implies kslot(
        dc.s, j).chosen && kslot(dc.s, j).tree == 0u8 by {
        assert(xslot_ok(a, dc, j));
        let h = dc.hold[j];
        assert(a.nodes[e].ancestors.contains(h));
        assert(a.nodes[h].main == a.nodes[e].main);
    }
}

// =============================================================================================
// The new tag's code
// =============================================================================================

/// The new tag's code after a retag through a code of the allocation's own tree: its `below` is
/// the plan's ancestors, and it is an own reference exactly when the retag fills a slot.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cnb_tag_main(s1: KState, c: u8, g: Retag, chn: u8)
    requires
        c <= 0xCDu8,
        ktree_of(s1, c) == 0,
    ensures
        ({
            let pl = cnb_plan(s1, c, g, chn);
            let t = cnb_tag(s1, c, g, chn);
            &&& t <= 0xCDu8
            &&& pl.anc < 64
            &&& kbelow(t) == pl.anc
            &&& (0x40u8 <= t && t < 0x80u8) == (pl.picked != 0u8)
            &&& t >= 0xC0u8 ==> t == 0xC0u8
        }),
{
    hide(knb_plan);
    hide(knb_tag);
    let pl = cnb_plan(s1, c, g, chn);
    let t = cnb_tag(s1, c, g, chn);
    lemma_cnb_main(s1, c, g, chn);
    lemma_m6_bit6(pl.pick_w, pl.pick_t, pl.pick_e1, pl.pick_e2, pl.pick_e3, pl.pick_e4);
    let b = pl.below;
    let m = pl.picked;
    let anc = pl.anc;
    assert(b < 64) by {
        assert(c & 63u8 < 64u8) by (bit_vector);
    }
    assert(anc < 64) by {
        assert(b < 64u8 && m < 64u8 ==> b | m < 64u8) by (bit_vector);
    }
    assert(m == 0u8 ==> anc == b) by {
        assert(m == 0u8 ==> b | m == b) by (bit_vector);
    }
    if m != 0u8 {
        assert(t == 0x40u8 | anc);
        assert(0x40u8 <= 0x40u8 | anc && 0x40u8 | anc < 0x80u8 && (0x40u8 | anc) & 63u8 == anc)
            by (bit_vector)
            requires
                anc < 64u8,
        ;
        assert(kbelow(t) == anc);
    } else if pl.is_cell {
        assert(t == kcell_tag(c));
        if 0x40u8 <= c && c < 0x80u8 {
            assert(t == (c + 0x40u8) as u8);
            assert(0x80u8 <= (c + 0x40u8) as u8 && ((c + 0x40u8) as u8) < 0xC0u8 && ((c
                + 0x40u8) as u8) & 63u8 == c & 63u8) by (bit_vector)
                requires
                    0x40u8 <= c && c < 0x80u8,
            ;
        } else if c == 0u8 {
            assert(t == 0x80u8);
            assert(0x80u8 & 63u8 == 0u8 && 0u8 & 63u8 == 0u8) by (bit_vector);
            assert(kbelow(t) == 0u8);
            assert(b == 0u8);
        } else {
            assert(t == c);
            assert(kbelow(t) == kbelow(c));
            if c >= 0xC0u8 {
                assert(ktree_of(s1, c) == (c - 0xC0u8) as u8);
            }
        }
        assert(kbelow(t) == anc);
    } else if b != 0u8 {
        assert(t == b);
        assert(b & 63u8 == b) by (bit_vector)
            requires
                b < 64u8,
        ;
        assert(kbelow(t) == anc);
    } else {
        assert(t == 0xC0u8);
        assert(kbelow(t) == anc);
    }
}

/// A slot named by `b` whose tree every named slot shares: `kslot_tree` is that tree.
pub proof fn lemma_kslot_tree_named(s: KState, b: u8, tr: u8)
    requires
        b != 0u8,
        b < 64,
        forall|j: int| 0 <= j < 6 && (b & #[trigger] kbit(j)) != 0u8 ==> kslot(s, j).tree == tr,
    ensures
        kslot_tree(s, b) == tr,
{
    assert(kbit(0) == 1u8 && kbit(1) == 2u8 && kbit(2) == 4u8 && kbit(3) == 8u8 && kbit(4) == 16u8
        && kbit(5) == 32u8);
    assert(b & 1u8 == 0u8 && b & 2u8 == 0u8 && b & 4u8 == 0u8 && b & 8u8 == 0u8 && b & 16u8
        == 0u8 ==> b & 32u8 != 0u8) by (bit_vector)
        requires
            b != 0u8,
            b < 64,
    ;
    if b & 1u8 != 0u8 {
        assert(b & kbit(0) != 0u8);
    } else if b & 2u8 != 0u8 {
        assert(b & kbit(1) != 0u8);
    } else if b & 4u8 != 0u8 {
        assert(b & kbit(2) != 0u8);
    } else if b & 8u8 != 0u8 {
        assert(b & kbit(3) != 0u8);
    } else if b & 16u8 != 0u8 {
        assert(b & kbit(4) != 0u8);
    } else {
        assert(b & kbit(5) != 0u8);
    }
}

/// Two states whose slots named by `b` have the same trees have the same `kslot_tree` of `b`.
pub proof fn lemma_kslot_tree_same(s: KState, s2: KState, b: u8)
    requires
        b != 0u8,
        b < 64,
        forall|j: int| 0 <= j < 6 && (b & #[trigger] kbit(j)) != 0u8 ==> kslot(s2, j).tree == kslot(
            s, j).tree,
    ensures
        kslot_tree(s2, b) == kslot_tree(s, b),
{
    assert(kbit(0) == 1u8 && kbit(1) == 2u8 && kbit(2) == 4u8 && kbit(3) == 8u8 && kbit(4) == 16u8
        && kbit(5) == 32u8);
    assert(b & 1u8 == 0u8 && b & 2u8 == 0u8 && b & 4u8 == 0u8 && b & 8u8 == 0u8 && b & 16u8
        == 0u8 ==> b & 32u8 != 0u8) by (bit_vector)
        requires
            b != 0u8,
            b < 64,
    ;
    if b & 1u8 != 0u8 {
        assert(b & kbit(0) != 0u8);
    } else if b & 2u8 != 0u8 {
        assert(b & kbit(1) != 0u8);
    } else if b & 4u8 != 0u8 {
        assert(b & kbit(2) != 0u8);
    } else if b & 8u8 != 0u8 {
        assert(b & kbit(3) != 0u8);
    } else if b & 16u8 != 0u8 {
        assert(b & kbit(4) != 0u8);
    } else {
        assert(b & kbit(5) != 0u8);
    }
}

/// A code that names only slots of tree `tr` has tree `tr` (the allocation's own tree here).
pub proof fn lemma_ktree_named0(s: KState, c: u8)
    requires
        cnamed(s, c, 0u8),
        c < 0xC0u8 || c == 0xC0u8,
    ensures
        ktree_of(s, c) == 0,
{
    if c < 0xC0u8 && c & 63u8 != 0u8 {
        let b = c & 63u8;
        assert(b < 64) by {
            assert(c & 63u8 < 64u8) by (bit_vector);
        }
        assert(kbelow(c) == b);
        lemma_kslot_tree_named(s, b, 0u8);
    }
}

/// The picks of a plan: one at most, and each bit of `picked` is a pick.
pub proof fn lemma_cnb_picks(s1: KState, c: u8, g: Retag, chn: u8, i: int, j: int)
    requires
        0 <= i < 6,
        0 <= j < 6,
    ensures
        ({
            let pl = cnb_plan(s1, c, g, chn);
            &&& (pl.picked & kbit(i) != 0u8) == kpick(pl, i)
            &&& kpick(pl, i) && kpick(pl, j) ==> i == j
            &&& kpick(pl, i) ==> !kslot(s1, i).chosen
        }),
{
    hide(knb_plan);
    let pl = cnb_plan(s1, c, g, chn);
    assert(pl.picked == m6(pl.pick_w, pl.pick_t, pl.pick_e1, pl.pick_e2, pl.pick_e3, pl.pick_e4))
        by {
        reveal(knb_plan);
    }
    lemma_m6_kbit(pl.pick_w, pl.pick_t, pl.pick_e1, pl.pick_e2, pl.pick_e3, pl.pick_e4, i);
    assert(kpick(pl, i) && kpick(pl, j) ==> i == j) by {
        reveal(knb_plan);
    }
    lemma_knb_pick_free(s1, c, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        chn, true, i);
}

/// The new tag's code names only filled slots of the allocation's own tree, as its parent's does.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cnb_named_main(s1: KState, c: u8, g: Retag, chn: u8)
    requires
        c <= 0xCDu8,
        ktree_of(s1, c) == 0,
        cnamed(s1, c, 0u8),
    ensures
        cnamed(cnb_state(s1, c, g, chn), cnb_tag(s1, c, g, chn), 0u8),
        ktree_of(cnb_state(s1, c, g, chn), cnb_tag(s1, c, g, chn)) == 0,
{
    hide(knb_plan);
    hide(knb_state);
    hide(knb_tag);
    let pl = cnb_plan(s1, c, g, chn);
    let s2 = cnb_state(s1, c, g, chn);
    let t = cnb_tag(s1, c, g, chn);
    lemma_cnb_main(s1, c, g, chn);
    lemma_cnb_tag_main(s1, c, g, chn);
    assert forall|j: int| 0 <= j < 6 && (kbelow(t) & #[trigger] kbit(j)) != 0u8 implies kslot(s2,
        j).chosen && kslot(s2, j).tree == 0u8 by {
        lemma_cnb_picks(s1, c, g, chn, j, j);
        lemma_knb_slot_j(s1, c, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
            g.is_strong, chn, true, j);
        reveal(fill_fn);
        let b = pl.below;
        let m = pl.picked;
        let bj = kbit(j);
        assert((b | m) & bj != 0u8 ==> b & bj != 0u8 || m & bj != 0u8) by (bit_vector);
        if !kpick(pl, j) {
            assert(kbelow(c) & bj != 0u8);
        }
    }
    lemma_ktree_named0(s2, t);
}

/// A slot the retag does not fill keeps its place, and does not have the new tag's ancestors:
/// they name the slot it fills, which no filled slot's ancestors name.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cnb_other_anc(s1: KState, c: u8, g: Retag, chn: u8, i: int, j: int)
    requires
        c <= 0xCDu8,
        ktree_of(s1, c) == 0,
        kanc_closed(s1),
        0 <= i < 6,
        0 <= j < 6,
        i != j,
        kpick(cnb_plan(s1, c, g, chn), i),
    ensures
        ({
            let pl = cnb_plan(s1, c, g, chn);
            let s2 = cnb_state(s1, c, g, chn);
            &&& !kpick(pl, j)
            &&& kslot(s2, j).chosen == kslot(s1, j).chosen
            &&& kslot(s2, j).anc == kslot(s1, j).anc
            &&& kslot(s2, j).tree == kslot(s1, j).tree
            &&& kslot(s2, j).chosen ==> kslot(s2, j).anc != pl.anc
        }),
{
    hide(knb_plan);
    hide(knb_state);
    hide(kchosen);
    let pl = cnb_plan(s1, c, g, chn);
    let s2 = cnb_state(s1, c, g, chn);
    lemma_cnb_picks(s1, c, g, chn, i, j);
    lemma_cnb_picks(s1, c, g, chn, j, i);
    lemma_cnb_main(s1, c, g, chn);
    lemma_knb_slot_j(s1, c, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        g.is_strong, chn, true, j);
    reveal(fill_fn);
    if kslot(s1, j).chosen {
        let x = kslot(s1, j).anc;
        let ch = kchosen(s1);
        let b = kbit(i);
        let anc = pl.anc;
        let m = pl.picked;
        let bl = pl.below;
        lemma_kmasks_j(s1, i);
        assert(ch & b == 0u8);
        assert(x & !ch == 0u8);
        assert(m & b != 0u8);
        assert(anc & b != 0u8) by {
            assert(m & b != 0u8 ==> (bl | m) & b != 0u8) by (bit_vector);
        }
        assert(x != anc) by {
            assert(x & !ch == 0u8 && ch & b == 0u8 ==> x & b == 0u8) by (bit_vector);
        }
    }
}

/// The new tag's code is the own reference of `W` (of `T`) exactly when the retag fills `W`
/// (`T`).
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cnb_own_main(s1: KState, c: u8, g: Retag, chn: u8)
    requires
        c <= 0xCDu8,
        ktree_of(s1, c) == 0,
        kanc_closed(s1),
    ensures
        kown_w(cnb_state(s1, c, g, chn), cnb_tag(s1, c, g, chn)) == cnb_plan(s1, c, g, chn).pick_w,
        kown_t(cnb_state(s1, c, g, chn), cnb_tag(s1, c, g, chn)) == cnb_plan(s1, c, g, chn).pick_t,
{
    hide(knb_plan);
    hide(knb_state);
    hide(knb_tag);
    hide(kslot_of);
    let pl = cnb_plan(s1, c, g, chn);
    let s2 = cnb_state(s1, c, g, chn);
    let t = cnb_tag(s1, c, g, chn);
    lemma_cnb_main(s1, c, g, chn);
    lemma_cnb_tag_main(s1, c, g, chn);
    lemma_m6_bit6(pl.pick_w, pl.pick_t, pl.pick_e1, pl.pick_e2, pl.pick_e3, pl.pick_e4);
    let anc = pl.anc;
    assert(kslot_of(s2, anc) == m6(s2.w.chosen && s2.w.anc == anc, s2.t.chosen && s2.t.anc == anc,
        s2.e1.chosen && s2.e1.anc == anc, s2.e2.chosen && s2.e2.anc == anc, s2.e3.chosen
        && s2.e3.anc == anc, s2.e4.chosen && s2.e4.anc == anc)) by {
        reveal(kslot_of);
    }
    lemma_m6_bit6(s2.w.chosen && s2.w.anc == anc, s2.t.chosen && s2.t.anc == anc, s2.e1.chosen
        && s2.e1.anc == anc, s2.e2.chosen && s2.e2.anc == anc, s2.e3.chosen && s2.e3.anc == anc,
        s2.e4.chosen && s2.e4.anc == anc);
    if pl.picked != 0u8 {
        // The slot `i` the retag fills.
        let i: int = if pl.pick_w {
            0
        } else if pl.pick_t {
            1
        } else if pl.pick_e1 {
            2
        } else if pl.pick_e2 {
            3
        } else if pl.pick_e3 {
            4
        } else {
            5
        };
        assert(kpick(pl, i));
        assert(kbelow(t) == anc);
        assert(anc != 0u8) by {
            let m = pl.picked;
            let bl = pl.below;
            assert(m != 0u8 ==> bl | m != 0u8) by (bit_vector);
        }
        lemma_knb_slot_j(s1, c, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
            g.is_strong, chn, true, i);
        reveal(fill_fn);
        assert(kslot(s2, i).chosen && kslot(s2, i).anc == anc);
        if i != 0 {
            lemma_cnb_other_anc(s1, c, g, chn, i, 0);
        }
        if i != 1 {
            lemma_cnb_other_anc(s1, c, g, chn, i, 1);
        }
    }
}

/// The check's pick at a retag is the instance's restricted to the check's slots: the instance
/// fills no exposure slot the check holds.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cnb_picked_mk(s1c: KState, s1k: KState, cc: u8, ck: u8, g: Retag, chc: u8)
    requires
        cc <= 0xCDu8 && ck <= 0xCDu8,
        ktree_of(s1c, cc) == 0 && ktree_of(s1k, ck) == 0,
        kbelow(cc) & 3u8 == kbelow(ck) & 3u8,
        !s1c.w.chosen ==> !s1k.w.chosen,
        !s1c.t.chosen ==> !s1k.t.chosen,
        forall|j: int| 2 <= j < 6 && #[trigger] kslot(s1k, j).chosen ==> kslot(s1c, j).chosen,
    ensures
        ({
            let chk = cchoice_w(s1c, cc, g, chc);
            let pc = cnb_plan(s1c, cc, g, chc);
            let pk = cnb_plan(s1k, ck, g, chk);
            &&& pk.picked == pc.picked & kmk(s1k)
            &&& kmk(cnb_state(s1k, ck, g, chk)) == kmk(s1k)
            &&& forall|j: int|
                2 <= j < 6 ==> #[trigger] kslot(cnb_state(s1k, ck, g, chk), j).chosen == kslot(s1k,
                    j).chosen
        }),
{
    hide(knb_plan);
    hide(knb_state);
    hide(cchoice_w);
    hide(kmk);
    let chk = cchoice_w(s1c, cc, g, chc);
    let pc = cnb_plan(s1c, cc, g, chc);
    let pk = cnb_plan(s1k, ck, g, chk);
    lemma_cnb_wt_i(s1c, s1k, cc, ck, g, chc);
    lemma_cnb_main(s1c, cc, g, chc);
    lemma_cnb_main(s1k, ck, g, chk);
    lemma_m6_bit6(pc.pick_w, pc.pick_t, pc.pick_e1, pc.pick_e2, pc.pick_e3, pc.pick_e4);
    lemma_m6_bit6(pk.pick_w, pk.pick_t, pk.pick_e1, pk.pick_e2, pk.pick_e3, pk.pick_e4);
    let mk = kmk(s1k);
    let m = pc.picked;
    lemma_kmk_bit(s1k, 0);
    assert forall|j: int| 2 <= j < 6 implies #[trigger] kslot(cnb_state(s1k, ck, g, chk), j).chosen
        == kslot(s1k, j).chosen by {
        lemma_knb_slot_j(s1k, ck, true, g.covers, g.in_cell, g.freeze, g.is_shared,
            g.is_protected, g.is_strong, chk, true, j);
        reveal(fill_fn);
    }
    lemma_kmk_same(s1k, cnb_state(s1k, ck, g, chk));
    if pc.pick_w || pc.pick_t {
        assert(m == pk.picked);
        assert(m == 1u8 || m == 2u8) by {
            assert(m6(true, false, false, false, false, false) == 1u8) by (compute);
            assert(m6(false, true, false, false, false, false) == 2u8) by (compute);
            assert(pc.pick_w ==> !pc.pick_t);
        }
        assert(m & mk == m) by (bit_vector)
            requires
                m == 1u8 || m == 2u8,
                mk & 3u8 == 3u8,
        ;
    } else {
        assert(pk.picked == 0u8) by {
            assert(m & 3u8 == 0u8) by (bit_vector)
                requires
                    m & 1u8 == 0u8,
                    m & 2u8 == 0u8,
            ;
        }
        if m != 0u8 {
            // The instance fills an exposure slot, free in it, so not one the check holds.
            let i: int = if pc.pick_e1 {
                2
            } else if pc.pick_e2 {
                3
            } else if pc.pick_e3 {
                4
            } else {
                5
            };
            lemma_cnb_picks(s1c, cc, g, chc, i, i);
            assert(kpick(pc, i));
            assert(!kslot(s1c, i).chosen);
            assert(!kslot(s1k, i).chosen);
            lemma_kmk_bit(s1k, i);
            let b = kbit(i);
            assert(m == b) by {
                assert(forall|i2: int| 0 <= i2 < 6 && i2 != i ==> !kpick(pc, i2)) by {
                    assert forall|i2: int| 0 <= i2 < 6 && i2 != i implies !kpick(pc, i2) by {
                        lemma_cnb_picks(s1c, cc, g, chc, i, i2);
                    }
                }
                assert(!kpick(pc, 0) && !kpick(pc, 1));
                if i == 2 {
                    assert(!kpick(pc, 3) && !kpick(pc, 4) && !kpick(pc, 5));
                    assert(m == m6(false, false, true, false, false, false));
                    assert(m6(false, false, true, false, false, false) == 4u8) by (compute);
                } else if i == 3 {
                    assert(!kpick(pc, 2) && !kpick(pc, 4) && !kpick(pc, 5));
                    assert(m == m6(false, false, false, true, false, false));
                    assert(m6(false, false, false, true, false, false) == 8u8) by (compute);
                } else if i == 4 {
                    assert(!kpick(pc, 2) && !kpick(pc, 3) && !kpick(pc, 5));
                    assert(m == m6(false, false, false, false, true, false));
                    assert(m6(false, false, false, false, true, false) == 16u8) by (compute);
                } else {
                    assert(!kpick(pc, 2) && !kpick(pc, 3) && !kpick(pc, 4));
                    assert(m == m6(false, false, false, false, false, true));
                    assert(m6(false, false, false, false, false, true) == 32u8) by (compute);
                }
                assert(kbit(2) == 4u8 && kbit(3) == 8u8 && kbit(4) == 16u8 && kbit(5) == 32u8);
            }
            assert(m & mk == 0u8) by (bit_vector)
                requires
                    m == b,
                    mk & b == 0u8,
            ;
        } else {
            assert(m & mk == 0u8) by (bit_vector)
                requires
                    m == 0u8,
            ;
        }
    }
}

/// The new tags' codes of the two runs after a retag through codes of the allocation's own tree
/// that agree on `W` and `T`: related.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_cnb_newcode_i(s1c: KState, s1k: KState, cc: u8, ck: u8, g: Retag, chc: u8)
    requires
        cc <= 0xCDu8 && ck <= 0xCDu8,
        ktree_of(s1c, cc) == 0 && ktree_of(s1k, ck) == 0,
        kbelow(cc) & 3u8 == kbelow(ck) & 3u8,
        kbelow(ck) == kbelow(cc) & kmk(s1k),
        !s1c.w.chosen ==> !s1k.w.chosen,
        !s1c.t.chosen ==> !s1k.t.chosen,
        forall|j: int| 2 <= j < 6 && #[trigger] kslot(s1k, j).chosen ==> kslot(s1c, j).chosen,
        kanc_closed(s1c) && kanc_closed(s1k),
        cnamed(s1c, cc, 0u8) && cnamed(s1k, ck, 0u8),
    ensures
        ccode_rel(cnb_state(s1c, cc, g, chc), cnb_tag(s1c, cc, g, chc), cnb_state(s1k, ck, g,
            cchoice_w(s1c, cc, g, chc)), cnb_tag(s1k, ck, g, cchoice_w(s1c, cc, g, chc))),
{
    hide(knb_plan);
    hide(knb_state);
    hide(knb_tag);
    hide(kown_w);
    hide(kown_t);
    hide(cnamed);
    hide(ktree_of);
    hide(cchoice_w);
    let chk = cchoice_w(s1c, cc, g, chc);
    let pc = cnb_plan(s1c, cc, g, chc);
    let pk = cnb_plan(s1k, ck, g, chk);
    let tc = cnb_tag(s1c, cc, g, chc);
    let tk = cnb_tag(s1k, ck, g, chk);
    let s2c = cnb_state(s1c, cc, g, chc);
    let s2k = cnb_state(s1k, ck, g, chk);
    lemma_cnb_wt_i(s1c, s1k, cc, ck, g, chc);
    lemma_cnb_tag_main(s1c, cc, g, chc);
    lemma_cnb_tag_main(s1k, ck, g, chk);
    lemma_cnb_named_main(s1c, cc, g, chc);
    lemma_cnb_named_main(s1k, ck, g, chk);
    lemma_cnb_own_main(s1c, cc, g, chc);
    lemma_cnb_own_main(s1k, ck, g, chk);
    lemma_cnb_main(s1c, cc, g, chc);
    lemma_cnb_main(s1k, ck, g, chk);
    lemma_cnb_picked_mk(s1c, s1k, cc, ck, g, chc);
    assert(kbelow(tk) & 3u8 == kbelow(tc) & 3u8);
    let mk = kmk(s1k);
    let bc = kbelow(cc);
    let bk = kbelow(ck);
    let mc = pc.picked;
    let mkk = pk.picked;
    assert(kbelow(tk) == bk | mkk && kbelow(tc) == bc | mc);
    assert((bc | mc) & mk == bk | mkk) by (bit_vector)
        requires
            bk == bc & mk,
            mkk == mc & mk,
    ;
    assert(kbelow(tk) == kbelow(tc) & kmk(s2k));
    lemma_m6_bit6(pk.pick_w, pk.pick_t, pk.pick_e1, pk.pick_e2, pk.pick_e3, pk.pick_e4);
    assert(0x40u8 <= tk < 0x80u8 ==> kown_w(s2k, tk) || kown_t(s2k, tk));
}

// =============================================================================================
// The old tags' codes
// =============================================================================================

/// `s2` keeps the filled slots of `s1` in place, and a slot it fills names itself.
pub open spec fn kfill_ok(s1: KState, s2: KState) -> bool {
    &&& forall|j: int|
        0 <= j < 6 && #[trigger] kslot(s1, j).chosen ==> kslot(s2, j).chosen && kslot(s2, j).anc
            == kslot(s1, j).anc && kslot(s2, j).tree == kslot(s1, j).tree
    &&& forall|j: int|
        0 <= j < 6 && !kslot(s1, j).chosen && #[trigger] kslot(s2, j).chosen ==> kslot(s2, j).anc
            & kbit(j) != 0u8
    &&& s2.tree_count == s1.tree_count
}

/// A retag that starts no tree keeps the filled slots in place.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_cnb_fill_ok(s1: KState, c: u8, g: Retag, chn: u8)
    requires
        !cnb_plan(s1, c, g, chn).grow,
    ensures
        kfill_ok(s1, cnb_state(s1, c, g, chn)),
{
    hide(knb_plan);
    hide(knb_state);
    let pl = cnb_plan(s1, c, g, chn);
    let s2 = cnb_state(s1, c, g, chn);
    assert(pl.anc == pl.below | pl.picked) by {
        reveal(knb_plan);
    }
    assert forall|j: int| 0 <= j < 6 && #[trigger] kslot(s1, j).chosen implies kslot(s2, j).chosen
        && kslot(s2, j).anc == kslot(s1, j).anc && kslot(s2, j).tree == kslot(s1, j).tree by {
        lemma_cnb_picks(s1, c, g, chn, j, j);
        lemma_knb_slot_j(s1, c, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
            g.is_strong, chn, true, j);
        reveal(fill_fn);
    }
    assert forall|j: int| 0 <= j < 6 && !kslot(s1, j).chosen && #[trigger] kslot(s2, j).chosen
        implies kslot(s2, j).anc & kbit(j) != 0u8 by {
        lemma_cnb_picks(s1, c, g, chn, j, j);
        lemma_knb_slot_j(s1, c, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
            g.is_strong, chn, true, j);
        reveal(fill_fn);
        let bl = pl.below;
        let m = pl.picked;
        let bj = kbit(j);
        assert(m & bj != 0u8 ==> (bl | m) & bj != 0u8) by (bit_vector);
    }
    assert(s2.tree_count == s1.tree_count) by {
        reveal(knb_state);
    }
}

/// A code that names only filled slots keeps its tree, and is the own reference of the same
/// slots, after the slots move as `kfill_ok` allows.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_code_fill(s1: KState, s2: KState, c: u8)
    requires
        kfill_ok(s1, s2),
        c <= 0xCDu8,
        forall|j: int| 0 <= j < 6 && (kbelow(c) & #[trigger] kbit(j)) != 0u8 ==> kslot(s1, j).chosen,
    ensures
        ktree_of(s2, c) == ktree_of(s1, c),
        kown_w(s2, c) == kown_w(s1, c),
        kown_t(s2, c) == kown_t(s1, c),
        forall|j: int| 0 <= j < 6 && (kbelow(c) & #[trigger] kbit(j)) != 0u8 ==> kslot(s2, j).chosen
            && kslot(s2, j).tree == kslot(s1, j).tree,
{
    hide(kslot_of);
    let b = kbelow(c);
    assert(b < 64) by {
        assert(c & 63u8 < 64u8) by (bit_vector);
    }
    assert forall|j: int| 0 <= j < 6 && (b & #[trigger] kbit(j)) != 0u8 implies kslot(s2, j).chosen
        && kslot(s2, j).tree == kslot(s1, j).tree by {
        assert(kslot(s1, j).chosen);
    }
    if c < 0xC0u8 && c & 63u8 != 0u8 {
        assert(b == c & 63u8);
        lemma_kslot_tree_same(s1, s2, b);
    }
    assert(kbit(0) == 1u8 && kbit(1) == 2u8);
    // `W` (`T`) holds the code's own tag in `s2` exactly when it does in `s1`.
    assert forall|j: int| 0 <= j < 2 implies (kslot(s2, j).chosen && kslot(s2, j).anc == b) == (
        kslot(s1, j).chosen && kslot(s1, j).anc == b) by {
        if !kslot(s1, j).chosen && kslot(s2, j).chosen {
            let x = kslot(s2, j).anc;
            let bj = kbit(j);
            assert(x & bj != 0u8);
            if x == b {
                assert(b & bj != 0u8);
                assert(kslot(s1, j).chosen);
            }
        }
    }
    assert((kslot_of(s2, b) & 1u8 != 0u8) == (kslot_of(s1, b) & 1u8 != 0u8) && (kslot_of(s2, b)
        & 2u8 != 0u8) == (kslot_of(s1, b) & 2u8 != 0u8)) by {
        reveal(kslot_of);
        lemma_m6_bit6(s2.w.chosen && s2.w.anc == b, s2.t.chosen && s2.t.anc == b, s2.e1.chosen
            && s2.e1.anc == b, s2.e2.chosen && s2.e2.anc == b, s2.e3.chosen && s2.e3.anc == b,
            s2.e4.chosen && s2.e4.anc == b);
        lemma_m6_bit6(s1.w.chosen && s1.w.anc == b, s1.t.chosen && s1.t.anc == b, s1.e1.chosen
            && s1.e1.anc == b, s1.e2.chosen && s1.e2.anc == b, s1.e3.chosen && s1.e3.anc == b,
            s1.e4.chosen && s1.e4.anc == b);
        assert(kslot(s2, 0) == s2.w && kslot(s1, 0) == s1.w && kslot(s2, 1) == s2.t && kslot(s1, 1)
            == s1.t);
    }
}

/// An old tag's codes keep their relation through the two runs' fills.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_ccode_rel_fill(s1c: KState, s2c: KState, s1k: KState, s2k: KState, cc: u8,
    ck: u8)
    requires
        ccode_rel(s1c, cc, s1k, ck),
        kfill_ok(s1c, s2c),
        kfill_ok(s1k, s2k),
        cc <= 0xCDu8 ==> forall|j: int|
            0 <= j < 6 && (kbelow(cc) & #[trigger] kbit(j)) != 0u8 ==> kslot(s1c, j).chosen,
        forall|j: int| 2 <= j < 6 ==> #[trigger] kslot(s2k, j).chosen == kslot(s1k, j).chosen,
    ensures
        ccode_rel(s2c, cc, s2k, ck),
{
    hide(kfill_ok);
    hide(kown_w);
    hide(kown_t);
    hide(ktree_of);
    hide(kmk);
    lemma_kmk_same(s1k, s2k);
    if ck != WATCHED_UNKNOWN_TAG {
        let tr = ktree_of(s1c, cc);
        assert(cnamed(s1k, ck, tr));
        lemma_code_fill(s1c, s2c, cc);
        lemma_code_fill(s1k, s2k, ck);
        assert(s2c.tree_count == s1c.tree_count) by {
            reveal(kfill_ok);
        }
        assert(cnamed(s2k, ck, tr));
    }
}

// =============================================================================================
// The slots after a retag through a tag the check knows
// =============================================================================================

/// Slot `W` or `T` filled alike in the two runs, or by neither.
pub proof fn lemma_crel_vw_fill(x: WatchedSlot, y: WatchedSlot, pick: bool, ancc: u8, anck: u8,
    tree: u8, covers: bool, interior: bool, is_shared: bool, is_protected: bool, is_strong: bool,
    awc: bool, awk: bool, live: bool, live2: bool, hc: nat, hk: nat, n: nat)
    requires
        crel_vw(x, y, live, hc, hk),
        pick ==> live2 && ancc & 3u8 == anck & 3u8,
        !pick && x.chosen ==> live2 == live,
    ensures
        crel_vw(fill_fn(x, pick, ancc, tree, covers, interior, is_shared, is_protected, is_strong,
            awc), fill_fn(y, pick, anck, tree, covers, interior, is_shared, is_protected, is_strong,
            awk), live2, if pick { n } else { hc }, if pick { n } else { hk }),
{
    reveal(fill_fn);
}

/// An exposure slot the instance may fill, which the check does not.
pub proof fn lemma_crel_ew_fill(x: WatchedSlot, y: WatchedSlot, pick: bool, ancc: u8, anck: u8,
    tree: u8, tk: u8, cvc: bool, inc: bool, shc: bool, prc: bool, cvk: bool, ink: bool, shk: bool,
    prk: bool, is_strong: bool, awc: bool, awk: bool, live: bool, live2: bool, hc: nat, hk: nat,
    n: nat)
    requires
        crel_ew(x, y, live, hc, hk),
        pick ==> tree == 0u8 && !x.chosen,
        !pick && x.chosen ==> live2 == live,
    ensures
        crel_ew(fill_fn(x, pick, ancc, tree, cvc, inc, shc, prc, is_strong, awc), fill_fn(y, false,
            anck, tk, cvk, ink, shk, prk, is_strong, awk), live2, if pick { n } else { hc }, hk),
        fill_fn(y, false, anck, tk, cvk, ink, shk, prk, is_strong, awk).chosen == y.chosen,
        y.chosen ==> x.chosen && !pick,
{
    reveal(fill_fn);
}

/// Code `c` names only filled slots of `s`.
pub open spec fn knames_chosen(s: KState, c: u8) -> bool {
    forall|j: int| 0 <= j < 6 && (kbelow(c) & #[trigger] kbit(j)) != 0u8 ==> kslot(s, j).chosen
}

/// The new states and drivers of the two runs after a retag through tag `q0`, which the check
/// knows.
pub open spec fn cfill_c(dc1: XDrv, c: u8, q0: nat, g: Retag, chc: u8) -> XDrv {
    cnew(chc, dc1, c, TPtr::Tag(q0), g, dc1.s)
}

pub open spec fn cfill_k(dc1: XDrv, dk1: XDrv, c: u8, ck: u8, q0: nat, g: Retag, chc: u8) -> XDrv {
    cnew(cchoice_w(dc1.s, c, g, chc), dk1, ck, TPtr::Tag(q0), g, dk1.s)
}

/// What the slot lemmas of a retag through tag `q0` need: the two runs after the read, related;
/// the instance's codes name filled slots; the parent's codes of the allocation's own tree.
pub open spec fn cfill_pre(b: AbsState, dc1: XDrv, dk1: XDrv, c: u8, ck: u8, q0: nat) -> bool {
    &&& crel_i(b, dc1, dk1)
    &&& ti(b)
    &&& dc1.tags.len() == b.count && dc1.hold.len() == 6
    &&& q0 < b.count
    &&& c == dc1.tags[q0 as int] && ck == dk1.tags[q0 as int]
    &&& c <= 0xCDu8 && ck != WATCHED_UNKNOWN_TAG
    &&& ktree_of(dc1.s, c) == 0
    &&& kanc_closed(dc1.s)
    &&& cnamed(dc1.s, c, 0u8)
    &&& forall|q: int|
        0 <= q < b.count && dc1.tags[q] <= 0xCDu8 ==> #[trigger] knames_chosen(dc1.s, dc1.tags[q])
    &&& forall|j: int| 0 <= j < 6 && #[trigger] kslot(dc1.s, j).chosen ==> dc1.hold[j] < b.count
}

/// What `cfill_pre` gives of the check's parent code.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_cfill_pre_get(b: AbsState, dc1: XDrv, dk1: XDrv, c: u8, ck: u8, q0: nat)
    requires
        cfill_pre(b, dc1, dk1, c, ck, q0),
    ensures
        ck <= 0xCDu8,
        ktree_of(dk1.s, ck) == 0,
        kbelow(c) & 3u8 == kbelow(ck) & 3u8,
        cnamed(dk1.s, ck, 0u8),
        kanc_closed(dk1.s),
        clive(dk1, q0),
        dk1.tags.len() == dc1.tags.len(),
        !dc1.s.w.chosen ==> !dk1.s.w.chosen,
        !dc1.s.t.chosen ==> !dk1.s.t.chosen,
        !dk1.s.lost == !dc1.s.lost,
        kbelow(ck) == kbelow(c) & kmk(dk1.s),
        forall|j: int| 2 <= j < 6 && #[trigger] kslot(dk1.s, j).chosen ==> kslot(dc1.s, j).chosen,
{
    hide(ccode_rel);
    hide(crel_vw);
    lemma_ci_get(b, dc1, dk1, q0);
    reveal(ccode_rel);
    assert(crel_slotw(dc1, dk1, 0) && crel_slotw(dc1, dk1, 1));
    reveal(crel_vw);
    assert(kslot(dc1.s, 0) == dc1.s.w && kslot(dk1.s, 0) == dk1.s.w);
    assert(kslot(dc1.s, 1) == dc1.s.t && kslot(dk1.s, 1) == dk1.s.t);
    assert forall|j: int| 2 <= j < 6 && #[trigger] kslot(dk1.s, j).chosen implies kslot(dc1.s,
        j).chosen by {
        assert(crel_eslotw(dc1, dk1, j));
    }
}

/// Slot `W` or `T` after a retag through a tag the check knows.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_cfill_wt(b: AbsState, dc1: XDrv, dk1: XDrv, c: u8, ck: u8, q0: nat, g: Retag,
    chc: u8, j: int)
    requires
        cfill_pre(b, dc1, dk1, c, ck, q0),
        0 <= j < 2,
    ensures
        crel_slotw(cfill_c(dc1, c, q0, g, chc), cfill_k(dc1, dk1, c, ck, q0, g, chc), j),
{
    hide(crel_vw);
    hide(ksim_w);
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(cchoice_w);
    hide(cnew);
    hide(crel_i);
    hide(clive);
    hide(cfill_pre);
    let p = TPtr::Tag(q0);
    let chk = cchoice_w(dc1.s, c, g, chc);
    let dc2 = cfill_c(dc1, c, q0, g, chc);
    let dk2 = cfill_k(dc1, dk1, c, ck, q0, g, chc);
    lemma_cfill_pre_get(b, dc1, dk1, c, ck, q0);
    assert(crel_i(b, dc1, dk1) && ti(b) && q0 < b.count && dc1.tags.len() == b.count && c
        <= 0xCDu8 && ktree_of(dc1.s, c) == 0 && dc1.hold.len() == 6) by {
        reveal(cfill_pre);
    }
    assert(kslot(dc1.s, j).chosen ==> dc1.hold[j] < b.count) by {
        reveal(cfill_pre);
    }
    lemma_ci_get(b, dc1, dk1, 0);
    lemma_cnew_parts(chc, dc1, c, p, g, dc1.s);
    lemma_cnew_parts(chk, dk1, ck, p, g, dk1.s);
    let pc = cnb_plan(dc1.s, c, g, chc);
    let pk = cnb_plan(dk1.s, ck, g, chk);
    lemma_cnb_wt_i(dc1.s, dk1.s, c, ck, g, chc);
    lemma_cnb_main(dc1.s, c, g, chc);
    lemma_cnb_main(dk1.s, ck, g, chk);
    lemma_cnb_tag_main(dk1.s, ck, g, chk);
    lemma_knb_slot_j(dc1.s, c, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        g.is_strong, chc, true, j);
    lemma_knb_slot_j(dk1.s, ck, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        g.is_strong, chk, true, j);
    assert(kpick(pk, j) == kpick(pc, j));
    assert(xadds(dc1, p, g) && xadds(dk1, p, g));
    let n = dc1.tags.len() as nat;
    let tk = cnb_tag(dk1.s, ck, g, chk);
    assert(dk2.tags == dk1.tags.push(tk));
    let x = kslot(dc1.s, j);
    let y = kslot(dk1.s, j);
    let live = clive(dk1, dc1.hold[j]);
    assert(crel_vw(x, y, live, dc1.hold[j], dk1.hold[j])) by {
        assert(crel_slotw(dc1, dk1, 0) && crel_slotw(dc1, dk1, 1));
        assert(j == 0 || j == 1);
    }
    let pick = kpick(pc, j);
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
            assert(h == dc1.hold[j]);
            assert(dc1.hold[j] < n);
            assert(dk2.tags[dc1.hold[j] as int] == dk1.tags[dc1.hold[j] as int]);
        }
    }
    lemma_crel_vw_fill(x, y, pick, pc.anc, pk.anc, pc.tree, g.covers && !pc.is_cell, pc.interior,
        g.is_shared && !pc.is_cell, g.is_protected && !pc.is_cell, g.is_strong, dc1.s.any_write,
        dk1.s.any_write, live, live2, dc1.hold[j], dk1.hold[j], n);
}

/// The ancestors of `W` or `T` on the check's slots after a retag through a tag the check knows.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_cfill_wt_anc(b: AbsState, dc1: XDrv, dk1: XDrv, c: u8, ck: u8, q0: nat,
    g: Retag, chc: u8, j: int)
    requires
        cfill_pre(b, dc1, dk1, c, ck, q0),
        0 <= j < 2,
    ensures
        kslot(cfill_k(dc1, dk1, c, ck, q0, g, chc).s, j).chosen ==> kslot(cfill_k(dc1, dk1, c, ck,
            q0, g, chc).s, j).anc == kslot(cfill_c(dc1, c, q0, g, chc).s, j).anc & kmk(cfill_k(dc1,
            dk1, c, ck, q0, g, chc).s),
{
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(cchoice_w);
    hide(cnew);
    hide(crel_i);
    hide(clive);
    hide(cfill_pre);
    hide(cfill_c);
    hide(cfill_k);
    hide(kmk);
    let chk = cchoice_w(dc1.s, c, g, chc);
    let pc = cnb_plan(dc1.s, c, g, chc);
    let pk = cnb_plan(dk1.s, ck, g, chk);
    let dc2 = cfill_c(dc1, c, q0, g, chc);
    let dk2 = cfill_k(dc1, dk1, c, ck, q0, g, chc);
    lemma_cfill_parts(b, dc1, dk1, c, ck, q0, g, chc, j);
    lemma_cfill_pre_get(b, dc1, dk1, c, ck, q0);
    assert(crel_i(b, dc1, dk1) && c <= 0xCDu8 && ktree_of(dc1.s, c) == 0) by {
        reveal(cfill_pre);
    }
    lemma_ci_get(b, dc1, dk1, 0);
    lemma_cnb_picked_mk(dc1.s, dk1.s, c, ck, g, chc);
    lemma_cnb_main(dc1.s, c, g, chc);
    lemma_cnb_main(dk1.s, ck, g, chk);
    assert(dk2.s == cnb_state(dk1.s, ck, g, chk)) by {
        reveal(cfill_k);
        reveal(cnew);
    }
    let mk = kmk(dk1.s);
    reveal(fill_fn);
    if kpick(pc, j) {
        let bc = kbelow(c);
        let bk = kbelow(ck);
        let mc = pc.picked;
        let mkk = pk.picked;
        assert(pc.anc == bc | mc && pk.anc == bk | mkk);
        assert((bc | mc) & mk == bk | mkk) by (bit_vector)
            requires
                bk == bc & mk,
                mkk == mc & mk,
        ;
    } else if kslot(dk1.s, j).chosen {
        assert(kslot(dk1.s, j).anc == kslot(dc1.s, j).anc & mk);
    }
}

/// Slot `j` of the two runs after a retag through a tag the check knows.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_cfill_parts(b: AbsState, dc1: XDrv, dk1: XDrv, c: u8, ck: u8, q0: nat,
    g: Retag, chc: u8, j: int)
    requires
        cfill_pre(b, dc1, dk1, c, ck, q0),
        0 <= j < 6,
    ensures
        ({
            let chk = cchoice_w(dc1.s, c, g, chc);
            let pc = cnb_plan(dc1.s, c, g, chc);
            let pk = cnb_plan(dk1.s, ck, g, chk);
            let dc2 = cfill_c(dc1, c, q0, g, chc);
            let dk2 = cfill_k(dc1, dk1, c, ck, q0, g, chc);
            let n = dc1.tags.len() as nat;
            &&& kslot(dc2.s, j) == fill_fn(kslot(dc1.s, j), kpick(pc, j), pc.anc, pc.tree, g.covers
                && !pc.is_cell, pc.interior, g.is_shared && !pc.is_cell, g.is_protected
                && !pc.is_cell, g.is_strong, dc1.s.any_write)
            &&& kslot(dk2.s, j) == fill_fn(kslot(dk1.s, j), kpick(pk, j), pk.anc, pk.tree, g.covers
                && !pk.is_cell, pk.interior, g.is_shared && !pk.is_cell, g.is_protected
                && !pk.is_cell, g.is_strong, dk1.s.any_write)
            &&& dc2.hold[j] == (if kpick(pc, j) { n } else { dc1.hold[j] })
            &&& dk2.hold[j] == (if kpick(pk, j) { n } else { dk1.hold[j] })
            &&& kpick(pk, j) == (j < 2 && kpick(pc, j))
            &&& kpick(pc, j) ==> !kslot(dc1.s, j).chosen
            &&& pc.tree == 0u8 && pk.tree == 0u8 && pk.is_cell == pc.is_cell && pk.interior
                == pc.interior
            &&& pc.anc & 3u8 == pk.anc & 3u8
            &&& clive(dk2, n)
            &&& kslot(dc1.s, j).chosen ==> dc1.hold[j] < n && clive(dk2, dc1.hold[j]) == clive(dk1,
                dc1.hold[j])
            &&& n == b.count
        }),
{
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(cchoice_w);
    hide(cnew);
    hide(crel_i);
    hide(clive);
    hide(cfill_pre);
    let p = TPtr::Tag(q0);
    let chk = cchoice_w(dc1.s, c, g, chc);
    let dc2 = cfill_c(dc1, c, q0, g, chc);
    let dk2 = cfill_k(dc1, dk1, c, ck, q0, g, chc);
    lemma_cfill_pre_get(b, dc1, dk1, c, ck, q0);
    assert(ti(b) && q0 < b.count && dc1.tags.len() == b.count && c <= 0xCDu8 && ktree_of(dc1.s, c)
        == 0 && dc1.hold.len() == 6) by {
        reveal(cfill_pre);
    }
    assert(kslot(dc1.s, j).chosen ==> dc1.hold[j] < b.count) by {
        reveal(cfill_pre);
    }
    lemma_cnew_parts(chc, dc1, c, p, g, dc1.s);
    lemma_cnew_parts(chk, dk1, ck, p, g, dk1.s);
    let pc = cnb_plan(dc1.s, c, g, chc);
    let pk = cnb_plan(dk1.s, ck, g, chk);
    lemma_cnb_wt_i(dc1.s, dk1.s, c, ck, g, chc);
    lemma_cnb_main(dc1.s, c, g, chc);
    lemma_cnb_main(dk1.s, ck, g, chk);
    lemma_cnb_tag_main(dk1.s, ck, g, chk);
    lemma_cnb_picks(dc1.s, c, g, chc, j, j);
    lemma_knb_slot_j(dc1.s, c, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        g.is_strong, chc, true, j);
    lemma_knb_slot_j(dk1.s, ck, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        g.is_strong, chk, true, j);
    assert(xadds(dc1, p, g) && xadds(dk1, p, g));
    let n = dc1.tags.len() as nat;
    let tk = cnb_tag(dk1.s, ck, g, chk);
    assert(dk2.tags == dk1.tags.push(tk));
    assert(clive(dk2, n)) by {
        reveal(clive);
        assert(dk2.tags[n as int] == tk);
    }
    if kslot(dc1.s, j).chosen {
        let h = dc1.hold[j];
        assert(clive(dk2, h) == clive(dk1, h)) by {
            reveal(clive);
            assert(dk2.tags[h as int] == dk1.tags[h as int]);
        }
    }
}

/// An exposure slot after a retag through a tag the check knows: related, and a slot the check
/// holds is one neither run fills.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cfill_e(b: AbsState, dc1: XDrv, dk1: XDrv, c: u8, ck: u8, q0: nat, g: Retag,
    chc: u8, j: int)
    requires
        cfill_pre(b, dc1, dk1, c, ck, q0),
        2 <= j < 6,
    ensures
        crel_eslotw(cfill_c(dc1, c, q0, g, chc), cfill_k(dc1, dk1, c, ck, q0, g, chc), j),
        kslot(cfill_k(dc1, dk1, c, ck, q0, g, chc).s, j).chosen ==> kslot(dk1.s, j).chosen
            && kslot(dc1.s, j).chosen && !kpick(cnb_plan(dc1.s, c, g, chc), j) && !kpick(cnb_plan(
            dk1.s, ck, g, cchoice_w(dc1.s, c, g, chc)), j),
{
    hide(crel_ew);
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(cchoice_w);
    hide(cnew);
    hide(crel_i);
    hide(clive);
    hide(cfill_pre);
    hide(cfill_c);
    hide(cfill_k);
    let chk = cchoice_w(dc1.s, c, g, chc);
    let pc = cnb_plan(dc1.s, c, g, chc);
    let pk = cnb_plan(dk1.s, ck, g, chk);
    let dc2 = cfill_c(dc1, c, q0, g, chc);
    let dk2 = cfill_k(dc1, dk1, c, ck, q0, g, chc);
    let n = dc1.tags.len() as nat;
    lemma_cfill_parts(b, dc1, dk1, c, ck, q0, g, chc, j);
    assert(crel_i(b, dc1, dk1)) by {
        reveal(cfill_pre);
    }
    lemma_ci_get(b, dc1, dk1, 0);
    let x = kslot(dc1.s, j);
    let y = kslot(dk1.s, j);
    let pick = kpick(pc, j);
    let live = clive(dk1, dc1.hold[j]);
    let live2 = clive(dk2, dc2.hold[j]);
    assert(crel_eslotw(dc1, dk1, j));
    assert(crel_ew(x, y, live, dc1.hold[j], dk1.hold[j]));
    assert(!pick && x.chosen ==> live2 == live);
    assert(!kpick(pk, j));
    lemma_crel_ew_fill(x, y, pick, pc.anc, pk.anc, pc.tree, pk.tree, g.covers && !pc.is_cell,
        pc.interior, g.is_shared && !pc.is_cell, g.is_protected && !pc.is_cell, g.covers
        && !pk.is_cell, pk.interior, g.is_shared && !pk.is_cell, g.is_protected && !pk.is_cell,
        g.is_strong, dc1.s.any_write, dk1.s.any_write, live, live2, dc1.hold[j], dk1.hold[j], n);
}

/// A slot of the instance whose tag the check does not know still holds a tag of the
/// allocation's own tree after a retag through a tag the check knows.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cfill_dead(b: AbsState, dc1: XDrv, dk1: XDrv, c: u8, ck: u8, q0: nat,
    g: Retag, chc: u8, j: int)
    requires
        cfill_pre(b, dc1, dk1, c, ck, q0),
        0 <= j < 6,
    ensures
        cdead_main(cfill_c(dc1, c, q0, g, chc), cfill_k(dc1, dk1, c, ck, q0, g, chc), j),
{
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(cchoice_w);
    hide(cnew);
    hide(crel_i);
    hide(clive);
    hide(cfill_pre);
    hide(cfill_c);
    hide(cfill_k);
    hide(cdead_main);
    lemma_cfill_parts(b, dc1, dk1, c, ck, q0, g, chc, j);
    assert(crel_i(b, dc1, dk1)) by {
        reveal(cfill_pre);
    }
    lemma_ci_get(b, dc1, dk1, 0);
    assert(cdead_main(dc1, dk1, j));
    reveal(fill_fn);
    reveal(cdead_main);
}

/// The codes after a retag through a tag the check knows.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_cfill_codes(b: AbsState, dc1: XDrv, dk1: XDrv, c: u8, ck: u8, q0: nat,
    g: Retag, chc: u8)
    requires
        cfill_pre(b, dc1, dk1, c, ck, q0),
    ensures
        ({
            let dc2 = cfill_c(dc1, c, q0, g, chc);
            let dk2 = cfill_k(dc1, dk1, c, ck, q0, g, chc);
            &&& dk2.tags.len() == dc2.tags.len()
            &&& dc2.tags.len() == b.count + 1
            &&& forall|q: int|
                0 <= q < dk2.tags.len() ==> #[trigger] ccode_rel(dc2.s, dc2.tags[q], dk2.s,
                    dk2.tags[q])
        }),
{
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(cchoice_w);
    hide(cnew);
    hide(crel_i);
    hide(cfill_pre);
    hide(ccode_rel);
    hide(kfill_ok);
    hide(knames_chosen);
    let p = TPtr::Tag(q0);
    let chk = cchoice_w(dc1.s, c, g, chc);
    let dc2 = cfill_c(dc1, c, q0, g, chc);
    let dk2 = cfill_k(dc1, dk1, c, ck, q0, g, chc);
    let n = dc1.tags.len() as nat;
    lemma_cfill_pre_get(b, dc1, dk1, c, ck, q0);
    assert(crel_i(b, dc1, dk1) && q0 < b.count && dc1.tags.len() == b.count && c <= 0xCDu8
        && ktree_of(dc1.s, c) == 0 && kanc_closed(dc1.s) && cnamed(dc1.s, c, 0u8)) by {
        reveal(cfill_pre);
    }
    lemma_cnew_parts(chc, dc1, c, p, g, dc1.s);
    lemma_cnew_parts(chk, dk1, ck, p, g, dk1.s);
    assert(xadds(dc1, p, g) && xadds(dk1, p, g));
    let tc = cnb_tag(dc1.s, c, g, chc);
    let tk = cnb_tag(dk1.s, ck, g, chk);
    assert(dc2.tags == dc1.tags.push(tc) && dk2.tags == dk1.tags.push(tk));
    lemma_cnb_main(dc1.s, c, g, chc);
    lemma_cnb_main(dk1.s, ck, g, chk);
    lemma_cnb_fill_ok(dc1.s, c, g, chc);
    lemma_cnb_fill_ok(dk1.s, ck, g, chk);
    lemma_cnb_picked_mk(dc1.s, dk1.s, c, ck, g, chc);
    assert(dk2.s == cnb_state(dk1.s, ck, g, chk) && dc2.s == cnb_state(dc1.s, c, g, chc));
    assert forall|q: int| 0 <= q < dk2.tags.len() implies #[trigger] ccode_rel(dc2.s, dc2.tags[q],
        dk2.s, dk2.tags[q]) by {
        if q < n {
            lemma_ci_get(b, dc1, dk1, q as nat);
            assert(dc2.tags[q] == dc1.tags[q] && dk2.tags[q] == dk1.tags[q]);
            assert(dc1.tags[q] <= 0xCDu8 ==> knames_chosen(dc1.s, dc1.tags[q])) by {
                reveal(cfill_pre);
            }
            reveal(knames_chosen);
            lemma_ccode_rel_fill(dc1.s, dc2.s, dk1.s, dk2.s, dc1.tags[q], dk1.tags[q]);
        } else {
            assert(q == n);
            lemma_cnb_newcode_i(dc1.s, dk1.s, c, ck, g, chc);
        }
    }
}

/// The tags after a retag through a tag the check knows, and the ancestors of the tags it knows.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cfill_tags(b: AbsState, dc1: XDrv, dk1: XDrv, c: u8, ck: u8, q0: nat,
    g: Retag, chc: u8)
    requires
        cfill_pre(b, dc1, dk1, c, ck, q0),
    ensures
        ({
            let dk2 = cfill_k(dc1, dk1, c, ck, q0, g, chc);
            let a2 = tree_new_tag(b, TPtr::Tag(q0), g);
            &&& a2.count == b.count + 1
            &&& canc_kept(b, a2)
            &&& forall|q: nat, j: int|
                #![trigger kslot(cfill_c(dc1, c, q0, g, chc).s, j), a2.nodes[q].ancestors.contains(
                    cfill_c(dc1, c, q0, g, chc).hold[j])]
                q < a2.count && 0 <= j < 6 && clive(dk2, q) && kslot(cfill_c(dc1, c, q0, g, chc).s,
                    j).chosen && a2.nodes[q].ancestors.contains(cfill_c(dc1, c, q0, g, chc).hold[j])
                    ==> clive(dk2, cfill_c(dc1, c, q0, g, chc).hold[j])
        }),
{
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(cchoice_w);
    hide(cnew);
    hide(crel_i);
    hide(cfill_pre);
    let p = TPtr::Tag(q0);
    let chk = cchoice_w(dc1.s, c, g, chc);
    let dk2 = cfill_k(dc1, dk1, c, ck, q0, g, chc);
    let a2 = tree_new_tag(b, p, g);
    let n = b.count;
    lemma_cfill_pre_get(b, dc1, dk1, c, ck, q0);
    assert(crel_i(b, dc1, dk1) && ti(b) && q0 < b.count && dc1.tags.len() == b.count) by {
        reveal(cfill_pre);
    }
    lemma_ci_get(b, dc1, dk1, 0);
    lemma_cnew_parts(chk, dk1, ck, p, g, dk1.s);
    assert(xadds(dk1, p, g));
    let tk = cnb_tag(dk1.s, ck, g, chk);
    assert(dk2.tags == dk1.tags.push(tk));
    lemma_new_tag_tree(b, p, g);
    assert(a2 == add_node(b, new_node(b, Some(q0), b.count, g)));
    assert(a2.count == n + 1);
    let dc2 = cfill_c(dc1, c, q0, g, chc);
    assert forall|q: nat, j: int|
        #![trigger kslot(dc2.s, j), a2.nodes[q].ancestors.contains(dc2.hold[j])]
        q < a2.count && 0 <= j < 6 && clive(dk2, q) && kslot(dc2.s, j).chosen
            && a2.nodes[q].ancestors.contains(dc2.hold[j]) implies clive(dk2, dc2.hold[j]) by {
        lemma_cfill_parts(b, dc1, dk1, c, ck, q0, g, chc, j);
        let pc = cnb_plan(dc1.s, c, g, chc);
        reveal(fill_fn);
        if kpick(pc, j) {
            assert(dc2.hold[j] == n);
        } else {
            let h = dc1.hold[j];
            assert(kslot(dc1.s, j).chosen && dc2.hold[j] == h && h < n);
            if q < n {
                assert(a2.nodes[q] == b.nodes[q]);
                assert(dk2.tags[q as int] == dk1.tags[q as int]);
                assert(clive(dk1, q));
                assert(b.nodes[q].ancestors.contains(h));
            } else {
                assert(q == n);
                assert(a2.nodes[n] == new_node(b, Some(q0), n, g));
                assert(a2.nodes[n].ancestors == b.nodes[q0].ancestors.insert(n));
                assert(b.nodes[q0].ancestors.contains(h));
                assert(clive(dk1, q0));
            }
            assert(clive(dk1, h));
            assert(dk2.tags[h as int] == dk1.tags[h as int]);
        }
    }
}

/// A slot neither run fills keeps its `Cell` bit.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_cnb_cell_keep(s1: KState, c: u8, g: Retag, chn: u8, j: int)
    requires
        0 <= j < 6,
        !kpick(cnb_plan(s1, c, g, chn), j),
    ensures
        cnb_state(s1, c, g, chn).cell & kbit(j) == s1.cell & kbit(j),
{
    hide(knb_plan);
    let pl = cnb_plan(s1, c, g, chn);
    lemma_cnb_picks(s1, c, g, chn, j, j);
    let m = pl.picked;
    let cm: u8 = if pl.is_cell { 0xFFu8 } else { 0u8 };
    let c0 = s1.cell;
    let bj = kbit(j);
    assert(cnb_state(s1, c, g, chn).cell == (m & cm) | (!m & c0));
    assert(((m & cm) | (!m & c0)) & bj == c0 & bj) by (bit_vector)
        requires
            m & bj == 0u8,
    ;
}

/// The `Cell` bits after a retag through a tag the check knows.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cfill_cells(b: AbsState, dc1: XDrv, dk1: XDrv, c: u8, ck: u8, q0: nat,
    g: Retag, chc: u8)
    requires
        cfill_pre(b, dc1, dk1, c, ck, q0),
    ensures
        ({
            let dc2 = cfill_c(dc1, c, q0, g, chc);
            let dk2 = cfill_k(dc1, dk1, c, ck, q0, g, chc);
            &&& dk2.s.cell & 3u8 == 0u8 && dc2.s.cell & 3u8 == 0u8
            &&& forall|j: int|
                2 <= j < 6 && #[trigger] kslot(dk2.s, j).chosen ==> dk2.s.cell & kbit(j)
                    == dc2.s.cell & kbit(j)
        }),
{
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(cchoice_w);
    hide(cnew);
    hide(crel_i);
    hide(cfill_pre);
    hide(cfill_c);
    hide(cfill_k);
    let p = TPtr::Tag(q0);
    let chk = cchoice_w(dc1.s, c, g, chc);
    let dc2 = cfill_c(dc1, c, q0, g, chc);
    let dk2 = cfill_k(dc1, dk1, c, ck, q0, g, chc);
    assert(crel_i(b, dc1, dk1)) by {
        reveal(cfill_pre);
    }
    lemma_ci_get(b, dc1, dk1, 0);
    assert(dc2.s == cnb_state(dc1.s, c, g, chc) && dk2.s == cnb_state(dk1.s, ck, g, chk)) by {
        reveal(cfill_c);
        reveal(cfill_k);
        reveal(cnew);
    }
    lemma_cnb_cell3(dc1.s, c, g, chc);
    lemma_cnb_cell3(dk1.s, ck, g, chk);
    assert forall|j: int| 2 <= j < 6 && #[trigger] kslot(dk2.s, j).chosen implies dk2.s.cell
        & kbit(j) == dc2.s.cell & kbit(j) by {
        lemma_cfill_e(b, dc1, dk1, c, ck, q0, g, chc, j);
        lemma_cnb_cell_keep(dc1.s, c, g, chc, j);
        lemma_cnb_cell_keep(dk1.s, ck, g, chk, j);
        assert(kslot(dk1.s, j).chosen);
    }
}

/// A retag through a code whose slots are filled keeps every filled slot's ancestors filled.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_kanc_closed_nb(s1: KState, c: u8, g: Retag, chn: u8)
    requires
        c <= 0xCDu8,
        ktree_of(s1, c) == 0,
        kanc_closed(s1),
        knames_chosen(s1, c),
    ensures
        kanc_closed(cnb_state(s1, c, g, chn)),
{
    hide(knb_plan);
    hide(knb_state);
    hide(kchosen);
    hide(kfill_ok);
    let pl = cnb_plan(s1, c, g, chn);
    let s2 = cnb_state(s1, c, g, chn);
    lemma_cnb_main(s1, c, g, chn);
    lemma_cnb_fill_ok(s1, c, g, chn);
    let ch1 = kchosen(s1);
    let ch2 = kchosen(s2);
    assert(kbit(0) == 1u8 && kbit(1) == 2u8 && kbit(2) == 4u8 && kbit(3) == 8u8 && kbit(4) == 16u8
        && kbit(5) == 32u8);
    // The filled slots stay filled.
    assert(ch1 & !ch2 == 0u8) by {
        assert forall|i: int| 0 <= i < 6 implies (ch1 & #[trigger] kbit(i) != 0u8 ==> ch2 & kbit(
            i) != 0u8) by {
            lemma_kmasks_j(s1, i);
            lemma_kmasks_j(s2, i);
            reveal(kfill_ok);
        }
        assert(ch1 < 64) by {
            reveal(kchosen);
            lemma_m6_bit6(s1.w.chosen, s1.t.chosen, s1.e1.chosen, s1.e2.chosen, s1.e3.chosen,
                s1.e4.chosen);
        }
        assert(ch1 & kbit(0) != 0u8 ==> ch2 & kbit(0) != 0u8);
        assert(ch1 & kbit(1) != 0u8 ==> ch2 & kbit(1) != 0u8);
        assert(ch1 & kbit(2) != 0u8 ==> ch2 & kbit(2) != 0u8);
        assert(ch1 & kbit(3) != 0u8 ==> ch2 & kbit(3) != 0u8);
        assert(ch1 & kbit(4) != 0u8 ==> ch2 & kbit(4) != 0u8);
        assert(ch1 & kbit(5) != 0u8 ==> ch2 & kbit(5) != 0u8);
        lemma_sub_mask(ch1, ch2);
    }
    // The parent's slots are filled.
    let bl = pl.below;
    assert(bl & !ch2 == 0u8) by {
        assert forall|i: int| 0 <= i < 6 implies (bl & #[trigger] kbit(i) != 0u8 ==> ch2 & kbit(i)
            != 0u8) by {
            lemma_kmasks_j(s1, i);
            lemma_kmasks_j(s2, i);
            reveal(kfill_ok);
        }
        assert(bl < 64) by {
            assert(c & 63u8 < 64u8) by (bit_vector);
        }
        assert(bl & kbit(0) != 0u8 ==> ch2 & kbit(0) != 0u8);
        assert(bl & kbit(1) != 0u8 ==> ch2 & kbit(1) != 0u8);
        assert(bl & kbit(2) != 0u8 ==> ch2 & kbit(2) != 0u8);
        assert(bl & kbit(3) != 0u8 ==> ch2 & kbit(3) != 0u8);
        assert(bl & kbit(4) != 0u8 ==> ch2 & kbit(4) != 0u8);
        assert(bl & kbit(5) != 0u8 ==> ch2 & kbit(5) != 0u8);
        lemma_sub_mask(bl, ch2);
    }
    assert forall|j: int| 0 <= j < 6 && #[trigger] kslot(s2, j).chosen implies kslot(s2, j).anc
        & !ch2 == 0u8 by {
        lemma_kmasks_j(s2, j);
        lemma_cnb_picks(s1, c, g, chn, j, j);
        lemma_knb_slot_j(s1, c, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
            g.is_strong, chn, true, j);
        reveal(fill_fn);
        if kslot(s1, j).chosen {
            let x = kslot(s1, j).anc;
            assert(x & !ch1 == 0u8);
            assert(x & !ch2 == 0u8) by (bit_vector)
                requires
                    x & !ch1 == 0u8,
                    ch1 & !ch2 == 0u8,
            ;
        } else {
            let m = pl.picked;
            let bj = kbit(j);
            assert(m & bj != 0u8);
            assert(ch2 & bj != 0u8);
            // `picked` is the one bit of `j`.
            assert(m == bj) by {
                lemma_m6_bit6(pl.pick_w, pl.pick_t, pl.pick_e1, pl.pick_e2, pl.pick_e3,
                    pl.pick_e4);
                assert forall|i: int| 0 <= i < 6 && i != j implies !kpick(pl, i) by {
                    lemma_cnb_picks(s1, c, g, chn, i, j);
                }
                lemma_m6_kbit(pl.pick_w, pl.pick_t, pl.pick_e1, pl.pick_e2, pl.pick_e3,
                    pl.pick_e4, j);
                if j == 0 {
                    assert(m == m6(true, false, false, false, false, false));
                } else if j == 1 {
                    assert(m == m6(false, true, false, false, false, false));
                } else if j == 2 {
                    assert(m == m6(false, false, true, false, false, false));
                } else if j == 3 {
                    assert(m == m6(false, false, false, true, false, false));
                } else if j == 4 {
                    assert(m == m6(false, false, false, false, true, false));
                } else {
                    assert(m == m6(false, false, false, false, false, true));
                }
                assert(m6(true, false, false, false, false, false) == 1u8) by (compute);
                assert(m6(false, true, false, false, false, false) == 2u8) by (compute);
                assert(m6(false, false, true, false, false, false) == 4u8) by (compute);
                assert(m6(false, false, false, true, false, false) == 8u8) by (compute);
                assert(m6(false, false, false, false, true, false) == 16u8) by (compute);
                assert(m6(false, false, false, false, false, true) == 32u8) by (compute);
            }
            assert((bl | m) & !ch2 == 0u8) by (bit_vector)
                requires
                    bl & !ch2 == 0u8,
                    m == bj,
                    ch2 & bj != 0u8,
                    bj == 1u8 || bj == 2u8 || bj == 4u8 || bj == 8u8 || bj == 16u8 || bj == 32u8,
            ;
        }
    }
}

/// The rest of `crel_i` after a retag through a tag the check knows.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cfill_rest(b: AbsState, dc1: XDrv, dk1: XDrv, c: u8, ck: u8, q0: nat,
    g: Retag, chc: u8)
    requires
        cfill_pre(b, dc1, dk1, c, ck, q0),
    ensures
        ({
            let dc2 = cfill_c(dc1, c, q0, g, chc);
            let dk2 = cfill_k(dc1, dk1, c, ck, q0, g, chc);
            &&& dk2.s.tree_count == dc2.s.tree_count && dk2.s.tree_older == dc2.s.tree_older
            &&& dk2.roots == dc2.roots
            &&& dk2.s.lost == dc2.s.lost
            &&& dk2.s.expose_slots == dc2.s.expose_slots
            &&& dk2.s.exposed_values == dc2.s.exposed_values
            &&& dk2.s.tracked_object_id == dc2.s.tracked_object_id
            &&& dk2.s.tracked_offset == dc2.s.tracked_offset
            &&& dk2.s.unknown_exposed
            &&& kanc_closed(dk2.s)
            &&& dc2.s.lost == dc1.s.lost && dc2.s.tree_count == dc1.s.tree_count
            &&& dc2.s.many_exposed == dc1.s.many_exposed && dk2.s.many_exposed == dk1.s.many_exposed
        }),
{
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(cchoice_w);
    hide(crel_i);
    hide(cfill_pre);
    let p = TPtr::Tag(q0);
    let chk = cchoice_w(dc1.s, c, g, chc);
    let dc2 = cfill_c(dc1, c, q0, g, chc);
    let dk2 = cfill_k(dc1, dk1, c, ck, q0, g, chc);
    lemma_cfill_pre_get(b, dc1, dk1, c, ck, q0);
    assert(crel_i(b, dc1, dk1) && c <= 0xCDu8 && ktree_of(dc1.s, c) == 0) by {
        reveal(cfill_pre);
    }
    lemma_ci_get(b, dc1, dk1, 0);
    lemma_cnb_main(dc1.s, c, g, chc);
    lemma_cnb_main(dk1.s, ck, g, chk);
    lemma_cnb_main_state(dc1.s, c, g, chc);
    lemma_cnb_main_state(dk1.s, ck, g, chk);
    assert(knames_chosen(dk1.s, ck));
    lemma_kanc_closed_nb(dk1.s, ck, g, chk);
}

/// The check's slots hold their own references after a retag through a tag it knows.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_cfill_owncode(b: AbsState, dc1: XDrv, dk1: XDrv, c: u8, ck: u8, q0: nat,
    g: Retag, chc: u8, j: int)
    requires
        cfill_pre(b, dc1, dk1, c, ck, q0),
        0 <= j < 6,
        kslot(cfill_k(dc1, dk1, c, ck, q0, g, chc).s, j).chosen,
    ensures
        kown_code(cfill_k(dc1, dk1, c, ck, q0, g, chc), j),
{
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(cchoice_w);
    hide(cnew);
    hide(crel_i);
    hide(cfill_pre);
    hide(cfill_k);
    let p = TPtr::Tag(q0);
    let chk = cchoice_w(dc1.s, c, g, chc);
    let pk = cnb_plan(dk1.s, ck, g, chk);
    let dk2 = cfill_k(dc1, dk1, c, ck, q0, g, chc);
    let n = dk1.tags.len() as nat;
    lemma_cfill_pre_get(b, dc1, dk1, c, ck, q0);
    assert(crel_i(b, dc1, dk1) && c <= 0xCDu8 && ktree_of(dc1.s, c) == 0 && q0 < b.count
        && dc1.tags.len() == b.count) by {
        reveal(cfill_pre);
    }
    lemma_ci_get(b, dc1, dk1, 0);
    assert(dk2 == cnew(chk, dk1, ck, p, g, dk1.s)) by {
        reveal(cfill_k);
    }
    lemma_cnew_parts(chk, dk1, ck, p, g, dk1.s);
    assert(xadds(dk1, p, g));
    let tk = cnb_tag(dk1.s, ck, g, chk);
    assert(dk2.tags == dk1.tags.push(tk));
    lemma_cnb_picks(dk1.s, ck, g, chk, j, j);
    lemma_knb_slot_j(dk1.s, ck, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        g.is_strong, chk, true, j);
    reveal(fill_fn);
    lemma_cnb_main(dk1.s, ck, g, chk);
    lemma_cnb_tag_main(dk1.s, ck, g, chk);
    if kpick(pk, j) {
        assert(dk2.hold[j] == n);
        assert(pk.picked != 0u8) by {
            lemma_cnb_picks(dk1.s, ck, g, chk, j, j);
            lemma_kbit_nonzero(pk.picked, j);
        }
        assert(tk == (0x40u8 | pk.anc));
    } else {
        assert(kslot(dk1.s, j).chosen);
        assert(kown_code(dk1, j));
        assert(dk2.hold[j] == dk1.hold[j]);
        assert(dk2.tags[dk1.hold[j] as int] == dk1.tags[dk1.hold[j] as int]);
    }
}

/// The check's slots hold their own references after a retag it makes through the unknown tag.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_cfill_u_owncode(b: AbsState, dc: XDrv, dk: XDrv, c: u8, p: TPtr, g: Retag,
    chc: u8, chk: u8, j: int)
    requires
        cfill_u_pre(b, dc, dk, c, p, g),
        0 <= j < 6,
        kslot(cfill_uk(dk, p, g, chk).s, j).chosen,
    ensures
        kown_code(cfill_uk(dk, p, g, chk), j),
{
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(cnew);
    hide(crel_i);
    hide(cfill_u_pre);
    hide(cfill_uk);
    let u = WATCHED_UNKNOWN_TAG;
    let dk2 = cfill_uk(dk, p, g, chk);
    assert(crel_i(b, dc, dk)) by {
        reveal(cfill_u_pre);
    }
    lemma_ci_get(b, dc, dk, 0);
    assert(dk2 == cnew(chk, dk, u, p, g, dk.s)) by {
        reveal(cfill_uk);
    }
    lemma_cnew_parts(chk, dk, u, p, g, dk.s);
    lemma_cnb_unknown_i(dk.s, g, chk);
    lemma_cnb_unknown_place(dk.s, g, chk);
    lemma_kplace_j(dk.s, dk2.s, j);
    lemma_cnb_picks(dk.s, u, g, chk, j, j);
    assert(kslot(dk.s, j).chosen);
    assert(kown_code(dk, j));
    assert(dk2.hold[j] == dk.hold[j]);
    if xadds(dk, p, g) {
        assert(dk2.tags == dk.tags.push(u));
        assert(dk2.tags[dk.hold[j] as int] == dk.tags[dk.hold[j] as int]);
    }
}

/// `crel_i` after a retag through a tag the check knows.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_cfill(b: AbsState, dc1: XDrv, dk1: XDrv, c: u8, ck: u8, q0: nat, g: Retag,
    chc: u8)
    requires
        cfill_pre(b, dc1, dk1, c, ck, q0),
    ensures
        crel_i(tree_new_tag(b, TPtr::Tag(q0), g), cfill_c(dc1, c, q0, g, chc), cfill_k(dc1, dk1, c,
            ck, q0, g, chc)),
{
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(cchoice_w);
    hide(cnew);
    hide(cfill_pre);
    hide(cfill_c);
    hide(cfill_k);
    hide(crel_slotw);
    hide(crel_eslotw);
    hide(cdead_main);
    hide(ccode_rel);
    hide(kanc_closed);
    hide(tree_new_tag);
    lemma_cfill_codes(b, dc1, dk1, c, ck, q0, g, chc);
    lemma_cfill_tags(b, dc1, dk1, c, ck, q0, g, chc);
    lemma_cfill_cells(b, dc1, dk1, c, ck, q0, g, chc);
    lemma_cfill_rest(b, dc1, dk1, c, ck, q0, g, chc);
    lemma_cfill_wt(b, dc1, dk1, c, ck, q0, g, chc, 0);
    lemma_cfill_wt(b, dc1, dk1, c, ck, q0, g, chc, 1);
    let dc2 = cfill_c(dc1, c, q0, g, chc);
    let dk2 = cfill_k(dc1, dk1, c, ck, q0, g, chc);
    assert forall|j: int| 0 <= j < 2 && #[trigger] kslot(dk2.s, j).chosen implies kslot(dk2.s,
        j).anc == kslot(dc2.s, j).anc & kmk(dk2.s) by {
        lemma_cfill_wt_anc(b, dc1, dk1, c, ck, q0, g, chc, j);
    }
    assert forall|j: int| 2 <= j < 6 implies #[trigger] crel_eslotw(dc2, dk2, j) by {
        lemma_cfill_e(b, dc1, dk1, c, ck, q0, g, chc, j);
    }
    assert forall|j: int| 0 <= j < 6 implies #[trigger] cdead_main(dc2, dk2, j) by {
        lemma_cfill_dead(b, dc1, dk1, c, ck, q0, g, chc, j);
    }
    assert forall|j: int| 0 <= j < 6 && #[trigger] kslot(dk2.s, j).chosen implies kown_code(dk2, j)
        by {
        lemma_cfill_owncode(b, dc1, dk1, c, ck, q0, g, chc, j);
    }
}

// =============================================================================================
// A retag through the unknown tag in the check, without a wildcard tree
// =============================================================================================

/// The plan of a retag through the unknown tag: it fills nothing, and gives the new tag the
/// unknown tag.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_cnb_unknown_i(s1: KState, g: Retag, chn: u8)
    ensures
        ({
            let pl = cnb_plan(s1, WATCHED_UNKNOWN_TAG, g, chn);
            let s2 = cnb_state(s1, WATCHED_UNKNOWN_TAG, g, chn);
            &&& !pl.grow && !pl.pick_w && !pl.pick_t && !pl.pick_e1 && !pl.pick_e2 && !pl.pick_e3
                && !pl.pick_e4
            &&& pl.picked == 0u8
            &&& pl.is_cell == new_is_cell(g)
            &&& cnb_tag(s1, WATCHED_UNKNOWN_TAG, g, chn) == WATCHED_UNKNOWN_TAG
            &&& s2.lost == s1.lost && s2.tree_count == s1.tree_count
            &&& s2.tree_older == s1.tree_older
            &&& s2.expose_slots == s1.expose_slots && s2.exposed_values == s1.exposed_values
            &&& s2.unknown_exposed == s1.unknown_exposed && s2.many_exposed == s1.many_exposed
            &&& s2.tracked_object_id == s1.tracked_object_id
            &&& s2.tracked_offset == s1.tracked_offset
            &&& s2.cell == s1.cell
        }),
{
    assert(m6(false, false, false, false, false, false) == 0u8) by (compute);
    let pl = cnb_plan(s1, WATCHED_UNKNOWN_TAG, g, chn);
    let c0 = s1.cell;
    let cm: u8 = if pl.is_cell { 0xFFu8 } else { 0u8 };
    assert((0u8 & cm) | (!0u8 & c0) == c0) by (bit_vector);
}

/// The instance's plan of a retag the check makes through the unknown tag, without a wildcard
/// tree: the new slot, if any, in the allocation's own tree.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_cnb_inst_u(s1: KState, c: u8, g: Retag, chn: u8)
    requires
        s1.tree_count == 0,
        c <= 0xCDu8 || c == WATCHED_UNKNOWN_TAG,
        c <= 0xCDu8 ==> ktree_of(s1, c) == 0,
    ensures
        ({
            let pl = cnb_plan(s1, c, g, chn);
            let s2 = cnb_state(s1, c, g, chn);
            &&& !pl.grow
            &&& pl.tree == 0u8
            &&& pl.is_cell == new_is_cell(g)
            &&& c == WATCHED_UNKNOWN_TAG ==> pl.picked == 0u8 && !pl.pick_w && !pl.pick_t
                && !pl.pick_e1 && !pl.pick_e2 && !pl.pick_e3 && !pl.pick_e4
                && cnb_tag(s1, c, g, chn) == WATCHED_UNKNOWN_TAG
            &&& s2.lost == s1.lost && s2.tree_count == s1.tree_count
            &&& s2.tree_older == s1.tree_older
            &&& s2.expose_slots == s1.expose_slots && s2.exposed_values == s1.exposed_values
            &&& s2.unknown_exposed == s1.unknown_exposed && s2.many_exposed == s1.many_exposed
            &&& s2.tracked_object_id == s1.tracked_object_id
            &&& s2.tracked_offset == s1.tracked_offset
        }),
{
    hide(knb_plan);
    hide(knb_state);
    hide(knb_tag);
    if c == WATCHED_UNKNOWN_TAG {
        lemma_cnb_unknown_i(s1, g, chn);
        assert(cnb_plan(s1, c, g, chn).tree == 0u8) by {
            reveal(knb_plan);
        }
    } else {
        lemma_cnb_main(s1, c, g, chn);
        lemma_cnb_main_state(s1, c, g, chn);
    }
}

/// What the slot lemmas of a retag the check makes through the unknown tag need: the two runs
/// related, no wildcard tree, no read.
pub open spec fn cfill_u_pre(b: AbsState, dc: XDrv, dk: XDrv, c: u8, p: TPtr, g: Retag) -> bool {
    &&& crel_i(b, dc, dk)
    &&& ti(b)
    &&& dc.tags.len() == b.count && dc.hold.len() == 6
    &&& dc.s.tree_count == 0
    &&& c == xtag(dc, p)
    &&& !(p is Int)
    &&& c <= 0xCDu8 || c == WATCHED_UNKNOWN_TAG
    &&& c <= 0xCDu8 ==> ktree_of(dc.s, c) == 0
    &&& kanc_closed(dc.s)
    &&& forall|q: int|
        0 <= q < b.count && dc.tags[q] <= 0xCDu8 ==> #[trigger] knames_chosen(dc.s, dc.tags[q])
    &&& forall|j: int| 0 <= j < 6 && #[trigger] kslot(dc.s, j).chosen ==> dc.hold[j] < b.count
    &&& !(g.covers && !new_is_cell(g))
}

pub open spec fn cfill_uc(dc: XDrv, c: u8, p: TPtr, g: Retag, chc: u8) -> XDrv {
    cnew(chc, dc, c, p, g, dc.s)
}

pub open spec fn cfill_uk(dk: XDrv, p: TPtr, g: Retag, chk: u8) -> XDrv {
    cnew(chk, dk, WATCHED_UNKNOWN_TAG, p, g, dk.s)
}

/// Slot `j` of the two runs after a retag the check makes through the unknown tag.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_cfill_u_parts(b: AbsState, dc: XDrv, dk: XDrv, c: u8, p: TPtr, g: Retag,
    chc: u8, chk: u8, j: int)
    requires
        cfill_u_pre(b, dc, dk, c, p, g),
        0 <= j < 6,
    ensures
        ({
            let pc = cnb_plan(dc.s, c, g, chc);
            let pk = cnb_plan(dk.s, WATCHED_UNKNOWN_TAG, g, chk);
            let dc2 = cfill_uc(dc, c, p, g, chc);
            let dk2 = cfill_uk(dk, p, g, chk);
            let n = dc.tags.len() as nat;
            &&& kslot(dc2.s, j) == fill_fn(kslot(dc.s, j), kpick(pc, j), pc.anc, pc.tree, g.covers
                && !pc.is_cell, pc.interior, g.is_shared && !pc.is_cell, g.is_protected
                && !pc.is_cell, g.is_strong, dc.s.any_write)
            &&& kslot(dk2.s, j) == fill_fn(kslot(dk.s, j), false, pk.anc, pk.tree, g.covers
                && !pk.is_cell, pk.interior, g.is_shared && !pk.is_cell, g.is_protected
                && !pk.is_cell, g.is_strong, dk.s.any_write)
            &&& dc2.hold[j] == (if kpick(pc, j) { n } else { dc.hold[j] })
            &&& dk2.hold[j] == dk.hold[j]
            &&& kpick(pc, j) ==> !kslot(dc.s, j).chosen && pc.tree == 0u8 && !(g.covers
                && !pc.is_cell) && !clive(dk2, n)
            &&& kslot(dc.s, j).chosen ==> dc.hold[j] < n && clive(dk2, dc.hold[j]) == clive(dk,
                dc.hold[j])
            &&& n == b.count
        }),
{
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(cnew);
    hide(crel_i);
    hide(clive);
    hide(cfill_u_pre);
    let u = WATCHED_UNKNOWN_TAG;
    let dc2 = cfill_uc(dc, c, p, g, chc);
    let dk2 = cfill_uk(dk, p, g, chk);
    assert(ti(b) && dc.tags.len() == b.count && dc.hold.len() == 6 && dc.s.tree_count == 0 && (c
        <= 0xCDu8 || c == u) && (c <= 0xCDu8 ==> ktree_of(dc.s, c) == 0) && !(g.covers
        && !new_is_cell(g)) && c == xtag(dc, p) && crel_i(b, dc, dk) && !(p is Int)) by {
        reveal(cfill_u_pre);
    }
    assert(kslot(dc.s, j).chosen ==> dc.hold[j] < b.count) by {
        reveal(cfill_u_pre);
    }
    lemma_ci_get(b, dc, dk, 0);
    lemma_cnew_parts(chc, dc, c, p, g, dc.s);
    lemma_cnew_parts(chk, dk, u, p, g, dk.s);
    let pc = cnb_plan(dc.s, c, g, chc);
    let pk = cnb_plan(dk.s, u, g, chk);
    lemma_cnb_inst_u(dc.s, c, g, chc);
    lemma_cnb_unknown_i(dk.s, g, chk);
    lemma_cnb_picks(dc.s, c, g, chc, j, j);
    lemma_knb_slot_j(dc.s, c, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        g.is_strong, chc, true, j);
    lemma_knb_slot_j(dk.s, u, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
        g.is_strong, chk, true, j);
    assert(!kpick(pk, j));
    let n = dc.tags.len() as nat;
    assert(xadds(dk, p, g) == xadds(dc, p, g));
    if kpick(pc, j) {
        assert(c != u);
        // A fill needs a known parent, so the tree creates the tag.
        assert(xadds(dc, p, g)) by {
            match p {
                TPtr::Tag(q) => {},
                TPtr::Int => {},
                TPtr::Unknown => {},
            }
        }
        assert(dk2.tags == dk.tags.push(u));
        assert(!clive(dk2, n)) by {
            reveal(clive);
        }
    }
    if kslot(dc.s, j).chosen {
        let h = dc.hold[j];
        assert(clive(dk2, h) == clive(dk, h)) by {
            reveal(clive);
            if xadds(dk, p, g) {
                assert(dk2.tags == dk.tags.push(u));
                assert(dk2.tags[h as int] == dk.tags[h as int]);
            }
        }
    }
}

/// Slot `W` or `T` after a retag the check makes through the unknown tag: a slot the instance
/// fills holds a tag the check does not know, not initialized.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cfill_u_wt(b: AbsState, dc: XDrv, dk: XDrv, c: u8, p: TPtr, g: Retag, chc: u8,
    chk: u8, j: int)
    requires
        cfill_u_pre(b, dc, dk, c, p, g),
        0 <= j < 2,
    ensures
        crel_slotw(cfill_uc(dc, c, p, g, chc), cfill_uk(dk, p, g, chk), j),
        kslot(cfill_uk(dk, p, g, chk).s, j).chosen ==> kslot(cfill_uk(dk, p, g, chk).s, j).anc
            == kslot(cfill_uc(dc, c, p, g, chc).s, j).anc & kmk(cfill_uk(dk, p, g, chk).s),
{
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(cnew);
    hide(crel_i);
    hide(clive);
    hide(cfill_u_pre);
    hide(cfill_uc);
    hide(cfill_uk);
    hide(ksim_w);
    lemma_cfill_u_parts(b, dc, dk, c, p, g, chc, chk, j);
    assert(crel_i(b, dc, dk)) by {
        reveal(cfill_u_pre);
    }
    lemma_ci_get(b, dc, dk, 0);
    assert(crel_slotw(dc, dk, j)) by {
        assert(j == 0 || j == 1);
    }
    let dk2 = cfill_uk(dk, p, g, chk);
    assert(dk2.s == cnb_state(dk.s, WATCHED_UNKNOWN_TAG, g, chk)) by {
        reveal(cfill_uk);
        reveal(cnew);
    }
    lemma_cnb_unknown_place(dk.s, g, chk);
    assert forall|i: int| 2 <= i < 6 implies #[trigger] kslot(dk2.s, i).chosen == kslot(dk.s,
        i).chosen by {
        lemma_kplace_j(dk.s, dk2.s, i);
    }
    lemma_kmk_same(dk.s, dk2.s);
    reveal(fill_fn);
    if kslot(dk.s, j).chosen {
        assert(kslot(dk.s, j).anc == kslot(dc.s, j).anc & kmk(dk.s));
        assert(kslot(dc.s, j).chosen) by {
            reveal(crel_vw);
        }
    }
}

/// An exposure slot after a retag the check makes through the unknown tag, and a slot of the
/// instance whose tag the check does not know.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cfill_u_e(b: AbsState, dc: XDrv, dk: XDrv, c: u8, p: TPtr, g: Retag, chc: u8,
    chk: u8, j: int)
    requires
        cfill_u_pre(b, dc, dk, c, p, g),
        0 <= j < 6,
    ensures
        2 <= j ==> crel_eslotw(cfill_uc(dc, c, p, g, chc), cfill_uk(dk, p, g, chk), j),
        cdead_main(cfill_uc(dc, c, p, g, chc), cfill_uk(dk, p, g, chk), j),
        kslot(cfill_uk(dk, p, g, chk).s, j).chosen ==> kslot(dk.s, j).chosen && kslot(dc.s,
            j).chosen && !kpick(cnb_plan(dc.s, c, g, chc), j),
{
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(cnew);
    hide(crel_i);
    hide(clive);
    hide(cfill_u_pre);
    hide(cfill_uc);
    hide(cfill_uk);
    hide(crel_ew);
    hide(cdead_main);
    lemma_cfill_u_parts(b, dc, dk, c, p, g, chc, chk, j);
    assert(crel_i(b, dc, dk)) by {
        reveal(cfill_u_pre);
    }
    lemma_ci_get(b, dc, dk, 0);
    assert(cdead_main(dc, dk, j));
    assert(2 <= j ==> crel_eslotw(dc, dk, j));
    assert(j < 2 ==> crel_slotw(dc, dk, j)) by {
        assert(j == 0 || j == 1 || j >= 2);
    }
    reveal(fill_fn);
    reveal(crel_ew);
    reveal(cdead_main);
    if j < 2 {
        assert(kslot(dk.s, j).chosen ==> kslot(dc.s, j).chosen) by {
            assert(crel_slotw(dc, dk, j));
        }
    }
}

/// The codes after a retag the check makes through the unknown tag.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_cfill_u_codes(b: AbsState, dc: XDrv, dk: XDrv, c: u8, p: TPtr, g: Retag,
    chc: u8, chk: u8)
    requires
        cfill_u_pre(b, dc, dk, c, p, g),
    ensures
        ({
            let dc2 = cfill_uc(dc, c, p, g, chc);
            let dk2 = cfill_uk(dk, p, g, chk);
            &&& dk2.tags.len() == dc2.tags.len()
            &&& dc2.tags.len() == tree_new_tag(b, p, g).count
            &&& forall|q: int|
                0 <= q < dk2.tags.len() ==> #[trigger] ccode_rel(dc2.s, dc2.tags[q], dk2.s,
                    dk2.tags[q])
            &&& forall|q: int| 0 <= q < dk.tags.len() ==> #[trigger] dk2.tags[q] == dk.tags[q]
        }),
{
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(cnew);
    hide(crel_i);
    hide(cfill_u_pre);
    hide(ccode_rel);
    hide(kfill_ok);
    hide(knames_chosen);
    let u = WATCHED_UNKNOWN_TAG;
    let dc2 = cfill_uc(dc, c, p, g, chc);
    let dk2 = cfill_uk(dk, p, g, chk);
    let n = dc.tags.len() as nat;
    assert(crel_i(b, dc, dk) && ti(b) && dc.tags.len() == b.count && dc.s.tree_count == 0 && (c
        <= 0xCDu8 || c == u) && (c <= 0xCDu8 ==> ktree_of(dc.s, c) == 0) && c == xtag(dc, p)) by {
        reveal(cfill_u_pre);
    }
    lemma_ci_get(b, dc, dk, 0);
    lemma_cnew_parts(chc, dc, c, p, g, dc.s);
    lemma_cnew_parts(chk, dk, u, p, g, dk.s);
    lemma_cnb_inst_u(dc.s, c, g, chc);
    lemma_cnb_unknown_i(dk.s, g, chk);
    lemma_cnb_fill_ok(dc.s, c, g, chc);
    lemma_cnb_fill_ok(dk.s, u, g, chk);
    lemma_new_tag_tree(b, p, g);
    lemma_cnb_unknown_place(dk.s, g, chk);
    assert(dk2.s == cnb_state(dk.s, u, g, chk) && dc2.s == cnb_state(dc.s, c, g, chc));
    assert forall|j: int| 2 <= j < 6 implies #[trigger] kslot(dk2.s, j).chosen == kslot(dk.s,
        j).chosen by {
        lemma_kplace_j(dk.s, dk2.s, j);
    }
    assert(xadds(dk, p, g) == xadds(dc, p, g));
    assert(xadds(dc, p, g) == (tree_new_tag(b, p, g).count == b.count + 1)) by {
        match p {
            TPtr::Tag(q) => {},
            TPtr::Int => {},
            TPtr::Unknown => {},
        }
    }
    assert forall|q: int| 0 <= q < dk2.tags.len() implies #[trigger] ccode_rel(dc2.s, dc2.tags[q],
        dk2.s, dk2.tags[q]) by {
        if q < n {
            lemma_ci_get(b, dc, dk, q as nat);
            assert(dc2.tags[q] == dc.tags[q] && dk2.tags[q] == dk.tags[q]);
            assert(dc.tags[q] <= 0xCDu8 ==> knames_chosen(dc.s, dc.tags[q])) by {
                reveal(cfill_u_pre);
            }
            reveal(knames_chosen);
            lemma_ccode_rel_fill(dc.s, dc2.s, dk.s, dk2.s, dc.tags[q], dk.tags[q]);
        } else {
            assert(dk2.tags[q] == u);
            reveal(ccode_rel);
        }
    }
}

/// The ancestors of the tags the check knows after a retag it makes through the unknown tag.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cfill_u_tags(b: AbsState, dc: XDrv, dk: XDrv, c: u8, p: TPtr, g: Retag,
    chc: u8, chk: u8)
    requires
        cfill_u_pre(b, dc, dk, c, p, g),
    ensures
        ({
            let dk2 = cfill_uk(dk, p, g, chk);
            let a2 = tree_new_tag(b, p, g);
            &&& canc_kept(b, a2)
            &&& forall|q: nat, j: int|
                #![trigger kslot(cfill_uc(dc, c, p, g, chc).s, j), a2.nodes[q].ancestors.contains(
                    cfill_uc(dc, c, p, g, chc).hold[j])]
                q < a2.count && 0 <= j < 6 && clive(dk2, q) && kslot(cfill_uc(dc, c, p, g, chc).s,
                    j).chosen && a2.nodes[q].ancestors.contains(cfill_uc(dc, c, p, g, chc).hold[j])
                    ==> clive(dk2, cfill_uc(dc, c, p, g, chc).hold[j])
        }),
{
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(cnew);
    hide(crel_i);
    hide(cfill_u_pre);
    let u0 = WATCHED_UNKNOWN_TAG;
    let dk2 = cfill_uk(dk, p, g, chk);
    let a2 = tree_new_tag(b, p, g);
    let n = b.count;
    assert(crel_i(b, dc, dk) && ti(b) && dc.tags.len() == b.count) by {
        reveal(cfill_u_pre);
    }
    lemma_ci_get(b, dc, dk, 0);
    lemma_cnew_parts(chk, dk, u0, p, g, dk.s);
    lemma_cnb_unknown_i(dk.s, g, chk);
    lemma_new_tag_tree(b, p, g);
    assert(xadds(dk, p, g) == (a2.count == b.count + 1)) by {
        match p {
            TPtr::Tag(q) => {},
            TPtr::Int => {},
            TPtr::Unknown => {},
        }
    }
    let dc2 = cfill_uc(dc, c, p, g, chc);
    assert forall|q: nat, j: int|
        #![trigger kslot(dc2.s, j), a2.nodes[q].ancestors.contains(dc2.hold[j])]
        q < a2.count && 0 <= j < 6 && clive(dk2, q) && kslot(dc2.s, j).chosen
            && a2.nodes[q].ancestors.contains(dc2.hold[j]) implies clive(dk2, dc2.hold[j]) by {
        lemma_cfill_u_parts(b, dc, dk, c, p, g, chc, chk, j);
        let pc = cnb_plan(dc.s, c, g, chc);
        reveal(fill_fn);
        if q < n {
            assert(a2.nodes[q] == b.nodes[q]);
            assert(dk2.tags[q as int] == dk.tags[q as int]);
            assert(clive(dk, q));
            if kpick(pc, j) {
                // The new tag is no older tag's ancestor.
                assert(dc2.hold[j] == n);
                assert(!b.nodes[q].ancestors.contains(n)) by {
                    reveal(ti);
                }
            } else {
                let h = dc.hold[j];
                assert(kslot(dc.s, j).chosen && dc2.hold[j] == h);
                assert(clive(dk, h));
                assert(dk2.tags[h as int] == dk.tags[h as int]);
            }
        } else {
            assert(q == n);
            assert(dk2.tags[n as int] == u0);
        }
    }
}

/// A retag through the unknown tag keeps the slots' places.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cnb_unknown_place(s1: KState, g: Retag, chn: u8)
    ensures
        kplace(s1, cnb_state(s1, WATCHED_UNKNOWN_TAG, g, chn)),
{
    hide(knb_state);
    hide(knb_plan);
    let u = WATCHED_UNKNOWN_TAG;
    let s2 = cnb_state(s1, u, g, chn);
    lemma_cnb_unknown_i(s1, g, chn);
    assert forall|j: int| 0 <= j < 6 implies kslot_place(#[trigger] kslot(s1, j), kslot(s2, j)) by {
        lemma_knb_slot_j(s1, u, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
            g.is_strong, chn, true, j);
        lemma_cnb_picks(s1, u, g, chn, j, j);
        reveal(fill_fn);
    }
    assert(kslot(s1, 0) == s1.w && kslot(s2, 0) == s2.w);
    assert(kslot(s1, 1) == s1.t && kslot(s2, 1) == s2.t);
    assert(kslot(s1, 2) == s1.e1 && kslot(s2, 2) == s2.e1);
    assert(kslot(s1, 3) == s1.e2 && kslot(s2, 3) == s2.e2);
    assert(kslot(s1, 4) == s1.e3 && kslot(s2, 4) == s2.e3);
    assert(kslot(s1, 5) == s1.e4 && kslot(s2, 5) == s2.e4);
}

/// The `Cell` bits after a retag the check makes through the unknown tag.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cfill_u_cells(b: AbsState, dc: XDrv, dk: XDrv, c: u8, p: TPtr, g: Retag,
    chc: u8, chk: u8)
    requires
        cfill_u_pre(b, dc, dk, c, p, g),
    ensures
        ({
            let dc2 = cfill_uc(dc, c, p, g, chc);
            let dk2 = cfill_uk(dk, p, g, chk);
            &&& dk2.s.cell & 3u8 == 0u8 && dc2.s.cell & 3u8 == 0u8
            &&& forall|j: int|
                2 <= j < 6 && #[trigger] kslot(dk2.s, j).chosen ==> dk2.s.cell & kbit(j)
                    == dc2.s.cell & kbit(j)
        }),
{
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(cnew);
    hide(crel_i);
    hide(cfill_u_pre);
    hide(cfill_uc);
    hide(cfill_uk);
    let u = WATCHED_UNKNOWN_TAG;
    let dc2 = cfill_uc(dc, c, p, g, chc);
    let dk2 = cfill_uk(dk, p, g, chk);
    assert(crel_i(b, dc, dk)) by {
        reveal(cfill_u_pre);
    }
    lemma_ci_get(b, dc, dk, 0);
    assert(dc2.s == cnb_state(dc.s, c, g, chc) && dk2.s == cnb_state(dk.s, u, g, chk)) by {
        reveal(cfill_uc);
        reveal(cfill_uk);
        reveal(cnew);
    }
    lemma_cnb_unknown_i(dk.s, g, chk);
    lemma_cnb_cell3(dc.s, c, g, chc);
    assert forall|j: int| 2 <= j < 6 && #[trigger] kslot(dk2.s, j).chosen implies dk2.s.cell
        & kbit(j) == dc2.s.cell & kbit(j) by {
        lemma_cfill_u_e(b, dc, dk, c, p, g, chc, chk, j);
        lemma_cnb_cell_keep(dc.s, c, g, chc, j);
        assert(kslot(dk.s, j).chosen);
    }
}

/// The rest of `crel_i` after a retag the check makes through the unknown tag.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cfill_u_rest(b: AbsState, dc: XDrv, dk: XDrv, c: u8, p: TPtr, g: Retag,
    chc: u8, chk: u8)
    requires
        cfill_u_pre(b, dc, dk, c, p, g),
    ensures
        ({
            let dc2 = cfill_uc(dc, c, p, g, chc);
            let dk2 = cfill_uk(dk, p, g, chk);
            &&& dk2.s.tree_count == dc2.s.tree_count && dk2.s.tree_older == dc2.s.tree_older
            &&& dk2.roots == dc2.roots
            &&& dk2.s.lost == dc2.s.lost
            &&& dk2.s.expose_slots == dc2.s.expose_slots
            &&& dk2.s.exposed_values == dc2.s.exposed_values
            &&& dk2.s.tracked_object_id == dc2.s.tracked_object_id
            &&& dk2.s.tracked_offset == dc2.s.tracked_offset
            &&& dk2.s.unknown_exposed
            &&& kanc_closed(dk2.s)
            &&& dc2.s.lost == dc.s.lost && dc2.s.tree_count == dc.s.tree_count
            &&& dc2.s.many_exposed == dc.s.many_exposed && dk2.s.many_exposed == dk.s.many_exposed
        }),
{
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(cnew);
    hide(crel_i);
    hide(cfill_u_pre);
    hide(cfill_uc);
    hide(cfill_uk);
    hide(kplace);
    let u = WATCHED_UNKNOWN_TAG;
    let dc2 = cfill_uc(dc, c, p, g, chc);
    let dk2 = cfill_uk(dk, p, g, chk);
    assert(crel_i(b, dc, dk) && dc.s.tree_count == 0 && (c <= 0xCDu8 || c == u) && (c <= 0xCDu8
        ==> ktree_of(dc.s, c) == 0)) by {
        reveal(cfill_u_pre);
    }
    lemma_ci_get(b, dc, dk, 0);
    lemma_cnb_inst_u(dc.s, c, g, chc);
    lemma_cnb_unknown_i(dk.s, g, chk);
    assert(dc2.s == cnb_state(dc.s, c, g, chc) && dk2.s == cnb_state(dk.s, u, g, chk)
        && dc2.roots == dc.roots && dk2.roots == dk.roots) by {
        reveal(cfill_uc);
        reveal(cfill_uk);
        reveal(cnew);
    }
    lemma_cnb_unknown_place(dk.s, g, chk);
    lemma_kanc_closed_place(dk.s, dk2.s);
}

/// `crel_i` after a retag the check makes through the unknown tag, without a wildcard tree.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_cfill_u(b: AbsState, dc: XDrv, dk: XDrv, c: u8, p: TPtr, g: Retag, chc: u8,
    chk: u8)
    requires
        cfill_u_pre(b, dc, dk, c, p, g),
    ensures
        crel_i(tree_new_tag(b, p, g), cfill_uc(dc, c, p, g, chc), cfill_uk(dk, p, g, chk)),
{
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(cnew);
    hide(cfill_u_pre);
    hide(cfill_uc);
    hide(cfill_uk);
    hide(crel_slotw);
    hide(crel_eslotw);
    hide(cdead_main);
    hide(ccode_rel);
    hide(kanc_closed);
    hide(tree_new_tag);
    lemma_cfill_u_codes(b, dc, dk, c, p, g, chc, chk);
    lemma_cfill_u_tags(b, dc, dk, c, p, g, chc, chk);
    lemma_cfill_u_cells(b, dc, dk, c, p, g, chc, chk);
    lemma_cfill_u_rest(b, dc, dk, c, p, g, chc, chk);
    lemma_cfill_u_wt(b, dc, dk, c, p, g, chc, chk, 0);
    lemma_cfill_u_wt(b, dc, dk, c, p, g, chc, chk, 1);
    let dc2 = cfill_uc(dc, c, p, g, chc);
    let dk2 = cfill_uk(dk, p, g, chk);
    assert forall|j: int| 0 <= j < 2 && #[trigger] kslot(dk2.s, j).chosen implies kslot(dk2.s,
        j).anc == kslot(dc2.s, j).anc & kmk(dk2.s) by {
        lemma_cfill_u_wt(b, dc, dk, c, p, g, chc, chk, j);
    }
    assert forall|j: int| 2 <= j < 6 implies #[trigger] crel_eslotw(dc2, dk2, j) by {
        lemma_cfill_u_e(b, dc, dk, c, p, g, chc, chk, j);
    }
    assert forall|j: int| 0 <= j < 6 implies #[trigger] cdead_main(dc2, dk2, j) by {
        lemma_cfill_u_e(b, dc, dk, c, p, g, chc, chk, j);
    }
    assert forall|j: int| 0 <= j < 6 && #[trigger] kslot(dk2.s, j).chosen implies kown_code(dk2, j)
        by {
        lemma_cfill_u_owncode(b, dc, dk, c, p, g, chc, chk, j);
    }
}

} // verus!
