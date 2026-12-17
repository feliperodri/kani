// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Loops with contracts in runs with pointers created from integers: the heads.
//!
//! The instance's run between a loop execution's entry and one of its heads, when no retag in
//! it goes through a pointer created from an integer or a tag of a wildcard tree: the slots
//! filled at the entry keep their places, the slots filled since hold new tags of the
//! allocation's own tree, and the trees and `lost` stay (`lemma_xrun_place_i`).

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
use crate::watched_kintnb::*;
use crate::watched_kintst::*;
use crate::watched_kloops::*;
use crate::watched_kcontractr::*;
use crate::watched_kcontract6r::*;
use crate::watched_kdfccr::*;
use crate::watched_kdfccm::*;
use crate::watched_kcompose::{lemma_m6_bit6, kpick};

verus! {

// =============================================================================================
// The instance between an entry and a head
// =============================================================================================

/// A retag of the instance through a pointer created from an integer or a tag of a wildcard
/// tree.
pub open spec fn cwild_ev(d: XDrv, ev: TEv) -> bool {
    ev is Retag && (ev->Retag_0 is Int || (xtag(d, ev->Retag_0) < WATCHED_OTHER_TAG
        && d.s.tree_count != 0 && ktree_of(d.s, xtag(d, ev->Retag_0)) != 0))
}

/// No such retag among the events `b..l`.
pub open spec fn cnowild(evs: Seq<TEv>, tr: Seq<XDrv>, b: nat, l: nat) -> bool {
    forall|m: int| b <= m < l ==> !#[trigger] cwild_ev(tr[m], evs[m])
}

/// The instance's structure along its run.
pub proof fn lemma_cctx_i_run(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, m: nat)
    requires
        xtrace(ch, evs, tr, codes),
        m <= evs.len(),
        tree_ok(evs.take(m as int)),
    ensures
        cctx_i(tree_run(evs.take(m as int))->Ok_0, tr[m as int]),
{
    theorem_kstruct(ch, evs, tr, codes, m);
    theorem_kraw2_run(ch, evs, tr, codes, m);
}

/// What one step of the instance keeps, when it is not a retag through a pointer created from
/// an integer or a tag of a wildcard tree.
pub open spec fn cplace_step(d: XDrv, d2: XDrv) -> bool {
    &&& forall|j: int|
        0 <= j < 6 && #[trigger] kslot(d.s, j).chosen ==> kslot(d2.s, j).chosen && kslot(d2.s,
            j).anc == kslot(d.s, j).anc && kslot(d2.s, j).tree == kslot(d.s, j).tree && d2.hold[j]
            == d.hold[j] && d2.s.cell & kbit(j) == d.s.cell & kbit(j)
    &&& forall|j: int|
        0 <= j < 6 && !kslot(d.s, j).chosen && #[trigger] kslot(d2.s, j).chosen ==> kslot(d2.s,
            j).tree == 0u8 && d2.hold[j] == d.tags.len() && d2.tags.len() == d.tags.len() + 1
    &&& d2.s.tree_count == d.s.tree_count && d2.s.tree_older == d.s.tree_older
    &&& d2.s.lost == d.s.lost && d2.roots == d.roots
    &&& d2.s.expose_slots == d.s.expose_slots && d2.s.exposed_values == d.s.exposed_values
    &&& d2.s.tracked_object_id == d.s.tracked_object_id
    &&& d2.s.tracked_offset == d.s.tracked_offset
    &&& d.tags.len() <= d2.tags.len() <= d.tags.len() + 1
    &&& forall|q: int| 0 <= q < d.tags.len() ==> #[trigger] d2.tags[q] == d.tags[q]
}

/// A step that changes only the slots' permissions and bookkeeping keeps the places.
pub proof fn lemma_cplace_state(d: XDrv, s2: KState)
    requires
        kplace(d.s, s2),
        s2.lost == d.s.lost,
        s2.expose_slots == d.s.expose_slots && s2.exposed_values == d.s.exposed_values,
        s2.tracked_object_id == d.s.tracked_object_id && s2.tracked_offset == d.s.tracked_offset,
    ensures
        cplace_step(d, XDrv { s: s2, ..d }),
{
    assert forall|j: int| 0 <= j < 6 && #[trigger] kslot(d.s, j).chosen implies kslot(s2, j).chosen
        && kslot(s2, j).anc == kslot(d.s, j).anc && kslot(s2, j).tree == kslot(d.s, j).tree by {
        lemma_kplace_j(d.s, s2, j);
    }
    assert forall|j: int| 0 <= j < 6 && !kslot(d.s, j).chosen && #[trigger] kslot(s2, j).chosen
        implies false by {
        lemma_kplace_j(d.s, s2, j);
    }
}

/// One step of the instance that is not a retag through a pointer created from an integer or a
/// tag of a wildcard tree.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_xstep_place_i(ch: spec_fn(nat) -> u8, a: AbsState, d: XDrv, ev: TEv,
    code: u8, d2: XDrv)
    requires
        xstep(ch, d, ev, code, d2),
        cctx_i(a, d),
        !cwild_ev(d, ev),
    ensures
        cplace_step(d, d2),
{
    hide(kaccess);
    hide(kdealloc);
    hide(kexpose);
    hide(kend);
    hide(cctx_i);
    hide(kplace);
    hide(ktree_of);
    lemma_cctx_i_get(a, d);
    match ev {
        TEv::Access(p, wr) => {
            lemma_kaccess_i_keep(d.s, xtag(d, p), wr);
            lemma_cplace_state(d, d2.s);
        },
        TEv::Dealloc(p) => {
            assert(kdealloc(d.s, xtag(d, p), true).1 == kaccess(d.s, xtag(d, p), true, true).1) by {
                reveal(kdealloc);
            }
            lemma_kaccess_i_keep(d.s, xtag(d, p), true);
            lemma_cplace_state(d, d2.s);
        },
        TEv::Expose(p) => {
            lemma_kexpose_bx(d.s, xtag(d, p), true);
            lemma_kbx_kplace(kexpose(d.s, xtag(d, p), true).1, d.s);
            lemma_cplace_state(d, d2.s);
        },
        TEv::EndProt(t) => {
            if t < d.tags.len() {
                let c = d.tags[t as int];
                if d.s.lost {
                    lemma_klost(d.s);
                    assert(kend(d.s, c) == (WATCHED_UNKNOWN, d.s));
                    assert(kplace(d.s, d.s)) by {
                        reveal(kplace);
                    }
                } else {
                    lemma_kend_kplace(d.s, c);
                    lemma_kend_flags(d.s, c);
                    lemma_kend_keep_i(d.s, c, 0);
                }
                lemma_cplace_state(d, d2.s);
            } else {
                assert(d2 == d);
                assert(kplace(d.s, d.s)) by {
                    reveal(kplace);
                }
                lemma_cplace_state(d, d.s);
                assert(XDrv { s: d.s, ..d } == d);
            }
        },
        TEv::Retag(p, g) => {
            lemma_ci_retag_place(ch, a, d, p, g, code, d2);
        },
    }
}

/// The new state of a retag through a code of the allocation's own tree or the unknown tag, from
/// a state `s1` with the places of `d`: the places kept, new slots of the allocation's own tree.
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
pub proof fn lemma_cnew_place(d: XDrv, s1: KState, c: u8, p: TPtr, g: Retag, chn: u8)
    requires
        kplace(d.s, s1),
        s1.lost == d.s.lost && s1.expose_slots == d.s.expose_slots && s1.exposed_values
            == d.s.exposed_values,
        s1.tracked_object_id == d.s.tracked_object_id && s1.tracked_offset == d.s.tracked_offset,
        c <= 0xCDu8 || c == WATCHED_UNKNOWN_TAG,
        c <= 0xCDu8 ==> ktree_of(s1, c) == 0 && xadds(d, p, g),
    ensures
        cplace_step(d, cnew(chn, d, c, p, g, s1)),
{
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(kplace);
    hide(ktree_of);
    hide(kfill_ok);
    let d2 = cnew(chn, d, c, p, g, s1);
    let pl = cnb_plan(s1, c, g, chn);
    let s2 = cnb_state(s1, c, g, chn);
    lemma_cnew_parts(chn, d, c, p, g, s1);
    if c <= 0xCDu8 {
        lemma_cnb_main(s1, c, g, chn);
        lemma_cnb_main_state(s1, c, g, chn);
    } else {
        lemma_cnb_unknown_i(s1, g, chn);
    }
    lemma_cnb_fill_ok(s1, c, g, chn);
    assert(!pl.grow);
    assert forall|j: int| 0 <= j < 6 && #[trigger] kslot(d.s, j).chosen implies kslot(d2.s,
        j).chosen && kslot(d2.s, j).anc == kslot(d.s, j).anc && kslot(d2.s, j).tree == kslot(d.s,
        j).tree && d2.hold[j] == d.hold[j] && d2.s.cell & kbit(j) == d.s.cell & kbit(j) by {
        reveal(kplace);
        lemma_kplace_j(d.s, s1, j);
        reveal(kfill_ok);
        lemma_cnb_picks(s1, c, g, chn, j, j);
        lemma_cnb_cell_keep(s1, c, g, chn, j);
    }
    assert forall|j: int| 0 <= j < 6 && !kslot(d.s, j).chosen && #[trigger] kslot(d2.s, j).chosen
        implies kslot(d2.s, j).tree == 0u8 && d2.hold[j] == d.tags.len() && d2.tags.len()
        == d.tags.len() + 1 by {
        reveal(kplace);
        lemma_kplace_j(d.s, s1, j);
        lemma_cnb_picks(s1, c, g, chn, j, j);
        lemma_knb_slot_j(s1, c, true, g.covers, g.in_cell, g.freeze, g.is_shared, g.is_protected,
            g.is_strong, chn, true, j);
        reveal(fill_fn);
        assert(kpick(pl, j));
        assert(c <= 0xCDu8);
    }
    assert(s1.tree_count == d.s.tree_count && s1.tree_older == d.s.tree_older) by {
        reveal(kplace);
    }
}

/// One retag of the instance that goes through neither a pointer created from an integer nor a
/// tag of a wildcard tree.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_ci_retag_place(ch: spec_fn(nat) -> u8, a: AbsState, d: XDrv, p: TPtr,
    g: Retag, code: u8, d2: XDrv)
    requires
        xstep(ch, d, TEv::Retag(p, g), code, d2),
        cctx_i(a, d),
        !cwild_ev(d, TEv::Retag(p, g)),
    ensures
        cplace_step(d, d2),
{
    hide(kaccess);
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(cnew);
    hide(cctx_i);
    hide(kplace);
    hide(ktree_of);
    hide(cplace_step);
    let n = d.tags.len() as nat;
    let c = xtag(d, p);
    let rd = cread(d.s, c, g);
    lemma_xstep_retag(ch, d, p, g, code, d2);
    assert(d2 == cnew(ch(n), d, c, p, g, rd.1));
    lemma_cctx_i_get(a, d);
    lemma_xcode_range(a, d, p);
    assert(!(p is Int));
    if g.covers && !new_is_cell(g) {
        lemma_kaccess_i_keep(d.s, c, false);
    } else {
        assert(kplace(d.s, d.s)) by {
            reveal(kplace);
        }
    }
    let s1 = rd.1;
    if c <= 0xCDu8 {
        assert(ktree_of(d.s, c) == 0) by {
            if d.s.tree_count == 0 {
                let q = p->Tag_0;
                lemma_xtree0(a, d, q);
            }
        }
        assert(ktree_of(s1, c) == 0) by {
            reveal(kplace);
            lemma_kplace_masks(d.s, s1, c, 0u8, 0u8);
        }
        assert(xadds(d, p, g)) by {
            match p {
                TPtr::Tag(q) => {},
                TPtr::Int => {},
                TPtr::Unknown => {},
            }
        }
    }
    lemma_cnew_place(d, s1, c, p, g, ch(n));
}

/// What the instance keeps from one state to a later one, `nb` tags at the first.
pub open spec fn cplace_run(d: XDrv, d2: XDrv) -> bool {
    &&& forall|j: int|
        0 <= j < 6 && #[trigger] kslot(d.s, j).chosen ==> kslot(d2.s, j).chosen && kslot(d2.s,
            j).anc == kslot(d.s, j).anc && kslot(d2.s, j).tree == kslot(d.s, j).tree && d2.hold[j]
            == d.hold[j] && d2.s.cell & kbit(j) == d.s.cell & kbit(j)
    &&& forall|j: int|
        0 <= j < 6 && !kslot(d.s, j).chosen && #[trigger] kslot(d2.s, j).chosen ==> kslot(d2.s,
            j).tree == 0u8 && d.tags.len() <= d2.hold[j] < d2.tags.len()
    &&& d2.s.tree_count == d.s.tree_count && d2.s.tree_older == d.s.tree_older
    &&& d2.s.lost == d.s.lost && d2.roots == d.roots
    &&& d2.s.expose_slots == d.s.expose_slots && d2.s.exposed_values == d.s.exposed_values
    &&& d2.s.tracked_object_id == d.s.tracked_object_id
    &&& d2.s.tracked_offset == d.s.tracked_offset
    &&& d.tags.len() <= d2.tags.len()
    &&& forall|q: int| 0 <= q < d.tags.len() ==> #[trigger] d2.tags[q] == d.tags[q]
}

/// The instance's run from `b` to `l` keeps the places of the slots filled at `b`, fills new
/// slots only with new tags of the allocation's own tree, and keeps the trees and `lost`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_xrun_place_i(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, b: nat, l: nat)
    requires
        xtrace(ch, evs, tr, codes),
        b <= l <= evs.len(),
        tree_ok(evs.take(l as int)),
        cnowild(evs, tr, b, l),
    ensures
        cplace_run(tr[b as int], tr[l as int]),
    decreases l - b,
{
    hide(cplace_step);
    if l == b {
    } else {
        let m = (l - 1) as nat;
        lemma_tree_take_ok(evs, m as int, l as int);
        assert(cnowild(evs, tr, b, m));
        lemma_xrun_place_i(ch, evs, tr, codes, b, m);
        lemma_cctx_i_run(ch, evs, tr, codes, m);
        assert(xstep(ch, tr[m as int], evs[m as int], codes[m as int], tr[m as int + 1]));
        assert(!cwild_ev(tr[m as int], evs[m as int]));
        lemma_xstep_place_i(ch, tree_run(evs.take(m as int))->Ok_0, tr[m as int], evs[m as int],
            codes[m as int], tr[l as int]);
        reveal(cplace_step);
        let d = tr[b as int];
        let dm = tr[m as int];
        let d2 = tr[l as int];
        assert forall|j: int| 0 <= j < 6 && !kslot(d.s, j).chosen && #[trigger] kslot(d2.s,
            j).chosen implies kslot(d2.s, j).tree == 0u8 && d.tags.len() <= d2.hold[j]
            < d2.tags.len() by {
            if kslot(dm.s, j).chosen {
            } else {
            }
        }
    }
}

// =============================================================================================
// The first loop entry: the check is the instance
// =============================================================================================

/// The check's state as the head leaves it: `unknown_exposed` chosen.
pub open spec fn kue(d: XDrv) -> XDrv {
    XDrv { s: KState { unknown_exposed: true, ..d.s }, ..d }
}

/// The instance's code of a tag names only filled slots of the code's tree.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_xnamed_gen(a: AbsState, dc: XDrv, e: nat)
    requires
        cctx_i(a, dc),
        e < a.count,
        dc.tags[e as int] <= 0xCDu8,
    ensures
        cnamed(dc.s, dc.tags[e as int], ktree_of(dc.s, dc.tags[e as int])),
{
    hide(ktree_of);
    lemma_cctx_i_get(a, dc);
    lemma_xstr_get(a, dc);
    let c = dc.tags[e as int];
    let kt = ktree_of(dc.s, c);
    assert(xtag_ok(a, dc, e));
    reveal(ti);
    let x = eff(a, e);
    assert(a.nodes[x].main == a.nodes[e].main && a.nodes[e].ancestors.contains(x)) by {
        if a.nodes[e].cell {
            assert(cell_ok(a, e));
        }
    }
    assert forall|j: int| 0 <= j < 6 && (kbelow(c) & #[trigger] kbit(j)) != 0u8 implies kslot(
        dc.s, j).chosen && kslot(dc.s, j).tree == kt by {
        assert(xslot_ok(a, dc, j));
        let h = dc.hold[j];
        let tj = kslot(dc.s, j).tree;
        assert(a.nodes[e].ancestors.contains(h));
        assert(a.nodes[h].main == a.nodes[e].main);
        if tj != 0u8 {
            assert(kt != 0u8);
            let u = dc.roots[tj as int];
            let v = dc.roots[kt as int];
            assert(a.nodes[h].ancestors.contains(u));
            assert(a.nodes[e].ancestors.contains(u));
            assert(a.nodes[x].ancestors.contains(v));
            assert(a.nodes[e].ancestors.contains(v));
            assert(xroot_ok(a, dc, tj as int) && xroot_ok(a, dc, kt as int));
            assert(xroots_inj(dc, tj as int, kt as int));
            if u <= v {
                assert(a.nodes[v].ancestors.contains(u));
            } else {
                assert(a.nodes[u].ancestors.contains(v));
            }
        }
    }
}

/// A mask whose bits are filled slots is inside the check's slots mask.
pub proof fn lemma_kmk_of_chosen(s: KState, b: u8)
    requires
        b < 64,
        forall|j: int| 0 <= j < 6 && (b & #[trigger] kbit(j)) != 0u8 ==> kslot(s, j).chosen,
    ensures
        b & kmk(s) == b,
{
    hide(kmk);
    assert(kbit(0) == 1u8 && kbit(1) == 2u8 && kbit(2) == 4u8 && kbit(3) == 8u8 && kbit(4) == 16u8
        && kbit(5) == 32u8);
    lemma_kmk_bit(s, 0);
    lemma_kmk_bit(s, 1);
    lemma_kmk_bit(s, 2);
    lemma_kmk_bit(s, 3);
    lemma_kmk_bit(s, 4);
    lemma_kmk_bit(s, 5);
    let m = kmk(s);
    assert(b & 4u8 != 0u8 ==> m & 4u8 != 0u8);
    assert(b & 8u8 != 0u8 ==> m & 8u8 != 0u8);
    assert(b & 16u8 != 0u8 ==> m & 16u8 != 0u8);
    assert(b & 32u8 != 0u8 ==> m & 32u8 != 0u8);
    assert(b & m == b) by (bit_vector)
        requires
            b < 64,
            m & 3u8 == 3u8,
            b & 4u8 != 0u8 ==> m & 4u8 != 0u8,
            b & 8u8 != 0u8 ==> m & 8u8 != 0u8,
            b & 16u8 != 0u8 ==> m & 16u8 != 0u8,
            b & 32u8 != 0u8 ==> m & 32u8 != 0u8,
    ;
}

/// The instance's code of a tag against itself.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_ccode_rel_id(a: AbsState, dc: XDrv, q: nat)
    requires
        cctx_i(a, dc),
        q < a.count,
    ensures
        ccode_rel(dc.s, dc.tags[q as int], kue(dc).s, dc.tags[q as int]),
{
    hide(ktree_of);
    hide(kown_w);
    hide(kown_t);
    hide(kmk);
    lemma_cctx_i_get(a, dc);
    let c = dc.tags[q as int];
    assert(xtag_ok(a, dc, q));
    let s2 = kue(dc).s;
    if c != WATCHED_UNKNOWN_TAG {
        assert(c <= 0xCDu8);
        lemma_xnamed_gen(a, dc, q);
        assert(kbelow(c) < 64) by {
            assert(c & 63u8 < 64u8) by (bit_vector);
        }
        assert forall|j: int| 0 <= j < 6 && (kbelow(c) & #[trigger] kbit(j)) != 0u8 implies kslot(
            s2, j).chosen by {
            lemma_xnamed_chosen(a, dc, q, j);
        }
        lemma_kmk_of_chosen(s2, kbelow(c));
        assert(ktree_of(s2, c) == ktree_of(dc.s, c)) by {
            reveal(ktree_of);
        }
        assert(kown_w(s2, c) == kown_w(dc.s, c) && kown_t(s2, c) == kown_t(dc.s, c)) by {
            reveal(kown_w);
            reveal(kown_t);
        }
    }
}

/// At the first loop entry the check is the instance: the head's start is related to it.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_crel_i_id(a: AbsState, dc: XDrv)
    requires
        cctx_i(a, dc),
    ensures
        crel_i(a, dc, kue(dc)),
{
    hide(ccode_rel);
    hide(kmk);
    hide(kanc_closed);
    lemma_cctx_i_get(a, dc);
    lemma_xstr_get(a, dc);
    let dk = kue(dc);
    assert forall|q: int| 0 <= q < dk.tags.len() implies #[trigger] ccode_rel(dc.s, dc.tags[q],
        dk.s, dk.tags[q]) by {
        lemma_ccode_rel_id(a, dc, q as nat);
    }
    // The slots' tags are known: their codes are their own references.
    assert forall|j: int| 0 <= j < 6 && #[trigger] kslot(dc.s, j).chosen implies clive(dk,
        dc.hold[j]) && kown_code(dk, j) by {
        assert(xslot_ok(a, dc, j));
        let x = kslot(dc.s, j).anc;
        assert(x < 64);
        assert((0x40u8 | x) != WATCHED_UNKNOWN_TAG) by {
            assert(x < 64 ==> 0x40u8 | x < 0x80u8) by (bit_vector);
        }
    }
    assert forall|j: int| 0 <= j < 2 && #[trigger] kslot(dk.s, j).chosen implies kslot(dk.s,
        j).anc == kslot(dc.s, j).anc & kmk(dk.s) by {
        lemma_xanc_closed(a, dc);
        reveal(kanc_closed);
        let x = kslot(dc.s, j).anc;
        assert(xslot_ok(a, dc, j));
        assert forall|i: int| 0 <= i < 6 && (x & #[trigger] kbit(i)) != 0u8 implies kslot(dk.s,
            i).chosen by {
            assert(xanc_ok(a, dc, j, i));
        }
        lemma_kmk_of_chosen(dk.s, x);
    }
    lemma_xanc_closed(a, dc);
    assert(crel_slotw(dc, dk, 0) && crel_slotw(dc, dk, 1)) by {
        assert(xslot_ok(a, dc, 0) && xslot_ok(a, dc, 1));
    }
    assert forall|j: int| 2 <= j < 6 implies #[trigger] crel_eslotw(dc, dk, j) by {
        assert(xslot_ok(a, dc, j));
    }
    assert forall|j: int| 0 <= j < 6 implies #[trigger] cdead_main(dc, dk, j) by {
        assert(xslot_ok(a, dc, j));
    }
    lemma_xwt_nocell(a, dc);
    assert(dc.s.cell & 3u8 == 0u8) by {
        let c = dc.s.cell;
        assert(c & 1u8 == 0u8 && c & 2u8 == 0u8 ==> c & 3u8 == 0u8) by (bit_vector);
    }
    reveal(kanc_closed);
    assert forall|j: int| 0 <= j < 6 implies #[trigger] kslot(dk.s, j) == kslot(dc.s, j) by {
    }
    assert(kchosen(dk.s) == kchosen(dc.s));
    assert forall|j: int| 0 <= j < 6 && #[trigger] kslot(dk.s, j).chosen implies kown_code(dk, j)
        && kslot(dk.s, j).anc & !kchosen(dk.s) == 0u8 by {
        assert(kslot(dc.s, j).chosen);
        assert(kanc_closed(dc.s));
    }
    assert(dk.tags.len() == dc.tags.len());
    assert(forall|q: nat, j: int|
        #![trigger kslot(dc.s, j), a.nodes[q].ancestors.contains(dc.hold[j])]
        q < a.count && 0 <= j < 6 && clive(dk, q) && kslot(dc.s, j).chosen
            && a.nodes[q].ancestors.contains(dc.hold[j]) ==> clive(dk, dc.hold[j]));
    assert(forall|j: int| 2 <= j < 6 && #[trigger] kslot(dk.s, j).chosen ==> dk.s.cell & kbit(j)
        == dc.s.cell & kbit(j));
    assert(dk.s.tree_count == dc.s.tree_count && dk.s.tree_older == dc.s.tree_older);
    assert(dk.roots == dc.roots && dk.s.lost == dc.s.lost && dk.s.expose_slots
        == dc.s.expose_slots);
    assert(dk.s.exposed_values == dc.s.exposed_values && dk.s.tracked_object_id
        == dc.s.tracked_object_id && dk.s.tracked_offset == dc.s.tracked_offset);
    assert(dk.s.unknown_exposed);
    assert(kanc_closed(dk.s));
    assert(forall|j: int| 0 <= j < 6 && #[trigger] kslot(dk.s, j).chosen ==> kown_code(dk, j));
}

// =============================================================================================
// The head's consistency of the check's slots
// =============================================================================================

/// A slot of the check the event moved as `khw` says, which stands for a slot of the instance
/// (`ksim_w`), has the head's consistency.
pub proof fn lemma_khc_next_w(y: WatchedSlot, y2: WatchedSlot, x2: WatchedSlot)
    requires
        y2.chosen,
        y.chosen ==> khc(y),
        khw(y, y2),
        kraw2(y2),
        x2.chosen,
        slot_ok(x2),
        ksim_w(x2, y2),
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

/// The check's step after a loop head moves its slots as `khw` says.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_cnext_i_moves(chk: spec_fn(nat) -> u8, d: XDrv, ev: TEv, rs: bool)
    requires
        kall_raw2(d.s),
        cnext_i(chk, d, ev, rs).0 == WATCHED_OK,
    ensures
        khwd(d.s, cnext_i(chk, d, ev, rs).1.s),
        kall_raw2(cnext_i(chk, d, ev, rs).1.s),
{
    hide(xnext);
    hide(khwd);
    hide(kaccess);
    hide(kdealloc);
    hide(kexpose);
    hide(kend);
    hide(cnew);
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(kmany);
    hide(cnext_i);
    let dr = if rs {
        creset(d, ev)
    } else {
        d
    };
    let r = xnext(chk, dr, ev);
    let d0 = if rs {
        cunreset(r.1, d, ev)
    } else {
        r.1
    };
    let d2 = cnext_i(chk, d, ev, rs).1;
    match ev {
        TEv::Access(p, wr) => {
            lemma_cnext_i_access(chk, d, p, wr, rs);
            assert(cstep(chk, d, ev, rs, r.0, d0)) by {
                reveal(xnext);
            }
            lemma_cstep_plain(chk, d, ev, rs, r.0, d0);
            lemma_cstep_moves(chk, d, ev, rs, r.0, d0);
        },
        TEv::Dealloc(p) => {
            lemma_cnext_i_dealloc(chk, d, p, rs);
            assert(cstep(chk, d, ev, rs, r.0, d0)) by {
                reveal(xnext);
            }
            lemma_cstep_plain(chk, d, ev, rs, r.0, d0);
            lemma_cstep_moves(chk, d, ev, rs, r.0, d0);
        },
        TEv::Expose(p) => {
            lemma_cnext_i_expose(chk, d, p, rs);
            let ck = cptag(d, p, rs);
            if kexpose(d.s, ck, true).0 {
                assert(xfeasible(dr, ev)) by {
                    if rs {
                        lemma_creset_parts(d, ev, p);
                    }
                }
                assert(cstep(chk, d, ev, rs, r.0, d0));
                lemma_cstep_plain(chk, d, ev, rs, r.0, d0);
                lemma_cstep_moves(chk, d, ev, rs, r.0, d0);
                assert(d2.s == d0.s);
            } else {
                assert(d2.s == KState { many_exposed: true, ..d.s });
                lemma_kpbd_refl(d.s);
                reveal(khwd);
                assert forall|j: int| 0 <= j < 6 implies #[trigger] khwj(d.s, d2.s, j) by {
                    assert(kslot(d2.s, j) == kslot(d.s, j));
                    assert(khwj(d.s, d.s, j));
                }
            }
        },
        TEv::EndProt(t) => {
            lemma_cnext_i_end(chk, d, t, rs);
            if t < d.tags.len() {
                let c = d.tags[t as int];
                lemma_kend_many_restore(d.s, c);
                lemma_kend_many_same(d.s, c);
                lemma_krestore(kend(d.s, c).1);
                assert(d2.s == kend(d.s, c).1);
                let de = XDrv { s: kend(d.s, c).1, ..d };
                assert(cstep(chk, d, ev, rs, kend(d.s, c).0, de)) by {
                    reveal(xnext);
                    assert(evq(d, ev) is None);
                }
                lemma_cstep_moves(chk, d, ev, rs, kend(d.s, c).0, de);
            } else {
                lemma_kpbd_refl(d.s);
            }
        },
        TEv::Retag(p, g) => {
            lemma_cnext_i_retag(chk, d, p, g, rs);
            assert(cstep(chk, d, ev, rs, r.0, d0));
            lemma_cstep_moves(chk, d, ev, rs, r.0, d0);
            lemma_cstep_retag(chk, d, p, g, rs, r.0, d0);
            reveal(khwd);
            assert forall|j: int| 0 <= j < 6 implies #[trigger] khwj(d.s, d2.s, j) by {
                assert(kslot(d2.s, j) == kslot(d0.s, j));
                assert(khwj(d.s, d0.s, j));
            }
            assert(kall_raw2(d2.s)) by {
                assert(kslot(d2.s, 0) == kslot(d0.s, 0) && kslot(d2.s, 1) == kslot(d0.s, 1));
                assert(d2.s.w == d0.s.w && d2.s.t == d0.s.t && d2.s.e1 == d0.s.e1 && d2.s.e2
                    == d0.s.e2 && d2.s.e3 == d0.s.e3 && d2.s.e4 == d0.s.e4);
            }
        },
    }
}

/// One step of the check after a loop head, related to the instance after it, keeps `ckhc`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_ckhc_step_i(chk: spec_fn(nat) -> u8, a2: AbsState, dc2: XDrv, d: XDrv,
    ev: TEv, rs: bool)
    requires
        ckhc(d),
        cnext_i(chk, d, ev, rs).0 == WATCHED_OK,
        crel_i(a2, dc2, cnext_i(chk, d, ev, rs).1),
        kall_raw_ok(dc2.s),
    ensures
        ckhc(cnext_i(chk, d, ev, rs).1),
{
    hide(khwd);
    hide(khw);
    hide(khc);
    hide(cnext_i);
    hide(crel_vw);
    hide(ksim_w);
    hide(kraw_ok);
    hide(crel_i);
    let d2 = cnext_i(chk, d, ev, rs).1;
    lemma_cnext_i_moves(chk, d, ev, rs);
    lemma_ci_get(a2, dc2, d2, 0);
    assert forall|j: int| 0 <= j < 6 && #[trigger] kslot(d2.s, j).chosen implies khc(kslot(d2.s,
        j)) by {
        let y = kslot(d.s, j);
        let y2 = kslot(d2.s, j);
        let x2 = kslot(dc2.s, j);
        reveal(khwd);
        assert(khwj(d.s, d2.s, j));
        assert(kraw2(y2));
        if j < 2 {
            assert(crel_slotw(dc2, d2, j)) by {
                assert(j == 0 || j == 1);
            }
            reveal(crel_vw);
            assert(x2.chosen && ksim_w(x2, y2));
        } else {
            assert(crel_eslotw(dc2, d2, j));
            assert(x2.chosen && ksim_w(x2, y2));
        }
        reveal(kraw_ok);
        assert(kraw_ok(x2)) by {
            assert(kslot(dc2.s, 0) == dc2.s.w && kslot(dc2.s, 1) == dc2.s.t && kslot(dc2.s, 2)
                == dc2.s.e1 && kslot(dc2.s, 3) == dc2.s.e2 && kslot(dc2.s, 4) == dc2.s.e3
                && kslot(dc2.s, 5) == dc2.s.e4);
        }
        assert(slot_ok(x2));
        lemma_khc_next_w(y, y2, x2);
    }
}

/// At the first loop entry the check's slots are the instance's: they have the head's
/// consistency.
pub proof fn lemma_ckhc_id(dc: XDrv)
    requires
        kall_raw_ok(dc.s),
    ensures
        ckhc(kue(dc)),
{
    hide(khc);
    hide(kraw_ok);
    let dk = kue(dc);
    assert forall|j: int| 0 <= j < 6 && #[trigger] kslot(dk.s, j).chosen implies khc(kslot(dk.s,
        j)) by {
        assert(kslot(dk.s, j) == kslot(dc.s, j));
        assert(kraw_ok(kslot(dc.s, j))) by {
            assert(kslot(dc.s, 0) == dc.s.w && kslot(dc.s, 1) == dc.s.t && kslot(dc.s, 2)
                == dc.s.e1 && kslot(dc.s, 3) == dc.s.e2 && kslot(dc.s, 4) == dc.s.e3 && kslot(
                dc.s, 5) == dc.s.e4);
        }
        lemma_khc_raw(kslot(dc.s, j));
    }
    assert(kall_raw2(dk.s)) by {
        reveal(kraw_ok);
    }
}

// =============================================================================================
// The head
// =============================================================================================

/// One slot of the head (theorem 24's step) when the check's snapshot slot `e2` stands for the
/// instance's entry slot `a` up to the ancestors (`ksim_w`): the head slot passes the head's
/// check, stands for the instance's slot `x` at the head up to the ancestors, and keeps the
/// snapshot's ancestors.
pub proof fn lemma_khead_slot_w(a: WatchedSlot, e2: WatchedSlot, x: WatchedSlot, common: bool,
    writers: bool, may: bool, init_ok: bool)
    requires
        e2.chosen,
        ksim_w(a, e2),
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
            &&& ksim_w(x, h)
            &&& h.anc == e2.anc && h.chosen && h.tree == e2.tree
            &&& khc(h)
        }),
{
    let a2 = WatchedSlot { anc: e2.anc, ..a };
    let x2 = WatchedSlot { anc: e2.anc, ..x };
    assert(ksim(a2, e2));
    assert(kraw_ok(a2) && kraw_ok(x2)) by {
        assert(slot_node(a2) == slot_node(a) && slot_node(x2) == slot_node(x));
    }
    assert(kmono2(a2, x2));
    assert(klatch_slot(x2, e2, common, writers, may, init_ok));
    lemma_khead_slot_rel(a2, e2, x2, common, writers, may, init_ok);
}

/// The head state at head `dh` of a loop execution entered with the check's snapshot `de`
/// (`nb` tags then): `watched_loop_head` with the instance's choices at the head and
/// `unknown_exposed` chosen; the tags created since the entry unknown.
pub open spec fn chead_i(de: XDrv, dh: XDrv, nb: nat, r: (u8, u8, u8, u8)) -> XDrv {
    XDrv {
        s: KState { unknown_exposed: true, ..khv(de.s, dh.s, r.0, r.1, r.2, r.3) },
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

/// `chead_i`'s state is `watched_loop_head`'s with `v_unknown_exposed` set.
pub proof fn lemma_chead_i_state(de: XDrv, dh: XDrv, nb: nat, r: (u8, u8, u8, u8))
    ensures
        chead_i(de, dh, nb, r).s == khead(de.s, r.0, r.1, r.2, r.3, kvalid(dh.s), kv_active(dh.s),
            kv_frozen(dh.s), kv_conflicted(dh.s), kv_init(dh.s), true),
{
}

/// The instance's run from the entry to a head, with `cl2`: the slots filled at the entry moved
/// forward, and the encoding's invariants at both.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_chead_run_i(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, b: nat, l: nat)
    requires
        xtrace(ch, evs, tr, codes),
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

/// What the head lemma needs: the instance's run from the entry `b` to the head `l` with `cl2`,
/// `cl4` and no retag through a pointer created from an integer or a tag of a wildcard tree; the
/// check's snapshot `de` related to the instance at `b` (with `unknown_exposed` chosen) and with
/// the head's consistency; the latch check of the instance at `l` against `de`; no slot dead at the
/// entry comes back.
pub open spec fn chead_pre_i(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    b: nat, l: nat, de: XDrv, r: (u8, u8, u8, u8)) -> bool {
    &&& xtrace(ch, evs, tr, codes)
    &&& a5_frames(evs)
    &&& b <= l <= evs.len()
    &&& tree_ok(evs.take(l as int))
    &&& forall|q: int| 0 <= q < l ==> #[trigger] codes[q] == WATCHED_OK
    &&& cl2(evs, b, l) && cl4(evs, b, l)
    &&& cnowild(evs, tr, b, l)
    &&& crel_i(tree_run(evs.take(b as int))->Ok_0, tr[b as int], kue(de))
    &&& ckhc(de)
    &&& klatch(tr[l as int].s, de.s, r.0, r.1, r.2, r.3)
    &&& cnorevive(tr, de, b, l)
}

/// The head's slots: the head's check passes; a slot the snapshot fills stands for the
/// instance's at the head (up to the ancestors, which stay the snapshot's) and keeps the head's
/// consistency; the others are the snapshot's.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_chead_i_slots(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, b: nat, l: nat, de: XDrv, r: (u8, u8, u8, u8))
    requires
        chead_pre_i(ch, evs, tr, codes, b, l, de, r),
    ensures
        ({
            let hh = chead_i(de, tr[l as int], tr[b as int].tags.len() as nat, r);
            &&& khead_result(de.s, hh.s)
            &&& forall|j: int|
                0 <= j < 6 && #[trigger] kslot(de.s, j).chosen ==> kslot(hh.s, j).chosen && kslot(
                    hh.s, j).anc == kslot(de.s, j).anc && kslot(hh.s, j).tree == kslot(de.s, j).tree
                    && ksim_w(kslot(tr[l as int].s, j), kslot(hh.s, j)) && khc(kslot(hh.s, j))
            &&& forall|j: int|
                0 <= j < 6 && !(#[trigger] kslot(de.s, j)).chosen ==> kslot(hh.s, j) == kslot(
                    de.s, j)
            &&& kall_raw2(hh.s)
            &&& hh.s.lost == de.s.lost && hh.s.tree_count == de.s.tree_count
            &&& hh.s.tree_older == de.s.tree_older && hh.s.expose_slots == de.s.expose_slots
            &&& hh.s.exposed_values == de.s.exposed_values && hh.s.cell == de.s.cell
            &&& hh.s.tracked_object_id == de.s.tracked_object_id
            &&& hh.s.tracked_offset == de.s.tracked_offset
            &&& hh.s.unknown_exposed
        }),
{
    hide(khead_slot);
    hide(khead_ok);
    hide(kraw_ok);
    hide(kmono2);
    hide(klatch_slot);
    hide(ksim_w);
    hide(khv);
    hide(klatch);
    hide(crel_i);
    hide(khc);
    hide(crel_vw);
    hide(crel_slotw);
    hide(chead_pre_i);
    let nb = tr[b as int].tags.len() as nat;
    let hh = chead_i(de, tr[l as int], nb, r);
    let e2 = de.s;
    let x = tr[l as int].s;
    let ab = tree_run(evs.take(b as int))->Ok_0;
    assert(xtrace(ch, evs, tr, codes) && a5_frames(evs) && b <= l <= evs.len() && tree_ok(evs.take(
        l as int)) && cl2(evs, b, l) && crel_i(ab, tr[b as int], kue(de)) && ckhc(de) && klatch(x,
        e2, r.0, r.1, r.2, r.3)) by {
        reveal(chead_pre_i);
    }
    assert(forall|q: int| 0 <= q < l ==> #[trigger] codes[q] == WATCHED_OK) by {
        reveal(chead_pre_i);
    }
    lemma_chead_run_i(ch, evs, tr, codes, b, l);
    lemma_ci_get(ab, tr[b as int], kue(de), 0);
    let h = khv(e2, x, r.0, r.1, r.2, r.3);
    assert(hh.s == KState { unknown_exposed: true, ..h });
    assert forall|j: int| 0 <= j < 6 implies #[trigger] kslot(hh.s, j) == kslot(h, j) by {
    }
    assert forall|j: int| 0 <= j < 6 implies khead_ok(#[trigger] kslot(e2, j), kslot(h, j)) && (
    kslot(e2, j).chosen ==> kslot(h, j).chosen && kslot(h, j).anc == kslot(e2, j).anc && kslot(h,
        j).tree == kslot(e2, j).tree && ksim_w(kslot(x, j), kslot(h, j)) && khc(kslot(h, j))) && (
    !kslot(e2, j).chosen ==> kslot(h, j) == kslot(e2, j)) by {
        lemma_khv_j(e2, x, r.0, r.1, r.2, r.3, j);
        lemma_klatch_j(x, e2, r.0, r.1, r.2, r.3, j);
        let ej = kslot(e2, j);
        let xj = kslot(x, j);
        let aj = kslot(tr[b as int].s, j);
        let c = r.0 & kbit(j) != 0;
        let w = r.1 & kbit(j) != 0;
        let m = r.2 & kbit(j) != 0;
        let ib = r.3 & kbit(j) != 0;
        if ej.chosen {
            // The instance's slot at the entry, which the snapshot's stands for.
            assert(kslot(kue(de).s, j) == ej);
            if j < 2 {
                assert(crel_slotw(tr[b as int], kue(de), j)) by {
                    assert(j == 0 || j == 1);
                }
                reveal(crel_slotw);
                reveal(crel_vw);
            } else {
                assert(crel_eslotw(tr[b as int], kue(de), j));
            }
            assert(aj.chosen && ksim_w(aj, ej));
            assert(khc(ej)) by {
                assert(ckhc(de));
            }
            assert(kraw_ok(aj) && kraw_ok(xj)) by {
                lemma_kraw_ok_j(tr[b as int].s, j);
                lemma_kraw_ok_j(x, j);
            }
            assert(kmono2(aj, xj));
            lemma_khead_slot_w(aj, ej, xj, c, w, m, ib);
        } else {
            assert(kall_raw2(e2)) by {
                assert(ckhc(de));
            }
            assert(ej == slot_empty_fn()) by {
                assert(kraw2(ej)) by {
                    assert(kslot(e2, 0) == e2.w && kslot(e2, 1) == e2.t && kslot(e2, 2) == e2.e1
                        && kslot(e2, 3) == e2.e2 && kslot(e2, 4) == e2.e3 && kslot(e2, 5) == e2.e4);
                }
            }
            reveal(khead_slot);
            reveal(khead_ok);
        }
    }
    lemma_khead_result_of(e2, h);
    assert(khead_result(e2, hh.s)) by {
        assert(hh.s.w == h.w && hh.s.t == h.t && hh.s.e1 == h.e1 && hh.s.e2 == h.e2 && hh.s.e3
            == h.e3 && hh.s.e4 == h.e4);
    }
    lemma_khv_flags(e2, x, r.0, r.1, r.2, r.3);
    assert(kall_raw2(hh.s)) by {
        assert forall|j: int| 0 <= j < 6 implies kraw2(#[trigger] kslot(hh.s, j)) by {
            reveal(khc);
            if !kslot(e2, j).chosen {
                assert(kall_raw2(e2)) by {
                    assert(ckhc(de));
                }
                assert(kslot(e2, 0) == e2.w && kslot(e2, 1) == e2.t && kslot(e2, 2) == e2.e1
                    && kslot(e2, 3) == e2.e2 && kslot(e2, 4) == e2.e3 && kslot(e2, 5) == e2.e4);
            } else {
                lemma_khv_j(e2, x, r.0, r.1, r.2, r.3, j);
                reveal(khead_slot);
            }
        }
        assert(kraw2(kslot(hh.s, 0)) && kraw2(kslot(hh.s, 1)) && kraw2(kslot(hh.s, 2)));
        assert(kraw2(kslot(hh.s, 3)) && kraw2(kslot(hh.s, 4)) && kraw2(kslot(hh.s, 5)));
    }
    assert(h.tree_older == e2.tree_older && h.tracked_object_id == e2.tracked_object_id
        && h.tracked_offset == e2.tracked_offset) by {
        reveal(khv);
    }
}

/// The run facts the head lemma reads: the places from the entry to the head, the ancestors of
/// the old tags, the encoding's structure at both.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_chead_i_facts(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, b: nat, l: nat, de: XDrv, r: (u8, u8, u8, u8))
    requires
        chead_pre_i(ch, evs, tr, codes, b, l, de, r),
    ensures
        ({
            let ab = tree_run(evs.take(b as int))->Ok_0;
            let al = tree_run(evs.take(l as int))->Ok_0;
            &&& cplace_run(tr[b as int], tr[l as int])
            &&& canc_kept(ab, al)
            &&& cctx_i(ab, tr[b as int]) && cctx_i(al, tr[l as int])
            &&& crel_i(ab, tr[b as int], kue(de))
            &&& tr[b as int].tags.len() == ab.count && tr[l as int].tags.len() == al.count
            &&& forall|j: int|
                0 <= j < 6 && !kslot(tr[b as int].s, j).chosen && #[trigger] kslot(tr[l as int].s,
                    j).chosen ==> !kslot(tr[l as int].s, j).protected
        }),
{
    hide(chead_pre_i);
    hide(cplace_run);
    hide(cctx_i);
    hide(crel_i);
    let ab = tree_run(evs.take(b as int))->Ok_0;
    let al = tree_run(evs.take(l as int))->Ok_0;
    assert(xtrace(ch, evs, tr, codes) && a5_frames(evs) && b <= l <= evs.len() && tree_ok(evs.take(
        l as int)) && cnowild(evs, tr, b, l) && cl4(evs, b, l) && crel_i(ab, tr[b as int], kue(de)))
        by {
        reveal(chead_pre_i);
    }
    assert(forall|q: int| 0 <= q < l ==> #[trigger] codes[q] == WATCHED_OK) by {
        reveal(chead_pre_i);
    }
    lemma_tree_take_ok(evs, b as int, l as int);
    lemma_xrun_place_i(ch, evs, tr, codes, b, l);
    lemma_canc_run(evs, b as int, l as int);
    lemma_cctx_i_run(ch, evs, tr, codes, b);
    lemma_cctx_i_run(ch, evs, tr, codes, l);
    lemma_cctx_i_get(ab, tr[b as int]);
    lemma_cctx_i_get(al, tr[l as int]);
    let pend = theorem_kperm(ch, evs, tr, codes, l);
    lemma_xprel_get(al, tr[l as int], pend);
    assert forall|j: int| 0 <= j < 6 && !kslot(tr[b as int].s, j).chosen && #[trigger] kslot(
        tr[l as int].s, j).chosen implies !kslot(tr[l as int].s, j).protected by {
        reveal(cplace_run);
        let x = kslot(tr[l as int].s, j);
        let h = tr[l as int].hold[j];
        assert(x.tree == 0u8 && tr[b as int].tags.len() <= h < tr[l as int].tags.len());
        assert(xperm_j(al, tr[l as int], pend, j));
        if tr[l as int].s.cell & kbit(j) == 0u8 {
            lemma_xsr_prot(x, of_node(al.nodes[h]), pend & kbit(j) != 0u8);
            assert(!al.nodes[h].protected);
        }
    }
}

/// The codes at the head: the snapshot's for the tags older than the entry, related to the
/// instance's; the others unknown.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_chead_i_codes(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, b: nat, l: nat, de: XDrv, r: (u8, u8, u8, u8))
    requires
        chead_pre_i(ch, evs, tr, codes, b, l, de, r),
    ensures
        ({
            let nb = tr[b as int].tags.len() as nat;
            let hh = chead_i(de, tr[l as int], nb, r);
            let dl = tr[l as int];
            &&& hh.tags.len() == dl.tags.len()
            &&& forall|q: int|
                0 <= q < hh.tags.len() ==> #[trigger] ccode_rel(dl.s, dl.tags[q], hh.s, hh.tags[q])
            &&& forall|q: int| 0 <= q < de.tags.len() ==> #[trigger] hh.tags[q] == de.tags[q]
            &&& de.tags.len() == nb
        }),
{
    hide(chead_pre_i);
    hide(cplace_run);
    hide(cctx_i);
    hide(crel_i);
    hide(ccode_rel);
    hide(kfill_ok);
    hide(khv);
    hide(ksim_w);
    hide(khc);
    let nb = tr[b as int].tags.len() as nat;
    let hh = chead_i(de, tr[l as int], nb, r);
    let db = tr[b as int];
    let dl = tr[l as int];
    let ab = tree_run(evs.take(b as int))->Ok_0;
    let al = tree_run(evs.take(l as int))->Ok_0;
    lemma_chead_i_facts(ch, evs, tr, codes, b, l, de, r);
    lemma_chead_i_slots(ch, evs, tr, codes, b, l, de, r);
    lemma_ci_get(ab, db, kue(de), 0);
    assert(de.tags.len() == nb);
    // The instance's places move as `kfill_ok` allows.
    assert(kfill_ok(db.s, dl.s)) by {
        reveal(kfill_ok);
        reveal(cplace_run);
        assert forall|j: int| 0 <= j < 6 && !kslot(db.s, j).chosen && #[trigger] kslot(dl.s,
            j).chosen implies kslot(dl.s, j).anc & kbit(j) != 0u8 by {
            lemma_xanc_self(al, dl, j);
        }
    }
    assert(kfill_ok(kue(de).s, hh.s)) by {
        reveal(kfill_ok);
        assert forall|j: int| 0 <= j < 6 && #[trigger] kslot(kue(de).s, j).chosen implies kslot(
            hh.s, j).chosen && kslot(hh.s, j).anc == kslot(kue(de).s, j).anc && kslot(hh.s, j).tree
            == kslot(kue(de).s, j).tree by {
            assert(kslot(kue(de).s, j) == kslot(de.s, j));
        }
        assert forall|j: int| 0 <= j < 6 && !kslot(kue(de).s, j).chosen && #[trigger] kslot(hh.s,
            j).chosen implies kslot(hh.s, j).anc & kbit(j) != 0u8 by {
            assert(kslot(kue(de).s, j) == kslot(de.s, j));
        }
    }
    assert forall|j: int| 2 <= j < 6 implies #[trigger] kslot(hh.s, j).chosen == kslot(kue(de).s,
        j).chosen by {
        assert(kslot(kue(de).s, j) == kslot(de.s, j));
    }
    assert forall|q: int| 0 <= q < hh.tags.len() implies #[trigger] ccode_rel(dl.s, dl.tags[q],
        hh.s, hh.tags[q]) by {
        if q < nb {
            reveal(cplace_run);
            assert(dl.tags[q] == db.tags[q]);
            assert(hh.tags[q] == de.tags[q]);
            lemma_ci_get(ab, db, kue(de), q as nat);
            assert(db.tags[q] <= 0xCDu8 ==> forall|j: int|
                0 <= j < 6 && (kbelow(db.tags[q]) & #[trigger] kbit(j)) != 0u8 ==> kslot(db.s,
                    j).chosen) by {
                if db.tags[q] <= 0xCDu8 {
                    assert forall|j: int| 0 <= j < 6 && (kbelow(db.tags[q]) & #[trigger] kbit(j))
                        != 0u8 implies kslot(db.s, j).chosen by {
                        lemma_xnamed_chosen(ab, db, q as nat, j);
                    }
                }
            }
            lemma_ccode_rel_fill(db.s, dl.s, kue(de).s, hh.s, db.tags[q], de.tags[q]);
        } else {
            assert(hh.tags[q] == WATCHED_UNKNOWN_TAG);
            reveal(ccode_rel);
        }
    }
}

/// One slot at the head: the slot relations, the dead-slot tree, the own reference, the `Cell`
/// bit.
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
pub proof fn lemma_chead_i_slot(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, b: nat, l: nat, de: XDrv, r: (u8, u8, u8, u8), j: int)
    requires
        chead_pre_i(ch, evs, tr, codes, b, l, de, r),
        0 <= j < 6,
    ensures
        ({
            let nb = tr[b as int].tags.len() as nat;
            let hh = chead_i(de, tr[l as int], nb, r);
            let dl = tr[l as int];
            &&& j < 2 ==> crel_slotw(dl, hh, j)
            &&& j < 2 && kslot(hh.s, j).chosen ==> kslot(hh.s, j).anc == kslot(dl.s, j).anc & kmk(
                hh.s)
            &&& 2 <= j ==> crel_eslotw(dl, hh, j)
            &&& cdead_main(dl, hh, j)
            &&& kslot(hh.s, j).chosen ==> kown_code(hh, j)
            &&& 2 <= j && kslot(hh.s, j).chosen ==> hh.s.cell & kbit(j) == dl.s.cell & kbit(j)
            &&& kslot(dl.s, j).chosen && dl.hold[j] < nb ==> kslot(tr[b as int].s, j).chosen
                && tr[b as int].hold[j] == dl.hold[j]
        }),
{
    hide(chead_pre_i);
    hide(cplace_run);
    hide(cctx_i);
    hide(crel_i);
    hide(ccode_rel);
    hide(khv);
    hide(khc);
    hide(kmk);
    let nb = tr[b as int].tags.len() as nat;
    let hh = chead_i(de, tr[l as int], nb, r);
    let db = tr[b as int];
    let dl = tr[l as int];
    let ab = tree_run(evs.take(b as int))->Ok_0;
    let al = tree_run(evs.take(l as int))->Ok_0;
    let ke = kue(de);
    lemma_chead_i_facts(ch, evs, tr, codes, b, l, de, r);
    lemma_chead_i_slots(ch, evs, tr, codes, b, l, de, r);
    lemma_chead_i_codes(ch, evs, tr, codes, b, l, de, r);
    lemma_ci_get(ab, db, ke, 0);
    assert(cnorevive(tr, de, b, l)) by {
        reveal(chead_pre_i);
    }
    reveal(cplace_run);
    let xb = kslot(db.s, j);
    let xl = kslot(dl.s, j);
    let y = kslot(hh.s, j);
    let ej = kslot(de.s, j);
    assert(kslot(ke.s, j) == ej);
    let h = dl.hold[j];
    assert(hh.hold[j] == h);
    // The check's mask is the snapshot's.
    assert forall|i: int| 2 <= i < 6 implies #[trigger] kslot(hh.s, i).chosen == kslot(ke.s,
        i).chosen by {
        assert(kslot(ke.s, i) == kslot(de.s, i));
    }
    lemma_kmk_same(ke.s, hh.s);
    // A slot the instance fills at the entry: its tag and liveness are the entry's.
    if xb.chosen {
        assert(xl.chosen && dl.hold[j] == db.hold[j] && xl.anc == xb.anc && xl.tree == xb.tree);
        assert(db.hold[j] < nb) by {
            lemma_cctx_i_get(ab, db);
        }
        assert(hh.tags[h as int] == de.tags[h as int]);
        assert(clive(hh, h) == clive(ke, db.hold[j]));
    }
    if xl.chosen && !xb.chosen {
        assert(nb <= h);
        assert(hh.tags[h as int] == WATCHED_UNKNOWN_TAG);
        assert(!clive(hh, h));
        assert(xl.tree == 0u8);
        assert(!xl.protected);
    }
    if ej.chosen {
        if j < 2 {
            assert(crel_slotw(db, ke, j)) by {
                assert(j == 0 || j == 1);
            }
        } else {
            assert(crel_eslotw(db, ke, j));
        }
        assert(xb.chosen && clive(ke, db.hold[j]) && ke.hold[j] == db.hold[j]);
        assert(y.chosen && y.anc == ej.anc && y.tree == ej.tree && ksim_w(xl, y));
        // The own reference.
        assert(kown_code(ke, j));
        assert(ke.hold[j] < ke.tags.len());
        assert(hh.tags[h as int] == de.tags[h as int]);
        assert(kown_code(hh, j));
        if j < 2 {
            assert(ej.anc == xb.anc & kmk(ke.s));
        }
        if 2 <= j {
            assert(ke.s.cell & kbit(j) == db.s.cell & kbit(j));
            assert(hh.s.cell == de.s.cell);
        }
    } else {
        assert(y == ej);
        if xb.chosen && j < 2 {
            assert(crel_slotw(db, ke, j)) by {
                assert(j == 0 || j == 1);
            }
            assert(!clive(ke, db.hold[j]));
        }
        if xb.chosen && 2 <= j {
            assert(crel_eslotw(db, ke, j));
            assert(xb.tree == 0u8 || ej.chosen);
        }
    }
    assert(cdead_main(db, ke, j));
    // A slot that holds an old tag at the head held it at the entry.
    if xl.chosen && h < nb {
        if !xb.chosen {
            assert(nb <= h);
        }
    }
}

/// The head after a loop head (theorem 24 with the relation `crel_i`): from a snapshot related to
/// the instance at the entry, at a head where the instance passes the latch check against the
/// snapshot and no slot dead at the entry came back, with `cl2`, `cl4` and no retag through a
/// pointer created from an integer or a tag of a wildcard tree since the entry, the head state
/// passes the head's check, is related to the instance at the head, and keeps the head's
/// consistency.
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
pub proof fn lemma_chead_i(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    b: nat, l: nat, de: XDrv, r: (u8, u8, u8, u8))
    requires
        chead_pre_i(ch, evs, tr, codes, b, l, de, r),
    ensures
        ({
            let hh = chead_i(de, tr[l as int], tr[b as int].tags.len() as nat, r);
            &&& khead_result(de.s, hh.s)
            &&& crel_i(tree_run(evs.take(l as int))->Ok_0, tr[l as int], hh)
            &&& ckhc(hh)
            &&& hh.tags.len() == tr[l as int].tags.len()
            &&& de.tags.len() <= hh.tags.len()
            &&& forall|q: int| 0 <= q < de.tags.len() ==> #[trigger] hh.tags[q] == de.tags[q]
        }),
{
    hide(chead_pre_i);
    hide(cplace_run);
    hide(cctx_i);
    hide(ccode_rel);
    hide(khv);
    hide(khc);
    hide(kmk);
    hide(crel_slotw);
    hide(crel_eslotw);
    hide(cdead_main);
    hide(kown_code);
    hide(chead_i);
    let nb = tr[b as int].tags.len() as nat;
    let hh = chead_i(de, tr[l as int], nb, r);
    let db = tr[b as int];
    let dl = tr[l as int];
    let ab = tree_run(evs.take(b as int))->Ok_0;
    let al = tree_run(evs.take(l as int))->Ok_0;
    let ke = kue(de);
    lemma_chead_i_facts(ch, evs, tr, codes, b, l, de, r);
    lemma_chead_i_slots(ch, evs, tr, codes, b, l, de, r);
    lemma_chead_i_codes(ch, evs, tr, codes, b, l, de, r);
    lemma_ci_get(ab, db, ke, 0);
    lemma_cctx_i_get(al, dl);
    lemma_cctx_i_get(ab, db);
    assert(hh.tags.len() == dl.tags.len() && hh.hold == dl.hold && hh.roots == dl.roots
        && forall|q: int| 0 <= q < hh.tags.len() ==> #[trigger] hh.tags[q] == (if q < nb {
            de.tags[q]
        } else {
            WATCHED_UNKNOWN_TAG
        })) by {
        reveal(chead_i);
    }
    assert forall|j: int| 0 <= j < 6 implies (j < 2 ==> crel_slotw(dl, hh, j)) && (j < 2
        && kslot(hh.s, j).chosen ==> kslot(hh.s, j).anc == kslot(dl.s, j).anc & kmk(hh.s)) && (2
        <= j ==> #[trigger] crel_eslotw(dl, hh, j)) && cdead_main(dl, hh, j) && (kslot(hh.s,
        j).chosen ==> kown_code(hh, j)) && (2 <= j && kslot(hh.s, j).chosen ==> hh.s.cell & kbit(j)
        == dl.s.cell & kbit(j)) by {
        lemma_chead_i_slot(ch, evs, tr, codes, b, l, de, r, j);
    }
    assert forall|j: int| 0 <= j < 6 implies #[trigger] cdead_main(dl, hh, j) by {
        lemma_chead_i_slot(ch, evs, tr, codes, b, l, de, r, j);
    }
    assert(crel_slotw(dl, hh, 0) && crel_slotw(dl, hh, 1)) by {
        lemma_chead_i_slot(ch, evs, tr, codes, b, l, de, r, 0);
        lemma_chead_i_slot(ch, evs, tr, codes, b, l, de, r, 1);
    }
    // The ancestors of the tags the check knows.
    reveal(ti);
    assert forall|q: nat, j: int|
        #![trigger kslot(dl.s, j), al.nodes[q].ancestors.contains(dl.hold[j])]
        q < al.count && 0 <= j < 6 && clive(hh, q) && kslot(dl.s, j).chosen
            && al.nodes[q].ancestors.contains(dl.hold[j]) implies clive(hh, dl.hold[j]) by {
        let h = dl.hold[j];
        assert(q < nb);
        assert(clive(ke, q));
        assert(al.nodes[q].ancestors == ab.nodes[q].ancestors);
        assert(ab.nodes[q].ancestors.contains(h));
        assert(h <= q);
        lemma_chead_i_slot(ch, evs, tr, codes, b, l, de, r, j);
        assert(kslot(db.s, j).chosen && db.hold[j] == h);
        assert(clive(ke, h));
    }
    // The rest.
    reveal(cplace_run);
    lemma_xwt_nocell(al, dl);
    assert(dl.s.cell & 3u8 == 0u8) by {
        let c = dl.s.cell;
        assert(c & 1u8 == 0u8 && c & 2u8 == 0u8 ==> c & 3u8 == 0u8) by (bit_vector);
    }
    assert(kchosen(hh.s) == kchosen(de.s)) by {
        assert forall|j: int| 0 <= j < 6 implies #[trigger] kslot(hh.s, j).chosen == kslot(de.s,
            j).chosen by {
        }
        assert(hh.s.w.chosen == de.s.w.chosen && hh.s.t.chosen == de.s.t.chosen && hh.s.e1.chosen
            == de.s.e1.chosen && hh.s.e2.chosen == de.s.e2.chosen && hh.s.e3.chosen
            == de.s.e3.chosen && hh.s.e4.chosen == de.s.e4.chosen) by {
            assert(kslot(hh.s, 0) == hh.s.w && kslot(de.s, 0) == de.s.w);
            assert(kslot(hh.s, 1) == hh.s.t && kslot(de.s, 1) == de.s.t);
            assert(kslot(hh.s, 2) == hh.s.e1 && kslot(de.s, 2) == de.s.e1);
            assert(kslot(hh.s, 3) == hh.s.e2 && kslot(de.s, 3) == de.s.e2);
            assert(kslot(hh.s, 4) == hh.s.e3 && kslot(de.s, 4) == de.s.e3);
            assert(kslot(hh.s, 5) == hh.s.e4 && kslot(de.s, 5) == de.s.e4);
        }
    }
    assert(kanc_closed(hh.s)) by {
        assert(kanc_closed(ke.s));
        assert forall|j: int| 0 <= j < 6 && #[trigger] kslot(hh.s, j).chosen implies kslot(hh.s,
            j).anc & !kchosen(hh.s) == 0u8 by {
            assert(kslot(ke.s, j) == kslot(de.s, j));
            assert(kchosen(ke.s) == kchosen(de.s));
        }
    }
    assert forall|j: int| 0 <= j < 6 && #[trigger] kslot(hh.s, j).chosen implies khc(kslot(hh.s, j))
        by {
        if !kslot(de.s, j).chosen {
            assert(kslot(hh.s, j) == kslot(de.s, j));
        }
    }
    assert(ckhc(hh));
    assert(hh.tags.len() == dl.tags.len());
    assert(forall|q: int|
        0 <= q < hh.tags.len() ==> #[trigger] ccode_rel(dl.s, dl.tags[q], hh.s, hh.tags[q]));
    assert(dl.s.cell & 3u8 == 0u8 && hh.s.cell & 3u8 == 0u8);
    assert forall|j: int| 2 <= j < 6 && #[trigger] kslot(hh.s, j).chosen implies hh.s.cell & kbit(j)
        == dl.s.cell & kbit(j) by {
        lemma_chead_i_slot(ch, evs, tr, codes, b, l, de, r, j);
    }
    assert(hh.s.tree_count == dl.s.tree_count && hh.s.tree_older == dl.s.tree_older);
    assert(hh.roots == dl.roots && hh.s.lost == dl.s.lost);
    assert(hh.s.expose_slots == dl.s.expose_slots && hh.s.exposed_values == dl.s.exposed_values);
    assert(hh.s.tracked_object_id == dl.s.tracked_object_id && hh.s.tracked_offset
        == dl.s.tracked_offset);
    assert(hh.s.unknown_exposed);
    assert forall|j: int| 0 <= j < 6 && #[trigger] kslot(hh.s, j).chosen implies kown_code(hh, j) by {
        lemma_chead_i_slot(ch, evs, tr, codes, b, l, de, r, j);
    }
    assert forall|j: int| 0 <= j < 2 && #[trigger] kslot(hh.s, j).chosen implies kslot(hh.s, j).anc
        == kslot(dl.s, j).anc & kmk(hh.s) by {
        lemma_chead_i_slot(ch, evs, tr, codes, b, l, de, r, j);
    }
    assert(forall|j: int| 2 <= j < 6 ==> #[trigger] crel_eslotw(dl, hh, j));
}

// =============================================================================================
// The base pass's head, the `usable` clauses and the latch check
// =============================================================================================

/// The base pass's head after a loop head: the snapshot itself, with `unknown_exposed` chosen,
/// passes the head's check and the `usable` clauses.
pub open spec fn cbase_i_ok(de: XDrv, usi: Seq<(nat, bool)>, r: (u8, u8, u8, u8)) -> bool {
    &&& khead(de.s, r.0, r.1, r.2, r.3, kvalid(de.s), 0u8, 0u8, 0u8, 0u8, true) == kue(de).s
    &&& khead_result(de.s, kue(de).s)
    &&& kusable_ok(kue(de).s, de.s, de.tags, usi)
}

pub proof fn lemma_cbase_i(de: XDrv, usi: Seq<(nat, bool)>, r: (u8, u8, u8, u8))
    requires
        ckhc(de),
    ensures
        cbase_i_ok(de, usi, r),
{
    lemma_cbasek(de, usi, r);
    let k0 = khead(de.s, r.0, r.1, r.2, r.3, kvalid(de.s), 0u8, 0u8, 0u8, 0u8, false);
    assert(k0 == de.s);
    assert(khead(de.s, r.0, r.1, r.2, r.3, kvalid(de.s), 0u8, 0u8, 0u8, 0u8, true) == KState {
        unknown_exposed: true,
        ..k0
    });
    assert forall|i: int| 0 <= i < usi.len() implies #[trigger] kusable(kue(de).s, de.s, de.tags[
        usi[i].0 as int], usi[i].1) == kusable(de.s, de.s, de.tags[usi[i].0 as int], usi[i].1) by {
    }
    assert(kusable_ok(de.s, de.s, de.tags, usi));
    assert forall|i: int| 0 <= i < usi.len() implies #[trigger] kusable(kue(de).s, de.s, de.tags[
        usi[i].0 as int], usi[i].1) == WATCHED_OK by {
        assert(kusable(de.s, de.s, de.tags[usi[i].0 as int], usi[i].1) == WATCHED_OK);
    }
}

/// Two states whose `W` behaves the same and that agree on the trees of the clauses' tags agree
/// on the `usable` clauses against one snapshot.
pub proof fn lemma_kusable_i(x: KState, y: KState, e: KState, tags: Seq<u8>, usi: Seq<(nat, bool)>)
    requires
        x.tree_count == y.tree_count,
        e.w.chosen ==> ksim_w(x.w, y.w),
        forall|i: int|
            0 <= i < usi.len() && tags[usi[i].0 as int] <= 0xCDu8 ==> ktree_of(x, #[trigger] tags[
                usi[i].0 as int]) == ktree_of(y, tags[usi[i].0 as int]),
    ensures
        kusable_ok(x, e, tags, usi) == kusable_ok(y, e, tags, usi),
{
    assert forall|i: int| 0 <= i < usi.len() implies #[trigger] kusable(x, e, tags[usi[i].0 as int],
        usi[i].1) == kusable(y, e, tags[usi[i].0 as int], usi[i].1) by {
        let tag = tags[usi[i].0 as int];
        if e.w.chosen {
            lemma_ksimw_check(x.w, y.w, true, false, usi[i].1);
        }
        if tag <= 0xCDu8 {
            assert(ktree_of(x, tag) == ktree_of(y, tag));
        }
    }
    if kusable_ok(x, e, tags, usi) {
        assert forall|i: int| 0 <= i < usi.len() implies #[trigger] kusable(y, e, tags[
            usi[i].0 as int], usi[i].1) == WATCHED_OK by {
            assert(kusable(x, e, tags[usi[i].0 as int], usi[i].1) == WATCHED_OK);
        }
    }
    if kusable_ok(y, e, tags, usi) {
        assert forall|i: int| 0 <= i < usi.len() implies #[trigger] kusable(x, e, tags[
            usi[i].0 as int], usi[i].1) == WATCHED_OK by {
            assert(kusable(y, e, tags[usi[i].0 as int], usi[i].1) == WATCHED_OK);
        }
    }
}

/// A code that names only slots the two states fill with the same trees has the same tree in
/// both.
pub proof fn lemma_ktree_same2(x: KState, y: KState, c: u8)
    requires
        c <= 0xCDu8,
        forall|j: int|
            0 <= j < 6 && (kbelow(c) & #[trigger] kbit(j)) != 0u8 ==> kslot(x, j).tree == kslot(y,
                j).tree,
    ensures
        ktree_of(x, c) == ktree_of(y, c),
{
    if c < 0xC0u8 && c & 63u8 != 0u8 {
        let b = c & 63u8;
        assert(b < 64) by {
            assert(c & 63u8 < 64u8) by (bit_vector);
        }
        assert(kbelow(c) == b);
        crate::watched_kintnb::lemma_kslot_tree_same(y, x, b);
    }
}

/// The latch check of the check's state against a snapshot whose slots it holds is the
/// instance's.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_clatch_i(a: AbsState, dc: XDrv, dk: XDrv, e: KState, tags: Seq<u8>,
    usi: Seq<(nat, bool)>, r: (u8, u8, u8, u8))
    requires
        crel_i(a, dc, dk),
        forall|j: int| 0 <= j < 6 && #[trigger] kslot(e, j).chosen ==> kslot(dk.s, j).chosen,
        forall|i: int|
            0 <= i < usi.len() && tags[usi[i].0 as int] <= 0xCDu8 ==> cnamed(dk.s, #[trigger] tags[
                usi[i].0 as int], ktree_of(dk.s, tags[usi[i].0 as int])),
    ensures
        klatch_u(dk.s, e, tags, usi, r.0, r.1, r.2, r.3) == klatch_u(dc.s, e, tags, usi, r.0, r.1, r.2, r.3),
{
    hide(crel_vw);
    hide(crel_slotw);
    hide(crel_i);
    hide(ksim_w);
    hide(klatch_slot);
    lemma_ci_get(a, dc, dk, 0);
    // Each slot of the snapshot is one the check holds, related to the instance's.
    assert forall|j: int| 0 <= j < 6 && #[trigger] kslot(e, j).chosen implies ksim_w(kslot(dc.s, j),
        kslot(dk.s, j)) && kslot(dc.s, j).tree == kslot(dk.s, j).tree by {
        if j < 2 {
            assert(crel_slotw(dc, dk, j)) by {
                assert(j == 0 || j == 1);
            }
            reveal(crel_slotw);
            reveal(crel_vw);
            reveal(ksim_w);
        } else {
            assert(crel_eslotw(dc, dk, j));
        }
    }
    assert forall|j: int| 0 <= j < 6 implies klatch_slot(#[trigger] kslot(dk.s, j), kslot(e, j), r.0
        & kbit(j) != 0, r.1 & kbit(j) != 0, r.2 & kbit(j) != 0, r.3 & kbit(j) != 0) == klatch_slot(kslot(dc.s, j),
        kslot(e, j), r.0 & kbit(j) != 0, r.1 & kbit(j) != 0, r.2 & kbit(j) != 0, r.3 & kbit(j) != 0) by {
        reveal(klatch_slot);
        if kslot(e, j).chosen {
            reveal(ksim_w);
        }
    }
    assert(klatch(dk.s, e, r.0, r.1, r.2, r.3) == klatch(dc.s, e, r.0, r.1, r.2, r.3)) by {
        assert(kbit(0) == 1u8 && kbit(1) == 2u8 && kbit(2) == 4u8 && kbit(3) == 8u8 && kbit(4)
            == 16u8 && kbit(5) == 32u8);
        assert(kslot(dk.s, 0) == dk.s.w && kslot(dk.s, 1) == dk.s.t && kslot(dk.s, 2) == dk.s.e1
            && kslot(dk.s, 3) == dk.s.e2 && kslot(dk.s, 4) == dk.s.e3 && kslot(dk.s, 5) == dk.s.e4);
        assert(kslot(dc.s, 0) == dc.s.w && kslot(dc.s, 1) == dc.s.t && kslot(dc.s, 2) == dc.s.e1
            && kslot(dc.s, 3) == dc.s.e2 && kslot(dc.s, 4) == dc.s.e3 && kslot(dc.s, 5) == dc.s.e4);
        assert(kslot(e, 0) == e.w && kslot(e, 1) == e.t && kslot(e, 2) == e.e1 && kslot(e, 3)
            == e.e2 && kslot(e, 4) == e.e3 && kslot(e, 5) == e.e4);
    }
    // The `usable` clauses: `W` behaves the same, and a clause's tag has the same tree.
    assert forall|i: int|
        0 <= i < usi.len() && tags[usi[i].0 as int] <= 0xCDu8 implies ktree_of(dk.s, #[trigger] tags[
        usi[i].0 as int]) == ktree_of(dc.s, tags[usi[i].0 as int]) by {
        let tag = tags[usi[i].0 as int];
        assert(cnamed(dk.s, tag, ktree_of(dk.s, tag)));
        assert forall|j: int| 0 <= j < 6 && (kbelow(tag) & #[trigger] kbit(j)) != 0u8 implies kslot(
            dk.s, j).tree == kslot(dc.s, j).tree by {
            assert(kslot(dk.s, j).chosen);
            if j < 2 {
                assert(crel_slotw(dc, dk, j)) by {
                    assert(j == 0 || j == 1);
                }
                reveal(crel_slotw);
                reveal(crel_vw);
                reveal(ksim_w);
            } else {
                assert(crel_eslotw(dc, dk, j));
            }
        }
        lemma_ktree_same2(dk.s, dc.s, tag);
    }
    assert(e.w.chosen ==> ksim_w(dk.s.w, dc.s.w)) by {
        if e.w.chosen {
            assert(kslot(e, 0) == e.w);
            assert(ksim_w(kslot(dc.s, 0), kslot(dk.s, 0)));
            reveal(ksim_w);
        }
    }
    lemma_kusable_i(dk.s, dc.s, e, tags, usi);
}

} // verus!
