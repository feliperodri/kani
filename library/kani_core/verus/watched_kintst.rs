// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Loops with contracts in runs with pointers created from integers: one event of the check
//! after a loop head against the instance's.
//!
//! If the check reports `OK` at an event, so does the instance, and, when the tree accepts the
//! event, the two states stay related (`crel_i`) or the check has set `lost`
//! (`lemma_ci_step`). A retag through a pointer created from an integer or a tag of a wildcard
//! tree sets `lost` in the check (the wrappers' rule past a loop head, through the unknown tag
//! too while the allocation has a wildcard tree); an access or a deallocation through one
//! reports.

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
use crate::watched_kcompose::{lemma_m6_bit6, kpick};

verus! {

// =============================================================================================
// The check's steps
// =============================================================================================

/// Undoing a reset of a driver whose state the event changed gives the driver with that state.
pub proof fn lemma_cunreset_state(d: XDrv, ev: TEv, s: KState)
    requires
        evptr(ev) is Some,
    ensures
        cunreset(XDrv { s, ..creset(d, ev) }, d, ev) == (XDrv { s, ..d }),
{
    match evq(d, ev) {
        Some(q) => {
            let x = XDrv { s, ..creset(d, ev) };
            assert(x.tags.update(q as int, d.tags[q as int]) =~= d.tags);
        },
        None => {},
    }
}

/// The check's step on an access after a loop head.
pub proof fn lemma_cnext_i_access(chk: spec_fn(nat) -> u8, d: XDrv, p: TPtr, wr: bool, rs: bool)
    ensures
        cnext_i(chk, d, TEv::Access(p, wr), rs) == (kaccess(d.s, cptag(d, p, rs), wr, true).0,
            XDrv { s: kaccess(d.s, cptag(d, p, rs), wr, true).1, ..d }),
{
    hide(kaccess);
    let ev = TEv::Access(p, wr);
    if rs {
        lemma_creset_parts(d, ev, p);
        lemma_cunreset_state(d, ev, kaccess(d.s, cptag(d, p, rs), wr, true).1);
    }
}

/// The check's step on a deallocation after a loop head.
pub proof fn lemma_cnext_i_dealloc(chk: spec_fn(nat) -> u8, d: XDrv, p: TPtr, rs: bool)
    ensures
        cnext_i(chk, d, TEv::Dealloc(p), rs) == (kdealloc(d.s, cptag(d, p, rs), true).0, XDrv {
            s: kdealloc(d.s, cptag(d, p, rs), true).1,
            ..d
        }),
{
    hide(kdealloc);
    let ev = TEv::Dealloc(p);
    if rs {
        lemma_creset_parts(d, ev, p);
        lemma_cunreset_state(d, ev, kdealloc(d.s, cptag(d, p, rs), true).1);
    }
}

/// The check's step on an exposure after a loop head: `kexpose`'s state, or `many_exposed` set
/// when the slots cannot follow the exposure.
pub proof fn lemma_cnext_i_expose(chk: spec_fn(nat) -> u8, d: XDrv, p: TPtr, rs: bool)
    ensures
        cnext_i(chk, d, TEv::Expose(p), rs) == (WATCHED_OK, XDrv {
            s: cexp_state(d, cptag(d, p, rs), kexpose(d.s, cptag(d, p, rs), true).0),
            ..d
        }),
{
    hide(kexpose);
    let ev = TEv::Expose(p);
    let ck = cptag(d, p, rs);
    let st = cexp_state(d, ck, kexpose(d.s, ck, true).0);
    if rs {
        lemma_creset_parts(d, ev, p);
        lemma_cunreset_state(d, ev, st);
    }
}

/// The check's protector end after a loop head: as with `many_exposed`, restored after.
pub proof fn lemma_cnext_i_end(chk: spec_fn(nat) -> u8, d: XDrv, t: nat, rs: bool)
    ensures
        cnext_i(chk, d, TEv::EndProt(t), rs) == (if t < d.tags.len() {
            (kend(kmany(d.s), d.tags[t as int]).0, XDrv {
                s: KState { many_exposed: d.s.many_exposed, ..kend(kmany(d.s), d.tags[t as int]).1 },
                ..d
            })
        } else {
            (WATCHED_OK, d)
        }),
{
    hide(kend);
    let ev = TEv::EndProt(t);
    assert(evq(d, ev) is None);
    assert(creset(d, ev) == d);
    assert(cunreset(xnext_i(chk, d, ev).1, d, ev) == xnext_i(chk, d, ev).1);
}

/// `lost` set after undoing a reset is `lost` set before.
pub proof fn lemma_cunreset_lost(r: XDrv, d: XDrv, ev: TEv)
    ensures
        cunreset(XDrv { s: KState { lost: true, ..r.s }, ..r }, d, ev) == (XDrv {
            s: KState { lost: true, ..cunreset(r, d, ev).s },
            ..cunreset(r, d, ev)
        }),
{
}

/// The check's step on a retag after a loop head: `cnew` from its read, with the pointer's code
/// (unknown if reset), and `lost` set when `kwild_parent` names the parent.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cnext_i_retag(chk: spec_fn(nat) -> u8, d: XDrv, p: TPtr, g: Retag, rs: bool)
    ensures
        ({
            let ck = cptag(d, p, rs);
            let rd = cread(d.s, ck, g);
            let d2 = cnew(chk(d.tags.len() as nat), d, ck, p, g, rd.1);
            &&& cnext_i(chk, d, TEv::Retag(p, g), rs).0 == rd.0
            &&& cnext_i(chk, d, TEv::Retag(p, g), rs).1 == (if kwild_parent(d.s, ck) {
                XDrv { s: KState { lost: true, ..d2.s }, ..d2 }
            } else {
                d2
            })
        }),
{
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(kaccess);
    hide(cnew);
    hide(kwild_parent);
    hide(xnext);
    hide(xnew);
    hide(cread);
    hide(cunreset);
    let ev = TEv::Retag(p, g);
    let ck = cptag(d, p, rs);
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
    assert(xfeasible(dr, ev));
    assert(cstep(chk, d, ev, rs, r.0, d0));
    lemma_cstep_retag(chk, d, p, g, rs, r.0, d0);
    assert(dr.s == d.s && xtag(dr, p) == ck) by {
        if rs {
            lemma_creset_parts(d, ev, p);
        }
    }
    if rs {
        lemma_cunreset_lost(r.1, d, ev);
    }
}

// =============================================================================================
// One event
// =============================================================================================

/// The facts an event lemma after a loop head takes: the instance's step (theorem 19's run),
/// and the check's `OK`, with its choice at a retag (`cchoice_w`).
pub open spec fn cev_pre_i(ch: spec_fn(nat) -> u8, chk: spec_fn(nat) -> u8, a: AbsState, dc: XDrv,
    dk: XDrv, ev: TEv, rs: bool, codec: u8, dc2: XDrv) -> bool {
    &&& cctx_i(a, dc)
    &&& crel_i(a, dc, dk)
    &&& xstep(ch, dc, ev, codec, dc2)
    &&& cnext_i(chk, dk, ev, rs).0 == WATCHED_OK
    &&& ev is Retag && xadds(dc, ev->Retag_0, ev->Retag_1) ==> chk(dc.tags.len() as nat)
        == cchoice_w(cread(dc.s, xtag(dc, ev->Retag_0), ev->Retag_1).1, xtag(dc, ev->Retag_0),
        ev->Retag_1, ch(dc.tags.len() as nat))
}

/// What an event lemma after a loop head gives: the instance's `OK`, and the relation, or the
/// check's `lost`, after the event.
pub open spec fn cev_post_i(a: AbsState, dc: XDrv, dk: XDrv, ev: TEv, codec: u8, dc2: XDrv,
    dk2: XDrv) -> bool {
    &&& codec == WATCHED_OK
    &&& tree_step(a, ev) is Ok ==> crel_i(tree_step(a, ev)->Ok_0, dc2, dk2) || dk2.s.lost
    &&& dk.tags.len() <= dk2.tags.len()
    &&& forall|q: int| 0 <= q < dk.tags.len() ==> #[trigger] dk2.tags[q] == dk.tags[q]
}

/// An event that is not a retag: the relation through `crel_res_i`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_ci_plain_post(a: AbsState, dc: XDrv, dk: XDrv, ev: TEv, sc: KState,
    sk: KState)
    requires
        cctx_i(a, dc),
        crel_i(a, dc, dk),
        !(ev is Retag),
        crel_res_i(dc, dk, sc, sk),
    ensures
        cev_post_i(a, dc, dk, ev, WATCHED_OK, (XDrv { s: sc, ..dc }), (XDrv { s: sk, ..dk })),
{
    hide(crel_i);
    hide(cctx_i);
    hide(crel_res_i);
    lemma_cctx_i_get(a, dc);
    if tree_step(a, ev) is Ok {
        lemma_step_anc(a, ev);
        lemma_crel_i_state(a, tree_step(a, ev)->Ok_0, dc, dk, sc, sk);
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_ci_ev_access(ch: spec_fn(nat) -> u8, chk: spec_fn(nat) -> u8, a: AbsState,
    dc: XDrv, dk: XDrv, ev: TEv, rs: bool, codec: u8, dc2: XDrv)
    requires
        cev_pre_i(ch, chk, a, dc, dk, ev, rs, codec, dc2),
        ev is Access,
    ensures
        cev_post_i(a, dc, dk, ev, codec, dc2, cnext_i(chk, dk, ev, rs).1),
{
    hide(kaccess);
    hide(crel_i);
    hide(cctx_i);
    hide(crel_res_i);
    hide(cnext_i);
    let p = ev->Access_0;
    let wr = ev->Access_1;
    lemma_cnext_i_access(chk, dk, p, wr, rs);
    let ck = cptag(dk, p, rs);
    assert(ck == xtag(dk, p) || ck == WATCHED_UNKNOWN_TAG);
    lemma_ci_access(a, dc, dk, p, wr, ck);
    lemma_ci_plain_post(a, dc, dk, ev, kaccess(dc.s, xtag(dc, p), wr, true).1, kaccess(dk.s, ck,
        wr, true).1);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_ci_ev_dealloc(ch: spec_fn(nat) -> u8, chk: spec_fn(nat) -> u8, a: AbsState,
    dc: XDrv, dk: XDrv, ev: TEv, rs: bool, codec: u8, dc2: XDrv)
    requires
        cev_pre_i(ch, chk, a, dc, dk, ev, rs, codec, dc2),
        ev is Dealloc,
    ensures
        cev_post_i(a, dc, dk, ev, codec, dc2, cnext_i(chk, dk, ev, rs).1),
{
    hide(kdealloc);
    hide(crel_i);
    hide(cctx_i);
    hide(crel_res_i);
    hide(cnext_i);
    let p = ev->Dealloc_0;
    lemma_cnext_i_dealloc(chk, dk, p, rs);
    let ck = cptag(dk, p, rs);
    assert(ck == xtag(dk, p) || ck == WATCHED_UNKNOWN_TAG);
    lemma_ci_dealloc(a, dc, dk, p, ck);
    lemma_ci_plain_post(a, dc, dk, ev, kdealloc(dc.s, xtag(dc, p), true).1, kdealloc(dk.s, ck,
        true).1);
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_ci_ev_expose(ch: spec_fn(nat) -> u8, chk: spec_fn(nat) -> u8, a: AbsState,
    dc: XDrv, dk: XDrv, ev: TEv, rs: bool, codec: u8, dc2: XDrv)
    requires
        cev_pre_i(ch, chk, a, dc, dk, ev, rs, codec, dc2),
        ev is Expose,
    ensures
        cev_post_i(a, dc, dk, ev, codec, dc2, cnext_i(chk, dk, ev, rs).1),
{
    hide(kexpose);
    hide(crel_i);
    hide(cctx_i);
    hide(crel_res_i);
    hide(cnext_i);
    hide(cexp_state);
    let p = ev->Expose_0;
    lemma_cnext_i_expose(chk, dk, p, rs);
    let ck = cptag(dk, p, rs);
    let c = xtag(dc, p);
    let f = kexpose(dk.s, ck, true).0;
    lemma_ci_expose(a, dc, dk, c, ck, f);
    lemma_ci_plain_post(a, dc, dk, ev, kexpose(dc.s, c, true).1, cexp_state(dk, ck, f));
}

#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_ci_ev_end(ch: spec_fn(nat) -> u8, chk: spec_fn(nat) -> u8, a: AbsState,
    dc: XDrv, dk: XDrv, ev: TEv, rs: bool, codec: u8, dc2: XDrv)
    requires
        cev_pre_i(ch, chk, a, dc, dk, ev, rs, codec, dc2),
        ev is EndProt,
    ensures
        cev_post_i(a, dc, dk, ev, codec, dc2, cnext_i(chk, dk, ev, rs).1),
{
    hide(kend);
    hide(kend_plan);
    hide(kend_skip);
    hide(kend_acc);
    hide(crel_i);
    hide(cctx_i);
    hide(crel_res_i);
    hide(cnext_i);
    hide(kmany);
    let t = ev->EndProt_0;
    lemma_cnext_i_end(chk, dk, t, rs);
    lemma_ci_get(a, dc, dk, 0);
    if t < dk.tags.len() {
        let c = dk.tags[t as int];
        lemma_kend_many_restore(dk.s, c);
        lemma_kend_many_same(dk.s, c);
        lemma_krestore(kend(dk.s, c).1);
        assert((KState { many_exposed: dk.s.many_exposed, ..kend(kmany(dk.s), c).1 }) == kend(
            dk.s, c).1);
    }
    assert(cend_r(dk, t).0 == WATCHED_OK);
    assert(cend_pre2(a, dc, dk, t));
    lemma_ci_end(a, dc, dk, t);
    if t >= dc.tags.len() {
        assert(dc2 == XDrv { s: dc.s, ..dc });
        assert(cend_r(dk, t).1 == dk.s);
        assert(XDrv { s: dk.s, ..dk } == dk);
    }
    lemma_ci_plain_post(a, dc, dk, ev, cend_r(dc, t).1, cend_r(dk, t).1);
}

// =============================================================================================
// Retags
// =============================================================================================

/// Without a wildcard tree, the instance's codes are of the allocation's own tree.
pub proof fn lemma_xtree0(a: AbsState, dc: XDrv, q: nat)
    requires
        cctx_i(a, dc),
        q < a.count,
        dc.tags[q as int] <= 0xCDu8,
        dc.s.tree_count == 0,
    ensures
        ktree_of(dc.s, dc.tags[q as int]) == 0,
{
    lemma_cctx_i_get(a, dc);
    assert(xtag_ok(a, dc, q));
}

/// The instance's code of an event's pointer: a code, the unknown tag, or (for a pointer
/// created from an integer) the exposed tag.
pub proof fn lemma_xcode_range(a: AbsState, dc: XDrv, p: TPtr)
    requires
        cctx_i(a, dc),
    ensures
        xtag(dc, p) <= 0xCDu8 || xtag(dc, p) == WATCHED_UNKNOWN_TAG || (p is Int && xtag(dc, p)
            == WATCHED_EXPOSED_TAG),
{
    lemma_cctx_i_get(a, dc);
    match p {
        TPtr::Tag(q) => {
            if q < dc.tags.len() {
                assert(xtag_ok(a, dc, q));
            }
        },
        _ => {},
    }
}

/// A code names only filled slots of tree `tr` in a state that keeps the slots' places.
pub proof fn lemma_cnamed_place(s: KState, s2: KState, c: u8, tr: u8)
    requires
        kplace(s, s2),
        cnamed(s, c, tr),
    ensures
        cnamed(s2, c, tr),
{
    assert forall|j: int| 0 <= j < 6 && (kbelow(c) & #[trigger] kbit(j)) != 0u8 implies kslot(s2,
        j).chosen && kslot(s2, j).tree == tr by {
        lemma_kplace_j(s, s2, j);
    }
}

/// The instance's structure in a state that keeps the slots' places: the slots' ancestors and
/// the codes' slots are filled slots, held by tags of the tree.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cinst_place(a: AbsState, dc: XDrv, s1: KState)
    requires
        cctx_i(a, dc),
        kplace(dc.s, s1),
    ensures
        kanc_closed(s1),
        forall|q: int|
            0 <= q < a.count && dc.tags[q] <= 0xCDu8 ==> #[trigger] knames_chosen(s1, dc.tags[q]),
        forall|j: int| 0 <= j < 6 && #[trigger] kslot(s1, j).chosen ==> dc.hold[j] < a.count,
{
    hide(knames_chosen);
    hide(kanc_closed);
    hide(kplace);
    lemma_cctx_i_get(a, dc);
    lemma_xanc_closed(a, dc);
    reveal(kplace);
    lemma_kanc_closed_place(dc.s, s1);
    assert forall|q: int| 0 <= q < a.count && dc.tags[q] <= 0xCDu8 implies #[trigger] knames_chosen(
        s1, dc.tags[q]) by {
        reveal(knames_chosen);
        assert forall|j: int| 0 <= j < 6 && (kbelow(dc.tags[q]) & #[trigger] kbit(j)) != 0u8
            implies kslot(s1, j).chosen by {
            lemma_xnamed_chosen(a, dc, q as nat, j);
            lemma_kplace_j(dc.s, s1, j);
        }
    }
    assert forall|j: int| 0 <= j < 6 && #[trigger] kslot(s1, j).chosen implies dc.hold[j]
        < a.count by {
        lemma_kplace_j(dc.s, s1, j);
    }
}

/// `cnew` reads only the driver's tags, holds and roots.
pub proof fn lemma_cnew_drv(chn: u8, d: XDrv, d1: XDrv, ck: u8, p: TPtr, g: Retag, s1: KState)
    requires
        d1.tags == d.tags,
        d1.hold == d.hold,
        d1.roots == d.roots,
    ensures
        cnew(chn, d1, ck, p, g, s1) == cnew(chn, d, ck, p, g, s1),
{
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    assert(cnew(chn, d1, ck, p, g, s1).hold =~= cnew(chn, d, ck, p, g, s1).hold);
}

/// A retag after a loop head: the check's `OK` gives the instance's; after it the two runs are
/// related, or the check has set `lost`.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_ci_ev_retag(ch: spec_fn(nat) -> u8, chk: spec_fn(nat) -> u8, a: AbsState,
    dc: XDrv, dk: XDrv, ev: TEv, rs: bool, codec: u8, dc2: XDrv)
    requires
        cev_pre_i(ch, chk, a, dc, dk, ev, rs, codec, dc2),
        ev is Retag,
    ensures
        cev_post_i(a, dc, dk, ev, codec, dc2, cnext_i(chk, dk, ev, rs).1),
{
    hide(kaccess);
    hide(crel_i);
    hide(cctx_i);
    hide(crel_res_i);
    hide(cnew);
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(cchoice_w);
    hide(tree_access);
    hide(cnext_i);
    hide(cfill_pre);
    hide(cfill_u_pre);
    hide(cfill_c);
    hide(cfill_k);
    hide(cfill_uc);
    hide(cfill_uk);
    hide(kwild_parent);
    hide(ccode_rel);
    hide(tree_new_tag);
    hide(kplace);
    let p = ev->Retag_0;
    let g = ev->Retag_1;
    let n = dc.tags.len() as nat;
    lemma_ci_get(a, dc, dk, 0);
    lemma_cctx_i_get(a, dc);
    lemma_xstep_retag(ch, dc, p, g, codec, dc2);
    lemma_cnext_i_retag(chk, dk, p, g, rs);
    let c = xtag(dc, p);
    let ck = cptag(dk, p, rs);
    let rc = cread(dc.s, c, g);
    let rk = cread(dk.s, ck, g);
    let rd = g.covers && !new_is_cell(g);
    let dk0 = cnew(chk(n), dk, ck, p, g, rk.1);
    let dk2 = cnext_i(chk, dk, ev, rs).1;
    assert(dk2 == (if kwild_parent(dk.s, ck) {
        XDrv { s: KState { lost: true, ..dk0.s }, ..dk0 }
    } else {
        dk0
    }));
    assert(ck == xtag(dk, p) || ck == WATCHED_UNKNOWN_TAG);
    assert(rk.0 == WATCHED_OK);
    if rd {
        lemma_ci_access(a, dc, dk, p, false, ck);
    } else {
        assert(XDrv { s: dc.s, ..dc } == dc);
        assert(XDrv { s: dk.s, ..dk } == dk);
        lemma_crel_res_i_refl(a, dc, dk);
    }
    assert(codec == WATCHED_OK);
    assert(crel_res_i(dc, dk, rc.1, rk.1));
    // The tags: the check's are its old ones, and a new one if the tree creates a tag.
    lemma_cnew_parts(chk(n), dk, ck, p, g, rk.1);
    assert(dk2.tags == dk0.tags);
    if tree_step(a, ev) is Ok && !kwild_parent(dk.s, ck) {
        let b = if rd {
            tree_access(a, p, false)->Ok_0
        } else {
            a
        };
        lemma_cread_tree(a, b, p, g);
        assert(canc_kept(a, b));
        lemma_crel_i_state(a, b, dc, dk, rc.1, rk.1);
        let dc1 = XDrv { s: rc.1, ..dc };
        let dk1 = XDrv { s: rk.1, ..dk };
        assert(kplace(dc.s, rc.1)) by {
            reveal(crel_res_i);
        }
        lemma_cinst_place(a, dc, rc.1);
        lemma_xcode_range(a, dc, p);
        if ck != WATCHED_UNKNOWN_TAG {
            // Through a tag the check knows, of the allocation's own tree.
            assert(ck == xtag(dk, p));
            assert(!(p is Int)) by {
                if p is Int {
                    reveal(kwild_parent);
                }
            }
            assert(!(p is Unknown));
            let q0 = p->Tag_0;
            assert(q0 < dk.tags.len());
            assert(clive(dk, q0));
            lemma_ci_get(a, dc, dk, q0);
            assert(c == dc.tags[q0 as int]);
            assert(ck == dk.tags[q0 as int]);
            assert(c <= 0xCDu8 && ck <= 0xCDu8 && ktree_of(dk.s, ck) == ktree_of(dc.s, c)) by {
                reveal(ccode_rel);
            }
            assert(ktree_of(dc.s, c) == 0) by {
                reveal(kwild_parent);
                if dc.s.tree_count == 0 {
                    lemma_xtree0(a, dc, q0);
                }
            }
            lemma_xnamed_main(a, dc, q0);
            lemma_cnamed_place(dc.s, rc.1, c, 0u8);
            assert(ktree_of(rc.1, c) == 0) by {
                reveal(kplace);
                lemma_kplace_masks(dc.s, rc.1, c, 0u8, 0u8);
            }
            assert(cfill_pre(b, dc1, dk1, c, ck, q0)) by {
                reveal(cfill_pre);
            }
            lemma_cfill(b, dc1, dk1, c, ck, q0, g, ch(n));
            assert(cfill_c(dc1, c, q0, g, ch(n)) == dc2) by {
                reveal(cfill_c);
                lemma_cnew_drv(ch(n), dc, dc1, c, p, g, rc.1);
            }
            assert(xadds(dc, p, g));
            assert(chk(n) == cchoice_w(rc.1, c, g, ch(n)));
            assert(cfill_k(dc1, dk1, c, ck, q0, g, ch(n)) == dk2) by {
                reveal(cfill_k);
                lemma_cnew_drv(chk(n), dk, dk1, ck, p, g, rk.1);
            }
        } else {
            // Through the unknown tag, without a wildcard tree.
            assert(dk.s.tree_count == 0) by {
                reveal(kwild_parent);
            }
            assert(!rd) by {
                if rd {
                    lemma_kaccess_unknown_tag(dk.s, false);
                }
            }
            assert(b == a);
            assert(!(p is Int));
            assert(c <= 0xCDu8 ==> ktree_of(dc.s, c) == 0) by {
                if c <= 0xCDu8 {
                    let q0 = p->Tag_0;
                    lemma_xtree0(a, dc, q0);
                }
            }
            lemma_xanc_closed(a, dc);
            assert(cfill_u_pre(a, dc, dk, c, p, g)) by {
                reveal(cfill_u_pre);
                reveal(kplace);
            }
            lemma_cfill_u(a, dc, dk, c, p, g, ch(n), chk(n));
            assert(cfill_uc(dc, c, p, g, ch(n)) == dc2) by {
                reveal(cfill_uc);
            }
            assert(cfill_uk(dk, p, g, chk(n)) == dk2) by {
                reveal(cfill_uk);
            }
        }
    }
}

/// One event of the check after a loop head against the instance's.
pub proof fn lemma_ci_step(ch: spec_fn(nat) -> u8, chk: spec_fn(nat) -> u8, a: AbsState, dc: XDrv,
    dk: XDrv, ev: TEv, rs: bool, codec: u8, dc2: XDrv)
    requires
        cev_pre_i(ch, chk, a, dc, dk, ev, rs, codec, dc2),
    ensures
        cev_post_i(a, dc, dk, ev, codec, dc2, cnext_i(chk, dk, ev, rs).1),
{
    hide(cev_pre_i);
    hide(cev_post_i);
    match ev {
        TEv::Access(_, _) => lemma_ci_ev_access(ch, chk, a, dc, dk, ev, rs, codec, dc2),
        TEv::Dealloc(_) => lemma_ci_ev_dealloc(ch, chk, a, dc, dk, ev, rs, codec, dc2),
        TEv::Expose(_) => lemma_ci_ev_expose(ch, chk, a, dc, dk, ev, rs, codec, dc2),
        TEv::EndProt(_) => lemma_ci_ev_end(ch, chk, a, dc, dk, ev, rs, codec, dc2),
        TEv::Retag(_, _) => lemma_ci_ev_retag(ch, chk, a, dc, dk, ev, rs, codec, dc2),
    }
}

} // verus!
