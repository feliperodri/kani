// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Loops with contracts in runs with pointers created from integers: the paths related to the
//! instance, their goals, and theorem 30.
//!
//! Before the first loop entry the path is the instance. From the first entry on it is related
//! to the instance (`crel_i`) until the check sets `lost`, after which every verdict reports
//! (`watched_kintp.rs`). The goals are theorem 28's (the instance's report, a latch check that
//! fails, the first initialization of a tag the check does not know, the end of a base pass)
//! and one more (kind 4): a retag through a pointer created from an integer or a tag of a
//! wildcard tree, inside the iteration whose latch the path then reaches with `lost` set. A head
//! skips no such retag (`cnowild`).

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_impl::{
    WatchedSlot, check_fn, step_fn, fill_fn, cand_fn, unprotect_fn, slot_empty_fn, WATCHED_OK,
    WATCHED_EXPOSED_TAG, WATCHED_UNKNOWN_TAG, WATCHED_OTHER_TAG, WATCHED_UNKNOWN,
    WATCHED_UNKNOWN_EXPOSED,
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
use crate::watched_kinth::*;
use crate::watched_kintp::*;
use crate::watched_kloops::*;
use crate::watched_kloopsr::{CCtx, CGoal, cin, cend_of, lx_ok, cst, ccode, crs, crep};
use crate::watched_kcontractr::*;
use crate::watched_kcontract6r::*;
use crate::watched_kmulti6::{CCtx6, cw_of};
use crate::watched_kdfccm::*;
use crate::watched_kcompose::{lemma_m6_bit6, kpick};
use crate::watched_kframes::lemma_run_step;
use crate::watched_kdfccr::ctopk;
use crate::watched_kmulti6s::lemma_cst_step;
use crate::watched_kframes::{Frame, frames_ok, fheads, lemma_frames_a5, lemma_frames_cloop};

verus! {

// =============================================================================================
// The setting
// =============================================================================================

/// The setting of theorem 30's paths: theorem 19's instance, which reports at `m`; the run's loop
/// executions, each with `cl2` and `cl4`; `usable` clauses that name tags older than their loop
/// execution.
pub open spec fn cset_i(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>, us: spec_fn(nat) -> Seq<(nat, bool)>)
    -> bool {
    &&& xreport(ch, evs, tr, codes, m, d0)
    &&& a5_frames(evs)
    &&& tree_ok(evs.take(m as int))
    &&& lx_ok(evs, lx, lp)
    &&& forall|i: int| 0 <= i < lx.len() ==> #[trigger] cloop(evs, lx[i])
    &&& forall|i: nat, q: int|
        i < lx.len() && 0 <= q < us(i).len() ==> (#[trigger] us(i)[q]).0 < tree_run(evs.take(lx[
            i as int][0] as int))->Ok_0.count
}

/// The instance's run, on the events up to its report.
pub proof fn lemma_cset_i_run(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    us: spec_fn(nat) -> Seq<(nat, bool)>, l: nat)
    requires
        cset_i(ch, evs, tr, codes, m, d0, lx, lp, us),
        l <= m,
    ensures
        ({
            let e1 = evs.take(m as int + 1);
            &&& xtrace(ch, e1, tr, codes)
            &&& a5_frames(e1)
            &&& tree_ok(e1.take(l as int))
            &&& tree_ok(e1.take(m as int))
            &&& tree_ok(evs.take(l as int))
            &&& e1.take(l as int) == evs.take(l as int)
            &&& e1.take(m as int) == evs.take(m as int)
            &&& e1.len() == m + 1
            &&& m < evs.len()
            &&& forall|q: int| 0 <= q < l ==> #[trigger] codes[q] == WATCHED_OK
            &&& forall|q: int| 0 <= q <= m ==> #[trigger] e1[q] == evs[q]
        }),
{
    let e1 = evs.take(m as int + 1);
    lemma_a5_prefix(evs, (m + 1) as nat);
    assert(e1.take(l as int) =~= evs.take(l as int));
    assert(e1.take(m as int) =~= evs.take(m as int));
    lemma_tree_take_ok(evs, l as int, m as int);
}

/// The instance's state at `l`, and its step at `q`.
pub proof fn lemma_cset_i_at(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    us: spec_fn(nat) -> Seq<(nat, bool)>, q: nat)
    requires
        cset_i(ch, evs, tr, codes, m, d0, lx, lp, us),
        q <= m,
    ensures
        cctx_i(tree_run(evs.take(q as int))->Ok_0, tr[q as int]),
        xstep(ch, tr[q as int], evs[q as int], codes[q as int], tr[q as int + 1]),
        q < m ==> codes[q as int] == WATCHED_OK,
        q < m ==> tree_step(tree_run(evs.take(q as int))->Ok_0, evs[q as int]) is Ok,
        q < m ==> tree_run(evs.take(q as int + 1))->Ok_0 == tree_step(tree_run(evs.take(
            q as int))->Ok_0, evs[q as int])->Ok_0,
        q < m ==> cctx_i(tree_run(evs.take(q as int + 1))->Ok_0, tr[q as int + 1]),
        q < m ==> kall_raw_ok(tr[q as int + 1].s),
        kall_raw_ok(tr[q as int].s),
{
    let e1 = evs.take(m as int + 1);
    lemma_cset_i_run(ch, evs, tr, codes, m, d0, lx, lp, us, q);
    lemma_cctx_i_run(ch, e1, tr, codes, q);
    assert(e1.take(q as int) == evs.take(q as int));
    assert(xstep(ch, tr[q as int], e1[q as int], codes[q as int], tr[q as int + 1]));
    lemma_kraw_ok_run(ch, e1, tr, codes, q);
    if q < m {
        lemma_cset_i_run(ch, evs, tr, codes, m, d0, lx, lp, us, q + 1);
        lemma_kraw_ok_run(ch, e1, tr, codes, q + 1);
        lemma_cctx_i_run(ch, e1, tr, codes, q + 1);
        assert(e1.take(q as int + 1) == evs.take(q as int + 1));
        let cur = evs.take(q as int + 1);
        assert(cur.drop_last() =~= evs.take(q as int));
        assert(cur.last() == evs[q as int]);
        lemma_tree_prefix(cur);
    }
}

/// The instance makes the tags `cnlen` says.
pub proof fn lemma_cset_i_lens(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    us: spec_fn(nat) -> Seq<(nat, bool)>, p: nat, e: nat)
    requires
        cset_i(ch, evs, tr, codes, m, d0, lx, lp, us),
        p <= e <= m + 1,
    ensures
        clens(evs, tr, p, e),
{
    assert forall|q: int| p <= q < e implies tr[q + 1].tags.len() == cnlen(
        tr[q].tags.len() as nat, #[trigger] evs[q]) by {
        lemma_cset_i_at(ch, evs, tr, codes, m, d0, lx, lp, us, q as nat);
        lemma_xstep_len(ch, tr[q], evs[q], codes[q], tr[q + 1]);
    }
}

/// The check's choices: the instance's before the first loop entry `b0`, and after it the
/// instance's when it fills `W` or `T`, else none (`cchoice_w`), at every retag up to the
/// report.
pub open spec fn cagree_i(ch: spec_fn(nat) -> u8, chk: spec_fn(nat) -> u8, evs: Seq<TEv>,
    tr: Seq<XDrv>, b0: nat, m: nat) -> bool {
    forall|q: int|
        0 <= q <= m && #[trigger] evs[q] is Retag && xadds(tr[q], evs[q]->Retag_0, evs[q]->Retag_1)
            ==> chk(tr[q].tags.len() as nat) == (if q < b0 {
            ch(tr[q].tags.len() as nat)
        } else {
            cchoice_w(cread(tr[q].s, xtag(tr[q], evs[q]->Retag_0), evs[q]->Retag_1).1, xtag(tr[q],
                evs[q]->Retag_0), evs[q]->Retag_1, ch(tr[q].tags.len() as nat))
        })
}

// =============================================================================================
// The segments
// =============================================================================================

/// The check is related to the instance, or has set `lost` and made as many tags; with the
/// head's consistency.
pub open spec fn crl(a: AbsState, dc: XDrv, dk: XDrv) -> bool {
    &&& ckhc(dk)
    &&& crel_i(a, dc, dk) || (dk.s.lost && dk.tags.len() == dc.tags.len())
}

/// One event, `OK` in the check: the relation or `lost` after it.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_crl_step(ch: spec_fn(nat) -> u8, chk: spec_fn(nat) -> u8, a: AbsState,
    dc: XDrv, dk: XDrv, ev: TEv, rs: bool, codec: u8, dc2: XDrv)
    requires
        cctx_i(a, dc),
        tree_step(a, ev) is Ok,
        cctx_i(tree_step(a, ev)->Ok_0, dc2),
        kall_raw_ok(dc2.s),
        xstep(ch, dc, ev, codec, dc2),
        crl(a, dc, dk),
        cnext_i(chk, dk, ev, rs).0 == WATCHED_OK,
        ev is Retag && xadds(dc, ev->Retag_0, ev->Retag_1) ==> chk(dc.tags.len() as nat)
            == cchoice_w(cread(dc.s, xtag(dc, ev->Retag_0), ev->Retag_1).1, xtag(dc, ev->Retag_0),
            ev->Retag_1, ch(dc.tags.len() as nat)),
    ensures
        crl(tree_step(a, ev)->Ok_0, dc2, cnext_i(chk, dk, ev, rs).1),
        cnext_i(chk, dk, ev, rs).1.tags.len() == cnlen(dk.tags.len() as nat, ev),
        forall|x: int| 0 <= x < dk.tags.len() ==> #[trigger] cnext_i(chk, dk, ev, rs).1.tags[x]
            == dk.tags[x],
        forall|j: int|
            0 <= j < 6 && #[trigger] kslot(dk.s, j).chosen ==> kslot(cnext_i(chk, dk, ev, rs).1.s,
                j).chosen,
{
    hide(crel_i);
    hide(cctx_i);
    hide(ckhc);
    hide(cnext_i);
    hide(xstep);
    hide(cev_pre_i);
    hide(cev_post_i);
    hide(khwd);
    let a2 = tree_step(a, ev)->Ok_0;
    let dk2 = cnext_i(chk, dk, ev, rs).1;
    lemma_cnext_i_len(chk, dk, ev, rs);
    lemma_xstep_len(ch, dc, ev, codec, dc2);
    assert(kall_raw2(dk.s)) by {
        reveal(ckhc);
    }
    lemma_cnext_i_moves(chk, dk, ev, rs);
    assert forall|j: int| 0 <= j < 6 && #[trigger] kslot(dk.s, j).chosen implies kslot(dk2.s,
        j).chosen by {
        reveal(khwd);
        assert(khwj(dk.s, dk2.s, j));
    }
    if crel_i(a, dc, dk) {
        assert(dk.tags.len() == dc.tags.len() && dk.s.unknown_exposed) by {
            reveal(crel_i);
        }
        assert(cev_pre_i(ch, chk, a, dc, dk, ev, rs, codec, dc2)) by {
            reveal(cev_pre_i);
        }
        lemma_ci_step(ch, chk, a, dc, dk, ev, rs, codec, dc2);
        assert(crel_i(a2, dc2, dk2) || dk2.s.lost) by {
            reveal(cev_post_i);
        }
        if cverdict(dk.tags.len() as nat, ev) {
            lemma_cnext_i_nolost(chk, dk, ev, rs);
            assert(crel_i(a2, dc2, dk2));
            lemma_ckhc_step_i(chk, a2, dc2, dk, ev, rs);
        } else {
            lemma_ckhc_nv_step(chk, dk, ev, rs);
        }
    } else {
        assert(dk.s.lost && dk.tags.len() == dc.tags.len());
        lemma_clost_step(chk, dk, ev, rs);
        lemma_ckhc_nv_step(chk, dk, ev, rs);
    }
}

/// A segment `p..e` before the report, after the first loop entry, with every verdict of the
/// check `OK`: the relation or `lost` at its end, the tags kept, the slots kept filled.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_cseg_i(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>, us: spec_fn(nat) -> Seq<(nat, bool)>,
    b0: nat, rho: spec_fn(nat) -> bool, chk: spec_fn(nat) -> u8, p: nat, e: nat, d: XDrv)
    requires
        cset_i(ch, evs, tr, codes, m, d0, lx, lp, us),
        cagree_i(ch, chk, evs, tr, b0, m),
        b0 <= p <= e <= m,
        crl(tree_run(evs.take(p as int))->Ok_0, tr[p as int], d),
        forall|q: nat| p <= q < e ==> #[trigger] ccode_i(chk, evs, rho, p, q, d) == WATCHED_OK,
    ensures
        ({
            let de = cst_i(chk, evs, rho, p, e, d);
            &&& crl(tree_run(evs.take(e as int))->Ok_0, tr[e as int], de)
            &&& d.tags.len() <= de.tags.len()
            &&& forall|x: int| 0 <= x < d.tags.len() ==> #[trigger] de.tags[x] == d.tags[x]
            &&& forall|j: int|
                0 <= j < 6 && #[trigger] kslot(d.s, j).chosen ==> kslot(de.s, j).chosen
        }),
    decreases e - p,
{
    hide(crl);
    hide(cnext_i);
    hide(cst_i);
    hide(ccode_i);
    hide(cset_i);
    hide(cagree_i);
    hide(cctx_i);
    hide(xstep);
    if e > p {
        let u = (e - 1) as nat;
        lemma_cseg_i(ch, evs, tr, codes, m, d0, lx, lp, us, b0, rho, chk, p, u, d);
        lemma_cst_i_step(chk, evs, rho, p, u, d);
        let du = cst_i(chk, evs, rho, p, u, d);
        assert(ccode_i(chk, evs, rho, p, u, d) == WATCHED_OK);
        lemma_cset_i_at(ch, evs, tr, codes, m, d0, lx, lp, us, u);
        let a = tree_run(evs.take(u as int))->Ok_0;
        let ev = evs[u as int];
        assert(ev is Retag && xadds(tr[u as int], ev->Retag_0, ev->Retag_1) ==> chk(
            tr[u as int].tags.len() as nat) == cchoice_w(cread(tr[u as int].s, xtag(tr[u as int],
            ev->Retag_0), ev->Retag_1).1, xtag(tr[u as int], ev->Retag_0), ev->Retag_1, ch(
            tr[u as int].tags.len() as nat))) by {
            reveal(cagree_i);
        }
        lemma_crl_step(ch, chk, a, tr[u as int], du, ev, rho(u), codes[u as int], tr[u as int + 1]);
        assert(e == u + 1);
        assert(cnlen(du.tags.len() as nat, ev) >= du.tags.len());
        assert(tree_run(evs.take(e as int))->Ok_0 == tree_step(a, ev)->Ok_0);
        assert(cst_i(chk, evs, rho, p, e, d) == cnext_i(chk, du, ev, rho(u)).1);
    } else {
        lemma_cst_i_zero(chk, evs, rho, p, d);
    }
}

// =============================================================================================
// The goals
// =============================================================================================

/// An event at which the instance does not report `OK` gives a verdict.
pub proof fn lemma_xverdict(ch: spec_fn(nat) -> u8, d: XDrv, ev: TEv, code: u8, d2: XDrv)
    requires
        xstep(ch, d, ev, code, d2),
        code != WATCHED_OK,
    ensures
        cverdict(d.tags.len() as nat, ev),
{
    hide(kaccess);
    hide(kdealloc);
    hide(kexpose);
    hide(kend);
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(xnew);
}

/// The path from `p`, related to the instance or with `lost` set, reports at the instance's
/// report or before.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_creport_i(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    us: spec_fn(nat) -> Seq<(nat, bool)>, b0: nat, rho: spec_fn(nat) -> bool,
    chk: spec_fn(nat) -> u8, p: nat, d: XDrv)
    requires
        cset_i(ch, evs, tr, codes, m, d0, lx, lp, us),
        cagree_i(ch, chk, evs, tr, b0, m),
        b0 <= p <= m,
        crl(tree_run(evs.take(p as int))->Ok_0, tr[p as int], d),
    ensures
        crep_i(chk, evs, rho, p, m + 1, d),
{
    hide(crl);
    hide(crel_i);
    hide(cnext_i);
    hide(cst_i);
    hide(ccode_i);
    hide(cset_i);
    hide(cagree_i);
    hide(cctx_i);
    hide(xstep);
    hide(cev_pre_i);
    hide(cev_post_i);
    if crep_i(chk, evs, rho, p, m, d) {
        let q = choose|q: nat| p <= q < m && #[trigger] ccode_i(chk, evs, rho, p, q, d)
            != WATCHED_OK;
        assert(p <= q < m + 1);
    } else {
        assert forall|q: nat| p <= q < m implies #[trigger] ccode_i(chk, evs, rho, p, q, d)
            == WATCHED_OK by {}
        lemma_cseg_i(ch, evs, tr, codes, m, d0, lx, lp, us, b0, rho, chk, p, m, d);
        let dm = cst_i(chk, evs, rho, p, m, d);
        let a = tree_run(evs.take(m as int))->Ok_0;
        lemma_cset_i_at(ch, evs, tr, codes, m, d0, lx, lp, us, m);
        lemma_cst_i_step(chk, evs, rho, p, m, d);
        let ev = evs[m as int];
        assert(codes[m as int] != WATCHED_OK) by {
            reveal(cset_i);
        }
        if ccode_i(chk, evs, rho, p, m, d) == WATCHED_OK {
            assert(crl(a, tr[m as int], dm));
            if crel_i(a, tr[m as int], dm) {
                assert(ev is Retag && xadds(tr[m as int], ev->Retag_0, ev->Retag_1) ==> chk(
                    tr[m as int].tags.len() as nat) == cchoice_w(cread(tr[m as int].s, xtag(
                    tr[m as int], ev->Retag_0), ev->Retag_1).1, xtag(tr[m as int], ev->Retag_0),
                    ev->Retag_1, ch(tr[m as int].tags.len() as nat))) by {
                    reveal(cagree_i);
                }
                assert(cev_pre_i(ch, chk, a, tr[m as int], dm, ev, rho(m), codes[m as int],
                    tr[m as int + 1])) by {
                    reveal(cev_pre_i);
                }
                lemma_ci_step(ch, chk, a, tr[m as int], dm, ev, rho(m), codes[m as int],
                    tr[m as int + 1]);
                assert(false) by {
                    reveal(cev_post_i);
                }
            } else {
                assert(dm.s.lost && dm.tags.len() == tr[m as int].tags.len()) by {
                    reveal(crl);
                }
                lemma_xverdict(ch, tr[m as int], ev, codes[m as int], tr[m as int + 1]);
                lemma_clost_step(chk, dm, ev, rho(m));
            }
        }
        assert(ccode_i(chk, evs, rho, p, m, d) != WATCHED_OK);
    }
}

/// The latch check of the check, related to the instance, against a snapshot whose slots it
/// holds, is the instance's; with `lost` set, against a snapshot without, it fails.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_clatch_rel(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    us: spec_fn(nat) -> Seq<(nat, bool)>, b0: nat, rho: spec_fn(nat) -> bool,
    chk: spec_fn(nat) -> u8, p: nat, e: nat, d: XDrv, snap: XDrv, usi: Seq<(nat, bool)>,
    r: (u8, u8, u8, u8))
    requires
        cset_i(ch, evs, tr, codes, m, d0, lx, lp, us),
        cagree_i(ch, chk, evs, tr, b0, m),
        b0 <= p <= e <= m,
        crl(tree_run(evs.take(p as int))->Ok_0, tr[p as int], d),
        !klatch_u(tr[e as int].s, snap.s, snap.tags, usi, r.0, r.1, r.2, r.3),
        !snap.s.lost,
        forall|j: int| 0 <= j < 6 && #[trigger] kslot(snap.s, j).chosen ==> kslot(d.s, j).chosen,
        snap.tags.len() <= d.tags.len(),
        forall|x: int| 0 <= x < snap.tags.len() ==> #[trigger] d.tags[x] == snap.tags[x],
        forall|q: int| 0 <= q < usi.len() ==> (#[trigger] usi[q]).0 < snap.tags.len(),
    ensures
        crep_i(chk, evs, rho, p, e, d) || !klatch_u(cst_i(chk, evs, rho, p, e, d).s, snap.s,
            snap.tags, usi, r.0, r.1, r.2, r.3),
{
    hide(crl);
    hide(crel_i);
    hide(cnext_i);
    hide(cst_i);
    hide(ccode_i);
    hide(cset_i);
    hide(cagree_i);
    hide(klatch_u);
    if !crep_i(chk, evs, rho, p, e, d) {
        assert forall|q: nat| p <= q < e implies #[trigger] ccode_i(chk, evs, rho, p, q, d)
            == WATCHED_OK by {}
        lemma_cseg_i(ch, evs, tr, codes, m, d0, lx, lp, us, b0, rho, chk, p, e, d);
        let de = cst_i(chk, evs, rho, p, e, d);
        let a = tree_run(evs.take(e as int))->Ok_0;
        if crel_i(a, tr[e as int], de) {
            assert forall|i: int|
                0 <= i < usi.len() && snap.tags[usi[i].0 as int] <= 0xCDu8 implies cnamed(de.s,
                #[trigger] snap.tags[usi[i].0 as int], ktree_of(de.s, snap.tags[usi[i].0 as int]))
                by {
                let x = usi[i].0 as int;
                assert(de.tags[x] == snap.tags[x]);
                assert(ccode_rel(tr[e as int].s, tr[e as int].tags[x], de.s, de.tags[x])) by {
                    reveal(crel_i);
                }
            }
            lemma_clatch_i(a, tr[e as int], de, snap.s, snap.tags, usi, r);
        } else {
            assert(de.s.lost) by {
                reveal(crl);
            }
            reveal(klatch_u);
        }
    }
}

/// At a retag of the instance through a pointer created from an integer or a tag of a wildcard
/// tree, the check related to it sets `lost`, if it reports `OK`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cwild_lost(chk: spec_fn(nat) -> u8, a: AbsState, dc: XDrv, dk: XDrv, ev: TEv,
    rs: bool)
    requires
        crel_i(a, dc, dk),
        cwild_ev(dc, ev),
    ensures
        cnext_i(chk, dk, ev, rs).1.s.lost,
{
    hide(cnext_i);
    hide(crel_i);
    hide(cnew);
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(kaccess);
    let p = ev->Retag_0;
    let g = ev->Retag_1;
    lemma_cnext_i_retag(chk, dk, p, g, rs);
    let ck = cptag(dk, p, rs);
    assert(dk.tags.len() == dc.tags.len() && dk.s.tree_count == dc.s.tree_count) by {
        reveal(crel_i);
    }
    assert(kwild_parent(dk.s, ck)) by {
        match p {
            TPtr::Int => {},
            TPtr::Tag(e) => {
                assert(e < dc.tags.len());
                if !rs {
                    assert(ccode_rel(dc.s, dc.tags[e as int], dk.s, dk.tags[e as int])) by {
                        reveal(crel_i);
                    }
                }
            },
            TPtr::Unknown => {},
        }
    }
}

/// A path related to the instance, or with `lost` set, through a retag of the instance through
/// a pointer created from an integer or a tag of a wildcard tree, reports or fails its latch
/// check against a snapshot that has not set `lost`.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_cwild_rel(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    us: spec_fn(nat) -> Seq<(nat, bool)>, b0: nat, rho: spec_fn(nat) -> bool,
    chk: spec_fn(nat) -> u8, p: nat, q: nat, e: nat, d: XDrv, snap: XDrv, usi: Seq<(nat, bool)>,
    r: (u8, u8, u8, u8))
    requires
        cset_i(ch, evs, tr, codes, m, d0, lx, lp, us),
        cagree_i(ch, chk, evs, tr, b0, m),
        b0 <= p <= q < e,
        q <= m,
        crl(tree_run(evs.take(p as int))->Ok_0, tr[p as int], d),
        cwild_ev(tr[q as int], evs[q as int]),
        !snap.s.lost,
    ensures
        crep_i(chk, evs, rho, p, e, d) || !klatch_u(cst_i(chk, evs, rho, p, e, d).s, snap.s,
            snap.tags, usi, r.0, r.1, r.2, r.3),
{
    hide(crl);
    hide(crel_i);
    hide(cnext_i);
    hide(cst_i);
    hide(ccode_i);
    hide(cset_i);
    hide(cagree_i);
    hide(klatch_u);
    hide(cctx_i);
    hide(xstep);
    hide(ckhc);
    if crep_i(chk, evs, rho, p, q + 1, d) {
        let y = choose|y: nat| p <= y < q + 1 && #[trigger] ccode_i(chk, evs, rho, p, y, d)
            != WATCHED_OK;
        assert(p <= y < e);
        return;
    }
    assert forall|y: nat| p <= y < q implies #[trigger] ccode_i(chk, evs, rho, p, y, d)
        == WATCHED_OK by {
        assert(!(ccode_i(chk, evs, rho, p, y, d) != WATCHED_OK && p <= y < q + 1));
    }
    assert(ccode_i(chk, evs, rho, p, q, d) == WATCHED_OK) by {
        assert(!(ccode_i(chk, evs, rho, p, q, d) != WATCHED_OK && p <= q < q + 1));
    }
    if q == m {
        lemma_creport_i(ch, evs, tr, codes, m, d0, lx, lp, us, b0, rho, chk, p, d);
        return;
    }
    lemma_cseg_i(ch, evs, tr, codes, m, d0, lx, lp, us, b0, rho, chk, p, q, d);
    let dq = cst_i(chk, evs, rho, p, q, d);
    let a = tree_run(evs.take(q as int))->Ok_0;
    let ev = evs[q as int];
    lemma_cset_i_at(ch, evs, tr, codes, m, d0, lx, lp, us, q);
    lemma_cst_i_step(chk, evs, rho, p, q, d);
    assert(ev is Retag && xadds(tr[q as int], ev->Retag_0, ev->Retag_1) ==> chk(
        tr[q as int].tags.len() as nat) == cchoice_w(cread(tr[q as int].s, xtag(tr[q as int],
        ev->Retag_0), ev->Retag_1).1, xtag(tr[q as int], ev->Retag_0), ev->Retag_1, ch(
        tr[q as int].tags.len() as nat))) by {
        reveal(cagree_i);
    }
    lemma_crl_step(ch, chk, a, tr[q as int], dq, ev, rho(q), codes[q as int], tr[q as int + 1]);
    let dq1 = cst_i(chk, evs, rho, p, q + 1, d);
    assert(dq1 == cnext_i(chk, dq, ev, rho(q)).1);
    assert(dq1.s.lost) by {
        if crel_i(a, tr[q as int], dq) {
            lemma_cwild_lost(chk, a, tr[q as int], dq, ev, rho(q));
        } else {
            assert(dq.s.lost) by {
                reveal(crl);
            }
            lemma_clost_step(chk, dq, ev, rho(q));
        }
    }
    assert(ckhc(dq1)) by {
        reveal(crl);
    }
    lemma_clost_latch(chk, evs, rho, tr, q + 1, e, dq1, snap, usi, r);
    lemma_cst_i_split(chk, evs, rho, p, q + 1, e, d);
    if crep_i(chk, evs, rho, q + 1, e, dq1) {
        lemma_crep_i_split(chk, evs, rho, p, q + 1, e, d);
    }
}

// =============================================================================================
// A slot dead at the entry that comes back
// =============================================================================================

/// A pointer with a wildcard part: created from an integer, or with a tag of a wildcard tree.
pub open spec fn fwild_ptr(a: AbsState, p: TPtr) -> bool {
    match p {
        TPtr::Int => true,
        TPtr::Tag(e) => e < a.count && !a.nodes[eff(a, e)].main,
        TPtr::Unknown => false,
    }
}

/// An access through a pointer with a wildcard part, which may initialize tags it does not go
/// through.
pub open spec fn fwild_ev(a: AbsState, ev: TEv) -> bool {
    match ev {
        TEv::Access(p, _) => fwild_ptr(a, p),
        TEv::Dealloc(p) => fwild_ptr(a, p),
        TEv::Retag(p, g) => g.covers && !new_is_cell(g) && fwild_ptr(a, p),
        _ => false,
    }
}

/// An access through a tag of the allocation's own tree initializes `t` only if `t` is an
/// ancestor of the tag it goes through.
pub proof fn lemma_access_init_i(a: AbsState, e: nat, wr: bool, t: nat)
    requires
        ti(a),
        e < a.count,
        a.nodes[eff(a, e)].main,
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

/// An access, deallocation or read of a retag through `p` initializes `t` only if `t` is an
/// ancestor of `p`'s tag, or `p` has a wildcard part.
pub proof fn lemma_ptr_init_i(a: AbsState, p: TPtr, wr: bool, t: nat)
    requires
        ti(a),
        tree_access(a, p, wr) is Ok,
        t < a.count,
        !a.nodes[t].initialized,
        tree_access(a, p, wr)->Ok_0.nodes[t].initialized,
    ensures
        fwild_ptr(a, p) || (p is Tag && p->Tag_0 < a.count && a.nodes[p->Tag_0].ancestors.contains(
            t)),
{
    match p {
        TPtr::Tag(e) => {
            assert(e < a.count);
            if a.nodes[eff(a, e)].main {
                lemma_access_init_i(a, e, wr, t);
            }
        },
        _ => {},
    }
}

/// The first initialization of a tag that is not a `Cell` is an event that reaches it locally
/// through a pointer (`finit_ev`), or an access with a wildcard part (`fwild_ev`).
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_first_init_i(a: AbsState, ev: TEv, t: nat)
    requires
        ti(a),
        tree_step(a, ev) is Ok,
        t < a.count,
        !a.nodes[t].cell,
        !a.nodes[t].initialized,
        tree_step(a, ev)->Ok_0.nodes[t].initialized,
    ensures
        finit_ev(a, ev, t) || fwild_ev(a, ev),
{
    hide(tree_access);
    match ev {
        TEv::Access(p, wr) => {
            lemma_ptr_init_i(a, p, wr, t);
        },
        TEv::Dealloc(p) => {
            assert(tree_access(a, p, true) is Ok);
            lemma_ptr_init_i(a, p, true, t);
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
                TPtr::Int => {
                    if !new_is_cell(g) {
                        lemma_add_node_ti_shape(c, None, g);
                    }
                },
                TPtr::Unknown => {},
            }
            assert(b.nodes[t] == c.nodes[t]);
            if rd {
                lemma_ptr_init_i(a, p, false, t);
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
                assert(a.nodes[d].main);
                lemma_tapply(a, l, f, k);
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

/// An access keeps every tag initialized that was.
pub proof fn lemma_access_init_kept_i(a: AbsState, p: TPtr, wr: bool, t: nat)
    requires
        ti(a),
        tree_access(a, p, wr) is Ok,
        t < a.count,
        a.nodes[t].initialized,
    ensures
        tree_access(a, p, wr)->Ok_0.nodes[t].initialized,
{
    match p {
        TPtr::Tag(e) => {
            let x = eff(a, e);
            if a.nodes[e].cell {
                assert(cell_ok(a, e)) by {
                    reveal(ti);
                }
            }
            if a.nodes[x].main {
                let l = local_set(a, x);
                let f = foreign_set(a, x);
                lemma_tapply(a, l, f, wr);
                let b = tapply(a, l, f, wr)->Some_0;
                assert(b.nodes[t] == apply_step(a, l, f, t, wr)->Some_0);
            } else {
                reveal(tree_wild);
                let r = lowest(a, x);
                let own = tree_set(a, r);
                let (wc, wl, wf) = wild_access(a, own, Some(r), wr);
                let l = local_set(a, x).union(wl);
                let f = ISet::new(|u: nat| own.contains(u) && !a.nodes[x].ancestors.contains(u)
                    && !a.nodes[u].cell).union(wf);
                lemma_tapply(a, l, f, wr);
                let b = tapply(a, l, f, wr)->Some_0;
                assert(b.nodes[t] == apply_step(a, l, f, t, wr)->Some_0);
            }
        },
        TPtr::Int => {
            reveal(tree_wild);
            let (wc, wl, wf) = wild_access(a, ISet::empty(), None, wr);
            lemma_tapply(a, wl, wf, wr);
            let b = tapply(a, wl, wf, wr)->Some_0;
            assert(b.nodes[t] == apply_step(a, wl, wf, t, wr)->Some_0);
        },
        TPtr::Unknown => {},
    }
}

/// Initialization is never undone.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_init_step_i(a: AbsState, ev: TEv, t: nat)
    requires
        ti(a),
        tree_step(a, ev) is Ok,
        t < a.count,
        a.nodes[t].initialized,
    ensures
        tree_step(a, ev)->Ok_0.nodes[t].initialized,
{
    hide(tree_access);
    let b = tree_step(a, ev)->Ok_0;
    match ev {
        TEv::Retag(p, g) => {
            let rd = g.covers && !new_is_cell(g);
            let c = if rd {
                tree_access(a, p, false)->Ok_0
            } else {
                a
            };
            if rd {
                lemma_access_init_kept_i(a, p, false, t);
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
        TEv::Access(p, wr) => {
            lemma_access_init_kept_i(a, p, wr, t);
        },
        TEv::Dealloc(p) => {
            assert(tree_access(a, p, true) is Ok);
            lemma_access_init_kept_i(a, p, true, t);
        },
        TEv::EndProt(q) => {
            if q < a.count && end_cond(a.nodes[q]) {
                let l = local_set(a, q);
                let f = end_foreign(a, q);
                let k = a.nodes[q].perm == Perm::Active;
                lemma_tapply(a, l, f, k);
                assert(a.nodes[q].main);
                let c = tapply(a, l, f, k)->Some_0;
                assert(b == set_node(c, q, unprotect(c.nodes[q])));
                assert(c.nodes[t] == apply_step(a, l, f, t, k)->Some_0);
            } else if q < a.count {
                assert(b == set_node(a, q, unprotect(a.nodes[q])));
            }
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
    }
}

/// Initialization is never undone along a run.
pub proof fn lemma_init_run_i(evs: Seq<TEv>, j: int, k: int, t: nat)
    requires
        0 <= j <= k <= evs.len(),
        tree_ok(evs.take(k)),
        t < tree_run(evs.take(j))->Ok_0.count,
        tree_run(evs.take(j))->Ok_0.nodes[t].initialized,
    ensures
        t < tree_run(evs.take(k))->Ok_0.count,
        tree_run(evs.take(k))->Ok_0.nodes[t].initialized,
    decreases k - j,
{
    if k > j {
        let cur = evs.take(k);
        assert(cur.drop_last() =~= evs.take(k - 1));
        assert(cur.last() == evs[k - 1]);
        lemma_tree_prefix(cur);
        lemma_init_run_i(evs, j, k - 1, t);
        lemma_ti_run(evs.take(k - 1));
        lemma_count_grows(evs, k - 1, k);
        lemma_init_step_i(tree_run(evs.take(k - 1))->Ok_0, evs[k - 1], t);
    }
}

/// A filled `W` or `T` of the instance in the allocation's own tree has its tag's protector and
/// initialization (theorem 16), and its tag is not a `Cell`.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_slot_pi_i(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, l: nat, j: int)
    requires
        xtrace(ch, evs, tr, codes),
        a5_frames(evs),
        l <= evs.len(),
        tree_ok(evs.take(l as int)),
        forall|q: int| 0 <= q < l ==> #[trigger] codes[q] == WATCHED_OK,
        0 <= j < 2,
        kslot(tr[l as int].s, j).chosen,
        kslot(tr[l as int].s, j).tree == 0,
    ensures
        ({
            let a = tree_run(evs.take(l as int))->Ok_0;
            let h = tr[l as int].hold[j];
            let x = kslot(tr[l as int].s, j);
            &&& h < a.count
            &&& !a.nodes[h].cell
            &&& x.protected == a.nodes[h].protected
            &&& x.initialized == a.nodes[h].initialized
        }),
{
    hide(cctx_i);
    let a = tree_run(evs.take(l as int))->Ok_0;
    let d = tr[l as int];
    let x = kslot(d.s, j);
    let h = d.hold[j];
    lemma_cctx_i_run(ch, evs, tr, codes, l);
    lemma_cctx_i_get(a, d);
    let pend = theorem_kperm(ch, evs, tr, codes, l);
    lemma_xprel_get(a, d, pend);
    assert(xperm_j(a, d, pend, j));
    assert(xslot_ok(a, d, j));
    assert(d.s.cell & kbit(j) == 0u8);
    assert(a.nodes[h].main);
    assert(xsr(x, of_node(a.nodes[h]), x.tree == 0, pend & kbit(j) != 0u8));
}

/// A step of the instance keeps every filled slot's tag.
pub proof fn lemma_xstep_held(ch: spec_fn(nat) -> u8, d: XDrv, ev: TEv, code: u8, d2: XDrv, j: int)
    requires
        kall_raw2(d.s),
        xstep(ch, d, ev, code, d2),
        0 <= j < 6,
        kslot(d.s, j).chosen,
    ensures
        kslot(d2.s, j).chosen,
        d2.hold[j] == d.hold[j],
{
    hide(kaccess);
    hide(kend);
    hide(kexpose);
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(kdealloc);
    hide(kfwd);
    lemma_kfwd_xstep(ch, d, ev, code, d2);
    assert(kfwj(d.s, d2.s, xends(d, ev), j)) by {
        reveal(kfwd);
    }
    match ev {
        TEv::Retag(p, g) => {
            let tag = xtag(d, p);
            let rd = if g.covers && !new_is_cell(g) {
                kaccess(d.s, tag, false, true)
            } else {
                (WATCHED_OK, d.s)
            };
            if g.covers && !new_is_cell(g) {
                lemma_kfwd_access(d.s, tag, false);
                assert(kfwj(d.s, rd.1, 0u8, j)) by {
                    reveal(kfwd);
                }
            }
            assert(kslot(rd.1, j).chosen);
            let n = d.tags.len() as nat;
            lemma_knb_pick_free(rd.1, tag, true, g.covers, g.in_cell, g.freeze, g.is_shared,
                g.is_protected, ch(n), true, j);
        },
        _ => {},
    }
}

/// Along the instance's run, a filled slot keeps its tag.
pub proof fn lemma_xheld_run(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, p: nat, k: nat, j: int)
    requires
        xtrace(ch, evs, tr, codes),
        p <= k <= evs.len(),
        0 <= j < 6,
        kslot(tr[p as int].s, j).chosen,
    ensures
        kslot(tr[k as int].s, j).chosen,
        tr[k as int].hold[j] == tr[p as int].hold[j],
    decreases k - p,
{
    if k > p {
        let u = (k - 1) as nat;
        lemma_xheld_run(ch, evs, tr, codes, p, u, j);
        theorem_kraw2_run(ch, evs, tr, codes, u);
        assert(xstep(ch, tr[u as int], evs[u as int], codes[u as int], tr[u as int + 1]));
        lemma_xstep_held(ch, tr[u as int], evs[u as int], codes[u as int], tr[u as int + 1], j);
        assert(u as int + 1 == k as int);
    }
}

/// An access with a wildcard part, an access through the unknown tag, or a read through either,
/// does not report `OK` with `unknown_exposed` chosen.
pub proof fn lemma_kaccess_wild_code(s: KState, c: u8, wr: bool)
    requires
        s.unknown_exposed,
        c == WATCHED_EXPOSED_TAG || c > 0xCDu8 || (s.tree_count != 0 && ktree_of(s, c) != 0),
    ensures
        kaccess(s, c, wr, true).0 != WATCHED_OK,
{
    hide(kwild);
    hide(kapply);
    hide(kwrote);
    hide(ktree_of);
    assert(WATCHED_UNKNOWN != WATCHED_OK && WATCHED_UNKNOWN_EXPOSED != WATCHED_OK);
}

/// An event that reaches memory through a pointer whose code fails as above does not report
/// `OK`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_cnext_i_badptr(chk: spec_fn(nat) -> u8, d: XDrv, ev: TEv, rs: bool, p: TPtr)
    requires
        ev == TEv::Access(p, ev->Access_1) || ev == TEv::Dealloc(p) || (ev is Retag
            && ev->Retag_0 == p && ev->Retag_1.covers && !new_is_cell(ev->Retag_1)),
        forall|wr: bool| #[trigger] kaccess(d.s, cptag(d, p, rs), wr, true).0 != WATCHED_OK,
    ensures
        cnext_i(chk, d, ev, rs).0 != WATCHED_OK,
{
    hide(kaccess);
    hide(cnext_i);
    hide(cnew);
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    match ev {
        TEv::Access(q, wr) => {
            lemma_cnext_i_access(chk, d, q, wr, rs);
            assert(kaccess(d.s, cptag(d, p, rs), wr, true).0 != WATCHED_OK);
        },
        TEv::Dealloc(q) => {
            lemma_cnext_i_dealloc(chk, d, q, rs);
            assert(kaccess(d.s, cptag(d, p, rs), true, true).0 != WATCHED_OK);
        },
        TEv::Retag(q, g) => {
            lemma_cnext_i_retag(chk, d, q, g, rs);
            assert(kaccess(d.s, cptag(d, p, rs), false, true).0 != WATCHED_OK);
        },
        _ => {},
    }
}

/// At the first initialization of a tag that a slot of the instance holds and the check does
/// not know, the check related to the instance does not report `OK`: the event goes through a
/// tag below it, which the check does not know either, or has a wildcard part.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_cfinit_rep(chk: spec_fn(nat) -> u8, a: AbsState, dc: XDrv, dk: XDrv, ev: TEv,
    rs: bool, t: nat)
    requires
        cctx_i(a, dc),
        crel_i(a, dc, dk),
        xany(dc, t),
        !clive(dk, t),
        finit_ev(a, ev, t) || fwild_ev(a, ev),
    ensures
        cnext_i(chk, dk, ev, rs).0 != WATCHED_OK,
{
    hide(cnext_i);
    hide(crel_i);
    hide(cctx_i);
    hide(kaccess);
    hide(xtag_ok);
    lemma_cctx_i_get(a, dc);
    assert(dk.tags.len() == dc.tags.len() && dk.s.unknown_exposed && dk.s.tree_count
        == dc.s.tree_count) by {
        reveal(crel_i);
    }
    let p: TPtr = match ev {
        TEv::Access(q, _) => q,
        TEv::Dealloc(q) => q,
        TEv::Retag(q, _) => q,
        _ => TPtr::Unknown,
    };
    assert(ev == TEv::Access(p, ev->Access_1) || ev == TEv::Dealloc(p) || (ev is Retag
        && ev->Retag_0 == p && ev->Retag_1.covers && !new_is_cell(ev->Retag_1)));
    let ck = cptag(dk, p, rs);
    if finit_ev(a, ev, t) {
        let q = p->Tag_0;
        assert(p is Tag && q < a.count && a.nodes[q].ancestors.contains(t));
        let j = choose|j: int| 0 <= j < 6 && xheld(dc, j, t);
        assert(0 <= j < 6 && xheld(dc, j, t)) by {
            assert(xheld(dc, 0, t) || xheld(dc, 1, t) || xheld(dc, 2, t) || xheld(dc, 3, t)
                || xheld(dc, 4, t) || xheld(dc, 5, t));
        }
        assert(!clive(dk, q)) by {
            reveal(crel_i);
            assert(kslot(dc.s, j).chosen && a.nodes[q].ancestors.contains(dc.hold[j]));
        }
        assert(ck == WATCHED_UNKNOWN_TAG);
    } else {
        match p {
            TPtr::Int => {},
            TPtr::Tag(e) => {
                assert(e < a.count && !a.nodes[eff(a, e)].main);
                if !rs {
                    let cc = dc.tags[e as int];
                    assert(xtag_ok(a, dc, e));
                    assert(cc == WATCHED_UNKNOWN_TAG || (cc <= 0xCDu8 && ktree_of(dc.s, cc) != 0
                        && 1 <= ktree_of(dc.s, cc) <= dc.s.tree_count)) by {
                        reveal(xtag_ok);
                    }
                    assert(ccode_rel(dc.s, cc, dk.s, dk.tags[e as int])) by {
                        reveal(crel_i);
                    }
                }
            },
            TPtr::Unknown => {},
        }
    }
    assert forall|wr: bool| #[trigger] kaccess(dk.s, ck, wr, true).0 != WATCHED_OK by {
        lemma_kaccess_wild_code(dk.s, ck, wr);
    }
    lemma_cnext_i_badptr(chk, dk, ev, rs, p);
}

/// A slot dead at the entry that comes back: the path from `p`, related to the instance or with
/// `lost` set, that does not know tag `t` (held by a slot of the instance, not a `Cell`, not
/// initialized at `p` and initialized at `pos + 1`), reports at `pos` or before.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_crevive_i(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    us: spec_fn(nat) -> Seq<(nat, bool)>, b0: nat, rho: spec_fn(nat) -> bool,
    chk: spec_fn(nat) -> u8, p: nat, d: XDrv, t: nat, pos: nat)
    requires
        cset_i(ch, evs, tr, codes, m, d0, lx, lp, us),
        cagree_i(ch, chk, evs, tr, b0, m),
        b0 <= p <= pos < m,
        crl(tree_run(evs.take(p as int))->Ok_0, tr[p as int], d),
        t < d.tags.len(),
        d.tags[t as int] == WATCHED_UNKNOWN_TAG,
        xany(tr[p as int], t),
        t < tree_run(evs.take(p as int))->Ok_0.count,
        !tree_run(evs.take(p as int))->Ok_0.nodes[t].cell,
        !tree_run(evs.take(p as int))->Ok_0.nodes[t].initialized,
        tree_run(evs.take(pos as int + 1))->Ok_0.nodes[t].initialized,
    ensures
        crep_i(chk, evs, rho, p, pos + 1, d),
{
    hide(crl);
    hide(crel_i);
    hide(cnext_i);
    hide(cst_i);
    hide(ccode_i);
    hide(cset_i);
    hide(cagree_i);
    hide(cctx_i);
    hide(xstep);
    hide(ckhc);
    let e1 = evs.take(m as int + 1);
    lemma_cset_i_run(ch, evs, tr, codes, m, d0, lx, lp, us, pos + 1);
    let q = lemma_first_init_at(evs, p as int, pos as int + 1, t) as nat;
    if crep_i(chk, evs, rho, p, q, d) {
        let y = choose|y: nat| p <= y < q && #[trigger] ccode_i(chk, evs, rho, p, y, d)
            != WATCHED_OK;
        assert(p <= y < pos + 1);
        return;
    }
    assert forall|y: nat| p <= y < q implies #[trigger] ccode_i(chk, evs, rho, p, y, d)
        == WATCHED_OK by {}
    lemma_cseg_i(ch, evs, tr, codes, m, d0, lx, lp, us, b0, rho, chk, p, q, d);
    let dq = cst_i(chk, evs, rho, p, q, d);
    let aq = tree_run(evs.take(q as int))->Ok_0;
    let ap = tree_run(evs.take(p as int))->Ok_0;
    let ev = evs[q as int];
    assert(dq.tags[t as int] == WATCHED_UNKNOWN_TAG);
    assert(!clive(dq, t));
    // The instance's slot still holds `t`.
    let j = choose|j: int| 0 <= j < 6 && xheld(tr[p as int], j, t);
    assert(0 <= j < 6 && xheld(tr[p as int], j, t)) by {
        let d1 = tr[p as int];
        assert(xheld(d1, 0, t) || xheld(d1, 1, t) || xheld(d1, 2, t) || xheld(d1, 3, t) || xheld(
            d1, 4, t) || xheld(d1, 5, t));
    }
    lemma_xheld_run(ch, e1, tr, codes, p, q, j);
    assert(xheld(tr[q as int], j, t));
    assert(xany(tr[q as int], t));
    // `t` is still not a `Cell`, and this event initializes it first.
    lemma_tree_take_ok(evs, q as int, q as int + 1);
    lemma_shape_run(evs, p as int, q as int);
    assert(same_shape(aq.nodes[t], ap.nodes[t]));
    lemma_run_step(evs, q as int);
    lemma_first_init_i(aq, ev, t);
    lemma_cset_i_at(ch, evs, tr, codes, m, d0, lx, lp, us, q);
    lemma_cst_i_step(chk, evs, rho, p, q, d);
    if crel_i(aq, tr[q as int], dq) {
        lemma_cfinit_rep(chk, aq, tr[q as int], dq, ev, rho(q), t);
    } else {
        assert(dq.s.lost) by {
            reveal(crl);
        }
        assert(cverdict(dq.tags.len() as nat, ev));
        lemma_clost_step(chk, dq, ev, rho(q));
    }
    assert(ccode_i(chk, evs, rho, p, q, d) != WATCHED_OK);
}

// =============================================================================================
// The heads
// =============================================================================================

/// The head's conditions at head `hh` of a loop execution with heads `ls`, entry `b`, the
/// check's snapshot `de`, the roots `r` and the `usable` clauses `usi`: the latch check of the
/// instance with the `usable` clauses against the snapshot passes, no slot dead at the entry has
/// come back, and the skipped iterations hold no retag through a pointer created from an integer
/// or a tag of a wildcard tree.
pub open spec fn cgood_i(evs: Seq<TEv>, tr: Seq<XDrv>, ls: Seq<nat>, de: XDrv, b: nat,
    r: (u8, u8, u8, u8), usi: Seq<(nat, bool)>, hh: int) -> bool {
    &&& klatch_u(tr[ls[hh] as int].s, de.s, de.tags, usi, r.0, r.1, r.2, r.3)
    &&& cnorevive(tr, de, b, ls[hh])
    &&& cnowild(evs, tr, b, ls[hh])
}

/// The first head among `h..=ht` where the head's conditions fail, if any.
pub proof fn lemma_cbad_i(evs: Seq<TEv>, tr: Seq<XDrv>, ls: Seq<nat>, de: XDrv, b: nat,
    r: (u8, u8, u8, u8), usi: Seq<(nat, bool)>, ht: int, h: int) -> (f: Option<int>)
    requires
        1 <= h <= ht + 1,
        ht < ls.len(),
        forall|hh: int| 1 <= hh < h ==> #[trigger] cgood_i(evs, tr, ls, de, b, r, usi, hh),
    ensures
        f is None ==> forall|hh: int|
            1 <= hh <= ht ==> #[trigger] cgood_i(evs, tr, ls, de, b, r, usi, hh),
        f is Some ==> 1 <= f->Some_0 <= ht && !cgood_i(evs, tr, ls, de, b, r, usi, f->Some_0)
            && forall|hh: int| 1 <= hh < f->Some_0 ==> #[trigger] cgood_i(evs, tr, ls, de, b, r, usi,
            hh),
    decreases ht + 1 - h,
{
    if h > ht {
        None
    } else if !cgood_i(evs, tr, ls, de, b, r, usi, h) {
        Some(h)
    } else {
        lemma_cbad_i(evs, tr, ls, de, b, r, usi, ht, h + 1)
    }
}

/// The instance's latch check against the check's snapshot related to it at the entry passes,
/// with the `usable` clauses, and no slot dead at the entry has come back there.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cgood_i_entry(a: AbsState, tr: Seq<XDrv>, b: nat, de: XDrv,
    usi: Seq<(nat, bool)>, r: (u8, u8, u8, u8))
    requires
        crel_i(a, tr[b as int], kue(de)),
        forall|q: int| 0 <= q < usi.len() ==> (#[trigger] usi[q]).0 < de.tags.len(),
    ensures
        klatch_u(tr[b as int].s, de.s, de.tags, usi, r.0, r.1, r.2, r.3),
        cnorevive(tr, de, b, b),
{
    hide(crel_i);
    hide(klatch_u);
    hide(crel_vw);
    hide(ksim_w);
    let dc = tr[b as int];
    let ke = kue(de);
    assert forall|j: int| 0 <= j < 6 implies #[trigger] kslot(ke.s, j) == kslot(de.s, j) by {}
    assert forall|i: int|
        0 <= i < usi.len() && de.tags[usi[i].0 as int] <= 0xCDu8 implies cnamed(ke.s,
        #[trigger] de.tags[usi[i].0 as int], ktree_of(ke.s, de.tags[usi[i].0 as int])) by {
        let x = usi[i].0 as int;
        assert(ccode_rel(dc.s, dc.tags[x], ke.s, ke.tags[x])) by {
            reveal(crel_i);
        }
    }
    lemma_clatch_i(a, dc, ke, de.s, de.tags, usi, r);
    lemma_klatch_refl(de.s, r.0, r.1, r.2, r.3);
    lemma_kusable_refl(de.s, de.tags, usi);
    assert(klatch(ke.s, de.s, r.0, r.1, r.2, r.3));
    assert forall|i: int| 0 <= i < usi.len() implies #[trigger] kusable(ke.s, de.s, de.tags[
        usi[i].0 as int], usi[i].1) == kusable(de.s, de.s, de.tags[usi[i].0 as int], usi[i].1) by {
    }
    assert forall|i: int| 0 <= i < usi.len() implies #[trigger] kusable(ke.s, de.s, de.tags[
        usi[i].0 as int], usi[i].1) == WATCHED_OK by {
        assert(kusable(de.s, de.s, de.tags[usi[i].0 as int], usi[i].1) == WATCHED_OK);
    }
    assert(klatch_u(ke.s, de.s, de.tags, usi, r.0, r.1, r.2, r.3)) by {
        reveal(klatch_u);
    }
    assert forall|j: int|
        0 <= j < 2 && #[trigger] kslot(dc.s, j).chosen && !kslot(de.s, j).chosen implies !kslot(
        dc.s, j).protected || !kslot(dc.s, j).initialized by {
        assert(crel_slotw(dc, ke, j)) by {
            reveal(crel_i);
            assert(j == 0 || j == 1);
        }
        reveal(crel_vw);
    }
}

/// The head state at a head whose conditions hold passes the head's check and the `usable`
/// clauses and is related to the instance.
#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
pub proof fn lemma_chead_rel_i(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    us: spec_fn(nat) -> Seq<(nat, bool)>, i: nat, de: XDrv, r: (u8, u8, u8, u8), h: int)
    requires
        cset_i(ch, evs, tr, codes, m, d0, lx, lp, us),
        i < lx.len(),
        0 <= h < lx[i as int].len(),
        lx[i as int][h] <= m,
        crel_i(tree_run(evs.take(lx[i as int][0] as int))->Ok_0, tr[lx[i as int][0] as int], kue(
            de)),
        ckhc(de),
        !de.s.lost,
        h == 0 || cgood_i(evs, tr, lx[i as int], de, lx[i as int][0], r, us(i), h),
    ensures
        ({
            let l = lx[i as int][h];
            let hh = chead_i(de, tr[l as int], de.tags.len() as nat, r);
            &&& khead_result(de.s, hh.s)
            &&& kusable_ok(hh.s, de.s, de.tags, us(i))
            &&& crel_i(tree_run(evs.take(l as int))->Ok_0, tr[l as int], hh)
            &&& ckhc(hh)
            &&& hh.tags.len() == tr[l as int].tags.len()
            &&& de.tags.len() <= hh.tags.len()
            &&& forall|q: int| 0 <= q < de.tags.len() ==> #[trigger] hh.tags[q] == de.tags[q]
            &&& forall|j: int| 0 <= j < 6 && #[trigger] kslot(de.s, j).chosen ==> kslot(hh.s, j).chosen
            &&& !hh.s.lost
        }),
{
    hide(crel_i);
    hide(ckhc);
    hide(khead_result);
    hide(klatch);
    hide(klatch_u);
    hide(cnorevive);
    hide(chead_i);
    hide(kusable_ok);
    hide(cset_i);
    hide(chead_pre_i);
    let ls = lx[i as int];
    let b = ls[0];
    let l = ls[h];
    let usi = us(i);
    let e1 = evs.take(m as int + 1);
    assert(lx_ok(evs, lx, lp) && cloop(evs, ls) && a5_frames(evs)) by {
        reveal(cset_i);
    }
    assert(cheads(evs, ls));
    assert(b <= l) by {
        if h > 0 {
            assert(ls[0] < ls[h]);
        }
    }
    lemma_cset_i_run(ch, evs, tr, codes, m, d0, lx, lp, us, l);
    lemma_cset_i_run(ch, evs, tr, codes, m, d0, lx, lp, us, b);
    lemma_cloop_take(evs, ls, (m + 1) as nat, h);
    let ab = tree_run(evs.take(b as int))->Ok_0;
    let al = tree_run(evs.take(l as int))->Ok_0;
    assert(de.tags.len() == tr[b as int].tags.len()) by {
        reveal(crel_i);
    }
    assert forall|q: int| 0 <= q < usi.len() implies (#[trigger] usi[q]).0 < de.tags.len() by {
        reveal(cset_i);
        lemma_cctx_i_run(ch, e1, tr, codes, b);
        lemma_cctx_i_get(ab, tr[b as int]);
    }
    if h == 0 {
        lemma_cgood_i_entry(ab, tr, b, de, usi, r);
    }
    assert(klatch_u(tr[l as int].s, de.s, de.tags, usi, r.0, r.1, r.2, r.3) && cnorevive(tr, de, b, l)
        && cnowild(evs, tr, b, l));
    assert(cnowild(e1, tr, b, l)) by {
        assert forall|q: int| b <= q < l implies !#[trigger] cwild_ev(tr[q], e1[q]) by {
            assert(e1[q] == evs[q]);
        }
    }
    assert(klatch(tr[l as int].s, de.s, r.0, r.1, r.2, r.3)) by {
        reveal(klatch_u);
    }
    assert(chead_pre_i(ch, e1, tr, codes, b, l, de, r)) by {
        reveal(chead_pre_i);
    }
    lemma_chead_i(ch, e1, tr, codes, b, l, de, r);
    lemma_chead_i_slots(ch, e1, tr, codes, b, l, de, r);
    let hh = chead_i(de, tr[l as int], de.tags.len() as nat, r);
    // The `usable` clauses: the head's state passes them as the instance does.
    assert forall|x: int|
        0 <= x < usi.len() && de.tags[usi[x].0 as int] <= 0xCDu8 implies cnamed(hh.s,
        #[trigger] de.tags[usi[x].0 as int], ktree_of(hh.s, de.tags[usi[x].0 as int])) by {
        let y = usi[x].0 as int;
        assert(hh.tags[y] == de.tags[y]);
        assert(ccode_rel(tr[l as int].s, tr[l as int].tags[y], hh.s, hh.tags[y])) by {
            reveal(crel_i);
        }
    }
    lemma_clatch_i(al, tr[l as int], hh, de.s, de.tags, usi, r);
    assert(kusable_ok(hh.s, de.s, de.tags, usi)) by {
        reveal(klatch_u);
    }
}

/// A path related to the instance, or with `lost` set, through a retag of the instance through
/// a pointer created from an integer or a tag of a wildcard tree, with every verdict `OK`, has
/// set `lost` after it.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_cwild_seg(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    us: spec_fn(nat) -> Seq<(nat, bool)>, b0: nat, rho: spec_fn(nat) -> bool,
    chk: spec_fn(nat) -> u8, p: nat, q: nat, x: nat, d: XDrv)
    requires
        cset_i(ch, evs, tr, codes, m, d0, lx, lp, us),
        cagree_i(ch, chk, evs, tr, b0, m),
        b0 <= p <= q < x,
        q <= m,
        crl(tree_run(evs.take(p as int))->Ok_0, tr[p as int], d),
        cwild_ev(tr[q as int], evs[q as int]),
        forall|y: nat| p <= y < x ==> #[trigger] ccode_i(chk, evs, rho, p, y, d) == WATCHED_OK,
    ensures
        cst_i(chk, evs, rho, p, x, d).s.lost,
        ckhc(cst_i(chk, evs, rho, p, x, d)),
{
    hide(crl);
    hide(crel_i);
    hide(cnext_i);
    hide(cst_i);
    hide(ccode_i);
    hide(cset_i);
    hide(cagree_i);
    hide(cctx_i);
    hide(xstep);
    hide(ckhc);
    if q == m {
        lemma_creport_i(ch, evs, tr, codes, m, d0, lx, lp, us, b0, rho, chk, p, d);
        let y = choose|y: nat| p <= y < m + 1 && #[trigger] ccode_i(chk, evs, rho, p, y, d)
            != WATCHED_OK;
        assert(false);
    }
    assert forall|y: nat| p <= y < q implies #[trigger] ccode_i(chk, evs, rho, p, y, d)
        == WATCHED_OK by {}
    lemma_cseg_i(ch, evs, tr, codes, m, d0, lx, lp, us, b0, rho, chk, p, q, d);
    let dq = cst_i(chk, evs, rho, p, q, d);
    let a = tree_run(evs.take(q as int))->Ok_0;
    let ev = evs[q as int];
    lemma_cset_i_at(ch, evs, tr, codes, m, d0, lx, lp, us, q);
    lemma_cst_i_step(chk, evs, rho, p, q, d);
    assert(ccode_i(chk, evs, rho, p, q, d) == WATCHED_OK);
    assert(ev is Retag && xadds(tr[q as int], ev->Retag_0, ev->Retag_1) ==> chk(
        tr[q as int].tags.len() as nat) == cchoice_w(cread(tr[q as int].s, xtag(tr[q as int],
        ev->Retag_0), ev->Retag_1).1, xtag(tr[q as int], ev->Retag_0), ev->Retag_1, ch(
        tr[q as int].tags.len() as nat))) by {
        reveal(cagree_i);
    }
    lemma_crl_step(ch, chk, a, tr[q as int], dq, ev, rho(q), codes[q as int], tr[q as int + 1]);
    let dq1 = cst_i(chk, evs, rho, p, q + 1, d);
    assert(dq1 == cnext_i(chk, dq, ev, rho(q)).1);
    assert(dq1.s.lost) by {
        if crel_i(a, tr[q as int], dq) {
            lemma_cwild_lost(chk, a, tr[q as int], dq, ev, rho(q));
        } else {
            assert(dq.s.lost) by {
                reveal(crl);
            }
            lemma_clost_step(chk, dq, ev, rho(q));
        }
    }
    assert(ckhc(dq1)) by {
        reveal(crl);
    }
    lemma_cst_i_split(chk, evs, rho, p, q + 1, x, d);
    assert forall|y: nat| q + 1 <= y < x implies #[trigger] ccode_i(chk, evs, rho, q + 1, y, dq1)
        == WATCHED_OK by {
        assert(ccode_i(chk, evs, rho, p, y, d) == ccode_i(chk, evs, rho, q + 1, y, dq1));
    }
    lemma_clost_run(chk, evs, rho, tr, q + 1, x, dq1);
}

// =============================================================================================
// The case analysis
// =============================================================================================

/// What the path keeps of its context's snapshot: it has not set `lost`; the path holds its
/// slots and its tags; the `usable` clauses name tags of the snapshot.
pub open spec fn csnap_ok(snap: XDrv, d: XDrv, usi: Seq<(nat, bool)>) -> bool {
    &&& !snap.s.lost
    &&& forall|j: int| 0 <= j < 6 && #[trigger] kslot(snap.s, j).chosen ==> kslot(d.s, j).chosen
    &&& snap.tags.len() <= d.tags.len()
    &&& forall|x: int| 0 <= x < snap.tags.len() ==> #[trigger] d.tags[x] == snap.tags[x]
    &&& forall|q: int| 0 <= q < usi.len() ==> (#[trigger] usi[q]).0 < snap.tags.len()
}

/// The goal of the path from `d` at `p` in context `c`: the instance's report (kind 0), the
/// context's latch, whose check of the instance fails (kind 1), the first initialization of a
/// tag that a slot of the instance holds and the path does not know (kind 2), the context's end,
/// for a base pass (kind 3), or a retag through a pointer created from an integer or a tag of a
/// wildcard tree (kind 4).
pub open spec fn cgoal_i(evs: Seq<TEv>, tr: Seq<XDrv>, m: nat, lx: Seq<Seq<nat>>,
    rts: spec_fn(nat, XDrv, (u8, u8, u8, u8)) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat,
    bool)>, c: CCtx6, rc: (u8, u8, u8, u8), p: nat, d: XDrv, g: CGoal) -> bool {
    let e = cendk(evs, lx, c);
    let a = tree_run(evs.take(p as int))->Ok_0;
    let r = rc;
    &&& p <= g.pos <= m
    &&& (g.kind == 1u8 || g.kind == 3u8 ==> g.pos == e)
    &&& (g.kind == 0u8 || g.kind == 2u8 || g.kind == 4u8 ==> g.pos < e)
    &&& g.kind <= 4u8
    &&& (g.kind == 0u8 ==> g.pos == m)
    &&& (g.kind == 1u8 ==> c.id >= 0 && !klatch_u(tr[g.pos as int].s, c.snap.s, c.snap.tags, us(
        c.id as nat), r.0, r.1, r.2, r.3))
    &&& (g.kind == 2u8 ==> g.pos < m && g.t < d.tags.len() && d.tags[g.t as int]
        == WATCHED_UNKNOWN_TAG && xany(tr[p as int], g.t) && g.t < a.count && !a.nodes[g.t].cell
        && !tree_run(evs.take(g.pos as int))->Ok_0.nodes[g.t].initialized && tree_run(evs.take(
        g.pos as int + 1))->Ok_0.nodes[g.t].initialized)
    &&& (g.kind == 3u8 ==> c.id >= 0)
    &&& (g.kind == 4u8 ==> c.id >= 0 && cwild_ev(tr[g.pos as int], evs[g.pos as int]))
}

/// The path from `d` at `p` in context `c`, before loop execution `i`, after the first loop
/// entry `b0`, is related to the instance or has set `lost`, and can reach its goal.
pub open spec fn cinv_i(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat, XDrv, (u8, u8, u8, u8)) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat,
        bool)>, b0: nat,
    chk: spec_fn(nat) -> u8, c: CCtx6, rc: (u8, u8, u8, u8), i: nat, p: nat, d: XDrv,
        g: CGoal) -> bool {
    let e = cendk(evs, lx, c);
    let a = tree_run(evs.take(p as int))->Ok_0;
    &&& cset_i(ch, evs, tr, codes, m, d0, lx, lp, us)
    &&& cagree_i(ch, chk, evs, tr, b0, m)
    &&& b0 <= p
    &&& p <= e
    &&& crl(a, tr[p as int], d)
    &&& (c.id < 0 ==> c.it == 0)
    &&& (c.id >= 0 ==> c.id < i && c.id < lx.len() && 0 <= c.it && c.it + 1 < lx[c.id].len()
        && lx[c.id][c.it] <= p)
    &&& forall|i2: int| i <= i2 < lx.len() && #[trigger] cink(lp, i2, c) ==> p <= lx[i2][0]
    &&& (c.id >= 0 ==> csnap_ok(c.snap, d, us(c.id as nat)))
    &&& cgoal_i(evs, tr, m, lx, rts, us, c, rc, p, d, g)
}

/// The goal of a path that has set `lost` at the entry `b` of loop execution `i`: the event of
/// the instance's report or of the first initialization (kind 0), the context's latch (kind 1),
/// or the end of a base pass (kind 3).
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_cgoal_lost(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    us: spec_fn(nat) -> Seq<(nat, bool)>, c: CCtx6, i: nat, b: nat, de: XDrv, g: CGoal)
    -> (lg: CGoal)
    requires
        cset_i(ch, evs, tr, codes, m, d0, lx, lp, us),
        i < lx.len(),
        b == lx[i as int][0],
        b <= cendk(evs, lx, c),
        de.s.lost,
        ckhc(de),
        g.kind == 0u8 || g.kind == 2u8 ==> de.tags.len() == tr[b as int].tags.len(),
        (c.id < 0 ==> c.it == 0),
        (c.id >= 0 ==> c.id < i && c.id < lx.len() && 0 <= c.it && c.it + 1 < lx[c.id].len()
            && lx[c.id][c.it] <= b),
        forall|i2: int| i <= i2 < lx.len() && #[trigger] cink(lp, i2, c) ==> b <= lx[i2][0],
        g.kind <= 4u8,
        g.kind == 0u8 ==> g.pos == m && b <= m && m < cendk(evs, lx, c),
        g.kind == 2u8 ==> b <= g.pos < m && g.pos < cendk(evs, lx, c) && g.t < tree_run(evs.take(
            b as int))->Ok_0.count && !tree_run(evs.take(b as int))->Ok_0.nodes[g.t].cell
            && !tree_run(evs.take(g.pos as int))->Ok_0.nodes[g.t].initialized && tree_run(evs.take(
            g.pos as int + 1))->Ok_0.nodes[g.t].initialized,
        g.kind == 1u8 || g.kind == 4u8 ==> c.id >= 0 && !c.snap.s.lost,
        g.kind == 3u8 ==> c.id >= 0 && g.pos == cendk(evs, lx, c),
    ensures
        clinv(evs, tr, lx, lp, c, i, b, de, lg),
        lg.kind == 3u8 ==> g.kind == 3u8,
{
    hide(cset_i);
    hide(ckhc);
    assert(lx_ok(evs, lx, lp)) by {
        reveal(cset_i);
    }
    if g.kind == 0u8 {
        let lg = CGoal { kind: 0u8, pos: m, t: 0 };
        lemma_cset_i_lens(ch, evs, tr, codes, m, d0, lx, lp, us, b, m);
        lemma_cset_i_at(ch, evs, tr, codes, m, d0, lx, lp, us, m);
        assert(codes[m as int] != WATCHED_OK) by {
            reveal(cset_i);
        }
        lemma_xverdict(ch, tr[m as int], evs[m as int], codes[m as int], tr[m as int + 1]);
        lg
    } else if g.kind == 2u8 {
        let pos = g.pos;
        let t = g.t;
        let lg = CGoal { kind: 0u8, pos, t: 0 };
        lemma_cset_i_lens(ch, evs, tr, codes, m, d0, lx, lp, us, b, pos);
        lemma_cset_i_run(ch, evs, tr, codes, m, d0, lx, lp, us, pos + 1);
        lemma_tree_take_ok(evs, pos as int, pos as int + 1);
        lemma_shape_run(evs, b as int, pos as int);
        let ap = tree_run(evs.take(pos as int))->Ok_0;
        assert(same_shape(ap.nodes[t], tree_run(evs.take(b as int))->Ok_0.nodes[t]));
        lemma_run_step(evs, pos as int);
        lemma_first_init_i(ap, evs[pos as int], t);
        assert(cverdict(tr[pos as int].tags.len() as nat, evs[pos as int]));
        lg
    } else if g.kind == 3u8 {
        CGoal { kind: 3u8, pos: g.pos, t: 0 }
    } else {
        CGoal { kind: 1u8, pos: g.pos, t: 0 }
    }
}

/// The case analysis: a path related to the instance, or with `lost` set, with a goal it can
/// reach, has a plan with which it reports, or, for the end of a base pass, reports or passes
/// its latch check.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_cmain_i(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat, XDrv, (u8, u8, u8, u8)) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat,
        bool)>, b0: nat,
    rho: spec_fn(nat) -> bool, chk: spec_fn(nat) -> u8, c: CCtx6, rc: (u8, u8, u8, u8), i: nat,
        p: nat, d: XDrv,
    g: CGoal) -> (plan: spec_fn(nat) -> int)
    requires
        cinv_i(ch, evs, tr, codes, m, d0, lx, lp, rts, us, b0, chk, c, rc, i, p, d, g),
    ensures
        cfrom_i(evs, tr, lx, lp, rts, us, rho, chk, plan, c, rc, i, p, d, true,
        true) || (g.kind == 3u8
            && cfrom_i(evs, tr, lx, lp, rts, us, rho, chk, plan, c, rc, i, p, d, false, true)),
    decreases lx.len() - i, 3nat,
{
    hide(cinv_i);
    hide(cst_i);
    hide(ccode_i);
    hide(klatch_u);
    hide(cset_i);
    hide(cagree_i);
    hide(crl);
    hide(cnext_i);
    hide(csnap_ok);
    if i >= lx.len() {
        let e = cendk(evs, lx, c);
        let r = rc;
        let a = tree_run(evs.take(p as int))->Ok_0;
        assert(cset_i(ch, evs, tr, codes, m, d0, lx, lp, us) && cagree_i(ch, chk, evs, tr, b0, m)
            && b0 <= p && p <= g.pos <= m && p <= e && crl(a, tr[p as int], d) && g.kind <= 4u8 && (
            g.kind == 1u8 || g.kind == 3u8 ==> g.pos == e) && (g.kind == 0u8 || g.kind == 2u8
            || g.kind == 4u8 ==> g.pos < e)) by {
            reveal(cinv_i);
        }
        if g.kind == 0u8 {
            assert(g.pos == m) by {
                reveal(cinv_i);
            }
            lemma_creport_i(ch, evs, tr, codes, m, d0, lx, lp, us, b0, rho, chk, p, d);
            let q = choose|q: nat| p <= q < m + 1 && #[trigger] ccode_i(chk, evs, rho, p, q, d)
                != WATCHED_OK;
            assert(p <= q < e);
        } else if g.kind == 1u8 {
            assert(c.id >= 0 && !klatch_u(tr[g.pos as int].s, c.snap.s, c.snap.tags, us(
                c.id as nat), r.0, r.1, r.2, r.3) && csnap_ok(c.snap, d, us(c.id as nat))) by {
                reveal(cinv_i);
            }
            assert(!c.snap.s.lost && (forall|j: int|
                0 <= j < 6 && #[trigger] kslot(c.snap.s, j).chosen ==> kslot(d.s, j).chosen)
                && c.snap.tags.len() <= d.tags.len() && (forall|x: int|
                0 <= x < c.snap.tags.len() ==> #[trigger] d.tags[x] == c.snap.tags[x]) && (forall|
                q: int|
                0 <= q < us(c.id as nat).len() ==> (#[trigger] us(c.id as nat)[q]).0
                    < c.snap.tags.len())) by {
                reveal(csnap_ok);
            }
            lemma_clatch_rel(ch, evs, tr, codes, m, d0, lx, lp, us, b0, rho, chk, p, e, d, c.snap,
                us(c.id as nat), r);
        } else if g.kind == 2u8 {
            assert(g.pos < m && g.t < d.tags.len() && d.tags[g.t as int] == WATCHED_UNKNOWN_TAG
                && xany(tr[p as int], g.t) && g.t < a.count && !a.nodes[g.t].cell && !tree_run(
                evs.take(g.pos as int))->Ok_0.nodes[g.t].initialized && tree_run(evs.take(
                g.pos as int + 1))->Ok_0.nodes[g.t].initialized) by {
                reveal(cinv_i);
            }
            assert(!a.nodes[g.t].initialized) by {
                if a.nodes[g.t].initialized {
                    reveal(cset_i);
                    lemma_tree_take_ok(evs, g.pos as int, m as int);
                    lemma_init_run_i(evs, p as int, g.pos as int, g.t);
                }
            }
            lemma_crevive_i(ch, evs, tr, codes, m, d0, lx, lp, us, b0, rho, chk, p, d, g.t, g.pos);
            let q = choose|q: nat| p <= q < g.pos + 1 && #[trigger] ccode_i(chk, evs, rho, p, q, d)
                != WATCHED_OK;
            assert(p <= q < e);
        } else if g.kind == 3u8 {
            assert(c.id >= 0) by {
                reveal(cinv_i);
            }
        } else {
            assert(c.id >= 0 && cwild_ev(tr[g.pos as int], evs[g.pos as int]) && csnap_ok(c.snap,
                d, us(c.id as nat))) by {
                reveal(cinv_i);
            }
            assert(!c.snap.s.lost) by {
                reveal(csnap_ok);
            }
            lemma_cwild_rel(ch, evs, tr, codes, m, d0, lx, lp, us, b0, rho, chk, p, g.pos, e, d,
                c.snap, us(c.id as nat), r);
        }
        |x: nat| 0int
    } else if !cink(lp, i as int, c) {
        assert(cinv_i(ch, evs, tr, codes, m, d0, lx, lp, rts, us, b0, chk, c, rc, (i + 1) as nat,
            p, d, g)) by {
            reveal(cinv_i);
        }
        lemma_cmain_i(ch, evs, tr, codes, m, d0, lx, lp, rts, us, b0, rho, chk, c, rc,
            (i + 1) as nat, p, d, g)
    } else {
        lemma_cloop_i(ch, evs, tr, codes, m, d0, lx, lp, rts, us, b0, rho, chk, c, rc, i, p, d, g)
    }
}

/// The case analysis at loop execution `i`: the segment to its entry, then the entry, with
/// `lost` set or related to the instance.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
pub proof fn lemma_cloop_i(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat, XDrv, (u8, u8, u8, u8)) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat,
        bool)>, b0: nat,
    rho: spec_fn(nat) -> bool, chk: spec_fn(nat) -> u8, c: CCtx6, rc: (u8, u8, u8, u8), i: nat,
        p: nat, d: XDrv,
    g: CGoal) -> (plan: spec_fn(nat) -> int)
    requires
        cinv_i(ch, evs, tr, codes, m, d0, lx, lp, rts, us, b0, chk, c, rc, i, p, d, g),
        i < lx.len(),
        cink(lp, i as int, c),
    ensures
        cfrom_i(evs, tr, lx, lp, rts, us, rho, chk, plan, c, rc, i, p, d, true,
        true) || (g.kind == 3u8
            && cfrom_i(evs, tr, lx, lp, rts, us, rho, chk, plan, c, rc, i, p, d, false, true)),
    decreases lx.len() - i, 2nat,
{
    hide(cinv_i);
    hide(cgoal_i);
    hide(cst_i);
    hide(ccode_i);
    hide(klatch_u);
    hide(cset_i);
    hide(cagree_i);
    hide(crl);
    hide(cnext_i);
    hide(csnap_ok);
    hide(crel_i);
    hide(ckhc);
    let ls = lx[i as int];
    let b = ls[0];
    let n = ls.len();
    let e = cendk(evs, lx, c);
    let a = tree_run(evs.take(p as int))->Ok_0;
    assert(cset_i(ch, evs, tr, codes, m, d0, lx, lp, us) && cagree_i(ch, chk, evs, tr, b0, m)
        && b0 <= p && p <= e && crl(a, tr[p as int], d) && (c.id < 0 ==> c.it == 0) && (c.id >= 0
        ==> c.id < i && c.id < lx.len() && 0 <= c.it && c.it + 1 < lx[c.id].len() && lx[c.id][c.it]
        <= p) && (forall|i2: int| i <= i2 < lx.len() && #[trigger] cink(lp, i2, c) ==> p <= lx[i2][0])
        && (c.id >= 0 ==> csnap_ok(c.snap, d, us(c.id as nat))) && cgoal_i(evs, tr, m, lx, rts, us,
        c, rc, p, d, g)) by {
        reveal(cinv_i);
    }
    assert(p <= g.pos <= m && g.kind <= 4u8 && (g.kind == 1u8 || g.kind == 3u8 ==> g.pos == e) && (
        g.kind == 0u8 || g.kind == 2u8 || g.kind == 4u8 ==> g.pos < e)) by {
        reveal(cgoal_i);
    }
    assert(lx_ok(evs, lx, lp) && m < evs.len()) by {
        reveal(cset_i);
    }
    assert(cheads(evs, ls));
    assert(p <= b);
    assert(ls[n - 1] <= e) by {
        if c.id >= 0 {
            assert(lp[i as int].0 >= 0);
        }
    }
    assert(b <= ls[n - 1]) by {
        if n > 1 {
            assert(ls[0] < ls[n - 1]);
        }
    }
    assert forall|i2: int| i <= i2 < lx.len() && #[trigger] cink(lp, i2, c) implies b <= lx[i2][0]
        by {
        if i2 > i {
            assert(lp[i as int] == lp[i2]);
            assert(ls[n - 1] <= lx[i2][0]);
        }
    }
    // A goal before the entry.
    if g.pos < b {
        if g.kind == 0u8 {
            assert(g.pos == m) by {
                reveal(cgoal_i);
            }
            lemma_creport_i(ch, evs, tr, codes, m, d0, lx, lp, us, b0, rho, chk, p, d);
            let q = choose|q: nat| p <= q < m + 1 && #[trigger] ccode_i(chk, evs, rho, p, q, d)
                != WATCHED_OK;
            assert(p <= q < b);
            assert(crep_i(chk, evs, rho, p, b, d));
            return |x: nat| 0int;
        } else if g.kind == 2u8 {
            assert(g.pos < m && g.t < d.tags.len() && d.tags[g.t as int] == WATCHED_UNKNOWN_TAG
                && xany(tr[p as int], g.t) && g.t < a.count && !a.nodes[g.t].cell && !tree_run(
                evs.take(g.pos as int))->Ok_0.nodes[g.t].initialized && tree_run(evs.take(
                g.pos as int + 1))->Ok_0.nodes[g.t].initialized) by {
                reveal(cgoal_i);
            }
            assert(!a.nodes[g.t].initialized) by {
                if a.nodes[g.t].initialized {
                    reveal(cset_i);
                    lemma_tree_take_ok(evs, g.pos as int, m as int);
                    lemma_init_run_i(evs, p as int, g.pos as int, g.t);
                }
            }
            lemma_crevive_i(ch, evs, tr, codes, m, d0, lx, lp, us, b0, rho, chk, p, d, g.t, g.pos);
            let q = choose|q: nat| p <= q < g.pos + 1 && #[trigger] ccode_i(chk, evs, rho, p, q, d)
                != WATCHED_OK;
            assert(p <= q < b);
            assert(crep_i(chk, evs, rho, p, b, d));
            return |x: nat| 0int;
        }
        assert(g.kind == 4u8);
    }
    if crep_i(chk, evs, rho, p, b, d) {
        return |x: nat| 0int;
    }
    assert forall|q: nat| p <= q < b implies #[trigger] ccode_i(chk, evs, rho, p, q, d)
        == WATCHED_OK by {}
    let de = cst_i(chk, evs, rho, p, b, d);
    let ab = tree_run(evs.take(b as int))->Ok_0;
    let plan = if g.pos < b {
        // A retag through a wildcard part before the entry: `lost` at the entry.
        assert(c.id >= 0 && cwild_ev(tr[g.pos as int], evs[g.pos as int])) by {
            reveal(cgoal_i);
        }
        lemma_cwild_seg(ch, evs, tr, codes, m, d0, lx, lp, us, b0, rho, chk, p, g.pos, b, d);
        assert(!c.snap.s.lost) by {
            reveal(csnap_ok);
        }
        let lg = lemma_cgoal_lost(ch, evs, tr, codes, m, d0, lx, lp, us, c, i, b, de, g);
        lemma_clost_ent(evs, tr, lx, lp, rts, us, rho, chk, c, rc, i, de, lg)
    } else {
        assert(b <= g.pos <= m);
        lemma_cseg_i(ch, evs, tr, codes, m, d0, lx, lp, us, b0, rho, chk, p, b, d);
        assert(crl(ab, tr[b as int], de));
        // The snapshot's slots and tags, and the goal's tag, carried to the entry.
        if c.id >= 0 {
            assert(csnap_ok(c.snap, de, us(c.id as nat))) by {
                reveal(csnap_ok);
            }
        }
        if de.s.lost {
            assert(ckhc(de) && de.tags.len() == tr[b as int].tags.len()) by {
                reveal(crl);
                if crel_i(ab, tr[b as int], de) {
                    reveal(crel_i);
                }
            }
            if g.kind == 0u8 {
                assert(g.pos == m) by {
                    reveal(cgoal_i);
                }
            } else if g.kind == 2u8 {
                assert(g.pos < m && g.t < a.count && !a.nodes[g.t].cell && !tree_run(evs.take(
                    g.pos as int))->Ok_0.nodes[g.t].initialized && tree_run(evs.take(g.pos as int
                    + 1))->Ok_0.nodes[g.t].initialized) by {
                    reveal(cgoal_i);
                }
                assert(tree_ok(evs.take(b as int))) by {
                    reveal(cset_i);
                    lemma_tree_take_ok(evs, b as int, m as int);
                }
                lemma_count_grows(evs, p as int, b as int);
                lemma_shape_run(evs, p as int, b as int);
                assert(same_shape(ab.nodes[g.t], a.nodes[g.t]));
            } else if g.kind == 1u8 || g.kind == 4u8 {
                assert(c.id >= 0) by {
                    reveal(cgoal_i);
                }
                assert(!c.snap.s.lost) by {
                    reveal(csnap_ok);
                }
            } else {
                assert(c.id >= 0) by {
                    reveal(cgoal_i);
                }
            }
            let lg = lemma_cgoal_lost(ch, evs, tr, codes, m, d0, lx, lp, us, c, i, b, de, g);
            lemma_clost_ent(evs, tr, lx, lp, rts, us, rho, chk, c, rc, i, de, lg)
        } else {
            assert(crel_i(ab, tr[b as int], de)) by {
                reveal(crl);
            }
            assert(cgoal_i(evs, tr, m, lx, rts, us, c, rc, b, de, g)) by {
                reveal(cgoal_i);
                if g.kind == 2u8 {
                    let t = g.t;
                    assert(xany(tr[p as int], t));
                    let j = choose|j: int| 0 <= j < 6 && xheld(tr[p as int], j, t);
                    assert(0 <= j < 6 && xheld(tr[p as int], j, t)) by {
                        let d1 = tr[p as int];
                        assert(xheld(d1, 0, t) || xheld(d1, 1, t) || xheld(d1, 2, t) || xheld(d1, 3,
                            t) || xheld(d1, 4, t) || xheld(d1, 5, t));
                    }
                    lemma_cset_i_run(ch, evs, tr, codes, m, d0, lx, lp, us, b);
                    lemma_xheld_run(ch, evs.take(m as int + 1), tr, codes, p, b, j);
                    assert(xheld(tr[b as int], j, t));
                    lemma_count_grows(evs, p as int, b as int);
                    lemma_shape_run(evs, p as int, b as int);
                    assert(same_shape(ab.nodes[t], a.nodes[t]));
                    assert(de.tags[t as int] == d.tags[t as int]);
                }
            }
            assert(de.s.unknown_exposed) by {
                reveal(crel_i);
            }
            assert(kue(de) == de);
            assert(cinv_i(ch, evs, tr, codes, m, d0, lx, lp, rts, us, b0, chk, c, rc, i, b,
                kue(de), g))
                by {
                reveal(cinv_i);
            }
            lemma_cent_rel_i(ch, evs, tr, codes, m, d0, lx, lp, rts, us, b0, rho, chk, c, rc, i,
                de, g)
        }
    };
    assert(cstm(true, chk, evs, rho, p, b, d) == de);
    assert(crepm(true, chk, evs, rho, p, b, d) == crep_i(chk, evs, rho, p, b, d));
    assert(cfrom_i(evs, tr, lx, lp, rts, us, rho, chk, plan, c, rc, i, p, d, true,
        true) == (crep_i(chk,
        evs, rho, p, b, d) || cent_i(evs, tr, lx, lp, rts, us, rho, chk, plan, c, rc, i, de,
            true)));
    assert(cfrom_i(evs, tr, lx, lp, rts, us, rho, chk, plan, c, rc, i, p, d, false,
        true) == (!crep_i(
        chk, evs, rho, p, b, d) && cent_i(evs, tr, lx, lp, rts, us, rho, chk, plan, c, rc, i, de,
        false)));
    plan
}

/// The path from the head `h` of loop execution `i`: in iteration `h`, or out of the loop at its
/// last head, with goal `g2`.
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
pub proof fn lemma_cinv_head_i(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat, XDrv, (u8, u8, u8, u8)) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat,
        bool)>, b0: nat,
    chk: spec_fn(nat) -> u8, c: CCtx6, rc: (u8, u8, u8, u8), i: nat, de: XDrv, g: CGoal, h: int,
        g2: CGoal)
    requires
        i < lx.len(),
        cinv_i(ch, evs, tr, codes, m, d0, lx, lp, rts, us, b0, chk, c, rc, i, lx[i as int][0],
            kue(de), g),
        !de.s.lost,
        cink(lp, i as int, c),
        0 <= h < lx[i as int].len(),
        lx[i as int][h] <= g.pos,
        h == 0 || cgood_i(evs, tr, lx[i as int], de, lx[i as int][0], rts(i, de, rc), us(i), h), ({
            let l = lx[i as int][h];
            let hh = chead_i(de, tr[l as int], de.tags.len() as nat, rts(i, de, rc));
            let c2 = if h + 1 < lx[i as int].len() {
                CCtx6 { id: i as int, it: h, snap: de }
            } else {
                c
            };
            let rc2 = if h + 1 < lx[i as int].len() {
                rts(i, de, rc)
            } else {
                rc
            };
            cgoal_i(evs, tr, m, lx, rts, us, c2, rc2, l, hh, g2)
        }),
    ensures
        ({
            let l = lx[i as int][h];
            let hh = chead_i(de, tr[l as int], de.tags.len() as nat, rts(i, de, rc));
            let c2 = if h + 1 < lx[i as int].len() {
                CCtx6 { id: i as int, it: h, snap: de }
            } else {
                c
            };
            let rc2 = if h + 1 < lx[i as int].len() {
                rts(i, de, rc)
            } else {
                rc
            };
            &&& khead_result(de.s, hh.s)
            &&& kusable_ok(hh.s, de.s, de.tags, us(i))
            &&& cinv_i(ch, evs, tr, codes, m, d0, lx, lp, rts, us, b0, chk, c2, rc2,
                (i + 1) as nat, l, hh, g2)
        }),
{
    hide(cinv_i);
    hide(cgoal_i);
    hide(klatch_u);
    hide(cset_i);
    hide(cagree_i);
    hide(crl);
    hide(csnap_ok);
    hide(crel_i);
    hide(ckhc);
    hide(chead_i);
    hide(khead_result);
    hide(kusable_ok);
    let ls = lx[i as int];
    let b = ls[0];
    let n = ls.len();
    let l = ls[h];
    let r = rts(i, de, rc);
    let hh = chead_i(de, tr[l as int], de.tags.len() as nat, r);
    let c2 = if h + 1 < n {
        CCtx6 { id: i as int, it: h, snap: de }
    } else {
        c
    };
    let rc2 = if h + 1 < n {
        rts(i, de, rc)
    } else {
        rc
    };
    let e = cendk(evs, lx, c);
    let ab = tree_run(evs.take(b as int))->Ok_0;
    lemma_kue_ckhc(de);
    assert(cset_i(ch, evs, tr, codes, m, d0, lx, lp, us) && cagree_i(ch, chk, evs, tr, b0, m)
        && b0 <= b && b <= e && crl(ab, tr[b as int], kue(de)) && (c.id < 0 ==> c.it == 0) && (c.id >= 0
        ==> c.id < i && c.id < lx.len() && 0 <= c.it && c.it + 1 < lx[c.id].len() && lx[c.id][c.it]
        <= b) && (c.id >= 0 ==> csnap_ok(c.snap, kue(de), us(c.id as nat))) && cgoal_i(evs, tr, m,
            lx, rts, us, c, rc, b, kue(de), g)) by {
        reveal(cinv_i);
    }
    assert(g.pos <= m) by {
        reveal(cgoal_i);
    }
    assert(lx_ok(evs, lx, lp)) by {
        reveal(cset_i);
    }
    assert(cheads(evs, ls));
    assert(crel_i(ab, tr[b as int], kue(de)) && ckhc(kue(de))) by {
        reveal(crl);
    }
    lemma_kue_ckhc(de);
    lemma_chead_rel_i(ch, evs, tr, codes, m, d0, lx, lp, us, i, de, r, h);
    assert(b <= l) by {
        if h > 0 {
            assert(ls[0] < ls[h]);
        }
    }
    assert(ls[n - 1] <= e) by {
        if c.id >= 0 {
            assert(lp[i as int].0 >= 0);
        }
    }
    assert(l <= cendk(evs, lx, c2)) by {
        if h + 1 < n {
            assert(ls[h] < ls[h + 1]);
        } else {
            assert(h == n - 1);
        }
    }
    let al = tree_run(evs.take(l as int))->Ok_0;
    assert(crl(al, tr[l as int], hh)) by {
        reveal(crl);
    }
    assert forall|i2: int|
        (i + 1) as nat <= i2 < lx.len() && #[trigger] cink(lp, i2, c2) implies l <= lx[i2][0] by {
        if h + 1 < n {
            assert(lp[i2].0 == i as int && lp[i2].1 == h);
        } else {
            assert(lp[i as int] == lp[i2]);
        }
    }
    if c2.id >= 0 {
        assert(csnap_ok(c2.snap, hh, us(c2.id as nat))) by {
            reveal(csnap_ok);
            if h + 1 < n {
                assert forall|q: int| 0 <= q < us(i).len() implies (#[trigger] us(i)[q]).0
                    < de.tags.len() by {
                    reveal(cset_i);
                    lemma_cset_i_run(ch, evs, tr, codes, m, d0, lx, lp, us, b);
                    lemma_cctx_i_run(ch, evs.take(m as int + 1), tr, codes, b);
                    lemma_cctx_i_get(ab, tr[b as int]);
                    assert(de.tags.len() == tr[b as int].tags.len()) by {
                        reveal(crel_i);
                    }
                }
            }
        }
    }
    assert(cinv_i(ch, evs, tr, codes, m, d0, lx, lp, rts, us, b0, chk, c2, rc2, (i + 1) as nat, l,
        hh, g2)) by {
        reveal(cinv_i);
    }
}

/// The base pass of a loop execution: from the snapshot itself, the first iteration, whose end
/// is its goal (kind 3).
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_cinv_base_i(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat, XDrv, (u8, u8, u8, u8)) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat,
        bool)>, b0: nat,
    chk: spec_fn(nat) -> u8, c: CCtx6, rc: (u8, u8, u8, u8), i: nat, de: XDrv, g: CGoal)
    requires
        i < lx.len(),
        cinv_i(ch, evs, tr, codes, m, d0, lx, lp, rts, us, b0, chk, c, rc, i, lx[i as int][0],
            kue(de), g),
        !de.s.lost,
        cink(lp, i as int, c),
        lx[i as int].len() >= 2,
        lx[i as int][1] <= g.pos,
    ensures
        cbase_i_ok(de, us(i), rts(i, de, rc)),
        cinv_i(ch, evs, tr, codes, m, d0, lx, lp, rts, us, b0, chk, CCtx6 {
            id: i as int,
            it: 0,
            snap: de,
        }, rts(i, de, rc), (i + 1) as nat, lx[i as int][0], kue(de), CGoal { kind: 3u8,
            pos: lx[i as int][1], t: 0 }),
{
    hide(cinv_i);
    hide(cgoal_i);
    hide(klatch_u);
    hide(cset_i);
    hide(cagree_i);
    hide(crl);
    hide(csnap_ok);
    hide(crel_i);
    hide(ckhc);
    hide(cbase_i_ok);
    let ls = lx[i as int];
    let b = ls[0];
    let cb = CCtx6 { id: i as int, it: 0, snap: de };
    let ab = tree_run(evs.take(b as int))->Ok_0;
    assert(cset_i(ch, evs, tr, codes, m, d0, lx, lp, us) && cagree_i(ch, chk, evs, tr, b0, m)
        && b0 <= b && crl(ab, tr[b as int], kue(de)) && cgoal_i(evs, tr, m, lx, rts, us, c, rc, b,
        kue(de), g))
        by {
        reveal(cinv_i);
    }
    assert(g.pos <= m) by {
        reveal(cgoal_i);
    }
    assert(lx_ok(evs, lx, lp)) by {
        reveal(cset_i);
    }
    assert(cheads(evs, ls));
    assert(ls[0] < ls[1]);
    assert(crel_i(ab, tr[b as int], kue(de)) && ckhc(kue(de))) by {
        reveal(crl);
    }
    lemma_kue_ckhc(de);
    assert(de.tags.len() == tr[b as int].tags.len()) by {
        reveal(crel_i);
    }
    lemma_cbase_i(de, us(i), rts(i, de, rc));
    assert(cendk(evs, lx, cb) == ls[1]);
    assert forall|i2: int|
        (i + 1) as nat <= i2 < lx.len() && #[trigger] cink(lp, i2, cb) implies b <= lx[i2][0] by {
        assert(lp[i2].0 == i as int && lp[i2].1 == 0);
    }
    assert(csnap_ok(de, kue(de), us(i))) by {
        reveal(csnap_ok);
        assert forall|q: int| 0 <= q < us(i).len() implies (#[trigger] us(i)[q]).0 < de.tags.len()
            by {
            reveal(cset_i);
            lemma_cset_i_run(ch, evs, tr, codes, m, d0, lx, lp, us, b);
            lemma_cctx_i_run(ch, evs.take(m as int + 1), tr, codes, b);
            lemma_cctx_i_get(ab, tr[b as int]);
        }
    }
    assert(cgoal_i(evs, tr, m, lx, rts, us, cb, rts(i, de, rc), b, kue(de), CGoal { kind: 3u8,
        pos: ls[1], t: 0 }))
        by {
        reveal(cgoal_i);
    }
    assert(cinv_i(ch, evs, tr, codes, m, d0, lx, lp, rts, us, b0, chk, cb, rts(i, de, rc),
        (i + 1) as nat, b, kue(de), CGoal { kind: 3u8, pos: ls[1], t: 0 })) by {
        reveal(cinv_i);
    }
}

/// Into the iteration before the first head where a slot dead at the entry has come back: the
/// path's goal becomes the first initialization of that slot's tag, which it does not know.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
pub proof fn lemma_crevive_goal_i(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat, XDrv, (u8, u8, u8, u8)) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat,
        bool)>, b0: nat,
    chk: spec_fn(nat) -> u8, c: CCtx6, rc: (u8, u8, u8, u8), i: nat, de: XDrv, g: CGoal,
        f: int) -> (rv: (nat, nat))
    requires
        i < lx.len(),
        cinv_i(ch, evs, tr, codes, m, d0, lx, lp, rts, us, b0, chk, c, rc, i, lx[i as int][0],
            kue(de), g),
        !de.s.lost,
        1 <= f < lx[i as int].len(),
        lx[i as int][f] <= g.pos,
        f - 1 == 0 || cgood_i(evs, tr, lx[i as int], de, lx[i as int][0], rts(i, de, rc), us(i),
            f - 1),
        !cnorevive(tr, de, lx[i as int][0], lx[i as int][f]),
    ensures
        ({
            let l = lx[i as int][f - 1];
            let hh = chead_i(de, tr[l as int], de.tags.len() as nat, rts(i, de, rc));
            cgoal_i(evs, tr, m, lx, rts, us, CCtx6 { id: i as int, it: f - 1, snap: de }, rts(i,
                de, rc), l, hh, CGoal { kind: 2u8, pos: rv.1, t: rv.0 })
        }),
{
    hide(cinv_i);
    hide(cgoal_i);
    hide(klatch_u);
    hide(cset_i);
    hide(cagree_i);
    hide(crl);
    hide(csnap_ok);
    hide(crel_i);
    hide(ckhc);
    hide(chead_i);
    hide(cctx_i);
    hide(crel_vw);
    let ls = lx[i as int];
    let b = ls[0];
    let h = f - 1;
    let l = ls[h];
    let lf = ls[f];
    let r = rts(i, de, rc);
    let hh = chead_i(de, tr[l as int], de.tags.len() as nat, r);
    let c2 = CCtx6 { id: i as int, it: h, snap: de };
    let rc2 = rts(i, de, rc);
    let ab = tree_run(evs.take(b as int))->Ok_0;
    assert(cset_i(ch, evs, tr, codes, m, d0, lx, lp, us) && crl(ab, tr[b as int],
        kue(de)) && cgoal_i(evs, tr, m, lx, rts, us, c, rc, b, kue(de), g)) by {
        reveal(cinv_i);
    }
    assert(g.pos <= m) by {
        reveal(cgoal_i);
    }
    assert(lx_ok(evs, lx, lp) && a5_frames(evs) && m < evs.len()) by {
        reveal(cset_i);
    }
    assert(cheads(evs, ls));
    assert(ls[h] < ls[f]);
    assert(b <= l) by {
        if h > 0 {
            assert(ls[0] < ls[h]);
        }
    }
    assert(crel_i(ab, tr[b as int], kue(de)) && ckhc(kue(de))) by {
        reveal(crl);
    }
    lemma_kue_ckhc(de);
    let e1 = evs.take(m as int + 1);
    lemma_cset_i_run(ch, evs, tr, codes, m, d0, lx, lp, us, lf);
    lemma_cset_i_run(ch, evs, tr, codes, m, d0, lx, lp, us, l);
    lemma_cset_i_run(ch, evs, tr, codes, m, d0, lx, lp, us, b);
    assert(de.tags.len() == tr[b as int].tags.len()) by {
        reveal(crel_i);
    }
    lemma_kue_ckhc(de);
    // The slot that came back, and its tag.
    if h == 0 {
        assert forall|q: int| 0 <= q < us(i).len() implies (#[trigger] us(i)[q]).0 < de.tags.len()
            by {
            reveal(cset_i);
            lemma_cctx_i_run(ch, e1, tr, codes, b);
            lemma_cctx_i_get(ab, tr[b as int]);
        }
        lemma_cgood_i_entry(ab, tr, b, de, us(i), r);
    }
    assert(cnorevive(tr, de, b, l));
    let j = choose|j: int|
        0 <= j < 2 && #[trigger] kslot(tr[b as int].s, j).chosen && !kslot(de.s, j).chosen && !(
        !kslot(tr[lf as int].s, j).protected || !kslot(tr[lf as int].s, j).initialized);
    let t = tr[b as int].hold[j];
    lemma_xheld_run(ch, e1, tr, codes, b, l, j);
    lemma_xheld_run(ch, e1, tr, codes, b, lf, j);
    assert(tr[l as int].hold[j] == t && tr[lf as int].hold[j] == t);
    assert(!kslot(tr[l as int].s, j).protected || !kslot(tr[l as int].s, j).initialized);
    // The tag is unknown to the path, and of the allocation's own tree.
    assert(kslot(kue(de).s, j) == kslot(de.s, j));
    assert(crel_slotw(tr[b as int], kue(de), j)) by {
        reveal(crel_i);
        assert(j == 0 || j == 1);
    }
    assert(!clive(kue(de), t)) by {
        reveal(crel_vw);
    }
    assert(cdead_main(tr[b as int], kue(de), j)) by {
        reveal(crel_i);
    }
    assert(kslot(tr[b as int].s, j).tree == 0);
    lemma_cctx_i_run(ch, e1, tr, codes, b);
    lemma_cctx_i_run(ch, e1, tr, codes, l);
    lemma_cctx_i_run(ch, e1, tr, codes, lf);
    lemma_cctx_i_get(ab, tr[b as int]);
    let al = tree_run(evs.take(l as int))->Ok_0;
    let af = tree_run(evs.take(lf as int))->Ok_0;
    lemma_cctx_i_get(al, tr[l as int]);
    lemma_cctx_i_get(af, tr[lf as int]);
    assert(xslot_ok(ab, tr[b as int], j) && xslot_ok(al, tr[l as int], j) && xslot_ok(af,
        tr[lf as int], j));
    assert(t < ab.count);
    lemma_shape_run(evs, b as int, l as int);
    lemma_shape_run(evs, b as int, lf as int);
    assert(same_shape(al.nodes[t], ab.nodes[t]) && same_shape(af.nodes[t], ab.nodes[t]));
    assert(kslot(tr[l as int].s, j).tree == 0 && kslot(tr[lf as int].s, j).tree == 0);
    lemma_slot_pi_i(ch, e1, tr, codes, lf, j);
    lemma_slot_pi_i(ch, e1, tr, codes, l, j);
    assert(e1.take(l as int) =~= evs.take(l as int));
    assert(e1.take(lf as int) =~= evs.take(lf as int));
    assert(af.nodes[t].protected && af.nodes[t].initialized);
    assert(tree_ok(evs.take(lf as int))) by {
        lemma_tree_take_ok(evs, lf as int, m as int);
    }
    if !al.nodes[t].protected {
        lemma_stays_unprotected(evs, l as int, lf as int, t);
    }
    assert(!al.nodes[t].initialized);
    let pos = lemma_first_init_at(evs, l as int, lf as int, t);
    assert(t < de.tags.len() && de.tags[t as int] == WATCHED_UNKNOWN_TAG);
    assert(hh.tags.len() >= de.tags.len() && hh.tags[t as int] == de.tags[t as int]) by {
        reveal(chead_i);
        assert(tr[l as int].tags.len() >= tr[b as int].tags.len()) by {
            lemma_cctx_i_get(al, tr[l as int]);
            lemma_count_grows(evs, b as int, l as int);
        }
    }
    assert(xheld(tr[l as int], j, t));
    assert(cendk(evs, lx, c2) == lf);
    assert(cgoal_i(evs, tr, m, lx, rts, us, c2, rc2, l, hh, CGoal { kind: 2u8, pos: pos as nat,
        t })) by {
        reveal(cgoal_i);
    }
    (t, pos as nat)
}

/// Into the iteration before the first head whose skipped iterations hold a retag through a
/// pointer created from an integer or a tag of a wildcard tree: the path's goal becomes that
/// retag.
pub proof fn lemma_cwild_goal_i(evs: Seq<TEv>, tr: Seq<XDrv>, ls: Seq<nat>, b: nat, f: int)
    -> (q: nat)
    requires
        1 <= f < ls.len(),
        ls[0] == b,
        forall|x: int, y: int| 0 <= x < y < ls.len() ==> #[trigger] ls[x] < #[trigger] ls[y],
        cnowild(evs, tr, b, ls[f - 1]),
        !cnowild(evs, tr, b, ls[f]),
    ensures
        ls[f - 1] <= q < ls[f],
        cwild_ev(tr[q as int], evs[q as int]),
{
    let q = choose|q: int| b <= q < ls[f] && #[trigger] cwild_ev(tr[q], evs[q]);
    assert(!(b <= q < ls[f - 1]));
    q as nat
}

/// The goal of a path from the head `h` of the iteration that holds it, or at the last head.
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
pub proof fn lemma_cgoal_carry_i(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat, XDrv, (u8, u8, u8, u8)) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat,
        bool)>, b0: nat,
    chk: spec_fn(nat) -> u8, c: CCtx6, rc: (u8, u8, u8, u8), i: nat, de: XDrv, g: CGoal, h: int)
    requires
        i < lx.len(),
        cinv_i(ch, evs, tr, codes, m, d0, lx, lp, rts, us, b0, chk, c, rc, i, lx[i as int][0],
            kue(de), g),
        !de.s.lost,
        cink(lp, i as int, c),
        0 <= h < lx[i as int].len(),
        lx[i as int][h] <= g.pos,
        h + 1 == lx[i as int].len() || g.pos < lx[i as int][h + 1],
        h == 0 || cgood_i(evs, tr, lx[i as int], de, lx[i as int][0], rts(i, de, rc), us(i), h),
    ensures
        ({
            let l = lx[i as int][h];
            let hh = chead_i(de, tr[l as int], de.tags.len() as nat, rts(i, de, rc));
            let c2 = if h + 1 < lx[i as int].len() {
                CCtx6 { id: i as int, it: h, snap: de }
            } else {
                c
            };
            let rc2 = if h + 1 < lx[i as int].len() {
                rts(i, de, rc)
            } else {
                rc
            };
            cgoal_i(evs, tr, m, lx, rts, us, c2, rc2, l, hh, g)
        }),
{
    hide(cinv_i);
    hide(cgoal_i);
    hide(klatch_u);
    hide(cset_i);
    hide(cagree_i);
    hide(crl);
    hide(csnap_ok);
    hide(crel_i);
    hide(ckhc);
    hide(chead_i);
    hide(khead_result);
    hide(kusable_ok);
    let ls = lx[i as int];
    let b = ls[0];
    let n = ls.len();
    let l = ls[h];
    let r = rts(i, de, rc);
    let hh = chead_i(de, tr[l as int], de.tags.len() as nat, r);
    let c2 = if h + 1 < n {
        CCtx6 { id: i as int, it: h, snap: de }
    } else {
        c
    };
    let rc2 = if h + 1 < n {
        rts(i, de, rc)
    } else {
        rc
    };
    let e = cendk(evs, lx, c);
    let ab = tree_run(evs.take(b as int))->Ok_0;
    let al = tree_run(evs.take(l as int))->Ok_0;
    assert(cset_i(ch, evs, tr, codes, m, d0, lx, lp, us) && crl(ab, tr[b as int],
        kue(de)) && cgoal_i(evs, tr, m, lx, rts, us, c, rc, b, kue(de), g)) by {
        reveal(cinv_i);
    }
    assert(lx_ok(evs, lx, lp) && m < evs.len()) by {
        reveal(cset_i);
    }
    assert(cheads(evs, ls));
    assert(g.pos <= m && g.kind <= 4u8 && (g.kind == 1u8 || g.kind == 3u8 ==> g.pos == e) && (
        g.kind == 0u8 || g.kind == 2u8 || g.kind == 4u8 ==> g.pos < e)) by {
        reveal(cgoal_i);
    }
    assert(crel_i(ab, tr[b as int], kue(de)) && ckhc(kue(de))) by {
        reveal(crl);
    }
    lemma_kue_ckhc(de);
    lemma_chead_rel_i(ch, evs, tr, codes, m, d0, lx, lp, us, i, de, r, h);
    assert(b <= l) by {
        if h > 0 {
            assert(ls[0] < ls[h]);
        }
    }
    assert(ls[n - 1] <= e) by {
        if c.id >= 0 {
            assert(lp[i as int].0 >= 0);
        }
    }
    if g.kind == 1u8 || g.kind == 3u8 {
        assert(h + 1 == n) by {
            if h + 1 < n {
                assert(ls[h + 1] <= ls[n - 1]) by {
                    if h + 1 < n - 1 {
                        assert(ls[h + 1] < ls[n - 1]);
                    }
                }
            }
        }
    }
    if g.kind == 2u8 {
        let t = g.t;
        assert(t < de.tags.len() && de.tags[t as int] == WATCHED_UNKNOWN_TAG && xany(tr[b as int], t)
            && t < ab.count && !ab.nodes[t].cell) by {
            reveal(cgoal_i);
        }
        let j = choose|j: int| 0 <= j < 6 && xheld(tr[b as int], j, t);
        assert(0 <= j < 6 && xheld(tr[b as int], j, t)) by {
            let d1 = tr[b as int];
            assert(xheld(d1, 0, t) || xheld(d1, 1, t) || xheld(d1, 2, t) || xheld(d1, 3, t) || xheld(
                d1, 4, t) || xheld(d1, 5, t));
        }
        lemma_cset_i_run(ch, evs, tr, codes, m, d0, lx, lp, us, l);
        lemma_xheld_run(ch, evs.take(m as int + 1), tr, codes, b, l, j);
        assert(xheld(tr[l as int], j, t));
        lemma_count_grows(evs, b as int, l as int);
        lemma_shape_run(evs, b as int, l as int);
        assert(same_shape(al.nodes[t], ab.nodes[t]));
        assert(hh.tags[t as int] == de.tags[t as int]);
    }
    assert(l <= g.pos);
    assert(cgoal_i(evs, tr, m, lx, rts, us, c2, rc2, l, hh, g)) by {
        reveal(cgoal_i);
        if g.kind == 0u8 || g.kind == 2u8 || g.kind == 4u8 {
            if h + 1 < n {
                assert(cendk(evs, lx, c2) == ls[h + 1]);
            }
        }
    }
}

/// The case analysis at the entry of loop execution `i`, the path related to the instance there:
/// the head of the goal's iteration if the heads before it are good, else the iteration before
/// the first bad head, whose goal becomes its latch check, the first initialization of the slot
/// that came back, or the retag through a wildcard part that it skipped. For a head `h >= 1`,
/// the base pass runs first, with goal kind 3.
#[verifier::spinoff_prover]
#[verifier::rlimit(300)]
pub proof fn lemma_cent_rel_i(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat, XDrv, (u8, u8, u8, u8)) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat,
        bool)>, b0: nat,
    rho: spec_fn(nat) -> bool, chk: spec_fn(nat) -> u8, c: CCtx6, rc: (u8, u8, u8, u8), i: nat,
        de: XDrv, g: CGoal)
    -> (plan: spec_fn(nat) -> int)
    requires
        i < lx.len(),
        cinv_i(ch, evs, tr, codes, m, d0, lx, lp, rts, us, b0, chk, c, rc, i, lx[i as int][0],
            kue(de), g),
        !de.s.lost,
        cink(lp, i as int, c),
    ensures
        cent_i(evs, tr, lx, lp, rts, us, rho, chk, plan, c, rc, i, de, true) || (g.kind == 3u8
            && cent_i(evs, tr, lx, lp, rts, us, rho, chk, plan, c, rc, i, de, false)),
    decreases lx.len() - i, 1nat,
{
    hide(cinv_i);
    hide(cgoal_i);
    hide(cst_i);
    hide(ccode_i);
    hide(klatch_u);
    hide(cset_i);
    hide(cagree_i);
    hide(crl);
    hide(csnap_ok);
    hide(crel_i);
    hide(ckhc);
    hide(chead_i);
    hide(khead_result);
    hide(kusable_ok);
    hide(cnorevive);
    hide(cnowild);
    hide(cgood_i);
    hide(cbase_i_ok);
    let ls = lx[i as int];
    let b = ls[0];
    let n = ls.len();
    let e = cendk(evs, lx, c);
    let r = rts(i, de, rc);
    let usi = us(i);
    assert(cset_i(ch, evs, tr, codes, m, d0, lx, lp, us) && cgoal_i(evs, tr, m, lx, rts, us, c, rc,
        b, kue(de), g) && (c.id >= 0 ==> c.id < i)) by {
        reveal(cinv_i);
    }
    assert(b <= g.pos <= m && g.kind <= 4u8 && (g.kind == 1u8 || g.kind == 3u8 ==> g.pos == e))
        by {
        reveal(cgoal_i);
    }
    assert(lx_ok(evs, lx, lp)) by {
        reveal(cset_i);
    }
    assert(cheads(evs, ls));
    assert(ls[n - 1] <= e) by {
        if c.id >= 0 {
            assert(lp[i as int].0 >= 0);
        }
    }
    let ht = lemma_cfind_seg(ls, g.pos, 0);
    let fo = lemma_cbad_i(evs, tr, ls, de, b, r, usi, ht, 1);
    let h: int = match fo {
        None => ht,
        Some(f) => f - 1,
    };
    let l = ls[h];
    let hh = chead_p(tr, lx, i, h, de, r);
    assert(hh == chead_i(de, tr[l as int], de.tags.len() as nat, r));
    let c2 = if h + 1 < n {
        CCtx6 { id: i as int, it: h, snap: de }
    } else {
        c
    };
    let rc2 = if h + 1 < n {
        rts(i, de, rc)
    } else {
        rc
    };
    let cb = CCtx6 { id: i as int, it: 0, snap: de };
    assert(h == 0 || cgood_i(evs, tr, ls, de, b, r, usi, h));
    // The goal from the head.
    let g2: CGoal;
    match fo {
        None => {
            g2 = g;
            lemma_cgoal_carry_i(ch, evs, tr, codes, m, d0, lx, lp, rts, us, b0, chk, c, rc, i, de,
                g, ht);
        },
        Some(f) => {
            assert(ls[f] <= g.pos) by {
                if f < ht {
                    assert(ls[f] < ls[ht]);
                }
            }
            assert(ls[h] < ls[f]);
            assert(cendk(evs, lx, c2) == ls[f]);
            assert(!cgood_i(evs, tr, ls, de, b, r, usi, f));
            if !klatch_u(tr[ls[f] as int].s, de.s, de.tags, usi, r.0, r.1, r.2, r.3) {
                g2 = CGoal { kind: 1u8, pos: ls[f], t: 0 };
                assert(cgoal_i(evs, tr, m, lx, rts, us, c2, rc2, l, hh, g2)) by {
                    reveal(cgoal_i);
                }
            } else if !cnorevive(tr, de, b, ls[f]) {
                let tp = lemma_crevive_goal_i(ch, evs, tr, codes, m, d0, lx, lp, rts, us, b0, chk,
                    c, rc, i, de, g, f);
                g2 = CGoal { kind: 2u8, pos: tp.1, t: tp.0 };
            } else {
                assert(!cnowild(evs, tr, b, ls[f])) by {
                    reveal(cgood_i);
                }
                assert(cnowild(evs, tr, b, ls[f - 1])) by {
                    reveal(cgood_i);
                    reveal(cnowild);
                }
                let q = lemma_cwild_goal_i(evs, tr, ls, b, f);
                g2 = CGoal { kind: 4u8, pos: q, t: 0 };
                assert(q < ls[f] <= m);
                assert(cgoal_i(evs, tr, m, lx, rts, us, c2, rc2, l, hh, g2)) by {
                    reveal(cgoal_i);
                }
            }
        },
    }
    assert(l <= g.pos) by {
        if h < ht {
            assert(ls[h] < ls[ht]);
        }
    }
    lemma_cinv_head_i(ch, evs, tr, codes, m, d0, lx, lp, rts, us, b0, chk, c, rc, i, de, g, h, g2);
    assert(g.kind == 3u8 ==> g2.kind != 3u8 || h + 1 == n) by {
        if g.kind == 3u8 && g2.kind == 3u8 {
            assert(fo is None);
            assert(ht + 1 == n) by {
                if ht + 1 < n {
                    assert(ls[ht + 1] <= ls[n - 1]) by {
                        if ht + 1 < n - 1 {
                            assert(ls[ht + 1] < ls[n - 1]);
                        }
                    }
                }
            }
        }
    }
    assert(g.kind != 3u8 ==> g2.kind != 3u8);
    let sub = lemma_cmain_i(ch, evs, tr, codes, m, d0, lx, lp, rts, us, b0, rho, chk, c2, rc2,
        (i + 1) as nat, l, hh, g2);
    // The base pass, for a later head.
    let gb = CGoal { kind: 3u8, pos: ls[1], t: 0 };
    let pb: spec_fn(nat) -> int = if h >= 1 {
        assert(ls[1] <= g.pos) by {
            if 1 < h {
                assert(ls[1] < ls[h]);
            }
        }
        lemma_cinv_base_i(ch, evs, tr, codes, m, d0, lx, lp, rts, us, b0, chk, c, rc, i, de, g);
        lemma_cmain_i(ch, evs, tr, codes, m, d0, lx, lp, rts, us, b0, rho, chk, cb, rts(i, de, rc),
            (i + 1) as nat, b, kue(de), gb)
    } else {
        |x: nat| 0int
    };
    let plan = |x: nat|
        if x == i {
            h
        } else if h >= 1 && cvx(lp, x, cb, (i + 1) as nat) {
            pb(x)
        } else {
            sub(x)
        };
    if h >= 1 {
        assert forall|x: nat| #[trigger] cvx(lp, x, cb, (i + 1) as nat) implies plan(x) == pb(x) by {
            lemma_cvx_ge(lp, x, cb, (i + 1) as nat);
        }
        lemma_cfrom_i_plan(evs, tr, lx, lp, rts, us, rho, chk, plan, pb, cb, rts(i, de, rc),
            (i + 1) as nat, b, kue(de), true, true);
        lemma_cfrom_i_plan(evs, tr, lx, lp, rts, us, rho, chk, plan, pb, cb, rts(i, de, rc),
            (i + 1) as nat, b, kue(de), false, true);
    }
    assert forall|x: nat| #[trigger] cvx(lp, x, c2, (i + 1) as nat) implies plan(x) == sub(x) by {
        lemma_cvx_ge(lp, x, c2, (i + 1) as nat);
        if h >= 1 && cvx(lp, x, cb, (i + 1) as nat) {
            if h + 1 < n {
                lemma_cvx_disj_iter(lp, x, i, 0, h, de, de);
            } else {
                lemma_cvx_disj_exit(lp, x, i, 0, de, c);
            }
        }
    }
    lemma_cfrom_i_plan(evs, tr, lx, lp, rts, us, rho, chk, plan, sub, c2, rc2, (i + 1) as nat, l,
        hh, true, true);
    lemma_cfrom_i_plan(evs, tr, lx, lp, rts, us, rho, chk, plan, sub, c2, rc2, (i + 1) as nat, l,
        hh, false, true);
    assert(plan(i) == h);
    plan
}

// =============================================================================================
// Before the first loop entry
// =============================================================================================

/// A step of the instance is the check's plain step with the instance's choices.
pub proof fn lemma_xstep_xnext(ch: spec_fn(nat) -> u8, d: XDrv, ev: TEv, code: u8, d2: XDrv)
    requires
        xstep(ch, d, ev, code, d2),
    ensures
        xnext(ch, d, ev) == (code, d2),
{
    hide(kaccess);
    hide(kdealloc);
    hide(kexpose);
    hide(kend);
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(xnew);
}

/// A retag through the unknown tag, or a `Cell` from a pointer created from an integer, fills
/// no slot, whatever the choice.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_knb_choice(s: KState, parent: u8, covers: bool, in_cell: bool, freeze: bool,
    is_shared: bool, is_protected: bool, is_strong: bool, c1: u8, c2: u8)
    requires
        parent == WATCHED_UNKNOWN_TAG || (parent == WATCHED_EXPOSED_TAG && is_shared && (if covers {
            in_cell
        } else {
            !freeze
        })),
    ensures
        knb_plan(s, parent, true, covers, in_cell, freeze, is_shared, is_protected, c1, true)
            == knb_plan(s, parent, true, covers, in_cell, freeze, is_shared, is_protected, c2, true),
        knb_state(s, parent, true, covers, in_cell, freeze, is_shared, is_protected, is_strong, c1,
            true) == knb_state(s, parent, true, covers, in_cell, freeze, is_shared, is_protected,
            is_strong, c2, true),
        knb_tag(s, parent, true, covers, in_cell, freeze, is_shared, is_protected, c1, true)
            == knb_tag(s, parent, true, covers, in_cell, freeze, is_shared, is_protected, c2, true),
{
    let p1 = knb_plan(s, parent, true, covers, in_cell, freeze, is_shared, is_protected, c1, true);
    let p2 = knb_plan(s, parent, true, covers, in_cell, freeze, is_shared, is_protected, c2, true);
    assert(!p1.fresh && !p2.fresh);
    assert(p1 == p2);
}

/// The plain step of the check with two choices that agree on every retag that makes a tag.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn lemma_xnext_choice(ch1: spec_fn(nat) -> u8, ch2: spec_fn(nat) -> u8, d: XDrv,
    ev: TEv)
    requires
        ev is Retag && xadds(d, ev->Retag_0, ev->Retag_1) ==> ch1(d.tags.len() as nat) == ch2(
            d.tags.len() as nat),
    ensures
        xnext(ch1, d, ev) == xnext(ch2, d, ev),
{
    hide(kaccess);
    hide(kdealloc);
    hide(kexpose);
    hide(kend);
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    match ev {
        TEv::Retag(p, g) => {
            let n = d.tags.len() as nat;
            if !xadds(d, p, g) {
                let tag = xtag(d, p);
                let rd = if g.covers && !new_is_cell(g) {
                    kaccess(d.s, tag, false, true)
                } else {
                    (WATCHED_OK, d.s)
                };
                lemma_knb_choice(rd.1, tag, g.covers, g.in_cell, g.freeze, g.is_shared,
                    g.is_protected, g.is_strong, ch1(n), ch2(n));
            }
        },
        _ => {},
    }
}

/// The first loop entry (the run's end without loops, past the report).
pub open spec fn cb0(lx: Seq<Seq<nat>>, m: nat) -> nat {
    if lx.len() > 0 {
        lx[0][0]
    } else {
        m + 1
    }
}

/// No pointer the path uses carries the unknown tag before the first loop head: the heads
/// forget tags and reset pointers, nothing before them does.
pub open spec fn crho0(lx: Seq<Seq<nat>>, rho: spec_fn(nat) -> bool) -> bool {
    forall|q: nat| (lx.len() == 0 || q < lx[0][0]) ==> !#[trigger] rho(q)
}

/// Before the first loop entry, the check is the instance.
pub proof fn lemma_cphase1_eq(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    us: spec_fn(nat) -> Seq<(nat, bool)>, rho: spec_fn(nat) -> bool, chk: spec_fn(nat) -> u8,
    q: nat)
    requires
        cset_i(ch, evs, tr, codes, m, d0, lx, lp, us),
        cagree_i(ch, chk, evs, tr, cb0(lx, m), m),
        crho0(lx, rho),
        q <= cb0(lx, m),
        q <= m + 1,
    ensures
        cst(chk, evs, rho, 0, q, d0) == tr[q as int],
        forall|y: nat| y < q ==> #[trigger] ccode(chk, evs, rho, 0, y, d0) == codes[y as int],
    decreases q,
{
    hide(cst);
    hide(ccode);
    hide(cnext_st);
    hide(xnext);
    hide(cset_i);
    hide(cagree_i);
    hide(xstep);
    if q == 0 {
        assert(tr[0] == d0) by {
            reveal(cset_i);
        }
        assert(cst(chk, evs, rho, 0, 0, d0) == d0) by {
            reveal(cst);
        }
    } else {
        let u = (q - 1) as nat;
        lemma_cphase1_eq(ch, evs, tr, codes, m, d0, lx, lp, us, rho, chk, u);
        lemma_cst_step(chk, evs, rho, 0, u, d0);
        assert(!rho(u)) by {
            if lx.len() > 0 {
                assert(u < lx[0][0]);
            }
        }
        let e1 = evs.take(m as int + 1);
        lemma_cset_i_run(ch, evs, tr, codes, m, d0, lx, lp, us, u);
        assert(xstep(ch, tr[u as int], evs[u as int], codes[u as int], tr[u as int + 1])) by {
            assert(xstep(ch, tr[u as int], e1[u as int], codes[u as int], tr[u as int + 1]));
        }
        lemma_xstep_xnext(ch, tr[u as int], evs[u as int], codes[u as int], tr[u as int + 1]);
        let ev = evs[u as int];
        assert(ev is Retag && xadds(tr[u as int], ev->Retag_0, ev->Retag_1) ==> chk(
            tr[u as int].tags.len() as nat) == ch(tr[u as int].tags.len() as nat)) by {
            reveal(cagree_i);
            assert(u < cb0(lx, m));
        }
        lemma_xnext_choice(chk, ch, tr[u as int], ev);
        assert(cnext_st(chk, tr[u as int], ev, false) == xnext(chk, tr[u as int], ev)) by {
            reveal(cnext_st);
        }
        assert forall|y: nat| y < q implies #[trigger] ccode(chk, evs, rho, 0, y, d0) == codes[
            y as int] by {
            if y < u {
            } else {
                assert(y == u);
            }
        }
    }
}

/// Theorem 30's path from the start: equal to the instance up to the first loop entry, then
/// related to it, or with `lost` set.
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
pub proof fn lemma_cphase1(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat, XDrv, (u8, u8, u8, u8)) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat,
        bool)>,
    rho: spec_fn(nat) -> bool, chk: spec_fn(nat) -> u8) -> (plan: spec_fn(nat) -> int)
    requires
        cset_i(ch, evs, tr, codes, m, d0, lx, lp, us),
        cagree_i(ch, chk, evs, tr, cb0(lx, m), m),
        crho0(lx, rho),
    ensures
        cfrom_i(evs, tr, lx, lp, rts, us, rho, chk, plan, ctopk(d0), croots_top(), 0, 0, d0, true,
        false),
{
    hide(cst);
    hide(ccode);
    hide(cnext_st);
    hide(xnext);
    hide(cset_i);
    hide(cagree_i);
    hide(xstep);
    hide(cinv_i);
    hide(cgoal_i);
    hide(crel_i);
    hide(ckhc);
    let c = ctopk(d0);
    let rc = croots_top();
    let b0 = cb0(lx, m);
    assert(m < evs.len() && lx_ok(evs, lx, lp) && codes[m as int] != WATCHED_OK && (forall|y: int|
        0 <= y < m ==> #[trigger] codes[y] == WATCHED_OK)) by {
        reveal(cset_i);
    }
    assert(cendk(evs, lx, c) == evs.len());
    if lx.len() == 0 || m < b0 {
        lemma_cphase1_eq(ch, evs, tr, codes, m, d0, lx, lp, us, rho, chk, m + 1);
        assert(ccode(chk, evs, rho, 0, m, d0) != WATCHED_OK);
        if lx.len() == 0 {
            assert(crep(chk, evs, rho, 0, evs.len(), d0));
        } else {
            assert(cink(lp, 0, c));
            assert(crep(chk, evs, rho, 0, b0, d0));
        }
        return |x: nat| 0int;
    }
    // The first loop entry, before the report.
    assert(cink(lp, 0, c)) by {
        assert(-1 <= lp[0].0 < 0);
    }
    lemma_cphase1_eq(ch, evs, tr, codes, m, d0, lx, lp, us, rho, chk, b0);
    assert(!crep(chk, evs, rho, 0, b0, d0)) by {
        if crep(chk, evs, rho, 0, b0, d0) {
            let y = choose|y: nat| 0 <= y < b0 && #[trigger] ccode(chk, evs, rho, 0, y, d0)
                != WATCHED_OK;
            assert(codes[y as int] == WATCHED_OK);
        }
    }
    let de = cst(chk, evs, rho, 0, b0, d0);
    assert(de == tr[b0 as int]);
    let ab = tree_run(evs.take(b0 as int))->Ok_0;
    let e1 = evs.take(m as int + 1);
    lemma_cset_i_run(ch, evs, tr, codes, m, d0, lx, lp, us, b0);
    lemma_cset_i_at(ch, evs, tr, codes, m, d0, lx, lp, us, b0);
    lemma_ckhc_id(tr[b0 as int]);
    lemma_kue_ckhc(tr[b0 as int]);
    let ls0 = lx[0];
    assert(cheads(evs, ls0));
    assert forall|i2: int| 0 <= i2 < lx.len() && #[trigger] cink(lp, i2, c) implies b0 <= lx[i2][0]
        by {
        if i2 > 0 {
            assert(lp[i2].0 < 0);
            assert(lp[0] == lp[i2]);
            assert(ls0[0] <= ls0[ls0.len() - 1]) by {
                if ls0.len() > 1 {
                    assert(ls0[0] < ls0[ls0.len() - 1]);
                }
            }
        }
    }
    let g = CGoal { kind: 0u8, pos: m, t: 0 };
    let plan = if de.s.lost {
        let lg = lemma_cgoal_lost(ch, evs, tr, codes, m, d0, lx, lp, us, c, 0, b0, de, g);
        lemma_clost_ent(evs, tr, lx, lp, rts, us, rho, chk, c, rc, 0, de, lg)
    } else {
        lemma_crel_i_id(ab, tr[b0 as int]);
        assert(cgoal_i(evs, tr, m, lx, rts, us, c, rc, b0, kue(de), g)) by {
            reveal(cgoal_i);
        }
        assert(crl(ab, tr[b0 as int], kue(de)));
        assert(cinv_i(ch, evs, tr, codes, m, d0, lx, lp, rts, us, b0, chk, c, rc, 0, b0, kue(de),
            g))
            by {
            reveal(cinv_i);
        }
        lemma_cent_rel_i(ch, evs, tr, codes, m, d0, lx, lp, rts, us, b0, rho, chk, c, rc, 0, de, g)
    };
    assert(cstm(false, chk, evs, rho, 0, b0, d0) == de);
    assert(cfrom_i(evs, tr, lx, lp, rts, us, rho, chk, plan, c, rc, 0, 0, d0, true,
        false) == (crep(chk,
        evs, rho, 0, b0, d0) || cent_i(evs, tr, lx, lp, rts, us, rho, chk, plan, c, rc, 0, de,
            true)));
    plan
}

// =============================================================================================
// The check's choices
// =============================================================================================

/// The retag at `q` makes tag `n`.
pub open spec fn cmk(evs: Seq<TEv>, tr: Seq<XDrv>, q: int, n: nat) -> bool {
    evs[q] is Retag && xadds(tr[q], evs[q]->Retag_0, evs[q]->Retag_1) && tr[q].tags.len() == n
}

/// The check's choice at the retag at `q`: the instance's before the first loop entry `b0`,
/// after it the instance's when it fills `W` or `T`, else none.
pub open spec fn cchoice_at(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, b0: nat, q: int)
    -> u8 {
    let n = tr[q].tags.len() as nat;
    if q < b0 {
        ch(n)
    } else {
        cchoice_w(cread(tr[q].s, xtag(tr[q], evs[q]->Retag_0), evs[q]->Retag_1).1, xtag(tr[q],
            evs[q]->Retag_0), evs[q]->Retag_1, ch(n))
    }
}

/// The check's choices: for each tag, the choice at the retag of the instance's run that makes
/// it.
pub open spec fn cchk_i(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, b0: nat, m: nat)
    -> spec_fn(nat) -> u8 {
    |n: nat|
        if exists|q: int| 0 <= q <= m && #[trigger] cmk(evs, tr, q, n) {
            cchoice_at(ch, evs, tr, b0, choose|q: int| 0 <= q <= m && #[trigger] cmk(evs, tr, q, n))
        } else {
            6u8
        }
}

/// The instance's number of tags never decreases.
pub proof fn lemma_tags_mono(evs: Seq<TEv>, tr: Seq<XDrv>, x: nat, y: nat)
    requires
        x <= y,
        clens(evs, tr, x, y),
    ensures
        tr[x as int].tags.len() <= tr[y as int].tags.len(),
    decreases y - x,
{
    if y > x {
        let u = (y - 1) as nat;
        assert(clens(evs, tr, x, u));
        lemma_tags_mono(evs, tr, x, u);
        assert(tr[u as int + 1].tags.len() == cnlen(tr[u as int].tags.len() as nat, evs[u as int]));
    }
}

/// Each tag is made at one retag.
pub proof fn lemma_cmk_unique(evs: Seq<TEv>, tr: Seq<XDrv>, m: nat, q1: int, q2: int, n: nat)
    requires
        clens(evs, tr, 0, m + 1),
        0 <= q1 <= m,
        0 <= q2 <= m,
        cmk(evs, tr, q1, n),
        cmk(evs, tr, q2, n),
    ensures
        q1 == q2,
{
    if q1 < q2 {
        assert(tr[q1 + 1].tags.len() == cnlen(tr[q1].tags.len() as nat, evs[q1]));
        assert(clens(evs, tr, (q1 + 1) as nat, q2 as nat));
        lemma_tags_mono(evs, tr, (q1 + 1) as nat, q2 as nat);
    } else if q2 < q1 {
        assert(tr[q2 + 1].tags.len() == cnlen(tr[q2].tags.len() as nat, evs[q2]));
        assert(clens(evs, tr, (q2 + 1) as nat, q1 as nat));
        lemma_tags_mono(evs, tr, (q2 + 1) as nat, q1 as nat);
    }
}

/// The check's choices agree with the instance's as theorem 30's paths need.
pub proof fn lemma_cchk_i(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>, codes: Seq<u8>,
    m: nat, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    us: spec_fn(nat) -> Seq<(nat, bool)>, b0: nat)
    requires
        cset_i(ch, evs, tr, codes, m, d0, lx, lp, us),
    ensures
        cagree_i(ch, cchk_i(ch, evs, tr, b0, m), evs, tr, b0, m),
{
    let chk = cchk_i(ch, evs, tr, b0, m);
    lemma_cset_i_lens(ch, evs, tr, codes, m, d0, lx, lp, us, 0, m + 1);
    assert forall|q: int|
        0 <= q <= m && #[trigger] evs[q] is Retag && xadds(tr[q], evs[q]->Retag_0, evs[q]->Retag_1)
            implies chk(tr[q].tags.len() as nat) == (if q < b0 {
        ch(tr[q].tags.len() as nat)
    } else {
        cchoice_w(cread(tr[q].s, xtag(tr[q], evs[q]->Retag_0), evs[q]->Retag_1).1, xtag(tr[q],
            evs[q]->Retag_0), evs[q]->Retag_1, ch(tr[q].tags.len() as nat))
    }) by {
        let n = tr[q].tags.len() as nat;
        assert(cmk(evs, tr, q, n));
        let q2 = choose|q2: int| 0 <= q2 <= m && #[trigger] cmk(evs, tr, q2, n);
        lemma_cmk_unique(evs, tr, m, q, q2, n);
        assert(chk(n) == cchoice_at(ch, evs, tr, b0, q2));
    }
}

// =============================================================================================
// Theorem 30
// =============================================================================================

/// With the resets `rho`, some path of the check as CBMC runs it (a plan of heads, with the slot
/// choices `chk`) reports.
pub open spec fn ccatch_i(evs: Seq<TEv>, tr: Seq<XDrv>, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat, XDrv, (u8, u8, u8, u8)) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat,
    bool)>, chk: spec_fn(nat) -> u8, d0: XDrv, rho: spec_fn(nat) -> bool) -> bool {
    exists|plan: spec_fn(nat) -> int|
        #[trigger] cfrom_i(evs, tr, lx, lp, rts, us, rho, chk, plan, ctopk(d0), croots_top(), 0, 0,
        d0, true, false)
}

/// Theorem 30 (loops with contracts, with pointers created from integers, as CBMC runs the check).
/// Take a run of events that follows Kani's frames (`a5_frames`), which the tree accepts up to its
/// last event and rejects at its last event, with any number of exposure slots, any pointers
/// created from integers and any wildcard trees, and its loop executions, each with `cl2` and `cl4`
/// and `usable` clauses that name tags older than it. Then some instance reports at an event `m`
/// (theorem 19), and for any roots that each loop execution computes from the state where the path
/// enters it and from the roots of the execution around it (`rts(i, de, rc)`: a loop inside
/// another one in the same function keeps only the slots of the enclosing loop's `inits`), whatever
/// pointers the paths reset after the first loop head (`rho`), some path of Kani's contract check
/// as CBMC runs it reports. Before the first loop entry the path is the
/// instance. After it, the path's heads choose `unknown_exposed`, base passes included, and the
/// wrappers fail closed past a head: an access through a pointer created from an integer or a tag
/// of a wildcard tree reports, and a retag through one, or through the unknown tag while the
/// allocation has a wildcard tree, sets `lost`, after which every verdict reports and every latch
/// check of an iteration entered before fails. A head skips no iteration with such a retag.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn theorem_kcontract_int(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>,
    lp: Seq<(int, int)>, rts: spec_fn(nat, XDrv, (u8, u8, u8, u8)) -> (u8, u8, u8, u8),
    us: spec_fn(nat) -> Seq<(nat, bool)>)
    requires
        xinit(d0),
        a5_frames(evs),
        evs.len() > 0,
        tree_ok(evs.drop_last()),
        !tree_ok(evs),
        lx_ok(evs, lx, lp),
        forall|i: int| 0 <= i < lx.len() ==> #[trigger] cloop(evs, lx[i]),
        forall|i: nat, q: int|
            i < lx.len() && 0 <= q < us(i).len() ==> (#[trigger] us(i)[q]).0 < tree_run(evs.take(
                lx[i as int][0] as int))->Ok_0.count,
    ensures
        exists|ch: spec_fn(nat) -> u8, tr: Seq<XDrv>, codes: Seq<u8>, m: nat|
            #[trigger] xreport(ch, evs, tr, codes, m, d0) && forall|rho: spec_fn(nat) -> bool|
                crho0(lx, rho) ==> #[trigger] ccatch_i(evs, tr, lx, lp, rts, us, cchk_i(ch, evs,
                    tr, cb0(lx, m), m), d0, rho),
{
    hide(xreport);
    hide(cfrom_i);
    hide(cset_i);
    theorem_kcomplete(evs, d0);
    let (ch, tr, codes, m) = choose|ch: spec_fn(nat) -> u8, tr: Seq<XDrv>, codes: Seq<u8>, m: nat|
        #[trigger] xreport(ch, evs, tr, codes, m, d0);
    let kk = (evs.len() - 1) as int;
    assert(m < evs.len()) by {
        reveal(xreport);
    }
    assert(evs.drop_last() =~= evs.take(kk));
    lemma_tree_take_ok(evs, m as int, kk);
    assert(cset_i(ch, evs, tr, codes, m, d0, lx, lp, us)) by {
        reveal(cset_i);
    }
    let b0 = cb0(lx, m);
    let chk = cchk_i(ch, evs, tr, b0, m);
    lemma_cchk_i(ch, evs, tr, codes, m, d0, lx, lp, us, b0);
    assert forall|rho: spec_fn(nat) -> bool| crho0(lx, rho) implies #[trigger] ccatch_i(evs, tr, lx,
        lp, rts, us, chk, d0, rho) by {
        let plan = lemma_cphase1(ch, evs, tr, codes, m, d0, lx, lp, rts, us, rho, chk);
        assert(cfrom_i(evs, tr, lx, lp, rts, us, rho, chk, plan, ctopk(d0), croots_top(), 0, 0, d0,
            true, false));
    }
}

/// Theorem 30 with the frame model in place of `a5_frames`, `cl2` and `cl4`: each loop execution's
/// heads are in the code of one frame (`kf`), before the run's last event.
pub proof fn theorem_kcontract_int_frames(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>,
    lp: Seq<(int, int)>, rts: spec_fn(nat, XDrv, (u8, u8, u8, u8)) -> (u8, u8, u8, u8),
    us: spec_fn(nat) -> Seq<(nat, bool)>, fs: Seq<Frame>, kf: spec_fn(nat) -> int)
    requires
        xinit(d0),
        frames_ok(evs, fs),
        evs.len() > 0,
        tree_ok(evs.drop_last()),
        !tree_ok(evs),
        lx_ok(evs, lx, lp),
        forall|i: int|
            0 <= i < lx.len() ==> #[trigger] fheads(fs, kf(i as nat), lx[i]) && lx[i][lx[i].len()
                - 1] < evs.len(),
        forall|i: nat, q: int|
            i < lx.len() && 0 <= q < us(i).len() ==> (#[trigger] us(i)[q]).0 < tree_run(evs.take(
                lx[i as int][0] as int))->Ok_0.count,
    ensures
        exists|ch: spec_fn(nat) -> u8, tr: Seq<XDrv>, codes: Seq<u8>, m: nat|
            #[trigger] xreport(ch, evs, tr, codes, m, d0) && forall|rho: spec_fn(nat) -> bool|
                crho0(lx, rho) ==> #[trigger] ccatch_i(evs, tr, lx, lp, rts, us, cchk_i(ch, evs,
                    tr, cb0(lx, m), m), d0, rho),
{
    lemma_frames_a5(evs, fs);
    assert forall|i: int| 0 <= i < lx.len() implies #[trigger] cloop(evs, lx[i]) by {
        assert(fheads(fs, kf(i as nat), lx[i]));
        assert(cheads(evs, lx[i]));
        lemma_frames_cloop(evs, fs, kf(i as nat), lx[i]);
    }
    theorem_kcontract_int(evs, d0, lx, lp, rts, us);
}

} // verus!
