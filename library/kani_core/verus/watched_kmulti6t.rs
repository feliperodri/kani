// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Theorem 26: several loops and nested loops with exposure slots.
//!
//! For each choice of the pointers the paths reset, the proof fixes the plan of heads from the
//! `k = 0` instance alone (`cplan`), which fixes the exposures the path sees and so the path's
//! virtual run (`cvP`). Theorem 19's instance on that virtual run (`lemma_kinst_keep`) has the
//! `k = 0` instance's `W` and `T`, so it reports at the same event `m`; the check takes its slot
//! choices from it (`cchk`). From the start, the invariant of `watched_kmulti6r` holds, and its
//! recursion (`lemma_cmain6m`) gives a path that reports.

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_impl::{WatchedSlot, slot_empty_fn, WATCHED_OK, WATCHED_UNKNOWN_TAG};
use crate::watched_compose::{no_int, no_int_ev};
use crate::watched_wild::*;
use crate::watched_kspec::*;
use crate::watched_kloop::*;
use crate::watched_kloopr::*;
use crate::watched_kwild::*;
use crate::watched_kperm::*;
use crate::watched_kinst::*;
use crate::watched_knoexp::*;
use crate::watched_kcontract::*;
use crate::watched_kcontractr::*;
use crate::watched_kcontract6::*;
use crate::watched_kvirt::*;
use crate::watched_kwt::*;
use crate::watched_kcontract6r::*;
use crate::watched_kloops::*;
use crate::watched_kloopsr::{CCtx, CGoal, cin, cend_of, lx_ok, cst, ccode, crs, ctop};
use crate::watched_kframes::{Frame, frames_ok, fheads, lemma_frames_a5, lemma_frames_cloop};
use crate::watched_kloops6::*;
use crate::watched_kpath6::*;
use crate::watched_kinst6::*;
use crate::watched_kmulti6::*;
use crate::watched_kmulti6s::*;
use crate::watched_kmulti6r::*;

verus! {

// =============================================================================================
// The start
// =============================================================================================

/// The check's start is related to itself, fills no slot, keeps `ckhc`, and knows the root.
pub proof fn lemma_crel6_start(d0: XDrv)
    requires
        xinit(d0),
    ensures
        crel6(tree_init(), d0, d0),
        cE(tree_init(), d0),
        ckhc(d0),
        forall|x: nat| #[trigger] ckn(d0, x) == kn0()(x),
{
    let a = tree_init();
    assert(a.count == 1);
    assert forall|q: nat, u: nat|
        q < a.count && clive(d0, q) && #[trigger] a.nodes[q].ancestors.contains(u) implies clive(
        d0, u) by {
        assert(q == 0);
        assert(a.nodes[0] == root_node());
        assert(root_node().ancestors.contains(u) ==> u == 0);
    }
    assert(kslot(d0.s, 0) == slot_empty_fn() && kslot(d0.s, 1) == slot_empty_fn());
    assert(d0.s.cell == 0u8);
    assert(0u8 & 3u8 == 0u8) by (bit_vector);
    assert(crel_slot(d0, d0, 0) && crel_slot(d0, d0, 1));
    assert forall|j: int| 2 <= j < 6 implies #[trigger] crel_eslot(d0, d0, j) by {
        assert(!kslot(d0.s, j).chosen);
    }
    assert forall|j: int| 2 <= j < 6 implies #[trigger] ce_j(a, d0, j) by {
        assert(!kslot(d0.s, j).chosen);
    }
    assert forall|j: int| 0 <= j < 6 && #[trigger] kslot(d0.s, j).chosen implies khc(kslot(d0.s,
        j)) by {}
    assert(d0.tags.len() == 1 && d0.tags[0] == 0u8);
    assert forall|x: nat| #[trigger] ckn(d0, x) == kn0()(x) by {}
}

// =============================================================================================
// The setting
// =============================================================================================

/// The instance's choices put in exposure slots only tags its run exposes.
pub proof fn lemma_csel_exposed6(v: Seq<TEv>, kk: nat, ev0: bool, y: Option<nat>,
    tt: Option<nat>, k: u8)
    requires
        kk <= v.len(),
        tree_ok(v.take(kk as int)),
    ensures
        csel_exposed(xch(y, tt, xsl(v, kk, ev0, y, tt, k)), v, kk),
{
    let sl = xsl(v, kk, ev0, y, tt, k);
    let el = xel(v, kk, ev0, y, tt);
    let l = xexp_list(v, kk, el);
    lemma_xsl_props(v, kk, ev0, y, tt, k);
    assert forall|n: nat| 2 <= #[trigger] xch(y, tt, sl)(n) < 6 implies exists|t: nat|
        t < kk && v[t as int] == TEv::Expose(TPtr::Tag(n)) && n < tcount(v, t) by {
        lemma_xch_e(y, tt, sl, n);
        let i = choose|i: int| 0 <= i < sl.len() && sl[i] == n;
        assert(sl[i] == l[i]);
        assert(l.contains(n));
        let t = lemma_xexp_list_at(v, kk, el, n);
        assert(v[t as int] == TEv::Expose(TPtr::Tag(n)) && n < tcount(v, t));
    }
}

/// A state of a run without pointers created from integers: no `lost`, no wildcard tree, every
/// code a tag of the allocation's tree.
pub proof fn lemma_ck0_ok_run(ch: spec_fn(nat) -> u8, evs: Seq<TEv>, tr: Seq<XDrv>,
    codes: Seq<u8>, t: nat)
    requires
        xtrace(ch, evs, tr, codes),
        no_int(evs),
        t <= evs.len(),
        tree_ok(evs.take(t as int)),
    ensures
        ck0_ok(tr[t as int]),
{
    hide(cctx);
    lemma_nolost_run(ch, evs, tr, codes, t);
    lemma_cctx_run(ch, evs, tr, codes, t);
    let a = tree_run(evs.take(t as int))->Ok_0;
    lemma_cctx_get(a, tr[t as int]);
    assert forall|q: int| 0 <= q < tr[t as int].tags.len() implies #[trigger] tr[t as int].tags[q]
        <= 0xCDu8 by {
        lemma_ccode_known(a, tr[t as int], q as nat);
    }
}

/// The setting for the resets `rho`: the plan from the `k = 0` instance `tr0` (reporting at
/// `m`), the instance on the plan's virtual run, and the check's choices from it.
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
pub proof fn lemma_cset6m_start(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, y: Option<nat>, tt: Option<nat>, tp: nat, tr0: Seq<XDrv>,
    codes0: Seq<u8>, m: nat) -> (r: (spec_fn(nat) -> u8, Seq<XDrv>, Seq<u8>))
    requires
        xinit(d0),
        no_int(evs),
        a5_frames(evs),
        evs.len() > 0,
        tree_ok(evs.drop_last()),
        lx_ok(evs, lx, lp),
        forall|i: int| 0 <= i < lx.len() ==> #[trigger] cloop(evs, lx[i]),
        forall|i: nat, q: int|
            i < lx.len() && 0 <= q < us(i).len() ==> (#[trigger] us(i)[q]).0 < tcount(evs, lx[
                i as int][0]),
        xsel_ok(evs, (evs.len() - 1) as nat, y, tt, tp),
        xreport(xch(y, tt, xsl(evs, (evs.len() - 1) as nat, d0.s.exposed_values, y, tt, 0u8)),
            evs, tr0, codes0, m, cd00(d0)),
        forall|t: int| 0 <= t <= m ==> #[trigger] ck0_ok(tr0[t]),
    ensures
        ({
            let (ch, trk, codes) = r;
            let plan = cplan(evs, tr0, lx, lp, rts, us, rho, ctop(d0), 0, 0, kn0(), CGoal {
                kind: 0u8,
                pos: m,
                t: 0,
            });
            cset6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, cchk(ch, trk[
                m as int]))
        }),
{
    hide(xreport);
    hide(cwt);
    hide(cwbits);
    hide(cplan);
    hide(ckw);
    let kk = (evs.len() - 1) as nat;
    let n = (evs.len() + 1) as nat;
    let g = CGoal { kind: 0u8, pos: m, t: 0 };
    let plan = cplan(evs, tr0, lx, lp, rts, us, rho, ctop(d0), 0, 0, kn0(), g);
    let keep = ckeepP(evs, lx, lp, rho, plan, d0);
    let v = cvP(evs, lx, lp, rho, plan, d0);
    assert(m < evs.len()) by {
        reveal(xreport);
    }
    let (trk, codes) = lemma_kinst_keep(evs, keep, d0, y, tt, tp, tr0, codes0, m, m + 1);
    let ch = xch(y, tt, xsl(v, kk, d0.s.exposed_values, y, tt, d0.s.expose_slots));
    let e1 = v.take(m as int + 1);
    assert(evs.drop_last() =~= evs.take(kk as int));
    lemma_tree_take_ok(evs, m as int, kk as int);
    lemma_tsim_run(evs, keep, n, kk as int);
    lemma_tsim_run(evs, keep, n, m as int);
    lemma_cvirt_no_int(evs, keep, n);
    lemma_no_int_take(v, m as int + 1);
    assert(e1.take(m as int) =~= v.take(m as int));
    let chk = cchk(ch, trk[m as int]);
    lemma_cagree6(ch, e1, trk, codes, 0, m);
    lemma_csel_exposed6(v, kk, d0.s.exposed_values, y, tt, d0.s.expose_slots);
    assert(cset6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk));
    (ch, trk, codes)
}

// =============================================================================================
// Theorem 26
// =============================================================================================

/// With the resets `rho`, some path of the check reports: a plan of heads, slot choices `chk`,
/// and states `trh` from which its heads take `W` and `T`.
pub open spec fn ccatch6(evs: Seq<TEv>, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>, d0: XDrv,
    rho: spec_fn(nat) -> bool) -> bool {
    exists|plan: spec_fn(nat) -> int, chk: spec_fn(nat) -> u8, trh: Seq<XDrv>|
        #[trigger] cfrom6(evs, trh, lx, lp, rts, us, rho, chk, plan, ctop6(d0), 0, 0, d0)
}

/// Theorem 26 (several and nested loops, any `k`). Take a run of events without pointers created
/// from integers, that follows Kani's frames (A5), which the tree accepts up to its last event
/// and rejects at its last event, with loop executions `lx` placed by `lp` (`lx_ok`: each at top
/// level or inside one iteration of another, in order), each of which ends no protector of a tag
/// older than it (L2) and leaves the tags its iterations create unprotected at its heads (L4),
/// and whose `usable` clauses `us(i)` name tags older than it. Then for any start `d0` of the
/// code, with any number of exposure slots, and any roots `rts(i)` of each loop, whatever
/// pointers the paths reset (`rho`), some path of Kani's contract check (`cfrom6`: a plan of
/// heads, slot choices for its retags, and head states) reports.
///
/// The path meets every assumption of the check on its way: each exposure's (`cfeas`), each
/// head's (`khead_result`), and, at each head, each `usable` clause's (`kusable_ok`). An exposure
/// the path sees (of a tag it knows, through a pointer it did not reset) is one the path's
/// virtual run keeps, so the check's exposure slots, which follow theorem 19's instance on that
/// run, pass it as the instance does; every other exposure is through the unknown tag, which
/// always passes. Without pointers created from integers no wildcard tree starts, so the check
/// never sets `lost`. The path ends at a verdict that is not `OK`: at or before the event where
/// theorem 20's `k = 0` instance reports (the violation, or the verdict of an access through the
/// unknown tag); at the first initialization of a tag that a slot held at a loop's entry and the
/// check does not know, through the unknown tag; or at a latch check that fails. The verdict of
/// the unknown tag and a failed latch check fail closed: Kani reports them as undecided.
///
/// A path jumps from a loop's entry to the head it picks: CBMC's first iteration of each loop,
/// which Kani's check runs first with the same slot choices, is not part of it.
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
pub proof fn theorem_kcontract_multi6(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>,
    lp: Seq<(int, int)>, rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>)
    requires
        xinit(d0),
        no_int(evs),
        a5_frames(evs),
        evs.len() > 0,
        tree_ok(evs.drop_last()),
        !tree_ok(evs),
        lx_ok(evs, lx, lp),
        forall|i: int| 0 <= i < lx.len() ==> #[trigger] cloop(evs, lx[i]),
        forall|i: nat, q: int|
            i < lx.len() && 0 <= q < us(i).len() ==> (#[trigger] us(i)[q]).0 < tcount(evs, lx[
                i as int][0]),
    ensures
        forall|rho: spec_fn(nat) -> bool| #[trigger] ccatch6(evs, lx, lp, rts, us, d0, rho),
{
    hide(xreport);
    hide(cfrom6);
    hide(cinv6m);
    hide(cset6m);
    hide(cat6m);
    hide(cgoal_ok);
    hide(cplan);
    hide(ckw);
    let r = lemma_kinst0(evs, d0);
    let (y, tt, tp, tr0, codes0, m) = r;
    let kk = (evs.len() - 1) as nat;
    let ch0 = xch(y, tt, xsl(evs, kk, d0.s.exposed_values, y, tt, 0u8));
    let e0 = evs.take(m as int + 1);
    assert(m < evs.len() && xtrace(ch0, e0, tr0, codes0)) by {
        reveal(xreport);
    }
    assert(evs.drop_last() =~= evs.take(kk as int));
    assert forall|t: int| 0 <= t <= m implies #[trigger] ck0_ok(tr0[t]) by {
        lemma_tree_take_ok(evs, t, kk as int);
        assert(e0.take(t) =~= evs.take(t));
        lemma_ck0_ok_run(ch0, e0, tr0, codes0, t as nat);
    }
    assert forall|rho: spec_fn(nat) -> bool| #[trigger] ccatch6(evs, lx, lp, rts, us, d0, rho) by {
        let g = CGoal { kind: 0u8, pos: m, t: 0 };
        let plan = cplan(evs, tr0, lx, lp, rts, us, rho, ctop(d0), 0, 0, kn0(), g);
        let (ch, trk, codes) = lemma_cset6m_start(evs, d0, lx, lp, rts, us, rho, y, tt, tp, tr0,
            codes0, m);
        let chk = cchk(ch, trk[m as int]);
        let v = cvP(evs, lx, lp, rho, plan, d0);
        assert(cset6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk));
        assert(trk[0] == d0) by {
            reveal(cset6m);
        }
        // The start.
        assert(v.take(0) =~= Seq::<TEv>::empty());
        lemma_crel6_start(d0);
        assert(cat6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, 0, d0, kn0()))
            by {
            reveal(cat6m);
        }
        let c = ctop6(d0);
        let cw = ctop(d0);
        assert(cgoal_ok(evs, lx, rts, us, trk, m, c, cw, 0, g, kn0())) by {
            reveal(cgoal_ok);
        }
        assert(cinv6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, c, cw, 0, 0,
            d0, g, kn0())) by {
            reveal(cinv6m);
        }
        lemma_cmain6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, c, cw, 0, 0,
            d0, g, kn0());
        assert(cfrom6(evs, trk, lx, lp, rts, us, rho, chk, plan, ctop6(d0), 0, 0, d0));
    }
}

/// Theorem 26 with the frame model in place of A5, L2 and L4: each loop execution's heads are in
/// the code of one frame (`kf`), before the run's last event.
pub proof fn theorem_kcontract_multi6_frames(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>,
    lp: Seq<(int, int)>, rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    fs: Seq<Frame>, kf: spec_fn(nat) -> int)
    requires
        xinit(d0),
        no_int(evs),
        frames_ok(evs, fs),
        evs.len() > 0,
        tree_ok(evs.drop_last()),
        !tree_ok(evs),
        lx_ok(evs, lx, lp),
        forall|i: int|
            0 <= i < lx.len() ==> #[trigger] fheads(fs, kf(i as nat), lx[i]) && lx[i][lx[i].len()
                - 1] < evs.len(),
        forall|i: nat, q: int|
            i < lx.len() && 0 <= q < us(i).len() ==> (#[trigger] us(i)[q]).0 < tcount(evs, lx[
                i as int][0]),
    ensures
        forall|rho: spec_fn(nat) -> bool| #[trigger] ccatch6(evs, lx, lp, rts, us, d0, rho),
{
    lemma_frames_a5(evs, fs);
    assert forall|i: int| 0 <= i < lx.len() implies #[trigger] cloop(evs, lx[i]) by {
        assert(fheads(fs, kf(i as nat), lx[i]));
        assert(cheads(evs, lx[i]));
        lemma_frames_cloop(evs, fs, kf(i as nat), lx[i]);
    }
    theorem_kcontract_multi6(evs, d0, lx, lp, rts, us);
}

} // verus!
