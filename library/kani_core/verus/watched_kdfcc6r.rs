// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Several loops and nested loops with exposure slots, as CBMC runs the check: the case
//! analysis.
//!
//! A base pass's case analysis (`lemma_cbmain6`, `lemma_cbloop6`) is theorem 28's on theorem
//! 26's positions: the check's state is related to its shadow (`xbx`), which is a position of
//! theorem 26's paths, and theorem 26's lemmas on positions (heads, latch checks, revivals) give
//! the goal: the end of the first iteration (kind 3), or the latch check or the first
//! initialization in the iteration before the first head whose conditions fail.

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_impl::{WatchedSlot, check_fn, slot_empty_fn, WATCHED_OK, WATCHED_UNKNOWN_TAG,
    WATCHED_EXPOSED_TAG};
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
use crate::watched_kloopsr::{CCtx, CGoal, cin, cend_of, lx_ok, cst, ccode, crs, ctop,
    lemma_crs_prefix};
use crate::watched_kframes::lemma_run_step;
use crate::watched_kloopsr::lemma_all_main_run;
use crate::watched_kloops6::*;
use crate::watched_kpath6::*;
use crate::watched_kinst6::*;
use crate::watched_kmulti6::*;
use crate::watched_kmulti6s::*;
use crate::watched_kmulti6r::*;
use crate::watched_kbook::*;
use crate::watched_kdfccm::{cbasek_ok, cink, cvx, lemma_cvx_ge, lemma_cvx_mono, lemma_cvx_nested,
    lemma_cvx_disj_iter, lemma_cvx_disj_exit};
use crate::watched_kdfccr::lemma_cbasek;
use crate::watched_kdfcc6m::*;
use crate::watched_kdfcc6b::*;

verus! {

// =============================================================================================
// The knowledge and the goals of a base pass
// =============================================================================================

/// The shadow's resets change no knowledge.
pub proof fn lemma_kn_run_rx(evs: Seq<TEv>, rho: spec_fn(nat) -> bool, p: nat, t: nat,
    kn: spec_fn(nat) -> bool)
    ensures
        kn_run(evs, crho_x(evs, rho), p, t, kn) == kn_run(evs, rho, p, t, kn),
    decreases t - p,
{
    if t > p {
        let u = (t - 1) as nat;
        lemma_kn_run_rx(evs, rho, p, u, kn);
        let ev = evs[u as int];
        if !(ev is Expose) {
            assert(crho_x(evs, rho)(u) == rho(u));
        }
    }
}

/// The goal of a part of a base pass: the end of its context (kind 3), or theorem 26's latch
/// check or first initialization.
pub open spec fn cgoal_okb(evs: Seq<TEv>, lx: Seq<Seq<nat>>, rts: spec_fn(nat) -> (u8, u8, u8, u8),
    us: spec_fn(nat) -> Seq<(nat, bool)>, trk: Seq<XDrv>, m: nat, c: CCtx6, cw: CCtx, p: nat,
    g: CGoal, kn: spec_fn(nat) -> bool) -> bool {
    ||| g.kind == 3u8 && g.pos == cend_of(evs, lx, cw) && c.id >= 0 && p <= g.pos <= m
    ||| (g.kind == 1u8 || g.kind == 2u8) && cgoal_ok(evs, lx, rts, us, trk, m, c, cw, p, g, kn)
}

/// A part of a base pass from `d` at `p` in context `c`, before loop execution `i`, with its
/// shadow `ds`, knowing `kn`, in the region up to `eb`, with goal `g`.
pub open spec fn cbinv6(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, tr0: Seq<XDrv>, m: nat, plan: spec_fn(nat) -> int,
    ch: spec_fn(nat) -> u8, trk: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8, c: CCtx6,
    i: nat, p: nat, d: XDrv, ds: XDrv, g: CGoal, kn: spec_fn(nat) -> bool, eb: nat) -> bool {
    let cw = cw_of(c, c.snap.s);
    let e = cend_of(evs, lx, cw);
    &&& cat6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, p, ds, kn)
    &&& xbx(d, ds)
    &&& cregion(evs, d0, lx, lp, rho, plan, ch, trk, m, p, eb)
    &&& p <= e <= eb
    &&& c.id >= 0 && c.id < i && c.id < lx.len() && 0 <= c.it && c.it + 1 < lx[c.id].len()
    &&& lx[c.id][c.it] <= p
    &&& forall|i2: int| i <= i2 < lx.len() && #[trigger] cin(lp, i2, cw) ==> p <= lx[i2][0]
    &&& cgoal_okb(evs, lx, rts, us, trk, m, c, cw, p, g, kn)
}

/// A part of a region is a region.
pub proof fn lemma_cregion_sub(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rho: spec_fn(nat) -> bool, plan: spec_fn(nat) -> int, ch: spec_fn(nat) -> u8, trk: Seq<XDrv>,
    m: nat, p: nat, sb: nat, p2: nat, sb2: nat)
    requires
        cregion(evs, d0, lx, lp, rho, plan, ch, trk, m, p, sb),
        p <= p2 <= sb2 <= sb,
    ensures
        cregion(evs, d0, lx, lp, rho, plan, ch, trk, m, p2, sb2),
{
}

/// The latch check of `W` and `T` reads no exposure bookkeeping of its snapshot.
pub proof fn lemma_klatch_wt_bx(e1: KState, e2: KState, x: KState, r: (u8, u8, u8, u8))
    requires
        kbx(e1, e2),
    ensures
        klatch_wt(x, e1, r.0, r.1, r.2, r.3) == klatch_wt(x, e2, r.0, r.1, r.2, r.3),
{
    hide(klatch_slot);
    hide(sbx);
    hide(khead_ok);
    hide(check_fn);
    assert(sbx(x.w, x.w) && sbx(x.t, x.t)) by {
        reveal(sbx);
    }
    lemma_sbx_checks(e1.w, e2.w, x.w, x.w, r.0 & 1 != 0, r.1 & 1 != 0, r.2 & 1 != 0, r.3 & 1 != 0, false);
    lemma_sbx_checks(e1.t, e2.t, x.t, x.t, r.0 & 2 != 0, r.1 & 2 != 0, r.2 & 2 != 0, r.3 & 2 != 0, false);
}

/// A goal reads the context's snapshot only through `W`'s and `T`'s permissions and the
/// `usable` clauses.
#[verifier::spinoff_prover]
pub proof fn lemma_cgoal_snap(evs: Seq<TEv>, lx: Seq<Seq<nat>>, rts: spec_fn(nat) -> (u8, u8, u8, u8),
    us: spec_fn(nat) -> Seq<(nat, bool)>, trk: Seq<XDrv>, m: nat, c1: CCtx6, c2: CCtx6, cw: CCtx,
    p: nat, g: CGoal, kn: spec_fn(nat) -> bool)
    requires
        cgoal_ok(evs, lx, rts, us, trk, m, c1, cw, p, g, kn),
        c2.id == c1.id && c2.it == c1.it,
        xbx(c1.snap, c2.snap),
    ensures
        cgoal_ok(evs, lx, rts, us, trk, m, c2, cw, p, g, kn),
{
    hide(kusable_ok);
    hide(klatch_wt);
    hide(xbx);
    if g.kind == 1u8 {
        let r = rts(c1.id as nat);
        let x = trk[g.pos as int].s;
        assert(kbx(c1.snap.s, c2.snap.s) && c1.snap.tags == c2.snap.tags) by {
            reveal(xbx);
        }
        lemma_kbx_refl(x);
        lemma_kusable_bx(c1.snap.s, c2.snap.s, x, x, c1.snap.tags, us(c1.id as nat));
        lemma_klatch_wt_bx(c1.snap.s, c2.snap.s, x, r);
        assert(c1.snap.s.w.chosen == c2.snap.s.w.chosen && c1.snap.s.t.chosen
            == c2.snap.s.t.chosen);
    }
}

/// Theorem 26's `lemma_cnext_keep` for a base pass: the goal at the head of the goal's
/// iteration, or out of the loop, is the same.
#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
pub proof fn lemma_cnext_keepb(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, tr0: Seq<XDrv>, m: nat, plan: spec_fn(nat) -> int,
    ch: spec_fn(nat) -> u8, trk: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8, c: CCtx6,
    cw: CCtx, i: nat, p: nat, d: XDrv, g: CGoal, kn: spec_fn(nat) -> bool, de: XDrv, h: int)
    requires
        cat6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, p, d, kn),
        cgoal_okb(evs, lx, rts, us, trk, m, c, cw, p, g, kn),
        cw.id == c.id && cw.it == c.it,
        i < lx.len(),
        cin(lp, i as int, cw),
        cheads(evs, lx[i as int]),
        0 <= h < lx[i as int].len(),
        p <= lx[i as int][0] <= lx[i as int][h] <= g.pos,
        h + 1 == lx[i as int].len() || g.pos < lx[i as int][h + 1],
        lx[i as int][lx[i as int].len() - 1] <= cend_of(evs, lx, cw),
        h + 1 == lx[i as int].len() ==> lx[i as int][h] == lx[i as int][lx[i as int].len() - 1],
    ensures
        cgoal_okb(evs, lx, rts, us, trk, m, c_next(lx, c, i, h, de), cw_next(lx, cw, i, h),
            lx[i as int][h], g, kn_head(kn_run(evs, rho, p, lx[i as int][0], kn), tcount(evs, lx[
            i as int][0]))),
{
    hide(cat6m);
    hide(cset6m);
    hide(kn_run);
    let ls = lx[i as int];
    let b = ls[0];
    let l = ls[h];
    let n = ls.len();
    let knb = kn_run(evs, rho, p, b, kn);
    let knh = kn_head(knb, tcount(evs, b));
    let c2 = c_next(lx, c, i, h, de);
    let cw2 = cw_next(lx, cw, i, h);
    let e = cend_of(evs, lx, cw);
    let kk = (evs.len() - 1) as nat;
    let v = cvP(evs, lx, lp, rho, plan, d0);
    let e1 = v.take(m as int + 1);
    let a = tree_run(v.take(p as int))->Ok_0;
    assert(cset6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk) && crel6(a,
        trk[p as int], d) && forall|x: nat| #[trigger] ckn(d, x) == kn(x)) by {
        reveal(cat6m);
    }
    assert(xtrace(ch, e1, trk, codes) && tree_ok(evs.drop_last()) && evs.len() > 0 && m <= kk
        && no_int(evs)) by {
        reveal(cset6m);
    }
    assert(evs.drop_last() =~= evs.take(kk as int));
    lemma_cset6m_at(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, p);
    lemma_cset6m_at(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, l);
    lemma_crel6_get(a, trk[p as int], d, 0);
    assert(cgoal_ok(evs, lx, rts, us, trk, m, c, cw, p, g, kn) || g.kind == 3u8);
    if h + 1 < n {
        assert(g.kind != 1u8 && g.kind != 3u8) by {
            if g.kind == 1u8 || g.kind == 3u8 {
                assert(g.pos == e);
                if h + 1 < n - 1 {
                    assert(ls[h + 1] < ls[n - 1]);
                }
            }
        }
        assert(cend_of(evs, lx, cw2) == ls[h + 1]);
    } else {
        assert(cw2 == cw && c2 == c);
    }
    if g.kind == 1u8 {
        let r = rts(c.id as nat);
        lemma_xhold_run6(ch, e1, trk, codes, p, l, 0);
        lemma_xhold_run6(ch, e1, trk, codes, p, l, 1);
        assert(cgoal_latch(trk, us, rts, c, g, p, kn));
        if c.snap.s.w.chosen {
            let h0 = trk[p as int].hold[0];
            assert(ckn(d, h0));
            lemma_kn_run_keep(evs, rho, p, b, kn, h0);
            lemma_tree_take_ok(evs, b as int, kk as int);
            lemma_count_grows(evs, p as int, b as int);
        }
        if c.snap.s.t.chosen {
            let h1 = trk[p as int].hold[1];
            assert(ckn(d, h1));
            lemma_kn_run_keep(evs, rho, p, b, kn, h1);
            lemma_tree_take_ok(evs, b as int, kk as int);
            lemma_count_grows(evs, p as int, b as int);
        }
        assert(cgoal_latch(trk, us, rts, c2, g, l, knh));
    }
    if g.kind == 2u8 {
        lemma_tree_take_ok(evs, l as int, kk as int);
        lemma_tree_take_ok(evs, b as int, kk as int);
        lemma_count_grows(evs, p as int, l as int);
        if knh(g.t) {
            lemma_kn_run_old(evs, rho, p, b, kn, g.t);
        }
        lemma_shape_run(evs, p as int, l as int);
        assert(same_shape(tree_run(evs.take(l as int))->Ok_0.nodes[g.t], tree_run(evs.take(
            p as int))->Ok_0.nodes[g.t]));
    }
}

/// A part of a base pass with a latch goal reaches it: it reports before the latch, or fails its
/// latch check there.
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
pub proof fn lemma_clatch6b(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, tr0: Seq<XDrv>, m: nat, plan: spec_fn(nat) -> int,
    ch: spec_fn(nat) -> u8, trk: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8, p: nat,
    e: nat, eb: nat, d: XDrv, ds: XDrv, kn: spec_fn(nat) -> bool, snap: XDrv,
    usi: Seq<(nat, bool)>, r: (u8, u8, u8, u8))
    requires
        cat6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, p, ds, kn),
        xbx(d, ds),
        cregion(evs, d0, lx, lp, rho, plan, ch, trk, m, p, eb),
        p <= e <= eb,
        !(klatch_wt(trk[e as int].s, snap.s, r.0, r.1, r.2, r.3) && kusable_ok(trk[e as int].s, snap.s,
            snap.tags, usi)),
        snap.s.w.chosen ==> kslot(trk[p as int].s, 0).chosen && kn(trk[p as int].hold[0]),
        snap.s.t.chosen ==> kslot(trk[p as int].s, 1).chosen && kn(trk[p as int].hold[1]),
    ensures
        crep_w(chk, evs, rho, p, e, d) || !klatch_u(cst_w(chk, evs, rho, p, e, d).s, snap.s,
            snap.tags, usi, r.0, r.1, r.2, r.3),
{
    hide(cat6m);
    hide(cst);
    hide(cst_w);
    hide(kn_run);
    hide(klatch);
    hide(klatch_wt);
    hide(kusable_ok);
    hide(klatch_u);
    hide(crel6);
    hide(cset6m);
    hide(xbx);
    hide(cregion);
    let rx = crho_x(evs, rho);
    lemma_cseg6b(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, p, e, eb, d, ds,
        kn);
    if !crep_w(chk, evs, rho, p, e, d) {
        let de = cst_w(chk, evs, rho, p, e, d);
        let dse = cst(chk, evs, rx, p, e, ds);
        let ke = kn_run(evs, rx, p, e, kn);
        let v = cvP(evs, lx, lp, rho, plan, d0);
        let e1 = v.take(m as int + 1);
        let a = tree_run(v.take(e as int))->Ok_0;
        assert(e <= m) by {
            reveal(cregion);
        }
        assert(cset6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk) && crel6(a,
            trk[e as int], dse) && forall|x: nat| #[trigger] ckn(dse, x) == ke(x)) by {
            reveal(cat6m);
        }
        lemma_cset6m_at(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, e);
        assert(xtrace(ch, e1, trk, codes)) by {
            reveal(cset6m);
        }
        lemma_xhold_run6(ch, e1, trk, codes, p, e, 0);
        lemma_xhold_run6(ch, e1, trk, codes, p, e, 1);
        if snap.s.w.chosen {
            lemma_kn_run_keep(evs, rx, p, e, kn, trk[p as int].hold[0]);
            assert(ckn(dse, trk[p as int].hold[0]));
        }
        if snap.s.t.chosen {
            lemma_kn_run_keep(evs, rx, p, e, kn, trk[p as int].hold[1]);
            assert(ckn(dse, trk[p as int].hold[1]));
        }
        assert(kbx(de.s, dse.s)) by {
            reveal(xbx);
        }
        lemma_kbx_refl(snap.s);
        lemma_kchecks_bx(snap.s, snap.s, de.s, dse.s, snap.tags, usi, r);
        if klatch_u(dse.s, snap.s, snap.tags, usi, r.0, r.1, r.2, r.3) {
            reveal(klatch_u);
            lemma_clatch6(a, trk[e as int], dse, snap.s, r.0, r.1, r.2, r.3);
            lemma_kusable_crel(a, trk[e as int], dse, snap.s, snap.tags, usi);
            assert(false);
        }
    }
}

/// A part of a base pass that reaches the first initialization, at `pos`, of a tag `t` it does
/// not know reports there or before (theorem 26's `lemma_crevive6m`, on the shadow).
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
pub proof fn lemma_crevive6b(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, tr0: Seq<XDrv>, m: nat, plan: spec_fn(nat) -> int,
    ch: spec_fn(nat) -> u8, trk: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8, p: nat,
    eb: nat, d: XDrv, ds: XDrv, kn: spec_fn(nat) -> bool, t: nat, pos: nat)
    requires
        cat6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, p, ds, kn),
        xbx(d, ds),
        cregion(evs, d0, lx, lp, rho, plan, ch, trk, m, p, eb),
        p <= pos < eb,
        pos < m,
        t < tcount(evs, p),
        !kn(t),
        !tree_run(evs.take(p as int))->Ok_0.nodes[t].cell,
        cinit_at(evs, t, pos as int),
    ensures
        crep_w(chk, evs, rho, p, pos + 1, d),
{
    hide(cat6m);
    hide(cst);
    hide(cst_w);
    hide(ccode_w);
    hide(kn_run);
    hide(crel6);
    hide(cset6m);
    hide(cnext_st);
    hide(cnext_w);
    hide(xbx);
    hide(cregion);
    let rx = crho_x(evs, rho);
    lemma_cregion_sub(evs, d0, lx, lp, rho, plan, ch, trk, m, p, eb, p, pos);
    lemma_cseg6b(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, p, pos, pos, d,
        ds, kn);
    if crep_w(chk, evs, rho, p, pos, d) {
        let q = choose|q: nat| p <= q < pos && #[trigger] ccode_w(chk, evs, rho, p, q, d)
            != WATCHED_OK;
        assert(p <= q < pos + 1);
    } else {
        let dq = cst_w(chk, evs, rho, p, pos, d);
        let dsq = cst(chk, evs, rx, p, pos, ds);
        let kq = kn_run(evs, rx, p, pos, kn);
        let v = cvP(evs, lx, lp, rho, plan, d0);
        let a = tree_run(v.take(pos as int))->Ok_0;
        let ar = tree_run(evs.take(pos as int))->Ok_0;
        assert(cset6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk) && crel6(a,
            trk[pos as int], dsq) && forall|x: nat| #[trigger] ckn(dsq, x) == kq(x)) by {
            reveal(cat6m);
        }
        lemma_cset6m_at(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, pos);
        assert(no_int(evs) && tree_ok(evs.drop_last()) && evs.len() > 0 && m <= evs.len() - 1) by {
            reveal(cset6m);
        }
        lemma_crel6_get(a, trk[pos as int], dsq, 0);
        lemma_tree_take_ok(evs, pos as int, (pos + 1) as int);
        if kq(t) {
            lemma_kn_run_old(evs, rx, p, pos, kn, t);
        }
        assert(!ckn(dsq, t));
        lemma_run_step(evs, pos as int);
        lemma_all_main_run(evs, pos as int);
        lemma_shape_run(evs, p as int, pos as int);
        assert(same_shape(ar.nodes[t], tree_run(evs.take(p as int))->Ok_0.nodes[t]));
        let ev = evs[pos as int];
        assert(no_int_ev(ev));
        lemma_first_init(ar, ev, t);
        let q: nat = match ev {
            TEv::Access(TPtr::Tag(q), _) => q,
            TEv::Dealloc(TPtr::Tag(q)) => q,
            TEv::Retag(TPtr::Tag(q), _) => q,
            _ => 0,
        };
        assert(q < ar.count && ar.nodes[q].ancestors.contains(t));
        assert(nsim(a.nodes[q], ar.nodes[q]));
        assert(q < dsq.tags.len() && dsq.tags[q as int] == WATCHED_UNKNOWN_TAG) by {
            reveal(crel6);
            if ckn(dsq, q) {
                assert(a.nodes[q].ancestors.contains(t));
                assert(ckn(dsq, t));
            }
        }
        // The check's step there reports, as the shadow's does.
        assert(!ckp(ckeepP(evs, lx, lp, rho, plan, d0), pos) && ({
            let e1 = cvP(evs, lx, lp, rho, plan, d0).take(m as int + 1);
            e1[pos as int] is Retag && xadds(trk[pos as int], e1[pos as int]->Retag_0,
                e1[pos as int]->Retag_1) ==> !(2 <= ch(trk[pos as int].tags.len() as nat) < 6)
        })) by {
            reveal(cregion);
        }
        lemma_cev6b(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, pos, dq, dsq,
            kq);
        let rs = cnext_st(chk, dsq, ev, rx(pos));
        assert(!(ev is Expose));
        lemma_cstep_unknown(chk, dsq, ev, rx(pos), rs.0, rs.1, q);
        lemma_cst_w_step(chk, evs, rho, p, pos, d);
        assert(ccode_w(chk, evs, rho, p, pos, d) != WATCHED_OK);
        assert(crep_w(chk, evs, rho, p, pos + 1, d));
    }
}

// =============================================================================================
// The recursion of a base pass
// =============================================================================================

/// A goal reads its walk context only where it ends.
pub proof fn lemma_cgoal_okb_cw(evs: Seq<TEv>, lx: Seq<Seq<nat>>, rts: spec_fn(nat) -> (u8, u8,
    u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>, trk: Seq<XDrv>, m: nat, c: CCtx6, cw1: CCtx,
    cw2: CCtx, p: nat, g: CGoal, kn: spec_fn(nat) -> bool)
    requires
        cgoal_okb(evs, lx, rts, us, trk, m, c, cw1, p, g, kn),
        cw1.id == cw2.id && cw1.it == cw2.it,
    ensures
        cgoal_okb(evs, lx, rts, us, trk, m, c, cw2, p, g, kn),
{
}

/// A part of a base pass in the invariant reaches its goal: it reports, or, with the goal of the
/// end of its first iteration, runs there without a report and passes its latch check.
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
pub proof fn lemma_cbmain6(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, tr0: Seq<XDrv>, m: nat, plan: spec_fn(nat) -> int,
    ch: spec_fn(nat) -> u8, trk: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8, c: CCtx6,
    i: nat, p: nat, d: XDrv, ds: XDrv, g: CGoal, kn: spec_fn(nat) -> bool, eb: nat) -> (bplan: spec_fn(nat) -> int)
    requires
        cbinv6(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, c, i, p, d, ds, g, kn, eb),
    ensures
        cfrom6d(evs, trk, lx, lp, rts, us, rho, chk, plan, bplan, c, i, p, d, true, true) || (g.kind
            == 3u8 && cfrom6d(evs, trk, lx, lp, rts, us, rho, chk, plan, bplan, c, i, p, d, true,
            false)),
    decreases lx.len() - i, 2nat,
{
    hide(cat6m);
    hide(cset6m);
    hide(cst_w);
    hide(ccode_w);
    hide(klatch_u);
    hide(cregion);
    hide(xbx);
    hide(cgoal_ok);
    let cw = cw_of(c, c.snap.s);
    let e = cend_of(evs, lx, cw);
    assert(cend_of(evs, lx, cw_of(c, d.s)) == e);
    if i >= lx.len() {
        assert(cgoal_okb(evs, lx, rts, us, trk, m, c, cw, p, g, kn) && cat6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, p, ds, kn)
            && xbx(d, ds) && cregion(evs, d0, lx, lp, rho, plan, ch, trk, m, p, eb) && p <= e <= eb
            && c.id >= 0) by {
            reveal(cbinv6);
        }
        if g.kind == 1u8 {
            assert(g.pos == e && cgoal_latch(trk, us, rts, c, g, p, kn)) by {
                reveal(cgoal_ok);
            }
            let r = rts(c.id as nat);
            lemma_clatch6b(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, p, e, eb, d, ds, kn, c.snap, us(c.id as nat), r);
        } else if g.kind == 2u8 {
            assert(g.pos < e && g.pos < m && g.t < tcount(evs, p) && !kn(g.t) && !tree_run(evs.take(
                p as int))->Ok_0.nodes[g.t].cell && cinit_at(evs, g.t, g.pos as int) && p <= g.pos)
                by {
                reveal(cgoal_ok);
            }
            lemma_crevive6b(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, p, eb, d, ds, kn, g.t, g.pos);
            let q = choose|q: nat| p <= q < g.pos + 1 && #[trigger] ccode_w(chk, evs, rho, p, q, d)
                != WATCHED_OK;
            assert(p <= q < e);
        }
        |x: nat| 0int
    } else if !cin(lp, i as int, cw) {
        assert(!cin(lp, i as int, cw_of(c, d.s)));
        assert(cbinv6(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, c, (i + 1) as nat, p, d, ds, g, kn, eb)) by {
            reveal(cbinv6);
        }
        lemma_cbmain6(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, c, (i + 1) as nat, p, d, ds, g, kn, eb)
    } else {
        assert(cin(lp, i as int, cw_of(c, d.s)));
        lemma_cbloop6(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, c, i, p, d, ds, g, kn, eb)
    }
}

/// A part of a base pass in the invariant, at a loop execution of its context, reaches its goal.
#[verifier::spinoff_prover]
#[verifier::rlimit(300)]
pub proof fn lemma_cbloop6(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, tr0: Seq<XDrv>, m: nat, plan: spec_fn(nat) -> int,
    ch: spec_fn(nat) -> u8, trk: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8, c: CCtx6,
    i: nat, p: nat, d: XDrv, ds: XDrv, g: CGoal, kn: spec_fn(nat) -> bool, eb: nat) -> (bplan: spec_fn(nat) -> int)
    requires
        cbinv6(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, c, i, p, d, ds, g, kn, eb),
        i < lx.len(),
        cin(lp, i as int, cw_of(c, c.snap.s)),
    ensures
        cfrom6d(evs, trk, lx, lp, rts, us, rho, chk, plan, bplan, c, i, p, d, true, true) || (g.kind
            == 3u8 && cfrom6d(evs, trk, lx, lp, rts, us, rho, chk, plan, bplan, c, i, p, d, true,
            false)),
    decreases lx.len() - i, 1nat,
{
    hide(cat6m);
    hide(cset6m);
    hide(cst);
    hide(cst_w);
    hide(ccode_w);
    hide(klatch_u);
    hide(cregion);
    hide(xbx);
    hide(cgoal_ok);
    hide(cgoal_okb);
    hide(cbinv6);
    hide(kn_run);
    hide(cgood_k);
    hide(cgoal_bad);
    hide(clatch_k);
    hide(chead_x6);
    hide(khead_result);
    hide(kusable_ok);
    hide(cbasek_ok);
    hide(cfrom6d);
    let cw = cw_of(c, c.snap.s);
    let ls = lx[i as int];
    let b = ls[0];
    let n = ls.len();
    let e = cend_of(evs, lx, cw);
    let rx = crho_x(evs, rho);
    assert(cat6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, p, ds, kn) && xbx(d, ds) && cregion(evs, d0, lx, lp, rho, plan, ch, trk, m,
        p, eb) && p <= e <= eb && c.id >= 0 && c.id < i && p <= b && cgoal_okb(evs, lx, rts, us,
        trk, m, c, cw, p, g, kn)) by {
        reveal(cbinv6);
    }
    assert(cset6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk)) by {
        reveal(cat6m);
    }
    assert(lx_ok(evs, lx, lp) && (forall|i: nat, q: int|
        i < lx.len() && 0 <= q < us(i).len() ==> (#[trigger] us(i)[q]).0 < tcount(evs, lx[
            i as int][0]))) by {
        reveal(cset6m);
    }
    assert(cheads(evs, ls));
    assert(ls[n - 1] <= e) by {
        assert(lp[i as int].0 >= 0);
    }
    assert(b <= ls[n - 1]) by {
        if n > 1 {
            assert(ls[0] < ls[n - 1]);
        }
    }
    assert(p <= g.pos <= m && (g.kind == 1u8 || g.kind == 3u8 ==> g.pos == e) && (g.kind
        == 2u8 ==> g.pos < e) && (g.kind == 1u8 || g.kind == 2u8 || g.kind == 3u8)) by {
        reveal(cgoal_okb);
        reveal(cgoal_ok);
    }
    if g.pos < b {
        assert(g.kind == 2u8);
        assert(g.pos < m && g.t < tcount(evs, p) && !kn(g.t) && !tree_run(evs.take(
            p as int))->Ok_0.nodes[g.t].cell && cinit_at(evs, g.t, g.pos as int)) by {
            reveal(cgoal_okb);
            reveal(cgoal_ok);
        }
        lemma_crevive6b(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, p, eb, d, ds, kn, g.t, g.pos);
        let q = choose|q: nat| p <= q < g.pos + 1 && #[trigger] ccode_w(chk, evs, rho, p, q, d)
            != WATCHED_OK;
        assert(crep_w(chk, evs, rho, p, b, d));
        let bp = |x: nat| 0int;
        assert(cfrom6d(evs, trk, lx, lp, rts, us, rho, chk, plan, bp, c, i, p, d, true, true)) by {
            reveal(cfrom6d);
        }
        return bp;
    }
    lemma_cseg6b(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, p, b, eb, d, ds, kn);
    if crep_w(chk, evs, rho, p, b, d) {
        let bp = |x: nat| 0int;
        assert(cfrom6d(evs, trk, lx, lp, rts, us, rho, chk, plan, bp, c, i, p, d, true, true)) by {
            reveal(cfrom6d);
        }
        return bp;
    }
    let de = cst_w(chk, evs, rho, p, b, d);
    let des = cst(chk, evs, rx, p, b, ds);
    let knb = kn_run(evs, rho, p, b, kn);
    lemma_kn_run_rx(evs, rho, p, b, kn);
    assert(cat6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, b, des, knb) && xbx(de, des));
    let r = rts(i);
    let usi = us(i);
    let ht = cfind(ls, g.pos, 0);
    lemma_cfind_props(ls, g.pos, 0);
    let fo = cfirst_bad(tr0, ls, knb, b, r, usi, 1, ht);
    lemma_cfirst_bad_props(tr0, ls, knb, b, r, usi, 1, ht);
    let pk = cpick(evs, tr0, lx, rts, us, i, knb, g);
    let h = pk.0;
    let g2 = pk.1;
    assert(h == 0 || cgood_k(tr0, ls, knb, b, r, usi, h)) by {
        match fo {
            None => {
                assert(h == ht);
            },
            Some(f) => {
                assert(h == f - 1);
            },
        }
    }
    assert(0 <= h <= ht < n);
    let l = ls[h];
    assert(b <= l) by {
        if h > 0 {
            assert(ls[0] < ls[h]);
        }
    }
    assert(l <= g.pos) by {
        if h < ht {
            assert(ls[h] < ls[ht]);
        }
    }
    lemma_cregion_sub(evs, d0, lx, lp, rho, plan, ch, trk, m, p, eb, b, l);
    // The head.
    lemma_chead6s(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, i, knb, des, h);
    let hs = chead_x6(trk, lx, rts, i, h, des);
    lemma_chead_bx(trk, lx, rts, i, h, de, des, usi);
    let hh = chead_x6(trk, lx, rts, i, h, de);
    let knh = kn_head(knb, tcount(evs, b));
    let c2 = c_next(lx, c, i, h, de);
    let cw2 = cw_next(lx, cw, i, h);
    // The goal after it.
    match fo {
        None => {
            assert(h == ht && g2 == g);
            assert(h + 1 == n ==> ls[h] == ls[n - 1]);
            lemma_cnext_keepb(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, c, cw, i, p, ds, g, kn, de, h);
        },
        Some(f) => {
            assert(h == f - 1);
            assert(ls[f] <= g.pos) by {
                if f < ht {
                    assert(ls[f] < ls[ht]);
                }
            }
            assert(ls[f] <= m);
            let cs = c_next(lx, c, i, f - 1, des);
            if !clatch_k(tr0, ls, knb, b, r, usi, f) {
                assert(g2 == CGoal { kind: 1u8, pos: ls[f], t: 0 }) by {
                    reveal(cgoal_bad);
                }
                lemma_cnext_latch(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, c, cw, i, p, kn, des, f);
            } else {
                assert(!cgood_k(tr0, ls, knb, b, r, usi, f));
                lemma_cnext_revive(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, c, cw, i, p, kn, des, f);
                assert(g2 == cgoal_bad(evs, tr0, ls, knb, b, r, usi, f));
            }
            assert(cgoal_ok(evs, lx, rts, us, trk, m, cs, cw2, l, g2, knh));
            assert(xbx(cs.snap, c2.snap)) by {
                lemma_xbx_sym_trans(de, des, des);
                if h + 1 < n {
                } else {
                    assert(cs == c && c2 == c);
                    reveal(xbx);
                }
            }
            lemma_cgoal_snap(evs, lx, rts, us, trk, m, cs, c2, cw2, l, g2, knh);
            assert(g2.kind == 1u8 || g2.kind == 2u8) by {
                reveal(cgoal_bad);
            }
            assert(cgoal_okb(evs, lx, rts, us, trk, m, c2, cw2, l, g2, knh)) by {
                reveal(cgoal_okb);
            }
        },
    }
    assert(cgoal_okb(evs, lx, rts, us, trk, m, c2, cw2, l, g2, knh));
    lemma_cgoal_okb_cw(evs, lx, rts, us, trk, m, c2, cw2, cw_of(c2, c2.snap.s), l, g2, knh);
    // The invariant at the continuation.
    let e2 = cend_of(evs, lx, cw2);
    assert(l <= e2 <= eb) by {
        if h + 1 < n {
            assert(ls[h] < ls[h + 1]);
            if h + 1 < n - 1 {
                assert(ls[h + 1] < ls[n - 1]);
            }
        }
    }
    lemma_cregion_sub(evs, d0, lx, lp, rho, plan, ch, trk, m, p, eb, l, eb);
    assert forall|i2: int| i + 1 <= i2 < lx.len() && #[trigger] cin(lp, i2, cw_of(c2, c2.snap.s))
        implies l <= lx[i2][0] by {
        if h + 1 < n {
            assert(lp[i2].0 == i as int && lp[i2].1 == h);
        } else {
            assert(cin(lp, i2, cw));
            assert(lp[i as int] == lp[i2]);
        }
    }
    assert(cbinv6(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, c2, (i + 1) as nat, l, hh, hs, g2, knh, eb)) by {
        reveal(cbinv6);
        if h + 1 < n {
            assert(c2 == CCtx6 { id: i as int, it: h, snap: de });
        } else {
            assert(c2 == c);
        }
    }
    let sub = lemma_cbmain6(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, c2, (i + 1) as nat, l, hh, hs, g2, knh, eb);
    // The base pass, for a later head.
    let cb = CCtx6 { id: i as int, it: 0, snap: de };
    let pb: spec_fn(nat) -> int = if h >= 1 {
        assert(ls[1] <= l) by {
            if 1 < h {
                assert(ls[1] < ls[h]);
            }
        }
        assert(ckhc(des)) by {
            reveal(cat6m);
        }
        lemma_cbasek(des, usi, r);
        lemma_cregion_sub(evs, d0, lx, lp, rho, plan, ch, trk, m, p, eb, b, eb);
        let g3 = CGoal { kind: 3u8, pos: ls[1], t: 0 };
        assert forall|i2: int| i + 1 <= i2 < lx.len() && #[trigger] cin(lp, i2, cw_of(cb,
            cb.snap.s)) implies b <= lx[i2][0] by {
            assert(lp[i2].0 == i as int && lp[i2].1 == 0);
        }
        assert(cgoal_okb(evs, lx, rts, us, trk, m, cb, cw_of(cb, cb.snap.s), b, g3, knb)) by {
            reveal(cgoal_okb);
        }
        assert(cbinv6(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, cb, (i + 1) as nat, b, de, des, g3, knb, eb)) by {
            reveal(cbinv6);
        }
        lemma_cbmain6(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, cb, (i + 1) as nat, b, de, des, g3, knb, eb)
    } else {
        |x: nat| 0int
    };
    let bplan = |x: nat|
        if x == i {
            h
        } else if h >= 1 && cvx(lp, x, cb, (i + 1) as nat) {
            pb(x)
        } else {
            sub(x)
        };
    // The plan agrees with each part's plan where that part's path goes.
    if h >= 1 {
        assert forall|x: nat| #[trigger] cvx(lp, x, cb, (i + 1) as nat) implies bplan(x) == pb(x)
            by {
            lemma_cvx_ge(lp, x, cb, (i + 1) as nat);
        }
        lemma_cfrom6d_bplan(evs, trk, lx, lp, rts, us, rho, chk, plan, bplan, pb, cb, (i
            + 1) as nat, b, de, true, true);
        lemma_cfrom6d_bplan(evs, trk, lx, lp, rts, us, rho, chk, plan, bplan, pb, cb, (i
            + 1) as nat, b, de, true, false);
    }
    assert forall|x: nat| #[trigger] cvx(lp, x, c2, (i + 1) as nat) implies bplan(x) == sub(x) by {
        lemma_cvx_ge(lp, x, c2, (i + 1) as nat);
        if h >= 1 && cvx(lp, x, cb, (i + 1) as nat) {
            if h + 1 < n {
                lemma_cvx_disj_iter(lp, x, i, 0, h, de, de);
            } else {
                lemma_cvx_disj_exit(lp, x, i, 0, de, c);
            }
        }
    }
    lemma_cfrom6d_bplan(evs, trk, lx, lp, rts, us, rho, chk, plan, bplan, sub, c2, (i + 1) as nat,
        l, hh, true, true);
    lemma_cfrom6d_bplan(evs, trk, lx, lp, rts, us, rho, chk, plan, bplan, sub, c2, (i + 1) as nat,
        l, hh, true, false);
    assert(bplan(i) == h);
    assert(g2.kind == 3u8 ==> fo is None) by {
        reveal(cgoal_bad);
    }
    assert(g.kind == 3u8 && fo is None ==> h + 1 == n);
    assert(cink(lp, i as int, c));
    assert(cfrom6d(evs, trk, lx, lp, rts, us, rho, chk, plan, bplan, c, i, p, d, true, true) || (
    g.kind == 3u8 && cfrom6d(evs, trk, lx, lp, rts, us, rho, chk, plan, bplan, c, i, p, d, true,
        false))) by {
        reveal(cfrom6d);
    }
    bplan
}

} // verus!
