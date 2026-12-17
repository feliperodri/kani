// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Several loops and nested loops with exposure slots, as CBMC runs the check: the main
//! recursion, and theorem 29.
//!
//! The recursion is theorem 26's (`lemma_cmain6m`, `lemma_cloop6m`), with the plan, the virtual
//! run and the instance as theorem 26 fixes them. At a loop execution whose head the plan picks
//! after the first, the base pass runs first (`lemma_cbase6d`): it starts from the snapshot as
//! its own shadow and reports or passes its latch check (`lemma_cbmain6`); then the step pass
//! follows from the head, as theorem 26's path does.

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_impl::{WatchedSlot, check_fn, slot_empty_fn, WATCHED_OK, WATCHED_UNKNOWN_TAG};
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
use crate::watched_kframes::*;
use crate::watched_kloops6::*;
use crate::watched_kpath6::*;
use crate::watched_kinst6::*;
use crate::watched_kmulti6::*;
use crate::watched_kmulti6s::*;
use crate::watched_kmulti6r::*;
use crate::watched_kmulti6t::*;
use crate::watched_kbook::*;
use crate::watched_kdfccm::{cbasek_ok, cink, cvx, lemma_cvx_ge, lemma_cvx_mono, lemma_cvx_nested,
    lemma_cvx_disj_iter, lemma_cvx_disj_exit};
use crate::watched_kdfccr::lemma_cbasek;
use crate::watched_kdfcc6m::*;
use crate::watched_kdfcc6b::*;
use crate::watched_kdfcc6r::*;

verus! {

// =============================================================================================
// The base pass of a loop execution on the path
// =============================================================================================

/// The base pass of loop execution `i`, which the path enters at `b` with the state `de` and whose
/// head the plan picks after the first: its identity head passes, and it reports or passes its
/// latch check.
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
pub proof fn lemma_cbase6d(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, tr0: Seq<XDrv>, m: nat, plan: spec_fn(nat) -> int,
    ch: spec_fn(nat) -> u8, trk: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8, c: CCtx6,
    cw: CCtx, i: nat, p: nat, kn: spec_fn(nat) -> bool, de: XDrv, h: int) -> (pb: spec_fn(nat)
        -> int)
    requires
        cset6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk),
        i < lx.len(),
        cin(lp, i as int, cw),
        p <= lx[i as int][0],
        cat6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, lx[i as int][0], de,
            kn_run(evs, rho, p, lx[i as int][0], kn)),
        1 <= h < lx[i as int].len(),
        plan(i) == h,
        lx[i as int][h] <= m,
        forall|t: nat|
            p <= t < evs.len() ==> #[trigger] ckp(ckeepP(evs, lx, lp, rho, plan, d0), t) == ckw(evs,
                lx, lp, rho, plan, cw, i, p, kn, t),
    ensures
        ({
            let cb = CCtx6 { id: i as int, it: 0, snap: de };
            let b = lx[i as int][0];
            &&& cbasek_ok(de, us(i), rts(i))
            &&& cfrom6d(evs, trk, lx, lp, rts, us, rho, chk, plan, pb, cb, (i + 1) as nat, b, de,
                true, true) || cfrom6d(evs, trk, lx, lp, rts, us, rho, chk, plan, pb, cb, (i
                + 1) as nat, b, de, true, false)
        }),
{
    hide(cset6m);
    hide(cat6m);
    hide(cbinv6);
    hide(cgoal_okb);
    hide(cfrom6d);
    hide(cbasek_ok);
    hide(kn_run);
    let ls = lx[i as int];
    let b = ls[0];
    let n = ls.len();
    let knb = kn_run(evs, rho, p, b, kn);
    let l = ls[h];
    assert(lx_ok(evs, lx, lp)) by {
        reveal(cset6m);
    }
    assert(cheads(evs, ls));
    assert(ls[0] < ls[1] && ls[1] <= ls[h]) by {
        if 1 < h {
            assert(ls[1] < ls[h]);
        }
    }
    lemma_cregion6(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, cw, i, p, kn,
        h);
    assert(cregion(evs, d0, lx, lp, rho, plan, ch, trk, m, b, l));
    assert(ckhc(de)) by {
        reveal(cat6m);
    }
    lemma_cbasek(de, us(i), rts(i));
    let cb = CCtx6 { id: i as int, it: 0, snap: de };
    let g3 = CGoal { kind: 3u8, pos: ls[1], t: 0 };
    assert(xbx(de, de)) by {
        lemma_kbx_refl(de.s);
    }
    assert forall|i2: int| i + 1 <= i2 < lx.len() && #[trigger] cin(lp, i2, cw_of(cb, cb.snap.s))
        implies b <= lx[i2][0] by {
        assert(lp[i2].0 == i as int && lp[i2].1 == 0);
    }
    assert(cgoal_okb(evs, lx, rts, us, trk, m, cb, cw_of(cb, cb.snap.s), b, g3, knb)) by {
        reveal(cgoal_okb);
    }
    assert(cbinv6(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, cb, (i
        + 1) as nat, b, de, de, g3, knb, l)) by {
        reveal(cbinv6);
    }
    lemma_cbmain6(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, cb, (i
        + 1) as nat, b, de, de, g3, knb, l)
}

// =============================================================================================
// The recursion
// =============================================================================================

/// A path in theorem 26's invariant reports as CBMC runs the check: theorem 26's `lemma_cmain6m`,
/// with the base passes.
#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
pub proof fn lemma_cmain6d(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, tr0: Seq<XDrv>, m: nat, plan: spec_fn(nat) -> int,
    ch: spec_fn(nat) -> u8, trk: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8, c: CCtx6,
    cw: CCtx, i: nat, p: nat, d: XDrv, g: CGoal, kn: spec_fn(nat) -> bool) -> (bplan: spec_fn(nat)
        -> int)
    requires
        cinv6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, c, cw, i, p, d, g,
            kn),
    ensures
        cfrom6d(evs, trk, lx, lp, rts, us, rho, chk, plan, bplan, c, i, p, d, false, true),
    decreases lx.len() - i, 2nat,
{
    hide(cat6m);
    hide(cset6m);
    hide(cgoal_ok);
    hide(cst);
    hide(ccode);
    hide(cfeas);
    hide(crep6);
    hide(klatch_u);
    hide(cview);
    hide(cplan);
    hide(ckw);
    let e = cend_of(evs, lx, cw);
    assert(cend_of(evs, lx, cw_of(c, d.s)) == e);
    if i >= lx.len() {
        assert(p <= e <= evs.len());
        lemma_cview_end(evs, d0, lx, lp, rho, plan, cw, i, p, kn);
        assert((g.kind != 1u8 ==> g.pos < e) && (g.kind == 1u8 ==> g.pos == e && c.id >= 0)) by {
            reveal(cgoal_ok);
        }
        lemma_cgoal_end6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, c, cw, i,
            p, d, g, kn, e);
        |x: nat| 0int
    } else if !cin(lp, i as int, cw) {
        assert(!cin(lp, i as int, cw_of(c, d.s)));
        assert forall|x: nat| x >= i + 1 implies #[trigger] plan(x) == cplan(evs, tr0, lx, lp, rts, us,
            rho, cw, (i + 1) as nat, p, kn, g)(x) by {
            reveal(cplan);
            assert(plan(x) == cplan(evs, tr0, lx, lp, rts, us, rho, cw, i, p, kn, g)(x));
        }
        assert forall|t: nat| p <= t < evs.len() implies #[trigger] ckp(ckeepP(evs, lx, lp, rho, plan,
            d0), t) == ckw(evs, lx, lp, rho, plan, cw, (i + 1) as nat, p, kn, t) by {
            reveal(ckw);
            assert(ckp(ckeepP(evs, lx, lp, rho, plan, d0), t) == ckw(evs, lx, lp, rho, plan, cw, i, p,
                kn, t));
        }
        assert(cinv6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, c, cw, (i
            + 1) as nat, p, d, g, kn));
        lemma_cmain6d(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, c, cw, (i
            + 1) as nat, p, d, g, kn)
    } else {
        assert(cin(lp, i as int, cw_of(c, d.s)));
        lemma_cloop6d(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, c, cw, i, p,
            d, g, kn)
    }
}

/// A path in theorem 26's invariant at loop execution `i` in its context reports as CBMC runs the
/// check: for a head after the first, the base pass runs first and reports or passes.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
pub proof fn lemma_cloop6d(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, tr0: Seq<XDrv>, m: nat, plan: spec_fn(nat) -> int,
    ch: spec_fn(nat) -> u8, trk: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8, c: CCtx6,
    cw: CCtx, i: nat, p: nat, d: XDrv, g: CGoal, kn: spec_fn(nat) -> bool) -> (bplan: spec_fn(nat)
        -> int)
    requires
        cinv6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, c, cw, i, p, d, g,
            kn),
        i < lx.len(),
        cin(lp, i as int, cw),
        cin(lp, i as int, cw_of(c, d.s)),
    ensures
        cfrom6d(evs, trk, lx, lp, rts, us, rho, chk, plan, bplan, c, i, p, d, false, true),
    decreases lx.len() - i, 1nat,
{
    hide(cat6m);
    hide(cset6m);
    hide(cgoal_ok);
    hide(cst);
    hide(ccode);
    hide(cfeas);
    hide(crep6);
    hide(klatch_u);
    hide(cview);
    hide(cplan);
    hide(ckw);
    hide(cinv6m);
    hide(kn_run);
    hide(cgood_k);
    hide(cgoal_bad);
    hide(chead_x6);
    hide(khead_result);
    hide(kusable_ok);
    hide(cfrom6d);
    hide(cbasek_ok);
    let ls = lx[i as int];
    let b = ls[0];
    let n = ls.len();
    let e = cend_of(evs, lx, cw);
    assert(cset6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk) && p <= b && p
        <= g.pos && g.pos <= m && (g.kind == 1u8 ==> g.pos == e) && cw.id == c.id && cw.it == c.it
        && forall|t: nat| p <= t < evs.len() ==> #[trigger] ckp(ckeepP(evs, lx, lp, rho, plan, d0), t)
        == ckw(evs, lx, lp, rho, plan, cw, i, p, kn, t)) by {
        reveal(cinv6m);
        reveal(cat6m);
        reveal(cgoal_ok);
    }
    assert(cend_of(evs, lx, cw_of(c, d.s)) == e);
    assert(lx_ok(evs, lx, lp)) by {
        reveal(cset6m);
    }
    assert(cheads(evs, ls));
    assert(ls[n - 1] <= e) by {
        if cw.id >= 0 {
            assert(lp[i as int].0 >= 0);
        }
    }
    assert(b <= ls[n - 1]) by {
        if n > 1 {
            assert(ls[0] < ls[n - 1]);
        }
    }
    lemma_cview_loop(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, cw, i, p, kn);
    if g.pos < b {
        assert(g.kind != 1u8);
        lemma_cgoal_end6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, c, cw, i,
            p, d, g, kn, b);
        let bp = |x: nat| 0int;
        assert(cfrom6d(evs, trk, lx, lp, rts, us, rho, chk, plan, bp, c, i, p, d, false, true)) by {
            reveal(cfrom6d);
        }
        return bp;
    }
    let a = tree_run(cvP(evs, lx, lp, rho, plan, d0).take(p as int))->Ok_0;
    assert(cat6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, p, d, kn)) by {
        reveal(cinv6m);
    }
    assert(crel6(a, trk[p as int], d) && forall|x: nat| #[trigger] ckn(d, x) == kn(x)) by {
        reveal(cat6m);
    }
    lemma_cset6m_at(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, p);
    lemma_crel6_get(a, trk[p as int], d, 0);
    assert forall|y: nat| #[trigger] kn(y) implies y < tcount(evs, p) by {
        assert(ckn(d, y));
    }
    lemma_cnope(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, p, b, kn);
    lemma_cseg6m_or(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, p, b, b, d, kn);
    if crep6(chk, evs, rho, p, b, d) {
        let bp = |x: nat| 0int;
        assert(cfrom6d(evs, trk, lx, lp, rts, us, rho, chk, plan, bp, c, i, p, d, false, true)) by {
            reveal(cfrom6d);
        }
        return bp;
    }
    lemma_cseg6m_run(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, p, b, b, d,
        kn);
    let de = cst(chk, evs, rho, p, b, d);
    let knb = kn_run(evs, rho, p, b, kn);
    let knh = kn_head(knb, tcount(evs, b));
    let r = rts(i);
    // The plan's head.
    assert(cinv6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, c, cw, i, p, d,
        g, kn));
    lemma_cinv6m_walk(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, c, cw, i, p,
        d, g, kn);
    let pk = cpick(evs, tr0, lx, rts, us, i, knb, g);
    let h = pk.0;
    let g2 = pk.1;
    let ht = cfind(ls, g.pos, 0);
    lemma_cfind_props(ls, g.pos, 0);
    let fo = cfirst_bad(tr0, ls, knb, b, r, us(i), 1, ht);
    lemma_cfirst_bad_props(tr0, ls, knb, b, r, us(i), 1, ht);
    assert(h == 0 || cgood_k(tr0, ls, knb, b, r, us(i), h)) by {
        match fo {
            None => {
                assert(h == ht);
            },
            Some(f) => {
                assert(h == f - 1);
            },
        }
    }
    assert(plan(i) == h && 0 <= h < n && b <= ls[h] <= g.pos);
    lemma_chead6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, cw, i, p, kn, de,
        h);
    let hh = chead_x6(trk, lx, rts, i, h, de);
    lemma_cinv6m_next(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, c, cw, i, p,
        d, g, kn, de, hh);
    let c2 = c_next(lx, c, i, h, de);
    let cw2 = cw_next(lx, cw, i, h);
    let sub = lemma_cmain6d(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, c2,
        cw2, (i + 1) as nat, ls[h], hh, g2, knh);
    assert(cfeas(chk, evs, rho, p, b, d) && khead_result(de.s, hh.s) && kusable_ok(hh.s, de.s,
        de.tags, us(i)));
    if h + 1 < n {
        assert(c2 == CCtx6 { id: i as int, it: h, snap: de });
    } else {
        assert(c2 == c);
    }
    // The base pass, for a later head: it reports, or passes its latch check.
    let cb = CCtx6 { id: i as int, it: 0, snap: de };
    let pb: spec_fn(nat) -> int = if h >= 1 {
        lemma_cbase6d(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, c, cw, i, p,
            kn, de, h)
    } else {
        |x: nat| 0int
    };
    let bplan = |x: nat|
        if h >= 1 && cvx(lp, x, cb, (i + 1) as nat) {
            pb(x)
        } else {
            sub(x)
        };
    if h >= 1 {
        assert forall|x: nat| #[trigger] cvx(lp, x, cb, (i + 1) as nat) implies bplan(x) == pb(x)
            by {}
        lemma_cfrom6d_bplan(evs, trk, lx, lp, rts, us, rho, chk, plan, bplan, pb, cb, (i
            + 1) as nat, b, de, true, true);
        lemma_cfrom6d_bplan(evs, trk, lx, lp, rts, us, rho, chk, plan, bplan, pb, cb, (i
            + 1) as nat, b, de, true, false);
    }
    assert forall|x: nat| #[trigger] cvx(lp, x, c2, (i + 1) as nat) implies bplan(x) == sub(x) by {
        if h >= 1 && cvx(lp, x, cb, (i + 1) as nat) {
            if h + 1 < n {
                lemma_cvx_disj_iter(lp, x, i, 0, h, de, de);
            } else {
                lemma_cvx_disj_exit(lp, x, i, 0, de, c);
            }
        }
    }
    lemma_cfrom6d_bplan(evs, trk, lx, lp, rts, us, rho, chk, plan, bplan, sub, c2, (i + 1) as nat,
        ls[h], hh, false, true);
    assert(cink(lp, i as int, c));
    assert(cfrom6d(evs, trk, lx, lp, rts, us, rho, chk, plan, bplan, c, i, p, d, false, true)) by {
        reveal(cfrom6d);
    }
    bplan
}

// =============================================================================================
// Theorem 29
// =============================================================================================

/// With the resets `rho`, some path of the check as CBMC runs it reports: a plan of heads, slot
/// choices `chk`, states `trh` from which its heads take `W` and `T`, and the heads that the
/// executions inside its base passes pick (`bplan`).
pub open spec fn ccatch6d(evs: Seq<TEv>, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>, d0: XDrv,
    rho: spec_fn(nat) -> bool) -> bool {
    exists|plan: spec_fn(nat) -> int, bplan: spec_fn(nat) -> int, chk: spec_fn(nat) -> u8,
        trh: Seq<XDrv>|
        #[trigger] cfrom6d(evs, trh, lx, lp, rts, us, rho, chk, plan, bplan, ctop6(d0), 0, 0, d0,
            false, true)
}

/// Theorem 29 (several and nested loops, any `k`, as CBMC runs the check). Under theorem 26's
/// hypotheses, for any start `d0` of the code, with any number of exposure slots, and any roots
/// `rts(i)` of each loop execution, whatever pointers the paths reset (`rho`), some path of Kani's
/// contract check as CBMC runs it (`cfrom6d`) reports. On the path, every execution entered with
/// a head after its first runs its base pass first (the first iteration from the snapshot, whose
/// head is the snapshot itself), which reports, or passes its latch check before the step pass
/// from the path's head. Inside a base pass, an exposure that the check's slots cannot follow sets
/// `many_exposed`, as the check does after a loop's head, so the pass goes on; the executions
/// inside it pick their heads as theorem 26's path does, and run their own base passes.
///
/// Outside the base passes the path is theorem 26's: it meets every assumption of the check, and
/// its slots follow theorem 19's instance on the path's virtual run. A base pass runs over a part
/// of the run where that virtual run keeps no exposure and the instance gives no exposure slot to
/// the tags created there. There the check's state equals the state of a path of theorem 26's
/// kind that takes every exposure through the unknown tag, except for which tags are marked
/// exposed, and the check's verdicts there do not depend on those marks.
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
pub proof fn theorem_kcontract_multi_dfcc6(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>,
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
        forall|rho: spec_fn(nat) -> bool| #[trigger] ccatch6d(evs, lx, lp, rts, us, d0, rho),
{
    hide(xreport);
    hide(cfrom6d);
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
    assert forall|rho: spec_fn(nat) -> bool| #[trigger] ccatch6d(evs, lx, lp, rts, us, d0, rho) by {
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
        let bplan = lemma_cmain6d(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk,
            c, cw, 0, 0, d0, g, kn0());
        assert(cfrom6d(evs, trk, lx, lp, rts, us, rho, chk, plan, bplan, ctop6(d0), 0, 0, d0, false,
            true));
    }
}

/// Theorem 29 with the frame model in place of A5, L2 and L4: each loop execution's heads are in
/// the code of one frame (`kf`), before the run's last event.
pub proof fn theorem_kcontract_multi_dfcc6_frames(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>,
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
        forall|rho: spec_fn(nat) -> bool| #[trigger] ccatch6d(evs, lx, lp, rts, us, d0, rho),
{
    lemma_frames_a5(evs, fs);
    assert forall|i: int| 0 <= i < lx.len() implies #[trigger] cloop(evs, lx[i]) by {
        assert(fheads(fs, kf(i as nat), lx[i]));
        assert(cheads(evs, lx[i]));
        lemma_frames_cloop(evs, fs, kf(i as nat), lx[i]);
    }
    theorem_kcontract_multi_dfcc6(evs, d0, lx, lp, rts, us);
}

} // verus!
