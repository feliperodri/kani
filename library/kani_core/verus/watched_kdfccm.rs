// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Several loops and nested loops as CBMC runs Kani's check, without exposure slots: the paths.
//!
//! A path of the check (`cfromk`) is theorem 25's (`cfrom`) with three changes. The roots of a loop
//! execution are a function `rts(i, de)` of the state `de` where the path enters it, the
//! snapshot: the head computes them from the tags of the pointers the loop does not write and from
//! the state before the head. The head assumes the loop's `usable` clauses `us(i)`, and the latch
//! checks them (`klatch_u`). And a path that jumps to a head `h >= 1` of an execution first runs
//! CBMC's base pass of it: from the snapshot itself as the head state, the first iteration, with
//! the executions inside it, up to its latch. The base pass reports (`rep`), or passes its latch
//! check (`!rep`), and then the step pass from the head `h` follows. A path in mode `!rep` runs
//! through its context to its end without a report and passes the latch check there: it leaves
//! each loop execution inside it at its last head.
//!
//! A path reads the plan only at the loop executions it can visit (`cvx`): the executions in its
//! context from `i` on, and those nested inside them. The base pass of an execution, its step pass
//! and the path after its last head visit disjoint sets of executions, so a plan for each combines
//! into one (`lemma_cfromk_plan`).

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
use crate::watched_kinst::*;
use crate::watched_kcontract::*;
use crate::watched_kcontractr::*;
use crate::watched_kcontract6r::*;
use crate::watched_kloops::*;
use crate::watched_kloopsr::{CCtx, cin, cend_of, lx_ok, cst, ccode, crs, crep};
use crate::watched_kmulti6::{CCtx6, cw_of};

verus! {

// =============================================================================================
// The paths
// =============================================================================================

/// Where a context ends: the run's end, or the iteration's latch.
pub open spec fn cendk(evs: Seq<TEv>, lx: Seq<Seq<nat>>, c: CCtx6) -> nat {
    cend_of(evs, lx, cw_of(c, c.snap.s))
}

/// Loop execution `i` runs in context `c`.
pub open spec fn cink(lp: Seq<(int, int)>, i: int, c: CCtx6) -> bool {
    cin(lp, i, cw_of(c, c.snap.s))
}

/// The head state at head `h` of loop execution `i`, from the snapshot `de`, with the roots `r`
/// (theorem 25's `chead_x`).
pub open spec fn cheadk(tr: Seq<XDrv>, lx: Seq<Seq<nat>>, i: nat, h: int, de: XDrv,
    r: (u8, u8, u8, u8)) -> XDrv {
    chead_g(de, tr[lx[i as int][h] as int], de.tags.len(), r.0, r.1, r.2, r.3)
}

/// The base pass's head: the snapshot itself, which the head produces with the choices of its
/// valid slots and passes the head's check and the `usable` clauses' assumptions.
pub open spec fn cbasek_ok(de: XDrv, usi: Seq<(nat, bool)>, r: (u8, u8, u8, u8)) -> bool {
    &&& khead(de.s, r.0, r.1, r.2, r.3, kvalid(de.s), 0u8, 0u8, 0u8, 0u8, false) == de.s
    &&& khead_result(de.s, de.s)
    &&& kusable_ok(de.s, de.s, de.tags, usi)
}

/// The path of the check from `d` at `p` in context `c`, before loop execution `i`, with the
/// heads `plan` picks, as CBMC runs the check. With `rep`: it reports (some verdict is not `OK`,
/// or a latch check fails, every event before possible). Without: it reaches its context's end
/// with every verdict `OK` and passes the latch check there. A loop execution entered with a
/// head `h >= 1` runs its base pass first, which reports, or passes and the step pass follows.
pub open spec fn cfromk(evs: Seq<TEv>, tr: Seq<XDrv>, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat, XDrv) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, chk: spec_fn(nat) -> u8, plan: spec_fn(nat) -> int, c: CCtx6,
    i: nat, p: nat, d: XDrv, rep: bool) -> bool
    decreases lx.len() - i,
{
    let e = cendk(evs, lx, c);
    if i >= lx.len() {
        let r = rts(c.id as nat, c.snap);
        let ok = c.id < 0 || klatch_u(cst(chk, evs, rho, p, e, d).s, c.snap.s, c.snap.tags, us(
            c.id as nat), r.0, r.1, r.2, r.3);
        if rep {
            crep(chk, evs, rho, p, e, d) || !ok
        } else {
            !crep(chk, evs, rho, p, e, d) && ok
        }
    } else if !cink(lp, i as int, c) {
        cfromk(evs, tr, lx, lp, rts, us, rho, chk, plan, c, (i + 1) as nat, p, d, rep)
    } else {
        let ls = lx[i as int];
        let b = ls[0];
        let de = cst(chk, evs, rho, p, b, d);
        let r = rts(i, de);
        let h = plan(i);
        let hh = cheadk(tr, lx, i, h, de, r);
        let head = 0 <= h < ls.len() && khead_result(de.s, hh.s) && kusable_ok(hh.s, de.s,
            de.tags, us(i));
        let c2 = if h + 1 < ls.len() {
            CCtx6 { id: i as int, it: h, snap: de }
        } else {
            c
        };
        let cb = CCtx6 { id: i as int, it: 0, snap: de };
        let cont = cfromk(evs, tr, lx, lp, rts, us, rho, chk, plan, c2, (i + 1) as nat, ls[h], hh,
            rep);
        let brep = cfromk(evs, tr, lx, lp, rts, us, rho, chk, plan, cb, (i + 1) as nat, b, de,
            true);
        let bpass = cfromk(evs, tr, lx, lp, rts, us, rho, chk, plan, cb, (i + 1) as nat, b, de,
            false);
        if rep {
            crep(chk, evs, rho, p, b, d) || (head && if h >= 1 {
                cbasek_ok(de, us(i), r) && (brep || (bpass && cont))
            } else {
                cont
            })
        } else {
            !crep(chk, evs, rho, p, b, d) && head && h + 1 == ls.len() && if h >= 1 {
                cbasek_ok(de, us(i), r) && bpass && cont
            } else {
                cont
            }
        }
    }
}

// =============================================================================================
// The loop executions a path visits
// =============================================================================================

/// Loop execution `x` is one a path in context `c` from execution `i` on can visit: in `c` from
/// `i` on, or nested inside one.
pub open spec fn cvx(lp: Seq<(int, int)>, x: nat, c: CCtx6, i: nat) -> bool
    decreases x,
{
    ||| cink(lp, x as int, c) && x >= i
    ||| 0 <= lp[x as int].0 < x && cvx(lp, lp[x as int].0 as nat, c, i)
}

/// A visited execution is at `i` or after.
pub proof fn lemma_cvx_ge(lp: Seq<(int, int)>, x: nat, c: CCtx6, i: nat)
    requires
        cvx(lp, x, c, i),
    ensures
        x >= i,
    decreases x,
{
    if !(cink(lp, x as int, c) && x >= i) {
        lemma_cvx_ge(lp, lp[x as int].0 as nat, c, i);
    }
}

/// From a later execution, fewer executions are visited.
pub proof fn lemma_cvx_mono(lp: Seq<(int, int)>, x: nat, c: CCtx6, i: nat, i0: nat)
    requires
        cvx(lp, x, c, i),
        i0 <= i,
    ensures
        cvx(lp, x, c, i0),
    decreases x,
{
    if !(cink(lp, x as int, c) && x >= i) {
        lemma_cvx_mono(lp, lp[x as int].0 as nat, c, i, i0);
    }
}

/// The executions visited inside an iteration of execution `j`, which runs in `c` at `i0` or
/// after, are visited from `c` too.
pub proof fn lemma_cvx_nested(lp: Seq<(int, int)>, x: nat, j: nat, t: int, s: XDrv, c: CCtx6,
    i0: nat)
    requires
        cvx(lp, x, CCtx6 { id: j as int, it: t, snap: s }, j + 1),
        cink(lp, j as int, c),
        j >= i0,
    ensures
        cvx(lp, x, c, i0),
    decreases x,
{
    let cj = CCtx6 { id: j as int, it: t, snap: s };
    if cink(lp, x as int, cj) && x >= j + 1 {
        assert(lp[x as int].0 == j as int);
        assert(cvx(lp, j, c, i0));
    } else {
        lemma_cvx_nested(lp, lp[x as int].0 as nat, j, t, s, c, i0);
    }
}

/// Two iterations of one execution visit disjoint executions.
pub proof fn lemma_cvx_disj_iter(lp: Seq<(int, int)>, x: nat, j: nat, t1: int, t2: int, s1: XDrv,
    s2: XDrv)
    requires
        t1 != t2,
        cvx(lp, x, CCtx6 { id: j as int, it: t1, snap: s1 }, j + 1),
        cvx(lp, x, CCtx6 { id: j as int, it: t2, snap: s2 }, j + 1),
    ensures
        false,
    decreases x,
{
    let c1 = CCtx6 { id: j as int, it: t1, snap: s1 };
    let c2 = CCtx6 { id: j as int, it: t2, snap: s2 };
    if cink(lp, x as int, c1) && x >= j + 1 {
        if cink(lp, x as int, c2) && x >= j + 1 {
            assert(lp[x as int].1 == t1 && lp[x as int].1 == t2);
        } else {
            lemma_cvx_ge(lp, lp[x as int].0 as nat, c2, j + 1);
        }
    } else if cink(lp, x as int, c2) && x >= j + 1 {
        lemma_cvx_ge(lp, lp[x as int].0 as nat, c1, j + 1);
    } else {
        lemma_cvx_disj_iter(lp, lp[x as int].0 as nat, j, t1, t2, s1, s2);
    }
}

/// The executions visited inside an iteration of execution `j`, which runs in `c`, and those
/// visited from `c` after `j` are disjoint.
pub proof fn lemma_cvx_disj_exit(lp: Seq<(int, int)>, x: nat, j: nat, t: int, s: XDrv, c: CCtx6)
    requires
        cink(lp, j as int, c),
        c.id < j,
        cvx(lp, x, CCtx6 { id: j as int, it: t, snap: s }, j + 1),
        cvx(lp, x, c, j + 1),
    ensures
        false,
    decreases x,
{
    let cj = CCtx6 { id: j as int, it: t, snap: s };
    if cink(lp, x as int, cj) && x >= j + 1 {
        if cink(lp, x as int, c) && x >= j + 1 {
            assert(lp[x as int].0 == j as int && lp[x as int].0 == c.id);
        } else {
            lemma_cvx_ge(lp, lp[x as int].0 as nat, c, j + 1);
        }
    } else if cink(lp, x as int, c) && x >= j + 1 {
        assert(lp[x as int].0 == c.id);
        if 0 <= c.id {
            lemma_cvx_ge(lp, c.id as nat, cj, j + 1);
        }
    } else {
        lemma_cvx_disj_exit(lp, lp[x as int].0 as nat, j, t, s, c);
    }
}

/// Plans that agree on the executions a path can visit give the same path.
pub proof fn lemma_cfromk_plan(evs: Seq<TEv>, tr: Seq<XDrv>, lx: Seq<Seq<nat>>,
    lp: Seq<(int, int)>, rts: spec_fn(nat, XDrv) -> (u8, u8, u8, u8),
    us: spec_fn(nat) -> Seq<(nat, bool)>, rho: spec_fn(nat) -> bool, chk: spec_fn(nat) -> u8,
    plan: spec_fn(nat) -> int, plan2: spec_fn(nat) -> int, c: CCtx6, i: nat, p: nat, d: XDrv,
    rep: bool)
    requires
        forall|x: nat| #[trigger] cvx(lp, x, c, i) ==> plan(x) == plan2(x),
    ensures
        cfromk(evs, tr, lx, lp, rts, us, rho, chk, plan, c, i, p, d, rep) == cfromk(evs, tr, lx, lp,
            rts, us, rho, chk, plan2, c, i, p, d, rep),
    decreases lx.len() - i, 1nat,
{
    if i < lx.len() {
        if !cink(lp, i as int, c) {
            assert forall|x: nat| #[trigger] cvx(lp, x, c, (i + 1) as nat) implies plan(x) == plan2(
                x) by {
                lemma_cvx_mono(lp, x, c, (i + 1) as nat, i);
            }
            lemma_cfromk_plan(evs, tr, lx, lp, rts, us, rho, chk, plan, plan2, c, (i + 1) as nat, p,
                d, rep);
        } else {
            assert(cvx(lp, i, c, i));
            lemma_cfromk_plan_at(evs, tr, lx, lp, rts, us, rho, chk, plan, plan2, c, i, p, d, rep);
        }
    }
}

/// `lemma_cfromk_plan` at a loop execution of the path's context.
pub proof fn lemma_cfromk_plan_at(evs: Seq<TEv>, tr: Seq<XDrv>, lx: Seq<Seq<nat>>,
    lp: Seq<(int, int)>, rts: spec_fn(nat, XDrv) -> (u8, u8, u8, u8),
    us: spec_fn(nat) -> Seq<(nat, bool)>, rho: spec_fn(nat) -> bool, chk: spec_fn(nat) -> u8,
    plan: spec_fn(nat) -> int, plan2: spec_fn(nat) -> int, c: CCtx6, i: nat, p: nat, d: XDrv,
    rep: bool)
    requires
        forall|x: nat| #[trigger] cvx(lp, x, c, i) ==> plan(x) == plan2(x),
        i < lx.len(),
        cink(lp, i as int, c),
    ensures
        cfromk(evs, tr, lx, lp, rts, us, rho, chk, plan, c, i, p, d, rep) == cfromk(evs, tr, lx, lp,
            rts, us, rho, chk, plan2, c, i, p, d, rep),
    decreases lx.len() - i, 0nat,
{
    let ls = lx[i as int];
    let b = ls[0];
    let de = cst(chk, evs, rho, p, b, d);
    let r = rts(i, de);
    assert(cvx(lp, i, c, i));
    let h = plan(i);
    assert(plan2(i) == h);
    let hh = cheadk(tr, lx, i, h, de, r);
    let cb = CCtx6 { id: i as int, it: 0, snap: de };
    assert forall|x: nat| #[trigger] cvx(lp, x, cb, (i + 1) as nat) implies plan(x) == plan2(x) by {
        lemma_cvx_nested(lp, x, i, 0, de, c, i);
    }
    lemma_cfromk_plan(evs, tr, lx, lp, rts, us, rho, chk, plan, plan2, cb, (i + 1) as nat, b, de,
        true);
    lemma_cfromk_plan(evs, tr, lx, lp, rts, us, rho, chk, plan, plan2, cb, (i + 1) as nat, b, de,
        false);
    if 0 <= h < ls.len() {
        if h + 1 < ls.len() {
            let c2 = CCtx6 { id: i as int, it: h, snap: de };
            assert forall|x: nat| #[trigger] cvx(lp, x, c2, (i + 1) as nat) implies plan(x) == plan2(
                x) by {
                lemma_cvx_nested(lp, x, i, h, de, c, i);
            }
            lemma_cfromk_plan(evs, tr, lx, lp, rts, us, rho, chk, plan, plan2, c2, (i + 1) as nat,
                ls[h], hh, rep);
        } else {
            assert forall|x: nat| #[trigger] cvx(lp, x, c, (i + 1) as nat) implies plan(x) == plan2(
                x) by {
                lemma_cvx_mono(lp, x, c, (i + 1) as nat, i);
            }
            lemma_cfromk_plan(evs, tr, lx, lp, rts, us, rho, chk, plan, plan2, c, (i + 1) as nat,
                ls[h], hh, rep);
        }
    }
}

} // verus!
