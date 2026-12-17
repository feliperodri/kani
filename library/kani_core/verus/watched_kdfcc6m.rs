// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Several loops and nested loops with exposure slots, as CBMC runs the check: the paths.
//!
//! A path of the check (`cfrom6d`) is theorem 26's (`cfrom6`) with CBMC's base passes. A path that
//! takes a head `h >= 1` of a loop execution first runs its base pass: the head, with the
//! snapshot itself as the head state, and the first iteration, with the executions inside it, up
//! to its latch check. The base pass reports or fails its latch check, or passes it, and then the
//! step pass from `h` follows. A base pass runs after a loop head, so its exposures follow the
//! wrappers' rule there (`cnext_w`): none stops it. Outside base passes a path is theorem 26's,
//! whose exposures are possible as they are (`cfeas`). The plan `plan` gives the heads outside
//! base passes, `bplan` those inside them. A path reads `bplan` only at the loop executions it can
//! visit (`cvx`, `lemma_cfrom6d_bplan`).

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_impl::{WatchedSlot, slot_empty_fn, WATCHED_OK, WATCHED_UNKNOWN_TAG};
use crate::watched_kspec::*;
use crate::watched_kloop::*;
use crate::watched_kwild::*;
use crate::watched_kcontract::*;
use crate::watched_kcontractr::*;
use crate::watched_kcontract6r::*;
use crate::watched_kloops::*;
use crate::watched_kloopsr::{CCtx, cin, cend_of, lx_ok, cst, ccode, crs};
use crate::watched_kloops6::*;
use crate::watched_kmulti6::*;
use crate::watched_kdfccm::*;
use crate::watched_kbook::*;

verus! {

/// The check's state at `e` from `d` at `p`: after a loop head inside a base pass (`bm`), or
/// as theorem 26's paths run it.
pub open spec fn cst6d(bm: bool, chk: spec_fn(nat) -> u8, evs: Seq<TEv>, rho: spec_fn(nat) -> bool,
    p: nat, e: nat, d: XDrv) -> XDrv {
    if bm {
        cst_w(chk, evs, rho, p, e, d)
    } else {
        cst(chk, evs, rho, p, e, d)
    }
}

/// The check from `d` at `p` reports before `e`.
pub open spec fn crep6d(bm: bool, chk: spec_fn(nat) -> u8, evs: Seq<TEv>, rho: spec_fn(nat) -> bool,
    p: nat, e: nat, d: XDrv) -> bool {
    if bm {
        crep_w(chk, evs, rho, p, e, d)
    } else {
        crep6(chk, evs, rho, p, e, d)
    }
}

/// The events `p..e` of the check from `d` at `p` are possible: always inside a base pass.
pub open spec fn cfeas6d(bm: bool, chk: spec_fn(nat) -> u8, evs: Seq<TEv>,
    rho: spec_fn(nat) -> bool, p: nat, e: nat, d: XDrv) -> bool {
    bm || cfeas(chk, evs, rho, p, e, d)
}

/// The path of the check from `d` at `p` in context `c`, before loop execution `i`, inside a base
/// pass if `bm`: with `rep`, it reports (some event's verdict is not `OK`, or a latch check, with
/// the `usable` clauses, fails); without, it runs to its context's end without a report and
/// passes the latch check there, leaving every loop execution in it at its last head.
pub open spec fn cfrom6d(evs: Seq<TEv>, trh: Seq<XDrv>, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, chk: spec_fn(nat) -> u8, plan: spec_fn(nat) -> int,
    bplan: spec_fn(nat) -> int, c: CCtx6, i: nat, p: nat, d: XDrv, bm: bool, rep: bool) -> bool
    decreases lx.len() - i,
{
    let e = cend_of(evs, lx, cw_of(c, d.s));
    if i >= lx.len() {
        let r = rts(c.id as nat);
        let ok = c.id < 0 || klatch_u(cst6d(bm, chk, evs, rho, p, e, d).s, c.snap.s, c.snap.tags,
            us(c.id as nat), r.0, r.1, r.2, r.3);
        if rep {
            crep6d(bm, chk, evs, rho, p, e, d) || (cfeas6d(bm, chk, evs, rho, p, e, d) && !ok)
        } else {
            !crep6d(bm, chk, evs, rho, p, e, d) && cfeas6d(bm, chk, evs, rho, p, e, d) && ok
        }
    } else if !cin(lp, i as int, cw_of(c, d.s)) {
        cfrom6d(evs, trh, lx, lp, rts, us, rho, chk, plan, bplan, c, (i + 1) as nat, p, d, bm, rep)
    } else {
        let ls = lx[i as int];
        let b = ls[0];
        let de = cst6d(bm, chk, evs, rho, p, b, d);
        let h = if bm {
            bplan(i)
        } else {
            plan(i)
        };
        let hh = chead_x6(trh, lx, rts, i, h, de);
        let head = 0 <= h < ls.len() && khead_result(de.s, hh.s) && kusable_ok(hh.s, de.s,
            de.tags, us(i));
        let c2 = if h + 1 < ls.len() {
            CCtx6 { id: i as int, it: h, snap: de }
        } else {
            c
        };
        let cb = CCtx6 { id: i as int, it: 0, snap: de };
        let cont = cfrom6d(evs, trh, lx, lp, rts, us, rho, chk, plan, bplan, c2, (i + 1) as nat,
            ls[h], hh, bm, rep);
        let brep = cfrom6d(evs, trh, lx, lp, rts, us, rho, chk, plan, bplan, cb, (i + 1) as nat, b,
            de, true, true);
        let bpass = cfrom6d(evs, trh, lx, lp, rts, us, rho, chk, plan, bplan, cb, (i + 1) as nat, b,
            de, true, false);
        let base = cbasek_ok(de, us(i), rts(i));
        let rpb = crep6d(bm, chk, evs, rho, p, b, d);
        let fsb = cfeas6d(bm, chk, evs, rho, p, b, d);
        if rep {
            rpb || (fsb && head && if h >= 1 {
                base && (brep || (bpass && cont))
            } else {
                cont
            })
        } else {
            !rpb && fsb && head && h + 1 == ls.len() && if h >= 1 {
                base && bpass && cont
            } else {
                cont
            }
        }
    }
}

/// A path reads `bplan` only at the loop executions it can visit.
pub proof fn lemma_cfrom6d_bplan(evs: Seq<TEv>, trh: Seq<XDrv>, lx: Seq<Seq<nat>>,
    lp: Seq<(int, int)>, rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, chk: spec_fn(nat) -> u8, plan: spec_fn(nat) -> int,
    bplan: spec_fn(nat) -> int, bplan2: spec_fn(nat) -> int, c: CCtx6, i: nat, p: nat, d: XDrv,
    bm: bool, rep: bool)
    requires
        forall|x: nat| #[trigger] cvx(lp, x, c, i) ==> bplan(x) == bplan2(x),
    ensures
        cfrom6d(evs, trh, lx, lp, rts, us, rho, chk, plan, bplan, c, i, p, d, bm, rep) == cfrom6d(
            evs, trh, lx, lp, rts, us, rho, chk, plan, bplan2, c, i, p, d, bm, rep),
    decreases lx.len() - i, 1nat,
{
    if i < lx.len() {
        if !cin(lp, i as int, cw_of(c, d.s)) {
            assert forall|x: nat| #[trigger] cvx(lp, x, c, (i + 1) as nat) implies bplan(x)
                == bplan2(x) by {
                lemma_cvx_mono(lp, x, c, (i + 1) as nat, i);
            }
            lemma_cfrom6d_bplan(evs, trh, lx, lp, rts, us, rho, chk, plan, bplan, bplan2, c, (i
                + 1) as nat, p, d, bm, rep);
        } else {
            assert(cink(lp, i as int, c));
            assert(cvx(lp, i, c, i));
            lemma_cfrom6d_bplan_at(evs, trh, lx, lp, rts, us, rho, chk, plan, bplan, bplan2, c, i, p,
                d, bm, rep);
        }
    }
}

/// `lemma_cfrom6d_bplan` at a loop execution of the path's context.
#[verifier::spinoff_prover]
pub proof fn lemma_cfrom6d_bplan_at(evs: Seq<TEv>, trh: Seq<XDrv>, lx: Seq<Seq<nat>>,
    lp: Seq<(int, int)>, rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, chk: spec_fn(nat) -> u8, plan: spec_fn(nat) -> int,
    bplan: spec_fn(nat) -> int, bplan2: spec_fn(nat) -> int, c: CCtx6, i: nat, p: nat, d: XDrv,
    bm: bool, rep: bool)
    requires
        forall|x: nat| #[trigger] cvx(lp, x, c, i) ==> bplan(x) == bplan2(x),
        i < lx.len(),
        cink(lp, i as int, c),
    ensures
        cfrom6d(evs, trh, lx, lp, rts, us, rho, chk, plan, bplan, c, i, p, d, bm, rep) == cfrom6d(
            evs, trh, lx, lp, rts, us, rho, chk, plan, bplan2, c, i, p, d, bm, rep),
    decreases lx.len() - i, 0nat,
{
    hide(cst);
    hide(cst_w);
    hide(crep6);
    hide(crep_w);
    hide(cfeas);
    hide(chead_x6);
    hide(khead_result);
    hide(kusable_ok);
    hide(cbasek_ok);
    hide(klatch_u);
    let ls = lx[i as int];
    let b = ls[0];
    let de = cst6d(bm, chk, evs, rho, p, b, d);
    assert(cvx(lp, i, c, i));
    let h = if bm {
        bplan(i)
    } else {
        plan(i)
    };
    assert(h == (if bm {
        bplan2(i)
    } else {
        plan(i)
    }));
    let hh = chead_x6(trh, lx, rts, i, h, de);
    let cb = CCtx6 { id: i as int, it: 0, snap: de };
    assert forall|x: nat| #[trigger] cvx(lp, x, cb, (i + 1) as nat) implies bplan(x) == bplan2(x)
        by {
        lemma_cvx_nested(lp, x, i, 0, de, c, i);
    }
    lemma_cfrom6d_bplan(evs, trh, lx, lp, rts, us, rho, chk, plan, bplan, bplan2, cb, (i
        + 1) as nat, b, de, true, true);
    lemma_cfrom6d_bplan(evs, trh, lx, lp, rts, us, rho, chk, plan, bplan, bplan2, cb, (i
        + 1) as nat, b, de, true, false);
    if 0 <= h < ls.len() {
        if h + 1 < ls.len() {
            let c2 = CCtx6 { id: i as int, it: h, snap: de };
            assert forall|x: nat| #[trigger] cvx(lp, x, c2, (i + 1) as nat) implies bplan(x)
                == bplan2(x) by {
                lemma_cvx_nested(lp, x, i, h, de, c, i);
            }
            lemma_cfrom6d_bplan(evs, trh, lx, lp, rts, us, rho, chk, plan, bplan, bplan2, c2, (i
                + 1) as nat, ls[h], hh, bm, rep);
        } else {
            assert forall|x: nat| #[trigger] cvx(lp, x, c, (i + 1) as nat) implies bplan(x)
                == bplan2(x) by {
                lemma_cvx_mono(lp, x, c, (i + 1) as nat, i);
            }
            lemma_cfrom6d_bplan(evs, trh, lx, lp, rts, us, rho, chk, plan, bplan, bplan2, c, (i
                + 1) as nat, ls[h], hh, bm, rep);
        }
    }
}

} // verus!
