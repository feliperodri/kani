// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Several loops and nested loops with exposure slots: a segment of a path, from a position to
//! the next loop's entry or its context's end, which the check runs event by event.
//!
//! The plan's walk says which exposures the segment sees (`cview`); no retag in it through a
//! pointer the check does not know gives the instance's new tag an exposure slot, since the path
//! never knows that tag, so it never sees it exposed (`lemma_cnope`). Then the segment's events
//! are possible and keep the facts of a position while the check reports `OK`
//! (`lemma_cseg6m_run`), and the segment reports where its goal says: at the instance's report
//! (`lemma_creport6m`), at its latch check (`lemma_clatch6m`), or at the first initialization of
//! a tag it does not know (`lemma_crevive6m`).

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
use crate::watched_kloopsr::{CCtx, CGoal, cin, cend_of, lx_ok, cst, ccode, crs, ctop,
    lemma_cst_trace, lemma_crun_prefix, lemma_crs_prefix};
use crate::watched_kframes::lemma_run_step;
use crate::watched_kloopsr::lemma_all_main_run;
use crate::watched_kloops6::*;
use crate::watched_kpath6::*;
use crate::watched_kinst6::*;
use crate::watched_kmulti6::*;

verus! {

// =============================================================================================
// What a segment sees
// =============================================================================================

/// The virtual run keeps the exposure at `t`.
pub open spec fn ckp(keep: spec_fn(int) -> bool, t: nat) -> bool {
    keep(t as int)
}

/// The segment from `p` knowing `kn`, up to `sb`, sees exactly the exposures the virtual run keeps
/// there; after `sb`, the virtual run keeps only exposures of tags it knew at `sb` or created
/// since.
pub open spec fn cview(evs: Seq<TEv>, rho: spec_fn(nat) -> bool, keep: spec_fn(int) -> bool,
    p: nat, sb: nat, kn: spec_fn(nat) -> bool) -> bool {
    &&& forall|t: nat|
        p <= t < sb ==> #[trigger] ckp(keep, t) == cvis(evs, rho, kn_run(evs, rho, p, t, kn), t)
    &&& forall|t: nat|
        sb <= t && #[trigger] ckp(keep, t) ==> {
            &&& evs[t as int] is Expose
            &&& evs[t as int]->Expose_0 is Tag
            &&& kn_run(evs, rho, p, sb, kn)(evs[t as int]->Expose_0->Tag_0) || tcount(evs, sb)
                <= evs[t as int]->Expose_0->Tag_0
        }
}

/// Event `q` of the segment from `p` is a retag through a tag of the tree that the check does
/// not know there or resets.
pub open spec fn cretag_unk(evs: Seq<TEv>, rho: spec_fn(nat) -> bool, p: nat, q: nat,
    kn: spec_fn(nat) -> bool) -> bool {
    &&& evs[q as int] is Retag
    &&& evs[q as int]->Retag_0 is Tag
    &&& evs[q as int]->Retag_0->Tag_0 < tcount(evs, q)
    &&& !(kn_run(evs, rho, p, q, kn)(evs[q as int]->Retag_0->Tag_0) && !rho(q))
}

/// No such retag of `p..sb` gives its new tag an exposure slot of the instance.
pub open spec fn cnope(evs: Seq<TEv>, rho: spec_fn(nat) -> bool, ch: spec_fn(nat) -> u8, p: nat,
    sb: nat, kn: spec_fn(nat) -> bool) -> bool {
    forall|q: nat|
        p <= q < sb && #[trigger] cretag_unk(evs, rho, p, q, kn) ==> !(2 <= ch(tcount(evs, q)) < 6)
}

/// A retag of the segment through a pointer the check does not know gives its new tag no
/// exposure slot: the path never knows that tag, so it never sees it exposed, and the instance's
/// exposure slots hold only tags the virtual run exposes.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_cnope(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, tr0: Seq<XDrv>, m: nat, plan: spec_fn(nat) -> int,
    ch: spec_fn(nat) -> u8, trk: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8, p: nat,
    sb: nat, kn: spec_fn(nat) -> bool)
    requires
        cset6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk),
        cview(evs, rho, ckeepP(evs, lx, lp, rho, plan, d0), p, sb, kn),
        p <= sb <= evs.len(),
        forall|y: nat| #[trigger] kn(y) ==> y < tcount(evs, p),
    ensures
        cnope(evs, rho, ch, p, sb, kn),
{
    hide(cset6m);
    hide(kn_run);
    hide(cvis);
    let kk = (evs.len() - 1) as nat;
    let keep = ckeepP(evs, lx, lp, rho, plan, d0);
    let nn = (evs.len() + 1) as nat;
    let v = cvP(evs, lx, lp, rho, plan, d0);
    assert(csel_exposed(ch, v, kk) && no_int(evs) && tree_ok(evs.drop_last()) && evs.len() > 0)
        by {
        reveal(cset6m);
    }
    assert(evs.drop_last() =~= evs.take(kk as int));
    assert forall|q: nat| p <= q < sb && #[trigger] cretag_unk(evs, rho, p, q, kn) implies !(2 <= ch(
        tcount(evs, q)) < 6) by {
        let n = tcount(evs, q);
        if 2 <= ch(n) < 6 {
            let t2 = choose|t: nat|
                t < kk && v[t as int] == TEv::Expose(TPtr::Tag(n)) && n < tcount(v, t);
            lemma_tsim_run(evs, keep, nn, t2 as int);
            lemma_tree_take_ok(evs, t2 as int, kk as int);
            assert(tcount(v, t2) == tcount(evs, t2));
            assert(evs[t2 as int] is Expose && keep(t2 as int));
            assert(evs[t2 as int] == TEv::Expose(TPtr::Tag(n)));
            assert(ckp(keep, t2));
            if t2 <= q {
                assert(q <= kk);
                lemma_tree_take_ok(evs, q as int, kk as int);
                lemma_count_grows(evs, t2 as int, q as int);
                assert(false);
            }
            assert(q + 1 <= kk);
            lemma_tree_take_ok(evs, (q + 1) as int, kk as int);
            lemma_tree_take_ok(evs, q as int, kk as int);
            lemma_retag_adds(evs, q);
            let k1 = kn_run(evs, rho, p, (q + 1) as nat, kn);
            // Every case gives that the check knew `n` after `q`, or that `n` is newer.
            assert(k1(n) || tcount(evs, q + 1) <= n) by {
                if t2 < sb {
                    assert(cvis(evs, rho, kn_run(evs, rho, p, t2, kn), t2));
                    reveal(cvis);
                    lemma_kn_run_split(evs, rho, p, (q + 1) as nat, t2, kn);
                    lemma_tree_take_ok(evs, t2 as int, kk as int);
                    lemma_kn_run_old(evs, rho, (q + 1) as nat, t2, k1, n);
                } else {
                    assert(sb <= kk);
                    lemma_kn_run_split(evs, rho, p, (q + 1) as nat, sb, kn);
                    lemma_tree_take_ok(evs, sb as int, kk as int);
                    if kn_run(evs, rho, p, sb, kn)(n) {
                        lemma_kn_run_old(evs, rho, (q + 1) as nat, sb, k1, n);
                    } else {
                        lemma_count_grows(evs, (q + 1) as int, sb as int);
                    }
                }
            }
            // The retag at `q` did not add `n` to what the check knows.
            assert(k1 == kn_run(evs, rho, p, q, kn)) by {
                reveal(kn_run);
                lemma_kn_run_step(evs, rho, p, q, kn);
            }
            if k1(n) {
                lemma_tree_take_ok(evs, q as int, kk as int);
                lemma_kn_run_lt(evs, rho, p, q, kn, n);
            }
            assert(false);
        }
    }
}

// =============================================================================================
// The segment's run
// =============================================================================================

/// The state and the verdict of the step at `u` of the path from `d` at `p`.
pub proof fn lemma_cst_step(chk: spec_fn(nat) -> u8, evs: Seq<TEv>, rho: spec_fn(nat) -> bool,
    p: nat, u: nat, d: XDrv)
    requires
        p <= u,
    ensures
        cst(chk, evs, rho, p, u + 1, d) == cnext_st(chk, cst(chk, evs, rho, p, u, d), evs[u as int],
            rho(u)).1,
        ccode(chk, evs, rho, p, u, d) == cnext_st(chk, cst(chk, evs, rho, p, u, d), evs[u as int],
            rho(u)).0,
{
    hide(cnext_st);
    let rs1 = crs(rho, p, (u + 1 - p) as nat);
    let rs0 = crs(rho, p, (u - p) as nat);
    lemma_crs_prefix(rho, p, (u - p) as nat, (u + 1 - p) as nat);
    lemma_crun_prefix(chk, evs, p as int, rs0, rs1, d, (u - p) as nat);
    assert(rs1[(u - p) as int] == rho(u));
    assert(p + (u + 1 - p) - 1 == u);
}

/// The no-fill condition of an event lemma, from `cnope`.
pub proof fn lemma_cnope_at(evs: Seq<TEv>, rho: spec_fn(nat) -> bool, ch: spec_fn(nat) -> u8, p: nat,
    sb: nat, kn: spec_fn(nat) -> bool, q: nat, d: XDrv, dc: XDrv)
    requires
        cnope(evs, rho, ch, p, sb, kn),
        p <= q < sb,
        forall|x: nat| #[trigger] ckn(d, x) == kn_run(evs, rho, p, q, kn)(x),
        d.tags.len() == tcount(evs, q),
        dc.tags.len() == tcount(evs, q),
    ensures
        evs[q as int] is Retag && cptag(d, evs[q as int]->Retag_0, rho(q)) == WATCHED_UNKNOWN_TAG
            && xadds(dc, evs[q as int]->Retag_0, evs[q as int]->Retag_1) ==> !(2 <= ch(
            dc.tags.len() as nat) < 6),
{
    let ev = evs[q as int];
    if ev is Retag && cptag(d, ev->Retag_0, rho(q)) == WATCHED_UNKNOWN_TAG && xadds(dc, ev->Retag_0,
        ev->Retag_1) {
        let p0 = ev->Retag_0;
        match p0 {
            TPtr::Tag(pq) => {
                assert(pq < tcount(evs, q));
                assert(ckn(d, pq) == kn_run(evs, rho, p, q, kn)(pq));
                assert(cretag_unk(evs, rho, p, q, kn));
            },
            _ => {},
        }
    }
}

/// A segment `p..e` of a path, which sees what `cview` says and fills no slot through unknown
/// pointers (`cnope`), with every verdict `OK`: its events are possible and the facts of a
/// position hold at `e`.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_cseg6m_run(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, tr0: Seq<XDrv>, m: nat, plan: spec_fn(nat) -> int,
    ch: spec_fn(nat) -> u8, trk: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8, p: nat,
    e: nat, sb: nat, d: XDrv, kn: spec_fn(nat) -> bool)
    requires
        cat6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, p, d, kn),
        p <= e <= m,
        e <= sb,
        cview(evs, rho, ckeepP(evs, lx, lp, rho, plan, d0), p, sb, kn),
        cnope(evs, rho, ch, p, sb, kn),
        forall|q: nat| p <= q < e ==> #[trigger] ccode(chk, evs, rho, p, q, d) == WATCHED_OK,
    ensures
        cfeas(chk, evs, rho, p, e, d),
        cat6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, e, cst(chk, evs,
            rho, p, e, d), kn_run(evs, rho, p, e, kn)),
        d.tags.len() <= cst(chk, evs, rho, p, e, d).tags.len(),
        forall|x: int| 0 <= x < d.tags.len() ==> #[trigger] cst(chk, evs, rho, p, e, d).tags[x]
            == d.tags[x],
    decreases e - p,
{
    hide(cat6m);
    hide(cst);
    hide(ccode);
    hide(cnext_st);
    hide(kn_run);
    hide(cview);
    hide(cnope);
    hide(cfeas_at);
    if e == p {
        assert(cst(chk, evs, rho, p, p, d) == d) by {
            reveal(cst);
        }
        assert(kn_run(evs, rho, p, p, kn) == kn) by {
            reveal(kn_run);
        }
    } else {
        let u = (e - 1) as nat;
        lemma_cseg6m_run(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, p, u, sb,
            d, kn);
        let du = cst(chk, evs, rho, p, u, d);
        let ku = kn_run(evs, rho, p, u, kn);
        assert(ckp(ckeepP(evs, lx, lp, rho, plan, d0), u) == cvis(evs, rho, ku, u)) by {
            reveal(cview);
        }
        let a = tree_run(cvP(evs, lx, lp, rho, plan, d0).take(u as int))->Ok_0;
        assert(crel6(a, trk[u as int], du) && forall|x: nat| #[trigger] ckn(du, x) == ku(x)) by {
            reveal(cat6m);
        }
        assert(cset6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk) && u <= m)
            by {
            reveal(cat6m);
        }
        lemma_cset6m_at(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, u);
        lemma_crel6_get(a, trk[u as int], du, 0);
        lemma_cnope_at(evs, rho, ch, p, sb, kn, u, du, trk[u as int]);
        lemma_cev6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, u, du, ku);
        lemma_cst_step(chk, evs, rho, p, u, d);
        assert(ccode(chk, evs, rho, p, u, d) == WATCHED_OK);
        assert(kn_run(evs, rho, p, e, kn) == kn_ev(ku, evs[u as int], rho(u), tcount(evs, u))) by {
            reveal(kn_run);
            lemma_kn_run_step(evs, rho, p, u, kn);
        }
        assert(cfeas(chk, evs, rho, p, e, d)) by {
            assert forall|q: nat| p <= q < e implies #[trigger] cfeas_at(chk, evs, rho, p, q, d) by {
                if q == u {
                    reveal(cfeas_at);
                    reveal(cstep);
                }
            }
        }
    }
}

/// A segment `p..e` reports before `e`, or every verdict there is `OK`.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_cseg6m_or(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, tr0: Seq<XDrv>, m: nat, plan: spec_fn(nat) -> int,
    ch: spec_fn(nat) -> u8, trk: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8, p: nat,
    e: nat, sb: nat, d: XDrv, kn: spec_fn(nat) -> bool)
    requires
        cat6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, p, d, kn),
        p <= e <= m,
        e <= sb,
        cview(evs, rho, ckeepP(evs, lx, lp, rho, plan, d0), p, sb, kn),
        cnope(evs, rho, ch, p, sb, kn),
    ensures
        crep6(chk, evs, rho, p, e, d) || forall|q: nat| p <= q < e ==> #[trigger] ccode(chk, evs,
            rho, p, q, d) == WATCHED_OK,
    decreases e - p,
{
    hide(cat6m);
    hide(cst);
    hide(ccode);
    hide(cview);
    hide(cnope);
    hide(cfeas);
    if e > p {
        let u = (e - 1) as nat;
        lemma_cseg6m_or(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, p, u, sb, d,
            kn);
        if crep6(chk, evs, rho, p, u, d) {
            let q = choose|q: nat|
                p <= q < u && #[trigger] ccode(chk, evs, rho, p, q, d) != WATCHED_OK && cfeas(chk,
                    evs, rho, p, q, d);
            assert(p <= q < e);
        } else if ccode(chk, evs, rho, p, u, d) != WATCHED_OK {
            lemma_cseg6m_run(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, p, u,
                sb, d, kn);
            assert(crep6(chk, evs, rho, p, e, d));
        } else {
            assert forall|q: nat| p <= q < e implies #[trigger] ccode(chk, evs, rho, p, q, d)
                == WATCHED_OK by {
                if q < u {
                }
            }
        }
    }
}

// =============================================================================================
// The goals
// =============================================================================================

/// A segment that reaches the instance's report at `m` reports at `m` or before.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_creport6m(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, tr0: Seq<XDrv>, m: nat, plan: spec_fn(nat) -> int,
    ch: spec_fn(nat) -> u8, trk: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8, p: nat,
    sb: nat, d: XDrv, kn: spec_fn(nat) -> bool)
    requires
        cat6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, p, d, kn),
        p <= m < sb,
        cview(evs, rho, ckeepP(evs, lx, lp, rho, plan, d0), p, sb, kn),
        cnope(evs, rho, ch, p, sb, kn),
    ensures
        crep6(chk, evs, rho, p, m + 1, d),
{
    hide(cat6m);
    hide(cst);
    hide(ccode);
    hide(cview);
    hide(cnope);
    hide(cfeas);
    hide(cnext_st);
    hide(kn_run);
    lemma_cseg6m_or(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, p, m, sb, d,
        kn);
    if crep6(chk, evs, rho, p, m, d) {
        let q = choose|q: nat|
            p <= q < m && #[trigger] ccode(chk, evs, rho, p, q, d) != WATCHED_OK && cfeas(chk, evs,
                rho, p, q, d);
        assert(p <= q < m + 1);
    } else {
        lemma_cseg6m_run(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, p, m, sb,
            d, kn);
        let dm = cst(chk, evs, rho, p, m, d);
        let km = kn_run(evs, rho, p, m, kn);
        assert(ckp(ckeepP(evs, lx, lp, rho, plan, d0), m) == cvis(evs, rho, km, m)) by {
            reveal(cview);
        }
        let a = tree_run(cvP(evs, lx, lp, rho, plan, d0).take(m as int))->Ok_0;
        assert(cset6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk)) by {
            reveal(cat6m);
        }
        lemma_cset6m_at(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, m);
        assert(crel6(a, trk[m as int], dm) && forall|x: nat| #[trigger] ckn(dm, x) == km(x)) by {
            reveal(cat6m);
        }
        lemma_crel6_get(a, trk[m as int], dm, 0);
        lemma_cnope_at(evs, rho, ch, p, sb, kn, m, dm, trk[m as int]);
        lemma_cev6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, m, dm, km);
        lemma_cst_step(chk, evs, rho, p, m, d);
        assert(ccode(chk, evs, rho, p, m, d) != WATCHED_OK);
        assert(crep6(chk, evs, rho, p, m + 1, d));
    }
}

/// A segment that reaches the latch `e` of its iteration, where the instance's `W` and `T` fail
/// the latch check or a `usable` clause against the snapshot `snap`, reports or fails its own
/// latch check.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_clatch6m(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, tr0: Seq<XDrv>, m: nat, plan: spec_fn(nat) -> int,
    ch: spec_fn(nat) -> u8, trk: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8, p: nat,
    e: nat, sb: nat, d: XDrv, kn: spec_fn(nat) -> bool, snap: XDrv, usi: Seq<(nat, bool)>,
    r: (u8, u8, u8, u8))
    requires
        cat6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, p, d, kn),
        p <= e <= m,
        e <= sb,
        cview(evs, rho, ckeepP(evs, lx, lp, rho, plan, d0), p, sb, kn),
        cnope(evs, rho, ch, p, sb, kn),
        !(klatch_wt(trk[e as int].s, snap.s, r.0, r.1, r.2, r.3) && kusable_ok(trk[e as int].s, snap.s,
            snap.tags, usi)),
        snap.s.w.chosen ==> kslot(trk[p as int].s, 0).chosen && kn(trk[p as int].hold[0]),
        snap.s.t.chosen ==> kslot(trk[p as int].s, 1).chosen && kn(trk[p as int].hold[1]),
    ensures
        crep6(chk, evs, rho, p, e, d) || (cfeas(chk, evs, rho, p, e, d) && !klatch_u(cst(chk, evs,
            rho, p, e, d).s, snap.s, snap.tags, usi, r.0, r.1, r.2, r.3)),
{
    hide(cat6m);
    hide(cst);
    hide(ccode);
    hide(cview);
    hide(cnope);
    hide(cfeas);
    hide(kn_run);
    hide(klatch);
    hide(klatch_wt);
    hide(kusable_ok);
    hide(crel6);
    hide(cset6m);
    lemma_cseg6m_or(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, p, e, sb, d,
        kn);
    if !crep6(chk, evs, rho, p, e, d) {
        lemma_cseg6m_run(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, p, e, sb,
            d, kn);
        let de = cst(chk, evs, rho, p, e, d);
        let ke = kn_run(evs, rho, p, e, kn);
        let v = cvP(evs, lx, lp, rho, plan, d0);
        let e1 = v.take(m as int + 1);
        let a = tree_run(v.take(e as int))->Ok_0;
        assert(cset6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk) && crel6(a,
            trk[e as int], de) && forall|x: nat| #[trigger] ckn(de, x) == ke(x)) by {
            reveal(cat6m);
        }
        lemma_cset6m_at(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, e);
        assert(xtrace(ch, e1, trk, codes)) by {
            reveal(cset6m);
        }
        lemma_xhold_run6(ch, e1, trk, codes, p, e, 0);
        lemma_xhold_run6(ch, e1, trk, codes, p, e, 1);
        if snap.s.w.chosen {
            lemma_kn_run_keep(evs, rho, p, e, kn, trk[p as int].hold[0]);
            assert(ckn(de, trk[p as int].hold[0]));
        }
        if snap.s.t.chosen {
            lemma_kn_run_keep(evs, rho, p, e, kn, trk[p as int].hold[1]);
            assert(ckn(de, trk[p as int].hold[1]));
        }
        if klatch_u(de.s, snap.s, snap.tags, usi, r.0, r.1, r.2, r.3) {
            lemma_clatch6(a, trk[e as int], de, snap.s, r.0, r.1, r.2, r.3);
            lemma_kusable_crel(a, trk[e as int], de, snap.s, snap.tags, usi);
            assert(false);
        }
    }
}

/// A segment that reaches the first initialization, at `pos`, of a tag `t` it does not know
/// reports there or before: the event goes through a pointer below `t`, which it does not know
/// either.
#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
pub proof fn lemma_crevive6m(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, tr0: Seq<XDrv>, m: nat, plan: spec_fn(nat) -> int,
    ch: spec_fn(nat) -> u8, trk: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8, p: nat,
    sb: nat, d: XDrv, kn: spec_fn(nat) -> bool, t: nat, pos: nat)
    requires
        cat6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, p, d, kn),
        p <= pos < m,
        pos < sb,
        cview(evs, rho, ckeepP(evs, lx, lp, rho, plan, d0), p, sb, kn),
        cnope(evs, rho, ch, p, sb, kn),
        t < tcount(evs, p),
        !kn(t),
        !tree_run(evs.take(p as int))->Ok_0.nodes[t].cell,
        cinit_at(evs, t, pos as int),
    ensures
        crep6(chk, evs, rho, p, pos + 1, d),
{
    hide(cat6m);
    hide(cst);
    hide(ccode);
    hide(cview);
    hide(cnope);
    hide(cfeas);
    hide(kn_run);
    hide(crel6);
    hide(cset6m);
    hide(cnext_st);
    lemma_cseg6m_or(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, p, pos, sb,
        d, kn);
    if crep6(chk, evs, rho, p, pos, d) {
        let q = choose|q: nat|
            p <= q < pos && #[trigger] ccode(chk, evs, rho, p, q, d) != WATCHED_OK && cfeas(chk, evs,
                rho, p, q, d);
        assert(p <= q < pos + 1);
    } else {
        lemma_cseg6m_run(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, p, pos,
            sb, d, kn);
        let dq = cst(chk, evs, rho, p, pos, d);
        let kq = kn_run(evs, rho, p, pos, kn);
        let v = cvP(evs, lx, lp, rho, plan, d0);
        let a = tree_run(v.take(pos as int))->Ok_0;
        let ar = tree_run(evs.take(pos as int))->Ok_0;
        assert(cset6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk) && crel6(a,
            trk[pos as int], dq) && forall|x: nat| #[trigger] ckn(dq, x) == kq(x)) by {
            reveal(cat6m);
        }
        lemma_cset6m_at(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, pos);
        assert(no_int(evs) && tree_ok(evs.drop_last()) && evs.len() > 0 && m <= evs.len() - 1) by {
            reveal(cset6m);
        }
        lemma_crel6_get(a, trk[pos as int], dq, 0);
        // The tag is still unknown.
        lemma_tree_take_ok(evs, pos as int, (pos + 1) as int);
        if kq(t) {
            lemma_kn_run_old(evs, rho, p, pos, kn, t);
        }
        assert(!ckn(dq, t));
        // The event initializes `t` through a pointer below it.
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
        assert(q < dq.tags.len() && dq.tags[q as int] == WATCHED_UNKNOWN_TAG) by {
            reveal(crel6);
            if ckn(dq, q) {
                assert(a.nodes[q].ancestors.contains(t));
                assert(ckn(dq, t));
            }
        }
        // The check's step there reports.
        assert(ckp(ckeepP(evs, lx, lp, rho, plan, d0), pos) == cvis(evs, rho, kq, pos)) by {
            reveal(cview);
        }
        lemma_cnope_at(evs, rho, ch, p, sb, kn, pos, dq, trk[pos as int]);
        lemma_cev6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, pos, dq, kq);
        let r = cnext_st(chk, dq, ev, rho(pos));
        lemma_cstep_unknown(chk, dq, ev, rho(pos), r.0, r.1, q);
        lemma_cst_step(chk, evs, rho, p, pos, d);
        assert(ccode(chk, evs, rho, p, pos, d) != WATCHED_OK);
        assert(crep6(chk, evs, rho, p, pos + 1, d));
    }
}

} // verus!
