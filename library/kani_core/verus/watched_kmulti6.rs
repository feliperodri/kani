// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Several loops and nested loops with exposure slots: the check's paths, and their events
//! against theorem 19's instance on the path's virtual run.
//!
//! A path of the check (`cfrom6`) is theorem 25's (`cfrom`) with exposure slots: each event it
//! runs must be possible in the instrumented program (`cfeas`: an exposure the slots cannot
//! follow stops the program), the head takes the exposure slots from its snapshot (`chead_x6`)
//! and also assumes the loop's `usable` clauses, and the latch check also checks them. Along a
//! part of the path the check runs (`cat6m`), the check is related to the instance on the path's
//! virtual run (`crel6`), its exposure slots to the tree (`cE`), it keeps the head's consistency
//! (`ckhc`), and it knows the tags the path's knowledge says (`ckn`). One event keeps all that
//! (`lemma_cev6m`): an exposure the path sees is one the virtual run keeps, so the instance's
//! exposure slots, which the check's follow, make it possible; one the path does not see is
//! through the unknown tag, which is always possible.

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
use crate::watched_kloops6::*;
use crate::watched_kpath6::*;
use crate::watched_kinst6::*;

verus! {

// =============================================================================================
// The check's paths
// =============================================================================================

/// A context of a path: the whole run (`id < 0`), or iteration `it` of loop execution `id`,
/// whose snapshot is `snap`.
pub struct CCtx6 {
    pub id: int,
    pub it: int,
    pub snap: XDrv,
}

/// The context as the plan's walk has it (only its execution and iteration matter there).
pub open spec fn cw_of(c: CCtx6, s: KState) -> CCtx {
    CCtx { id: c.id, it: c.it, snap: s }
}

/// Event `q` of the path from `d` at `p` is possible in the instrumented program: an exposure's
/// assumption holds.
pub open spec fn cfeas_at(chk: spec_fn(nat) -> u8, evs: Seq<TEv>, rho: spec_fn(nat) -> bool,
    p: nat, q: nat, d: XDrv) -> bool {
    let dq = cst(chk, evs, rho, p, q, d);
    xfeasible(
        if rho(q) {
            creset(dq, evs[q as int])
        } else {
            dq
        },
        evs[q as int],
    )
}

/// The events `p..e` of the path are possible.
pub open spec fn cfeas(chk: spec_fn(nat) -> u8, evs: Seq<TEv>, rho: spec_fn(nat) -> bool, p: nat,
    e: nat, d: XDrv) -> bool {
    forall|q: nat| p <= q < e ==> #[trigger] cfeas_at(chk, evs, rho, p, q, d)
}

/// The path from `d` at `p` reports before `e`, at an event every event before which is possible.
pub open spec fn crep6(chk: spec_fn(nat) -> u8, evs: Seq<TEv>, rho: spec_fn(nat) -> bool, p: nat,
    e: nat, d: XDrv) -> bool {
    exists|q: nat|
        p <= q < e && #[trigger] ccode(chk, evs, rho, p, q, d) != WATCHED_OK && cfeas(chk, evs,
            rho, p, q, d)
}

/// The head state at head `h` of loop execution `i` from the snapshot `de`, with `W` and `T`
/// chosen from `trh` there.
pub open spec fn chead_x6(trh: Seq<XDrv>, lx: Seq<Seq<nat>>, rts: spec_fn(nat) -> (u8, u8, u8, u8),
    i: nat, h: int, de: XDrv) -> XDrv {
    let r = rts(i);
    chead_g6(de, trh[lx[i as int][h] as int], de.tags.len() as nat, r.0, r.1, r.2, r.3)
}

/// The path of the check from `d` at `p` in context `c`, before loop execution `i`, with the
/// heads `plan` picks, reports: some event's verdict is not `OK`, or a latch check (with the
/// `usable` clauses `us`) fails, and every event before is possible. It is a path of the check
/// only if every head state on it is one the head can produce and satisfies the `usable`
/// clauses.
pub open spec fn cfrom6(evs: Seq<TEv>, trh: Seq<XDrv>, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, chk: spec_fn(nat) -> u8, plan: spec_fn(nat) -> int, c: CCtx6,
    i: nat, p: nat, d: XDrv) -> bool
    decreases lx.len() - i,
{
    let e = cend_of(evs, lx, cw_of(c, d.s));
    if i >= lx.len() {
        ||| crep6(chk, evs, rho, p, e, d)
        ||| c.id >= 0 && cfeas(chk, evs, rho, p, e, d) && !klatch_u(cst(chk, evs, rho, p, e, d).s,
            c.snap.s, c.snap.tags, us(c.id as nat), rts(c.id as nat).0, rts(c.id as nat).1, rts(
            c.id as nat).2, rts(
            c.id as nat).3)
    } else if !cin(lp, i as int, cw_of(c, d.s)) {
        cfrom6(evs, trh, lx, lp, rts, us, rho, chk, plan, c, (i + 1) as nat, p, d)
    } else {
        let ls = lx[i as int];
        let b = ls[0];
        let de = cst(chk, evs, rho, p, b, d);
        let h = plan(i);
        let hh = chead_x6(trh, lx, rts, i, h, de);
        ||| crep6(chk, evs, rho, p, b, d)
        ||| cfeas(chk, evs, rho, p, b, d) && 0 <= h < ls.len() && khead_result(de.s, hh.s)
            && kusable_ok(hh.s, de.s, de.tags, us(i)) && if h + 1 < ls.len() {
            cfrom6(evs, trh, lx, lp, rts, us, rho, chk, plan, CCtx6 { id: i as int, it: h, snap: de },
                (i + 1) as nat, ls[h], hh)
        } else {
            cfrom6(evs, trh, lx, lp, rts, us, rho, chk, plan, c, (i + 1) as nat, ls[h], hh)
        }
    }
}

/// The whole run as a context.
pub open spec fn ctop6(d0: XDrv) -> CCtx6 {
    CCtx6 { id: -1, it: 0, snap: d0 }
}

// =============================================================================================
// The setting
// =============================================================================================

/// What the check knows at the start: the root.
pub open spec fn kn0() -> spec_fn(nat) -> bool {
    |x: nat| x == 0
}

/// The exposures the path of `plan` sees.
pub open spec fn ckeepP(evs: Seq<TEv>, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rho: spec_fn(nat) -> bool, plan: spec_fn(nat) -> int, d0: XDrv) -> spec_fn(int) -> bool {
    |t: int| 0 <= t < evs.len() && ckw(evs, lx, lp, rho, plan, ctop(d0), 0, 0, kn0(), t as nat)
}

/// The path's virtual run.
pub open spec fn cvP(evs: Seq<TEv>, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rho: spec_fn(nat) -> bool, plan: spec_fn(nat) -> int, d0: XDrv) -> Seq<TEv> {
    cvirt(evs, ckeepP(evs, lx, lp, rho, plan, d0), (evs.len() + 1) as nat)
}

/// The tags the instance's choices put in exposure slots are ones the virtual run exposes.
pub open spec fn csel_exposed(ch: spec_fn(nat) -> u8, v: Seq<TEv>, kk: nat) -> bool {
    forall|n: nat|
        2 <= #[trigger] ch(n) < 6 ==> exists|t: nat|
            t < kk && v[t as int] == TEv::Expose(TPtr::Tag(n)) && n < tcount(v, t)
}

/// A state of the `k = 0` instance: no `lost`, no wildcard tree, every code a tag of the
/// allocation's tree.
pub open spec fn ck0_ok(d: XDrv) -> bool {
    &&& !d.s.lost
    &&& d.s.tree_count == 0
    &&& forall|q: int| 0 <= q < d.tags.len() ==> #[trigger] d.tags[q] <= 0xCDu8
}

/// The setting of a path: the `k = 0` instance `tr0` reports at `m`; the plan is the one the
/// proof takes; the instance `trk` (choices `ch`) runs on the path's virtual run up to `m`, with
/// `tr0`'s `W`, `T` and `W` bits, and reports at `m`; the check's choices `chk` agree with it.
pub open spec fn cset6m(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, tr0: Seq<XDrv>, m: nat, plan: spec_fn(nat) -> int,
    ch: spec_fn(nat) -> u8, trk: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8) -> bool {
    let kk = (evs.len() - 1) as nat;
    let v = cvP(evs, lx, lp, rho, plan, d0);
    let e1 = v.take(m as int + 1);
    &&& xinit(d0)
    &&& no_int(evs)
    &&& a5_frames(evs)
    &&& evs.len() > 0
    &&& tree_ok(evs.drop_last())
    &&& m <= kk
    &&& lx_ok(evs, lx, lp)
    &&& forall|i: int| 0 <= i < lx.len() ==> #[trigger] cloop(evs, lx[i])
    &&& forall|i: nat, q: int|
        i < lx.len() && 0 <= q < us(i).len() ==> (#[trigger] us(i)[q]).0 < tcount(evs, lx[
            i as int][0])
    &&& xtrace(ch, e1, trk, codes)
    &&& trk[0] == d0
    &&& forall|q: int| 0 <= q < m ==> #[trigger] codes[q] == WATCHED_OK
    &&& codes[m as int] != WATCHED_OK
    &&& forall|t: int| 0 <= t <= m + 1 && t <= kk ==> #[trigger] cwt(tr0[t], trk[t])
    &&& forall|t: int| 0 <= t <= m + 1 && t <= kk ==> #[trigger] cwbits(tr0[t], trk[t])
    &&& cagree(ch, chk, e1, trk, 0, m as int)
    &&& csel_exposed(ch, v, kk)
    &&& forall|t: int| 0 <= t <= m ==> #[trigger] ck0_ok(tr0[t])
    &&& plan == cplan(evs, tr0, lx, lp, rts, us, rho, ctop(d0), 0, 0, kn0(), CGoal {
        kind: 0u8,
        pos: m,
        t: 0,
    })
}

/// The facts of the setting a step at `q <= m` uses.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cset6m_at(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, tr0: Seq<XDrv>, m: nat, plan: spec_fn(nat) -> int,
    ch: spec_fn(nat) -> u8, trk: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8, q: nat)
    requires
        cset6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk),
        q <= m,
    ensures
        ({
            let kk = (evs.len() - 1) as nat;
            let v = cvP(evs, lx, lp, rho, plan, d0);
            let e1 = v.take(m as int + 1);
            let a = tree_run(v.take(q as int))->Ok_0;
            &&& tree_ok(evs.take(q as int))
            &&& tree_ok(v.take(q as int))
            &&& tsim(a, tree_run(evs.take(q as int))->Ok_0)
            &&& a.count == tcount(evs, q)
            &&& tree_ok(evs.take(kk as int))
            &&& no_int(v)
            &&& no_int(e1)
            &&& a5_frames(e1)
            &&& e1.take(q as int) == v.take(q as int)
            &&& e1.len() == m + 1
            &&& v.len() == evs.len()
            &&& e1[q as int] == v[q as int]
            &&& cctx(a, trk[q as int])
            &&& !trk[q as int].s.lost && trk[q as int].s.tree_count == 0
            &&& xstep(ch, trk[q as int], v[q as int], codes[q as int], trk[q + 1 as int])
            &&& trk[q as int].tags.len() == a.count
        }),
{
    hide(cctx);
    hide(xstep);
    let kk = (evs.len() - 1) as nat;
    let keep = ckeepP(evs, lx, lp, rho, plan, d0);
    let n = (evs.len() + 1) as nat;
    let v = cvP(evs, lx, lp, rho, plan, d0);
    let e1 = v.take(m as int + 1);
    assert(evs.drop_last() =~= evs.take(kk as int));
    lemma_tree_take_ok(evs, q as int, kk as int);
    lemma_tsim_run(evs, keep, n, q as int);
    lemma_cvirt_no_int(evs, keep, n);
    lemma_cvirt_a5(evs, keep, n);
    lemma_no_int_take(v, (m + 1) as int);
    lemma_a5_prefix(v, (m + 1) as nat);
    assert(e1.take(q as int) =~= v.take(q as int));
    lemma_cctx_run(ch, e1, trk, codes, q);
    lemma_nolost_run(ch, e1, trk, codes, q);
    lemma_cctx_get(tree_run(v.take(q as int))->Ok_0, trk[q as int]);
    assert(xstep(ch, trk[q as int], e1[q as int], codes[q as int], trk[q + 1 as int]));
}

/// A position `q` of a part of a path the check runs: in the setting, the check's state `d` is
/// related to the instance there, its exposure slots to the tree, it keeps the head's
/// consistency, and it knows what `kn` says.
pub open spec fn cat6m(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, tr0: Seq<XDrv>, m: nat, plan: spec_fn(nat) -> int,
    ch: spec_fn(nat) -> u8, trk: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8, q: nat,
    d: XDrv, kn: spec_fn(nat) -> bool) -> bool {
    let a = tree_run(cvP(evs, lx, lp, rho, plan, d0).take(q as int))->Ok_0;
    &&& cset6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk)
    &&& q <= m
    &&& crel6(a, trk[q as int], d)
    &&& cE(a, d)
    &&& ckhc(d)
    &&& forall|x: nat| #[trigger] ckn(d, x) == kn(x)
}

// =============================================================================================
// One event
// =============================================================================================

/// What the check knows after one of its steps.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_ckn_step(a: AbsState, dc: XDrv, chk: spec_fn(nat) -> u8, dk: XDrv, ev: TEv,
    rs: bool, code: u8, dk2: XDrv, kn: spec_fn(nat) -> bool)
    requires
        cctx(a, dc),
        crel6(a, dc, dk),
        no_int_ev(ev),
        cstep(chk, dk, ev, rs, code, dk2),
        forall|x: nat| #[trigger] ckn(dk, x) == kn(x),
    ensures
        forall|x: nat| #[trigger] ckn(dk2, x) == kn_ev(kn, ev, rs, dk.tags.len() as nat)(x),
        dk.tags.len() <= dk2.tags.len() <= dk.tags.len() + 1,
        forall|q: int| 0 <= q < dk.tags.len() ==> #[trigger] dk2.tags[q] == dk.tags[q],
{
    hide(crel6);
    hide(cctx);
    hide(kaccess);
    hide(cnew);
    hide(cnb_state);
    hide(cnb_plan);
    hide(cnb_tag);
    hide(cstep);
    hide(cread);
    let n = dk.tags.len() as nat;
    lemma_crel6_get(a, dc, dk, 0);
    lemma_cctx_get(a, dc);
    let k2 = kn_ev(kn, ev, rs, n);
    if ev is Retag {
        let p = ev->Retag_0;
        let g = ev->Retag_1;
        lemma_cstep_retag(chk, dk, p, g, rs, code, dk2);
        let ck = cptag(dk, p, rs);
        let s1k = cread(dk.s, ck, g).1;
        lemma_cnew_parts(chk(n), dk, ck, p, g, s1k);
        assert(ck <= 0xCDu8 || ck == WATCHED_UNKNOWN_TAG) by {
            match p {
                TPtr::Tag(q) => {
                    if q < n && !rs {
                        lemma_crel6_get(a, dc, dk, q);
                        if dk.tags[q as int] != WATCHED_UNKNOWN_TAG {
                            lemma_ccode_known(a, dc, q);
                        }
                    }
                },
                _ => {},
            }
        }
        assert(!s1k.lost && s1k.tree_count == 0) by {
            reveal(cread);
            if g.covers && !new_is_cell(g) {
                lemma_kaccess_keep(dk.s, ck, false, 0);
            }
        }
        if ck == WATCHED_UNKNOWN_TAG {
            lemma_cnb_unknown(s1k, g, chk(n));
        } else {
            lemma_cnb_known6(s1k, ck, g, chk(n));
        }
        // The new tag is known exactly when its parent is, through a pointer not reset.
        let known_parent = match p {
            TPtr::Tag(q) => q < n && kn(q) && !rs,
            _ => false,
        };
        assert((ck != WATCHED_UNKNOWN_TAG) == known_parent) by {
            match p {
                TPtr::Tag(q) => {
                    assert(ckn(dk, q) == kn(q));
                },
                _ => {},
            }
        }
        assert forall|x: nat| #[trigger] ckn(dk2, x) == k2(x) by {
            assert(ckn(dk, x) == kn(x));
            if x < n {
                assert(dk2.tags[x as int] == dk.tags[x as int]);
            }
            if xadds(dk, p, g) {
                assert(dk2.tags.len() == n + 1);
                if x == n {
                    assert(dk2.tags[x as int] == cnb_tag(s1k, ck, g, chk(n)));
                }
            } else {
                assert(dk2.tags.len() == n);
                assert(!known_parent) by {
                    match p {
                        TPtr::Tag(q) => {},
                        TPtr::Int => {},
                        TPtr::Unknown => {},
                    }
                }
            }
        }
    } else {
        reveal(cstep);
        lemma_cstep_plain(chk, dk, ev, rs, code, dk2);
        assert(dk2.tags == dk.tags);
        assert forall|x: nat| #[trigger] ckn(dk2, x) == k2(x) by {
            assert(ckn(dk, x) == kn(x));
        }
    }
}

/// A retag's plan with a choice that is no exposure slot fills none.
pub proof fn lemma_cnoe_choice(s1: KState, c: u8, g: Retag, chn: u8)
    requires
        !(2 <= chn < 6),
    ensures
        cnoe(cnb_plan(s1, c, g, chn)),
{
    reveal(knb_plan);
}

/// An exposure the path does not see, at an event the virtual run replaces by nothing: the check
/// exposes through the unknown tag, which is always possible and changes no slot.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_cev6m_mixed(evs: Seq<TEv>, rho: spec_fn(nat) -> bool, ch: spec_fn(nat) -> u8,
    chk: spec_fn(nat) -> u8, a: AbsState, dc: XDrv, dc2: XDrv, cq: u8, nn: nat, q: nat, d: XDrv,
    kn: spec_fn(nat) -> bool)
    requires
        cctx(a, dc),
        crel6(a, dc, d),
        cE(a, d),
        ckhc(d),
        forall|x: nat| #[trigger] ckn(d, x) == kn(x),
        q < evs.len(),
        evs[q as int] is Expose,
        no_int_ev(evs[q as int]),
        !cvis(evs, rho, kn, q),
        nn >= dc.tags.len(),
        xstep(ch, dc, TEv::EndProt(nn), cq, dc2),
    ensures
        ({
            let r = cnext_st(chk, d, evs[q as int], rho(q));
            &&& cstep(chk, d, evs[q as int], rho(q), r.0, r.1)
            &&& r.0 == WATCHED_OK
            &&& cq == WATCHED_OK
            &&& dc2 == dc
            &&& crel6(a, dc, r.1)
            &&& cE(a, r.1)
            &&& ckhc(r.1)
            &&& forall|x: nat| #[trigger] ckn(r.1, x) == kn_ev(kn, evs[q as int], rho(q), tcount(evs,
                q))(x)
            &&& r.1.tags == d.tags
        }),
{
    hide(crel6);
    hide(cctx);
    hide(cE);
    hide(ckhc);
    hide(cnext_st);
    hide(cstep);
    let ev = evs[q as int];
    let rt = rho(q);
    let p = ev->Expose_0;
    let dr = if rt {
        creset(d, ev)
    } else {
        d
    };
    lemma_crel6_get(a, dc, d, 0);
    lemma_creset_parts(d, ev, p);
    assert(cq == WATCHED_OK && dc2 == dc);
    assert(xtag(dr, p) == WATCHED_UNKNOWN_TAG) by {
        match p {
            TPtr::Tag(pq) => {
                if pq < d.tags.len() && !rt {
                    assert(!kn(pq));
                    assert(!ckn(d, pq));
                    assert(dr == d);
                } else if pq < d.tags.len() {
                    assert(cptag(d, p, true) == WATCHED_UNKNOWN_TAG);
                } else {
                    assert(dr.tags.len() == d.tags.len());
                }
            },
            TPtr::Unknown => {},
            TPtr::Int => {
                assert(false);
            },
        }
    }
    assert(cptag(d, p, rt) == WATCHED_UNKNOWN_TAG);
    let s2 = kexpose(d.s, WATCHED_UNKNOWN_TAG, true).1;
    assert(s2 == KState { unknown_exposed: true, ..d.s });
    let r = cnext_st(chk, d, ev, rt);
    assert(xfeasible(dr, ev));
    assert(cstep(chk, d, ev, rt, r.0, r.1)) by {
        reveal(cstep);
        reveal(cnext_st);
    }
    lemma_cstep_plain(chk, d, ev, rt, r.0, r.1);
    assert(r.1 == XDrv { s: s2, ..d });
    lemma_csim_mixed6(a, dc, d);
    lemma_ce_expose_unknown(a, d);
    assert(ckhc(r.1)) by {
        reveal(ckhc);
        assert forall|j: int| 0 <= j < 6 implies #[trigger] kslot(s2, j) == kslot(d.s, j) by {}
    }
    let k2 = kn_ev(kn, ev, rt, tcount(evs, q));
    assert forall|x: nat| #[trigger] ckn(r.1, x) == k2(x) by {
        assert(ckn(d, x) == kn(x));
    }
}

/// An event the virtual run keeps is possible for the check.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_cev6m_feas(evs: Seq<TEv>, rho: spec_fn(nat) -> bool, ch: spec_fn(nat) -> u8,
    chk: spec_fn(nat) -> u8, a: AbsState, dc: XDrv, dc2: XDrv, cq: u8, q: nat, d: XDrv,
    kn: spec_fn(nat) -> bool)
    requires
        cctx(a, dc),
        crel6(a, dc, d),
        forall|x: nat| #[trigger] ckn(d, x) == kn(x),
        q < evs.len(),
        evs[q as int] is Expose ==> cvis(evs, rho, kn, q),
        xstep(ch, dc, evs[q as int], cq, dc2),
    ensures
        ({
            let r = cnext_st(chk, d, evs[q as int], rho(q));
            &&& cstep(chk, d, evs[q as int], rho(q), r.0, r.1)
            &&& evs[q as int] is Expose ==> cptag(d, evs[q as int]->Expose_0, rho(q)) == xtag(dc,
                evs[q as int]->Expose_0)
        }),
{
    hide(crel6);
    hide(cctx);
    hide(kexpose);
    hide(cnext_st);
    hide(cstep);
    hide(xstep);
    let ev = evs[q as int];
    let rt = rho(q);
    let r = cnext_st(chk, d, ev, rt);
    let dr = if rt {
        creset(d, ev)
    } else {
        d
    };
    if ev is Expose {
        let p = ev->Expose_0;
        let pq = p->Tag_0;
        assert(kn(pq) && !rt);
        assert(ckn(d, pq));
        lemma_crel6_get(a, dc, d, pq);
        assert(cptag(d, p, rt) == xtag(dc, p));
        lemma_kexpose_feas6(a, dc, d, xtag(dc, p));
        assert(kexpose(dc.s, xtag(dc, p), true).0) by {
            reveal(xstep);
        }
        assert(xfeasible(dr, ev));
    }
    assert(cstep(chk, d, ev, rt, r.0, r.1)) by {
        reveal(cstep);
        reveal(cnext_st);
    }
}

/// A retag through a pointer the check does not know fills no exposure slot of the instance,
/// when the instance's choice for its new tag is none.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cev6m_cnoe(ch: spec_fn(nat) -> u8, a: AbsState, dc: XDrv, d: XDrv, ev: TEv,
    rs: bool)
    requires
        cctx(a, dc),
        !dc.s.lost && dc.s.tree_count == 0,
        ev is Retag,
        cptag(d, ev->Retag_0, rs) == WATCHED_UNKNOWN_TAG,
        !(ev->Retag_0 is Int),
        xadds(dc, ev->Retag_0, ev->Retag_1) ==> !(2 <= ch(dc.tags.len() as nat) < 6),
    ensures
        cnoe(cnb_plan(cread(dc.s, xtag(dc, ev->Retag_0), ev->Retag_1).1, xtag(dc, ev->Retag_0),
            ev->Retag_1, ch(dc.tags.len() as nat))),
{
    hide(cctx);
    hide(kaccess);
    let p = ev->Retag_0;
    let g = ev->Retag_1;
    let n = dc.tags.len() as nat;
    lemma_cctx_get(a, dc);
    if xadds(dc, p, g) {
        lemma_cnoe_choice(cread(dc.s, xtag(dc, p), g).1, xtag(dc, p), g, ch(n));
    } else {
        // The instance does not know the parent either: its retag fills no slot.
        let c = xtag(dc, p);
        assert(c == WATCHED_UNKNOWN_TAG);
        let s1 = cread(dc.s, c, g).1;
        assert(!s1.lost && s1.tree_count == 0) by {
            if g.covers && !new_is_cell(g) {
                lemma_kaccess_keep(dc.s, c, false, 0);
            }
        }
        lemma_cnb_unknown(s1, g, ch(n));
    }
}

/// An event the virtual run keeps: the check's step is possible, its `OK` gives the instance's,
/// and, when the step continues (`go`), the relations hold after it.
#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
pub proof fn lemma_cev6m_plain(evs: Seq<TEv>, rho: spec_fn(nat) -> bool, ch: spec_fn(nat) -> u8,
    chk: spec_fn(nat) -> u8, a: AbsState, dc: XDrv, dc2: XDrv, cq: u8, q: nat, d: XDrv,
    kn: spec_fn(nat) -> bool, go: bool, pend: u8)
    requires
        cctx(a, dc),
        !dc.s.lost && dc.s.tree_count == 0,
        crel6(a, dc, d),
        cE(a, d),
        ckhc(d),
        forall|x: nat| #[trigger] ckn(d, x) == kn(x),
        q < evs.len(),
        no_int_ev(evs[q as int]),
        evs[q as int] is Expose ==> cvis(evs, rho, kn, q),
        xstep(ch, dc, evs[q as int], cq, dc2),
        evs[q as int] is Retag && cptag(d, evs[q as int]->Retag_0, rho(q)) == WATCHED_UNKNOWN_TAG
            && xadds(dc, evs[q as int]->Retag_0, evs[q as int]->Retag_1) ==> !(2 <= ch(
            dc.tags.len() as nat) < 6),
        go ==> cagree_at(ch, chk, evs[q as int], dc) && xprel(a, dc, pend) && kall_raw_ok(dc2.s)
            && tree_step(a, evs[q as int]) is Ok,
    ensures
        ({
            let r = cnext_st(chk, d, evs[q as int], rho(q));
            &&& cstep(chk, d, evs[q as int], rho(q), r.0, r.1)
            &&& r.0 == WATCHED_OK ==> cq == WATCHED_OK
            &&& r.0 == WATCHED_OK && go ==> {
                &&& crel6(tree_step(a, evs[q as int])->Ok_0, dc2, r.1)
                &&& cE(tree_step(a, evs[q as int])->Ok_0, r.1)
                &&& ckhc(r.1)
                &&& forall|x: nat| #[trigger] ckn(r.1, x) == kn_ev(kn, evs[q as int], rho(q),
                    d.tags.len() as nat)(x)
            }
        }),
{
    hide(crel6);
    hide(cctx);
    hide(kexpose);
    hide(cev_pre6);
    hide(cev_pre_code6);
    hide(cnext_st);
    hide(cstep);
    hide(cE);
    hide(ckhc);
    hide(xstep);
    hide(cagree_at);
    hide(cnoe);
    hide(cnb_plan);
    hide(cread);
    let ev = evs[q as int];
    let rt = rho(q);
    let r = cnext_st(chk, d, ev, rt);
    lemma_cev6m_feas(evs, rho, ch, chk, a, dc, dc2, cq, q, d, kn);
    if ev is Retag && cptag(d, ev->Retag_0, rt) == WATCHED_UNKNOWN_TAG {
        lemma_cev6m_cnoe(ch, a, dc, d, ev, rt);
    }
    if r.0 == WATCHED_OK {
        assert(cev_pre_code6(ch, chk, a, dc, d, ev, rt, cq, dc2, r.0, r.1)) by {
            reveal(cev_pre_code6);
        }
        lemma_csim_code6(ch, chk, a, dc, d, ev, rt, cq, dc2, r.0, r.1);
        if go {
            assert(cev_pre6(ch, chk, a, dc, d, ev, rt, cq, dc2, r.0, r.1)) by {
                reveal(cev_pre6);
                reveal(cev_pre_code6);
                reveal(cagree_at);
            }
            lemma_cstep_all6(ch, chk, a, dc, d, ev, rt, cq, dc2, r.0, r.1, pend);
            lemma_ckn_step(a, dc, chk, d, ev, rt, r.0, r.1, kn);
        }
    }
}

/// A step of the check keeps the codes of the tags it had.
pub proof fn lemma_cstep_tags(chk: spec_fn(nat) -> u8, d: XDrv, ev: TEv, rs: bool, code: u8,
    d2: XDrv)
    requires
        cstep(chk, d, ev, rs, code, d2),
    ensures
        d.tags.len() <= d2.tags.len(),
        forall|x: int| 0 <= x < d.tags.len() ==> #[trigger] d2.tags[x] == d.tags[x],
{
    hide(cstep);
    hide(knb_state);
    hide(knb_plan);
    hide(knb_tag);
    hide(cnew);
    if ev is Retag {
        lemma_cstep_retag(chk, d, ev->Retag_0, ev->Retag_1, rs, code, d2);
        let ck = cptag(d, ev->Retag_0, rs);
        lemma_cnew_parts(chk(d.tags.len() as nat), d, ck, ev->Retag_0, ev->Retag_1, cread(d.s, ck,
            ev->Retag_1).1);
    } else {
        lemma_cstep_plain(chk, d, ev, rs, code, d2);
    }
}

/// One event of a part of the path the check runs, at `q <= m`, which the path sees exactly when
/// the virtual run keeps it: the check's step is possible, its `OK` gives the instance's, it
/// reports at `m`, and, before `m`, its `OK` keeps the facts of the position.
#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
pub proof fn lemma_cev6m(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, tr0: Seq<XDrv>, m: nat, plan: spec_fn(nat) -> int,
    ch: spec_fn(nat) -> u8, trk: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8, q: nat,
    d: XDrv, kn: spec_fn(nat) -> bool)
    requires
        cat6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, q, d, kn),
        ckeepP(evs, lx, lp, rho, plan, d0)(q as int) == cvis(evs, rho, kn, q),
        evs[q as int] is Retag && cptag(d, evs[q as int]->Retag_0, rho(q)) == WATCHED_UNKNOWN_TAG
            && xadds(trk[q as int], evs[q as int]->Retag_0, evs[q as int]->Retag_1) ==> !(2 <= ch(
            trk[q as int].tags.len() as nat) < 6),
    ensures
        ({
            let r = cnext_st(chk, d, evs[q as int], rho(q));
            &&& cstep(chk, d, evs[q as int], rho(q), r.0, r.1)
            &&& r.0 == WATCHED_OK ==> codes[q as int] == WATCHED_OK
            &&& q == m ==> r.0 != WATCHED_OK
            &&& r.0 == WATCHED_OK && q < m ==> cat6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch,
                trk, codes, chk, (q + 1) as nat, r.1, kn_ev(kn, evs[q as int], rho(q), tcount(evs,
                q)))
            &&& d.tags.len() <= r.1.tags.len()
            &&& forall|x: int| 0 <= x < d.tags.len() ==> #[trigger] r.1.tags[x] == d.tags[x]
        }),
{
    hide(crel6);
    hide(cctx);
    hide(kexpose);
    hide(cnext_st);
    hide(cstep);
    hide(cE);
    hide(ckhc);
    hide(cset6m);
    hide(xstep);
    hide(csel_exposed);
    hide(ckw);
    hide(cvis);
    let keep = ckeepP(evs, lx, lp, rho, plan, d0);
    let nn = (evs.len() + 1) as nat;
    let kk = (evs.len() - 1) as nat;
    let v = cvP(evs, lx, lp, rho, plan, d0);
    let e1 = v.take(m as int + 1);
    let a = tree_run(v.take(q as int))->Ok_0;
    let dc = trk[q as int];
    let ev = evs[q as int];
    let rt = rho(q);
    lemma_cset6m_at(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, q);
    assert(xtrace(ch, e1, trk, codes) && cagree(ch, chk, e1, trk, 0, m as int) && codes[m as int]
        != WATCHED_OK && (forall|qq: int| 0 <= qq < m ==> #[trigger] codes[qq] == WATCHED_OK)
        && m <= kk && no_int(evs) && evs.len() > 0) by {
        reveal(cset6m);
    }
    assert(no_int_ev(ev));
    assert(v[q as int] == (if ev is Expose && !keep(q as int) {
        TEv::EndProt(nn)
    } else {
        ev
    }));
    let r = cnext_st(chk, d, ev, rt);
    if ev is Expose && !keep(q as int) {
        assert(nn >= dc.tags.len()) by {
            lemma_count_bound(evs.take(q as int));
        }
        lemma_cev6m_mixed(evs, rho, ch, chk, a, dc, trk[q + 1 as int], codes[q as int], nn, q, d,
            kn);
        if q == m {
            assert(false);
        }
        if q < m {
            lemma_cset6m_at(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, (q
                + 1) as nat);
            let cur = v.take(q as int + 1);
            assert(cur.drop_last() =~= v.take(q as int));
            assert(cur.last() == v[q as int]);
            lemma_tree_noop(a, nn);
            assert(tree_run(cur)->Ok_0 == a);
            reveal(cset6m);
        }
    } else {
        assert(v[q as int] == ev);
        let go = r.0 == WATCHED_OK && q < m;
        let pend = if go {
            theorem_kperm(ch, e1, trk, codes, q)
        } else {
            0u8
        };
        if go {
            lemma_cset6m_at(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, (q
                + 1) as nat);
            lemma_kraw_ok_run(ch, e1, trk, codes, (q + 1) as nat);
            let cur = v.take(q as int + 1);
            assert(cur.drop_last() =~= v.take(q as int));
            assert(cur.last() == ev);
            assert(tree_run(cur) == tree_step(a, ev));
            assert(cagree_at(ch, chk, ev, dc)) by {
                reveal(cset6m);
                assert(e1[q as int] == ev);
            }
        }
        assert(d.tags.len() == tcount(evs, q)) by {
            lemma_crel6_get(a, dc, d, 0);
        }
        lemma_cev6m_plain(evs, rho, ch, chk, a, dc, trk[q + 1 as int], codes[q as int], q, d, kn,
            go, pend);
        if q == m && r.0 == WATCHED_OK {
            assert(false);
        }
        if go {
            reveal(cset6m);
        }
    }
    lemma_cstep_tags(chk, d, ev, rt, r.0, r.1);
}

} // verus!
