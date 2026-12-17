// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Several loops and nested loops with exposure slots, as CBMC runs the check: the base passes.
//!
//! A base pass of a loop execution the path enters at a head `h >= 1` runs the first iteration,
//! which the path's virtual run treats as an iteration the path skips: it keeps none of its
//! exposures, and theorem 19's instance on it gives no exposure slot to a tag created there
//! (`lemma_cregion6`). So the instance's exposure slots stay as they were at the entry
//! (`lemma_cestill6b`), and the base pass runs against the same instance as the rest of the path.
//! The base pass sees exposures the virtual run does not keep; after a loop head they change
//! only the exposure bookkeeping (`cnext_w`). The check's state in a base pass is therefore
//! related to a shadow state (`xbx`), the check's run with every exposure through the unknown
//! tag (`crho_x`), which is a position of theorem 26's paths (`cat6m`) along the whole base pass
//! (`lemma_cev6b`, `lemma_cseg6b`).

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
use crate::watched_kloops6::*;
use crate::watched_kpath6::*;
use crate::watched_kinst6::*;
use crate::watched_kmulti6::*;
use crate::watched_kmulti6s::*;
use crate::watched_kmulti6r::*;
use crate::watched_kbook::*;
use crate::watched_kdfccm::cbasek_ok;

verus! {

// =============================================================================================
// The region a base pass runs in
// =============================================================================================

/// From a loop execution's entry `b` to the head `ls[h]` the plan picks, the path's virtual run
/// keeps no exposure, and theorem 19's instance on it gives no tag created there an exposure
/// slot: the path never knows such a tag, so it never sees it exposed (theorem 26's argument
/// for the iterations a path skips).
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
pub proof fn lemma_cregion6(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, tr0: Seq<XDrv>, m: nat, plan: spec_fn(nat) -> int,
    ch: spec_fn(nat) -> u8, trk: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8, cw: CCtx,
    i: nat, p: nat, kn: spec_fn(nat) -> bool, h: int)
    requires
        cset6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk),
        i < lx.len(),
        cin(lp, i as int, cw),
        p <= lx[i as int][0],
        0 <= h < lx[i as int].len(),
        plan(i) == h,
        lx[i as int][h] <= m,
        forall|t: nat|
            p <= t < evs.len() ==> #[trigger] ckp(ckeepP(evs, lx, lp, rho, plan, d0), t) == ckw(evs,
                lx, lp, rho, plan, cw, i, p, kn, t),
    ensures
        ({
            let b = lx[i as int][0];
            let l = lx[i as int][h];
            let keep = ckeepP(evs, lx, lp, rho, plan, d0);
            let e1 = cvP(evs, lx, lp, rho, plan, d0).take(m as int + 1);
            &&& forall|q: nat| b <= q < l ==> !#[trigger] ckp(keep, q)
            &&& forall|q: int| b <= q < l ==> !(#[trigger] e1[q] is Expose)
            &&& forall|q: int|
                b <= q < l && #[trigger] e1[q] is Retag && xadds(trk[q], e1[q]->Retag_0,
                    e1[q]->Retag_1) ==> !(2 <= ch(trk[q].tags.len() as nat) < 6)
        }),
{
    hide(cset6m);
    hide(kn_run);
    hide(cvis);
    hide(xstep);
    let keep = ckeepP(evs, lx, lp, rho, plan, d0);
    let ls = lx[i as int];
    let b = ls[0];
    let l = ls[h];
    let kk = (evs.len() - 1) as nat;
    let nn = (evs.len() + 1) as nat;
    let v = cvP(evs, lx, lp, rho, plan, d0);
    let e1 = v.take(m as int + 1);
    assert(lx_ok(evs, lx, lp) && tree_ok(evs.drop_last()) && evs.len() > 0 && m <= kk && xtrace(ch,
        e1, trk, codes) && csel_exposed(ch, v, kk) && no_int(evs)) by {
        reveal(cset6m);
    }
    assert(evs.drop_last() =~= evs.take(kk as int));
    assert(cheads(evs, ls));
    assert(b <= l) by {
        if h > 0 {
            assert(ls[0] < ls[h]);
        }
    }
    lemma_cset6m_at(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, l);
    lemma_cvirt_no_int(evs, keep, nn);
    lemma_no_int_take(v, (m + 1) as int);
    // No exposure kept in `b..l`.
    assert forall|q: nat| b <= q < l implies !#[trigger] ckp(keep, q) by {
        if ckp(keep, q) {
            assert(ckw(evs, lx, lp, rho, plan, cw, i, p, kn, q));
            assert(false);
        }
    }
    assert forall|q: int| b <= q < l implies !(#[trigger] e1[q] is Expose) by {
        assert(e1[q] == v[q]);
        if evs[q] is Expose && keep(q) {
            assert(ckp(keep, q as nat));
            assert(false);
        }
    }
    // No exposure slot for a tag created in `b..l`.
    assert forall|q: int|
        b <= q < l && #[trigger] e1[q] is Retag && xadds(trk[q], e1[q]->Retag_0, e1[q]->Retag_1)
            implies !(2 <= ch(trk[q].tags.len() as nat) < 6) by {
        lemma_cset6m_at(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, q as nat);
        let n = trk[q].tags.len() as nat;
        assert(n == tcount(evs, q as nat));
        assert(e1[q] == evs[q]);
        if 2 <= ch(n) < 6 {
            let t2 = choose|t: nat|
                t < kk && v[t as int] == TEv::Expose(TPtr::Tag(n)) && n < tcount(v, t);
            lemma_tsim_run(evs, keep, nn, t2 as int);
            lemma_tree_take_ok(evs, t2 as int, kk as int);
            assert(evs[t2 as int] is Expose && keep(t2 as int));
            assert(evs[t2 as int] == TEv::Expose(TPtr::Tag(n)));
            assert(ckp(keep, t2));
            lemma_tree_take_ok(evs, q, kk as int);
            lemma_tree_take_ok(evs, q + 1, kk as int);
            if t2 <= q {
                lemma_count_grows(evs, t2 as int, q);
                assert(false);
            }
            lemma_count_grows(evs, b as int, q);
            assert(no_int_ev(evs[q]));
            assert(evs[q]->Retag_0 is Tag);
            lemma_retag_adds(evs, q as nat);
            lemma_tree_take_ok(evs, l as int, kk as int);
            lemma_count_grows(evs, q + 1, l as int);
            assert(ckw(evs, lx, lp, rho, plan, cw, i, p, kn, t2));
            if t2 < l {
                assert(false);
            }
            let knb = kn_run(evs, rho, p, b, kn);
            let knh = kn_head(knb, tcount(evs, b));
            if h + 1 < ls.len() {
                lemma_ckw_known(evs, lx, lp, rho, plan, CCtx { id: i as int, it: h, snap: cw.snap },
                    (i + 1) as nat, l, knh, t2);
            } else {
                lemma_ckw_known(evs, lx, lp, rho, plan, cw, (i + 1) as nat, l, knh, t2);
            }
            assert(false);
        }
    }
}

/// Between `b` and `l`, where the virtual run keeps no exposure and the instance gives no tag
/// an exposure slot, the instance's exposure slots stay as they are.
#[verifier::spinoff_prover]
pub proof fn lemma_cestill6b(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, tr0: Seq<XDrv>, m: nat, plan: spec_fn(nat) -> int,
    ch: spec_fn(nat) -> u8, trk: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8, b: nat,
    l: nat)
    requires
        cset6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk),
        b <= l <= m,
        ({
            let e1 = cvP(evs, lx, lp, rho, plan, d0).take(m as int + 1);
            &&& forall|q: int| b <= q < l ==> !(#[trigger] e1[q] is Expose)
            &&& forall|q: int|
                b <= q < l && #[trigger] e1[q] is Retag && xadds(trk[q], e1[q]->Retag_0,
                    e1[q]->Retag_1) ==> !(2 <= ch(trk[q].tags.len() as nat) < 6)
        }),
    ensures
        cestill(trk, b, l),
{
    hide(cset6m);
    let v = cvP(evs, lx, lp, rho, plan, d0);
    let e1 = v.take(m as int + 1);
    let kk = (evs.len() - 1) as nat;
    let keep = ckeepP(evs, lx, lp, rho, plan, d0);
    let nn = (evs.len() + 1) as nat;
    assert(xtrace(ch, e1, trk, codes) && no_int(evs) && m <= kk && tree_ok(evs.drop_last())
        && evs.len() > 0) by {
        reveal(cset6m);
    }
    lemma_cset6m_at(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, l);
    lemma_cvirt_no_int(evs, keep, nn);
    lemma_no_int_take(v, (m + 1) as int);
    assert(e1.take(l as int) == v.take(l as int));
    assert forall|j: int| 2 <= j < 6 implies ekeep(#[trigger] kslot(trk[b as int].s, j), kslot(
        trk[l as int].s, j)) && (kslot(trk[b as int].s, j).chosen ==> trk[l as int].hold[j]
        == trk[b as int].hold[j]) by {
        lemma_still_keep(ch, e1, trk, codes, b as int, l as int, j);
    }
}

// =============================================================================================
// One event of a base pass
// =============================================================================================

/// The shadow's resets: every exposure through the unknown tag.
pub open spec fn crho_x(evs: Seq<TEv>, rho: spec_fn(nat) -> bool) -> spec_fn(nat) -> bool {
    |t: nat| rho(t) || (t < evs.len() && evs[t as int] is Expose)
}

/// `xbx` is symmetric and transitive.
pub proof fn lemma_xbx_sym_trans(d1: XDrv, d2: XDrv, d3: XDrv)
    ensures
        xbx(d1, d2) ==> xbx(d2, d1),
        xbx(d1, d2) && xbx(d2, d3) ==> xbx(d1, d3),
{
}

/// A position's state has no wildcard tree and no tag of a pointer created from an integer.
pub proof fn lemma_cat6m_noexp(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, tr0: Seq<XDrv>, m: nat, plan: spec_fn(nat) -> int,
    ch: spec_fn(nat) -> u8, trk: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8, q: nat,
    d: XDrv, kn: spec_fn(nat) -> bool)
    requires
        cat6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, q, d, kn),
    ensures
        cnoexp_tags(d),
        d.s.tree_count == 0,
{
    hide(cset6m);
    hide(crel6);
    let a = tree_run(cvP(evs, lx, lp, rho, plan, d0).take(q as int))->Ok_0;
    assert(cset6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk) && q <= m
        && crel6(a, trk[q as int], d)) by {
        reveal(cat6m);
    }
    lemma_cset6m_at(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, q);
    assert(xrel(a, trk[q as int])) by {
        reveal(cctx);
    }
    assert(trk[q as int].tags.len() == a.count);
    assert forall|x: int| 0 <= x < d.tags.len() implies #[trigger] d.tags[x]
        != WATCHED_EXPOSED_TAG by {
        reveal(crel6);
        assert(d.tags[x] == trk[q as int].tags[x] || d.tags[x] == WATCHED_UNKNOWN_TAG);
        if d.tags[x] == trk[q as int].tags[x] {
            assert(xtag_ok(a, trk[q as int], x as nat)) by {
                reveal(xstr);
            }
        }
    }
    assert(d.s.tree_count == 0) by {
        reveal(crel6);
    }
}

/// One event of a base pass, at `q < m` in the region where the virtual run keeps no exposure and
/// the instance fills no exposure slot: the check's step and the shadow's (with the exposure
/// through the unknown tag) have the same verdict, an exposure's `OK`; after an `OK`, the
/// shadow's state is a position of theorem 26's paths, and the check's is related to it.
#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
pub proof fn lemma_cev6b(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, tr0: Seq<XDrv>, m: nat, plan: spec_fn(nat) -> int,
    ch: spec_fn(nat) -> u8, trk: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8, q: nat,
    d: XDrv, ds: XDrv, kn: spec_fn(nat) -> bool)
    requires
        cat6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, q, ds, kn),
        xbx(d, ds),
        q < m,
        !ckp(ckeepP(evs, lx, lp, rho, plan, d0), q),
        ({
            let e1 = cvP(evs, lx, lp, rho, plan, d0).take(m as int + 1);
            e1[q as int] is Retag && xadds(trk[q as int], e1[q as int]->Retag_0,
                e1[q as int]->Retag_1) ==> !(2 <= ch(trk[q as int].tags.len() as nat) < 6)
        }),
    ensures
        ({
            let ev = evs[q as int];
            let r = cnext_w(chk, d, ev, rho(q));
            let rs = cnext_st(chk, ds, ev, crho_x(evs, rho)(q));
            &&& r.0 == rs.0
            &&& cstep(chk, ds, ev, crho_x(evs, rho)(q), rs.0, rs.1)
            &&& r.0 == WATCHED_OK ==> cat6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk,
                codes, chk, (q + 1) as nat, rs.1, kn_ev(kn, ev, crho_x(evs, rho)(q), tcount(evs, q)))
            &&& xbx(r.1, rs.1)
            &&& ds.tags.len() <= rs.1.tags.len()
            &&& forall|x: int| 0 <= x < ds.tags.len() ==> #[trigger] rs.1.tags[x] == ds.tags[x]
        }),
{
    hide(crel6);
    hide(cctx);
    hide(kexpose);
    hide(cnext_st);
    hide(cnext_w);
    hide(cstep);
    hide(cE);
    hide(ckhc);
    hide(cset6m);
    hide(xstep);
    hide(csel_exposed);
    hide(ckw);
    hide(cvis);
    hide(xbx);
    let keep = ckeepP(evs, lx, lp, rho, plan, d0);
    let nn = (evs.len() + 1) as nat;
    let kk = (evs.len() - 1) as nat;
    let v = cvP(evs, lx, lp, rho, plan, d0);
    let e1 = v.take(m as int + 1);
    let a = tree_run(v.take(q as int))->Ok_0;
    let dc = trk[q as int];
    let ev = evs[q as int];
    let rx = crho_x(evs, rho);
    lemma_cset6m_at(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, q);
    assert(no_int(evs) && m <= kk && evs.len() > 0) by {
        reveal(cset6m);
    }
    assert(no_int_ev(ev));
    assert(v[q as int] == (if ev is Expose && !keep(q as int) {
        TEv::EndProt(nn)
    } else {
        ev
    }));
    lemma_cat6m_noexp(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, q, ds, kn);
    assert(cnoexp_tags(d) && d.s.tree_count == 0) by {
        reveal(xbx);
    }
    let r = cnext_w(chk, d, ev, rho(q));
    let rs = cnext_st(chk, ds, ev, rx(q));
    if ev is Expose {
        assert(rx(q));
        assert(!cvis(evs, rx, kn, q)) by {
            reveal(cvis);
        }
        assert(cat6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, q, ds, kn)
            && crel6(a, dc, ds) && cE(a, ds) && ckhc(ds) && forall|x: nat| #[trigger] ckn(ds, x)
            == kn(x)) by {
            reveal(cat6m);
        }
        assert(nn >= dc.tags.len()) by {
            lemma_count_bound(evs.take(q as int));
        }
        lemma_cev6m_mixed(evs, rx, ch, chk, a, dc, trk[q + 1 as int], codes[q as int], nn, q, ds,
            kn);
        lemma_cset6m_at(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, (q
            + 1) as nat);
        let cur = v.take(q as int + 1);
        assert(cur.drop_last() =~= v.take(q as int));
        assert(cur.last() == v[q as int]);
        lemma_tree_noop(a, nn);
        assert(tree_run(cur)->Ok_0 == a);
        assert(cat6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, (q
            + 1) as nat, rs.1, kn_ev(kn, ev, rx(q), tcount(evs, q)))) by {
            reveal(cat6m);
            reveal(cset6m);
        }
        // The two steps change only the exposure bookkeeping.
        lemma_cnext_w(chk, d, ev, rho(q));
        lemma_cnext_w(chk, ds, ev, rx(q));
        assert(cnext_w(chk, ds, ev, rx(q)) == rs) by {
            reveal(cnext_w);
            reveal(cnext_st);
            reveal(kexpose);
            reveal(cstep);
        }
        lemma_xbx_sym_trans(r.1, d, ds);
        lemma_xbx_sym_trans(rs.1, ds, d);
        lemma_xbx_sym_trans(r.1, ds, rs.1);
        lemma_xbx_sym_trans(ds, rs.1, rs.1);
        assert(xbx(r.1, rs.1)) by {
            assert(xbx(r.1, ds));
            assert(xbx(ds, rs.1));
        }
    } else {
        assert(rx(q) == rho(q));
        assert(keep(q as int) == cvis(evs, rho, kn, q)) by {
            reveal(cvis);
            assert(!ckp(keep, q));
        }
        assert(e1[q as int] == ev);
        lemma_cev6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, q, ds, kn);
        lemma_cnext_w(chk, d, ev, rho(q));
        lemma_cnext_bx(chk, d, ds, ev, rho(q));
    }
}

// =============================================================================================
// A segment of a base pass
// =============================================================================================

/// A run after a loop's head (`crun_w`) reads its resets only up to its length.
pub proof fn lemma_crun_w_prefix(chk: spec_fn(nat) -> u8, evs: Seq<TEv>, p: int, rs: Seq<bool>,
    rs2: Seq<bool>, d: XDrv, k: nat)
    requires
        k <= rs.len(),
        k <= rs2.len(),
        forall|q: int| 0 <= q < k ==> rs[q] == rs2[q],
    ensures
        crun_w(chk, evs, p, rs, d, k) == crun_w(chk, evs, p, rs2, d, k),
    decreases k,
{
    if k > 0 {
        lemma_crun_w_prefix(chk, evs, p, rs, rs2, d, (k - 1) as nat);
    }
}

/// The state and the verdict of the step at `u` of a base pass from `d` at `p`.
pub proof fn lemma_cst_w_step(chk: spec_fn(nat) -> u8, evs: Seq<TEv>, rho: spec_fn(nat) -> bool,
    p: nat, u: nat, d: XDrv)
    requires
        p <= u,
    ensures
        cst_w(chk, evs, rho, p, u + 1, d) == cnext_w(chk, cst_w(chk, evs, rho, p, u, d),
            evs[u as int], rho(u)).1,
        ccode_w(chk, evs, rho, p, u, d) == cnext_w(chk, cst_w(chk, evs, rho, p, u, d),
            evs[u as int], rho(u)).0,
{
    hide(cnext_w);
    let rs1 = crs(rho, p, (u + 1 - p) as nat);
    let rs0 = crs(rho, p, (u - p) as nat);
    lemma_crs_prefix(rho, p, (u - p) as nat, (u + 1 - p) as nat);
    lemma_crun_w_prefix(chk, evs, p as int, rs0, rs1, d, (u - p) as nat);
    assert(rs1[(u - p) as int] == rho(u));
    assert(p + (u + 1 - p) - 1 == u);
}

/// The part of a base pass from `p` to `sb`: the virtual run keeps no exposure there, and the
/// instance fills no exposure slot.
pub open spec fn cregion(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rho: spec_fn(nat) -> bool, plan: spec_fn(nat) -> int, ch: spec_fn(nat) -> u8, trk: Seq<XDrv>,
    m: nat, p: nat, sb: nat) -> bool {
    let keep = ckeepP(evs, lx, lp, rho, plan, d0);
    let e1 = cvP(evs, lx, lp, rho, plan, d0).take(m as int + 1);
    &&& p <= sb <= m
    &&& forall|q: nat| p <= q < sb ==> !#[trigger] ckp(keep, q)
    &&& forall|q: int|
        p <= q < sb && #[trigger] e1[q] is Retag && xadds(trk[q], e1[q]->Retag_0, e1[q]->Retag_1)
            ==> !(2 <= ch(trk[q].tags.len() as nat) < 6)
}

/// A segment of a base pass from `d` at `p`, in a region, with its shadow `ds`: it reports
/// before `e`, or the shadow's state at `e` is a position of theorem 26's paths and the check's
/// is related to it.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_cseg6b(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, tr0: Seq<XDrv>, m: nat, plan: spec_fn(nat) -> int,
    ch: spec_fn(nat) -> u8, trk: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8, p: nat,
    e: nat, sb: nat, d: XDrv, ds: XDrv, kn: spec_fn(nat) -> bool)
    requires
        cat6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, p, ds, kn),
        xbx(d, ds),
        cregion(evs, d0, lx, lp, rho, plan, ch, trk, m, p, sb),
        p <= e <= sb,
    ensures
        crep_w(chk, evs, rho, p, e, d) || ({
            let rx = crho_x(evs, rho);
            &&& cat6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, e, cst(chk,
                evs, rx, p, e, ds), kn_run(evs, rx, p, e, kn))
            &&& xbx(cst_w(chk, evs, rho, p, e, d), cst(chk, evs, rx, p, e, ds))
        }),
    decreases e - p,
{
    hide(cat6m);
    hide(cst);
    hide(cst_w);
    hide(ccode_w);
    hide(cnext_w);
    hide(cnext_st);
    hide(xbx);
    hide(kn_run);
    hide(cregion);
    let rx = crho_x(evs, rho);
    if e == p {
        assert(cst(chk, evs, rx, p, p, ds) == ds) by {
            reveal(cst);
        }
        assert(cst_w(chk, evs, rho, p, p, d) == d) by {
            reveal(cst_w);
        }
        assert(kn_run(evs, rx, p, p, kn) == kn) by {
            reveal(kn_run);
        }
    } else {
        let u = (e - 1) as nat;
        lemma_cseg6b(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, p, u, sb, d,
            ds, kn);
        if crep_w(chk, evs, rho, p, u, d) {
            let q = choose|q: nat| p <= q < u && #[trigger] ccode_w(chk, evs, rho, p, q, d)
                != WATCHED_OK;
            assert(p <= q < e);
        } else {
            let du = cst_w(chk, evs, rho, p, u, d);
            let dsu = cst(chk, evs, rx, p, u, ds);
            let ku = kn_run(evs, rx, p, u, kn);
            assert(u < m && !ckp(ckeepP(evs, lx, lp, rho, plan, d0), u) && ({
                let e1 = cvP(evs, lx, lp, rho, plan, d0).take(m as int + 1);
                e1[u as int] is Retag && xadds(trk[u as int], e1[u as int]->Retag_0,
                    e1[u as int]->Retag_1) ==> !(2 <= ch(trk[u as int].tags.len() as nat) < 6)
            })) by {
                reveal(cregion);
            }
            lemma_cev6b(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, u, du, dsu,
                ku);
            lemma_cst_w_step(chk, evs, rho, p, u, d);
            lemma_cst_step(chk, evs, rx, p, u, ds);
            lemma_kn_run_step(evs, rx, p, u, kn);
            let r = cnext_w(chk, du, evs[u as int], rho(u));
            if r.0 != WATCHED_OK {
                assert(ccode_w(chk, evs, rho, p, u, d) != WATCHED_OK);
                assert(crep_w(chk, evs, rho, p, e, d));
            }
        }
    }
}

// =============================================================================================
// A head inside a base pass
// =============================================================================================

/// In a region, the instance's events are no exposure.
pub proof fn lemma_cregion_e1(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, tr0: Seq<XDrv>, m: nat, plan: spec_fn(nat) -> int,
    ch: spec_fn(nat) -> u8, trk: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8, p: nat,
    sb: nat)
    requires
        cset6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk),
        cregion(evs, d0, lx, lp, rho, plan, ch, trk, m, p, sb),
    ensures
        ({
            let e1 = cvP(evs, lx, lp, rho, plan, d0).take(m as int + 1);
            &&& forall|q: int| p <= q < sb ==> !(#[trigger] e1[q] is Expose)
            &&& forall|q: int|
                p <= q < sb && #[trigger] e1[q] is Retag && xadds(trk[q], e1[q]->Retag_0,
                    e1[q]->Retag_1) ==> !(2 <= ch(trk[q].tags.len() as nat) < 6)
        }),
{
    hide(cset6m);
    let keep = ckeepP(evs, lx, lp, rho, plan, d0);
    let nn = (evs.len() + 1) as nat;
    let v = cvP(evs, lx, lp, rho, plan, d0);
    let e1 = v.take(m as int + 1);
    lemma_cset6m_at(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, p);
    assert(m < evs.len() && p <= sb <= m) by {
        reveal(cset6m);
        reveal(cregion);
    }
    assert forall|q: int| p <= q < sb implies !(#[trigger] e1[q] is Expose) by {
        assert(!ckp(keep, q as nat));
        assert(e1[q] == v[q]);
        assert(v[q] == (if evs[q] is Expose && !keep(q) {
            TEv::EndProt(nn)
        } else {
            evs[q]
        }));
    }
}

/// A head of a loop execution inside a base pass, at its entry or passing the head's conditions,
/// from a snapshot that is a position of theorem 26's paths (the shadow's): theorem 26's
/// `lemma_chead6m`, with the region in place of the plan's view.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
pub proof fn lemma_chead6s(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, tr0: Seq<XDrv>, m: nat, plan: spec_fn(nat) -> int,
    ch: spec_fn(nat) -> u8, trk: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8, i: nat,
    knb: spec_fn(nat) -> bool, de: XDrv, h: int)
    requires
        cset6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk),
        i < lx.len(),
        cat6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, lx[i as int][0], de,
            knb),
        0 <= h < lx[i as int].len(),
        lx[i as int][h] <= m,
        cregion(evs, d0, lx, lp, rho, plan, ch, trk, m, lx[i as int][0], lx[i as int][h]),
        h == 0 || cgood_k(tr0, lx[i as int], knb, lx[i as int][0], rts(i), us(i), h),
    ensures
        ({
            let b = lx[i as int][0];
            let hh = chead_x6(trk, lx, rts, i, h, de);
            &&& khead_result(de.s, hh.s)
            &&& kusable_ok(hh.s, de.s, de.tags, us(i))
            &&& cat6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, lx[
                i as int][h], hh, kn_head(knb, tcount(evs, b)))
            &&& hh.tags.len() == trk[lx[i as int][h] as int].tags.len()
            &&& forall|q: int| 0 <= q < de.tags.len() ==> #[trigger] hh.tags[q] == de.tags[q]
        }),
{
    hide(cset6m);
    hide(cat6m);
    hide(crel6);
    hide(cE);
    hide(ckhc);
    hide(khead_result);
    hide(klatch);
    hide(klatch_wt);
    hide(kusable_ok);
    hide(cnorevive);
    hide(cestill);
    hide(kn_run);
    hide(chead_g);
    hide(cgood_k);
    let ls = lx[i as int];
    let b = ls[0];
    let l = ls[h];
    let r = rts(i);
    let v = cvP(evs, lx, lp, rho, plan, d0);
    let e1 = v.take(m as int + 1);
    let ab = tree_run(v.take(b as int))->Ok_0;
    let al = tree_run(v.take(l as int))->Ok_0;
    let kk = (evs.len() - 1) as nat;
    assert(lx_ok(evs, lx, lp) && xtrace(ch, e1, trk, codes) && m <= kk && (forall|q: int| 0 <= q
        < m ==> #[trigger] codes[q] == WATCHED_OK) && (forall|q: int| 0 <= q < us(i).len() ==> (
    #[trigger] us(i)[q]).0 < tcount(evs, b))) by {
        reveal(cset6m);
    }
    assert(cheads(evs, ls));
    assert(b <= l) by {
        if h > 0 {
            assert(ls[0] < ls[h]);
        }
    }
    assert(crel6(ab, trk[b as int], de) && cE(ab, de) && ckhc(de) && forall|x: nat| #[trigger] ckn(
        de, x) == knb(x)) by {
        reveal(cat6m);
    }
    lemma_cset6m_at(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, b);
    lemma_cset6m_at(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, l);
    lemma_crel6_get(ab, trk[b as int], de, 0);
    lemma_cl24_e1(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, i, h);
    lemma_cregion_e1(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, b, l);
    lemma_cestill6b(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, b, l);
    // The head's conditions.
    if h == 0 {
        lemma_chead0_conds(ab, trk[b as int], de, trk, b, r);
        assert(de.s.w.chosen ==> ksim(kmix(de.s, trk[b as int].s).w, de.s.w)) by {
            if de.s.w.chosen {
                assert(crel_slot(trk[b as int], de, 0));
            }
        }
        lemma_kusable_self(kmix(de.s, trk[b as int].s), de.s, de.tags, us(i));
    } else {
        lemma_cgood_tr(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, b, l, de,
            knb, r, us(i));
        reveal(cgood_k);
        lemma_klatch_kmix(de.s, trk[l as int].s, r.0, r.1, r.2, r.3);
        lemma_kusable_kmix(de.s, trk[l as int].s, de.tags, us(i));
    }
    assert(klatch(kmix(de.s, trk[l as int].s), de.s, r.0, r.1, r.2, r.3));
    assert(cnorevive(trk, de, b, l));
    assert(kusable_ok(kmix(de.s, trk[l as int].s), de.s, de.tags, us(i)));
    // Theorem 24's slot lemma and the head with exposure slots.
    assert(e1.take(b as int) == v.take(b as int) && e1.take(l as int) == v.take(l as int));
    lemma_chead_rel6(ch, e1, trk, codes, b, l, de, r.0, r.1, r.2, r.3);
    let hh = chead_x6(trk, lx, rts, i, h, de);
    assert(hh == chead_g6(de, trk[l as int], trk[b as int].tags.len() as nat, r.0, r.1, r.2, r.3));
    // The `usable` clauses at the head.
    assert(de.s.w.chosen ==> ksim(kmix(de.s, trk[l as int].s).w, hh.s.w)) by {
        if de.s.w.chosen {
            reveal(crel6);
            assert(crel_slot(trk[l as int], hh, 0));
            reveal(chead_g);
        }
    }
    reveal(chead_g);
    assert(hh.s.tree_count == kmix(de.s, trk[l as int].s).tree_count) by {
        lemma_khv_flags(de.s, kmix(de.s, trk[l as int].s), r.0, r.1, r.2, r.3);
    }
    lemma_kusable_head(de.s, kmix(de.s, trk[l as int].s), hh.s, de.tags, us(i));
    // What the check knows at the head.
    let knh = kn_head(knb, tcount(evs, b));
    let nb = trk[b as int].tags.len();
    assert(nb == tcount(evs, b) && de.tags.len() == nb);
    assert(evs.len() > 0 && tree_ok(evs.drop_last())) by {
        reveal(cset6m);
    }
    assert(evs.drop_last() =~= evs.take(kk as int));
    lemma_tree_take_ok(evs, l as int, kk as int);
    lemma_count_grows(evs, b as int, l as int);
    assert(hh.tags.len() == trk[l as int].tags.len() && trk[l as int].tags.len() == tcount(evs, l));
    assert forall|q: int| 0 <= q < hh.tags.len() implies #[trigger] hh.tags[q] == (if q < nb {
        de.tags[q]
    } else {
        WATCHED_UNKNOWN_TAG
    }) by {}
    assert forall|x: nat| #[trigger] ckn(hh, x) == knh(x) by {
        assert(ckn(de, x) == knb(x));
        if x < nb {
            assert(hh.tags[x as int] == de.tags[x as int]);
        }
    }
    assert(cat6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, l, hh, knh)) by {
        reveal(cat6m);
    }
}

// =============================================================================================
// The check against its shadow at heads and latches
// =============================================================================================

/// A slot's head and its checks read no `exposed`.
pub proof fn lemma_sbx_head(x: WatchedSlot, y: WatchedSlot, c: bool, w: bool, m: bool, i: bool, vv: bool,
    va: bool, vf: bool, vc: bool, vi: bool)
    requires
        sbx(x, y),
    ensures
        sbx(khead_slot(x, c, w, m, i, vv, va, vf, vc, vi), khead_slot(y, c, w, m, i, vv, va, vf, vc, vi)),
        khead_slot(y, c, w, m, i, vv, va, vf, vc, vi) == y ==> khead_slot(x, c, w, m, i, vv, va, vf, vc,
            vi) == x,
{
}

pub proof fn lemma_sbx_checks(x1: WatchedSlot, x2: WatchedSlot, y1: WatchedSlot, y2: WatchedSlot,
    c: bool, w: bool, m: bool, i: bool, wr: bool)
    requires
        sbx(x1, x2),
        sbx(y1, y2),
    ensures
        khead_ok(x1, y1) == khead_ok(x2, y2),
        klatch_slot(y1, x1, c, w, m, i) == klatch_slot(y2, x2, c, w, m, i),
        check_fn(x1, true, false, wr) == check_fn(x2, true, false, wr),
{
}

pub proof fn lemma_khead_w_bx(s1: KState, s2: KState, common: u8, writers: u8, may: u8, inits: u8, vv: u8,
    va: u8, vf: u8, vc: u8, vi: u8, vu: bool)
    requires
        sbx(s1.w, s2.w),
    ensures
        sbx(khead(s1, common, writers, may, inits, vv, va, vf, vc, vi, vu).w, khead(s2, common, writers, may, inits, vv, va, vf, vc, vi, vu).w),
        khead(s2, common, writers, may, inits, vv, va, vf, vc, vi, vu).w == s2.w ==> khead(s1, common, writers, may, inits, vv, va, vf, vc, vi, vu).w == s1.w,
{
    lemma_sbx_head(s1.w, s2.w, common & 1 != 0, writers & 1 != 0, may & 1 != 0, inits & 1 != 0, vv & 1 != 0, va
        & 1 != 0, vf & 1 != 0, vc & 1 != 0, vi & 1 != 0);
}

pub proof fn lemma_khead_t_bx(s1: KState, s2: KState, common: u8, writers: u8, may: u8, inits: u8, vv: u8,
    va: u8, vf: u8, vc: u8, vi: u8, vu: bool)
    requires
        sbx(s1.t, s2.t),
    ensures
        sbx(khead(s1, common, writers, may, inits, vv, va, vf, vc, vi, vu).t, khead(s2, common, writers, may, inits, vv, va, vf, vc, vi, vu).t),
        khead(s2, common, writers, may, inits, vv, va, vf, vc, vi, vu).t == s2.t ==> khead(s1, common, writers, may, inits, vv, va, vf, vc, vi, vu).t == s1.t,
{
    lemma_sbx_head(s1.t, s2.t, common & 2 != 0, writers & 2 != 0, may & 2 != 0, inits & 2 != 0, vv & 2 != 0, va
        & 2 != 0, vf & 2 != 0, vc & 2 != 0, vi & 2 != 0);
}

pub proof fn lemma_khead_e1_bx(s1: KState, s2: KState, common: u8, writers: u8, may: u8, inits: u8, vv: u8,
    va: u8, vf: u8, vc: u8, vi: u8, vu: bool)
    requires
        sbx(s1.e1, s2.e1),
    ensures
        sbx(khead(s1, common, writers, may, inits, vv, va, vf, vc, vi, vu).e1, khead(s2, common, writers, may, inits, vv, va, vf, vc, vi, vu).e1),
        khead(s2, common, writers, may, inits, vv, va, vf, vc, vi, vu).e1 == s2.e1 ==> khead(s1, common, writers, may, inits, vv, va, vf, vc, vi, vu).e1 == s1.e1,
{
    lemma_sbx_head(s1.e1, s2.e1, common & 4 != 0, writers & 4 != 0, may & 4 != 0, inits & 4 != 0, vv & 4 != 0, va
        & 4 != 0, vf & 4 != 0, vc & 4 != 0, vi & 4 != 0);
}

pub proof fn lemma_khead_e2_bx(s1: KState, s2: KState, common: u8, writers: u8, may: u8, inits: u8, vv: u8,
    va: u8, vf: u8, vc: u8, vi: u8, vu: bool)
    requires
        sbx(s1.e2, s2.e2),
    ensures
        sbx(khead(s1, common, writers, may, inits, vv, va, vf, vc, vi, vu).e2, khead(s2, common, writers, may, inits, vv, va, vf, vc, vi, vu).e2),
        khead(s2, common, writers, may, inits, vv, va, vf, vc, vi, vu).e2 == s2.e2 ==> khead(s1, common, writers, may, inits, vv, va, vf, vc, vi, vu).e2 == s1.e2,
{
    lemma_sbx_head(s1.e2, s2.e2, common & 8 != 0, writers & 8 != 0, may & 8 != 0, inits & 8 != 0, vv & 8 != 0, va
        & 8 != 0, vf & 8 != 0, vc & 8 != 0, vi & 8 != 0);
}

pub proof fn lemma_khead_e3_bx(s1: KState, s2: KState, common: u8, writers: u8, may: u8, inits: u8, vv: u8,
    va: u8, vf: u8, vc: u8, vi: u8, vu: bool)
    requires
        sbx(s1.e3, s2.e3),
    ensures
        sbx(khead(s1, common, writers, may, inits, vv, va, vf, vc, vi, vu).e3, khead(s2, common, writers, may, inits, vv, va, vf, vc, vi, vu).e3),
        khead(s2, common, writers, may, inits, vv, va, vf, vc, vi, vu).e3 == s2.e3 ==> khead(s1, common, writers, may, inits, vv, va, vf, vc, vi, vu).e3 == s1.e3,
{
    lemma_sbx_head(s1.e3, s2.e3, common & 16 != 0, writers & 16 != 0, may & 16 != 0, inits & 16 != 0, vv & 16 != 0, va
        & 16 != 0, vf & 16 != 0, vc & 16 != 0, vi & 16 != 0);
}

pub proof fn lemma_khead_e4_bx(s1: KState, s2: KState, common: u8, writers: u8, may: u8, inits: u8, vv: u8,
    va: u8, vf: u8, vc: u8, vi: u8, vu: bool)
    requires
        sbx(s1.e4, s2.e4),
    ensures
        sbx(khead(s1, common, writers, may, inits, vv, va, vf, vc, vi, vu).e4, khead(s2, common, writers, may, inits, vv, va, vf, vc, vi, vu).e4),
        khead(s2, common, writers, may, inits, vv, va, vf, vc, vi, vu).e4 == s2.e4 ==> khead(s1, common, writers, may, inits, vv, va, vf, vc, vi, vu).e4 == s1.e4,
{
    lemma_sbx_head(s1.e4, s2.e4, common & 32 != 0, writers & 32 != 0, may & 32 != 0, inits & 32 != 0, vv & 32 != 0, va
        & 32 != 0, vf & 32 != 0, vc & 32 != 0, vi & 32 != 0);
}

/// The head reads no exposure bookkeeping.
pub proof fn lemma_khead_bx(s1: KState, s2: KState, common: u8, writers: u8, may: u8, inits: u8, vv: u8,
    va: u8, vf: u8, vc: u8, vi: u8, vu: bool)
    requires
        kbx(s1, s2),
    ensures
        kbx(khead(s1, common, writers, may, inits, vv, va, vf, vc, vi, vu), khead(s2, common, writers, may, inits, vv, va, vf, vc, vi, vu)),
        !vu && khead(s2, common, writers, may, inits, vv, va, vf, vc, vi, vu) == s2 ==> khead(s1, common, writers, may, inits, vv, va, vf, vc, vi, vu) == s1,
{
    hide(khead);
    hide(sbx);
    lemma_khead_w_bx(s1, s2, common, writers, may, inits, vv, va, vf, vc, vi, vu);
    lemma_khead_t_bx(s1, s2, common, writers, may, inits, vv, va, vf, vc, vi, vu);
    lemma_khead_e1_bx(s1, s2, common, writers, may, inits, vv, va, vf, vc, vi, vu);
    lemma_khead_e2_bx(s1, s2, common, writers, may, inits, vv, va, vf, vc, vi, vu);
    lemma_khead_e3_bx(s1, s2, common, writers, may, inits, vv, va, vf, vc, vi, vu);
    lemma_khead_e4_bx(s1, s2, common, writers, may, inits, vv, va, vf, vc, vi, vu);
    assert(khead(s1, common, writers, may, inits, vv, va, vf, vc, vi, vu).unknown_exposed == (s1.unknown_exposed || vu) && khead(s2, common, writers, may, inits, vv, va, vf, vc, vi, vu).unknown_exposed == (
        s2.unknown_exposed || vu)) by {
        reveal(khead);
    }
    assert(khead(s1, common, writers, may, inits, vv, va, vf, vc, vi, vu) == KState { w: khead(s1, common, writers, may, inits, vv, va, vf, vc, vi, vu).w, t: khead(s1, common, writers, may, inits, vv, va, vf, vc, vi, vu).t, e1: khead(s1, common, writers, may, inits, vv, va, vf, vc, vi, vu).e1, e2: khead(s1, common, writers, may, inits, vv, va, vf, vc, vi, vu).e2, e3: khead(s1, common, writers, may, inits, vv, va, vf, vc, vi, vu).e3, e4:
        khead(s1, common, writers, may, inits, vv, va, vf, vc, vi, vu).e4, unknown_exposed: s1.unknown_exposed || vu, ..s1 }) by {
        reveal(khead);
    }
    assert(khead(s2, common, writers, may, inits, vv, va, vf, vc, vi, vu) == KState { w: khead(s2, common, writers, may, inits, vv, va, vf, vc, vi, vu).w, t: khead(s2, common, writers, may, inits, vv, va, vf, vc, vi, vu).t, e1: khead(s2, common, writers, may, inits, vv, va, vf, vc, vi, vu).e1, e2: khead(s2, common, writers, may, inits, vv, va, vf, vc, vi, vu).e2, e3: khead(s2, common, writers, may, inits, vv, va, vf, vc, vi, vu).e3, e4:
        khead(s2, common, writers, may, inits, vv, va, vf, vc, vi, vu).e4, unknown_exposed: s2.unknown_exposed || vu, ..s2 }) by {
        reveal(khead);
    }
}

/// The head's check reads no exposure bookkeeping.
#[verifier::spinoff_prover]
pub proof fn lemma_kh_bx(e1: KState, e2: KState, x1: KState, x2: KState)
    requires
        kbx(e1, e2),
        kbx(x1, x2),
    ensures
        khead_result(e1, x1) == khead_result(e2, x2),
{
    hide(khead_ok);
    hide(klatch_slot);
    hide(check_fn);
    hide(sbx);
    lemma_sbx_checks(e1.w, e2.w, x1.w, x2.w, false, false, false, true, false);
    lemma_sbx_checks(e1.t, e2.t, x1.t, x2.t, false, false, false, true, false);
    lemma_sbx_checks(e1.e1, e2.e1, x1.e1, x2.e1, false, false, false, true, false);
    lemma_sbx_checks(e1.e2, e2.e2, x1.e2, x2.e2, false, false, false, true, false);
    lemma_sbx_checks(e1.e3, e2.e3, x1.e3, x2.e3, false, false, false, true, false);
    lemma_sbx_checks(e1.e4, e2.e4, x1.e4, x2.e4, false, false, false, true, false);
}

/// One slot's latch check reads no exposure bookkeeping.
pub proof fn lemma_klatch_slot_sbx(x1: WatchedSlot, x2: WatchedSlot, e1: WatchedSlot,
    e2: WatchedSlot, c: bool, w: bool, m: bool, i: bool)
    requires
        sbx(x1, x2),
        sbx(e1, e2),
    ensures
        klatch_slot(x1, e1, c, w, m, i) == klatch_slot(x2, e2, c, w, m, i),
{
}

/// The latch check reads no exposure bookkeeping.
pub proof fn lemma_kl_bx(e1: KState, e2: KState, x1: KState, x2: KState, c: u8, w: u8, m: u8,
    i: u8)
    requires
        kbx(e1, e2),
        kbx(x1, x2),
    ensures
        klatch(x1, e1, c, w, m, i) == klatch(x2, e2, c, w, m, i),
{
    reveal(sbx);
}

/// The head's check and the latch check read no exposure bookkeeping.
pub proof fn lemma_khl_bx(e1: KState, e2: KState, x1: KState, x2: KState, r: (u8, u8, u8, u8))
    requires
        kbx(e1, e2),
        kbx(x1, x2),
    ensures
        khead_result(e1, x1) == khead_result(e2, x2),
        klatch(x1, e1, r.0, r.1, r.2, r.3) == klatch(x2, e2, r.0, r.1, r.2, r.3),
{
    lemma_kh_bx(e1, e2, x1, x2);
    lemma_kl_bx(e1, e2, x1, x2, r.0, r.1, r.2, r.3);
}

/// One `usable` clause reads no exposure bookkeeping.
pub proof fn lemma_kusable_one_bx(e1: KState, e2: KState, x1: KState, x2: KState, tag: u8,
    wr: bool)
    requires
        kbx(e1, e2),
        kbx(x1, x2),
    ensures
        kusable(x1, e1, tag, wr) == kusable(x2, e2, tag, wr),
{
    hide(check_fn);
    hide(sbx);
    lemma_sbx_checks(e1.w, e2.w, x1.w, x2.w, false, false, false, true, wr);
    lemma_sbx_checks(x1.w, x2.w, e1.w, e2.w, false, false, false, true, wr);
    assert(ktree_of(x1, tag) == ktree_of(x2, tag)) by {
        reveal(sbx);
    }
    assert(e1.w.chosen == e2.w.chosen) by {
        reveal(sbx);
    }
}

/// The `usable` clauses read no exposure bookkeeping.
pub proof fn lemma_kusable_bx(e1: KState, e2: KState, x1: KState, x2: KState, tags: Seq<u8>,
    usi: Seq<(nat, bool)>)
    requires
        kbx(e1, e2),
        kbx(x1, x2),
    ensures
        kusable_ok(x1, e1, tags, usi) == kusable_ok(x2, e2, tags, usi),
{
    hide(kusable);
    hide(kbx);
    if kusable_ok(x1, e1, tags, usi) {
        assert forall|q: int| 0 <= q < usi.len() implies #[trigger] kusable(x2, e2, tags[usi[q].0 as int],
            usi[q].1) == WATCHED_OK by {
            assert(kusable(x1, e1, tags[usi[q].0 as int], usi[q].1) == WATCHED_OK);
            lemma_kusable_one_bx(e1, e2, x1, x2, tags[usi[q].0 as int], usi[q].1);
        }
    }
    if kusable_ok(x2, e2, tags, usi) {
        assert forall|q: int| 0 <= q < usi.len() implies #[trigger] kusable(x1, e1, tags[usi[q].0 as int],
            usi[q].1) == WATCHED_OK by {
            assert(kusable(x2, e2, tags[usi[q].0 as int], usi[q].1) == WATCHED_OK);
            lemma_kusable_one_bx(e1, e2, x1, x2, tags[usi[q].0 as int], usi[q].1);
        }
    }
}

/// The head's check, the latch check and the `usable` clauses read no exposure bookkeeping.
pub proof fn lemma_kchecks_bx(e1: KState, e2: KState, x1: KState, x2: KState, tags: Seq<u8>,
    usi: Seq<(nat, bool)>, r: (u8, u8, u8, u8))
    requires
        kbx(e1, e2),
        kbx(x1, x2),
    ensures
        khead_result(e1, x1) == khead_result(e2, x2),
        klatch_u(x1, e1, tags, usi, r.0, r.1, r.2, r.3) == klatch_u(x2, e2, tags, usi, r.0, r.1, r.2, r.3),
        kusable_ok(x1, e1, tags, usi) == kusable_ok(x2, e2, tags, usi),
{
    hide(khead_result);
    hide(klatch);
    hide(kusable_ok);
    lemma_khl_bx(e1, e2, x1, x2, r);
    lemma_kusable_bx(e1, e2, x1, x2, tags, usi);
}

/// A head state and the base pass's identity head read no exposure bookkeeping.
#[verifier::spinoff_prover]
pub proof fn lemma_chead_bx(trh: Seq<XDrv>, lx: Seq<Seq<nat>>, rts: spec_fn(nat) -> (u8, u8, u8, u8),
    i: nat, h: int, de: XDrv, des: XDrv, usi: Seq<(nat, bool)>)
    requires
        xbx(de, des),
    ensures
        ({
            let hh = chead_x6(trh, lx, rts, i, h, de);
            let hs = chead_x6(trh, lx, rts, i, h, des);
            &&& xbx(hh, hs)
            &&& khead_result(de.s, hh.s) == khead_result(des.s, hs.s)
            &&& kusable_ok(hh.s, de.s, de.tags, usi) == kusable_ok(hs.s, des.s, des.tags, usi)
            &&& cbasek_ok(des, usi, rts(i)) ==> cbasek_ok(de, usi, rts(i))
        }),
{
    hide(khead);
    hide(khead_result);
    hide(kusable_ok);
    hide(klatch_u);
    hide(kbx);
    let r = rts(i);
    let dh = trh[lx[i as int][h] as int];
    let x1 = kmix(de.s, dh.s);
    let x2 = kmix(des.s, dh.s);
    assert(kvalid(x1) == kvalid(x2) && kv_active(x1) == kv_active(x2) && kv_frozen(x1) == kv_frozen(
        x2) && kv_conflicted(x1) == kv_conflicted(x2) && kv_init(x1) == kv_init(x2)
        && x1.unknown_exposed == x2.unknown_exposed) by {
        reveal(kbx);
    }
    lemma_khead_bx(de.s, des.s, r.0, r.1, r.2, r.3, kvalid(x1), kv_active(x1), kv_frozen(x1),
        kv_conflicted(x1), kv_init(x1), x1.unknown_exposed);
    let hh = chead_x6(trh, lx, rts, i, h, de);
    let hs = chead_x6(trh, lx, rts, i, h, des);
    assert(hh.s == khv(de.s, x1, r.0, r.1, r.2, r.3) && hs.s == khv(des.s, x2, r.0, r.1, r.2, r.3));
    assert(hh.tags =~= hs.tags);
    lemma_kchecks_bx(de.s, des.s, hh.s, hs.s, de.tags, usi, r);
    // The base pass's identity head.
    assert(kvalid(de.s) == kvalid(des.s)) by {
        reveal(kbx);
    }
    lemma_khead_bx(de.s, des.s, r.0, r.1, r.2, r.3, kvalid(de.s), 0u8, 0u8, 0u8, 0u8, false);
    lemma_kchecks_bx(de.s, des.s, de.s, des.s, de.tags, usi, r);
}

} // verus!
