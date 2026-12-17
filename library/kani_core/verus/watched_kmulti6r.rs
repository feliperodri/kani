// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Several loops and nested loops with exposure slots: the case analysis along the plan.
//!
//! The path follows the plan (`cplan`), whose choices come from the `k = 0` instance and what
//! the path knows. The head conditions the plan reads of the `k = 0` instance are those of the
//! instance on the path's virtual run against the check's snapshot (`lemma_cgood_tr`): both have
//! the same `W` and `T`, and the snapshot has the instance's `W` and `T` where it knows their
//! tags. So each head the plan picks passes the head's check and the `usable` clauses, and the
//! path stays related to the instance there (`lemma_chead6m`, from theorem 24's slot lemma and
//! `lemma_chead_rel6`); the instance's exposure slots do not change over the iterations the path
//! skips (`lemma_cestill6m`), since the virtual run keeps no exposure there and never exposes a
//! tag created there. The recursion (`lemma_cmain6m`, `lemma_cloop6m`) follows theorem 25's: at
//! each loop execution the path reaches, the head of the goal's iteration if the heads before it
//! are good, else the iteration before the first bad head, whose goal becomes its latch check
//! (`lemma_cnext_latch`) or the first initialization of the slot that came back
//! (`lemma_cnext_revive`).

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
use crate::watched_kframes::lemma_run_step;
use crate::watched_kcontractr::lemma_cloop_take;
use crate::watched_kloopsr::{lemma_klatch_slot_ksim, lemma_slot_pi};
use crate::watched_kloops6::*;
use crate::watched_kpath6::*;
use crate::watched_kinst6::*;
use crate::watched_kmulti6::*;
use crate::watched_kmulti6s::*;

verus! {

// =============================================================================================
// The head conditions of the `k = 0` instance, as the check has them
// =============================================================================================

/// The latch check of a slot reads only these fields of the snapshot slot.
pub proof fn lemma_klatch_slot_eq(x: WatchedSlot, x2: WatchedSlot, e: WatchedSlot,
    e2: WatchedSlot, c: bool, w: bool, mm: bool, ii: bool)
    requires
        wtp(x, x2),
        e.chosen == e2.chosen,
        e.chosen ==> e.valid == e2.valid,
        e.chosen && e.valid ==> e.frozen == e2.frozen && e.conflicted == e2.conflicted
            && e.interior == e2.interior,
        e.chosen && e.valid && !e.frozen ==> e.active == e2.active,
        e.chosen ==> e.protected == e2.protected && e.initialized == e2.initialized,
    ensures
        klatch_slot(x, e, c, w, mm, ii) == klatch_slot(x2, e2, c, w, mm, ii),
{
}

/// The latch check of the head's choices against the snapshot is its `W` and `T` part.
pub proof fn lemma_klatch_kmix(e: KState, x: KState, common: u8, writers: u8, may: u8, inits: u8)
    requires
        !x.lost,
    ensures
        klatch(kmix(e, x), e, common, writers, may, inits) == klatch_wt(x, e, common, writers, may, inits),
{
    let y = kmix(e, x);
    assert(y.w == x.w && y.t == x.t && !y.lost);
    assert(klatch_slot(y.e1, e.e1, common & 4 != 0, writers & 4 != 0, may & 4 != 0, inits & 4 != 0));
    assert(klatch_slot(y.e2, e.e2, common & 8 != 0, writers & 8 != 0, may & 8 != 0, inits & 8 != 0));
    assert(klatch_slot(y.e3, e.e3, common & 16 != 0, writers & 16 != 0, may & 16 != 0, inits & 16 != 0));
    assert(klatch_slot(y.e4, e.e4, common & 32 != 0, writers & 32 != 0, may & 32 != 0, inits & 32 != 0));
}

/// Slot `j < 2` of the `k = 0` instance at the entry `b`, as the check knows it, and the check's
/// snapshot slot: filled alike, and with the same fields the latch check and the `usable`
/// clauses read.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cproj_slot(d0b: XDrv, dkb: XDrv, de: XDrv, a: AbsState, kn: spec_fn(nat) -> bool,
    j: int)
    requires
        cwt(d0b, dkb),
        crel6(a, dkb, de),
        forall|x: nat| #[trigger] ckn(de, x) == kn(x),
        0 <= j < 2,
    ensures
        ({
            let e = kslot(cproj(d0b, kn), j);
            let y = kslot(de.s, j);
            &&& e.chosen == y.chosen
            &&& e.chosen ==> e.valid == y.valid
            &&& e.chosen && e.valid ==> e.frozen == y.frozen && e.conflicted == y.conflicted
                && e.interior == y.interior
            &&& e.chosen && e.valid && !e.frozen ==> e.active == y.active
            &&& e.chosen ==> wtp(e, kslot(d0b.s, j)) && ksim(kslot(dkb.s, j), y) && wtp(kslot(d0b.s,
                j), kslot(dkb.s, j))
            &&& e.chosen ==> e.protected == y.protected && e.initialized == y.initialized
            &&& y.chosen == cknowsj(kn, d0b, j)
        }),
{
    lemma_crel6_get(a, dkb, de, 0);
    assert(crel_slot(dkb, de, j));
    let x0 = kslot(d0b.s, j);
    let xk = kslot(dkb.s, j);
    let y = kslot(de.s, j);
    let h = dkb.hold[j];
    assert(cwt_slot(x0, xk, d0b.hold[j], h)) by {
        if j == 0 {
            assert(x0 == d0b.s.w && xk == dkb.s.w);
        } else {
            assert(x0 == d0b.s.t && xk == dkb.s.t);
        }
    }
    assert(ckn(de, h) == kn(h));
    assert(clive(de, h) == ckn(de, h));
    if xk.chosen {
        assert(d0b.hold[j] == h);
    }
    assert(kslot(cproj(d0b, kn), j) == (if cknowsj(kn, d0b, j) {
        x0
    } else {
        slot_empty_fn()
    }));
}

/// The head conditions the plan reads of the `k = 0` instance (`tr0`), against its state at
/// the entry `b` as the check knows it, are those of the instance on the path's virtual run
/// against the check's snapshot `de`.
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
pub proof fn lemma_cgood_tr(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, tr0: Seq<XDrv>, m: nat, plan: spec_fn(nat) -> int,
    ch: spec_fn(nat) -> u8, trk: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8, b: nat,
    l: nat, de: XDrv, kn: spec_fn(nat) -> bool, r: (u8, u8, u8, u8), usi: Seq<(nat, bool)>)
    requires
        cat6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, b, de, kn),
        b <= l <= m,
        forall|q: int| 0 <= q < usi.len() ==> (#[trigger] usi[q]).0 < tcount(evs, b),
    ensures
        klatch_wt(tr0[l as int].s, cproj(tr0[b as int], kn), r.0, r.1, r.2, r.3) == klatch_wt(
            trk[l as int].s, de.s, r.0, r.1, r.2, r.3),
        kusable_ok(tr0[l as int].s, cproj(tr0[b as int], kn), cprojt(tr0[b as int], kn), usi)
            == kusable_ok(trk[l as int].s, de.s, de.tags, usi),
        cnorev_k(tr0, kn, b, l) == cnorevive(trk, de, b, l),
{
    hide(cat6m);
    hide(cset6m);
    hide(crel6);
    hide(klatch_slot);
    hide(cwt);
    hide(cproj);
    hide(check_fn);
    let v = cvP(evs, lx, lp, rho, plan, d0);
    let a = tree_run(v.take(b as int))->Ok_0;
    let kk = (evs.len() - 1) as nat;
    let d0b = tr0[b as int];
    let d0l = tr0[l as int];
    let dkb = trk[b as int];
    let dkl = trk[l as int];
    assert(cset6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk) && crel6(a, dkb,
        de) && forall|x: nat| #[trigger] ckn(de, x) == kn(x)) by {
        reveal(cat6m);
    }
    lemma_cset6m_at(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, b);
    lemma_cset6m_at(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, l);
    assert(cwt(d0b, dkb) && cwt(d0l, dkl) && cwbits(d0b, dkb) && ck0_ok(d0b) && ck0_ok(d0l)) by {
        reveal(cset6m);
    }
    lemma_crel6_get(a, dkb, de, 0);
    lemma_cctx_get(a, dkb);
    lemma_cproj_slot(d0b, dkb, de, a, kn, 0);
    lemma_cproj_slot(d0b, dkb, de, a, kn, 1);
    let e = cproj(d0b, kn);
    assert(wtp(d0l.s.w, dkl.s.w) && wtp(d0l.s.t, dkl.s.t)) by {
        reveal(cwt);
    }
    assert(kslot(e, 0) == e.w && kslot(e, 1) == e.t && kslot(de.s, 0) == de.s.w && kslot(de.s, 1)
        == de.s.t);
    // The latch check of `W` and `T`.
    lemma_klatch_slot_eq(d0l.s.w, dkl.s.w, e.w, de.s.w, r.0 & 1 != 0, r.1 & 1 != 0, r.2 & 1 != 0, r.3 & 1 != 0);
    lemma_klatch_slot_eq(d0l.s.t, dkl.s.t, e.t, de.s.t, r.0 & 2 != 0, r.1 & 2 != 0, r.2 & 2 != 0, r.3 & 2 != 0);
    // The `usable` clauses.
    assert(dkb.tags.len() == tcount(evs, b));
    assert(d0b.tags.len() == dkb.tags.len()) by {
        reveal(cwt);
    }
    let pt = cprojt(d0b, kn);
    assert forall|qi: int| 0 <= qi < usi.len() implies #[trigger] kusable(d0l.s, e, pt[usi[qi].0 as int],
        usi[qi].1) == kusable(dkl.s, de.s, de.tags[usi[qi].0 as int], usi[qi].1) by {
        let q = usi[qi].0;
        let wr = usi[qi].1;
        assert(q < tcount(evs, b));
        assert(ckn(de, q) == kn(q));
        if kn(q) {
            assert(pt[q as int] == d0b.tags[q as int]);
            assert(d0b.tags[q as int] <= 0xCDu8);
            lemma_crel6_get(a, dkb, de, q);
            assert(de.tags[q as int] == dkb.tags[q as int]);
            lemma_ccode_known(a, dkb, q);
            assert(cwbit(d0b.tags[q as int]) == cwbit(dkb.tags[q as int])) by {
                assert(cwbits(d0b, dkb));
            }
            if e.w.chosen {
                reveal(check_fn);
                lemma_check_wtp(d0b.s.w, dkb.s.w, wr);
                lemma_check_ksim(dkb.s.w, de.s.w, wr);
                lemma_check_wtp(d0l.s.w, dkl.s.w, wr);
            }
        } else {
            assert(pt[q as int] == WATCHED_UNKNOWN_TAG);
            assert(de.tags[q as int] == WATCHED_UNKNOWN_TAG);
        }
    }
    if kusable_ok(d0l.s, e, pt, usi) {
        assert forall|qi: int| 0 <= qi < usi.len() implies #[trigger] kusable(dkl.s, de.s, de.tags[
            usi[qi].0 as int], usi[qi].1) == WATCHED_OK by {
            assert(kusable(d0l.s, e, pt[usi[qi].0 as int], usi[qi].1) == WATCHED_OK);
        }
    }
    if kusable_ok(dkl.s, de.s, de.tags, usi) {
        assert forall|qi: int| 0 <= qi < usi.len() implies #[trigger] kusable(d0l.s, e, pt[
            usi[qi].0 as int], usi[qi].1) == WATCHED_OK by {
            assert(kusable(dkl.s, de.s, de.tags[usi[qi].0 as int], usi[qi].1) == WATCHED_OK);
        }
    }
    // No slot dead at the entry comes back.
    assert(cnorev_k(tr0, kn, b, l) == cnorevive(trk, de, b, l)) by {
        assert forall|j: int| 0 <= j < 2 implies (#[trigger] kslot(dkb.s, j).chosen && !kslot(de.s,
            j).chosen) == (kslot(d0b.s, j).chosen && !kn(d0b.hold[j])) && kslot(dkl.s, j).protected
            == kslot(d0l.s, j).protected && kslot(dkl.s, j).initialized == kslot(d0l.s,
            j).initialized by {
            reveal(cwt);
            lemma_cproj_slot(d0b, dkb, de, a, kn, j);
            if j == 0 {
                assert(kslot(dkl.s, 0) == dkl.s.w && kslot(d0l.s, 0) == d0l.s.w);
            } else {
                assert(kslot(dkl.s, 1) == dkl.s.t && kslot(d0l.s, 1) == d0l.s.t);
            }
        }
        if cnorev_k(tr0, kn, b, l) {
            assert forall|j: int|
                0 <= j < 2 && #[trigger] kslot(trk[b as int].s, j).chosen && !kslot(de.s, j).chosen
                    implies !kslot(trk[l as int].s, j).protected || !kslot(trk[l as int].s,
                j).initialized by {
                assert(kslot(tr0[b as int].s, j).chosen && !kn(tr0[b as int].hold[j]));
            }
        }
        if cnorevive(trk, de, b, l) {
            assert forall|j: int|
                0 <= j < 2 && #[trigger] kslot(tr0[b as int].s, j).chosen && !kn(tr0[b as int].hold[
                    j]) implies !kslot(tr0[l as int].s, j).protected || !kslot(tr0[l as int].s,
                j).initialized by {
                assert(kslot(trk[b as int].s, j).chosen && !kslot(de.s, j).chosen);
            }
        }
    }
}

// =============================================================================================
// What the walk says at a loop execution
// =============================================================================================

/// The walk at a loop execution `i` in context `cw`: the segment `p..b` before the loop's entry
/// sees what the walk's first part says, and after `b` the virtual run keeps only exposures of
/// tags known at `b` or created since.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_cview_loop(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, tr0: Seq<XDrv>, m: nat, plan: spec_fn(nat) -> int,
    ch: spec_fn(nat) -> u8, trk: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8, cw: CCtx,
    i: nat, p: nat, kn: spec_fn(nat) -> bool)
    requires
        cset6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk),
        i < lx.len(),
        cin(lp, i as int, cw),
        p <= lx[i as int][0],
        forall|t: nat|
            p <= t < evs.len() ==> #[trigger] ckp(ckeepP(evs, lx, lp, rho, plan, d0), t) == ckw(evs,
                lx, lp, rho, plan, cw, i, p, kn, t),
    ensures
        cview(evs, rho, ckeepP(evs, lx, lp, rho, plan, d0), p, lx[i as int][0], kn),
{
    hide(cset6m);
    hide(kn_run);
    hide(cvis);
    let keep = ckeepP(evs, lx, lp, rho, plan, d0);
    let ls = lx[i as int];
    let b = ls[0];
    let h = plan(i);
    let kk = (evs.len() - 1) as nat;
    assert(lx_ok(evs, lx, lp) && tree_ok(evs.drop_last()) && evs.len() > 0) by {
        reveal(cset6m);
    }
    assert(evs.drop_last() =~= evs.take(kk as int));
    assert(cheads(evs, ls));
    assert forall|t: nat| p <= t < b implies #[trigger] ckp(keep, t) == cvis(evs, rho, kn_run(evs, rho,
        p, t, kn), t) by {
        assert(t < evs.len());
    }
    assert forall|t: nat| b <= t && #[trigger] ckp(keep, t) implies {
        &&& evs[t as int] is Expose
        &&& evs[t as int]->Expose_0 is Tag
        &&& kn_run(evs, rho, p, b, kn)(evs[t as int]->Expose_0->Tag_0) || tcount(evs, b)
            <= evs[t as int]->Expose_0->Tag_0
    } by {
        assert(t < evs.len());
        assert(ckw(evs, lx, lp, rho, plan, cw, i, p, kn, t));
        let l = ls[h];
        let knb = kn_run(evs, rho, p, b, kn);
        let knh = kn_head(knb, tcount(evs, b));
        lemma_tree_take_ok(evs, t as int, kk as int);
        if h + 1 < ls.len() {
            lemma_ckw_known(evs, lx, lp, rho, plan, CCtx { id: i as int, it: h, snap: cw.snap }, (i
                + 1) as nat, l, knh, t);
        } else {
            lemma_ckw_known(evs, lx, lp, rho, plan, cw, (i + 1) as nat, l, knh, t);
        }
        lemma_tree_take_ok(evs, l as int, t as int);
        lemma_count_grows(evs, b as int, l as int);
    }
}

/// The walk at the end of a context: the segment `p..e` sees what the walk says, and the virtual
/// run keeps nothing after it on the path.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_cview_end(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rho: spec_fn(nat) -> bool, plan: spec_fn(nat) -> int, cw: CCtx, i: nat, p: nat,
    kn: spec_fn(nat) -> bool)
    requires
        i >= lx.len(),
        p <= cend_of(evs, lx, cw) <= evs.len(),
        forall|t: nat|
            p <= t < evs.len() ==> #[trigger] ckp(ckeepP(evs, lx, lp, rho, plan, d0), t) == ckw(evs,
                lx, lp, rho, plan, cw, i, p, kn, t),
    ensures
        cview(evs, rho, ckeepP(evs, lx, lp, rho, plan, d0), p, cend_of(evs, lx, cw), kn),
{
    let keep = ckeepP(evs, lx, lp, rho, plan, d0);
    let e = cend_of(evs, lx, cw);
    assert forall|t: nat| p <= t < e implies #[trigger] ckp(keep, t) == cvis(evs, rho, kn_run(evs, rho,
        p, t, kn), t) by {}
    assert forall|t: nat| e <= t && #[trigger] ckp(keep, t) implies {
        &&& evs[t as int] is Expose
        &&& evs[t as int]->Expose_0 is Tag
        &&& kn_run(evs, rho, p, e, kn)(evs[t as int]->Expose_0->Tag_0) || tcount(evs, e)
            <= evs[t as int]->Expose_0->Tag_0
    } by {
        assert(t < evs.len());
        assert(!ckw(evs, lx, lp, rho, plan, cw, i, p, kn, t));
    }
}

// =============================================================================================
// The instance's exposure slots over the iterations the path skips
// =============================================================================================

/// The instance's exposure slots at the head `l` the plan picks are those at the entry `b`: the
/// virtual run keeps no exposure in `b..l`, and the instance gives no tag created there an
/// exposure slot, since the path never knows such a tag, so never sees it exposed.
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
pub proof fn lemma_cestill6m(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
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
        cestill(trk, lx[i as int][0], lx[i as int][h]),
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
    // No exposure in `b..l`.
    assert forall|q: int| b <= q < l implies !(#[trigger] e1[q] is Expose) by {
        assert(e1[q] == v[q]);
        if evs[q] is Expose && keep(q) {
            assert(ckp(keep, q as nat));
            assert(ckw(evs, lx, lp, rho, plan, cw, i, p, kn, q as nat));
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
    lemma_tree_take_ok(evs, l as int, kk as int);
    assert(e1.take(l as int) == v.take(l as int));
    assert forall|j: int| 2 <= j < 6 implies ekeep(#[trigger] kslot(trk[b as int].s, j), kslot(
        trk[l as int].s, j)) && (kslot(trk[b as int].s, j).chosen ==> trk[l as int].hold[j]
        == trk[b as int].hold[j]) by {
        lemma_still_keep(ch, e1, trk, codes, b as int, l as int, j);
    }
}

/// L2 and L4 on the instance's events, from the loop's.
#[verifier::spinoff_prover]
#[verifier::rlimit(80)]
pub proof fn lemma_cl24_e1(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, tr0: Seq<XDrv>, m: nat, plan: spec_fn(nat) -> int,
    ch: spec_fn(nat) -> u8, trk: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8, i: nat,
    h: int)
    requires
        cset6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk),
        i < lx.len(),
        0 <= h < lx[i as int].len(),
        lx[i as int][h] <= m,
    ensures
        ({
            let e1 = cvP(evs, lx, lp, rho, plan, d0).take(m as int + 1);
            &&& cl2(e1, lx[i as int][0], lx[i as int][h])
            &&& cl4(e1, lx[i as int][0], lx[i as int][h])
        }),
{
    hide(cset6m);
    let keep = ckeepP(evs, lx, lp, rho, plan, d0);
    let nn = (evs.len() + 1) as nat;
    let v = cvP(evs, lx, lp, rho, plan, d0);
    let e1 = v.take(m as int + 1);
    let ls = lx[i as int];
    let b = ls[0];
    let l = ls[h];
    let kk = (evs.len() - 1) as nat;
    assert(cloop(evs, ls) && no_int(evs) && tree_ok(evs.drop_last()) && evs.len() > 0 && m <= kk)
        by {
        reveal(cset6m);
    }
    assert(evs.drop_last() =~= evs.take(kk as int));
    lemma_cloop_take(evs, ls, evs.len() as nat, h);
    assert(evs.take(evs.len() as int) =~= evs);
    assert(b <= l) by {
        if h > 0 {
            assert(ls[0] < ls[h]);
        }
    }
    lemma_tree_take_ok(evs, l as int, kk as int);
    lemma_tree_take_ok(evs, b as int, kk as int);
    lemma_cvirt_cl2(evs, keep, nn, b, l);
    lemma_cvirt_cl4(evs, keep, nn, b, l);
    assert(e1.take(b as int) =~= v.take(b as int));
    assert(e1.take(l as int) =~= v.take(l as int));
    assert forall|x: int| b <= x < l && #[trigger] e1[x] is EndProt implies e1[x]->EndProt_0
        >= tree_run(e1.take(b as int))->Ok_0.count by {
        assert(e1[x] == v[x]);
    }
}

// =============================================================================================
// The heads the plan picks
// =============================================================================================

/// The `usable` clauses of an instance's state whose `W` stands for the snapshot's pass.
pub proof fn lemma_kusable_self(x: KState, e: KState, tags: Seq<u8>, usi: Seq<(nat, bool)>)
    requires
        e.w.chosen ==> ksim(x.w, e.w),
    ensures
        kusable_ok(x, e, tags, usi),
{
    assert forall|qi: int| 0 <= qi < usi.len() implies #[trigger] kusable(x, e, tags[usi[qi].0 as int],
        usi[qi].1) == WATCHED_OK by {
        if e.w.chosen {
            lemma_check_ksim(x.w, e.w, usi[qi].1);
        }
    }
}

/// The `usable` clauses read only `W` and the wildcard trees of the state.
pub proof fn lemma_kusable_kmix(e: KState, x: KState, tags: Seq<u8>, usi: Seq<(nat, bool)>)
    ensures
        kusable_ok(kmix(e, x), e, tags, usi) == kusable_ok(x, e, tags, usi),
{
    let y = kmix(e, x);
    assert(y.w == x.w && y.tree_count == x.tree_count);
    assert forall|qi: int| 0 <= qi < usi.len() implies #[trigger] kusable(y, e, tags[usi[qi].0 as int],
        usi[qi].1) == kusable(x, e, tags[usi[qi].0 as int], usi[qi].1) by {}
    if kusable_ok(y, e, tags, usi) {
        assert forall|qi: int| 0 <= qi < usi.len() implies #[trigger] kusable(x, e, tags[
            usi[qi].0 as int], usi[qi].1) == WATCHED_OK by {
            assert(kusable(y, e, tags[usi[qi].0 as int], usi[qi].1) == WATCHED_OK);
        }
    }
    if kusable_ok(x, e, tags, usi) {
        assert forall|qi: int| 0 <= qi < usi.len() implies #[trigger] kusable(y, e, tags[
            usi[qi].0 as int], usi[qi].1) == WATCHED_OK by {
            assert(kusable(x, e, tags[usi[qi].0 as int], usi[qi].1) == WATCHED_OK);
        }
    }
}

/// At a loop's entry `b`, the latch check of the instance against the check's snapshot, related
/// to it, passes, and no slot dead there came back.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_chead0_conds(a: AbsState, dc: XDrv, de: XDrv, trk: Seq<XDrv>, b: nat,
    r: (u8, u8, u8, u8))
    requires
        crel6(a, dc, de),
        dc == trk[b as int],
        !dc.s.lost,
    ensures
        klatch(kmix(de.s, dc.s), de.s, r.0, r.1, r.2, r.3),
        cnorevive(trk, de, b, b),
        kusable_ok(dc.s, de.s, de.tags, Seq::<(nat, bool)>::empty()) || true,
{
    hide(ksim);
    hide(klatch_slot);
    lemma_crel6_get(a, dc, de, 0);
    lemma_klatch_kmix(de.s, dc.s, r.0, r.1, r.2, r.3);
    assert(crel_slot(dc, de, 0) && crel_slot(dc, de, 1));
    if de.s.w.chosen {
        lemma_klatch_slot_ksim(dc.s.w, de.s.w, r.0 & 1 != 0, r.1 & 1 != 0, r.2 & 1 != 0, r.3 & 1 != 0);
    } else {
        reveal(klatch_slot);
    }
    if de.s.t.chosen {
        lemma_klatch_slot_ksim(dc.s.t, de.s.t, r.0 & 2 != 0, r.1 & 2 != 0, r.2 & 2 != 0, r.3 & 2 != 0);
    } else {
        reveal(klatch_slot);
    }
    assert(kslot(dc.s, 0) == dc.s.w && kslot(dc.s, 1) == dc.s.t && kslot(de.s, 0) == de.s.w
        && kslot(de.s, 1) == de.s.t);
}

/// A head the plan picks, at a loop's entry or passing the head's conditions: its state passes
/// the head's check and the `usable` clauses, and the facts of a position hold there, with what
/// the check knows at a head.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
pub proof fn lemma_chead6m(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, tr0: Seq<XDrv>, m: nat, plan: spec_fn(nat) -> int,
    ch: spec_fn(nat) -> u8, trk: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8, cw: CCtx,
    i: nat, p: nat, kn: spec_fn(nat) -> bool, de: XDrv, h: int)
    requires
        cset6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk),
        i < lx.len(),
        cin(lp, i as int, cw),
        p <= lx[i as int][0],
        cat6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, lx[i as int][0], de,
            kn_run(evs, rho, p, lx[i as int][0], kn)),
        0 <= h < lx[i as int].len(),
        plan(i) == h,
        lx[i as int][h] <= m,
        forall|t: nat|
            p <= t < evs.len() ==> #[trigger] ckp(ckeepP(evs, lx, lp, rho, plan, d0), t) == ckw(evs,
                lx, lp, rho, plan, cw, i, p, kn, t),
        h == 0 || cgood_k(tr0, lx[i as int], kn_run(evs, rho, p, lx[i as int][0], kn), lx[
            i as int][0], rts(i), us(i), h),
    ensures
        ({
            let b = lx[i as int][0];
            let knb = kn_run(evs, rho, p, b, kn);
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
    let knb = kn_run(evs, rho, p, b, kn);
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
    lemma_cestill6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, cw, i, p, kn,
        h);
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
// The case analysis
// =============================================================================================

/// The latch goal: the instance's `W` and `T` at the latch fail the latch check or a `usable`
/// clause against the snapshot, whose filled `W` and `T` hold tags the path knows.
pub open spec fn cgoal_latch(trk: Seq<XDrv>, us: spec_fn(nat) -> Seq<(nat, bool)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), c: CCtx6, g: CGoal, p: nat, kn: spec_fn(nat) -> bool)
    -> bool {
    let r = rts(c.id as nat);
    &&& !(klatch_wt(trk[g.pos as int].s, c.snap.s, r.0, r.1, r.2, r.3) && kusable_ok(
        trk[g.pos as int].s, c.snap.s, c.snap.tags, us(c.id as nat)))
    &&& c.snap.s.w.chosen ==> kslot(trk[p as int].s, 0).chosen && kn(trk[p as int].hold[0])
    &&& c.snap.s.t.chosen ==> kslot(trk[p as int].s, 1).chosen && kn(trk[p as int].hold[1])
}

/// The goal part of the invariant.
pub open spec fn cgoal_ok(evs: Seq<TEv>, lx: Seq<Seq<nat>>, rts: spec_fn(nat) -> (u8, u8, u8, u8),
    us: spec_fn(nat) -> Seq<(nat, bool)>, trk: Seq<XDrv>, m: nat, c: CCtx6, cw: CCtx, p: nat,
    g: CGoal, kn: spec_fn(nat) -> bool) -> bool {
    let e = cend_of(evs, lx, cw);
    &&& p <= g.pos <= m
    &&& (g.kind == 1u8 ==> g.pos == e)
    &&& (g.kind != 1u8 ==> g.pos < e)
    &&& g.kind <= 2u8
    &&& (g.kind == 0u8 ==> g.pos == m)
    &&& (g.kind == 1u8 ==> c.id >= 0 && cgoal_latch(trk, us, rts, c, g, p, kn))
    &&& (g.kind == 2u8 ==> g.pos < m && g.t < tcount(evs, p) && !kn(g.t) && !tree_run(evs.take(
        p as int))->Ok_0.nodes[g.t].cell && cinit_at(evs, g.t, g.pos as int))
}

/// The path from `d` at `p` in context `c` (the walk's `cw`), before loop execution `i`,
/// knowing `kn`, follows the plan, is related to the instance, and can reach its goal.
pub open spec fn cinv6m(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, tr0: Seq<XDrv>, m: nat, plan: spec_fn(nat) -> int,
    ch: spec_fn(nat) -> u8, trk: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8, c: CCtx6,
    cw: CCtx, i: nat, p: nat, d: XDrv, g: CGoal, kn: spec_fn(nat) -> bool) -> bool {
    let e = cend_of(evs, lx, cw);
    &&& cat6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, p, d, kn)
    &&& cw.id == c.id && cw.it == c.it
    &&& p <= e <= evs.len()
    &&& cgoal_ok(evs, lx, rts, us, trk, m, c, cw, p, g, kn)
    &&& (c.id < 0 ==> c.it == 0)
    &&& (c.id >= 0 ==> c.id < i && c.id < lx.len() && 0 <= c.it && c.it + 1 < lx[c.id].len()
        && lx[c.id][c.it] <= p)
    &&& forall|i2: int| i <= i2 < lx.len() && #[trigger] cin(lp, i2, cw) ==> p <= lx[i2][0]
    &&& forall|x: nat|
        x >= i ==> #[trigger] plan(x) == cplan(evs, tr0, lx, lp, rts, us, rho, cw, i, p, kn, g)(x)
    &&& forall|t: nat|
        p <= t < evs.len() ==> #[trigger] ckp(ckeepP(evs, lx, lp, rho, plan, d0), t) == ckw(evs,
            lx, lp, rho, plan, cw, i, p, kn, t)
}

/// At the end of a segment `p..sb`, a path reaches its goal: it reports there, or fails its
/// latch check at `sb`.
#[verifier::spinoff_prover]
#[verifier::rlimit(100)]
pub proof fn lemma_cgoal_end6m(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, tr0: Seq<XDrv>, m: nat, plan: spec_fn(nat) -> int,
    ch: spec_fn(nat) -> u8, trk: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8, c: CCtx6,
    cw: CCtx, i: nat, p: nat, d: XDrv, g: CGoal, kn: spec_fn(nat) -> bool, sb: nat)
    requires
        cinv6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, c, cw, i, p, d, g,
            kn),
        cview(evs, rho, ckeepP(evs, lx, lp, rho, plan, d0), p, sb, kn),
        p <= sb <= evs.len(),
        g.kind != 1u8 ==> g.pos < sb,
        g.kind == 1u8 ==> g.pos == sb,
    ensures
        crep6(chk, evs, rho, p, sb, d) || (g.kind == 1u8 && cfeas(chk, evs, rho, p, sb, d)
            && !klatch_u(cst(chk, evs, rho, p, sb, d).s, c.snap.s, c.snap.tags, us(c.id as nat),
            rts(c.id as nat).0, rts(c.id as nat).1, rts(c.id as nat).2, rts(c.id as nat).3)),
{
    hide(cat6m);
    hide(cset6m);
    hide(cview);
    hide(cnope);
    hide(cfeas);
    hide(ccode);
    hide(cst);
    assert(cset6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk) && forall|x: nat|
        #[trigger] ckn(d, x) == kn(x)) by {
        reveal(cat6m);
    }
    let a = tree_run(cvP(evs, lx, lp, rho, plan, d0).take(p as int))->Ok_0;
    assert(crel6(a, trk[p as int], d)) by {
        reveal(cat6m);
    }
    lemma_cset6m_at(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, p);
    lemma_crel6_get(a, trk[p as int], d, 0);
    assert forall|y: nat| #[trigger] kn(y) implies y < tcount(evs, p) by {
        assert(ckn(d, y));
    }
    lemma_cnope(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, p, sb, kn);
    if g.kind == 0u8 {
        lemma_creport6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, p, sb, d,
            kn);
        let q = choose|q: nat|
            p <= q < m + 1 && #[trigger] ccode(chk, evs, rho, p, q, d) != WATCHED_OK && cfeas(chk,
                evs, rho, p, q, d);
        assert(p <= q < sb);
    } else if g.kind == 2u8 {
        lemma_crevive6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, p, sb, d,
            kn, g.t, g.pos);
        let q = choose|q: nat|
            p <= q < g.pos + 1 && #[trigger] ccode(chk, evs, rho, p, q, d) != WATCHED_OK && cfeas(
                chk, evs, rho, p, q, d);
        assert(p <= q < sb);
    } else {
        let r = rts(c.id as nat);
        lemma_clatch6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, p, sb, sb,
            d, kn, c.snap, us(c.id as nat), r);
    }
}

/// The head of the goal's iteration among `h..`, when the goal is at or after `ls[h]`.
pub proof fn lemma_cfind_props(ls: Seq<nat>, pos: nat, h: int)
    requires
        forall|a: int, b: int| 0 <= a < b < ls.len() ==> #[trigger] ls[a] < #[trigger] ls[b],
        0 <= h < ls.len(),
        ls[h] <= pos,
    ensures
        h <= cfind(ls, pos, h) < ls.len(),
        ls[cfind(ls, pos, h)] <= pos,
        cfind(ls, pos, h) + 1 == ls.len() || pos < ls[cfind(ls, pos, h) + 1],
    decreases ls.len() - h,
{
    if !(h + 1 >= ls.len() || pos < ls[h + 1]) {
        lemma_cfind_props(ls, pos, h + 1);
    }
}

/// The first head among `h..=ht` that fails the head's conditions, when every head before `h`
/// passes them.
pub proof fn lemma_cfirst_bad_props(tr: Seq<XDrv>, ls: Seq<nat>, kn: spec_fn(nat) -> bool, b: nat,
    r: (u8, u8, u8, u8), us: Seq<(nat, bool)>, h: int, ht: int)
    requires
        1 <= h <= ht + 1,
        forall|hh: int| 1 <= hh < h ==> #[trigger] cgood_k(tr, ls, kn, b, r, us, hh),
    ensures
        cfirst_bad(tr, ls, kn, b, r, us, h, ht) is None ==> forall|hh: int|
            1 <= hh <= ht ==> #[trigger] cgood_k(tr, ls, kn, b, r, us, hh),
        cfirst_bad(tr, ls, kn, b, r, us, h, ht) is Some ==> {
            let f = cfirst_bad(tr, ls, kn, b, r, us, h, ht)->Some_0;
            &&& h <= f <= ht
            &&& !cgood_k(tr, ls, kn, b, r, us, f)
            &&& forall|hh: int| 1 <= hh < f ==> #[trigger] cgood_k(tr, ls, kn, b, r, us, hh)
        },
    decreases ht + 1 - h,
{
    if h <= ht && cgood_k(tr, ls, kn, b, r, us, h) {
        lemma_cfirst_bad_props(tr, ls, kn, b, r, us, h + 1, ht);
    }
}

/// The plan's choice at loop execution `i`, and its goal after.
pub open spec fn cpick(evs: Seq<TEv>, tr0: Seq<XDrv>, lx: Seq<Seq<nat>>, rts: spec_fn(nat) -> (u8,
    u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>, i: nat, knb: spec_fn(nat) -> bool, g: CGoal) -> (
    int, CGoal) {
    let ls = lx[i as int];
    let b = ls[0];
    let r = rts(i);
    let ht = cfind(ls, g.pos, 0);
    let fo = cfirst_bad(tr0, ls, knb, b, r, us(i), 1, ht);
    match fo {
        Some(f) => (f - 1, cgoal_bad(evs, tr0, ls, knb, b, r, us(i), f)),
        None => (ht, g),
    }
}

/// The context of the plan's head `h` of loop execution `i`, in the walk.
pub open spec fn cw_next(lx: Seq<Seq<nat>>, cw: CCtx, i: nat, h: int) -> CCtx {
    if h + 1 < lx[i as int].len() {
        CCtx { id: i as int, it: h, snap: cw.snap }
    } else {
        cw
    }
}

/// The context of the head `h` of loop execution `i`, on the path, with the snapshot `de`.
pub open spec fn c_next(lx: Seq<Seq<nat>>, c: CCtx6, i: nat, h: int, de: XDrv) -> CCtx6 {
    if h + 1 < lx[i as int].len() {
        CCtx6 { id: i as int, it: h, snap: de }
    } else {
        c
    }
}

/// The parts of the invariant at the head the plan picks that do not depend on the goal.
#[verifier::spinoff_prover]
#[verifier::rlimit(150)]
pub proof fn lemma_cinv6m_walk(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, tr0: Seq<XDrv>, m: nat, plan: spec_fn(nat) -> int,
    ch: spec_fn(nat) -> u8, trk: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8, c: CCtx6,
    cw: CCtx, i: nat, p: nat, d: XDrv, g: CGoal, kn: spec_fn(nat) -> bool)
    requires
        cinv6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, c, cw, i, p, d, g,
            kn),
        i < lx.len(),
        cin(lp, i as int, cw),
        lx[i as int][0] <= g.pos,
    ensures
        ({
            let ls = lx[i as int];
            let b = ls[0];
            let knb = kn_run(evs, rho, p, b, kn);
            let pk = cpick(evs, tr0, lx, rts, us, i, knb, g);
            let h = pk.0;
            let g2 = pk.1;
            let l = ls[h];
            let knh = kn_head(knb, tcount(evs, b));
            let cw2 = cw_next(lx, cw, i, h);
            &&& 0 <= h < ls.len()
            &&& plan(i) == h
            &&& p <= b <= l <= g.pos
            &&& forall|x: nat|
                x >= i + 1 ==> #[trigger] plan(x) == cplan(evs, tr0, lx, lp, rts, us, rho, cw2, (i
                    + 1) as nat, l, knh, g2)(x)
            &&& forall|t: nat|
                l <= t < evs.len() ==> #[trigger] ckp(ckeepP(evs, lx, lp, rho, plan, d0), t) == ckw(
                    evs, lx, lp, rho, plan, cw2, (i + 1) as nat, l, knh, t)
            &&& forall|i2: int|
                i + 1 <= i2 < lx.len() && #[trigger] cin(lp, i2, cw2) ==> l <= lx[i2][0]
            &&& l <= cend_of(evs, lx, cw2) <= evs.len()
            &&& ls[ls.len() - 1] <= cend_of(evs, lx, cw)
            &&& cheads(evs, ls)
        }),
{
    hide(cat6m);
    hide(cset6m);
    hide(kn_run);
    hide(cgood_k);
    hide(cgoal_bad);
    let ls = lx[i as int];
    let b = ls[0];
    let n = ls.len();
    let knb = kn_run(evs, rho, p, b, kn);
    let r = rts(i);
    assert(lx_ok(evs, lx, lp)) by {
        reveal(cat6m);
        reveal(cset6m);
    }
    assert(cheads(evs, ls));
    let ht = cfind(ls, g.pos, 0);
    lemma_cfind_props(ls, g.pos, 0);
    let fo = cfirst_bad(tr0, ls, knb, b, r, us(i), 1, ht);
    lemma_cfirst_bad_props(tr0, ls, knb, b, r, us(i), 1, ht);
    let pk = cpick(evs, tr0, lx, rts, us, i, knb, g);
    let h = pk.0;
    let g2 = pk.1;
    assert(0 <= h <= ht);
    let l = ls[h];
    let knh = kn_head(knb, tcount(evs, b));
    let cw2 = cw_next(lx, cw, i, h);
    assert(p <= b);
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
    // The plan.
    let sub = cplan(evs, tr0, lx, lp, rts, us, rho, cw2, (i + 1) as nat, l, knh, g2);
    assert forall|x: nat| x >= i implies #[trigger] cplan(evs, tr0, lx, lp, rts, us, rho, cw, i, p,
        kn, g)(x) == (if x == i {
        h
    } else {
        sub(x)
    }) by {}
    assert(plan(i) == h);
    assert forall|x: nat| x >= i + 1 implies #[trigger] plan(x) == sub(x) by {
        assert(plan(x) == cplan(evs, tr0, lx, lp, rts, us, rho, cw, i, p, kn, g)(x));
    }
    // The walk.
    assert forall|t: nat| l <= t < evs.len() implies #[trigger] ckp(ckeepP(evs, lx, lp, rho, plan,
        d0), t) == ckw(evs, lx, lp, rho, plan, cw2, (i + 1) as nat, l, knh, t) by {
        assert(ckp(ckeepP(evs, lx, lp, rho, plan, d0), t) == ckw(evs, lx, lp, rho, plan, cw, i, p, kn,
            t));
    }
    // The loop executions after it in its context.
    let e = cend_of(evs, lx, cw);
    assert(ls[n - 1] <= e) by {
        if cw.id >= 0 {
            assert(lp[i as int].0 >= 0);
        }
    }
    assert forall|i2: int| i + 1 <= i2 < lx.len() && #[trigger] cin(lp, i2, cw2) implies l <= lx[i2][0]
        by {
        if h + 1 < n {
            assert(lp[i2].0 == i as int && lp[i2].1 == h);
        } else {
            assert(cin(lp, i as int, cw));
            assert(lp[i as int] == lp[i2]);
        }
    }
    assert(l <= cend_of(evs, lx, cw2) <= evs.len()) by {
        if h + 1 < n {
            assert(ls[h] < ls[h + 1]);
            if h + 1 < n - 1 {
                assert(ls[h + 1] < ls[n - 1]);
            }
        } else {
            if cw.id >= 0 {
                assert(lx_ok(evs, lx, lp));
            }
        }
    }
}


/// The goal at the head of the goal's iteration, or out of the loop: the same goal.
#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
pub proof fn lemma_cnext_keep(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, tr0: Seq<XDrv>, m: nat, plan: spec_fn(nat) -> int,
    ch: spec_fn(nat) -> u8, trk: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8, c: CCtx6,
    cw: CCtx, i: nat, p: nat, d: XDrv, g: CGoal, kn: spec_fn(nat) -> bool, de: XDrv, h: int)
    requires
        cinv6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, c, cw, i, p, d, g,
            kn),
        i < lx.len(),
        cin(lp, i as int, cw),
        cheads(evs, lx[i as int]),
        0 <= h < lx[i as int].len(),
        p <= lx[i as int][0] <= lx[i as int][h] <= g.pos,
        h + 1 == lx[i as int].len() || g.pos < lx[i as int][h + 1],
        lx[i as int][lx[i as int].len() - 1] <= cend_of(evs, lx, cw),
        h + 1 == lx[i as int].len() ==> lx[i as int][h] == lx[i as int][lx[i as int].len() - 1],
    ensures
        cgoal_ok(evs, lx, rts, us, trk, m, c_next(lx, c, i, h, de), cw_next(lx, cw, i, h),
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
    if h + 1 < n {
        assert(g.kind != 1u8) by {
            if g.kind == 1u8 {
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

/// The goal in the iteration before the first head that fails the latch check or a `usable`
/// clause: that latch check.
#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
pub proof fn lemma_cnext_latch(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, tr0: Seq<XDrv>, m: nat, plan: spec_fn(nat) -> int,
    ch: spec_fn(nat) -> u8, trk: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8, c: CCtx6,
    cw: CCtx, i: nat, p: nat, kn: spec_fn(nat) -> bool, de: XDrv, f: int)
    requires
        cset6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk),
        i < lx.len(),
        cheads(evs, lx[i as int]),
        1 <= f < lx[i as int].len(),
        p <= lx[i as int][0],
        lx[i as int][f] <= m,
        cat6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, lx[i as int][0], de,
            kn_run(evs, rho, p, lx[i as int][0], kn)),
        !clatch_k(tr0, lx[i as int], kn_run(evs, rho, p, lx[i as int][0], kn), lx[i as int][0], rts(
            i), us(i), f),
    ensures
        cgoal_ok(evs, lx, rts, us, trk, m, c_next(lx, c, i, f - 1, de), cw_next(lx, cw, i, f - 1),
            lx[i as int][f - 1], CGoal { kind: 1u8, pos: lx[i as int][f], t: 0 }, kn_head(kn_run(
            evs, rho, p, lx[i as int][0], kn), tcount(evs, lx[i as int][0]))),
{
    hide(cat6m);
    hide(cset6m);
    hide(kn_run);
    hide(klatch_wt);
    hide(kusable_ok);
    hide(crel6);
    let ls = lx[i as int];
    let b = ls[0];
    let l = ls[f - 1];
    let lf = ls[f];
    let knb = kn_run(evs, rho, p, b, kn);
    let knh = kn_head(knb, tcount(evs, b));
    let r = rts(i);
    let v = cvP(evs, lx, lp, rho, plan, d0);
    let e1 = v.take(m as int + 1);
    let ab = tree_run(v.take(b as int))->Ok_0;
    assert(ls[f - 1] < ls[f]);
    assert(b <= l) by {
        if f - 1 > 0 {
            assert(ls[0] < ls[f - 1]);
        }
    }
    assert(forall|q: int| 0 <= q < us(i).len() ==> (#[trigger] us(i)[q]).0 < tcount(evs, b)) by {
        reveal(cset6m);
    }
    lemma_cgood_tr(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, b, lf, de,
        knb, r, us(i));
    assert(crel6(ab, trk[b as int], de) && forall|x: nat| #[trigger] ckn(de, x) == knb(x)) by {
        reveal(cat6m);
    }
    assert(xtrace(ch, e1, trk, codes)) by {
        reveal(cset6m);
    }
    lemma_cset6m_at(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, b);
    lemma_cset6m_at(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, l);
    lemma_crel6_get(ab, trk[b as int], de, 0);
    lemma_xhold_run6(ch, e1, trk, codes, b, l, 0);
    lemma_xhold_run6(ch, e1, trk, codes, b, l, 1);
    assert(crel_slot(trk[b as int], de, 0) && crel_slot(trk[b as int], de, 1));
    if de.s.w.chosen {
        assert(kslot(de.s, 0) == de.s.w);
        let h0 = trk[b as int].hold[0];
        assert(ckn(de, h0));
    }
    if de.s.t.chosen {
        assert(kslot(de.s, 1) == de.s.t);
        let h1 = trk[b as int].hold[1];
        assert(ckn(de, h1));
    }
    assert(c_next(lx, c, i, f - 1, de) == CCtx6 { id: i as int, it: f - 1, snap: de });
    assert(cend_of(evs, lx, cw_next(lx, cw, i, f - 1)) == lf);
}

/// The goal in the iteration before the first head where a slot dead at the entry came back: the
/// first initialization of that slot's tag, which the path does not know.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
pub proof fn lemma_cnext_revive(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, tr0: Seq<XDrv>, m: nat, plan: spec_fn(nat) -> int,
    ch: spec_fn(nat) -> u8, trk: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8, c: CCtx6,
    cw: CCtx, i: nat, p: nat, kn: spec_fn(nat) -> bool, de: XDrv, f: int)
    requires
        cset6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk),
        i < lx.len(),
        cheads(evs, lx[i as int]),
        1 <= f < lx[i as int].len(),
        p <= lx[i as int][0],
        lx[i as int][f] <= m,
        cat6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, lx[i as int][0], de,
            kn_run(evs, rho, p, lx[i as int][0], kn)),
        clatch_k(tr0, lx[i as int], kn_run(evs, rho, p, lx[i as int][0], kn), lx[i as int][0], rts(
            i), us(i), f),
        !cgood_k(tr0, lx[i as int], kn_run(evs, rho, p, lx[i as int][0], kn), lx[i as int][0], rts(
            i), us(i), f),
        f - 1 == 0 || cgood_k(tr0, lx[i as int], kn_run(evs, rho, p, lx[i as int][0], kn), lx[
            i as int][0], rts(i), us(i), f - 1),
    ensures
        cgoal_ok(evs, lx, rts, us, trk, m, c_next(lx, c, i, f - 1, de), cw_next(lx, cw, i, f - 1),
            lx[i as int][f - 1], cgoal_bad(evs, tr0, lx[i as int], kn_run(evs, rho, p, lx[
            i as int][0], kn), lx[i as int][0], rts(i), us(i), f), kn_head(kn_run(evs, rho, p, lx[
            i as int][0], kn), tcount(evs, lx[i as int][0]))),
{
    hide(cat6m);
    hide(cset6m);
    hide(kn_run);
    hide(clatch_k);
    hide(crel6);
    hide(cwt);
    let ls = lx[i as int];
    let b = ls[0];
    let l = ls[f - 1];
    let lf = ls[f];
    let knb = kn_run(evs, rho, p, b, kn);
    let knh = kn_head(knb, tcount(evs, b));
    let r = rts(i);
    let kk = (evs.len() - 1) as nat;
    let v = cvP(evs, lx, lp, rho, plan, d0);
    let e1 = v.take(m as int + 1);
    let ab = tree_run(v.take(b as int))->Ok_0;
    assert(ls[f - 1] < ls[f]);
    assert(b <= l) by {
        if f - 1 > 0 {
            assert(ls[0] < ls[f - 1]);
        }
    }
    assert(cset6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk));
    assert(xtrace(ch, e1, trk, codes) && tree_ok(evs.drop_last()) && evs.len() > 0 && m <= kk
        && no_int(evs) && cwt(tr0[b as int], trk[b as int]) && cwt(tr0[l as int], trk[l as int])
        && cwt(tr0[lf as int], trk[lf as int]) && (forall|q: int| 0 <= q < m ==> #[trigger] codes[q]
        == WATCHED_OK)) by {
        reveal(cset6m);
    }
    assert(evs.drop_last() =~= evs.take(kk as int));
    assert(crel6(ab, trk[b as int], de) && forall|x: nat| #[trigger] ckn(de, x) == knb(x)) by {
        reveal(cat6m);
    }
    lemma_cset6m_at(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, b);
    lemma_cset6m_at(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, l);
    lemma_cset6m_at(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, lf);
    lemma_crel6_get(ab, trk[b as int], de, 0);
    // The slot that came back.
    assert(!cnorev_k(tr0, knb, b, lf)) by {
        reveal(clatch_k);
    }
    let j = crev_slot(tr0, knb, b, lf);
    assert(kslot(tr0[b as int].s, j).chosen && !knb(tr0[b as int].hold[j]) && kslot(
        tr0[lf as int].s, j).protected && kslot(tr0[lf as int].s, j).initialized);
    let t = tr0[b as int].hold[j];
    assert(cgoal_bad(evs, tr0, ls, knb, b, r, us(i), f) == CGoal {
        kind: 2u8,
        pos: crev_pos(evs, l, lf, t),
        t,
    });
    // The instance's slot `j` holds `t` from the entry on.
    assert(kslot(trk[b as int].s, j).chosen && trk[b as int].hold[j] == t && wtp(kslot(
        tr0[lf as int].s, j), kslot(trk[lf as int].s, j)) && wtp(kslot(tr0[l as int].s, j), kslot(
        trk[l as int].s, j))) by {
        reveal(cwt);
        if j == 0 {
            assert(kslot(tr0[b as int].s, 0) == tr0[b as int].s.w);
        } else {
            assert(kslot(tr0[b as int].s, 1) == tr0[b as int].s.t);
        }
    }
    lemma_xhold_run6(ch, e1, trk, codes, b, l, j);
    lemma_xhold_run6(ch, e1, trk, codes, b, lf, j);
    assert(a5_frames(e1));
    lemma_slot_pi(ch, e1, trk, codes, lf, j);
    lemma_slot_pi(ch, e1, trk, codes, l, j);
    let al = tree_run(v.take(l as int))->Ok_0;
    let af = tree_run(v.take(lf as int))->Ok_0;
    assert(e1.take(l as int) == v.take(l as int) && e1.take(lf as int) == v.take(lf as int));
    // Dead at the entry, and not protected and initialized at the head `l`.
    assert(!kslot(trk[l as int].s, j).protected || !kslot(trk[l as int].s, j).initialized) by {
        assert(crel_slot(trk[b as int], de, j)) by {
            if j == 0 {
            } else {
                assert(j == 1);
            }
        }
        assert(ckn(de, t) == knb(t));
        assert(!clive(de, t));
        assert(!kslot(de.s, j).chosen);
        if f - 1 == 0 {
            assert(l == b);
        } else {
            reveal(clatch_k);
            assert(cnorev_k(tr0, knb, b, l));
        }
    }
    let ar_l = tree_run(evs.take(l as int))->Ok_0;
    let ar_f = tree_run(evs.take(lf as int))->Ok_0;
    assert(nsim(al.nodes[t], ar_l.nodes[t]) && nsim(af.nodes[t], ar_f.nodes[t]));
    assert(ar_f.nodes[t].protected && ar_f.nodes[t].initialized);
    if !ar_l.nodes[t].protected {
        lemma_stays_unprotected(evs, l as int, lf as int, t);
    }
    assert(!ar_l.nodes[t].initialized);
    let pos0 = lemma_first_init_at(evs, l as int, lf as int, t);
    let pn = pos0 as nat;
    assert(l <= pn < lf && cinit_at(evs, t, pn as int));
    assert(l <= crev_pos(evs, l, lf, t) < lf && cinit_at(evs, t, crev_pos(evs, l, lf, t) as int));
    // The goal's facts.
    assert(t < tcount(evs, l) && !ar_l.nodes[t].cell);
    assert(!knh(t));
    assert(c_next(lx, c, i, f - 1, de) == CCtx6 { id: i as int, it: f - 1, snap: de });
    assert(cend_of(evs, lx, cw_next(lx, cw, i, f - 1)) == lf);
}

/// The invariant at the head the plan picks, after it.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
pub proof fn lemma_cinv6m_next(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, tr0: Seq<XDrv>, m: nat, plan: spec_fn(nat) -> int,
    ch: spec_fn(nat) -> u8, trk: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8, c: CCtx6,
    cw: CCtx, i: nat, p: nat, d: XDrv, g: CGoal, kn: spec_fn(nat) -> bool, de: XDrv, hh: XDrv)
    requires
        cinv6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, c, cw, i, p, d, g,
            kn),
        i < lx.len(),
        cin(lp, i as int, cw),
        lx[i as int][0] <= g.pos,
        cat6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, lx[i as int][0], de,
            kn_run(evs, rho, p, lx[i as int][0], kn)),
        cat6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, lx[i as int][cpick(
            evs, tr0, lx, rts, us, i, kn_run(evs, rho, p, lx[i as int][0], kn), g).0], hh, kn_head(
            kn_run(evs, rho, p, lx[i as int][0], kn), tcount(evs, lx[i as int][0]))),
    ensures
        ({
            let b = lx[i as int][0];
            let knb = kn_run(evs, rho, p, b, kn);
            let pk = cpick(evs, tr0, lx, rts, us, i, knb, g);
            cinv6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, c_next(lx, c,
                i, pk.0, de), cw_next(lx, cw, i, pk.0), (i + 1) as nat, lx[i as int][pk.0], hh, pk.1,
                kn_head(knb, tcount(evs, b)))
        }),
{
    hide(cat6m);
    hide(cset6m);
    hide(kn_run);
    hide(cgoal_ok);
    hide(cgood_k);
    hide(clatch_k);
    hide(cplan);
    hide(ckw);
    let ls = lx[i as int];
    let b = ls[0];
    let n = ls.len();
    let knb = kn_run(evs, rho, p, b, kn);
    let r = rts(i);
    lemma_cinv6m_walk(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, c, cw, i,
        p, d, g, kn);
    let ht = cfind(ls, g.pos, 0);
    lemma_cfind_props(ls, g.pos, 0);
    let fo = cfirst_bad(tr0, ls, knb, b, r, us(i), 1, ht);
    lemma_cfirst_bad_props(tr0, ls, knb, b, r, us(i), 1, ht);
    let pk = cpick(evs, tr0, lx, rts, us, i, knb, g);
    let h = pk.0;
    let g2 = pk.1;
    let l = ls[h];
    assert(cset6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk) && p <= g.pos
        && g.pos <= m) by {
        reveal(cat6m);
        reveal(cgoal_ok);
    }
    match fo {
        None => {
            assert(h == ht && g2 == g);
            lemma_cnext_keep(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, c, cw,
                i, p, d, g, kn, de, h);
        },
        Some(f) => {
            assert(h == f - 1);
            assert(ls[f] <= g.pos) by {
                if f < ht {
                    assert(ls[f] < ls[ht]);
                }
            }
            if !clatch_k(tr0, ls, knb, b, r, us(i), f) {
                assert(g2 == CGoal { kind: 1u8, pos: ls[f], t: 0 });
                lemma_cnext_latch(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, c,
                    cw, i, p, kn, de, f);
            } else {
                lemma_cnext_revive(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk,
                    c, cw, i, p, kn, de, f);
            }
        },
    }
    let c2 = c_next(lx, c, i, h, de);
    let cw2 = cw_next(lx, cw, i, h);
    assert(cw2.id == c2.id && cw2.it == c2.it) by {
        reveal(cat6m);
    }
    assert(c2.id < 0 ==> c2.it == 0) by {
        reveal(cat6m);
    }
    assert(c2.id >= 0 ==> c2.id < i + 1 && c2.id < lx.len() && 0 <= c2.it && c2.it + 1 < lx[
        c2.id].len() && lx[c2.id][c2.it] <= l) by {
        reveal(cat6m);
        if h + 1 >= n {
            assert(c2 == c);
        }
    }
}


// =============================================================================================
// The recursion
// =============================================================================================

/// A path in the invariant reports: it reaches its goal.
#[verifier::spinoff_prover]
#[verifier::rlimit(120)]
pub proof fn lemma_cmain6m(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, tr0: Seq<XDrv>, m: nat, plan: spec_fn(nat) -> int,
    ch: spec_fn(nat) -> u8, trk: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8, c: CCtx6,
    cw: CCtx, i: nat, p: nat, d: XDrv, g: CGoal, kn: spec_fn(nat) -> bool)
    requires
        cinv6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, c, cw, i, p, d, g,
            kn),
    ensures
        cfrom6(evs, trk, lx, lp, rts, us, rho, chk, plan, c, i, p, d),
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
        lemma_cmain6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, c, cw, (i
            + 1) as nat, p, d, g, kn);
    } else {
        assert(cin(lp, i as int, cw_of(c, d.s)));
        lemma_cloop6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, c, cw, i, p,
            d, g, kn);
    }
}

/// A path in the invariant at loop execution `i` in its context reports.
#[verifier::spinoff_prover]
#[verifier::rlimit(200)]
pub proof fn lemma_cloop6m(evs: Seq<TEv>, d0: XDrv, lx: Seq<Seq<nat>>, lp: Seq<(int, int)>,
    rts: spec_fn(nat) -> (u8, u8, u8, u8), us: spec_fn(nat) -> Seq<(nat, bool)>,
    rho: spec_fn(nat) -> bool, tr0: Seq<XDrv>, m: nat, plan: spec_fn(nat) -> int,
    ch: spec_fn(nat) -> u8, trk: Seq<XDrv>, codes: Seq<u8>, chk: spec_fn(nat) -> u8, c: CCtx6,
    cw: CCtx, i: nat, p: nat, d: XDrv, g: CGoal, kn: spec_fn(nat) -> bool)
    requires
        cinv6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, c, cw, i, p, d, g,
            kn),
        i < lx.len(),
        cin(lp, i as int, cw),
        cin(lp, i as int, cw_of(c, d.s)),
    ensures
        cfrom6(evs, trk, lx, lp, rts, us, rho, chk, plan, c, i, p, d),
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
        return;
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
        return;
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
    lemma_cmain6m(evs, d0, lx, lp, rts, us, rho, tr0, m, plan, ch, trk, codes, chk, c2, cw2, (i
        + 1) as nat, ls[h], hh, g2, knh);
    assert(cfeas(chk, evs, rho, p, b, d) && khead_result(de.s, hh.s) && kusable_ok(hh.s, de.s,
        de.tags, us(i)));
    if h + 1 < n {
        assert(c2 == CCtx6 { id: i as int, it: h, snap: de });
    } else {
        assert(c2 == c);
    }
}

} // verus!
