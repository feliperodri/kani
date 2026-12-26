// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! A footprint proof's end check after a loop with a contract in the body. CBMC's encoding of the
//! loop reaches the code after it from the head's havoc; the end check, at the end of the body,
//! compares the slots filled at the snapshot with the footprint's simulation, both of which are
//! Kani's state, outside the havoc. The head's view of the real state at the loop's exit is one
//! of the head's choices (`theorem_loop_head_complete`), and from it the code after the loop runs
//! the real run's events on those slots: so where every such run passes the end check, so does the
//! real run (`theorem_loop_end_link`, `theorem_loop_end_link_kept`, the latch theorems of
//! `watched_stub_rec.rs` with the end check in place of the latch's).

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_stub::*;
use crate::watched_stub::{rel};
use crate::watched_stub_rec::*;
use crate::watched_stub_keep::{KItem, keep_ok, keeps_ok, kbelow_w};
use crate::watched_stub_after_call::{exact, xfin, lemma_xrun_fin};

verus! {

/// **The end check after a loop, where an iteration filled `T`.** A footprint proof's end check
/// (`endcheck`, on the slots filled at the snapshot `m1`, against the simulation `sm`) runs after
/// the body, on the path that leaves a loop with a contract from the head's havoc. Where the
/// head's view of the real state at the loop's exit (`head_view`, which `theorem_loop_head_complete`
/// shows a choice of the head) leads, through the code after the loop (`lb` here), to runs that
/// Kani reports no failure of and whose end passes the check, the real run's end passes it.
pub proof fn theorem_loop_end_link(ce: Cfg, c: Cfg, lb: Seq<Stmt>, chs: Seq<Ch>, m1: SMon, sm: SMon,
    cr: ISet<nat>, pv: ISet<nat>)
    requires
        cinv(ce),
        cinv(c),
        cinv(head_view(ce, c, cr)),
        ce.m.t is None,
        c.m.t is Some && !c.m.t->Some_0.protected,
        ce.m.w is Some ==> c.m.w is Some,
        // A protected `W`'s own reference at the head is in a variable the loop kept, or carried.
        forall|v: nat| pv.contains(v) && crate::watched_stub::is_own_w(#[trigger] get(c.env, v))
            && c.m.w->Some_0.protected ==> (get(c.env, v) == get(ce.env, v) || cr.contains(v)),
        stmts_ok(lb, pv),
        chs.len() == lb.len(),
        run(c, lb, chs) is Ok,
        forall|chs2: Seq<Ch>| chs2.len() == lb.len() ==> !kani_fails(#[trigger] run(head_view(ce, c, cr),
            lb, chs2)),
        forall|chs2: Seq<Ch>| chs2.len() == lb.len() && (#[trigger] run(head_view(ce, c, cr), lb, chs2))
            is Ok ==> endcheck(m1, sm, run(head_view(ce, c, cr), lb, chs2)->Ok_0.m),
        m1.w is Some ==> ce.m.w is Some,
        m1.t is Some ==> ce.m.t is Some,
    ensures endcheck(m1, sm, run(c, lb, chs)->Ok_0.m),
{
    let h = head_view(ce, c, cr);
    assert forall|v: nat| #[trigger] get(h.env, v) == drop_t_p(get(c.env, v)) || get(h.env, v)
        is Unknown by {
        lemma_get_ok(ce.m, ce.env, v);
    }
    assert forall|v: nat| pv.contains(v) && crate::watched_stub::is_own_w(#[trigger] get(c.env, v))
        && !false && c.m.w->Some_0.protected implies get(h.env, v) == drop_t_p(get(c.env, v)) by {
        lemma_get_ok(ce.m, ce.env, v);
        lemma_get_ok(c.m, c.env, v);
    }
    assert(dt_rel(c, h, false, pv));
    lemma_dt_run(c, h, false, pv, lb, chs);
    let chs2 = choose|r: Seq<Ch>| #[trigger] dt_fin(c, h, false, pv, lb, chs, r);
    assert(!kani_fails(run(h, lb, chs2)));
    assert(run(h, lb, chs2) is Ok);
    let c2 = run(c, lb, chs)->Ok_0;
    let h2 = run(h, lb, chs2)->Ok_0;
    let dw2 = choose|dw2: bool| #[trigger] dt_rel(c2, h2, dw2, pv) && (dw2 ==> (false || c.m.w is None));
    assert(endcheck(m1, sm, h2.m));
    if ce.m.w is Some {
        assert(!dw2);
        assert(h2.m.w == c2.m.w);
    }
}

/// **The end check after a loop, where `T` is kept** (filled at entry, or free at the head): as
/// `theorem_loop_end_link`, with the head's exact view.
pub proof fn theorem_loop_end_link_kept(ce: Cfg, c: Cfg, lb: Seq<Stmt>, chs: Seq<Ch>, m1: SMon,
    sm: SMon, cr: ISet<nat>, pv: ISet<nat>)
    requires
        cinv(ce),
        cinv(c),
        cinv(head_view(ce, c, cr)),
        ce.m.t is Some || c.m.t is None,
        ce.m.w is Some ==> c.m.w is Some,
        ce.m.t is Some ==> c.m.t is Some,
        forall|v: nat| pv.contains(v) && ((crate::watched_stub::is_own_w(#[trigger] get(c.env, v))
            && c.m.w->Some_0.protected) || crate::watched_stub::is_own_t(get(c.env, v))) ==> (get(
            c.env, v) == get(ce.env, v) || cr.contains(v)),
        stmts_ok(lb, pv),
        chs.len() == lb.len(),
        run(c, lb, chs) is Ok,
        forall|chs2: Seq<Ch>| chs2.len() == lb.len() ==> !kani_fails(#[trigger] run(head_view(ce, c, cr),
            lb, chs2)),
        forall|chs2: Seq<Ch>| chs2.len() == lb.len() && (#[trigger] run(head_view(ce, c, cr), lb, chs2))
            is Ok ==> endcheck(m1, sm, run(head_view(ce, c, cr), lb, chs2)->Ok_0.m),
        m1.w is Some ==> ce.m.w is Some,
        m1.t is Some ==> ce.m.t is Some,
    ensures endcheck(m1, sm, run(c, lb, chs)->Ok_0.m),
{
    let h = head_view(ce, c, cr);
    let cs = er_cfg(ce, c, cr);
    assert forall|v: nat| #[trigger] get(cs.env, v) == get(c.env, v) || (crate::watched_stub::is_own_w(
        get(c.env, v)) && !c.m.w->Some_0.protected && get(cs.env, v) == crate::watched_stub::plain(get(
        c.env, v))) by {}
    assert(er_rel(c, cs));
    assert forall|v: nat| cs.env.dom().contains(v) implies crate::watched_stub::ptr_ok(cs.m,
        #[trigger] cs.env[v]) by {
        assert(crate::watched_stub::ptr_ok(c.m, c.env[v]));
    }
    assert(cinv(cs));
    assert(h.m == c.m);
    assert forall|v: nat| crate::watched_stub::var_rel(#[trigger] get(cs.env, v), get(h.env, v), false,
        false, pv.contains(v)) by {
        lemma_get_ok(c.m, c.env, v);
        lemma_get_ok(ce.m, ce.env, v);
    }
    if c.m.w is Some {
        crate::watched_stub::lemma_dom_refl(c.m.w->Some_0);
    }
    if c.m.t is Some {
        crate::watched_stub::lemma_dom_refl(c.m.t->Some_0);
    }
    assert(rel(cs, h, false, false, pv));
    assert(crate::watched_stub_after_call::exact(cs, h, false, false));
    lemma_er_run(c, cs, lb, chs);
    crate::watched_stub_after_call::lemma_xrun_fin(cs, h, false, false, pv, lb, chs);
    let chs2 = choose|r: Seq<Ch>| #[trigger] crate::watched_stub_after_call::xfin(cs, h, false, false, pv, lb, chs,
        r);
    assert(!kani_fails(run(h, lb, chs2)));
    assert(run(h, lb, chs2) is Ok);
    let c2 = run(c, lb, chs)->Ok_0;
    let cs2 = run(cs, lb, chs)->Ok_0;
    let h2 = run(h, lb, chs2)->Ok_0;
    let (dw2, dt2) = choose|dw2: bool, dt2: bool| #[trigger] rel(cs2, h2, dw2, dt2, pv)
        && crate::watched_stub_after_call::exact(cs2, h2, dw2, dt2) && (dw2 ==> (false || cs.m.w is None)) && (
        dt2 ==> (false || cs.m.t is None)) && (false ==> dw2) && (false ==> dt2);
    assert(endcheck(m1, sm, h2.m));
    assert(c2.m == cs2.m);
    if ce.m.w is Some {
        assert(!dw2);
        assert(h2.m.w == cs2.m.w);
    }
    if ce.m.t is Some {
        assert(!dt2);
        assert(h2.m.t == cs2.m.t);
    }
}


// =============================================================================================
// The keeps' checks after a loop
// =============================================================================================

/// Every kept pointer that is known at the real return (a pointer into the tracked allocation:
/// the model gives only those a tag) is known at the return of Kani's run: the code's keep check
/// fails as unsupported where a kept pointer into the tracked object has an unknown tag.
pub open spec fn kept_known(ks: Seq<KItem>, c2: Cfg, h2: Cfg) -> bool {
    forall|j: int|
        0 <= j < ks.len() ==> (get(c2.env, (#[trigger] ks[j]).kv) is Tag ==> get(h2.env, ks[j].kv)
            is Tag)
}

/// The keeps' checks transfer from the view without `T` to the real return.
pub proof fn lemma_keeps_view_dt(k: Call, ks: Seq<KItem>, c1: Cfg, c2: Cfg, h2: Cfg, dw2: bool,
    pv: ISet<nat>)
    requires
        dt_rel(c2, h2, dw2, pv),
        c1.m.t is None,
        keeps_ok(k, ks, c1, h2),
        kept_known(ks, c2, h2),
    ensures
        keeps_ok(k, ks, c1, c2),
{
    assert forall|j: int| 0 <= j < ks.len() implies #[trigger] keep_ok(k, ks[j], c1, c2) by {
        let kv = ks[j].kv;
        assert(keep_ok(k, ks[j], c1, h2));
        assert(get(h2.env, kv) == drop_t_p(get(c2.env, kv)) || get(h2.env, kv) is Unknown);
        if dw2 && get(h2.env, kv) is Tag {
            assert(crate::watched_stub::no_w(get(c2.env, kv)));
        }
    }
    assert forall|i: int, j: int|
        0 <= i < j < ks.len() && c1.m.w is None && c2.m.w is Some implies !(#[trigger] kbelow_w(
        c2,
        ks[i].kv,
    ) && #[trigger] kbelow_w(c2, ks[j].kv)) by {
        let vi = ks[i].kv;
        let vj = ks[j].kv;
        assert(get(h2.env, vi) == drop_t_p(get(c2.env, vi)) || get(h2.env, vi) is Unknown);
        assert(get(h2.env, vj) == drop_t_p(get(c2.env, vj)) || get(h2.env, vj) is Unknown);
        if kbelow_w(c2, vi) && kbelow_w(c2, vj) {
            assert(get(h2.env, vi) is Tag);
            assert(get(h2.env, vj) is Tag);
            if dw2 {
                assert(crate::watched_stub::no_w(get(c2.env, vi)));
            } else {
                assert(h2.m.w == c2.m.w);
                assert(kbelow_w(h2, vi) && kbelow_w(h2, vj));
            }
        }
    }
}

/// The keeps' checks transfer from the exact view to the real return.
pub proof fn lemma_keeps_view_x(k: Call, ks: Seq<KItem>, c1: Cfg, c2: Cfg, cs2: Cfg, h2: Cfg, dw2: bool,
    dt2: bool, pv: ISet<nat>)
    requires
        rel(cs2, h2, dw2, dt2, pv),
        exact(cs2, h2, dw2, dt2),
        er_rel(c2, cs2),
        c1.m.w is Some ==> !dw2,
        c1.m.t is Some ==> !dt2,
        keeps_ok(k, ks, c1, h2),
        kept_known(ks, c2, h2),
    ensures
        keeps_ok(k, ks, c1, c2),
{
    assert(c2.m == cs2.m);
    assert forall|j: int| 0 <= j < ks.len() implies #[trigger] keep_ok(k, ks[j], c1, c2) by {
        let kv = ks[j].kv;
        assert(keep_ok(k, ks[j], c1, h2));
        crate::watched_stub::lemma_var_rel(cs2.env, h2.env, dw2, dt2, pv, kv);
        assert(get(cs2.env, kv) == get(c2.env, kv) || (crate::watched_stub::is_own_w(get(c2.env, kv))
            && get(cs2.env, kv) == crate::watched_stub::plain(get(c2.env, kv))));
    }
    assert forall|i: int, j: int|
        0 <= i < j < ks.len() && c1.m.w is None && c2.m.w is Some implies !(#[trigger] kbelow_w(
        c2,
        ks[i].kv,
    ) && #[trigger] kbelow_w(c2, ks[j].kv)) by {
        let vi = ks[i].kv;
        let vj = ks[j].kv;
        crate::watched_stub::lemma_var_rel(cs2.env, h2.env, dw2, dt2, pv, vi);
        crate::watched_stub::lemma_var_rel(cs2.env, h2.env, dw2, dt2, pv, vj);
        assert(get(cs2.env, vi) == get(c2.env, vi) || (crate::watched_stub::is_own_w(get(c2.env, vi))
            && get(cs2.env, vi) == crate::watched_stub::plain(get(c2.env, vi))));
        assert(get(cs2.env, vj) == get(c2.env, vj) || (crate::watched_stub::is_own_w(get(c2.env, vj))
            && get(cs2.env, vj) == crate::watched_stub::plain(get(c2.env, vj))));
        if kbelow_w(c2, vi) && kbelow_w(c2, vj) {
            assert(get(h2.env, vi) is Tag);
            assert(get(h2.env, vj) is Tag);
            if !dw2 {
                assert(h2.m.w == cs2.m.w);
                assert(kbelow_w(h2, vi) && kbelow_w(h2, vj));
            }
        }
    }
}

/// **The keeps' checks after a loop, where an iteration filled `T`.** As
/// `theorem_loop_end_link`, for the keeps' checks: where every run of Kani's from the head's view
/// passes them, and keeps known what the real run keeps known, the real run passes them.
pub proof fn theorem_loop_keeps_link(ce: Cfg, c: Cfg, lb: Seq<Stmt>, chs: Seq<Ch>, k: Call,
    ks: Seq<KItem>, c1: Cfg, cr: ISet<nat>, pv: ISet<nat>)
    requires
        cinv(ce),
        cinv(c),
        cinv(head_view(ce, c, cr)),
        ce.m.t is None,
        c.m.t is Some && !c.m.t->Some_0.protected,
        ce.m.w is Some ==> c.m.w is Some,
        forall|v: nat| pv.contains(v) && crate::watched_stub::is_own_w(#[trigger] get(c.env, v))
            && c.m.w->Some_0.protected ==> (get(c.env, v) == get(ce.env, v) || cr.contains(v)),
        stmts_ok(lb, pv),
        chs.len() == lb.len(),
        run(c, lb, chs) is Ok,
        forall|chs2: Seq<Ch>| chs2.len() == lb.len() ==> !kani_fails(#[trigger] run(head_view(ce, c, cr),
            lb, chs2)),
        forall|chs2: Seq<Ch>| chs2.len() == lb.len() && (#[trigger] run(head_view(ce, c, cr), lb, chs2))
            is Ok ==> keeps_ok(k, ks, c1, run(head_view(ce, c, cr), lb, chs2)->Ok_0) && kept_known(ks,
            run(c, lb, chs)->Ok_0, run(head_view(ce, c, cr), lb, chs2)->Ok_0),
        c1.m.w is Some ==> ce.m.w is Some,
        c1.m.t is Some ==> ce.m.t is Some,
    ensures keeps_ok(k, ks, c1, run(c, lb, chs)->Ok_0),
{
    let h = head_view(ce, c, cr);
    assert forall|v: nat| #[trigger] get(h.env, v) == drop_t_p(get(c.env, v)) || get(h.env, v)
        is Unknown by {
        lemma_get_ok(ce.m, ce.env, v);
    }
    assert forall|v: nat| pv.contains(v) && crate::watched_stub::is_own_w(#[trigger] get(c.env, v))
        && !false && c.m.w->Some_0.protected implies get(h.env, v) == drop_t_p(get(c.env, v)) by {
        lemma_get_ok(ce.m, ce.env, v);
        lemma_get_ok(c.m, c.env, v);
    }
    assert(dt_rel(c, h, false, pv));
    lemma_dt_run(c, h, false, pv, lb, chs);
    let chs2 = choose|r: Seq<Ch>| #[trigger] dt_fin(c, h, false, pv, lb, chs, r);
    assert(!kani_fails(run(h, lb, chs2)));
    assert(run(h, lb, chs2) is Ok);
    let c2 = run(c, lb, chs)->Ok_0;
    let h2 = run(h, lb, chs2)->Ok_0;
    let dw2 = choose|dw2: bool| #[trigger] dt_rel(c2, h2, dw2, pv) && (dw2 ==> (false || c.m.w is None));
    assert(keeps_ok(k, ks, c1, h2) && kept_known(ks, c2, h2));
    lemma_keeps_view_dt(k, ks, c1, c2, h2, dw2, pv);
}

/// **The keeps' checks after a loop, where `T` is kept**: as `theorem_loop_keeps_link`, with the
/// head's exact view.
pub proof fn theorem_loop_keeps_link_kept(ce: Cfg, c: Cfg, lb: Seq<Stmt>, chs: Seq<Ch>, k: Call,
    ks: Seq<KItem>, c1: Cfg, cr: ISet<nat>, pv: ISet<nat>)
    requires
        cinv(ce),
        cinv(c),
        cinv(head_view(ce, c, cr)),
        ce.m.t is Some || c.m.t is None,
        ce.m.w is Some ==> c.m.w is Some,
        ce.m.t is Some ==> c.m.t is Some,
        forall|v: nat| pv.contains(v) && ((crate::watched_stub::is_own_w(#[trigger] get(c.env, v))
            && c.m.w->Some_0.protected) || crate::watched_stub::is_own_t(get(c.env, v))) ==> (get(
            c.env, v) == get(ce.env, v) || cr.contains(v)),
        stmts_ok(lb, pv),
        chs.len() == lb.len(),
        run(c, lb, chs) is Ok,
        forall|chs2: Seq<Ch>| chs2.len() == lb.len() ==> !kani_fails(#[trigger] run(head_view(ce, c, cr),
            lb, chs2)),
        forall|chs2: Seq<Ch>| chs2.len() == lb.len() && (#[trigger] run(head_view(ce, c, cr), lb, chs2))
            is Ok ==> keeps_ok(k, ks, c1, run(head_view(ce, c, cr), lb, chs2)->Ok_0) && kept_known(ks,
            run(c, lb, chs)->Ok_0, run(head_view(ce, c, cr), lb, chs2)->Ok_0),
        c1.m.w is Some ==> ce.m.w is Some,
        c1.m.t is Some ==> ce.m.t is Some,
    ensures keeps_ok(k, ks, c1, run(c, lb, chs)->Ok_0),
{
    let h = head_view(ce, c, cr);
    let cs = er_cfg(ce, c, cr);
    assert forall|v: nat| #[trigger] get(cs.env, v) == get(c.env, v) || (crate::watched_stub::is_own_w(
        get(c.env, v)) && !c.m.w->Some_0.protected && get(cs.env, v) == crate::watched_stub::plain(get(
        c.env, v))) by {}
    assert(er_rel(c, cs));
    assert forall|v: nat| cs.env.dom().contains(v) implies crate::watched_stub::ptr_ok(cs.m,
        #[trigger] cs.env[v]) by {
        assert(crate::watched_stub::ptr_ok(c.m, c.env[v]));
    }
    assert(cinv(cs));
    assert(h.m == c.m);
    assert forall|v: nat| crate::watched_stub::var_rel(#[trigger] get(cs.env, v), get(h.env, v), false,
        false, pv.contains(v)) by {
        lemma_get_ok(c.m, c.env, v);
        lemma_get_ok(ce.m, ce.env, v);
    }
    if c.m.w is Some {
        crate::watched_stub::lemma_dom_refl(c.m.w->Some_0);
    }
    if c.m.t is Some {
        crate::watched_stub::lemma_dom_refl(c.m.t->Some_0);
    }
    assert(rel(cs, h, false, false, pv));
    assert(exact(cs, h, false, false));
    lemma_er_run(c, cs, lb, chs);
    lemma_xrun_fin(cs, h, false, false, pv, lb, chs);
    let chs2 = choose|r: Seq<Ch>| #[trigger] xfin(cs, h, false, false, pv, lb, chs, r);
    assert(!kani_fails(run(h, lb, chs2)));
    assert(run(h, lb, chs2) is Ok);
    let c2 = run(c, lb, chs)->Ok_0;
    let cs2 = run(cs, lb, chs)->Ok_0;
    let h2 = run(h, lb, chs2)->Ok_0;
    let (dw2, dt2) = choose|dw2: bool, dt2: bool| #[trigger] rel(cs2, h2, dw2, dt2, pv) && exact(cs2,
        h2, dw2, dt2) && (dw2 ==> (false || cs.m.w is None)) && (dt2 ==> (false || cs.m.t is None)) && (
        false ==> dw2) && (false ==> dt2);
    assert(keeps_ok(k, ks, c1, h2) && kept_known(ks, c2, h2));
    assert(er_rel(c2, cs2));
    lemma_keeps_view_x(k, ks, c1, c2, cs2, h2, dw2, dt2, pv);
}

} // verus!
