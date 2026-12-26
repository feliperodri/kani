// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! `kani::alias::on_path` in a loop's invariant: the head assumes it of a pointer and each latch
//! checks it. It reads every filled slot that is not Disabled, so it does not carry from the latch
//! to the head's view of the real state as the other clauses do: where an iteration filled `W`
//! through a pointer whose tag Kani lost, the real `W` is filled and Kani's is free (`dw` in
//! `dt_rel` and `rel`), the view keeps the real `W`, and no pointer Kani holds has its bit. The view
//! can then fail `on_path` where Kani's latch state met it.
//!
//! The head's choice for such a state is the view without that `W` (`hview`). `W` was free where
//! the loop started, so the head may leave it free (`lemma_hview_ok`); no pointer of the view has
//! its bit or is its own reference (`w_dead`), so the view without it is well formed; and from it
//! Kani's run follows the real run with `W` dead, as the simulations do for a `W` filled through a
//! lost pointer. So a failure of the real iteration is one Kani reports, and the latch's
//! conditions, the clauses and `on_path` carry from Kani's latch state to the next head's choice
//! (`theorem_loop_head_link_op`, `theorem_loop_head_link_kept_op`, their run forms). The code
//! after the loop runs from the same choice (`theorem_loop_end_link_op`,
//! `theorem_loop_keeps_link_op` and their forms where `T` is kept). The first head's choice is the
//! view (`lemma_hview_entry`).

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_stub::*;
use crate::watched_stub::{rel};
use crate::watched_stub_rec::*;
use crate::watched_stub_head_clauses::{LClause, lclause, lclause_wf, lvars_ok, unwritten,
    lemma_unwritten_run, lemma_view_get, var_agrees, lemma_cl_dt, lemma_cl_kept, lemma_var_dt,
    lemma_var_kept, usable_b, rel_b, consistent_b};
use crate::watched_stub_head::{lemma_head_pv_w, lemma_head_pv_t};
use crate::watched_stub_keep::{KItem, keep_ok, keeps_ok, kbelow_w};
use crate::watched_stub_after_call::{exact, xfin, xout, lemma_xrun_fin};
use crate::watched_stub_loop_end::{kept_known, lemma_keeps_view_dt, lemma_keeps_view_x};

verus! {

// =============================================================================================
// The head's choice
// =============================================================================================

/// The slots without `W`, and without its relation to `T`.
pub open spec fn drop_w_m(m: SMon) -> SMon {
    SMon { w: None, tw: false, wt: false, ..m }
}

/// At a head, a `W` that an iteration filled and that no pointer of the head's view reaches: none
/// has its bit or is its own reference.
pub open spec fn w_dead(ce: Cfg, c: Cfg, cr: ISet<nat>) -> bool {
    &&& ce.m.w is None
    &&& c.m.w is Some
    &&& forall|v: nat| no_w(#[trigger] get(head_view(ce, c, cr).env, v))
}

/// The head's choice for the real state `c`: its view, without `W` where `W` is dead.
pub open spec fn hview(ce: Cfg, c: Cfg, cr: ISet<nat>) -> Cfg {
    let h = head_view(ce, c, cr);
    if w_dead(ce, c, cr) {
        Cfg { m: drop_w_m(h.m), env: h.env }
    } else {
        h
    }
}

/// `on_path` of a pointer: every filled slot that is not Disabled is above it. The code fails an
/// unknown tag as undecided; the model takes it as true (the head assumes nothing of it).
pub open spec fn onpath_b(m: SMon, p: SPtr) -> bool {
    match p {
        SPtr::Tag { w, t, .. } => ((m.w is Some && m.w->Some_0.perm != Perm::Disabled) ==> w) && ((
            m.t is Some && m.t->Some_0.perm != Perm::Disabled) ==> t),
        SPtr::Unknown => true,
    }
}

/// Each variable `on_path` is assumed of is carried, or no statement of the iteration writes it.
pub open spec fn ops_ok(ops: Seq<nat>, cr: ISet<nat>, lb: Seq<Stmt>) -> bool {
    forall|j: int| 0 <= j < ops.len() ==> cr.contains(#[trigger] ops[j]) || unwritten(lb, ops[j])
}

/// `drop_t_p` keeps whether a pointer reaches `W`.
pub proof fn lemma_no_w_drop_t(p: SPtr)
    ensures no_w(drop_t_p(p)) == no_w(p),
{
}

/// The choice has the view's pointers.
pub proof fn lemma_hview_env(ce: Cfg, c: Cfg, cr: ISet<nat>)
    ensures
        hview(ce, c, cr).env == head_view(ce, c, cr).env,
        !w_dead(ce, c, cr) ==> hview(ce, c, cr) == head_view(ce, c, cr),
        w_dead(ce, c, cr) ==> hview(ce, c, cr) == (Cfg { m: drop_w_m(head_view(ce, c, cr).m),
            env: head_view(ce, c, cr).env }),
{
}

/// A well-formed state without a `W` that none of its pointers reaches is well formed.
pub proof fn lemma_drop_w_inv(h: Cfg)
    requires
        cinv(h),
        forall|v: nat| no_w(#[trigger] get(h.env, v)),
    ensures cinv(Cfg { m: drop_w_m(h.m), env: h.env }),
{
    let h2 = Cfg { m: drop_w_m(h.m), env: h.env };
    assert forall|v: nat| h2.env.dom().contains(v) implies ptr_ok(h2.m, #[trigger] h2.env[v]) by {
        assert(no_w(get(h.env, v)));
        lemma_get_ok(h.m, h.env, v);
    }
}

/// **The choice is one of the head's.** The head may leave free a `W` that was free where the loop
/// started.
pub proof fn lemma_hview_ok(ce: Cfg, c: Cfg, rr: spec_fn(WNode, WNode) -> bool, cr: ISet<nat>)
    requires head_ok(ce, head_view(ce, c, cr), rr, cr),
    ensures head_ok(ce, hview(ce, c, cr), rr, cr),
{
    lemma_hview_env(ce, c, cr);
    if w_dead(ce, c, cr) {
        lemma_drop_w_inv(head_view(ce, c, cr));
    }
}

/// **Every state a loop's real iterations reach at the head has its choice among the head's**
/// (`theorem_loop_head_complete` for `hview`).
pub proof fn theorem_loop_head_complete_op(ce: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>, rr: spec_fn(WNode,
    WNode) -> bool, cr: ISet<nat>)
    requires
        cinv(ce),
        prot_closed(ss),
        chs.len() == ss.len(),
        run(ce, ss, chs) is Ok,
        ce.m.w is Some ==> rr(ce.m.w->Some_0, run(ce, ss, chs)->Ok_0.m.w->Some_0),
        ce.m.t is Some ==> rr(ce.m.t->Some_0, run(ce, ss, chs)->Ok_0.m.t->Some_0),
        forall|v: nat| cr.contains(v) ==> (#[trigger] get(run(ce, ss, chs)->Ok_0.env, v)) is Tag,
    ensures head_ok(ce, hview(ce, run(ce, ss, chs)->Ok_0, cr), rr, cr),
{
    theorem_loop_head_complete(ce, ss, chs, rr, cr);
    lemma_hview_ok(ce, run(ce, ss, chs)->Ok_0, rr, cr);
}

/// At the first head the choice is the view: `W` is not dead where the loop starts.
pub proof fn lemma_hview_entry(ce: Cfg, cr: ISet<nat>)
    ensures hview(ce, ce, cr) == head_view(ce, ce, cr),
{
}

/// A clause that holds of a state holds of it without `W`: its pointers are the same and its
/// slots fewer.
pub proof fn lemma_cl_drop_w(ce: Cfg, h: Cfg, cl: LClause)
    requires lclause(ce, h, cl),
    ensures lclause(ce, Cfg { m: drop_w_m(h.m), env: h.env }, cl),
{
}

// =============================================================================================
// The start of Kani's run from the choice
// =============================================================================================

/// Where `T` is dropped: the real state and the choice are related with `W` dead where it is dead.
pub proof fn lemma_hview_dt(ce: Cfg, c: Cfg, cr: ISet<nat>, pv: ISet<nat>)
    requires
        cinv(ce),
        cinv(c),
        cinv(head_view(ce, c, cr)),
        ce.m.t is None,
        c.m.t is Some && !c.m.t->Some_0.protected,
        (ce.m.w is None && c.m.w is Some) ==> !c.m.w->Some_0.protected,
        forall|v: nat| pv.contains(v) && is_own_w(#[trigger] get(c.env, v)) && c.m.w->Some_0.protected
            ==> (get(c.env, v) == get(ce.env, v) || cr.contains(v)),
    ensures
        dt_rel(c, hview(ce, c, cr), w_dead(ce, c, cr), pv),
{
    let h0 = head_view(ce, c, cr);
    let h = hview(ce, c, cr);
    let d = w_dead(ce, c, cr);
    lemma_hview_env(ce, c, cr);
    assert forall|v: nat| #[trigger] get(h.env, v) == drop_t_p(get(c.env, v)) || get(h.env, v)
        is Unknown by {
        lemma_get_ok(ce.m, ce.env, v);
    }
    assert forall|v: nat| pv.contains(v) && is_own_w(#[trigger] get(c.env, v)) && !d
        && c.m.w->Some_0.protected implies get(h.env, v) == drop_t_p(get(c.env, v)) by {
        lemma_get_ok(ce.m, ce.env, v);
        lemma_get_ok(c.m, c.env, v);
    }
    if d {
        lemma_drop_w_inv(h0);
        assert forall|v: nat| d && (#[trigger] get(h.env, v)) is Tag implies no_w(get(c.env, v)) by {
            assert(no_w(get(h0.env, v)));
            assert(get(h.env, v) == drop_t_p(get(c.env, v)) || get(h.env, v) is Unknown);
            lemma_no_w_drop_t(get(c.env, v));
        }
    }
}

/// Where `T` is kept: the real state with the stale own references made plain (`er_cfg`) and the
/// choice are related exactly, with `W` dead where it is dead.
pub proof fn lemma_hview_kept(ce: Cfg, c: Cfg, cr: ISet<nat>, pv: ISet<nat>)
    requires
        cinv(ce),
        cinv(c),
        cinv(head_view(ce, c, cr)),
        ce.m.t is Some || c.m.t is None,
        ce.m.w is Some ==> c.m.w is Some,
        ce.m.t is Some ==> c.m.t is Some,
        (ce.m.w is None && c.m.w is Some) ==> (!c.m.w->Some_0.protected && !c.m.wt),
        forall|v: nat| pv.contains(v) && ((is_own_w(#[trigger] get(c.env, v)) && c.m.w->Some_0.protected)
            || is_own_t(get(c.env, v))) ==> (get(c.env, v) == get(ce.env, v) || cr.contains(v)),
    ensures
        er_rel(c, er_cfg(ce, c, cr)),
        cinv(er_cfg(ce, c, cr)),
        rel(er_cfg(ce, c, cr), hview(ce, c, cr), w_dead(ce, c, cr), false, pv),
        exact(er_cfg(ce, c, cr), hview(ce, c, cr), w_dead(ce, c, cr), false),
{
    let h0 = head_view(ce, c, cr);
    let h = hview(ce, c, cr);
    let d = w_dead(ce, c, cr);
    let cs = er_cfg(ce, c, cr);
    lemma_hview_env(ce, c, cr);
    assert forall|v: nat| #[trigger] get(cs.env, v) == get(c.env, v) || (is_own_w(get(c.env, v))
        && !c.m.w->Some_0.protected && get(cs.env, v) == plain(get(c.env, v))) by {}
    assert(er_rel(c, cs));
    assert forall|v: nat| cs.env.dom().contains(v) implies ptr_ok(cs.m, #[trigger] cs.env[v]) by {
        assert(ptr_ok(c.m, c.env[v]));
    }
    assert(cinv(cs));
    assert(h0.m == c.m);
    assert forall|v: nat| var_rel(#[trigger] get(cs.env, v), get(h0.env, v), false, false,
        pv.contains(v)) by {
        lemma_get_ok(c.m, c.env, v);
        lemma_get_ok(ce.m, ce.env, v);
    }
    if c.m.w is Some {
        lemma_dom_refl(c.m.w->Some_0);
    }
    if c.m.t is Some {
        lemma_dom_refl(c.m.t->Some_0);
    }
    if d {
        lemma_drop_w_inv(h0);
        assert forall|v: nat| var_rel(#[trigger] get(cs.env, v), get(h.env, v), true, false,
            pv.contains(v)) by {
            assert(var_rel(get(cs.env, v), get(h0.env, v), false, false, pv.contains(v)));
            assert(no_w(get(h0.env, v)));
        }
        assert(env_rel(cs.env, h.env, true, false, pv));
        assert(rel(cs, h, true, false, pv));
    } else {
        assert(env_rel(cs.env, h.env, false, false, pv));
        assert(rel(cs, h, false, false, pv));
    }
}

// =============================================================================================
// `on_path` at the next head
// =============================================================================================

/// Where `W` is dead in Kani's latch state, where `T` is dropped, it is dead at the next head.
pub proof fn lemma_dead_dt(ce: Cfg, c2: Cfg, h2: Cfg, pv: ISet<nat>, cr: ISet<nat>)
    requires
        cinv(ce),
        ce.m.w is None,
        ce.m.t is None,
        dt_rel(c2, h2, true, pv),
        forall|v: nat| cr.contains(v) ==> (#[trigger] get(h2.env, v)) is Tag,
    ensures w_dead(ce, c2, cr),
{
    assert forall|v: nat| no_w(#[trigger] get(head_view(ce, c2, cr).env, v)) by {
        lemma_view_get(ce, c2, cr, v);
        lemma_get_ok(ce.m, ce.env, v);
        if cr.contains(v) {
            assert(get(h2.env, v) is Tag);
            assert(get(h2.env, v) == drop_t_p(get(c2.env, v)) || get(h2.env, v) is Unknown);
            assert(no_w(get(c2.env, v)));
            lemma_no_w_drop_t(get(c2.env, v));
        }
    }
}

/// **`on_path` carries from Kani's latch state to the next head's choice, where `T` is dropped.**
/// The choice and the latch state have the same pointers where the clause reads them
/// (`lemma_var_dt`), no `T`, and the same `W` unless it is dead, in which case the choice has none.
pub proof fn lemma_op_dt(ce: Cfg, c: Cfg, c2: Cfg, h2: Cfg, dw2: bool, pv: ISet<nat>, cr: ISet<nat>,
    x: nat)
    requires
        cinv(ce),
        ce.m.t is None,
        dw2 ==> ce.m.w is None,
        dt_rel(c2, h2, dw2, pv),
        forall|v: nat| cr.contains(v) ==> (#[trigger] get(h2.env, v)) is Tag,
        var_agrees(ce, c, c2, h2, cr, x),
        onpath_b(h2.m, get(h2.env, x)),
    ensures onpath_b(hview(ce, c2, cr).m, get(hview(ce, c2, cr).env, x)),
{
    lemma_var_dt(ce, c, c2, h2, dw2, pv, cr, x);
    lemma_hview_env(ce, c2, cr);
    if dw2 {
        lemma_dead_dt(ce, c2, h2, pv, cr);
    }
}

/// Where `W` is dead in Kani's latch state, where `T` is kept, it is dead at the next head: a
/// carried pointer Kani knows is the real one, or the real own reference made plain, which keeps
/// `W`'s bit.
pub proof fn lemma_dead_kept(ce: Cfg, c2: Cfg, cs2: Cfg, h2: Cfg, dt2: bool, pv: ISet<nat>,
    cr: ISet<nat>)
    requires
        cinv(ce),
        cinv(c2),
        ce.m.w is None,
        er_rel(c2, cs2),
        rel(cs2, h2, true, dt2, pv),
        forall|v: nat| cr.contains(v) ==> (#[trigger] get(h2.env, v)) is Tag,
    ensures w_dead(ce, c2, cr),
{
    assert(c2.m == cs2.m);
    assert forall|v: nat| no_w(#[trigger] get(head_view(ce, c2, cr).env, v)) by {
        lemma_view_get(ce, c2, cr, v);
        lemma_get_ok(ce.m, ce.env, v);
        lemma_get_ok(c2.m, c2.env, v);
        if cr.contains(v) {
            lemma_var_rel(cs2.env, h2.env, true, dt2, pv, v);
            assert(get(h2.env, v) is Tag);
            assert(get(h2.env, v) == get(cs2.env, v));
            assert(no_w(get(cs2.env, v)));
            assert(get(cs2.env, v) == get(c2.env, v) || (is_own_w(get(c2.env, v)) && get(cs2.env, v)
                == plain(get(c2.env, v))));
            assert(no_w(get(c2.env, v)));
            lemma_no_w_drop_t(get(c2.env, v));
        }
    }
}

/// **`on_path` carries from Kani's latch state to the next head's choice, where `T` is kept.**
pub proof fn lemma_op_kept(ce: Cfg, c: Cfg, c2: Cfg, cs2: Cfg, h2: Cfg, dw2: bool, dt2: bool,
    pv: ISet<nat>, cr: ISet<nat>, x: nat)
    requires
        cinv(ce),
        cinv(c2),
        dw2 ==> ce.m.w is None,
        dt2 ==> ce.m.t is None,
        er_rel(c2, cs2),
        rel(cs2, h2, dw2, dt2, pv),
        exact(cs2, h2, dw2, dt2),
        forall|v: nat| cr.contains(v) ==> (#[trigger] get(h2.env, v)) is Tag,
        var_agrees(ce, c, c2, h2, cr, x),
        onpath_b(h2.m, get(h2.env, x)),
    ensures onpath_b(hview(ce, c2, cr).m, get(hview(ce, c2, cr).env, x)),
{
    lemma_var_kept(ce, c, c2, cs2, h2, dw2, dt2, pv, cr, x);
    lemma_hview_env(ce, c2, cr);
    assert(c2.m == cs2.m);
    if dw2 {
        lemma_dead_kept(ce, c2, cs2, h2, dt2, pv, cr);
    }
}

// =============================================================================================
// The latch links
// =============================================================================================

/// **The latch link with the clauses and `on_path`, where an iteration filled `T`**
/// (`theorem_loop_head_link_cl` from the head's choice `hview`). If none of Kani's runs of the
/// iteration from the choice fails as Kani reports, the real iteration does not either; if each
/// that reaches the latch meets the latch's conditions, the clauses `cls` and `on_path` of the
/// pointers in `ops`, the real iteration meets the latch's conditions where it reaches the latch,
/// and the next head's choice meets the clauses and `on_path`.
pub proof fn theorem_loop_head_link_op(ce: Cfg, c: Cfg, lb: Seq<Stmt>, chs: Seq<Ch>, rr: spec_fn(
    WNode, WNode) -> bool, cr: ISet<nat>, pv: ISet<nat>, cls: Seq<LClause>, ops: Seq<nat>)
    requires
        cinv(ce),
        cinv(c),
        cinv(head_view(ce, c, cr)),
        ce.m.t is None,
        c.m.t is Some && !c.m.t->Some_0.protected,
        ce.m.w is Some ==> c.m.w is Some,
        (ce.m.w is None && c.m.w is Some) ==> !c.m.w->Some_0.protected,
        forall|v: nat| pv.contains(v) && is_own_w(#[trigger] get(c.env, v)) && c.m.w->Some_0.protected
            ==> (get(c.env, v) == get(ce.env, v) || cr.contains(v)),
        stmts_ok(lb, pv),
        chs.len() == lb.len(),
        forall|chs2: Seq<Ch>| chs2.len() == lb.len() ==> !kani_fails(#[trigger] run(hview(ce, c, cr), lb,
            chs2)),
        forall|chs2: Seq<Ch>| chs2.len() == lb.len() && (#[trigger] run(hview(ce, c, cr), lb, chs2))
            is Ok ==> latch_ok(ce, run(hview(ce, c, cr), lb, chs2)->Ok_0, rr, cr),
        forall|j: int| 0 <= j < cls.len() ==> lclause_wf(ce, #[trigger] cls[j]) && lvars_ok(cls[j],
            cr, lb),
        forall|chs2: Seq<Ch>, j: int| chs2.len() == lb.len() && 0 <= j < cls.len() && (
            #[trigger] run(hview(ce, c, cr), lb, chs2)) is Ok ==> lclause(ce, run(hview(ce, c, cr), lb,
            chs2)->Ok_0, #[trigger] cls[j]),
        ops_ok(ops, cr, lb),
        forall|chs2: Seq<Ch>, j: int| chs2.len() == lb.len() && 0 <= j < ops.len() && (
            #[trigger] run(hview(ce, c, cr), lb, chs2)) is Ok ==> onpath_b(run(hview(ce, c, cr), lb,
            chs2)->Ok_0.m, get(run(hview(ce, c, cr), lb, chs2)->Ok_0.env, #[trigger] ops[j])),
    ensures
        !kani_fails(run(c, lb, chs)),
        run(c, lb, chs) is Ok ==> latch_ok(ce, run(c, lb, chs)->Ok_0, rr, cr),
        run(c, lb, chs) is Ok ==> forall|j: int| 0 <= j < cls.len() ==> lclause(ce, hview(ce, run(c,
            lb, chs)->Ok_0, cr), #[trigger] cls[j]),
        run(c, lb, chs) is Ok ==> forall|j: int| 0 <= j < ops.len() ==> onpath_b(hview(ce, run(c, lb,
            chs)->Ok_0, cr).m, get(hview(ce, run(c, lb, chs)->Ok_0, cr).env, #[trigger] ops[j])),
{
    let h = hview(ce, c, cr);
    let d = w_dead(ce, c, cr);
    lemma_hview_dt(ce, c, cr, pv);
    lemma_hview_env(ce, c, cr);
    lemma_dt_run(c, h, d, pv, lb, chs);
    let chs2 = choose|r: Seq<Ch>| #[trigger] dt_fin(c, h, d, pv, lb, chs, r);
    assert(!kani_fails(run(h, lb, chs2)));
    if run(c, lb, chs) is Ok {
        assert(run(h, lb, chs2) is Ok);
        let c2 = run(c, lb, chs)->Ok_0;
        let h2 = run(h, lb, chs2)->Ok_0;
        let dw2 = choose|dw2: bool| #[trigger] dt_rel(c2, h2, dw2, pv) && (dw2 ==> (d || c.m.w is None));
        assert(latch_ok(ce, h2, rr, cr));
        if ce.m.w is Some {
            assert(!d);
            assert(!dw2);
            assert(h2.m.w == c2.m.w);
        }
        assert forall|v: nat| cr.contains(v) implies (#[trigger] get(c2.env, v)) is Tag by {
            assert(get(h2.env, v) is Tag);
            assert(get(h2.env, v) == drop_t_p(get(c2.env, v)) || get(h2.env, v) is Unknown);
        }
        assert(latch_ok(ce, c2, rr, cr));
        assert(dw2 ==> ce.m.w is None);
        lemma_hview_env(ce, c2, cr);
        assert forall|x: nat| cr.contains(x) || unwritten(lb, x) implies var_agrees(ce, c, c2, h2, cr,
            x) by {
            if !cr.contains(x) {
                lemma_unwritten_run(c, lb, chs, x);
                lemma_unwritten_run(h, lb, chs2, x);
            }
        }
        assert forall|j: int| 0 <= j < cls.len() implies lclause(ce, hview(ce, c2, cr),
            #[trigger] cls[j]) by {
            let cl = cls[j];
            assert(lclause(ce, h2, cl));
            assert(lclause_wf(ce, cl) && lvars_ok(cl, cr, lb));
            lemma_cl_dt(ce, c, c2, h2, dw2, pv, cr, cl);
            if w_dead(ce, c2, cr) {
                lemma_cl_drop_w(ce, head_view(ce, c2, cr), cl);
            }
        }
        assert forall|j: int| 0 <= j < ops.len() implies onpath_b(hview(ce, c2, cr).m, get(hview(ce,
            c2, cr).env, #[trigger] ops[j])) by {
            let x = ops[j];
            assert(onpath_b(h2.m, get(h2.env, x)));
            assert(cr.contains(x) || unwritten(lb, x));
            lemma_op_dt(ce, c, c2, h2, dw2, pv, cr, x);
        }
    }
}

/// **The latch link with the clauses and `on_path`, where `T` is kept** (filled at entry, or free
/// at the head): as `theorem_loop_head_link_op`, with the choice related exactly.
pub proof fn theorem_loop_head_link_kept_op(ce: Cfg, c: Cfg, lb: Seq<Stmt>, chs: Seq<Ch>, rr:
    spec_fn(WNode, WNode) -> bool, cr: ISet<nat>, pv: ISet<nat>, cls: Seq<LClause>, ops: Seq<nat>)
    requires
        cinv(ce),
        cinv(c),
        cinv(head_view(ce, c, cr)),
        ce.m.t is Some || c.m.t is None,
        ce.m.w is Some ==> c.m.w is Some,
        ce.m.t is Some ==> c.m.t is Some,
        (ce.m.w is None && c.m.w is Some) ==> (!c.m.w->Some_0.protected && !c.m.wt),
        forall|v: nat| pv.contains(v) && ((is_own_w(#[trigger] get(c.env, v)) && c.m.w->Some_0.protected)
            || is_own_t(get(c.env, v))) ==> (get(c.env, v) == get(ce.env, v) || cr.contains(v)),
        stmts_ok(lb, pv),
        chs.len() == lb.len(),
        forall|chs2: Seq<Ch>| chs2.len() == lb.len() ==> !kani_fails(#[trigger] run(hview(ce, c, cr), lb,
            chs2)),
        forall|chs2: Seq<Ch>| chs2.len() == lb.len() && (#[trigger] run(hview(ce, c, cr), lb, chs2))
            is Ok ==> latch_ok(ce, run(hview(ce, c, cr), lb, chs2)->Ok_0, rr, cr),
        forall|j: int| 0 <= j < cls.len() ==> lclause_wf(ce, #[trigger] cls[j]) && lvars_ok(cls[j],
            cr, lb),
        forall|chs2: Seq<Ch>, j: int| chs2.len() == lb.len() && 0 <= j < cls.len() && (
            #[trigger] run(hview(ce, c, cr), lb, chs2)) is Ok ==> lclause(ce, run(hview(ce, c, cr), lb,
            chs2)->Ok_0, #[trigger] cls[j]),
        ops_ok(ops, cr, lb),
        forall|chs2: Seq<Ch>, j: int| chs2.len() == lb.len() && 0 <= j < ops.len() && (
            #[trigger] run(hview(ce, c, cr), lb, chs2)) is Ok ==> onpath_b(run(hview(ce, c, cr), lb,
            chs2)->Ok_0.m, get(run(hview(ce, c, cr), lb, chs2)->Ok_0.env, #[trigger] ops[j])),
    ensures
        !kani_fails(run(c, lb, chs)),
        run(c, lb, chs) is Ok ==> latch_ok(ce, run(c, lb, chs)->Ok_0, rr, cr),
        run(c, lb, chs) is Ok ==> forall|j: int| 0 <= j < cls.len() ==> lclause(ce, hview(ce, run(c,
            lb, chs)->Ok_0, cr), #[trigger] cls[j]),
        run(c, lb, chs) is Ok ==> forall|j: int| 0 <= j < ops.len() ==> onpath_b(hview(ce, run(c, lb,
            chs)->Ok_0, cr).m, get(hview(ce, run(c, lb, chs)->Ok_0, cr).env, #[trigger] ops[j])),
{
    let h = hview(ce, c, cr);
    let d = w_dead(ce, c, cr);
    let cs = er_cfg(ce, c, cr);
    lemma_hview_kept(ce, c, cr, pv);
    lemma_hview_env(ce, c, cr);
    lemma_er_run(c, cs, lb, chs);
    lemma_xrun_fin(cs, h, d, false, pv, lb, chs);
    let chs2 = choose|r: Seq<Ch>| #[trigger] xfin(cs, h, d, false, pv, lb, chs, r);
    assert(!kani_fails(run(h, lb, chs2)));
    if run(c, lb, chs) is Ok {
        assert(run(cs, lb, chs) is Ok);
        assert(run(h, lb, chs2) is Ok);
        let c2 = run(c, lb, chs)->Ok_0;
        let cs2 = run(cs, lb, chs)->Ok_0;
        let h2 = run(h, lb, chs2)->Ok_0;
        let (dw2, dt2) = choose|dw2: bool, dt2: bool| #[trigger] rel(cs2, h2, dw2, dt2, pv) && exact(
            cs2, h2, dw2, dt2) && (dw2 ==> (d || cs.m.w is None)) && (dt2 ==> (false || cs.m.t is None))
            && (d ==> dw2) && (false ==> dt2);
        assert(er_rel(c2, cs2));
        assert(c2.m == cs2.m);
        lemma_run_inv(c, lb, chs);
        assert(latch_ok(ce, h2, rr, cr));
        if ce.m.w is Some {
            assert(!dw2);
            assert(h2.m.w == cs2.m.w);
        }
        if ce.m.t is Some {
            assert(!dt2);
            assert(h2.m.t == cs2.m.t);
        }
        assert forall|v: nat| cr.contains(v) implies (#[trigger] get(c2.env, v)) is Tag by {
            assert(get(h2.env, v) is Tag);
            lemma_var_rel(cs2.env, h2.env, dw2, dt2, pv, v);
        }
        assert(latch_ok(ce, c2, rr, cr));
        assert(dw2 ==> ce.m.w is None);
        assert(dt2 ==> ce.m.t is None);
        lemma_hview_env(ce, c2, cr);
        assert forall|x: nat| cr.contains(x) || unwritten(lb, x) implies var_agrees(ce, c, c2, h2, cr,
            x) by {
            if !cr.contains(x) {
                lemma_unwritten_run(c, lb, chs, x);
                lemma_unwritten_run(h, lb, chs2, x);
            }
        }
        assert forall|j: int| 0 <= j < cls.len() implies lclause(ce, hview(ce, c2, cr),
            #[trigger] cls[j]) by {
            let cl = cls[j];
            assert(lclause(ce, h2, cl));
            assert(lclause_wf(ce, cl) && lvars_ok(cl, cr, lb));
            lemma_cl_kept(ce, c, c2, cs2, h2, dw2, dt2, pv, cr, cl);
            if w_dead(ce, c2, cr) {
                lemma_cl_drop_w(ce, head_view(ce, c2, cr), cl);
            }
        }
        assert forall|j: int| 0 <= j < ops.len() implies onpath_b(hview(ce, c2, cr).m, get(hview(ce,
            c2, cr).env, #[trigger] ops[j])) by {
            let x = ops[j];
            assert(onpath_b(h2.m, get(h2.env, x)));
            assert(cr.contains(x) || unwritten(lb, x));
            lemma_op_kept(ce, c, c2, cs2, h2, dw2, dt2, pv, cr, x);
        }
    }
}

// =============================================================================================
// At every head a run of the loop reaches
// =============================================================================================

/// **The latch link with the clauses and `on_path`, where an iteration filled `T`, at every head a
/// run of the loop reaches** (`theorem_loop_head_link_op` with its hypotheses on the head state
/// proved from the run `ss` of the iterations so far).
pub proof fn theorem_loop_head_link_run_op(ce: Cfg, ss: Seq<Stmt>, lb: Seq<Stmt>, chh: Seq<Ch>,
    chs: Seq<Ch>, rr: spec_fn(WNode, WNode) -> bool, cr: ISet<nat>, pv: ISet<nat>, cls: Seq<LClause>,
    ops: Seq<nat>)
    requires
        cinv(ce),
        prot_closed(ss),
        stmts_ok(ss, pv),
        stmts_ok(lb, pv),
        chh.len() == ss.len(),
        run(ce, ss, chh) is Ok,
        ce.m.t is None,
        run(ce, ss, chh)->Ok_0.m.t is Some,
        cinv(head_view(ce, run(ce, ss, chh)->Ok_0, cr)),
        chs.len() == lb.len(),
        forall|chs2: Seq<Ch>| chs2.len() == lb.len() ==> !kani_fails(#[trigger] run(hview(ce, run(ce, ss,
            chh)->Ok_0, cr), lb, chs2)),
        forall|chs2: Seq<Ch>| chs2.len() == lb.len() && (#[trigger] run(hview(ce, run(ce, ss,
            chh)->Ok_0, cr), lb, chs2)) is Ok ==> latch_ok(ce, run(hview(ce, run(ce, ss, chh)->Ok_0,
            cr), lb, chs2)->Ok_0, rr, cr),
        forall|j: int| 0 <= j < cls.len() ==> lclause_wf(ce, #[trigger] cls[j]) && lvars_ok(cls[j],
            cr, lb),
        forall|chs2: Seq<Ch>, j: int| chs2.len() == lb.len() && 0 <= j < cls.len() && (
            #[trigger] run(hview(ce, run(ce, ss, chh)->Ok_0, cr), lb, chs2)) is Ok ==> lclause(ce,
            run(hview(ce, run(ce, ss, chh)->Ok_0, cr), lb, chs2)->Ok_0, #[trigger] cls[j]),
        ops_ok(ops, cr, lb),
        forall|chs2: Seq<Ch>, j: int| chs2.len() == lb.len() && 0 <= j < ops.len() && (
            #[trigger] run(hview(ce, run(ce, ss, chh)->Ok_0, cr), lb, chs2)) is Ok ==> onpath_b(run(
            hview(ce, run(ce, ss, chh)->Ok_0, cr), lb, chs2)->Ok_0.m, get(run(hview(ce, run(ce, ss,
            chh)->Ok_0, cr), lb, chs2)->Ok_0.env, #[trigger] ops[j])),
    ensures
        !kani_fails(run(run(ce, ss, chh)->Ok_0, lb, chs)),
        run(run(ce, ss, chh)->Ok_0, lb, chs) is Ok ==> latch_ok(ce, run(run(ce, ss, chh)->Ok_0, lb,
            chs)->Ok_0, rr, cr),
        run(run(ce, ss, chh)->Ok_0, lb, chs) is Ok ==> forall|j: int| 0 <= j < cls.len() ==> lclause(
            ce, hview(ce, run(run(ce, ss, chh)->Ok_0, lb, chs)->Ok_0, cr), #[trigger] cls[j]),
        run(run(ce, ss, chh)->Ok_0, lb, chs) is Ok ==> forall|j: int| 0 <= j < ops.len() ==> onpath_b(
            hview(ce, run(run(ce, ss, chh)->Ok_0, lb, chs)->Ok_0, cr).m, get(hview(ce, run(run(ce, ss,
            chh)->Ok_0, lb, chs)->Ok_0, cr).env, #[trigger] ops[j])),
{
    let c = run(ce, ss, chh)->Ok_0;
    lemma_run_inv(ce, ss, chh);
    lemma_run_slots(ce, ss, chh);
    lemma_prot_closed_run(ce, ss, chh);
    lemma_head_pv_w(ce, ss, chh, pv);
    theorem_loop_head_link_op(ce, c, lb, chs, rr, cr, pv, cls, ops);
}

/// **The latch link with the clauses and `on_path` where `T` is kept, at every head a run of the
/// loop reaches** (`theorem_loop_head_link_kept_op` with its hypotheses on the head state proved).
pub proof fn theorem_loop_head_link_kept_run_op(ce: Cfg, ss: Seq<Stmt>, lb: Seq<Stmt>, chh: Seq<Ch>,
    chs: Seq<Ch>, rr: spec_fn(WNode, WNode) -> bool, cr: ISet<nat>, pv: ISet<nat>, cls: Seq<LClause>,
    ops: Seq<nat>)
    requires
        cinv(ce),
        prot_closed(ss),
        stmts_ok(ss, pv),
        stmts_ok(lb, pv),
        chh.len() == ss.len(),
        run(ce, ss, chh) is Ok,
        ce.m.t is Some || run(ce, ss, chh)->Ok_0.m.t is None,
        cinv(head_view(ce, run(ce, ss, chh)->Ok_0, cr)),
        chs.len() == lb.len(),
        forall|chs2: Seq<Ch>| chs2.len() == lb.len() ==> !kani_fails(#[trigger] run(hview(ce, run(ce, ss,
            chh)->Ok_0, cr), lb, chs2)),
        forall|chs2: Seq<Ch>| chs2.len() == lb.len() && (#[trigger] run(hview(ce, run(ce, ss,
            chh)->Ok_0, cr), lb, chs2)) is Ok ==> latch_ok(ce, run(hview(ce, run(ce, ss, chh)->Ok_0,
            cr), lb, chs2)->Ok_0, rr, cr),
        forall|j: int| 0 <= j < cls.len() ==> lclause_wf(ce, #[trigger] cls[j]) && lvars_ok(cls[j],
            cr, lb),
        forall|chs2: Seq<Ch>, j: int| chs2.len() == lb.len() && 0 <= j < cls.len() && (
            #[trigger] run(hview(ce, run(ce, ss, chh)->Ok_0, cr), lb, chs2)) is Ok ==> lclause(ce,
            run(hview(ce, run(ce, ss, chh)->Ok_0, cr), lb, chs2)->Ok_0, #[trigger] cls[j]),
        ops_ok(ops, cr, lb),
        forall|chs2: Seq<Ch>, j: int| chs2.len() == lb.len() && 0 <= j < ops.len() && (
            #[trigger] run(hview(ce, run(ce, ss, chh)->Ok_0, cr), lb, chs2)) is Ok ==> onpath_b(run(
            hview(ce, run(ce, ss, chh)->Ok_0, cr), lb, chs2)->Ok_0.m, get(run(hview(ce, run(ce, ss,
            chh)->Ok_0, cr), lb, chs2)->Ok_0.env, #[trigger] ops[j])),
    ensures
        !kani_fails(run(run(ce, ss, chh)->Ok_0, lb, chs)),
        run(run(ce, ss, chh)->Ok_0, lb, chs) is Ok ==> latch_ok(ce, run(run(ce, ss, chh)->Ok_0, lb,
            chs)->Ok_0, rr, cr),
        run(run(ce, ss, chh)->Ok_0, lb, chs) is Ok ==> forall|j: int| 0 <= j < cls.len() ==> lclause(
            ce, hview(ce, run(run(ce, ss, chh)->Ok_0, lb, chs)->Ok_0, cr), #[trigger] cls[j]),
        run(run(ce, ss, chh)->Ok_0, lb, chs) is Ok ==> forall|j: int| 0 <= j < ops.len() ==> onpath_b(
            hview(ce, run(run(ce, ss, chh)->Ok_0, lb, chs)->Ok_0, cr).m, get(hview(ce, run(run(ce, ss,
            chh)->Ok_0, lb, chs)->Ok_0, cr).env, #[trigger] ops[j])),
{
    let c = run(ce, ss, chh)->Ok_0;
    lemma_run_inv(ce, ss, chh);
    lemma_run_slots(ce, ss, chh);
    lemma_prot_closed_run(ce, ss, chh);
    lemma_head_pv_t(ce, ss, chh, pv);
    if ce.m.t is Some && ce.m.w is None {
        lemma_run_wt(ce, ss, chh);
    }
    theorem_loop_head_link_kept_op(ce, c, lb, chs, rr, cr, pv, cls, ops);
}

// =============================================================================================
// The code after the loop
// =============================================================================================

/// **The end check after a loop, where an iteration filled `T`**, from the head's choice
/// (`theorem_loop_end_link` for `hview`).
pub proof fn theorem_loop_end_link_op(ce: Cfg, c: Cfg, lb: Seq<Stmt>, chs: Seq<Ch>, m1: SMon,
    sm: SMon, cr: ISet<nat>, pv: ISet<nat>)
    requires
        cinv(ce),
        cinv(c),
        cinv(head_view(ce, c, cr)),
        ce.m.t is None,
        c.m.t is Some && !c.m.t->Some_0.protected,
        ce.m.w is Some ==> c.m.w is Some,
        (ce.m.w is None && c.m.w is Some) ==> !c.m.w->Some_0.protected,
        forall|v: nat| pv.contains(v) && is_own_w(#[trigger] get(c.env, v)) && c.m.w->Some_0.protected
            ==> (get(c.env, v) == get(ce.env, v) || cr.contains(v)),
        stmts_ok(lb, pv),
        chs.len() == lb.len(),
        forall|chs2: Seq<Ch>| chs2.len() == lb.len() ==> !kani_fails(#[trigger] run(hview(ce, c, cr), lb,
            chs2)),
        forall|chs2: Seq<Ch>| chs2.len() == lb.len() && (#[trigger] run(hview(ce, c, cr), lb, chs2))
            is Ok ==> endcheck(m1, sm, run(hview(ce, c, cr), lb, chs2)->Ok_0.m),
        m1.w is Some ==> ce.m.w is Some,
        m1.t is Some ==> ce.m.t is Some,
    ensures
        !kani_fails(run(c, lb, chs)),
        run(c, lb, chs) is Ok ==> endcheck(m1, sm, run(c, lb, chs)->Ok_0.m),
{
    let h = hview(ce, c, cr);
    let d = w_dead(ce, c, cr);
    lemma_hview_dt(ce, c, cr, pv);
    lemma_dt_run(c, h, d, pv, lb, chs);
    let chs2 = choose|r: Seq<Ch>| #[trigger] dt_fin(c, h, d, pv, lb, chs, r);
    assert(!kani_fails(run(h, lb, chs2)));
    if run(c, lb, chs) is Ok {
        assert(run(h, lb, chs2) is Ok);
        let c2 = run(c, lb, chs)->Ok_0;
        let h2 = run(h, lb, chs2)->Ok_0;
        let dw2 = choose|dw2: bool| #[trigger] dt_rel(c2, h2, dw2, pv) && (dw2 ==> (d || c.m.w is None));
        assert(endcheck(m1, sm, h2.m));
        if ce.m.w is Some {
            assert(!d);
            assert(!dw2);
            assert(h2.m.w == c2.m.w);
        }
    }
}

/// **The end check after a loop, where `T` is kept**, from the head's choice
/// (`theorem_loop_end_link_kept` for `hview`).
pub proof fn theorem_loop_end_link_kept_op(ce: Cfg, c: Cfg, lb: Seq<Stmt>, chs: Seq<Ch>, m1: SMon,
    sm: SMon, cr: ISet<nat>, pv: ISet<nat>)
    requires
        cinv(ce),
        cinv(c),
        cinv(head_view(ce, c, cr)),
        ce.m.t is Some || c.m.t is None,
        ce.m.w is Some ==> c.m.w is Some,
        ce.m.t is Some ==> c.m.t is Some,
        (ce.m.w is None && c.m.w is Some) ==> (!c.m.w->Some_0.protected && !c.m.wt),
        forall|v: nat| pv.contains(v) && ((is_own_w(#[trigger] get(c.env, v)) && c.m.w->Some_0.protected)
            || is_own_t(get(c.env, v))) ==> (get(c.env, v) == get(ce.env, v) || cr.contains(v)),
        stmts_ok(lb, pv),
        chs.len() == lb.len(),
        forall|chs2: Seq<Ch>| chs2.len() == lb.len() ==> !kani_fails(#[trigger] run(hview(ce, c, cr), lb,
            chs2)),
        forall|chs2: Seq<Ch>| chs2.len() == lb.len() && (#[trigger] run(hview(ce, c, cr), lb, chs2))
            is Ok ==> endcheck(m1, sm, run(hview(ce, c, cr), lb, chs2)->Ok_0.m),
        m1.w is Some ==> ce.m.w is Some,
        m1.t is Some ==> ce.m.t is Some,
    ensures
        !kani_fails(run(c, lb, chs)),
        run(c, lb, chs) is Ok ==> endcheck(m1, sm, run(c, lb, chs)->Ok_0.m),
{
    let h = hview(ce, c, cr);
    let d = w_dead(ce, c, cr);
    let cs = er_cfg(ce, c, cr);
    lemma_hview_kept(ce, c, cr, pv);
    lemma_er_run(c, cs, lb, chs);
    lemma_xrun_fin(cs, h, d, false, pv, lb, chs);
    let chs2 = choose|r: Seq<Ch>| #[trigger] xfin(cs, h, d, false, pv, lb, chs, r);
    assert(!kani_fails(run(h, lb, chs2)));
    if run(c, lb, chs) is Ok {
        assert(run(cs, lb, chs) is Ok);
        assert(run(h, lb, chs2) is Ok);
        let c2 = run(c, lb, chs)->Ok_0;
        let cs2 = run(cs, lb, chs)->Ok_0;
        let h2 = run(h, lb, chs2)->Ok_0;
        let (dw2, dt2) = choose|dw2: bool, dt2: bool| #[trigger] rel(cs2, h2, dw2, dt2, pv) && exact(
            cs2, h2, dw2, dt2) && (dw2 ==> (d || cs.m.w is None)) && (dt2 ==> (false || cs.m.t is None))
            && (d ==> dw2) && (false ==> dt2);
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
}

/// **The keeps' checks after a loop, where an iteration filled `T`**, from the head's choice
/// (`theorem_loop_keeps_link` for `hview`).
pub proof fn theorem_loop_keeps_link_op(ce: Cfg, c: Cfg, lb: Seq<Stmt>, chs: Seq<Ch>, k: Call,
    ks: Seq<KItem>, c1: Cfg, cr: ISet<nat>, pv: ISet<nat>)
    requires
        cinv(ce),
        cinv(c),
        cinv(head_view(ce, c, cr)),
        ce.m.t is None,
        c.m.t is Some && !c.m.t->Some_0.protected,
        ce.m.w is Some ==> c.m.w is Some,
        (ce.m.w is None && c.m.w is Some) ==> !c.m.w->Some_0.protected,
        forall|v: nat| pv.contains(v) && is_own_w(#[trigger] get(c.env, v)) && c.m.w->Some_0.protected
            ==> (get(c.env, v) == get(ce.env, v) || cr.contains(v)),
        stmts_ok(lb, pv),
        chs.len() == lb.len(),
        forall|chs2: Seq<Ch>| chs2.len() == lb.len() ==> !kani_fails(#[trigger] run(hview(ce, c, cr), lb,
            chs2)),
        forall|chs2: Seq<Ch>| chs2.len() == lb.len() && (#[trigger] run(hview(ce, c, cr), lb, chs2))
            is Ok ==> keeps_ok(k, ks, c1, run(hview(ce, c, cr), lb, chs2)->Ok_0) && kept_known(ks,
            run(c, lb, chs)->Ok_0, run(hview(ce, c, cr), lb, chs2)->Ok_0),
        c1.m.w is Some ==> ce.m.w is Some,
        c1.m.t is Some ==> ce.m.t is Some,
    ensures
        !kani_fails(run(c, lb, chs)),
        run(c, lb, chs) is Ok ==> keeps_ok(k, ks, c1, run(c, lb, chs)->Ok_0),
{
    let h = hview(ce, c, cr);
    let d = w_dead(ce, c, cr);
    lemma_hview_dt(ce, c, cr, pv);
    lemma_dt_run(c, h, d, pv, lb, chs);
    let chs2 = choose|r: Seq<Ch>| #[trigger] dt_fin(c, h, d, pv, lb, chs, r);
    assert(!kani_fails(run(h, lb, chs2)));
    if run(c, lb, chs) is Ok {
        assert(run(h, lb, chs2) is Ok);
        let c2 = run(c, lb, chs)->Ok_0;
        let h2 = run(h, lb, chs2)->Ok_0;
        let dw2 = choose|dw2: bool| #[trigger] dt_rel(c2, h2, dw2, pv) && (dw2 ==> (d || c.m.w is None));
        assert(keeps_ok(k, ks, c1, h2) && kept_known(ks, c2, h2));
        lemma_keeps_view_dt(k, ks, c1, c2, h2, dw2, pv);
    }
}

/// **The keeps' checks after a loop, where `T` is kept**, from the head's choice
/// (`theorem_loop_keeps_link_kept` for `hview`).
pub proof fn theorem_loop_keeps_link_kept_op(ce: Cfg, c: Cfg, lb: Seq<Stmt>, chs: Seq<Ch>, k: Call,
    ks: Seq<KItem>, c1: Cfg, cr: ISet<nat>, pv: ISet<nat>)
    requires
        cinv(ce),
        cinv(c),
        cinv(head_view(ce, c, cr)),
        ce.m.t is Some || c.m.t is None,
        ce.m.w is Some ==> c.m.w is Some,
        ce.m.t is Some ==> c.m.t is Some,
        (ce.m.w is None && c.m.w is Some) ==> (!c.m.w->Some_0.protected && !c.m.wt),
        forall|v: nat| pv.contains(v) && ((is_own_w(#[trigger] get(c.env, v)) && c.m.w->Some_0.protected)
            || is_own_t(get(c.env, v))) ==> (get(c.env, v) == get(ce.env, v) || cr.contains(v)),
        stmts_ok(lb, pv),
        chs.len() == lb.len(),
        forall|chs2: Seq<Ch>| chs2.len() == lb.len() ==> !kani_fails(#[trigger] run(hview(ce, c, cr), lb,
            chs2)),
        forall|chs2: Seq<Ch>| chs2.len() == lb.len() && (#[trigger] run(hview(ce, c, cr), lb, chs2))
            is Ok ==> keeps_ok(k, ks, c1, run(hview(ce, c, cr), lb, chs2)->Ok_0) && kept_known(ks,
            run(c, lb, chs)->Ok_0, run(hview(ce, c, cr), lb, chs2)->Ok_0),
        c1.m.w is Some ==> ce.m.w is Some,
        c1.m.t is Some ==> ce.m.t is Some,
    ensures
        !kani_fails(run(c, lb, chs)),
        run(c, lb, chs) is Ok ==> keeps_ok(k, ks, c1, run(c, lb, chs)->Ok_0),
{
    let h = hview(ce, c, cr);
    let d = w_dead(ce, c, cr);
    let cs = er_cfg(ce, c, cr);
    lemma_hview_kept(ce, c, cr, pv);
    lemma_er_run(c, cs, lb, chs);
    lemma_xrun_fin(cs, h, d, false, pv, lb, chs);
    let chs2 = choose|r: Seq<Ch>| #[trigger] xfin(cs, h, d, false, pv, lb, chs, r);
    assert(!kani_fails(run(h, lb, chs2)));
    if run(c, lb, chs) is Ok {
        assert(run(cs, lb, chs) is Ok);
        assert(run(h, lb, chs2) is Ok);
        let c2 = run(c, lb, chs)->Ok_0;
        let cs2 = run(cs, lb, chs)->Ok_0;
        let h2 = run(h, lb, chs2)->Ok_0;
        let (dw2, dt2) = choose|dw2: bool, dt2: bool| #[trigger] rel(cs2, h2, dw2, dt2, pv) && exact(
            cs2, h2, dw2, dt2) && (dw2 ==> (d || cs.m.w is None)) && (dt2 ==> (false || cs.m.t is None))
            && (d ==> dw2) && (false ==> dt2);
        assert(keeps_ok(k, ks, c1, h2) && kept_known(ks, c2, h2));
        assert(er_rel(c2, cs2));
        lemma_keeps_view_x(k, ks, c1, c2, cs2, h2, dw2, dt2, pv);
    }
}

} // verus!
