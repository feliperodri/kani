// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! The clauses a loop head assumes besides the roots relation and `known`, from the latch to the
//! next head. Kani checks them where each iteration ends, on its own runs from the head's view,
//! and assumes them at the head: each carried pointer's `usable` and the plain monitor's
//! `usable` of a pointer the loop does not write (`Usable`, for the slots its masks name: every
//! slot for a carried pointer, `W` where its check passed at the start for the plain monitor's),
//! the relation between the slots above
//! two pointers that held where the loop started (`Rel`), and the clause that a carried root's
//! accesses are ones the head's roots allow (`Consistent`). For the head to keep the real run,
//! the head's view of the real state at the next head must meet them. `latch_ok` and the latch
//! theorems carry the roots relation and `known`; `theorem_loop_head_link_cl` (where `T` is
//! dropped) and `theorem_loop_head_link_kept_cl` (where `T` is kept) carry these too: where
//! every run of Kani's from the head's view that reaches the latch meets them, the head's view of
//! the real latch state meets them.
//!
//! Each clause reads the pointers' bits, and `Usable` the slots above them. At the latch the
//! head's view of the real state and Kani's state agree on what the clauses read: a carried
//! pointer has the same bits in both (`known` holds in Kani's run, so its tag is the real one,
//! less `T` where `T` is dropped); a pointer that no statement of the iteration writes has the
//! same value in both; a slot above such a pointer is the same in both, since where the slot
//! differs (a real `W` that Kani's run did not fill, or a dropped `T`) no pointer Kani holds has
//! its bit. A clause's constants come from where the loop started, and none reads `T` where `T`
//! was free there (`lclause_wf`).

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_stub::*;
use crate::watched_stub_rec::{head_view, drop_t_p, latch_ok, dt_rel, dt_fin, lemma_dt_run,
    theorem_loop_head_link, theorem_loop_head_link_kept, er_rel, er_cfg, lemma_er_run};
use crate::watched_stub_alias::slot_usable;
use crate::watched_stub_head::{lemma_head_pv_w, lemma_head_pv_t};

verus! {

// =============================================================================================
// The clauses
// =============================================================================================

/// A clause the head assumes and the latch checks.
pub enum LClause {
    /// Every filled slot above the pointer in `v`, among `W` (where `mw`) and `T` (where `mt`), lets
    /// it read, or write (`wr`).
    Usable { v: nat, wr: bool, mw: bool, mt: bool },
    /// The slots above the pointer in `v`, among `W` (where `mw`) and `T` (where `mt`), are above
    /// the pointer in `u`.
    Rel { v: nat, u: nat, mw: bool, mt: bool },
    /// The pointer in `v` is below the common roots' slots (`cw`, `ct`), and for a write, below
    /// the writers' (`ww`, `wt`), with every slot its writes may activate among the active ones
    /// (`aw`, `at`): the slots above it for an exact root (`ex`), else also every slot below one
    /// of those (as the start's ancestors say).
    Consistent { v: nat, wr: bool, cw: bool, ct: bool, ww: bool, wt: bool, aw: bool, at: bool,
        ex: bool },
}

/// `usable` on the slots the masks name; a pointer whose tag the checks do not know has no slot
/// above it the checks know.
pub open spec fn usable_b(m: SMon, p: SPtr, wr: bool, mw: bool, mt: bool) -> bool {
    match p {
        SPtr::Tag { w, t, .. } => (w && mw ==> slot_usable(m.w, wr)) && (t && mt ==> slot_usable(m.t,
            wr)),
        SPtr::Unknown => true,
    }
}

/// The relation; a pointer whose tag the checks do not know is in every relation.
pub open spec fn rel_b(p: SPtr, q: SPtr, mw: bool, mt: bool) -> bool {
    match (p, q) {
        (SPtr::Tag { w: pw, t: pt, .. }, SPtr::Tag { w: qw, t: qt, .. }) => ((pw && mw) ==> qw)
            && ((pt && mt) ==> qt),
        _ => true,
    }
}

/// The roots' consistency, with the start's relation of the slots (`me`).
pub open spec fn consistent_b(me: SMon, p: SPtr, wr: bool, cw: bool, ct: bool, ww: bool, wt: bool,
    aw: bool, at: bool, ex: bool) -> bool {
    match p {
        SPtr::Tag { w, t, .. } => {
            let hw = w || (!ex && me.tw && t);
            let ht = t || (!ex && me.wt && w);
            &&& cw ==> w
            &&& ct ==> t
            &&& wr ==> ((ww ==> w) && (wt ==> t) && (hw ==> aw) && (ht ==> at))
        },
        SPtr::Unknown => true,
    }
}

pub open spec fn lclause(ce: Cfg, c: Cfg, cl: LClause) -> bool {
    match cl {
        LClause::Usable { v, wr, mw, mt } => usable_b(c.m, get(c.env, v), wr, mw, mt),
        LClause::Rel { v, u, mw, mt } => rel_b(get(c.env, v), get(c.env, u), mw, mt),
        LClause::Consistent { v, wr, cw, ct, ww, wt, aw, at, ex } => consistent_b(ce.m, get(c.env,
            v), wr, cw, ct, ww, wt, aw, at, ex),
    }
}

/// The clause's constants come from the start: none reads `T` where `T` was free there.
pub open spec fn lclause_wf(ce: Cfg, cl: LClause) -> bool {
    match cl {
        LClause::Usable { .. } => true,
        LClause::Rel { mt, .. } => mt ==> ce.m.t is Some,
        LClause::Consistent { ct, wt, at, .. } => ce.m.t is None ==> (!ct && !wt && at),
    }
}

/// A statement that writes the variable `u`.
pub open spec fn writes(st: Stmt, u: nat) -> bool {
    match st {
        Stmt::Retag { dst, .. } => dst == u,
        Stmt::Copy { dst, .. } => dst == u,
        Stmt::Pass { dst, .. } => dst == u,
        Stmt::Forget { dst } => dst == u,
        Stmt::Root { dst } => dst == u,
        Stmt::Keep { dst, .. } => dst == u,
        _ => false,
    }
}

/// No statement of the iteration writes `u`.
pub open spec fn unwritten(ss: Seq<Stmt>, u: nat) -> bool {
    forall|i: int| 0 <= i < ss.len() ==> !writes(#[trigger] ss[i], u)
}

/// Each variable the clause reads is carried, or no statement of the iteration writes it.
pub open spec fn lvars_ok(cl: LClause, cr: ISet<nat>, lb: Seq<Stmt>) -> bool {
    match cl {
        LClause::Usable { v, .. } => cr.contains(v) || unwritten(lb, v),
        LClause::Rel { v, u, .. } => (cr.contains(v) || unwritten(lb, v)) && (cr.contains(u)
            || unwritten(lb, u)),
        LClause::Consistent { v, .. } => cr.contains(v) || unwritten(lb, v),
    }
}

/// A variable that no statement writes keeps its pointer.
pub proof fn lemma_unwritten_run(c: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>, u: nat)
    requires
        unwritten(ss, u),
        chs.len() == ss.len(),
        run(c, ss, chs) is Ok,
    ensures
        get(run(c, ss, chs)->Ok_0.env, u) == get(c.env, u),
    decreases ss.len(),
{
    if ss.len() > 0 {
        let st = ss[0];
        assert(!writes(st, u));
        let o = sstep(c, st, chs[0]);
        assert(o is Ok);
        let c2 = o->Ok_0;
        assert(get(c2.env, u) == get(c.env, u));
        assert(unwritten(ss.drop_first(), u)) by {
            assert forall|i: int| 0 <= i < ss.drop_first().len() implies !writes(
                #[trigger] ss.drop_first()[i], u) by {
                assert(ss.drop_first()[i] == ss[i + 1]);
            }
        }
        lemma_unwritten_run(c2, ss.drop_first(), chs.drop_first(), u);
    }
}

/// A variable of the head's view.
pub proof fn lemma_view_get(ce: Cfg, cn: Cfg, cr: ISet<nat>, x: nat)
    ensures
        get(head_view(ce, cn, cr).env, x) == (if cr.contains(x) {
            if ce.m.t is None { drop_t_p(get(cn.env, x)) } else { get(cn.env, x) }
        } else if get(cn.env, x) == get(ce.env, x) {
            get(ce.env, x)
        } else {
            SPtr::Unknown
        }),
{
    let h = head_view(ce, cn, cr);
    if !h.env.dom().contains(x) {
        assert(!cn.env.dom().contains(x) && !ce.env.dom().contains(x));
    }
}

// =============================================================================================
// Where `T` is dropped
// =============================================================================================

/// What a variable the clause reads is at the latch, in the head's view of the real state and in
/// Kani's state, where `T` is dropped.
pub open spec fn var_agrees(ce: Cfg, c: Cfg, c2: Cfg, h2: Cfg, cr: ISet<nat>, x: nat) -> bool {
    cr.contains(x) || (get(c2.env, x) == get(c.env, x) && get(h2.env, x) == get(head_view(ce, c,
        cr).env, x))
}

pub proof fn lemma_var_dt(ce: Cfg, c: Cfg, c2: Cfg, h2: Cfg, dw2: bool, pv: ISet<nat>, cr: ISet<nat>,
    x: nat)
    requires
        cinv(ce),
        ce.m.t is None,
        dt_rel(c2, h2, dw2, pv),
        cr.contains(x) ==> get(h2.env, x) is Tag,
        var_agrees(ce, c, c2, h2, cr, x),
    ensures
        get(head_view(ce, c2, cr).env, x) == get(h2.env, x),
        get(h2.env, x) is Tag ==> !get(h2.env, x)->Tag_t,
        dw2 && get(h2.env, x) is Tag ==> !get(h2.env, x)->Tag_w,
{
    lemma_view_get(ce, c2, cr, x);
    lemma_view_get(ce, c, cr, x);
    lemma_get_ok(ce.m, ce.env, x);
    let p2 = get(h2.env, x);
    if cr.contains(x) {
        assert(p2 == drop_t_p(get(c2.env, x)) || p2 is Unknown);
        assert(p2 == drop_t_p(get(c2.env, x)));
        if dw2 {
            assert(no_w(get(c2.env, x)));
        }
    } else {
        assert(get(c2.env, x) == get(c.env, x));
        if p2 is Tag {
            assert(get(c.env, x) == get(ce.env, x));
            assert(p2 == get(ce.env, x));
            if dw2 {
                assert(p2 == drop_t_p(get(c2.env, x)) || p2 is Unknown);
                assert(no_w(get(c2.env, x)));
            }
        }
    }
}

/// **A clause carries from Kani's latch state to the head's view of the real one, where `T` is
/// dropped.**
pub proof fn lemma_cl_dt(ce: Cfg, c: Cfg, c2: Cfg, h2: Cfg, dw2: bool, pv: ISet<nat>, cr: ISet<nat>,
    cl: LClause)
    requires
        cinv(ce),
        ce.m.t is None,
        dt_rel(c2, h2, dw2, pv),
        forall|v: nat| cr.contains(v) ==> (#[trigger] get(h2.env, v)) is Tag,
        lclause_wf(ce, cl),
        match cl {
            LClause::Usable { v, .. } => var_agrees(ce, c, c2, h2, cr, v),
            LClause::Rel { v, u, .. } => var_agrees(ce, c, c2, h2, cr, v) && var_agrees(ce, c, c2,
                h2, cr, u),
            LClause::Consistent { v, .. } => var_agrees(ce, c, c2, h2, cr, v),
        },
        lclause(ce, h2, cl),
    ensures
        lclause(ce, head_view(ce, c2, cr), cl),
{
    let hv = head_view(ce, c2, cr);
    match cl {
        LClause::Usable { v, .. } => {
            lemma_var_dt(ce, c, c2, h2, dw2, pv, cr, v);
            let p = get(h2.env, v);
            if let SPtr::Tag { w, t, .. } = p {
                if w {
                    assert(!dw2);
                    assert(hv.m.w == c2.m.w);
                    assert(h2.m.w == c2.m.w);
                }
                assert(!t);
            }
        },
        LClause::Rel { v, u, .. } => {
            lemma_var_dt(ce, c, c2, h2, dw2, pv, cr, v);
            lemma_var_dt(ce, c, c2, h2, dw2, pv, cr, u);
        },
        LClause::Consistent { v, .. } => {
            lemma_var_dt(ce, c, c2, h2, dw2, pv, cr, v);
        },
    }
}

/// **The latch link with the clauses, where an iteration filled `T`** (`theorem_loop_head_link`
/// with `cls`): if every run of Kani's from the head's view that reaches the latch meets the
/// clauses, besides `latch_ok`, the head's view of the real latch state meets them.
pub proof fn theorem_loop_head_link_cl(ce: Cfg, c: Cfg, lb: Seq<Stmt>, chs: Seq<Ch>, rr: spec_fn(
    WNode, WNode) -> bool, cr: ISet<nat>, pv: ISet<nat>, cls: Seq<LClause>)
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
            is Ok ==> latch_ok(ce, run(head_view(ce, c, cr), lb, chs2)->Ok_0, rr, cr),
        forall|j: int| 0 <= j < cls.len() ==> lclause_wf(ce, #[trigger] cls[j]) && lvars_ok(cls[j],
            cr, lb),
        forall|chs2: Seq<Ch>, j: int| chs2.len() == lb.len() && 0 <= j < cls.len() && (
            #[trigger] run(head_view(ce, c, cr), lb, chs2)) is Ok ==> lclause(ce, run(head_view(ce, c,
            cr), lb, chs2)->Ok_0, #[trigger] cls[j]),
    ensures
        latch_ok(ce, run(c, lb, chs)->Ok_0, rr, cr),
        forall|j: int| 0 <= j < cls.len() ==> lclause(ce, head_view(ce, run(c, lb, chs)->Ok_0, cr),
            #[trigger] cls[j]),
{
    theorem_loop_head_link(ce, c, lb, chs, rr, cr, pv);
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
    assert(latch_ok(ce, h2, rr, cr));
    assert forall|j: int| 0 <= j < cls.len() implies lclause(ce, head_view(ce, c2, cr),
        #[trigger] cls[j]) by {
        let cl = cls[j];
        assert(lclause(ce, h2, cl));
        assert(lclause_wf(ce, cl) && lvars_ok(cl, cr, lb));
        assert forall|x: nat| cr.contains(x) || unwritten(lb, x) implies var_agrees(ce, c, c2, h2, cr,
            x) by {
            if !cr.contains(x) {
                lemma_unwritten_run(c, lb, chs, x);
                lemma_unwritten_run(h, lb, chs2, x);
            }
        }
        lemma_cl_dt(ce, c, c2, h2, dw2, pv, cr, cl);
    }
}

// =============================================================================================
// Where `T` is kept
// =============================================================================================

pub proof fn lemma_var_kept(ce: Cfg, c: Cfg, c2: Cfg, cs2: Cfg, h2: Cfg, dw2: bool, dt2: bool,
    pv: ISet<nat>, cr: ISet<nat>, x: nat)
    requires
        cinv(ce),
        er_rel(c2, cs2),
        crate::watched_stub::env_rel(cs2.env, h2.env, dw2, dt2, pv),
        cr.contains(x) ==> get(h2.env, x) is Tag,
        var_agrees(ce, c, c2, h2, cr, x),
    ensures
        ({
            let pv2 = get(head_view(ce, c2, cr).env, x);
            let p2 = get(h2.env, x);
            &&& (pv2 is Unknown) == (p2 is Unknown)
            &&& p2 is Tag ==> pv2->Tag_w == p2->Tag_w
            &&& p2 is Tag && ce.m.t is Some ==> pv2->Tag_t == p2->Tag_t
            &&& p2 is Tag && ce.m.t is None ==> (!pv2->Tag_t || pv2->Tag_t == p2->Tag_t)
            &&& dw2 && p2 is Tag ==> !p2->Tag_w
            &&& dt2 && p2 is Tag ==> !p2->Tag_t
        }),
{
    lemma_view_get(ce, c2, cr, x);
    lemma_view_get(ce, c, cr, x);
    crate::watched_stub::lemma_var_rel(cs2.env, h2.env, dw2, dt2, pv, x);
    let p2 = get(h2.env, x);
    let b2 = get(c2.env, x);
    let bs2 = get(cs2.env, x);
    assert(bs2 == b2 || (crate::watched_stub::is_own_w(b2) && bs2 == crate::watched_stub::plain(b2)));
    if p2 is Tag {
        assert(p2 == bs2);
    }
    if !cr.contains(x) {
        assert(get(c2.env, x) == get(c.env, x));
    }
}

/// `usable` of a slot is kept where the slot is the same.
pub proof fn lemma_cl_kept(ce: Cfg, c: Cfg, c2: Cfg, cs2: Cfg, h2: Cfg, dw2: bool, dt2: bool,
    pv: ISet<nat>, cr: ISet<nat>, cl: LClause)
    requires
        cinv(ce),
        ce.m.t is Some || c.m.t is None,
        er_rel(c2, cs2),
        crate::watched_stub::rel(cs2, h2, dw2, dt2, pv),
        crate::watched_stub_after_call::exact(cs2, h2, dw2, dt2),
        forall|v: nat| cr.contains(v) ==> (#[trigger] get(h2.env, v)) is Tag,
        lclause_wf(ce, cl),
        match cl {
            LClause::Usable { v, .. } => var_agrees(ce, c, c2, h2, cr, v),
            LClause::Rel { v, u, .. } => var_agrees(ce, c, c2, h2, cr, v) && var_agrees(ce, c, c2,
                h2, cr, u),
            LClause::Consistent { v, .. } => var_agrees(ce, c, c2, h2, cr, v),
        },
        lclause(ce, h2, cl),
    ensures
        lclause(ce, head_view(ce, c2, cr), cl),
{
    let hv = head_view(ce, c2, cr);
    assert(cs2.m == c2.m);
    match cl {
        LClause::Usable { v, .. } => {
            lemma_var_kept(ce, c, c2, cs2, h2, dw2, dt2, pv, cr, v);
            let p = get(h2.env, v);
            let q = get(hv.env, v);
            if let SPtr::Tag { w, t, .. } = p {
                if w {
                    assert(!dw2);
                    assert(h2.m.w == c2.m.w);
                    assert(hv.m.w == c2.m.w);
                }
                if q->Tag_t {
                    assert(t);
                    assert(!dt2);
                    assert(h2.m.t == c2.m.t);
                    assert(ce.m.t is Some);
                    assert(hv.m.t == c2.m.t);
                }
            }
        },
        LClause::Rel { v, u, mw, mt } => {
            lemma_var_kept(ce, c, c2, cs2, h2, dw2, dt2, pv, cr, v);
            lemma_var_kept(ce, c, c2, cs2, h2, dw2, dt2, pv, cr, u);
        },
        LClause::Consistent { v, .. } => {
            lemma_var_kept(ce, c, c2, cs2, h2, dw2, dt2, pv, cr, v);
            if ce.m.t is None {
                assert(!ce.m.tw && !ce.m.wt);
            }
        },
    }
}

/// **The latch link with the clauses, where `T` is kept** (`theorem_loop_head_link_kept` with
/// `cls`).
pub proof fn theorem_loop_head_link_kept_cl(ce: Cfg, c: Cfg, lb: Seq<Stmt>, chs: Seq<Ch>, rr:
    spec_fn(WNode, WNode) -> bool, cr: ISet<nat>, pv: ISet<nat>, cls: Seq<LClause>)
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
            is Ok ==> latch_ok(ce, run(head_view(ce, c, cr), lb, chs2)->Ok_0, rr, cr),
        forall|j: int| 0 <= j < cls.len() ==> lclause_wf(ce, #[trigger] cls[j]) && lvars_ok(cls[j],
            cr, lb),
        forall|chs2: Seq<Ch>, j: int| chs2.len() == lb.len() && 0 <= j < cls.len() && (
            #[trigger] run(head_view(ce, c, cr), lb, chs2)) is Ok ==> lclause(ce, run(head_view(ce, c,
            cr), lb, chs2)->Ok_0, #[trigger] cls[j]),
    ensures
        latch_ok(ce, run(c, lb, chs)->Ok_0, rr, cr),
        forall|j: int| 0 <= j < cls.len() ==> lclause(ce, head_view(ce, run(c, lb, chs)->Ok_0, cr),
            #[trigger] cls[j]),
{
    theorem_loop_head_link_kept(ce, c, lb, chs, rr, cr, pv);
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
    assert(crate::watched_stub::rel(cs, h, false, false, pv));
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
    let (dw2, dt2) = choose|dw2: bool, dt2: bool| #[trigger] crate::watched_stub::rel(cs2, h2, dw2, dt2, pv)
        && crate::watched_stub_after_call::exact(cs2, h2, dw2, dt2) && (dw2 ==> (false || cs.m.w is None)) && (
        dt2 ==> (false || cs.m.t is None)) && (false ==> dw2) && (false ==> dt2);
    assert(latch_ok(ce, h2, rr, cr));
    assert forall|j: int| 0 <= j < cls.len() implies lclause(ce, head_view(ce, c2, cr),
        #[trigger] cls[j]) by {
        let cl = cls[j];
        assert(lclause(ce, h2, cl));
        assert(lclause_wf(ce, cl) && lvars_ok(cl, cr, lb));
        assert forall|x: nat| cr.contains(x) || unwritten(lb, x) implies var_agrees(ce, c, c2, h2, cr,
            x) by {
            if !cr.contains(x) {
                lemma_unwritten_run(c, lb, chs, x);
                lemma_unwritten_run(h, lb, chs2, x);
            }
        }
        lemma_cl_kept(ce, c, c2, cs2, h2, dw2, dt2, pv, cr, cl);
    }
}


// =============================================================================================
// At every head a run of the loop reaches
// =============================================================================================

/// **The link with the clauses, where an iteration filled `T`, at every head a run of the loop
/// reaches** (`theorem_loop_head_link_run` with `cls`).
pub proof fn theorem_loop_head_link_run_cl(ce: Cfg, ss: Seq<Stmt>, lb: Seq<Stmt>, chh: Seq<Ch>,
    chs: Seq<Ch>, rr: spec_fn(WNode, WNode) -> bool, cr: ISet<nat>, pv: ISet<nat>, cls: Seq<LClause>)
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
        run(run(ce, ss, chh)->Ok_0, lb, chs) is Ok,
        forall|chs2: Seq<Ch>| chs2.len() == lb.len() ==> !kani_fails(#[trigger] run(head_view(ce, run(ce,
            ss, chh)->Ok_0, cr), lb, chs2)),
        forall|chs2: Seq<Ch>| chs2.len() == lb.len() && (#[trigger] run(head_view(ce, run(ce, ss,
            chh)->Ok_0, cr), lb, chs2)) is Ok ==> latch_ok(ce, run(head_view(ce, run(ce, ss,
            chh)->Ok_0, cr), lb, chs2)->Ok_0, rr, cr),
        forall|j: int| 0 <= j < cls.len() ==> lclause_wf(ce, #[trigger] cls[j]) && lvars_ok(cls[j],
            cr, lb),
        forall|chs2: Seq<Ch>, j: int| chs2.len() == lb.len() && 0 <= j < cls.len() && (
            #[trigger] run(head_view(ce, run(ce, ss, chh)->Ok_0, cr), lb, chs2)) is Ok ==> lclause(ce,
            run(head_view(ce, run(ce, ss, chh)->Ok_0, cr), lb, chs2)->Ok_0, #[trigger] cls[j]),
    ensures
        latch_ok(ce, run(run(ce, ss, chh)->Ok_0, lb, chs)->Ok_0, rr, cr),
        forall|j: int| 0 <= j < cls.len() ==> lclause(ce, head_view(ce, run(run(ce, ss, chh)->Ok_0,
            lb, chs)->Ok_0, cr), #[trigger] cls[j]),
{
    let c = run(ce, ss, chh)->Ok_0;
    lemma_run_inv(ce, ss, chh);
    lemma_run_slots(ce, ss, chh);
    lemma_prot_closed(ss);
    assert(cinv(ce) && chh.len() == ss.len() && run(ce, ss, chh) is Ok);
    lemma_head_pv_w(ce, ss, chh, pv);
    theorem_loop_head_link_cl(ce, c, lb, chs, rr, cr, pv, cls);
}

/// **The link with the clauses where `T` is kept, at every head a run of the loop reaches**
/// (`theorem_loop_head_link_kept_run` with `cls`).
pub proof fn theorem_loop_head_link_kept_run_cl(ce: Cfg, ss: Seq<Stmt>, lb: Seq<Stmt>, chh: Seq<Ch>,
    chs: Seq<Ch>, rr: spec_fn(WNode, WNode) -> bool, cr: ISet<nat>, pv: ISet<nat>, cls: Seq<LClause>)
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
        run(run(ce, ss, chh)->Ok_0, lb, chs) is Ok,
        forall|chs2: Seq<Ch>| chs2.len() == lb.len() ==> !kani_fails(#[trigger] run(head_view(ce, run(ce,
            ss, chh)->Ok_0, cr), lb, chs2)),
        forall|chs2: Seq<Ch>| chs2.len() == lb.len() && (#[trigger] run(head_view(ce, run(ce, ss,
            chh)->Ok_0, cr), lb, chs2)) is Ok ==> latch_ok(ce, run(head_view(ce, run(ce, ss,
            chh)->Ok_0, cr), lb, chs2)->Ok_0, rr, cr),
        forall|j: int| 0 <= j < cls.len() ==> lclause_wf(ce, #[trigger] cls[j]) && lvars_ok(cls[j],
            cr, lb),
        forall|chs2: Seq<Ch>, j: int| chs2.len() == lb.len() && 0 <= j < cls.len() && (
            #[trigger] run(head_view(ce, run(ce, ss, chh)->Ok_0, cr), lb, chs2)) is Ok ==> lclause(ce,
            run(head_view(ce, run(ce, ss, chh)->Ok_0, cr), lb, chs2)->Ok_0, #[trigger] cls[j]),
    ensures
        latch_ok(ce, run(run(ce, ss, chh)->Ok_0, lb, chs)->Ok_0, rr, cr),
        forall|j: int| 0 <= j < cls.len() ==> lclause(ce, head_view(ce, run(run(ce, ss, chh)->Ok_0,
            lb, chs)->Ok_0, cr), #[trigger] cls[j]),
{
    let c = run(ce, ss, chh)->Ok_0;
    lemma_run_inv(ce, ss, chh);
    lemma_run_slots(ce, ss, chh);
    lemma_head_pv_t(ce, ss, chh, pv);
    theorem_loop_head_link_kept_cl(ce, c, lb, chs, rr, cr, pv, cls);
}

} // verus!
