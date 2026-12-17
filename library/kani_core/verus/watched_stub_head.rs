// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! A hypothesis of the theorems that link a loop's head to Kani's latch checks, on protector
//! variables at the head: a protector variable that holds, at the head, the own reference of a
//! protected `W` (or of `T`, filled before the loop) is one the head keeps. Those theorems
//! (`theorem_loop_head_link`, `theorem_loop_head_link_kept`) assume it; here it is proved of every head state a
//! run of the loop reaches (`lemma_head_pv_w`, `lemma_head_pv_t`).
//!
//! The reasons: only the retag that fills a slot makes its own reference, a slot once filled is
//! never refilled, and no copy writes a protector variable (`stmts_ok`), so a protector variable
//! that holds the own reference of a slot filled before the loop has not been written since; and a
//! `W` filled during the loop is unprotected at the head, since each iteration's protectors close
//! in it (`prot_closed`).

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_stub::*;
use crate::watched_stub_rec::{head_view, latch_ok, theorem_loop_head_link, theorem_loop_head_link_kept};

verus! {

/// The own references of a filled slot in protector variables are as they were: no statement
/// writes one into a protector variable while the slot is filled.
pub open spec fn own_kept(c0: Cfg, c: Cfg, pv: ISet<nat>) -> bool {
    &&& c0.m.w is Some ==> forall|v: nat| pv.contains(v) && is_own_w(#[trigger] get(c.env, v)) ==> get(
        c.env, v) == get(c0.env, v)
    &&& c0.m.t is Some ==> forall|v: nat| pv.contains(v) && is_own_t(#[trigger] get(c.env, v)) ==> get(
        c.env, v) == get(c0.env, v)
}

pub proof fn lemma_own_kept_step(c0: Cfg, c: Cfg, pv: ISet<nat>, st: Stmt, ch: Ch)
    requires
        own_kept(c0, c, pv),
        stmt_ok(st, pv),
        c0.m.w is Some ==> c.m.w is Some,
        c0.m.t is Some ==> c.m.t is Some,
        sstep(c, st, ch) is Ok,
    ensures own_kept(c0, sstep(c, st, ch)->Ok_0, pv),
{
    let c2 = sstep(c, st, ch)->Ok_0;
    assert forall|v: nat| pv.contains(v) && (is_own_w(#[trigger] get(c2.env, v)) || is_own_t(get(c2.env,
        v))) && !st_writes(st, v) implies get(c2.env, v) == get(c.env, v) by {
        lemma_step_frame(c, st, ch, v);
    }
    match st {
        Stmt::Retag { dst, src, g } => {
            if let SPtr::Tag { w, t, own } = get(c.env, src) {
                if g.covers && !new_is_cell(g) {
                    if let SOut2::Ok(m1) = sacc(c.m, w, t, false) {
                        assert(c.m.w is Some ==> m1.w is Some);
                        assert(c.m.t is Some ==> m1.t is Some);
                    }
                }
            }
            assert(c2.env.dom().contains(dst));
            if c0.m.w is Some {
                assert(!is_own_w(get(c2.env, dst)));
            }
            if c0.m.t is Some {
                assert(!is_own_t(get(c2.env, dst)));
            }
        },
        Stmt::Keep { dst, .. } => {
            assert(c2.env.dom().contains(dst) || !(get(c2.env, dst) is Tag));
        },
        Stmt::Copy { dst, .. } => {
            assert(!pv.contains(dst));
        },
        _ => {},
    }
}

pub proof fn lemma_own_kept_run(c0: Cfg, c: Cfg, pv: ISet<nat>, ss: Seq<Stmt>, chs: Seq<Ch>)
    requires
        own_kept(c0, c, pv),
        stmts_ok(ss, pv),
        c0.m.w is Some ==> c.m.w is Some,
        c0.m.t is Some ==> c.m.t is Some,
        run(c, ss, chs) is Ok,
    ensures own_kept(c0, run(c, ss, chs)->Ok_0, pv),
    decreases ss.len(),
{
    if ss.len() > 0 {
        assert(stmt_ok(ss[0], pv));
        lemma_own_kept_step(c0, c, pv, ss[0], chs[0]);
        lemma_step_slots(c, ss[0], chs[0]);
        let c2 = sstep(c, ss[0], chs[0])->Ok_0;
        assert(stmts_ok(ss.drop_first(), pv)) by {
            assert forall|i: int| 0 <= i < ss.drop_first().len() implies stmt_ok(
                #[trigger] ss.drop_first()[i], pv) by {
                assert(ss.drop_first()[i] == ss[i + 1]);
            }
        }
        lemma_own_kept_run(c0, c2, pv, ss.drop_first(), chs.drop_first());
    }
}

/// **The hypothesis of `theorem_loop_head_link` for `W`**: at every head a run of the loop reaches, a
/// protector variable holding the own reference of a protected `W` holds it since the entry.
pub proof fn lemma_head_pv_w(ce: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>, pv: ISet<nat>)
    requires
        cinv(ce),
        prot_closed(ss),
        stmts_ok(ss, pv),
        chs.len() == ss.len(),
        run(ce, ss, chs) is Ok,
    ensures ({
        let c = run(ce, ss, chs)->Ok_0;
        forall|v: nat| pv.contains(v) && is_own_w(#[trigger] get(c.env, v)) && c.m.w->Some_0.protected
            ==> get(c.env, v) == get(ce.env, v)
    }),
{
    let c = run(ce, ss, chs)->Ok_0;
    lemma_run_inv(ce, ss, chs);
    if ce.m.w is Some {
        assert(own_kept(ce, ce, pv));
        lemma_own_kept_run(ce, ce, pv, ss, chs);
    } else {
        lemma_prot_closed(ss);
        assert(cinv(ce) && chs.len() == ss.len() && run(ce, ss, chs) is Ok);
        assert forall|v: nat| pv.contains(v) && is_own_w(#[trigger] get(c.env, v)) implies c.m.w is Some by {
            lemma_get_ok(c.m, c.env, v);
        }
    }
}

/// **The hypothesis of `theorem_loop_head_link_kept` for `W` and `T`** (where `T` was filled at the entry
/// or is free at the head): a protector variable holding the own reference of a protected `W`, or
/// of `T`, holds it since the entry.
pub proof fn lemma_head_pv_t(ce: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>, pv: ISet<nat>)
    requires
        cinv(ce),
        prot_closed(ss),
        stmts_ok(ss, pv),
        chs.len() == ss.len(),
        run(ce, ss, chs) is Ok,
        ce.m.t is Some || run(ce, ss, chs)->Ok_0.m.t is None,
    ensures ({
        let c = run(ce, ss, chs)->Ok_0;
        forall|v: nat| pv.contains(v) && ((is_own_w(#[trigger] get(c.env, v)) && c.m.w->Some_0.protected)
            || is_own_t(get(c.env, v))) ==> get(c.env, v) == get(ce.env, v)
    }),
{
    let c = run(ce, ss, chs)->Ok_0;
    lemma_head_pv_w(ce, ss, chs, pv);
    lemma_run_inv(ce, ss, chs);
    lemma_run_slots(ce, ss, chs);
    if ce.m.t is Some {
        assert(own_kept(ce, ce, pv));
        lemma_own_kept_run(ce, ce, pv, ss, chs);
    } else {
        assert forall|v: nat| pv.contains(v) && is_own_t(#[trigger] get(c.env, v)) implies false by {
            lemma_get_ok(c.m, c.env, v);
        }
    }
}

/// **The link to the latch checks, where an iteration filled `T`, at every head a run of the loop
/// reaches** (`theorem_loop_head_link` with its hypotheses on the head state proved). `ss`: the run from
/// the loop's entry to the head (the iterations so far, whose protectors close in them); the
/// protector variables' own references and `T`'s protector come from it.
pub proof fn theorem_loop_head_link_run(ce: Cfg, ss: Seq<Stmt>, lb: Seq<Stmt>, chh: Seq<Ch>, chs: Seq<Ch>,
    rr: spec_fn(WNode, WNode) -> bool, cr: ISet<nat>, pv: ISet<nat>)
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
    ensures latch_ok(ce, run(run(ce, ss, chh)->Ok_0, lb, chs)->Ok_0, rr, cr),
{
    let c = run(ce, ss, chh)->Ok_0;
    lemma_run_inv(ce, ss, chh);
    lemma_run_slots(ce, ss, chh);
    lemma_prot_closed(ss);
    assert(cinv(ce) && chh.len() == ss.len() && run(ce, ss, chh) is Ok);
    lemma_head_pv_w(ce, ss, chh, pv);
    theorem_loop_head_link(ce, c, lb, chs, rr, cr, pv);
}

/// **The link to the latch checks where `T` is kept, at every head a run of the loop reaches**
/// (`theorem_loop_head_link_kept` with its hypotheses on the head state proved).
pub proof fn theorem_loop_head_link_kept_run(ce: Cfg, ss: Seq<Stmt>, lb: Seq<Stmt>, chh: Seq<Ch>, chs: Seq<Ch>,
    rr: spec_fn(WNode, WNode) -> bool, cr: ISet<nat>, pv: ISet<nat>)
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
    ensures latch_ok(ce, run(run(ce, ss, chh)->Ok_0, lb, chs)->Ok_0, rr, cr),
{
    let c = run(ce, ss, chh)->Ok_0;
    lemma_run_inv(ce, ss, chh);
    lemma_run_slots(ce, ss, chh);
    lemma_head_pv_t(ce, ss, chh, pv);
    theorem_loop_head_link_kept(ce, c, lb, chs, rr, cr, pv);
}

} // verus!
