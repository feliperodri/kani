// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! A footprint proof's harness after the target's top-level call (the restore and the post
//! mode), with stubs inside the call, and the obligations of loops and recursion.
//!
//! Part 1 is an exact simulation: two runs whose slots are equal but where the second has
//! fewer slots (dead in the first) and fewer known pointers fail in the same way, or the second
//! fails undecided first. It replaces a swap of whole harness runs: a failure Kani reports
//! (`W`'s, or undecided) of the first run is one of the second.

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::{WNode, K, Retag, new_is_cell, new_wnode, kstep, w_unprotect};
use crate::watched_stub::{SMon, SPtr, Own, SOut, SOut2, Cfg, Stmt, Ch, get, sstep, run, failed,
    kani_fails, init_cfg, Call, Entry, seg_e, seg_a, seg_f, seg_p, call_body, call_stub, call_wf,
    proof_ok, proof_inst_ok, havoc_ok, pbody, pstmt, endcheck, nos, mk, set, cinv, mon_ok, env_ok,
    ptr_ok, sn_ok, plain, rel, srel, harmless, var_rel, env_rel, no_w, no_t, adj, stmt_ok,
    stmts_ok, dwn, dtn, fills_dead_w, fills_dead_t, sapply, sacc, srej, sadv, bk, sfill, sretag,
    send, sdealloc, strong_init, s_end, s_end_write, kt_of_w_end, kw_of_t_end, unprot_w, unprot_t,
    is_own_w, is_own_t, lemma_sim_step, lemma_srel_step, lemma_var_rel, lemma_step_slots,
    lemma_run_slots, lemma_run_append, lemma_run_inv, lemma_step_inv, lemma_kani_witness,
    no_retag, st_writes, writes_in, lemma_run_frame, is_out, avs, entry_stmt, args_known,
    prot_closed, ends_at, lemma_get_ok, lemma_init_fixed, lemma_prot_closed, lemma_run_noretag, dom, lemma_strip, is_cv, strip};
use crate::watched_stub_own_call::{harness_reports, real_call_fails, real_inst, theorem_harness_call,
    seg_g, call_stub_g, theorem_call_cont_fin, cont_fin};

verus! {

// =============================================================================================
// Part 1. The exact simulation
// =============================================================================================

/// The second run's slots are the first's, but the dead ones, which it does not have.
pub open spec fn exact(b: Cfg, s: Cfg, dw: bool, dt: bool) -> bool {
    &&& (if dw { s.m.w is None } else { s.m.w == b.m.w })
    &&& (if dt { s.m.t is None } else { s.m.t == b.m.t })
}

/// The second run's step fails as the first's does, or fails undecided.
pub open spec fn xout(bo: SOut, so: SOut) -> bool {
    so is Unsup || (bo is Ub && so == bo) || (bo is Unsup && so is Unsup) || (bo is Ok && so is Ok)
}

/// An access on both monitors, reaching each slot as the kinds given (the same on clean slots):
/// the same verdict, and the same slots after it but the dead ones.
pub proof fn lemma_x_apply(b: Cfg, s: Cfg, dw: bool, dt: bool, pv: ISet<nat>, kwb: K, ktb: K,
    kws: K, kts: K, wr: bool)
    requires
        rel(b, s, dw, dt, pv),
        exact(b, s, dw, dt),
        !dw ==> kws == kwb,
        !dt ==> kts == ktb,
        dw ==> !(kwb is L),
        dt ==> !(ktb is L),
    ensures ({
        let bo = sapply(b.m, kwb, ktb, wr);
        let so = sapply(s.m, kws, kts, wr);
        &&& bo is Ub ==> so == bo
        &&& bo is Ok ==> so is Ok
        &&& bo is Ok ==> (if dw { so->Ok_0.w is None } else { so->Ok_0.w == bo->Ok_0.w })
        &&& bo is Ok ==> (if dt { so->Ok_0.t is None } else { so->Ok_0.t == bo->Ok_0.t })
        &&& bo is Ok ==> (dw ==> harmless(bo->Ok_0.w->Some_0)) && (dt ==> harmless(bo->Ok_0.t->Some_0))
    }),
{
    lemma_srel_step(b.m.w, s.m.w, dw, kwb, wr);
    lemma_srel_step(b.m.t, s.m.t, dt, ktb, wr);
}

/// A clean pointer reaches no dead slot locally.
pub proof fn lemma_x_ptr(b: Cfg, s: Cfg, dw: bool, dt: bool, pv: ISet<nat>, v: nat)
    requires rel(b, s, dw, dt, pv),
    ensures
        get(s.env, v) == get(b.env, v) || get(s.env, v) is Unknown,
        get(b.env, v) is Unknown ==> get(s.env, v) is Unknown,
        get(s.env, v) matches SPtr::Tag { w, t, .. } ==> ((dw ==> !w) && (dt ==> !t)),
        get(s.env, v) is Tag ==> get(s.env, v) == get(b.env, v),
        (pv.contains(v) && is_own_w(get(b.env, v)) && !dw) ==> get(s.env, v) == get(b.env, v),
        (pv.contains(v) && is_own_t(get(b.env, v)) && !dt) ==> get(s.env, v) == get(b.env, v),
        get(s.env, v) is Tag && dw ==> !is_own_w(get(s.env, v)),
        get(s.env, v) is Tag && dt ==> !is_own_t(get(s.env, v)),
{
    lemma_var_rel(b.env, s.env, dw, dt, pv, v);
}

pub proof fn lemma_x_acc(b: Cfg, s: Cfg, dw: bool, dt: bool, pv: ISet<nat>, v: nat, wr: bool, ch: Ch)
    requires rel(b, s, dw, dt, pv), exact(b, s, dw, dt),
    ensures ({
        let st = Stmt::Acc { v, wr };
        let bo = sstep(b, st, ch);
        let so = sstep(s, st, adj(b.m, ch));
        &&& xout(bo, so)
        &&& (bo is Ok && so is Ok) ==> exact(bo->Ok_0, so->Ok_0, dwn(b, s, dw, st, ch), dtn(b, s, dt,
            st, ch))
    }),
{
    lemma_x_ptr(b, s, dw, dt, pv, v);
    if let SPtr::Tag { w, t, .. } = get(s.env, v) {
        lemma_x_apply(b, s, dw, dt, pv, bk(w), bk(t), bk(w), bk(t), wr);
    }
}

pub proof fn lemma_x_dealloc(b: Cfg, s: Cfg, dw: bool, dt: bool, pv: ISet<nat>, v: nat, ch: Ch)
    requires rel(b, s, dw, dt, pv), exact(b, s, dw, dt),
    ensures ({
        let st = Stmt::Dealloc { v };
        let bo = sstep(b, st, ch);
        let so = sstep(s, st, adj(b.m, ch));
        &&& xout(bo, so)
        &&& (bo is Ok && so is Ok) ==> exact(bo->Ok_0, so->Ok_0, dwn(b, s, dw, st, ch), dtn(b, s, dt,
            st, ch))
    }),
{
    lemma_x_ptr(b, s, dw, dt, pv, v);
    if let SPtr::Tag { w, t, .. } = get(s.env, v) {
        lemma_x_apply(b, s, dw, dt, pv, bk(w), bk(t), bk(w), bk(t), true);
    }
}

pub proof fn lemma_x_simple(b: Cfg, s: Cfg, dw: bool, dt: bool, pv: ISet<nat>, st: Stmt, ch: Ch)
    requires
        rel(b, s, dw, dt, pv),
        exact(b, s, dw, dt),
        st is Copy || st is Pass || st is Forget || st is Root || st is Wild || st is Expose
            || st is Indirect || st is Check,
    ensures ({
        let bo = sstep(b, st, ch);
        let so = sstep(s, st, adj(b.m, ch));
        &&& xout(bo, so)
        &&& (bo is Ok && so is Ok) ==> exact(bo->Ok_0, so->Ok_0, dwn(b, s, dw, st, ch), dtn(b, s, dt,
            st, ch))
    }),
{
    if let Stmt::Check { v, .. } = st {
        lemma_x_ptr(b, s, dw, dt, pv, v);
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_x_retag(b: Cfg, s: Cfg, dw: bool, dt: bool, pv: ISet<nat>, dst: nat, src: nat,
    g: Retag, ch: Ch)
    requires rel(b, s, dw, dt, pv), exact(b, s, dw, dt),
    ensures ({
        let st = Stmt::Retag { dst, src, g };
        let bo = sstep(b, st, ch);
        let so = sstep(s, st, adj(b.m, ch));
        &&& xout(bo, so)
        &&& (bo is Ok && so is Ok) ==> exact(bo->Ok_0, so->Ok_0, dwn(b, s, dw, st, ch), dtn(b, s, dt,
            st, ch))
    }),
{
    let st = Stmt::Retag { dst, src, g };
    let reads = g.covers && !new_is_cell(g);
    lemma_x_ptr(b, s, dw, dt, pv, src);
    if dw {
        assert(b.m.w is Some);
    }
    if dt {
        assert(b.m.t is Some);
    }
    if let SPtr::Tag { w, t, own } = get(s.env, src) {
        if reads {
            lemma_x_apply(b, s, dw, dt, pv, bk(w), bk(t), bk(w), bk(t), false);
        }
    }
}

#[verifier::spinoff_prover]
pub proof fn lemma_x_end(b: Cfg, s: Cfg, dw: bool, dt: bool, pv: ISet<nat>, v: nat, ch: Ch)
    requires rel(b, s, dw, dt, pv), exact(b, s, dw, dt), pv.contains(v),
    ensures ({
        let st = Stmt::End { v };
        let bo = sstep(b, st, ch);
        let so = sstep(s, st, adj(b.m, ch));
        &&& xout(bo, so)
        &&& (bo is Ok && so is Ok) ==> exact(bo->Ok_0, so->Ok_0, dwn(b, s, dw, st, ch), dtn(b, s, dt,
            st, ch))
    }),
{
    lemma_x_ptr(b, s, dw, dt, pv, v);
    let bp = get(b.env, v);
    if is_own_w(bp) && b.m.w is Some {
        if dw {
            assert(!s_end(b.m.w->Some_0));
        } else if s_end(b.m.w->Some_0) {
            let ktb = kt_of_w_end(b.m);
            let kts = kt_of_w_end(s.m);
            if dt {
                assert(!b.m.tw);
                assert(!(ktb is L));
            }
            lemma_x_apply(b, s, dw, dt, pv, K::L, ktb, K::L, kts, s_end_write(b.m.w->Some_0));
        }
    } else if is_own_t(bp) && b.m.t is Some {
        if dt {
            assert(!s_end(b.m.t->Some_0));
        } else if s_end(b.m.t->Some_0) {
            let kwb = kw_of_t_end(b.m);
            let kws = kw_of_t_end(s.m);
            if dw {
                assert(!b.m.wt);
                assert(!(kwb is L));
            }
            lemma_x_apply(b, s, dw, dt, pv, kwb, K::L, kws, K::L, s_end_write(b.m.t->Some_0));
        }
    }
}

/// A keep: no access; both fill `W` with the declared node, or only the first does (dead).
pub proof fn lemma_x_keep(b: Cfg, s: Cfg, dw: bool, dt: bool, pv: ISet<nat>, dst: nat, src: nat,
    node: WNode, ch: Ch)
    requires rel(b, s, dw, dt, pv), exact(b, s, dw, dt),
    ensures ({
        let st = Stmt::Keep { dst, src, node };
        let bo = sstep(b, st, ch);
        let so = sstep(s, st, adj(b.m, ch));
        &&& xout(bo, so)
        &&& (bo is Ok && so is Ok) ==> exact(bo->Ok_0, so->Ok_0, dwn(b, s, dw, st, ch), dtn(b, s, dt,
            st, ch))
    }),
{
    lemma_x_ptr(b, s, dw, dt, pv, src);
    if dw {
        assert(b.m.w is Some);
    }
}

/// One step of both runs.
pub proof fn lemma_xstep(b: Cfg, s: Cfg, dw: bool, dt: bool, pv: ISet<nat>, st: Stmt, ch: Ch)
    requires rel(b, s, dw, dt, pv), exact(b, s, dw, dt), stmt_ok(st, pv),
    ensures ({
        let bo = sstep(b, st, ch);
        let so = sstep(s, st, adj(b.m, ch));
        &&& xout(bo, so)
        &&& (bo is Ok && so is Ok) ==> exact(bo->Ok_0, so->Ok_0, dwn(b, s, dw, st, ch), dtn(b, s, dt,
            st, ch))
    }),
{
    match st {
        Stmt::Acc { v, wr } => lemma_x_acc(b, s, dw, dt, pv, v, wr, ch),
        Stmt::Retag { dst, src, g } => lemma_x_retag(b, s, dw, dt, pv, dst, src, g, ch),
        Stmt::End { v } => lemma_x_end(b, s, dw, dt, pv, v, ch),
        Stmt::Dealloc { v } => lemma_x_dealloc(b, s, dw, dt, pv, v, ch),
        Stmt::Keep { dst, src, node } => lemma_x_keep(b, s, dw, dt, pv, dst, src, node, ch),
        _ => lemma_x_simple(b, s, dw, dt, pv, st, ch),
    }
}

/// Both runs: the second's result is the first's, or undecided.
pub proof fn lemma_xrun(b: Cfg, s: Cfg, dw: bool, dt: bool, pv: ISet<nat>, ss: Seq<Stmt>,
    chs: Seq<Ch>)
    requires rel(b, s, dw, dt, pv), exact(b, s, dw, dt), stmts_ok(ss, pv), chs.len() == ss.len(),
    ensures exists|chs2: Seq<Ch>| chs2.len() == ss.len() && #[trigger] xout(run(b, ss, chs), run(s, ss,
        chs2)),
    decreases ss.len(),
{
    if ss.len() == 0 {
        assert(xout(run(b, ss, chs), run(s, ss, chs)));
    } else {
        let st = ss[0];
        let ch = chs[0];
        let ch2 = adj(b.m, ch);
        assert(stmt_ok(ss[0], pv));
        lemma_sim_step(b, s, dw, dt, pv, st, ch);
        lemma_xstep(b, s, dw, dt, pv, st, ch);
        let bo = sstep(b, st, ch);
        let so = sstep(s, st, ch2);
        if bo is Ok && so is Ok {
            let b2 = bo->Ok_0;
            let s2 = so->Ok_0;
            let dw2 = dwn(b, s, dw, st, ch);
            let dt2 = dtn(b, s, dt, st, ch);
            assert(stmts_ok(ss.drop_first(), pv)) by {
                assert forall|i: int| 0 <= i < ss.drop_first().len() implies stmt_ok(
                    #[trigger] ss.drop_first()[i], pv) by {
                    assert(ss.drop_first()[i] == ss[i + 1]);
                }
            }
            lemma_xrun(b2, s2, dw2, dt2, pv, ss.drop_first(), chs.drop_first());
            let rest = choose|r: Seq<Ch>| r.len() == ss.drop_first().len() && #[trigger] xout(run(b2,
                ss.drop_first(), chs.drop_first()), run(s2, ss.drop_first(), r));
            let chs2 = seq![ch2] + rest;
            assert(chs2[0] == ch2);
            assert(chs2.drop_first() == rest);
            assert(xout(run(b, ss, chs), run(s, ss, chs2)));
        } else {
            let chs2 = seq![ch2] + chs.drop_first();
            assert(chs2[0] == ch2);
            assert(xout(run(b, ss, chs), run(s, ss, chs2)));
        }
    }
}

/// A failure Kani reports of the first run is one of the second.
pub proof fn lemma_xrun_kani(b: Cfg, s: Cfg, dw: bool, dt: bool, pv: ISet<nat>, ss: Seq<Stmt>,
    chs: Seq<Ch>)
    requires
        rel(b, s, dw, dt, pv),
        exact(b, s, dw, dt),
        stmts_ok(ss, pv),
        chs.len() == ss.len(),
        kani_fails(run(b, ss, chs)),
    ensures exists|chs2: Seq<Ch>| chs2.len() == ss.len() && #[trigger] kani_fails(run(s, ss, chs2)),
{
    lemma_xrun(b, s, dw, dt, pv, ss, chs);
    let chs2 = choose|r: Seq<Ch>| r.len() == ss.len() && #[trigger] xout(run(b, ss, chs), run(s, ss,
        r));
    assert(kani_fails(run(s, ss, chs2)));
}

// =============================================================================================
// Part 2. The restore: a call with no event that may change a permission at the byte
// =============================================================================================

/// An event of the monitor that may change a permission at the tracked byte, where the code marks
/// the byte touched (`fp_after_call_event`): an access, a retag's read, a deallocation, a wildcard access. A
/// protector end accesses the byte only where one of them did (`lemma_u_run`).
pub open spec fn acc_ev(st: Stmt) -> bool {
    match st {
        Stmt::Acc { .. } => true,
        Stmt::Dealloc { .. } => true,
        Stmt::Wild => true,
        Stmt::Retag { g, .. } => g.covers && !new_is_cell(g),
        _ => false,
    }
}

pub open spec fn touched(ss: Seq<Stmt>) -> bool {
    exists|i: int| 0 <= i < ss.len() && #[trigger] acc_ev(ss[i])
}

/// The protector ends of `ss` go through the variables `pc` (the tag locals of the functions
/// that `ss` enters), which no copy writes.
pub open spec fn ends_in(ss: Seq<Stmt>, pc: ISet<nat>) -> bool {
    forall|i: int| 0 <= i < ss.len() ==> ({
        &&& (#[trigger] ss[i] matches Stmt::End { v } ==> pc.contains(v))
        &&& (ss[i] matches Stmt::Copy { dst, .. } ==> !pc.contains(dst))
    })
}

/// The run of an untouched call from `c0`, at `c`: the slots filled at `c0` are unchanged, with
/// their relation; a slot filled since then is not initialized, and above no slot filled at
/// `c0`; an own reference in `pc` is one of a slot filled since `c0`.
pub open spec fn u_inv(c0: Cfg, c: Cfg, pc: ISet<nat>) -> bool {
    &&& c0.m.w is Some ==> c.m.w == c0.m.w
    &&& c0.m.t is Some ==> c.m.t == c0.m.t
    &&& (c0.m.w is None && c.m.w is Some) ==> harmless(c.m.w->Some_0)
    &&& (c0.m.t is None && c.m.t is Some) ==> !c.m.t->Some_0.initialized
    &&& (c0.m.w is Some && c0.m.t is Some) ==> (c.m.tw == c0.m.tw && c.m.wt == c0.m.wt)
    &&& (c0.m.w is None && c0.m.t is Some) ==> !c.m.wt
    &&& (c0.m.t is None && c0.m.w is Some) ==> !c.m.tw
    &&& forall|v: nat| pc.contains(v) && is_own_w(#[trigger] get(c.env, v)) ==> c0.m.w is None
    &&& forall|v: nat| pc.contains(v) && is_own_t(#[trigger] get(c.env, v)) ==> c0.m.t is None
}

pub proof fn lemma_u_init(c: Cfg, pc: ISet<nat>)
    requires
        cinv(c),
        forall|v: nat| pc.contains(v) ==> !is_own_w(#[trigger] get(c.env, v)) && !is_own_t(get(
            c.env, v)),
    ensures u_inv(c, c, pc),
{
}

#[verifier::spinoff_prover]
pub proof fn lemma_u_step(c0: Cfg, c: Cfg, st: Stmt, ch: Ch, pc: ISet<nat>)
    requires
        u_inv(c0, c, pc),
        cinv(c),
        !acc_ev(st),
        st matches Stmt::End { v } ==> pc.contains(v),
        st matches Stmt::Copy { dst, .. } ==> !pc.contains(dst),
        sstep(c, st, ch) is Ok,
    ensures u_inv(c0, sstep(c, st, ch)->Ok_0, pc),
{
    let c2 = sstep(c, st, ch)->Ok_0;
    match st {
        Stmt::Keep { dst, src, node } => {
            assert forall|v: nat| pc.contains(v) && is_own_w(#[trigger] get(c2.env, v)) implies
                c0.m.w is None by {
                if v != dst {
                    assert(get(c2.env, v) == get(c.env, v));
                }
            }
            assert forall|v: nat| pc.contains(v) && is_own_t(#[trigger] get(c2.env, v)) implies
                c0.m.t is None by {
                if v != dst {
                    assert(get(c2.env, v) == get(c.env, v));
                }
                lemma_get_ok(c.m, c.env, v);
            }
        },
        Stmt::Retag { dst, src, g } => {
            assert(!new_wnode(g).initialized);
            assert forall|v: nat| pc.contains(v) && is_own_w(#[trigger] get(c2.env, v)) implies
                c0.m.w is None by {
                if v != dst {
                    assert(get(c2.env, v) == get(c.env, v));
                }
            }
            assert forall|v: nat| pc.contains(v) && is_own_t(#[trigger] get(c2.env, v)) implies
                c0.m.t is None by {
                if v != dst {
                    assert(get(c2.env, v) == get(c.env, v));
                }
            }
        },
        Stmt::End { v } => {
            let p = get(c.env, v);
            if is_own_w(p) && c.m.w is Some {
                assert(c0.m.w is None);
                assert(!s_end(c.m.w->Some_0));
                crate::watched_stub::lemma_sn_unprotect(c.m.w->Some_0);
            } else if is_own_t(p) && c.m.t is Some {
                assert(c0.m.t is None);
                assert(!s_end(c.m.t->Some_0));
                assert(w_unprotect(c.m.t->Some_0).initialized == c.m.t->Some_0.initialized);
            }
        },
        Stmt::Copy { dst, src } => {
            assert forall|v: nat| pc.contains(v) && is_own_w(#[trigger] get(c2.env, v)) implies
                c0.m.w is None by {
                assert(v != dst);
                assert(get(c2.env, v) == get(c.env, v));
            }
            assert forall|v: nat| pc.contains(v) && is_own_t(#[trigger] get(c2.env, v)) implies
                c0.m.t is None by {
                assert(v != dst);
                assert(get(c2.env, v) == get(c.env, v));
            }
        },
        Stmt::Pass { dst, .. } | Stmt::Forget { dst } | Stmt::Root { dst } => {
            assert forall|v: nat| pc.contains(v) && is_own_w(#[trigger] get(c2.env, v)) implies
                c0.m.w is None by {
                if v != dst {
                    assert(get(c2.env, v) == get(c.env, v));
                }
            }
            assert forall|v: nat| pc.contains(v) && is_own_t(#[trigger] get(c2.env, v)) implies
                c0.m.t is None by {
                if v != dst {
                    assert(get(c2.env, v) == get(c.env, v));
                }
            }
        },
        _ => {},
    }
}

pub proof fn lemma_ends_in_drop(ss: Seq<Stmt>, pc: ISet<nat>)
    requires ends_in(ss, pc), ss.len() > 0,
    ensures ends_in(ss.drop_first(), pc),
{
    assert forall|i: int| 0 <= i < ss.drop_first().len() implies ({
        &&& (#[trigger] ss.drop_first()[i] matches Stmt::End { v } ==> pc.contains(v))
        &&& (ss.drop_first()[i] matches Stmt::Copy { dst, .. } ==> !pc.contains(dst))
    }) by {
        assert(ss.drop_first()[i] == ss[i + 1]);
    }
}

pub proof fn lemma_untouched_drop(ss: Seq<Stmt>)
    requires !touched(ss), ss.len() > 0,
    ensures !touched(ss.drop_first()), !acc_ev(ss[0]),
{
    if touched(ss.drop_first()) {
        let i = choose|i: int| 0 <= i < ss.drop_first().len() && #[trigger] acc_ev(ss.drop_first()[i]);
        assert(ss.drop_first()[i] == ss[i + 1]);
        assert(acc_ev(ss[i + 1]));
    }
    if acc_ev(ss[0]) {
        assert(touched(ss));
    }
}

pub proof fn lemma_u_run(c0: Cfg, c: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>, pc: ISet<nat>)
    requires
        u_inv(c0, c, pc),
        cinv(c),
        !touched(ss),
        ends_in(ss, pc),
        run(c, ss, chs) is Ok,
    ensures u_inv(c0, run(c, ss, chs)->Ok_0, pc),
    decreases ss.len(),
{
    if ss.len() > 0 {
        lemma_untouched_drop(ss);
        lemma_ends_in_drop(ss, pc);
        assert(ss[0] matches Stmt::End { v } ==> pc.contains(v));
        assert(ss[0] matches Stmt::Copy { dst, .. } ==> !pc.contains(dst));
        lemma_u_step(c0, c, ss[0], chs[0], pc);
        lemma_step_inv(c, ss[0], chs[0]);
        lemma_u_run(c0, sstep(c, ss[0], chs[0])->Ok_0, ss.drop_first(), chs.drop_first(), pc);
    }
}

/// The code's pointers after the top-level return (`watched_fp_leave`): the harness's own, or
/// forgotten (a tag stored in memory, `aliasing_forget_all` at the call's entry); forgotten where
/// the call wrote them (the memory it modified, `aliasing_forget_all` at the return, and the
/// pointers it returned, `ret_tags`); the tag locals of the frames that were running at the call,
/// through which their protectors end (`pvq`), kept.
pub open spec fn leave_env(cc: Seq<Stmt>, c: Cfg, se: Map<nat, SPtr>, pvq: ISet<nat>) -> bool {
    &&& forall|v: nat| #[trigger] get(se, v) == get(c.env, v) || get(se, v) is Unknown
    &&& forall|v: nat| writes_in(cc, v) ==> #[trigger] get(se, v) is Unknown
    &&& forall|v: nat| pvq.contains(v) ==> #[trigger] get(se, v) == get(c.env, v)
}

/// **The restore is exact where the call touched nothing.** From the harness's state `c`, a run
/// of the call with no event that may change a permission at the byte leaves the slots filled at
/// `c` as they were; the restored state (`c`'s slots, the code's pointers after the return) is the
/// run's, but for the slots the call filled, which are dead, and for pointers it does not know.
pub proof fn lemma_restore(c: Cfg, cc: Seq<Stmt>, chs: Seq<Ch>, pc: ISet<nat>, pvq: ISet<nat>,
    se: Map<nat, SPtr>)
    requires
        cinv(c),
        !touched(cc),
        ends_in(cc, pc),
        forall|v: nat| pc.contains(v) ==> !is_own_w(#[trigger] get(c.env, v)) && !is_own_t(get(
            c.env, v)),
        run(c, cc, chs) is Ok,
        leave_env(cc, c, se, pvq),
        forall|v: nat| pvq.contains(v) ==> !writes_in(cc, v),
    ensures ({
        let c2 = run(c, cc, chs)->Ok_0;
        let dw = c.m.w is None && c2.m.w is Some;
        let dt = c.m.t is None && c2.m.t is Some;
        rel(c2, mk(c.m, se), dw, dt, pvq) && exact(c2, mk(c.m, se), dw, dt)
    }),
{
    let c2 = run(c, cc, chs)->Ok_0;
    let s = mk(c.m, se);
    let dw = c.m.w is None && c2.m.w is Some;
    let dt = c.m.t is None && c2.m.t is Some;
    lemma_u_init(c, pc);
    lemma_u_run(c, c, cc, chs, pc);
    lemma_run_inv(c, cc, chs);
    assert forall|v: nat| se.dom().contains(v) implies ptr_ok(c.m, #[trigger] se[v]) by {
        assert(get(se, v) == se[v]);
        lemma_get_ok(c.m, c.env, v);
    }
    assert(cinv(s));
    assert forall|v: nat| var_rel(#[trigger] get(c2.env, v), get(se, v), dw, dt, pvq.contains(v)) by {
        lemma_get_ok(c.m, c.env, v);
        if !writes_in(cc, v) {
            lemma_run_frame(c, cc, chs, v);
        }
    }
    if c.m.w is Some {
        crate::watched_stub::lemma_dom_refl(c.m.w->Some_0);
    }
    if c.m.t is Some {
        crate::watched_stub::lemma_dom_refl(c.m.t->Some_0);
    }
    assert(srel(c2.m.w, s.m.w, dw));
    assert(srel(c2.m.t, s.m.t, dt));
}

// =============================================================================================
// Part 3. The post mode: after a call that touched the byte
// =============================================================================================

/// One event in post mode (`fp_after_call_event`): an access, a deallocation or a retag's read at
/// the byte fails as undecided (`FP_UNKNOWN_POST`), as does the end of a protector of a tag the
/// checks know; a new reference into the tracked object gets an unknown tag
/// (`watched_aliasing_new_borrow`). `None`: undecided.
pub open spec fn post_step(env: Map<nat, SPtr>, st: Stmt) -> Option<Map<nat, SPtr>> {
    match st {
        Stmt::Acc { .. } => None,
        Stmt::Dealloc { .. } => None,
        Stmt::Wild => None,
        Stmt::Retag { dst, g, .. } => if g.covers && !new_is_cell(g) {
            None
        } else {
            Some(env.insert(dst, SPtr::Unknown))
        },
        Stmt::End { v } => if get(env, v) is Tag { None } else { Some(env) },
        Stmt::Copy { dst, src } => Some(env.insert(dst, get(env, src))),
        Stmt::Pass { dst, src } => Some(env.insert(dst, plain(get(env, src)))),
        Stmt::Forget { dst } => Some(env.insert(dst, SPtr::Unknown)),
        Stmt::Root { dst } => Some(env.insert(dst, SPtr::Tag { w: false, t: false, own: Own::No })),
        Stmt::Check { v, on } => if on && get(env, v) is Unknown { None } else { Some(env) },
        Stmt::Expose { .. } => Some(env),
        Stmt::Indirect => Some(env),
        // A keep (`fp_keep_new`) does not ask for post mode: its new tag, computed on the code's
        // state, is known where its source's is. Its bits do not matter in post mode, where every
        // access at the byte and every protector end of a known tag fails.
        Stmt::Keep { dst, src, node } => if !crate::watched_stub::decl_ok(node) { None } else {
            Some(env.insert(dst, if get(env, src) is Tag { SPtr::Tag { w: false, t: false, own:
            Own::No } } else { SPtr::Unknown })) },
    }
}

/// The rest of the harness in post mode fails as undecided.
pub open spec fn post_run(env: Map<nat, SPtr>, ss: Seq<Stmt>) -> bool
    decreases ss.len(),
{
    ss.len() > 0 && match post_step(env, ss[0]) {
        None => true,
        Some(e2) => post_run(e2, ss.drop_first()),
    }
}

/// The code's pointers in post mode against a run's: the run's or unknown; a protector variable
/// unknown to the code is the own reference only of a harmless slot of the run (unprotected or not
/// initialized), whose protector end accesses nothing.
pub open spec fn post_rel(b: Cfg, se: Map<nat, SPtr>, pv: ISet<nat>) -> bool {
    &&& forall|v: nat| (#[trigger] get(se, v)) is Tag ==> get(b.env, v) is Tag
    &&& forall|v: nat| pv.contains(v) && #[trigger] get(se, v) is Unknown && is_own_w(get(b.env, v))
        ==> harmless(b.m.w->Some_0)
    &&& forall|v: nat| pv.contains(v) && #[trigger] get(se, v) is Unknown && is_own_t(get(b.env, v))
        ==> harmless(b.m.t->Some_0)
}

/// A step that writes one variable, and leaves every slot's initialized flag (or fills a free
/// slot).
pub proof fn lemma_post_ins(b: Cfg, se: Map<nat, SPtr>, pv: ISet<nat>, m2: SMon, dst: nat, bp: SPtr,
    sp: SPtr)
    requires
        cinv(b),
        post_rel(b, se, pv),
        sp is Tag ==> bp is Tag,
        b.m.w is Some ==> m2.w == b.m.w,
        b.m.t is Some ==> m2.t == b.m.t,
        (pv.contains(dst) && sp is Unknown && is_own_w(bp)) ==> harmless(m2.w->Some_0),
        (pv.contains(dst) && sp is Unknown && is_own_t(bp)) ==> harmless(m2.t->Some_0),
    ensures post_rel(mk(m2, b.env.insert(dst, bp)), se.insert(dst, sp), pv),
{
    let b2 = mk(m2, b.env.insert(dst, bp));
    let se2 = se.insert(dst, sp);
    assert forall|v: nat| (#[trigger] get(se2, v)) is Tag implies get(b2.env, v) is Tag by {
        if v != dst {
            assert(get(se2, v) == get(se, v));
            assert(get(b2.env, v) == get(b.env, v));
        }
    }
    assert forall|v: nat| pv.contains(v) && #[trigger] get(se2, v) is Unknown && is_own_w(get(b2.env,
        v)) implies harmless(b2.m.w->Some_0) by {
        if v != dst {
            assert(get(se2, v) == get(se, v));
            assert(get(b2.env, v) == get(b.env, v));
            lemma_get_ok(b.m, b.env, v);
        }
    }
    assert forall|v: nat| pv.contains(v) && #[trigger] get(se2, v) is Unknown && is_own_t(get(b2.env,
        v)) implies harmless(b2.m.t->Some_0) by {
        if v != dst {
            assert(get(se2, v) == get(se, v));
            assert(get(b2.env, v) == get(b.env, v));
            lemma_get_ok(b.m, b.env, v);
        }
    }
}

/// A step that changes no pointer, and no slot's initialized flag.
pub proof fn lemma_post_mon(b: Cfg, se: Map<nat, SPtr>, pv: ISet<nat>, m2: SMon)
    requires
        post_rel(b, se, pv),
        m2.w is Some == b.m.w is Some,
        m2.t is Some == b.m.t is Some,
        b.m.w is Some ==> (harmless(b.m.w->Some_0) ==> harmless(m2.w->Some_0)),
        b.m.t is Some ==> (harmless(b.m.t->Some_0) ==> harmless(m2.t->Some_0)),
    ensures post_rel(mk(m2, b.env), se, pv),
{
}

pub proof fn lemma_post_retag(b: Cfg, se: Map<nat, SPtr>, pv: ISet<nat>, dst: nat, src: nat,
    g: Retag, ch: Ch)
    requires cinv(b), post_rel(b, se, pv), !(g.covers && !new_is_cell(g)),
    ensures ({
        let st = Stmt::Retag { dst, src, g };
        &&& sstep(b, st, ch) is Ok
        &&& post_step(se, st) is Some
        &&& post_rel(sstep(b, st, ch)->Ok_0, post_step(se, st)->Some_0, pv)
    }),
{
    assert(!new_wnode(g).initialized);
    match get(b.env, src) {
        SPtr::Unknown => {
            lemma_post_ins(b, se, pv, b.m, dst, SPtr::Unknown, SPtr::Unknown);
        },
        SPtr::Tag { w, t, own } => {
            if new_is_cell(g) {
                lemma_post_ins(b, se, pv, b.m, dst, SPtr::Tag { w, t, own: Own::No }, SPtr::Unknown);
            } else {
                let (m2, p) = sfill(b.m, w, t, g, ch);
                lemma_post_ins(b, se, pv, m2, dst, p, SPtr::Unknown);
            }
        },
    }
}

pub proof fn lemma_post_end(b: Cfg, se: Map<nat, SPtr>, pv: ISet<nat>, v: nat, ch: Ch)
    requires cinv(b), post_rel(b, se, pv), pv.contains(v),
    ensures ({
        let st = Stmt::End { v };
        &&& failed(sstep(b, st, ch)) ==> post_step(se, st) is None
        &&& (sstep(b, st, ch) is Ok && post_step(se, st) is Some) ==> post_rel(sstep(b, st, ch)->Ok_0,
            post_step(se, st)->Some_0, pv)
    }),
{
    let p = get(b.env, v);
    lemma_get_ok(b.m, b.env, v);
    if get(se, v) is Unknown {
        if is_own_w(p) && b.m.w is Some {
            assert(!s_end(b.m.w->Some_0));
            lemma_post_mon(b, se, pv, unprot_w(b.m));
        } else if is_own_t(p) && b.m.t is Some {
            assert(!s_end(b.m.t->Some_0));
            lemma_post_mon(b, se, pv, unprot_t(b.m));
        }
    }
}

/// A keep in post mode: the code's new tag is known where its source is (its bits do not matter).
pub proof fn lemma_post_keep(b: Cfg, se: Map<nat, SPtr>, pv: ISet<nat>, dst: nat, src: nat,
    node: WNode, ch: Ch)
    requires cinv(b), post_rel(b, se, pv),
    ensures ({
        let st = Stmt::Keep { dst, src, node };
        &&& failed(sstep(b, st, ch)) ==> post_step(se, st) is None
        &&& (sstep(b, st, ch) is Ok && post_step(se, st) is Some) ==> post_rel(sstep(b, st, ch)->Ok_0,
            post_step(se, st)->Some_0, pv)
    }),
{
    if crate::watched_stub::decl_ok(node) {
        assert(get(se, src) is Tag ==> get(b.env, src) is Tag);
        let sp = if get(se, src) is Tag { SPtr::Tag { w: false, t: false, own: Own::No } } else {
            SPtr::Unknown };
        match get(b.env, src) {
            SPtr::Unknown => lemma_post_ins(b, se, pv, b.m, dst, SPtr::Unknown, sp),
            SPtr::Tag { w, t, own } => {
                if ch is W && b.m.w is None {
                    lemma_post_ins(b, se, pv, SMon { w: Some(node), tw: t, wt: false, ..b.m }, dst,
                        SPtr::Tag { w: true, t, own: Own::No }, sp);
                } else {
                    lemma_post_ins(b, se, pv, b.m, dst, SPtr::Tag { w, t, own: Own::No }, sp);
                }
            },
        }
    }
}

pub proof fn lemma_post_step(b: Cfg, se: Map<nat, SPtr>, pv: ISet<nat>, st: Stmt, ch: Ch)
    requires cinv(b), post_rel(b, se, pv), stmt_ok(st, pv),
    ensures
        failed(sstep(b, st, ch)) ==> post_step(se, st) is None,
        (sstep(b, st, ch) is Ok && post_step(se, st) is Some) ==> post_rel(sstep(b, st, ch)->Ok_0,
            post_step(se, st)->Some_0, pv),
{
    match st {
        Stmt::Retag { dst, src, g } => {
            if !(g.covers && !new_is_cell(g)) {
                lemma_post_retag(b, se, pv, dst, src, g, ch);
            }
        },
        Stmt::End { v } => lemma_post_end(b, se, pv, v, ch),
        Stmt::Copy { dst, src } => {
            assert(get(se, src) is Tag ==> get(b.env, src) is Tag);
            lemma_post_ins(b, se, pv, b.m, dst, get(b.env, src), get(se, src));
        },
        Stmt::Pass { dst, src } => {
            assert(get(se, src) is Tag ==> get(b.env, src) is Tag);
            lemma_post_ins(b, se, pv, b.m, dst, plain(get(b.env, src)), plain(get(se, src)));
        },
        Stmt::Keep { dst, src, node } => lemma_post_keep(b, se, pv, dst, src, node, ch),
        Stmt::Forget { dst } => {
            lemma_post_ins(b, se, pv, b.m, dst, SPtr::Unknown, SPtr::Unknown);
        },
        Stmt::Root { dst } => {
            let r = SPtr::Tag { w: false, t: false, own: Own::No };
            lemma_post_ins(b, se, pv, b.m, dst, r, r);
        },
        Stmt::Check { v, on } => {
            assert(get(se, v) is Tag ==> get(b.env, v) is Tag);
        },
        _ => {},
    }
}

/// **The post mode fails closed.** If a run of the rest of the harness fails (any slot, or
/// undecided), the code's post mode fails as undecided there or earlier.
pub proof fn lemma_post(b: Cfg, se: Map<nat, SPtr>, pv: ISet<nat>, ss: Seq<Stmt>, chs: Seq<Ch>)
    requires cinv(b), post_rel(b, se, pv), stmts_ok(ss, pv), failed(run(b, ss, chs)),
    ensures post_run(se, ss),
    decreases ss.len(),
{
    if ss.len() == 0 {
        assert(!failed(run(b, ss, chs)));
    } else {
        assert(stmt_ok(ss[0], pv));
        lemma_post_step(b, se, pv, ss[0], chs[0]);
        if let SOut::Ok(b2) = sstep(b, ss[0], chs[0]) {
            if let Some(se2) = post_step(se, ss[0]) {
                lemma_step_inv(b, ss[0], chs[0]);
                assert(stmts_ok(ss.drop_first(), pv)) by {
                    assert forall|i: int| 0 <= i < ss.drop_first().len() implies stmt_ok(
                        #[trigger] ss.drop_first()[i], pv) by {
                        assert(ss.drop_first()[i] == ss[i + 1]);
                    }
                }
                lemma_post(b2, se2, pv, ss.drop_first(), chs.drop_first());
            }
        }
    }
}

// =============================================================================================
// Part 4. The proof's harness after the call (`theorem_after_call`)
// =============================================================================================

/// What Kani reports of the rest of a footprint proof's harness, after the proof's top-level call
/// `cc` from the harness's state `c`, for every pointer state the code may keep there
/// (`leave_env`): where the code restores (it does only where the call touched nothing), a run of
/// the rest from the restored state fails in some instance; in post mode, the rest fails as
/// undecided.
pub open spec fn after_reports(cc: Seq<Stmt>, c: Cfg, q: Seq<Stmt>, pvq: ISet<nat>) -> bool {
    &&& !touched(cc) ==> forall|se: Map<nat, SPtr>| #[trigger] leave_env(cc, c, se, pvq) ==> exists|
        chs3: Seq<Ch>| chs3.len() == q.len() && #[trigger] kani_fails(run(mk(c.m, se), q, chs3))
    &&& forall|se: Map<nat, SPtr>| #[trigger] leave_env(cc, c, se, pvq) ==> post_run(se, q)
}

/// Kani reports a failure of the proof's harness: of the prefix, or of the proof's top-level call
/// in the harness's own instance (`harness_reports`), or of the rest after it (`after_reports`).
pub open spec fn after_call_reports(k: Call, body: Seq<Stmt>, fresh: bool, pre: Seq<Stmt>, q: Seq<Stmt>,
    pvq: ISet<nat>, chs: Seq<Ch>) -> bool {
    let n = pre.len() as int;
    let cc = call_body(k, body);
    let m = n + cc.len();
    ||| harness_reports(k, body, fresh, pre, chs.subrange(0, m))
    ||| (run(init_cfg(), pre + cc, chs.subrange(0, m)) is Ok && after_reports(cc, run(init_cfg(), pre,
        chs.subrange(0, n))->Ok_0, q, pvq))
}

/// **A footprint proof's harness after the call.** The harness: a prefix, the top-level call
/// of the proof's target (its body as the code runs it), the rest. The functions the call enters
/// end their protectors through their own tag locals (`pc`, which the prefix never writes), and
/// the rest's protector ends go through tag locals of frames that were running at the call or
/// that the rest enters (`pvq`, which the call never writes). If a run of the harness fails (any
/// slot, or undecided), Kani reports a failure: of the prefix, of the call in the harness's own
/// instance, or of the rest, both from the restored state (where the call touched nothing) and in
/// post mode.
pub proof fn theorem_after_call(k: Call, body: Seq<Stmt>, fresh: bool, pv: ISet<nat>, pc: ISet<nat>,
    pvq: ISet<nat>, pre: Seq<Stmt>, q: Seq<Stmt>, chs: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        stmts_ok(q, pvq),
        ends_in(call_body(k, body), pc),
        forall|v: nat| pc.contains(v) ==> !#[trigger] writes_in(pre, v),
        forall|v: nat| pvq.contains(v) ==> !#[trigger] writes_in(call_body(k, body), v),
        chs.len() == pre.len() + call_body(k, body).len() + q.len(),
        failed(run(init_cfg(), pre + (call_body(k, body) + q), chs)),
    ensures
        exists|chs2: Seq<Ch>| chs2.len() == chs.len() && #[trigger] after_call_reports(k, body, fresh, pre, q,
            pvq, chs2),
{
    let cc = call_body(k, body);
    let vs = pre + (cc + q);
    lemma_kani_witness(vs, chs);
    let chs2 = choose|chs2: Seq<Ch>| chs2.len() == vs.len() && kani_fails(#[trigger] run(init_cfg(),
        vs, chs2));
    let n = pre.len() as int;
    let m = n + cc.len();
    let chp = chs2.subrange(0, n);
    let chc = chs2.subrange(n, m);
    let chq = chs2.subrange(m, chs2.len() as int);
    assert(chs2 =~= chp + (chc + chq));
    assert(chs2.subrange(0, m) =~= chp + chc);
    assert(chs2.subrange(0, m).subrange(0, n) =~= chp);
    lemma_init_fixed();
    lemma_run_append(init_cfg(), pre, cc + q, chp, chc + chq);
    lemma_run_append(init_cfg(), pre, cc, chp, chc);
    if let SOut::Ok(c) = run(init_cfg(), pre, chp) {
        lemma_run_inv(init_cfg(), pre, chp);
        lemma_run_append(c, cc, q, chc, chq);
        if let SOut::Ok(c2) = run(c, cc, chc) {
            lemma_run_inv(c, cc, chc);
            assert(kani_fails(run(c2, q, chq)));
            assert forall|v: nat| pc.contains(v) implies !is_own_w(#[trigger] get(c.env, v))
                && !is_own_t(get(c.env, v)) by {
                assert(!writes_in(pre, v));
                lemma_run_frame(init_cfg(), pre, chp, v);
            }
            if !touched(cc) {
                assert forall|se: Map<nat, SPtr>| #[trigger] leave_env(cc, c, se, pvq) implies exists|
                    chs3: Seq<Ch>| chs3.len() == q.len() && #[trigger] kani_fails(run(mk(c.m, se), q,
                    chs3)) by {
                    lemma_restore(c, cc, chc, pc, pvq, se);
                    let dw = c.m.w is None && c2.m.w is Some;
                    let dt = c.m.t is None && c2.m.t is Some;
                    lemma_xrun_kani(c2, mk(c.m, se), dw, dt, pvq, q, chq);
                }
            }
            assert forall|se: Map<nat, SPtr>| #[trigger] leave_env(cc, c, se, pvq) implies post_run(se,
                q) by {
                assert forall|v: nat| #[trigger] get(se, v) == get(c2.env, v) || get(se, v)
                    is Unknown by {
                    if !writes_in(cc, v) {
                        lemma_run_frame(c, cc, chc, v);
                    }
                }
                assert forall|v: nat| pvq.contains(v) && #[trigger] get(se, v) is Unknown && is_own_w(
                    get(c2.env, v)) implies harmless(c2.m.w->Some_0) by {
                    assert(!writes_in(cc, v));
                    lemma_run_frame(c, cc, chc, v);
                }
                assert forall|v: nat| pvq.contains(v) && #[trigger] get(se, v) is Unknown && is_own_t(
                    get(c2.env, v)) implies harmless(c2.m.t->Some_0) by {
                    assert(!writes_in(cc, v));
                    lemma_run_frame(c, cc, chc, v);
                }
                assert(post_rel(c2, se, pvq));
                lemma_post(c2, se, pvq, q, chq);
            }
            assert(after_reports(cc, c, q, pvq));
        } else {
            assert(kani_fails(run(init_cfg(), pre + cc, chp + chc)));
            theorem_harness_call(k, body, fresh, pv, pre, chp + chc);
        }
    }
    assert(after_call_reports(k, body, fresh, pre, q, pvq, chs2));
}

// =============================================================================================
// Part 4b. A later top-level call of the target
// =============================================================================================

/// Both runs from exactly related configurations: the second's result is the first's, or
/// undecided earlier; where both go on, they end exactly related, a slot dead only where it was
/// dead or the first run's slot was free at the start.
pub open spec fn xfin(b: Cfg, s: Cfg, dw: bool, dt: bool, pv: ISet<nat>, ss: Seq<Stmt>, chs: Seq<Ch>,
    chs2: Seq<Ch>) -> bool {
    &&& chs2.len() == ss.len()
    &&& xout(run(b, ss, chs), run(s, ss, chs2))
    &&& (run(b, ss, chs) is Ok && run(s, ss, chs2) is Ok) ==> exists|dw2: bool, dt2: bool|
        #[trigger] rel(run(b, ss, chs)->Ok_0, run(s, ss, chs2)->Ok_0, dw2, dt2, pv) && exact(run(b, ss,
        chs)->Ok_0, run(s, ss, chs2)->Ok_0, dw2, dt2) && (dw2 ==> (dw || b.m.w is None)) && (dt2 ==> (
        dt || b.m.t is None)) && (dw ==> dw2) && (dt ==> dt2)
}

pub proof fn lemma_xrun_fin(b: Cfg, s: Cfg, dw: bool, dt: bool, pv: ISet<nat>, ss: Seq<Stmt>,
    chs: Seq<Ch>)
    requires rel(b, s, dw, dt, pv), exact(b, s, dw, dt), stmts_ok(ss, pv), chs.len() == ss.len(),
    ensures exists|chs2: Seq<Ch>| #[trigger] xfin(b, s, dw, dt, pv, ss, chs, chs2),
    decreases ss.len(),
{
    if ss.len() == 0 {
        assert(rel(run(b, ss, chs)->Ok_0, run(s, ss, chs)->Ok_0, dw, dt, pv));
        assert(xfin(b, s, dw, dt, pv, ss, chs, chs));
    } else {
        let st = ss[0];
        let ch = chs[0];
        let ch2 = adj(b.m, ch);
        assert(stmt_ok(ss[0], pv));
        lemma_sim_step(b, s, dw, dt, pv, st, ch);
        lemma_xstep(b, s, dw, dt, pv, st, ch);
        let bo = sstep(b, st, ch);
        let so = sstep(s, st, ch2);
        if bo is Ok && so is Ok {
            let b2 = bo->Ok_0;
            let s2 = so->Ok_0;
            let dw2 = dwn(b, s, dw, st, ch);
            let dt2 = dtn(b, s, dt, st, ch);
            lemma_step_slots(b, st, ch);
            assert(stmts_ok(ss.drop_first(), pv)) by {
                assert forall|i: int| 0 <= i < ss.drop_first().len() implies stmt_ok(
                    #[trigger] ss.drop_first()[i], pv) by {
                    assert(ss.drop_first()[i] == ss[i + 1]);
                }
            }
            lemma_xrun_fin(b2, s2, dw2, dt2, pv, ss.drop_first(), chs.drop_first());
            let rest = choose|r: Seq<Ch>| #[trigger] xfin(b2, s2, dw2, dt2, pv, ss.drop_first(),
                chs.drop_first(), r);
            let chs2 = seq![ch2] + rest;
            assert(chs2[0] == ch2);
            assert(chs2.drop_first() == rest);
            assert(run(s, ss, chs2) == run(s2, ss.drop_first(), rest));
            assert(run(b, ss, chs) == run(b2, ss.drop_first(), chs.drop_first()));
            if run(b, ss, chs) is Ok && run(s, ss, chs2) is Ok {
                let (dw3, dt3) = choose|dw3: bool, dt3: bool| #[trigger] rel(run(b2, ss.drop_first(),
                    chs.drop_first())->Ok_0, run(s2, ss.drop_first(), rest)->Ok_0, dw3, dt3, pv)
                    && exact(run(b2, ss.drop_first(), chs.drop_first())->Ok_0, run(s2, ss.drop_first(),
                    rest)->Ok_0, dw3, dt3) && (dw3 ==> (dw2 || b2.m.w is None)) && (dt3 ==> (dt2
                    || b2.m.t is None)) && (dw2 ==> dw3) && (dt2 ==> dt3);
                assert(dw3 ==> (dw || b.m.w is None));
                assert(dt3 ==> (dt || b.m.t is None));
            }
            assert(xfin(b, s, dw, dt, pv, ss, chs, chs2));
        } else {
            let chs2 = seq![ch2] + chs.drop_first();
            assert(chs2[0] == ch2);
            assert(xfin(b, s, dw, dt, pv, ss, chs, chs2));
        }
    }
}

/// **The restore from a state exactly related to the run's** (a later call after a restore): as
/// `lemma_restore`, with the relation's dead slots kept dead. `v` is the run's state at the call,
/// `s` the code's; the code restores `s`'s slots.
#[verifier::spinoff_prover]
pub proof fn lemma_restore2(v: Cfg, s: Cfg, dw0: bool, dt0: bool, cc: Seq<Stmt>, chs: Seq<Ch>,
    pc: ISet<nat>, pvq: ISet<nat>, se: Map<nat, SPtr>)
    requires
        rel(v, s, dw0, dt0, pvq),
        exact(v, s, dw0, dt0),
        !touched(cc),
        ends_in(cc, pc),
        forall|x: nat| pc.contains(x) ==> !is_own_w(#[trigger] get(v.env, x)) && !is_own_t(get(
            v.env, x)),
        run(v, cc, chs) is Ok,
        leave_env(cc, s, se, pvq),
        forall|x: nat| pvq.contains(x) ==> !writes_in(cc, x),
    ensures ({
        let c2 = run(v, cc, chs)->Ok_0;
        let dw = dw0 || (v.m.w is None && c2.m.w is Some);
        let dt = dt0 || (v.m.t is None && c2.m.t is Some);
        rel(c2, mk(s.m, se), dw, dt, pvq) && exact(c2, mk(s.m, se), dw, dt)
    }),
{
    let c2 = run(v, cc, chs)->Ok_0;
    let r = mk(s.m, se);
    let dw = dw0 || (v.m.w is None && c2.m.w is Some);
    let dt = dt0 || (v.m.t is None && c2.m.t is Some);
    lemma_u_init(v, pc);
    lemma_u_run(v, v, cc, chs, pc);
    lemma_run_inv(v, cc, chs);
    assert forall|x: nat| se.dom().contains(x) implies ptr_ok(s.m, #[trigger] se[x]) by {
        assert(get(se, x) == se[x]);
        lemma_get_ok(s.m, s.env, x);
    }
    assert(cinv(r));
    assert forall|x: nat| var_rel(#[trigger] get(c2.env, x), get(se, x), dw, dt, pvq.contains(x)) by {
        lemma_get_ok(s.m, s.env, x);
        lemma_get_ok(v.m, v.env, x);
        assert(var_rel(get(v.env, x), get(s.env, x), dw0, dt0, pvq.contains(x)));
        if !writes_in(cc, x) {
            lemma_run_frame(v, cc, chs, x);
        }
    }
    if c2.m.w is Some && !dw {
        crate::watched_stub::lemma_dom_refl(c2.m.w->Some_0);
    }
    if c2.m.t is Some && !dt {
        crate::watched_stub::lemma_dom_refl(c2.m.t->Some_0);
    }
    assert(srel(c2.m.w, r.m.w, dw));
    assert(srel(c2.m.t, r.m.t, dt));
}

/// What Kani reports of the rest of a harness from the code's state `s0` after an earlier call
/// restored it: a run of `mid` fails; or the later call `cc` fails in the harness's own instance
/// at the code's state there (`real_call_fails`); or the rest after it fails, from the restored
/// state where the call touched nothing, and in post mode.
pub open spec fn later_reports(k: Call, body: Seq<Stmt>, fresh: bool, s0: Cfg, mid: Seq<Stmt>,
    q: Seq<Stmt>, pvq: ISet<nat>, chs: Seq<Ch>) -> bool {
    let n = mid.len() as int;
    let cc = call_body(k, body);
    let ne = k.cv.len() as int;
    let nb = body.len() as int;
    let m = n + cc.len();
    let s2 = run(s0, mid, chs.subrange(0, n))->Ok_0;
    ||| kani_fails(run(s0, mid, chs.subrange(0, n)))
    ||| (run(s0, mid, chs.subrange(0, n)) is Ok && real_call_fails(k, body, fresh, real_inst(k, s2),
        chs.subrange(n, n + ne), chs.subrange(n + ne, n + ne + nb), chs.subrange(n + ne + nb, m)))
    ||| (run(s0, mid, chs.subrange(0, n)) is Ok && run(s2, cc, chs.subrange(n, m)) is Ok
        && after_reports(cc, s2, q, pvq))
}

/// After the later call, from the run's state `b2` and the code's `s2` exactly related, both runs
/// of the call going on: the code's two decisions at the return report a failure of the rest.
#[verifier::spinoff_prover]
pub proof fn lemma_after_call_from_after(k: Call, body: Seq<Stmt>, pc: ISet<nat>, pvq: ISet<nat>, b2: Cfg,
    s2: Cfg, dw2: bool, dt2: bool, chc: Seq<Ch>, chc2: Seq<Ch>, q: Seq<Stmt>, chq: Seq<Ch>)
    requires
        rel(b2, s2, dw2, dt2, pvq),
        exact(b2, s2, dw2, dt2),
        xfin(b2, s2, dw2, dt2, pvq, call_body(k, body), chc, chc2),
        run(b2, call_body(k, body), chc) is Ok,
        run(s2, call_body(k, body), chc2) is Ok,
        stmts_ok(q, pvq),
        chq.len() == q.len(),
        kani_fails(run(run(b2, call_body(k, body), chc)->Ok_0, q, chq)),
        ends_in(call_body(k, body), pc),
        forall|x: nat| pc.contains(x) ==> !is_own_w(#[trigger] get(b2.env, x)) && !is_own_t(get(
            b2.env, x)),
        forall|x: nat| pvq.contains(x) ==> !#[trigger] writes_in(call_body(k, body), x),
    ensures after_reports(call_body(k, body), s2, q, pvq),
{
    let cc = call_body(k, body);
    let b3 = run(b2, cc, chc)->Ok_0;
    let s3 = run(s2, cc, chc2)->Ok_0;
    let (dw3, dt3) = choose|dw3: bool, dt3: bool| #[trigger] rel(b3, s3, dw3, dt3, pvq) && exact(
        b3, s3, dw3, dt3) && (dw3 ==> (dw2 || b2.m.w is None)) && (dt3 ==> (dt2 || b2.m.t
        is None)) && (dw2 ==> dw3) && (dt2 ==> dt3);
    assert(kani_fails(run(b3, q, chq)));
    lemma_run_inv(b2, cc, chc);
    if !touched(cc) {
        assert forall|se: Map<nat, SPtr>| #[trigger] leave_env(cc, s2, se, pvq) implies exists|
            chs3: Seq<Ch>| chs3.len() == q.len() && #[trigger] kani_fails(run(mk(s2.m, se), q,
            chs3)) by {
            lemma_restore2(b2, s2, dw2, dt2, cc, chc, pc, pvq, se);
            let dw = dw2 || (b2.m.w is None && b3.m.w is Some);
            let dt = dt2 || (b2.m.t is None && b3.m.t is Some);
            lemma_xrun_kani(b3, mk(s2.m, se), dw, dt, pvq, q, chq);
        }
    }
    assert forall|se: Map<nat, SPtr>| #[trigger] leave_env(cc, s2, se, pvq) implies post_run(se,
        q) by {
        assert forall|x: nat| #[trigger] get(se, x) == get(b3.env, x) || get(se, x)
            is Unknown by {
            assert(var_rel(get(b2.env, x), get(s2.env, x), dw2, dt2, pvq.contains(x)));
            if !writes_in(cc, x) {
                lemma_run_frame(b2, cc, chc, x);
            }
        }
        assert forall|x: nat| pvq.contains(x) && #[trigger] get(se, x) is Unknown && is_own_w(
            get(b3.env, x)) implies harmless(b3.m.w->Some_0) by {
            assert(!writes_in(cc, x));
            lemma_run_frame(b2, cc, chc, x);
            assert(var_rel(get(b2.env, x), get(s2.env, x), dw2, dt2, pvq.contains(x)));
            lemma_get_ok(b2.m, b2.env, x);
            // Unknown to the code there, so `W` is dead in the relation, and stays dead
            // through the call: harmless.
            assert(dw2);
            assert(srel(b3.m.w, s3.m.w, dw3));
        }
        assert forall|x: nat| pvq.contains(x) && #[trigger] get(se, x) is Unknown && is_own_t(
            get(b3.env, x)) implies harmless(b3.m.t->Some_0) by {
            assert(!writes_in(cc, x));
            lemma_run_frame(b2, cc, chc, x);
            assert(var_rel(get(b2.env, x), get(s2.env, x), dw2, dt2, pvq.contains(x)));
            lemma_get_ok(b2.m, b2.env, x);
            assert(dt2);
            assert(srel(b3.m.t, s3.m.t, dt3));
        }
        assert(post_rel(b3, se, pvq));
        lemma_post(b3, se, pvq, q, chq);
    }
}

/// `later_reports` from each of its three cases (the choices' bookkeeping).
pub proof fn lemma_lr_mid(k: Call, body: Seq<Stmt>, fresh: bool, s0: Cfg, mid: Seq<Stmt>,
    q: Seq<Stmt>, pvq: ISet<nat>, chp2: Seq<Ch>)
    requires chp2.len() == mid.len(), kani_fails(run(s0, mid, chp2)),
    ensures ({
        let chs2 = chp2 + nos((call_body(k, body) + q).len());
        later_reports(k, body, fresh, s0, mid, q, pvq, chs2)
    }),
{
    let chs2 = chp2 + nos((call_body(k, body) + q).len());
    assert(chs2.subrange(0, mid.len() as int) =~= chp2);
}

pub proof fn lemma_lr_call(k: Call, body: Seq<Stmt>, fresh: bool, s0: Cfg, mid: Seq<Stmt>,
    q: Seq<Stmt>, pvq: ISet<nat>, chp2: Seq<Ch>, chc2: Seq<Ch>)
    requires
        chp2.len() == mid.len(),
        chc2.len() == call_body(k, body).len(),
        run(s0, mid, chp2) is Ok,
        ({
            let ne = k.cv.len() as int;
            let nb = body.len() as int;
            real_call_fails(k, body, fresh, real_inst(k, run(s0, mid, chp2)->Ok_0), chc2.subrange(0,
                ne), chc2.subrange(ne, ne + nb), chc2.subrange(ne + nb, chc2.len() as int))
        }),
    ensures later_reports(k, body, fresh, s0, mid, q, pvq, chp2 + (chc2 + nos(q.len()))),
{
    let chs2 = chp2 + (chc2 + nos(q.len()));
    let n = mid.len() as int;
    let m = n + call_body(k, body).len();
    let ne = k.cv.len() as int;
    let nb = body.len() as int;
    assert(chs2.subrange(0, n) =~= chp2);
    assert(chs2.subrange(n, n + ne) =~= chc2.subrange(0, ne));
    assert(chs2.subrange(n + ne, n + ne + nb) =~= chc2.subrange(ne, ne + nb));
    assert(chs2.subrange(n + ne + nb, m) =~= chc2.subrange(ne + nb, chc2.len() as int));
}

pub proof fn lemma_lr_after(k: Call, body: Seq<Stmt>, fresh: bool, s0: Cfg, mid: Seq<Stmt>,
    q: Seq<Stmt>, pvq: ISet<nat>, chp2: Seq<Ch>, chc2: Seq<Ch>, chq: Seq<Ch>)
    requires
        chp2.len() == mid.len(),
        chc2.len() == call_body(k, body).len(),
        run(s0, mid, chp2) is Ok,
        run(run(s0, mid, chp2)->Ok_0, call_body(k, body), chc2) is Ok,
        after_reports(call_body(k, body), run(s0, mid, chp2)->Ok_0, q, pvq),
    ensures later_reports(k, body, fresh, s0, mid, q, pvq, chp2 + (chc2 + chq)),
{
    let chs2 = chp2 + (chc2 + chq);
    let n = mid.len() as int;
    let m = n + call_body(k, body).len();
    assert(chs2.subrange(0, n) =~= chp2);
    assert(chs2.subrange(n, m) =~= chc2);
}

/// **The harness after a later top-level call.** From the run's state `b0` and the code's `s0`
/// after an earlier call restored the harness's state (exactly related), a run of the rest (`mid`,
/// the later call, `q`) that fails as Kani reports makes Kani report a failure from the code's
/// state: in `mid`, at the later call in the harness's own instance at the code's state (from any
/// state), or after it (from the restored state where the call touched nothing, and in post mode).
#[verifier::spinoff_prover]
pub proof fn theorem_after_call_from(k: Call, body: Seq<Stmt>, fresh: bool, pv: ISet<nat>, pc: ISet<nat>,
    pvq: ISet<nat>, b0: Cfg, s0: Cfg, dw0: bool, dt0: bool, mid: Seq<Stmt>, q: Seq<Stmt>, chs: Seq<Ch>)
    requires
        rel(b0, s0, dw0, dt0, pvq),
        exact(b0, s0, dw0, dt0),
        call_wf(k, body, pv),
        stmts_ok(mid, pvq),
        stmts_ok(call_body(k, body), pvq),
        stmts_ok(q, pvq),
        ends_in(call_body(k, body), pc),
        forall|x: nat| pc.contains(x) ==> (!is_own_w(#[trigger] get(b0.env, x)) && !is_own_t(get(
            b0.env, x)) && !writes_in(mid, x)),
        forall|x: nat| pvq.contains(x) ==> !#[trigger] writes_in(call_body(k, body), x),
        chs.len() == mid.len() + call_body(k, body).len() + q.len(),
        kani_fails(run(b0, mid + (call_body(k, body) + q), chs)),
    ensures
        exists|chs2: Seq<Ch>| chs2.len() == chs.len() && #[trigger] later_reports(k, body, fresh, s0,
            mid, q, pvq, chs2),
{
    let cc = call_body(k, body);
    let n = mid.len() as int;
    let m = n + cc.len();
    let chp = chs.subrange(0, n);
    let chc = chs.subrange(n, m);
    let chq = chs.subrange(m, chs.len() as int);
    assert(chs =~= chp + (chc + chq));
    lemma_run_append(b0, mid, cc + q, chp, chc + chq);
    lemma_xrun_fin(b0, s0, dw0, dt0, pvq, mid, chp);
    let chp2 = choose|r: Seq<Ch>| #[trigger] xfin(b0, s0, dw0, dt0, pvq, mid, chp, r);
    if !(run(b0, mid, chp) is Ok) || !(run(s0, mid, chp2) is Ok) {
        // The run fails in `mid`: so does the code's, or it fails undecided there.
        lemma_lr_mid(k, body, fresh, s0, mid, q, pvq, chp2);
    } else {
        let b2 = run(b0, mid, chp)->Ok_0;
        let s2 = run(s0, mid, chp2)->Ok_0;
        let (dw2, dt2) = choose|dw2: bool, dt2: bool| #[trigger] rel(b2, s2, dw2, dt2, pvq) && exact(b2,
            s2, dw2, dt2) && (dw2 ==> (dw0 || b0.m.w is None)) && (dt2 ==> (dt0 || b0.m.t is None))
            && (dw0 ==> dw2) && (dt0 ==> dt2);
        lemma_run_append(b2, cc, q, chc, chq);
        lemma_run_inv(b0, mid, chp);
        lemma_run_inv(s0, mid, chp2);
        lemma_xrun_fin(b2, s2, dw2, dt2, pvq, cc, chc);
        let chc2 = choose|r: Seq<Ch>| #[trigger] xfin(b2, s2, dw2, dt2, pvq, cc, chc, r);
        if !(run(b2, cc, chc) is Ok) || !(run(s2, cc, chc2) is Ok) {
            // The call fails (as Kani reports): so does the code's run of it from its state, and
            // `lemma_harness_call_from` at the code's state reports it.
            assert(kani_fails(run(s2, cc, chc2)));
            crate::watched_stub_own_call::lemma_harness_call_from(k, body, fresh, pv, s2, chc2);
            lemma_lr_call(k, body, fresh, s0, mid, q, pvq, chp2, chc2);
        } else {
            assert forall|x: nat| pc.contains(x) implies !is_own_w(#[trigger] get(b2.env, x))
                && !is_own_t(get(b2.env, x)) by {
                assert(!is_own_w(get(b0.env, x)));
                lemma_run_frame(b0, mid, chp, x);
            }
            lemma_after_call_from_after(k, body, pc, pvq, b2, s2, dw2, dt2, chc, chc2, q, chq);
            lemma_lr_after(k, body, fresh, s0, mid, q, pvq, chp2, chc2, chq);
        }
    }
}

/// `theorem_after_call_two_restore` (two top-level calls, the first restoring) is in `watched_stub_n.rs`,
/// restated from `theorem_after_call_tops`.

/// What Kani reports of a harness with two top-level calls of which the first restores.
pub open spec fn two_reports(k1: Call, b1: Seq<Stmt>, f1: bool, k2: Call, b2: Seq<Stmt>, f2: bool,
    pvq: ISet<nat>, pre: Seq<Stmt>, mid: Seq<Stmt>, q: Seq<Stmt>, chs: Seq<Ch>) -> bool {
    let n = pre.len() as int;
    let c1s = call_body(k1, b1);
    let m = n + c1s.len();
    let c = run(init_cfg(), pre, chs.subrange(0, n))->Ok_0;
    ||| crate::watched_stub_own_call::harness_reports(k1, b1, f1, pre, chs.subrange(0, m))
    ||| (run(init_cfg(), pre + c1s, chs.subrange(0, m)) is Ok && forall|se: Map<nat, SPtr>| #[trigger]
        leave_env(c1s, c, se, pvq) ==> exists|chs3: Seq<Ch>| chs3.len() == chs.len() - m && #[trigger]
        later_reports(k2, b2, f2, mk(c.m, se), mid, q, pvq, chs3))
}

/// A statement whose step never fails: no access, no protector end, no gate check.
pub open spec fn safe_st(st: Stmt) -> bool {
    !acc_ev(st) && !(st is End) && !(st is Check) && !(st is Keep)
}

pub proof fn lemma_safe_run(c: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>)
    requires forall|i: int| 0 <= i < ss.len() ==> #[trigger] safe_st(ss[i]),
    ensures run(c, ss, chs) is Ok,
    decreases ss.len(),
{
    if ss.len() > 0 {
        assert(safe_st(ss[0]));
        assert(sstep(c, ss[0], chs[0]) is Ok);
        assert forall|i: int| 0 <= i < ss.drop_first().len() implies #[trigger] safe_st(
            ss.drop_first()[i]) by {
            assert(ss.drop_first()[i] == ss[i + 1]);
        }
        lemma_safe_run(sstep(c, ss[0], chs[0])->Ok_0, ss.drop_first(), chs.drop_first());
    }
}

/// What Kani reports of a top-level call of the target in post mode (an earlier call touched the
/// byte: `pre_unknown`): an entry retag that reads the byte, or any protector end of the call, in
/// assume mode, fails as undecided (`fp_assume_result`); so does a footprint item at the byte
/// (`watched_fp_sim`); otherwise the body's checks fail in the instance whose slots and argument
/// tags are the harness's (one of the havoc's choices; every instance's body checks are
/// assertions).
pub open spec fn post_call_reports(k: Call, body: Seq<Stmt>, fresh: bool, v: Cfg, chs: Seq<Ch>)
    -> bool {
    let ne = k.cv.len() as int;
    let nb = body.len() as int;
    ||| (exists|i: int| 0 <= i < k.cv.len() && #[trigger] acc_ev(crate::watched_stub::entry_stmt(k,
        i)))
    ||| k.ends.len() > 0
    ||| k.fp.len() > 0
    ||| (match run(real_inst(k, v), seg_e(k), chs.subrange(0, ne)) {
        SOut::Ok(c1) => kani_fails(run(c1, pbody(body, fresh), chs.subrange(ne, ne + nb))),
        o => kani_fails(o),
    })
}

/// **A later top-level call in post mode.** A run of it that fails as Kani reports, from a
/// state the harness reaches, makes the code report it (`post_call_reports`).
pub proof fn lemma_post_call(k: Call, body: Seq<Stmt>, fresh: bool, pv: ISet<nat>, v: Cfg,
    chs: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        cinv(v),
        chs.len() == call_body(k, body).len(),
        kani_fails(run(v, call_body(k, body), chs)),
    ensures post_call_reports(k, body, fresh, v, chs),
{
    let ne = k.cv.len() as int;
    let nb = body.len() as int;
    let che = chs.subrange(0, ne);
    let chb = chs.subrange(ne, ne + nb);
    let chq = chs.subrange(ne + nb, chs.len() as int);
    let e = seg_e(k);
    let p = seg_p(k);
    if !(exists|i: int| 0 <= i < k.cv.len() && #[trigger] acc_ev(crate::watched_stub::entry_stmt(k,
        i))) && k.ends.len() == 0 && k.fp.len() == 0 {
        assert(e.len() == ne);
        assert(chs =~= che + (chb + chq));
        assert(call_body(k, body) =~= e + (body + p));
        assert forall|i: int| 0 <= i < e.len() implies #[trigger] safe_st(e[i]) by {
            assert(e[i] == crate::watched_stub::entry_stmt(k, i));
            assert(!acc_ev(crate::watched_stub::entry_stmt(k, i)));
        }
        assert forall|i: int| 0 <= i < p.len() implies #[trigger] safe_st(p[i]) by {
            assert(p[i] == Stmt::Forget { dst: k.av[i] });
        }
        lemma_strip(k, v.m, v.env);
        crate::watched_stub_own_call::lemma_call_cvs(k, body, pv);
        lemma_run_append(v, e, body + p, che, chb + chq);
        lemma_safe_run(v, e, che);
        let c0 = real_inst(k, v);
        crate::watched_stub::lemma_up_run(k, v, c0, e, che);
        let v1 = run(v, e, che)->Ok_0;
        let c1 = run(c0, e, che)->Ok_0;
        lemma_run_append(v1, body, p, chb, chq);
        crate::watched_stub::lemma_up_run(k, v1, c1, body, chb);
        crate::watched_stub_own_call::lemma_pbody_run(c1, body, fresh, chb);
        if let SOut::Ok(v2) = run(v1, body, chb) {
            lemma_safe_run(v2, p, chq);
            assert(false);
        }
    }
}

// =============================================================================================
// Part 5. Footprint stubs inside the call: the real program
// =============================================================================================

/// One footprint stub (with its gate), at any place of a program: if a run of the program with
/// the body fails (any slot), a run of the program with the stub fails.
pub proof fn theorem_stub_sound_g(k: Call, body: Seq<Stmt>, fresh: bool, pv: ISet<nat>,
    pre: Seq<Stmt>, cont: Seq<Stmt>, chs: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        proof_ok(k, body, fresh),
        prot_closed(body),
        stmts_ok(cont, pv),
        fresh ==> no_retag(pre),
        chs.len() == pre.len() + call_body(k, body).len() + cont.len(),
        failed(run(init_cfg(), pre + (call_body(k, body) + cont), chs)),
    ensures
        exists|chs2: Seq<Ch>| chs2.len() == pre.len() + call_stub_g(k).len() + cont.len() && failed(
            #[trigger] run(init_cfg(), pre + (call_stub_g(k) + cont), chs2)),
{
    let chp = chs.subrange(0, pre.len() as int);
    let chr = chs.subrange(pre.len() as int, chs.len() as int);
    assert(chs =~= chp + chr);
    lemma_init_fixed();
    lemma_prot_closed(body);
    lemma_run_append(init_cfg(), pre, call_body(k, body) + cont, chp, chr);
    if let SOut::Ok(c) = run(init_cfg(), pre, chp) {
        lemma_run_inv(init_cfg(), pre, chp);
        if fresh {
            lemma_run_noretag(init_cfg(), pre, chp, chp);
        }
        theorem_call_cont_fin(k, body, fresh, pv, c, cont, chr);
        let chr2 = choose|r: Seq<Ch>| #[trigger] cont_fin(k, body, pv, c, cont, chr, r);
        lemma_run_append(init_cfg(), pre, call_stub_g(k) + cont, chp, chr2);
        assert(failed(run(init_cfg(), pre + (call_stub_g(k) + cont), chp + chr2)));
    } else {
        let chr2 = nos((call_stub_g(k) + cont).len());
        lemma_run_append(init_cfg(), pre, call_stub_g(k) + cont, chp, chr2);
        assert(failed(run(init_cfg(), pre + (call_stub_g(k) + cont), chp + chr2)));
    }
}

/// **The harness after the call, with a footprint stub inside the proof's call.** The real harness
/// runs the inner function's body; the code runs its stub (`call_stub_g`) inside the proof's
/// top-level call. If the inner footprint's proof passed and a run of the real harness fails (any
/// slot), Kani reports a failure of the harness as the code runs it (`theorem_after_call`): of the prefix,
/// of the call in the harness's own instance, or of the rest after the call, from the restored
/// state where the call, the stub's events included, touched nothing, and in post mode.
pub proof fn theorem_after_call_nested(ko: Call, ki: Call, body_i: Seq<Stmt>, fi: bool, fo: bool,
    pv: ISet<nat>, pvi: ISet<nat>, pc: ISet<nat>, pvq: ISet<nat>, pre: Seq<Stmt>, pre_o: Seq<Stmt>,
    cont_o: Seq<Stmt>, q: Seq<Stmt>, chs: Seq<Ch>)
    requires
        call_wf(ki, body_i, pvi),
        proof_ok(ki, body_i, fi),
        prot_closed(body_i),
        stmts_ok(cont_o + (seg_p(ko) + q), pvi),
        fi ==> no_retag(pre + (seg_e(ko) + pre_o)),
        call_wf(ko, pre_o + (call_stub_g(ki) + cont_o), pv),
        stmts_ok(q, pvq),
        ends_in(call_body(ko, pre_o + (call_stub_g(ki) + cont_o)), pc),
        forall|v: nat| pc.contains(v) ==> !#[trigger] writes_in(pre, v),
        forall|v: nat| pvq.contains(v) ==> !#[trigger] writes_in(call_body(ko, pre_o + (call_stub_g(
            ki) + cont_o)), v),
        chs.len() == pre.len() + call_body(ko, pre_o + (call_body(ki, body_i) + cont_o)).len()
            + q.len(),
        failed(run(init_cfg(), pre + (call_body(ko, pre_o + (call_body(ki, body_i) + cont_o)) + q),
            chs)),
    ensures
        exists|chs2: Seq<Ch>| chs2.len() == pre.len() + call_body(ko, pre_o + (call_stub_g(ki)
            + cont_o)).len() + q.len() && #[trigger] after_call_reports(ko, pre_o + (call_stub_g(ki)
            + cont_o), fo, pre, q, pvq, chs2),
{
    let bi = call_body(ki, body_i);
    let bs = call_stub_g(ki);
    let pre2 = pre + (seg_e(ko) + pre_o);
    let cont2 = cont_o + (seg_p(ko) + q);
    assert(pre + (call_body(ko, pre_o + (bi + cont_o)) + q) =~= pre2 + (bi + cont2));
    assert(pre + (call_body(ko, pre_o + (bs + cont_o)) + q) =~= pre2 + (bs + cont2));
    theorem_stub_sound_g(ki, body_i, fi, pvi, pre2, cont2, chs);
    let chs1 = choose|chs2: Seq<Ch>| chs2.len() == pre2.len() + bs.len() + cont2.len() && failed(
        #[trigger] run(init_cfg(), pre2 + (bs + cont2), chs2));
    theorem_after_call(ko, pre_o + (bs + cont_o), fo, pv, pc, pvq, pre, q, chs1);
}

// =============================================================================================
// Part 6. The code before the fix fails the statement (`proof_nested_stub_touches.rs`'s program)
// =============================================================================================

/// The code before a fix of its hooks for the harness after the call: a footprint stub's accesses
/// (`seg_a`, applied by `watched_fp_event` through `watched_access_hint`) do not mark the byte
/// touched. Its `touched` for a call with one footprint stub inside.
pub open spec fn touched_prefix(ko: Call, pre_o: Seq<Stmt>, ki: Call, cont_o: Seq<Stmt>) -> bool {
    touched(seg_e(ko) + (pre_o + (seg_g(ki) + seg_e(ki) + seg_f(ki) + seg_p(ki)) + cont_o)
        + seg_p(ko))
}

/// `s = &*px`: a shared reference whose range covers the byte, outside any `UnsafeCell`.
pub open spec fn p_g() -> Retag {
    Retag { covers: true, in_cell: false, freeze: true, is_shared: true, is_protected: false,
        is_strong: false }
}

/// `inner(p: *mut u8)`, footprint `wr(p)`: its argument passed raw, from the outer body's variable
/// 2 (`outer`'s tag local) to `inner`'s tag local 3.
pub open spec fn p_ki() -> Call {
    Call { cv: seq![2nat], av: seq![3nat], entry: seq![Entry::Raw], fp: seq![(0nat, true, false)],
        ends: Seq::empty(), outs: Seq::empty() }
}

/// `outer(p: *mut u8)`, footprint `wr(p)`: its argument passed raw, from the harness's `px`
/// (variable 0) to `outer`'s tag local 2; its body writes `inner`'s tag local 3.
pub open spec fn p_ko() -> Call {
    Call { cv: seq![0nat], av: seq![2nat], entry: seq![Entry::Raw], fp: seq![(0nat, true, false)],
        ends: Seq::empty(), outs: seq![3nat] }
}

/// `inner`'s body: `*p = 1`.
pub open spec fn p_body_i() -> Seq<Stmt> {
    seq![Stmt::Acc { v: 3, wr: true }]
}

/// `outer`'s body as the code runs it (`stub_verified(inner)`) and as the program runs it.
pub open spec fn p_bo_code() -> Seq<Stmt> {
    Seq::empty() + (call_stub_g(p_ki()) + Seq::empty())
}

pub open spec fn p_bo_real() -> Seq<Stmt> {
    Seq::empty() + (call_body(p_ki(), p_body_i()) + Seq::empty())
}

/// The harness before the call: `px = &raw mut x` (the root tag), `s = &*px`; after it:
/// `let _v = *s`.
pub open spec fn p_pre() -> Seq<Stmt> {
    seq![Stmt::Root { dst: 0 }, Stmt::Retag { dst: 1, src: 0, g: p_g() }]
}

pub open spec fn p_q() -> Seq<Stmt> {
    seq![Stmt::Acc { v: 1, wr: false }]
}

pub open spec fn cons<A>(a: A, x: Seq<A>) -> Seq<A> {
    seq![a] + x
}

pub proof fn lemma_cons<A>(a: A, x: Seq<A>)
    ensures cons(a, x).len() == x.len() + 1, cons(a, x)[0] == a, cons(a, x).drop_first() == x,
{
    assert(cons(a, x).drop_first() =~= x);
}

pub proof fn lemma_run_cons(c: Cfg, a: Stmt, x: Seq<Stmt>, chs: Seq<Ch>)
    requires chs.len() > 0,
    ensures run(c, cons(a, x), chs) == (match sstep(c, a, chs[0]) {
        SOut::Ok(c2) => run(c2, x, chs.drop_first()),
        o => o,
    }),
{
    lemma_cons(a, x);
}

/// The statements of the program's call of `outer`: as the code runs it, and in the real program.
pub open spec fn p_call_code() -> Seq<Stmt> {
    cons(Stmt::Pass { dst: 2, src: 0 }, cons(Stmt::Check { v: 2, on: true }, cons(Stmt::Pass { dst: 3,
        src: 2 }, cons(Stmt::Acc { v: 3, wr: true }, cons(Stmt::Forget { dst: 3 }, cons(Stmt::Forget {
        dst: 2 }, Seq::empty()))))))
}

pub open spec fn p_call_real() -> Seq<Stmt> {
    cons(Stmt::Pass { dst: 2, src: 0 }, cons(Stmt::Pass { dst: 3, src: 2 }, cons(Stmt::Acc { v: 3,
        wr: true }, cons(Stmt::Forget { dst: 3 }, cons(Stmt::Forget { dst: 2 }, Seq::empty())))))
}

pub proof fn lemma_nested_write_seqs()
    ensures
        seg_e(p_ko()) =~= seq![Stmt::Pass { dst: 2, src: 0 }],
        seg_a(p_ko()) =~= seq![Stmt::Acc { v: 2, wr: true }],
        seg_p(p_ko()) =~= seq![Stmt::Forget { dst: 2 }],
        seg_g(p_ki()) =~= seq![Stmt::Check { v: 2, on: true }],
        seg_e(p_ki()) =~= seq![Stmt::Pass { dst: 3, src: 2 }],
        seg_a(p_ki()) =~= seq![Stmt::Acc { v: 3, wr: true }],
        seg_f(p_ki()) =~= Seq::<Stmt>::empty(),
        seg_p(p_ki()) =~= seq![Stmt::Forget { dst: 3 }],
        p_bo_code() =~= seq![Stmt::Check { v: 2, on: true }, Stmt::Pass { dst: 3, src: 2 }, Stmt::Acc {
            v: 3, wr: true }, Stmt::Forget { dst: 3 }],
        p_bo_real() =~= seq![Stmt::Pass { dst: 3, src: 2 }, Stmt::Acc { v: 3, wr: true },
            Stmt::Forget { dst: 3 }],
        call_body(p_ko(), p_bo_code()) =~= p_call_code(),
        call_body(p_ko(), p_bo_real()) =~= p_call_real(),
        pbody(p_bo_code(), false) =~= p_bo_code(),
        pbody(p_body_i(), false) =~= p_body_i(),
{
    let ko = p_ko();
    let ki = p_ki();
    assert(seg_e(ko) =~= seq![Stmt::Pass { dst: 2, src: 0 }]) by {
        assert(entry_stmt(ko, 0) == Stmt::Pass { dst: 2, src: 0 });
    }
    assert(seg_a(ko) =~= seq![Stmt::Acc { v: 2, wr: true }]);
    assert(seg_p(ko) =~= seq![Stmt::Forget { dst: 2 }]);
    assert(seg_g(ki) =~= seq![Stmt::Check { v: 2, on: true }]);
    assert(seg_e(ki) =~= seq![Stmt::Pass { dst: 3, src: 2 }]) by {
        assert(entry_stmt(ki, 0) == Stmt::Pass { dst: 3, src: 2 });
    }
    assert(seg_a(ki) =~= seq![Stmt::Acc { v: 3, wr: true }]);
    assert(seg_f(ki) =~= Seq::<Stmt>::empty());
    assert(seg_p(ki) =~= seq![Stmt::Forget { dst: 3 }]);
    assert(p_bo_code() =~= seq![Stmt::Check { v: 2, on: true }, Stmt::Pass { dst: 3, src: 2 },
        Stmt::Acc { v: 3, wr: true }, Stmt::Forget { dst: 3 }]);
    assert(p_bo_real() =~= seq![Stmt::Pass { dst: 3, src: 2 }, Stmt::Acc { v: 3, wr: true },
        Stmt::Forget { dst: 3 }]);
    assert(call_body(ko, p_bo_code()) =~= p_call_code());
    assert(call_body(ko, p_bo_real()) =~= p_call_real());
    assert(pbody(p_bo_code(), false) =~= p_bo_code());
    assert(pbody(p_body_i(), false) =~= p_body_i());
}

pub open spec fn p_root() -> SPtr {
    SPtr::Tag { w: false, t: false, own: Own::No }
}

/// `s`'s node in `W` (Frozen, initialized by the retag's read), and after the stub's write.
pub open spec fn p_fz() -> WNode {
    new_wnode(p_g())
}

pub open spec fn p_dis() -> WNode {
    WNode { perm: Perm::Disabled, ..p_fz() }
}

pub open spec fn p_m(w: Option<WNode>) -> SMon {
    SMon { w, t: None, tw: false, wt: false }
}

/// The harness's state at the call: with `s` in `W` when the retag's choice is `W`, no slot
/// otherwise (`s` is a shared reference, never in `T`).
pub open spec fn p_c(ch: Ch) -> Cfg {
    if ch is W {
        mk(p_m(Some(p_fz())), Map::empty().insert(0, p_root()).insert(1, SPtr::Tag { w: true, t: false,
            own: Own::W }))
    } else {
        mk(p_m(None), Map::empty().insert(0, p_root()).insert(1, p_root()))
    }
}

pub proof fn lemma_nested_write_nodes()
    ensures
        p_fz() == (WNode { perm: Perm::Frozen, protected: false, strong: false, initialized: true,
            cell: false }),
        !new_is_cell(p_g()),
        w_foreign(p_fz(), true) == Some(p_dis()),
        w_local(p_dis(), false) is None,
        w_local(p_fz(), false) == Some(p_fz()),
        dom(p_dis(), p_dis()),
{
}

pub proof fn lemma_nested_write_pre(chp: Seq<Ch>)
    requires chp.len() == 2,
    ensures run(init_cfg(), p_pre(), chp) == SOut::Ok(p_c(chp[1])),
{
    lemma_nested_write_nodes();
    let r = Stmt::Root { dst: 0 };
    let g = Stmt::Retag { dst: 1, src: 0, g: p_g() };
    assert(p_pre() =~= cons(r, cons(g, Seq::empty())));
    let c1 = set(init_cfg(), 0, p_root());
    lemma_run_cons(init_cfg(), r, cons(g, Seq::empty()), chp);
    lemma_run_cons(c1, g, Seq::empty(), chp.drop_first());
    assert(get(c1.env, 0) == p_root());
    assert(init_cfg().env.insert(0, p_root()) == Map::<nat, SPtr>::empty().insert(0, p_root()));
    assert(sstep(c1, g, chp[1]) == SOut::Ok(p_c(chp[1])));
}

/// The real program's call (`inner`'s body inlined), from the state with `s` in `W`: the write
/// through `px` disables `s`'s node.
pub proof fn lemma_nested_write_call_real(chc: Seq<Ch>)
    requires chc.len() == 5,
    ensures run(p_c(Ch::W), p_call_real(), chc) == SOut::Ok(mk(p_m(Some(p_dis())), p_c(Ch::W).env.insert(
        2, p_root()).insert(3, p_root()).insert(3, SPtr::Unknown).insert(2, SPtr::Unknown))),
{
    lemma_nested_write_nodes();
    let c = p_c(Ch::W);
    let a = Stmt::Pass { dst: 2, src: 0 };
    let b = Stmt::Pass { dst: 3, src: 2 };
    let w = Stmt::Acc { v: 3, wr: true };
    let f3 = Stmt::Forget { dst: 3 };
    let f2 = Stmt::Forget { dst: 2 };
    let e0 = Seq::<Stmt>::empty();
    let c1 = set(c, 2, p_root());
    let c2 = set(c1, 3, p_root());
    let c3 = mk(p_m(Some(p_dis())), c2.env);
    let c4 = set(c3, 3, SPtr::Unknown);
    let c5 = set(c4, 2, SPtr::Unknown);
    lemma_run_cons(c, a, cons(b, cons(w, cons(f3, cons(f2, e0)))), chc);
    assert(get(c.env, 0) == p_root());
    lemma_run_cons(c1, b, cons(w, cons(f3, cons(f2, e0))), chc.drop_first());
    assert(get(c1.env, 2) == p_root());
    lemma_run_cons(c2, w, cons(f3, cons(f2, e0)), chc.drop_first().drop_first());
    assert(get(c2.env, 3) == p_root());
    assert(sstep(c2, w, chc[2]) == SOut::Ok(c3));
    lemma_run_cons(c3, f3, cons(f2, e0), chc.drop_first().drop_first().drop_first());
    lemma_run_cons(c4, f2, e0, chc.drop_first().drop_first().drop_first().drop_first());
}

/// **The real harness fails, as Kani reports a failure** (`W` rejects the read through `s`:
/// Miri reports undefined behavior at `*s`).
pub proof fn lemma_nested_write_real(chs: Seq<Ch>)
    requires chs.len() == 8, chs[1] is W,
    ensures run(init_cfg(), p_pre() + (call_body(p_ko(), p_bo_real()) + p_q()), chs) == SOut::Ub(true),
{
    lemma_nested_write_seqs();
    lemma_nested_write_nodes();
    let chp = chs.subrange(0, 2);
    let chc = chs.subrange(2, 7);
    let chq = chs.subrange(7, 8);
    assert(chs =~= chp + (chc + chq));
    lemma_run_append(init_cfg(), p_pre(), p_call_real() + p_q(), chp, chc + chq);
    lemma_nested_write_pre(chp);
    assert(chp[1] == chs[1]);
    lemma_run_append(p_c(Ch::W), p_call_real(), p_q(), chc, chq);
    lemma_nested_write_call_real(chc);
    let c5 = run(p_c(Ch::W), p_call_real(), chc)->Ok_0;
    assert(get(c5.env, 1) == SPtr::Tag { w: true, t: false, own: Own::W });
    let r = Stmt::Acc { v: 1, wr: false };
    assert(p_q() =~= cons(r, Seq::empty()));
    lemma_run_cons(c5, r, Seq::empty(), chq);
}

/// **The code before the fix restores the harness's state**: no event of the call but the stub's
/// write marks the byte. The fixed code does not: the stub's write touches it.
pub proof fn lemma_nested_write_touched()
    ensures
        !touched_prefix(p_ko(), Seq::empty(), p_ki(), Seq::empty()),
        touched(call_body(p_ko(), p_bo_code())),
{
    lemma_nested_write_seqs();
    let ss = seg_e(p_ko()) + (Seq::<Stmt>::empty() + (seg_g(p_ki()) + seg_e(p_ki()) + seg_f(p_ki())
        + seg_p(p_ki())) + Seq::<Stmt>::empty()) + seg_p(p_ko());
    assert(ss =~= seq![Stmt::Pass { dst: 2, src: 0 }, Stmt::Check { v: 2, on: true }, Stmt::Pass {
        dst: 3, src: 2 }, Stmt::Forget { dst: 3 }, Stmt::Forget { dst: 2 }]);
    assert forall|i: int| 0 <= i < ss.len() implies !#[trigger] acc_ev(ss[i]) by {}
    assert(acc_ev(p_call_code()[3]));
}

pub proof fn lemma_run1(c: Cfg, a: Stmt, chs: Seq<Ch>)
    requires chs.len() > 0,
    ensures run(c, seq![a], chs) == sstep(c, a, chs[0]),
{
    assert(seq![a] =~= cons(a, Seq::<Stmt>::empty()));
    lemma_run_cons(c, a, Seq::empty(), chs);
}

/// The call as the code runs it, from any state where `px`'s tag is known: the outer footprint's
/// write and the stub's are the same transition.
pub proof fn lemma_nested_write_body_code(c1: Cfg, chb: Seq<Ch>)
    requires chb.len() == 4, get(c1.env, 2) matches SPtr::Tag { own, .. } && own is No,
    ensures ({
        let o = sstep(c1, Stmt::Acc { v: 2, wr: true }, Ch::No);
        &&& o is Ub ==> run(c1, p_bo_code(), chb) == o
        &&& o is Ok ==> run(c1, p_bo_code(), chb) is Ok && run(c1, p_bo_code(), chb)->Ok_0.m == o->Ok_0.m
    }),
{
    lemma_nested_write_seqs();
    let ck = Stmt::Check { v: 2, on: true };
    let b = Stmt::Pass { dst: 3, src: 2 };
    let w = Stmt::Acc { v: 3, wr: true };
    let f3 = Stmt::Forget { dst: 3 };
    let e0 = Seq::<Stmt>::empty();
    assert(p_bo_code() =~= cons(ck, cons(b, cons(w, cons(f3, e0)))));
    lemma_run_cons(c1, ck, cons(b, cons(w, cons(f3, e0))), chb);
    let c2 = set(c1, 3, plain(get(c1.env, 2)));
    lemma_run_cons(c1, b, cons(w, cons(f3, e0)), chb.drop_first());
    assert(get(c2.env, 3) == get(c1.env, 2));
    lemma_run_cons(c2, w, cons(f3, e0), chb.drop_first().drop_first());
    if let SOut::Ok(c3) = sstep(c2, w, chb[2]) {
        lemma_run_cons(c3, f3, e0, chb.drop_first().drop_first().drop_first());
    }
}

pub proof fn lemma_nested_write_inner_inst(c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>)
    requires havoc_ok(p_ki(), c0, false), che.len() == 1, chb.len() == 1,
    ensures proof_inst_ok(p_ki(), p_body_i(), false, c0, che, chb),
{
    lemma_nested_write_seqs();
    let ki = p_ki();
    assert(ki.entry[0] is Raw && ki.cv[0] == 2);
    assert(crate::watched_stub::plain_tag(get(c0.env, 2)));
    let e = Stmt::Pass { dst: 3, src: 2 };
    let w = Stmt::Acc { v: 3, wr: true };
    lemma_run1(c0, e, che);
    let c1 = set(c0, 3, plain(get(c0.env, 2)));
    assert(run(c0, seg_e(ki), che) == SOut::Ok(c1));
    assert(cinv(c0));
    lemma_step_inv(c0, e, che[0]);
    lemma_run1(c1, w, nos(1));
    lemma_run1(c1, w, chb);
    assert(sstep(c1, w, nos(1)[0]) == sstep(c1, w, chb[0]));
    if let SOut::Ok(cs1) = sstep(c1, w, chb[0]) {
        lemma_step_inv(c1, w, chb[0]);
        lemma_step_slots(c1, w, chb[0]);
        if c1.m.w is Some {
            crate::watched_stub::lemma_dom_refl(cs1.m.w->Some_0);
        }
        if c1.m.t is Some {
            crate::watched_stub::lemma_dom_refl(cs1.m.t->Some_0);
        }
    }
}

pub proof fn lemma_nested_write_outer_inst(c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>)
    requires havoc_ok(p_ko(), c0, false), che.len() == 1, chb.len() == 4,
    ensures proof_inst_ok(p_ko(), p_bo_code(), false, c0, che, chb),
{
    lemma_nested_write_seqs();
    let ko = p_ko();
    assert(ko.entry[0] is Raw && ko.cv[0] == 0);
    assert(crate::watched_stub::plain_tag(get(c0.env, 0)));
    let e = Stmt::Pass { dst: 2, src: 0 };
    let a = Stmt::Acc { v: 2, wr: true };
    lemma_run1(c0, e, che);
    let c1 = set(c0, 2, plain(get(c0.env, 0)));
    assert(run(c0, seg_e(ko), che) == SOut::Ok(c1));
    assert(cinv(c0));
    lemma_step_inv(c0, e, che[0]);
    lemma_run1(c1, a, nos(1));
    assert(sstep(c1, a, nos(1)[0]) == sstep(c1, a, Ch::No));
    lemma_nested_write_body_code(c1, chb);
    if let SOut::Ok(cs1) = sstep(c1, a, Ch::No) {
        lemma_step_inv(c1, a, Ch::No);
        lemma_step_slots(c1, a, Ch::No);
        if c1.m.w is Some {
            crate::watched_stub::lemma_dom_refl(cs1.m.w->Some_0);
        }
        if c1.m.t is Some {
            crate::watched_stub::lemma_dom_refl(cs1.m.t->Some_0);
        }
    }
}

/// Both footprint proofs pass at the byte.
pub proof fn lemma_nested_write_proofs()
    ensures proof_ok(p_ki(), p_body_i(), false), proof_ok(p_ko(), p_bo_code(), false),
{
    lemma_nested_write_seqs();
    assert forall|c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>| havoc_ok(p_ki(), c0, false) && che.len()
        == p_ki().cv.len() && chb.len() == p_body_i().len() implies #[trigger] proof_inst_ok(p_ki(),
        p_body_i(), false, c0, che, chb) by {
        lemma_nested_write_inner_inst(c0, che, chb);
    }
    assert forall|c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>| havoc_ok(p_ko(), c0, false) && che.len()
        == p_ko().cv.len() && chb.len() == p_bo_code().len() implies #[trigger] proof_inst_ok(p_ko(),
        p_bo_code(), false, c0, che, chb) by {
        lemma_nested_write_outer_inst(c0, che, chb);
    }
}

/// What the code before the fix checks at the byte, for one choice of the prefix: the prefix
/// passes; the call passes in the harness's own instance (`real_inst`); the pointers it keeps are a
/// state `leave_env` allows (the call writes only `outer`'s and `inner`'s tag locals); the rest
/// passes from the restored state in every instance; the fixed code's post mode fails there.
pub open spec fn nested_write_code_passes(chp: Seq<Ch>) -> bool {
    let c = run(init_cfg(), p_pre(), chp)->Ok_0;
    &&& run(init_cfg(), p_pre(), chp) is Ok
    &&& forall|che: Seq<Ch>, chb: Seq<Ch>, chq: Seq<Ch>| che.len() == 1 && chb.len() == 4 && chq.len()
        == 1 ==> !#[trigger] real_call_fails(p_ko(), p_bo_code(), false, real_inst(p_ko(), c), che, chb,
        chq)
    &&& leave_env(call_body(p_ko(), p_bo_code()), c, c.env, ISet::empty())
    &&& forall|chs3: Seq<Ch>| chs3.len() == 1 ==> #[trigger] run(mk(c.m, c.env), p_q(), chs3) is Ok
    &&& post_run(c.env, p_q())
}

pub proof fn lemma_nested_write_own_call(ch: Ch, che: Seq<Ch>, chb: Seq<Ch>, chq: Seq<Ch>)
    requires che.len() == 1, chb.len() == 4, chq.len() == 1,
    ensures !real_call_fails(p_ko(), p_bo_code(), false, real_inst(p_ko(), p_c(ch)), che, chb, chq),
{
    lemma_nested_write_seqs();
    lemma_nested_write_nodes();
    let ko = p_ko();
    let c = p_c(ch);
    assert(env_ok(c.m, c.env));
    lemma_strip(ko, c.m, c.env);
    assert(is_cv(ko, 0)) by {
        assert(ko.cv[0] == 0);
    }
    let c0 = real_inst(ko, c);
    assert(get(c0.env, 0) == p_root());
    let e = Stmt::Pass { dst: 2, src: 0 };
    let a = Stmt::Acc { v: 2, wr: true };
    lemma_run1(c0, e, che);
    let c1 = set(c0, 2, p_root());
    assert(run(c0, seg_e(ko), che) == SOut::Ok(c1));
    lemma_run1(c1, a, nos(1));
    assert(sstep(c1, a, nos(1)[0]) == sstep(c1, a, Ch::No));
    lemma_nested_write_body_code(c1, chb);
    assert(get(c1.env, 2) == p_root());
    let m1 = if ch is W { p_m(Some(p_dis())) } else { p_m(None) };
    assert(sstep(c1, a, Ch::No) == SOut::Ok(mk(m1, c1.env)));
    let c2 = run(c1, p_bo_code(), chb)->Ok_0;
    assert(c2.m == m1);
    assert(endcheck(c1.m, m1, c2.m));
    lemma_run1(c2, Stmt::Forget { dst: 2 }, chq);
}

pub proof fn lemma_nested_write_code(chp: Seq<Ch>)
    requires chp.len() == 2,
    ensures nested_write_code_passes(chp),
{
    lemma_nested_write_seqs();
    lemma_nested_write_nodes();
    lemma_nested_write_pre(chp);
    let c = p_c(chp[1]);
    assert forall|che: Seq<Ch>, chb: Seq<Ch>, chq: Seq<Ch>| che.len() == 1 && chb.len() == 4
        && chq.len() == 1 implies !#[trigger] real_call_fails(p_ko(), p_bo_code(), false, real_inst(
        p_ko(), c), che, chb, chq) by {
        lemma_nested_write_own_call(chp[1], che, chb, chq);
    }
    let cc = call_body(p_ko(), p_bo_code());
    assert forall|v: nat| writes_in(cc, v) implies #[trigger] get(c.env, v) is Unknown by {
        let n = choose|n: int| 0 <= n < cc.len() && #[trigger] st_writes(cc[n], v);
        assert(cc =~= seq![Stmt::Pass { dst: 2, src: 0 }, Stmt::Check { v: 2, on: true }, Stmt::Pass {
            dst: 3, src: 2 }, Stmt::Acc { v: 3, wr: true }, Stmt::Forget { dst: 3 }, Stmt::Forget {
            dst: 2 }]);
        assert(v == 2 || v == 3);
    }
    assert(leave_env(cc, c, c.env, ISet::empty()));
    let r = Stmt::Acc { v: 1, wr: false };
    assert forall|chs3: Seq<Ch>| chs3.len() == 1 implies #[trigger] run(mk(c.m, c.env), p_q(), chs3)
        is Ok by {
        assert(p_q() =~= seq![r]);
        lemma_run1(mk(c.m, c.env), r, chs3);
    }
    assert(p_q() =~= cons(r, Seq::<Stmt>::empty()));
    lemma_cons(r, Seq::<Stmt>::empty());
}

/// **The code before the fix fails the statement** on the program of `proof_nested_stub_touches.rs`
/// (its `store_through` and `store_one` are `outer` and `inner` here). Both footprint proofs pass
/// at the byte, and the real harness fails as Kani reports (`W` rejects the read through `s`:
/// Miri's undefined behavior at `*s`). The code before the fix restores the harness's state at the
/// return, since no event of the call but the stub's write is at the byte; then nothing fails in
/// any instance it checks: not the prefix, not the call in the harness's own instance, not the rest
/// from the restored state with the pointers it keeps. The fixed code marks the byte touched, and
/// its post mode fails at `*s` as undecided (`theorem_after_call_nested`, whose hypotheses the program
/// meets: `lemma_nested_write_hyps`).
pub proof fn theorem_nested_write_prefix_fails()
    ensures
        proof_ok(p_ki(), p_body_i(), false),
        proof_ok(p_ko(), p_bo_code(), false),
        forall|chs: Seq<Ch>| chs.len() == 8 && chs[1] is W ==> #[trigger] run(init_cfg(), p_pre() + (
            call_body(p_ko(), p_bo_real()) + p_q()), chs) == SOut::Ub(true),
        !touched_prefix(p_ko(), Seq::empty(), p_ki(), Seq::empty()),
        touched(call_body(p_ko(), p_bo_code())),
        forall|chp: Seq<Ch>| chp.len() == 2 ==> #[trigger] nested_write_code_passes(chp),
{
    lemma_nested_write_proofs();
    lemma_nested_write_touched();
    assert forall|chs: Seq<Ch>| chs.len() == 8 && chs[1] is W implies #[trigger] run(init_cfg(), p_pre()
        + (call_body(p_ko(), p_bo_real()) + p_q()), chs) == SOut::Ub(true) by {
        lemma_nested_write_real(chs);
    }
    assert forall|chp: Seq<Ch>| chp.len() == 2 implies #[trigger] nested_write_code_passes(chp) by {
        lemma_nested_write_code(chp);
    }
}

/// The program meets the hypotheses of `theorem_after_call_nested` (no protector variables).
pub proof fn lemma_nested_write_hyps()
    ensures
        call_wf(p_ki(), p_body_i(), ISet::empty()),
        prot_closed(p_body_i()),
        stmts_ok(Seq::empty() + (seg_p(p_ko()) + p_q()), ISet::empty()),
        call_wf(p_ko(), Seq::empty() + (call_stub_g(p_ki()) + Seq::empty()), ISet::empty()),
        stmts_ok(p_q(), ISet::empty()),
        ends_in(call_body(p_ko(), Seq::empty() + (call_stub_g(p_ki()) + Seq::empty())), ISet::empty()),
{
    lemma_nested_write_seqs();
    let bo = Seq::<Stmt>::empty() + (call_stub_g(p_ki()) + Seq::<Stmt>::empty());
    assert(bo == p_bo_code());
    assert forall|n: int, v: nat| 0 <= n < p_body_i().len() && #[trigger] st_writes(p_body_i()[n], v)
        implies exists|j: int| 0 <= j < p_ki().outs.len() && p_ki().outs[j] == v by {}
    assert forall|n: int, v: nat| 0 <= n < bo.len() && #[trigger] st_writes(bo[n], v) implies exists|
        j: int| 0 <= j < p_ko().outs.len() && p_ko().outs[j] == v by {
        assert(v == 3);
        assert(p_ko().outs[0] == 3);
    }
    assert(Seq::<Stmt>::empty() + (seg_p(p_ko()) + p_q()) =~= seq![Stmt::Forget { dst: 2 }, Stmt::Acc {
        v: 1, wr: false }]);
}

/// The fixed code reports a failure of the program: by `theorem_after_call_nested`, in post mode.
pub proof fn lemma_nested_write_fixed(chs: Seq<Ch>)
    requires chs.len() == 8, chs[1] is W,
    ensures
        exists|chs2: Seq<Ch>| chs2.len() == 9 && #[trigger] after_call_reports(p_ko(), Seq::empty() + (
            call_stub_g(p_ki()) + Seq::empty()), false, p_pre(), p_q(), ISet::empty(), chs2),
{
    lemma_nested_write_seqs();
    lemma_nested_write_hyps();
    lemma_nested_write_proofs();
    lemma_nested_write_real(chs);
    let bo = Seq::<Stmt>::empty() + (call_stub_g(p_ki()) + Seq::<Stmt>::empty());
    assert(bo == p_bo_code());
    assert(call_body(p_ko(), Seq::empty() + (call_body(p_ki(), p_body_i()) + Seq::empty()))
        == call_body(p_ko(), p_bo_real()));
    assert(p_call_code().len() == 6);
    theorem_after_call_nested(p_ko(), p_ki(), p_body_i(), false, false, ISet::empty(), ISet::empty(),
        ISet::empty(), ISet::empty(), p_pre(), Seq::empty(), Seq::empty(), p_q(), chs);
}

// =============================================================================================
// Part 7. Arguments whose tags the havoc keeps, raw ones
// =============================================================================================
//
// `watched_fp_havoc_tag` havocs an argument's tag only where it is of the allocation's own tree;
// a tag above `0xE0` (another object's, created from an integer, unknown) is kept, so in every
// instance of the proof the argument is unknown at the byte. A proof that passed then accesses the
// byte through it nowhere (each such access is undecided). For raw arguments that proof is the
// obligation of every placement: an instance with the argument's tag known runs exactly as the
// instance with it unknown.

/// The proof's instances where the raw arguments `u` are unknown.
pub open spec fn havoc_ok_u(k: Call, c: Cfg, fresh: bool, u: ISet<int>) -> bool {
    &&& mon_ok(c.m)
    &&& crate::watched_stub::anc_inv(c.m)
    &&& env_ok(c.m, c.env)
    &&& fresh ==> (c.m.w is None && c.m.t is None)
    &&& forall|i: int| 0 <= i < k.cv.len() ==> (#[trigger] k.entry[i] is Out || (if u.contains(i) {
        get(c.env, k.cv[i]) is Unknown } else { crate::watched_stub::plain_tag(get(c.env, k.cv[i])) }))
}

pub open spec fn proof_ok_u(k: Call, body: Seq<Stmt>, fresh: bool, u: ISet<int>) -> bool {
    forall|c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>| havoc_ok_u(k, c0, fresh, u) && che.len() == k.cv.len()
        && chb.len() == body.len() ==> #[trigger] proof_inst_ok(k, body, fresh, c0, che, chb)
}

/// An instance with the arguments `u` forgotten.
pub open spec fn forget_args(k: Call, env: Map<nat, SPtr>, u: ISet<int>) -> Map<nat, SPtr> {
    Map::new(env.dom(), |v: nat| if exists|i: int| 0 <= i < k.cv.len() && u.contains(i) && k.cv[i] == v {
        SPtr::Unknown } else { env[v] })
}

/// The instance with the tags known (`kn`) and the one with the variables `xs` forgotten (`un`):
/// the same monitor; every pointer of `un` is `kn`'s, or unknown on `xs`; on `xs`, `kn` holds no
/// own reference of a protector variable.
pub open spec fn agree_x(kn: Cfg, un: Cfg, xs: ISet<nat>, pv: ISet<nat>) -> bool {
    &&& kn.m == un.m
    &&& forall|v: nat| #[trigger] get(un.env, v) == get(kn.env, v) || (xs.contains(v) && get(un.env,
        v) is Unknown)
    &&& forall|v: nat| xs.contains(v) && pv.contains(v) ==> !is_own_w(#[trigger] get(kn.env, v))
        && !is_own_t(get(kn.env, v))
}

/// A statement that neither reads nor writes `xs`, or a raw pass into one of them.
pub open spec fn agree_ok(st: Stmt, xs: ISet<nat>) -> bool {
    ||| forall|v: nat| #![trigger crate::watched_stub_rec::reads_v(st, v)] #![trigger
        crate::watched_stub::st_writes(st, v)] xs.contains(v) ==> !crate::watched_stub_rec::reads_v(st,
        v) && !crate::watched_stub::st_writes(st, v)
    ||| (st matches Stmt::Pass { dst, .. } && xs.contains(dst))
}

/// A retag or a keep that reads and writes none of `xs`.
#[verifier::spinoff_prover]
pub proof fn lemma_agree_x_new(kn: Cfg, un: Cfg, xs: ISet<nat>, pv: ISet<nat>, st: Stmt, ch: Ch,
    dst: nat, src: nat)
    requires
        agree_x(kn, un, xs, pv),
        agree_ok(st, xs),
        (st matches Stmt::Retag { dst: d, src: r, .. } && d == dst && r == src) || (st matches
            Stmt::Keep { dst: d, src: r, .. } && d == dst && r == src),
    ensures
        sstep(kn, st, ch) is Ok == sstep(un, st, ch) is Ok,
        !(sstep(kn, st, ch) is Ok) ==> sstep(kn, st, ch) == sstep(un, st, ch),
        sstep(kn, st, ch) is Ok ==> agree_x(sstep(kn, st, ch)->Ok_0, sstep(un, st, ch)->Ok_0, xs, pv),
{
    assert(crate::watched_stub_rec::reads_v(st, src));
    assert(crate::watched_stub::st_writes(st, dst));
    assert(!xs.contains(src) && !xs.contains(dst));
    assert(get(un.env, src) == get(kn.env, src));
    if let SOut::Ok(k2) = sstep(kn, st, ch) {
        let u2 = sstep(un, st, ch)->Ok_0;
        assert(k2.m == u2.m);
        assert(get(k2.env, dst) == get(u2.env, dst));
        assert forall|v: nat| #[trigger] get(u2.env, v) == get(k2.env, v) || (xs.contains(v) && get(
            u2.env, v) is Unknown) by {
            if v != dst {
                assert(get(u2.env, v) == get(un.env, v));
                assert(get(k2.env, v) == get(kn.env, v));
            }
        }
        assert forall|v: nat| xs.contains(v) && pv.contains(v) implies !is_own_w(#[trigger] get(k2.env,
            v)) && !is_own_t(get(k2.env, v)) by {
            assert(get(k2.env, v) == get(kn.env, v));
        }
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
pub proof fn lemma_agree_x_step(kn: Cfg, un: Cfg, xs: ISet<nat>, pv: ISet<nat>, st: Stmt, ch: Ch)
    requires agree_x(kn, un, xs, pv), agree_ok(st, xs),
    ensures
        sstep(kn, st, ch) is Ok == sstep(un, st, ch) is Ok,
        !(sstep(kn, st, ch) is Ok) ==> sstep(kn, st, ch) == sstep(un, st, ch),
        sstep(kn, st, ch) is Ok ==> agree_x(sstep(kn, st, ch)->Ok_0, sstep(un, st, ch)->Ok_0, xs, pv),
{
    let r = |v: nat| crate::watched_stub_rec::reads_v(st, v);
    match st {
        Stmt::Pass { dst, src } => {
            assert(get(un.env, src) == get(kn.env, src) || get(un.env, src) is Unknown);
            let k2 = sstep(kn, st, ch)->Ok_0;
            let u2 = sstep(un, st, ch)->Ok_0;
            if !xs.contains(dst) {
                assert(crate::watched_stub_rec::reads_v(st, src));
                assert(!xs.contains(src));
            }
            assert forall|v: nat| #[trigger] get(u2.env, v) == get(k2.env, v) || (xs.contains(v) && get(
                u2.env, v) is Unknown) by {
                if v != dst {
                    assert(get(u2.env, v) == get(un.env, v));
                    assert(get(k2.env, v) == get(kn.env, v));
                }
            }
            assert forall|v: nat| xs.contains(v) && pv.contains(v) implies !is_own_w(#[trigger] get(
                k2.env, v)) && !is_own_t(get(k2.env, v)) by {
                if v != dst {
                    assert(get(k2.env, v) == get(kn.env, v));
                }
            }
        },
        Stmt::Copy { dst, src } => {
            assert(crate::watched_stub_rec::reads_v(st, src));
            assert(crate::watched_stub::st_writes(st, dst));
            assert(!xs.contains(src) && !xs.contains(dst));
            assert(get(un.env, src) == get(kn.env, src));
            let k2 = sstep(kn, st, ch)->Ok_0;
            let u2 = sstep(un, st, ch)->Ok_0;
            assert forall|v: nat| #[trigger] get(u2.env, v) == get(k2.env, v) || (xs.contains(v) && get(
                u2.env, v) is Unknown) by {
                if v != dst {
                    assert(get(u2.env, v) == get(un.env, v));
                    assert(get(k2.env, v) == get(kn.env, v));
                }
            }
            assert forall|v: nat| xs.contains(v) && pv.contains(v) implies !is_own_w(#[trigger] get(
                k2.env, v)) && !is_own_t(get(k2.env, v)) by {
                assert(get(k2.env, v) == get(kn.env, v));
            }
        },
        Stmt::Acc { v, .. } | Stmt::End { v } | Stmt::Dealloc { v } | Stmt::Check { v, .. } => {
            assert(crate::watched_stub_rec::reads_v(st, v));
            assert(!xs.contains(v));
            assert(get(un.env, v) == get(kn.env, v));
        },
        Stmt::Retag { dst, src, .. } | Stmt::Keep { dst, src, .. } => lemma_agree_x_new(kn, un, xs, pv, st,
            ch, dst, src),
        Stmt::Forget { dst } | Stmt::Root { dst } => {
            assert(crate::watched_stub::st_writes(st, dst));
            assert(!xs.contains(dst));
            let k2 = sstep(kn, st, ch)->Ok_0;
            let u2 = sstep(un, st, ch)->Ok_0;
            assert forall|v: nat| #[trigger] get(u2.env, v) == get(k2.env, v) || (xs.contains(v) && get(
                u2.env, v) is Unknown) by {
                if v != dst {
                    assert(get(u2.env, v) == get(un.env, v));
                    assert(get(k2.env, v) == get(kn.env, v));
                }
            }
            assert forall|v: nat| xs.contains(v) && pv.contains(v) implies !is_own_w(#[trigger] get(
                k2.env, v)) && !is_own_t(get(k2.env, v)) by {
                assert(get(k2.env, v) == get(kn.env, v));
            }
        },
        _ => {},
    }
}

pub proof fn lemma_agree_x_run(kn: Cfg, un: Cfg, xs: ISet<nat>, pv: ISet<nat>, ss: Seq<Stmt>,
    chs: Seq<Ch>)
    requires agree_x(kn, un, xs, pv), forall|i: int| 0 <= i < ss.len() ==> #[trigger] agree_ok(ss[i],
        xs),
    ensures
        run(kn, ss, chs) is Ok == run(un, ss, chs) is Ok,
        !(run(kn, ss, chs) is Ok) ==> run(kn, ss, chs) == run(un, ss, chs),
        run(kn, ss, chs) is Ok ==> agree_x(run(kn, ss, chs)->Ok_0, run(un, ss, chs)->Ok_0, xs, pv),
    decreases ss.len(),
{
    if ss.len() > 0 {
        assert(agree_ok(ss[0], xs));
        lemma_agree_x_step(kn, un, xs, pv, ss[0], chs[0]);
        if let SOut::Ok(k2) = sstep(kn, ss[0], chs[0]) {
            assert forall|i: int| 0 <= i < ss.drop_first().len() implies #[trigger] agree_ok(
                ss.drop_first()[i], xs) by {
                assert(ss.drop_first()[i] == ss[i + 1]);
            }
            lemma_agree_x_run(k2, sstep(un, ss[0], chs[0])->Ok_0, xs, pv, ss.drop_first(),
                chs.drop_first());
        }
    }
}

/// The variables of the forgotten arguments: their caller variables and the callee's.
pub open spec fn u_vars(k: Call, u: ISet<int>) -> ISet<nat> {
    ISet::new(|v: nat| exists|i: int| 0 <= i < k.cv.len() && u.contains(i) && (k.cv[i] == v || k.av[i]
        == v))
}

/// One stage from configurations exactly related with no dead slot: where the run with fewer
/// known tags is not undecided, the other ends the same way, and a slot filled at the start is
/// the same at the end.
pub proof fn lemma_xstage(b: Cfg, s: Cfg, pv: ISet<nat>, ss: Seq<Stmt>, chs: Seq<Ch>)
    requires
        rel(b, s, false, false, pv),
        exact(b, s, false, false),
        stmts_ok(ss, pv),
        chs.len() == ss.len(),
    ensures
        exists|chs2: Seq<Ch>| chs2.len() == ss.len() && #[trigger] xstage_ok(b, s, ss, chs, chs2),
{
    lemma_xrun_fin(b, s, false, false, pv, ss, chs);
    let chs2 = choose|r: Seq<Ch>| #[trigger] xfin(b, s, false, false, pv, ss, chs, r);
    if run(b, ss, chs) is Ok && run(s, ss, chs2) is Ok {
        let (dw2, dt2) = choose|dw2: bool, dt2: bool| #[trigger] rel(run(b, ss, chs)->Ok_0, run(s, ss,
            chs2)->Ok_0, dw2, dt2, pv) && exact(run(b, ss, chs)->Ok_0, run(s, ss, chs2)->Ok_0, dw2, dt2)
            && (dw2 ==> (false || b.m.w is None)) && (dt2 ==> (false || b.m.t is None)) && (false
            ==> dw2) && (false ==> dt2);
    }
    assert(xstage_ok(b, s, ss, chs, chs2));
}

pub open spec fn xstage_ok(b: Cfg, s: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>, chs2: Seq<Ch>) -> bool {
    let bo = run(b, ss, chs);
    let so = run(s, ss, chs2);
    &&& so is Ub ==> bo == so
    &&& so is Ok ==> bo is Ok
    &&& (so is Ok && b.m.w is Some) ==> bo->Ok_0.m.w == so->Ok_0.m.w
    &&& (so is Ok && b.m.t is Some) ==> bo->Ok_0.m.t == so->Ok_0.m.t
}

pub proof fn lemma_forget_args_get(k: Call, env: Map<nat, SPtr>, u: ISet<int>, v: nat)
    ensures get(forget_args(k, env, u), v) == (if exists|i: int| 0 <= i < k.cv.len() && u.contains(i)
        && k.cv[i] == v { SPtr::Unknown } else { get(env, v) }),
{
}

/// One instance with the raw arguments `u` known passes as the instance with them unknown.
#[verifier::spinoff_prover]
pub proof fn lemma_unknown_inst(k: Call, body: Seq<Stmt>, fresh: bool, pv: ISet<nat>, u: ISet<int>,
    b0: Cfg, che: Seq<Ch>, chb: Seq<Ch>)
    requires
        proof_ok_u(k, body, fresh, u),
        forall|i: int| 0 <= i < k.cv.len() && u.contains(i) ==> (#[trigger] k.entry[i]) is Raw,
        forall|i: int, j: int| 0 <= i < k.cv.len() && 0 <= j < k.cv.len() && #[trigger] k.cv[i]
            == #[trigger] k.cv[j] ==> (u.contains(i) == u.contains(j)),
        call_wf(k, body, pv),
        stmts_ok(pbody(body, fresh), pv),
        havoc_ok(k, b0, fresh),
        che.len() == k.cv.len(),
        chb.len() == body.len(),
    ensures proof_inst_ok(k, body, fresh, b0, che, chb),
{
    let s0 = mk(b0.m, forget_args(k, b0.env, u));
    let xs = u_vars(k, u);
    assert forall|v: nat| #[trigger] get(s0.env, v) == (if exists|i: int| 0 <= i < k.cv.len()
        && u.contains(i) && k.cv[i] == v { SPtr::Unknown } else { get(b0.env, v) }) by {
        lemma_forget_args_get(k, b0.env, u, v);
    }
    // The instance with them unknown is one of the proof's.
    assert forall|v: nat| s0.env.dom().contains(v) implies crate::watched_stub::ptr_ok(s0.m,
        #[trigger] s0.env[v]) by {
        assert(get(s0.env, v) == s0.env[v]);
        lemma_get_ok(b0.m, b0.env, v);
    }
    assert forall|i: int| 0 <= i < k.cv.len() implies (#[trigger] k.entry[i] is Out || (if u.contains(
        i) { get(s0.env, k.cv[i]) is Unknown } else { crate::watched_stub::plain_tag(get(s0.env,
        k.cv[i])) })) by {
        if !u.contains(i) && !(k.entry[i] is Out) {
            if exists|j: int| 0 <= j < k.cv.len() && u.contains(j) && k.cv[j] == k.cv[i] {
                let j = choose|j: int| 0 <= j < k.cv.len() && u.contains(j) && k.cv[j] == k.cv[i];
                assert(u.contains(j) == u.contains(i));
            }
            assert(crate::watched_stub::plain_tag(get(b0.env, k.cv[i])));
        }
        if u.contains(i) {
            assert(exists|j: int| 0 <= j < k.cv.len() && u.contains(j) && k.cv[j] == k.cv[i]);
        }
    }
    assert(havoc_ok_u(k, s0, fresh, u));
    // The two instances agree but on the arguments' variables.
    assert forall|v: nat| #[trigger] get(s0.env, v) == get(b0.env, v) || (xs.contains(v) && get(s0.env,
        v) is Unknown) by {
        if exists|i: int| 0 <= i < k.cv.len() && u.contains(i) && k.cv[i] == v {
            let i = choose|i: int| 0 <= i < k.cv.len() && u.contains(i) && k.cv[i] == v;
            assert(xs.contains(v));
        }
    }
    assert forall|v: nat| xs.contains(v) && pv.contains(v) implies !is_own_w(#[trigger] get(b0.env, v))
        && !is_own_t(get(b0.env, v)) by {
        let i = choose|i: int| 0 <= i < k.cv.len() && u.contains(i) && (k.cv[i] == v || k.av[i] == v);
        if k.av[i] == v {
            assert(!pv.contains(k.av[i]));
        } else {
            assert(!(k.entry[i] is Out));
            assert(crate::watched_stub::plain_tag(get(b0.env, k.cv[i])));
        }
    }
    assert(agree_x(b0, s0, xs, pv));
    // The entry: the arguments' passes stay inside them, the rest touches none of them.
    let e = seg_e(k);
    assert forall|j: int| 0 <= j < e.len() implies #[trigger] agree_ok(e[j], xs) by {
        assert(e[j] == crate::watched_stub::entry_stmt(k, j));
        if u.contains(j) {
            assert(k.entry[j] is Raw);
            assert(xs.contains(k.av[j]));
        } else {
            assert forall|v: nat| #![trigger crate::watched_stub_rec::reads_v(e[j], v)] #![trigger
                crate::watched_stub::st_writes(e[j], v)] xs.contains(v) implies
                !crate::watched_stub_rec::reads_v(e[j], v) && !crate::watched_stub::st_writes(e[j], v)
                by {
                let i = choose|i: int| 0 <= i < k.cv.len() && u.contains(i) && (k.cv[i] == v || k.av[i]
                    == v);
                if k.cv[i] == v {
                    if k.cv[j] == v {
                        assert(u.contains(i) == u.contains(j));
                    }
                    assert(k.av[j] != k.cv[i]);
                } else {
                    assert(k.av[i] != k.cv[j]);
                    assert(i != j);
                    if i < j {
                        assert(k.av[i] != k.av[j]);
                    } else {
                        assert(k.av[j] != k.av[i]);
                    }
                }
            }
        }
    }
    lemma_agree_x_run(b0, s0, xs, pv, e, che);
    assert(cinv(b0));
    assert(cinv(s0));
    if let SOut::Ok(b1) = run(b0, e, che) {
        let s1 = run(s0, e, che)->Ok_0;
        lemma_run_inv(b0, e, che);
        lemma_run_inv(s0, e, che);
        assert forall|v: nat| var_rel(#[trigger] get(b1.env, v), get(s1.env, v), false, false,
            pv.contains(v)) by {}
        if b1.m.w is Some {
            crate::watched_stub::lemma_dom_refl(b1.m.w->Some_0);
        }
        if b1.m.t is Some {
            crate::watched_stub::lemma_dom_refl(b1.m.t->Some_0);
        }
        assert(rel(b1, s1, false, false, pv));
        assert(exact(b1, s1, false, false));
        // The footprint's accesses.
        let a = seg_a(k);
        let na = nos(k.fp.len());
        assert(stmts_ok(a, pv)) by {
            assert forall|i: int| 0 <= i < a.len() implies stmt_ok(#[trigger] a[i], pv) by {}
        }
        lemma_xstage(b1, s1, pv, a, na);
        let cha2 = choose|r: Seq<Ch>| r.len() == a.len() && #[trigger] xstage_ok(b1, s1, a, na, r);
        crate::watched_stub::lemma_seg_a_plain(k);
        lemma_run_noretag(s1, a, cha2, na);
        // The body.
        let pb = pbody(body, fresh);
        lemma_xstage(b1, s1, pv, pb, chb);
        let chb2 = choose|r: Seq<Ch>| r.len() == pb.len() && #[trigger] xstage_ok(b1, s1, pb, chb, r);
        assert(pb.len() == body.len());
        assert(proof_inst_ok(k, body, fresh, s0, che, chb2));
    } else {
        assert(proof_inst_ok(k, body, fresh, s0, che, chb));
    }
}

/// **Raw arguments whose tags the havoc keeps.** A proof whose instances have the raw arguments `u`
/// unknown (`watched_fp_havoc_tag` kept their tags above `0xE0`) proves the footprint for every
/// placement (`proof_ok`): an instance with their tags known passes as the one with them unknown.
/// (`u` holds every argument with the same caller variable as one in it.)
pub proof fn theorem_unknown_raw(k: Call, body: Seq<Stmt>, fresh: bool, pv: ISet<nat>, u: ISet<int>)
    requires
        proof_ok_u(k, body, fresh, u),
        forall|i: int| 0 <= i < k.cv.len() && u.contains(i) ==> (#[trigger] k.entry[i]) is Raw,
        forall|i: int, j: int| 0 <= i < k.cv.len() && 0 <= j < k.cv.len() && #[trigger] k.cv[i]
            == #[trigger] k.cv[j] ==> (u.contains(i) == u.contains(j)),
        call_wf(k, body, pv),
        stmts_ok(pbody(body, fresh), pv),
    ensures proof_ok(k, body, fresh),
{
    assert forall|c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>| havoc_ok(k, c0, fresh) && che.len() == k.cv.len()
        && chb.len() == body.len() implies #[trigger] proof_inst_ok(k, body, fresh, c0, che, chb) by {
        lemma_unknown_inst(k, body, fresh, pv, u, c0, che, chb);
    }
}

} // verus!
