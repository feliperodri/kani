// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! The proof's own call checked against the harness's state, a footprint stub inside another
//! footprint proof's call, and the parts of the glue the theorems depend on.

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::{WNode, K, Retag, new_is_cell, kstep};
use crate::watched_stub::{SMon, SPtr, Own, SOut, SOut2, Cfg, Stmt, Ch, get, sstep, run, failed,
    kani_fails, init_cfg, Call, Entry, seg_e, seg_a, seg_f, seg_p, call_body, call_stub, call_wf,
    proof_ok, proof_inst_ok, havoc_ok, pbody, pstmt, endcheck, nos, strip, lemma_strip, eq_up,
    cvs_ok, cv_ok, is_cv, lemma_up_run, lemma_run_append, lemma_kani_witness, mk, cinv, plain, rel,
    srel, adj, stmt_ok, stmts_ok, lemma_sim_step, lemma_step_slots, lemma_run_slots, args_known,
    lemma_call_same, body_unprot, prot_closed, ends_at, lemma_prot_closed, no_retag, st_writes,
    st_mentions, lemma_obligation_body, lemma_run_inv, dom, lemma_dom_trans, mon_ok, sn_ok};

verus! {

// =============================================================================================
// Part 1. The proof's own call, checked against the harness's state
// =============================================================================================

/// The body as the proof checks it runs as the body does, or stops undecided earlier: `pbody`
/// only makes a statement undecided (indirect calls, exposures, deallocations of memory that
/// existed at the call).
pub proof fn lemma_pbody_run(c: Cfg, body: Seq<Stmt>, fresh: bool, chs: Seq<Ch>)
    ensures
        run(c, pbody(body, fresh), chs) == run(c, body, chs) || run(c, pbody(body, fresh), chs)
            is Unsup,
    decreases body.len(),
{
    if body.len() > 0 {
        let pb = pbody(body, fresh);
        assert(pb[0] == pstmt(body[0], fresh));
        assert(pb.drop_first() =~= pbody(body.drop_first(), fresh));
        if pstmt(body[0], fresh) == body[0] {
            if let SOut::Ok(c2) = sstep(c, body[0], chs[0]) {
                lemma_pbody_run(c2, body.drop_first(), fresh, chs.drop_first());
            }
        } else {
            assert(pstmt(body[0], fresh) is Wild);
        }
    } else {
        assert(pbody(body, fresh) =~= body);
    }
}

/// The proof's instance that the harness itself runs (`fp_real_choice`): the harness's slots
/// `W` and `T` with their nodes and relation, and each argument's own tag, without its being a
/// slot's own reference (the havoc's tags are plain; `watched_fp_havoc_tag` keeps a tag the havoc
/// cannot choose, which stays unknown here too).
pub open spec fn real_inst(k: Call, c: Cfg) -> Cfg {
    mk(c.m, strip(k, c.env))
}

/// What the code reports of the proof's top-level call in that instance: the entry retags and
/// the protector ends run in assume mode, which asserts on the real choice (`fp_assume_result`:
/// `W`'s violation, or undecided); the footprint's accesses on the snapshot's copy are asserted
/// there for every slot (`watched_fp_sim_end`); the body has `W`'s checks; the end check.
pub open spec fn real_call_fails(k: Call, body: Seq<Stmt>, fresh: bool, c0: Cfg, che: Seq<Ch>,
    chb: Seq<Ch>, chp: Seq<Ch>) -> bool {
    match run(c0, seg_e(k), che) {
        SOut::Ok(c1) => match run(c1, seg_a(k), nos(k.fp.len())) {
            SOut::Ok(cs1) => match run(c1, pbody(body, fresh), chb) {
                SOut::Ok(c2) => !endcheck(c1.m, cs1.m, c2.m) || kani_fails(run(c2, seg_p(k), chp)),
                o => kani_fails(o),
            },
            _ => true,
        },
        o => kani_fails(o),
    }
}

/// The call's statements use no argument variable's own reference.
pub proof fn lemma_call_cvs(k: Call, body: Seq<Stmt>, pv: ISet<nat>)
    requires call_wf(k, body, pv),
    ensures cvs_ok(k, seg_e(k)), cvs_ok(k, body), cvs_ok(k, seg_p(k)),
{
    crate::watched_stub::lemma_segs_cv(k, body, pv);
}

/// Kani reports a failure of the harness's prefix, or of the proof's top-level call in the
/// harness's own instance.
pub open spec fn harness_reports(k: Call, body: Seq<Stmt>, fresh: bool, pre: Seq<Stmt>,
    chs: Seq<Ch>) -> bool {
    let n = pre.len() as int;
    let ne = k.cv.len() as int;
    let nb = body.len() as int;
    let chp = chs.subrange(0, n);
    let che = chs.subrange(n, n + ne);
    let chb = chs.subrange(n + ne, n + ne + nb);
    let chq = chs.subrange(n + ne + nb, chs.len() as int);
    kani_fails(run(init_cfg(), pre, chp)) || (run(init_cfg(), pre, chp) is Ok && real_call_fails(k,
        body, fresh, real_inst(k, run(init_cfg(), pre, chp)->Ok_0), che, chb, chq))
}

/// **The proof's own call is checked against the harness's state**, so the harness's undefined
/// behavior at the call is reported. A footprint proof's harness: a prefix, the top-level call of
/// the target with its body. If a run of it fails as Kani reports a failure (`W` rejects an event,
/// or one is undecided), in the prefix or in the call, then the prefix fails so, or the proof's
/// instance that is the harness's own (`real_inst`, one of the havoc's choices:
/// `lemma_havoc_complete`, `lemma_htag_complete`) fails a check the code makes in that instance
/// (`real_call_fails`): at the entry retags or the protector ends (asserted there), at the
/// footprint's accesses, in the body, or at the end check.
pub proof fn theorem_harness_call(k: Call, body: Seq<Stmt>, fresh: bool, pv: ISet<nat>,
    pre: Seq<Stmt>, chs: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        chs.len() == pre.len() + call_body(k, body).len(),
        kani_fails(run(init_cfg(), pre + call_body(k, body), chs)),
    ensures harness_reports(k, body, fresh, pre, chs),
{
    let n = pre.len() as int;
    let ne = k.cv.len() as int;
    let nb = body.len() as int;
    let chp = chs.subrange(0, n);
    let che = chs.subrange(n, n + ne);
    let chb = chs.subrange(n + ne, n + ne + nb);
    let chq = chs.subrange(n + ne + nb, chs.len() as int);
    let e = seg_e(k);
    let p = seg_p(k);
    assert(e.len() == ne);
    assert(chs =~= chp + (che + (chb + chq)));
    assert(call_body(k, body) =~= e + (body + p));
    lemma_run_append(init_cfg(), pre, call_body(k, body), chp, che + (chb + chq));
    if let SOut::Ok(c) = run(init_cfg(), pre, chp) {
        crate::watched_stub::lemma_run_inv(init_cfg(), pre, chp);
        crate::watched_stub::lemma_init_fixed();
        lemma_strip(k, c.m, c.env);
        let c0 = real_inst(k, c);
        lemma_call_cvs(k, body, pv);
        lemma_run_append(c, e, body + p, che, chb + chq);
        lemma_up_run(k, c, c0, e, che);
        if let SOut::Ok(c1) = run(c, e, che) {
            let c1_0 = run(c0, e, che)->Ok_0;
            lemma_run_append(c1, body, p, chb, chq);
            lemma_up_run(k, c1, c1_0, body, chb);
            lemma_pbody_run(c1_0, body, fresh, chb);
            if let SOut::Ok(c2) = run(c1, body, chb) {
                let c2_0 = run(c1_0, body, chb)->Ok_0;
                lemma_up_run(k, c2, c2_0, p, chq);
            }
        }
    }
}

/// The same, from any state the harness reaches (`cinv`), not only after a prefix from the initial
/// state: a run of the proof's call that fails as Kani reports makes the code's check of the call
/// in the harness's own instance (`real_inst`) fail. A second top-level call is checked so.
pub proof fn lemma_harness_call_from(k: Call, body: Seq<Stmt>, fresh: bool, pv: ISet<nat>, c: Cfg,
    chs: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        cinv(c),
        chs.len() == call_body(k, body).len(),
        kani_fails(run(c, call_body(k, body), chs)),
    ensures ({
        let ne = k.cv.len() as int;
        let nb = body.len() as int;
        real_call_fails(k, body, fresh, real_inst(k, c), chs.subrange(0, ne), chs.subrange(ne, ne
            + nb), chs.subrange(ne + nb, chs.len() as int))
    }),
{
    let ne = k.cv.len() as int;
    let nb = body.len() as int;
    let che = chs.subrange(0, ne);
    let chb = chs.subrange(ne, ne + nb);
    let chq = chs.subrange(ne + nb, chs.len() as int);
    let e = seg_e(k);
    let p = seg_p(k);
    assert(e.len() == ne);
    assert(chs =~= che + (chb + chq));
    assert(call_body(k, body) =~= e + (body + p));
    lemma_strip(k, c.m, c.env);
    let c0 = real_inst(k, c);
    lemma_call_cvs(k, body, pv);
    lemma_run_append(c, e, body + p, che, chb + chq);
    lemma_up_run(k, c, c0, e, che);
    if let SOut::Ok(c1) = run(c, e, che) {
        let c1_0 = run(c0, e, che)->Ok_0;
        lemma_run_append(c1, body, p, chb, chq);
        lemma_up_run(k, c1, c1_0, body, chb);
        lemma_pbody_run(c1_0, body, fresh, chb);
        if let SOut::Ok(c2) = run(c1, body, chb) {
            let c2_0 = run(c1_0, body, chb)->Ok_0;
            lemma_up_run(k, c2, c2_0, p, chq);
        }
    }
}

/// The same from any failure: a run that fails in the prefix or the call (any slot) has a run
/// that fails there as Kani reports it (`lemma_kani_witness`), so the theorem applies to it.
pub proof fn theorem_harness_call_any(k: Call, body: Seq<Stmt>, fresh: bool, pv: ISet<nat>,
    pre: Seq<Stmt>, chs: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        chs.len() == pre.len() + call_body(k, body).len(),
        failed(run(init_cfg(), pre + call_body(k, body), chs)),
    ensures exists|chs2: Seq<Ch>| chs2.len() == chs.len() && #[trigger] harness_reports(k, body,
        fresh, pre, chs2),
{
    lemma_kani_witness(pre + call_body(k, body), chs);
    let chs2 = choose|chs2: Seq<Ch>| chs2.len() == (pre + call_body(k, body)).len() && kani_fails(
        #[trigger] run(init_cfg(), pre + call_body(k, body), chs2));
    theorem_harness_call(k, body, fresh, pv, pre, chs2);
}


// =============================================================================================
// Part 2. A footprint stub inside the call of a footprint proof's target
// =============================================================================================

/// The stub's gate as statements: each argument into the tracked object (not `Out`) has a tag the
/// checks know (`args_known`, checked: `watched_fp_args_end`'s tag part).
pub open spec fn seg_g(k: Call) -> Seq<Stmt> {
    Seq::new(k.cv.len(), |i: int| Stmt::Check { v: k.cv[i], on: !(k.entry[i] is Out) })
}

/// The stub with its gate.
pub open spec fn call_stub_g(k: Call) -> Seq<Stmt> {
    seg_g(k) + call_stub(k)
}

pub proof fn lemma_seg_g(k: Call, c: Cfg, chs: Seq<Ch>)
    requires k.entry.len() == k.cv.len(),
    ensures
        args_known(k, c) ==> run(c, seg_g(k), chs) == SOut::Ok(c),
        !args_known(k, c) ==> run(c, seg_g(k), chs) is Unsup,
    decreases k.cv.len(),
{
    if k.cv.len() > 0 {
        let k2 = Call { cv: k.cv.drop_first(), entry: k.entry.drop_first(), ..k };
        assert(seg_g(k)[0] == Stmt::Check { v: k.cv[0], on: !(k.entry[0] is Out) });
        assert(seg_g(k).drop_first() =~= seg_g(k2));
        lemma_seg_g(k2, c, chs.drop_first());
        assert(args_known(k, c) == ((k.entry[0] is Out || get(c.env, k.cv[0]) is Tag) && args_known(
            k2, c))) by {
            if args_known(k2, c) && (k.entry[0] is Out || get(c.env, k.cv[0]) is Tag) {
                assert forall|i: int| 0 <= i < k.cv.len() implies (#[trigger] k.entry[i] is Out
                    || get(c.env, k.cv[i]) is Tag) by {
                    if i > 0 {
                        assert(k2.entry[i - 1] == k.entry[i] && k2.cv[i - 1] == k.cv[i]);
                    }
                }
            }
            if args_known(k, c) {
                assert forall|i: int| 0 <= i < k2.cv.len() implies (#[trigger] k2.entry[i] is Out
                    || get(c.env, k2.cv[i]) is Tag) by {
                    assert(k2.entry[i] == k.entry[i + 1] && k2.cv[i] == k.cv[i + 1]);
                }
            }
        }
    } else {
        assert(seg_g(k) =~= Seq::<Stmt>::empty());
    }
}

/// Both runs from related configurations, with the stub's choices adjusted: a failure of the
/// body's is one of the stub's; if both go on, they end related, a slot dead only where it was
/// free at the start.
pub open spec fn sim_fin(b: Cfg, s: Cfg, dw: bool, dt: bool, pv: ISet<nat>, ss: Seq<Stmt>,
    chs: Seq<Ch>, chs2: Seq<Ch>) -> bool {
    &&& chs2.len() == ss.len()
    &&& failed(run(b, ss, chs)) ==> failed(run(s, ss, chs2))
    &&& run(b, ss, chs) is Ok ==> (failed(run(s, ss, chs2)) || exists|dw2: bool, dt2: bool|
        #[trigger] rel(run(b, ss, chs)->Ok_0, run(s, ss, chs2)->Ok_0, dw2, dt2, pv) && (dw2 ==> (dw
        || b.m.w is None)) && (dt2 ==> (dt || b.m.t is None)))
}

pub proof fn lemma_sim_run_fin(b: Cfg, s: Cfg, dw: bool, dt: bool, pv: ISet<nat>, ss: Seq<Stmt>,
    chs: Seq<Ch>)
    requires rel(b, s, dw, dt, pv), stmts_ok(ss, pv), chs.len() == ss.len(),
    ensures exists|chs2: Seq<Ch>| #[trigger] sim_fin(b, s, dw, dt, pv, ss, chs, chs2),
    decreases ss.len(),
{
    if ss.len() == 0 {
        assert(rel(run(b, ss, chs)->Ok_0, run(s, ss, chs)->Ok_0, dw, dt, pv));
        assert(sim_fin(b, s, dw, dt, pv, ss, chs, chs));
    } else {
        let st = ss[0];
        let ch = chs[0];
        let ch2 = adj(b.m, ch);
        assert(stmt_ok(ss[0], pv));
        lemma_sim_step(b, s, dw, dt, pv, st, ch);
        if failed(sstep(s, st, ch2)) {
            let chs2 = seq![ch2] + chs.drop_first();
            assert(chs2[0] == ch2);
            assert(failed(run(s, ss, chs2)));
            assert(sim_fin(b, s, dw, dt, pv, ss, chs, chs2));
        } else {
            let b2 = sstep(b, st, ch)->Ok_0;
            let s2 = sstep(s, st, ch2)->Ok_0;
            lemma_step_slots(b, st, ch);
            let dw2 = crate::watched_stub::dwn(b, s, dw, st, ch);
            let dt2 = crate::watched_stub::dtn(b, s, dt, st, ch);
            assert(stmts_ok(ss.drop_first(), pv)) by {
                assert forall|i: int| 0 <= i < ss.drop_first().len() implies stmt_ok(
                    #[trigger] ss.drop_first()[i], pv) by {
                    assert(ss.drop_first()[i] == ss[i + 1]);
                }
            }
            lemma_sim_run_fin(b2, s2, dw2, dt2, pv, ss.drop_first(), chs.drop_first());
            let rest = choose|r: Seq<Ch>| #[trigger] sim_fin(b2, s2, dw2, dt2, pv, ss.drop_first(),
                chs.drop_first(), r);
            let chs2 = seq![ch2] + rest;
            assert(chs2[0] == ch2);
            assert(chs2.drop_first() == rest);
            assert(run(s, ss, chs2) == run(s2, ss.drop_first(), rest));
            assert(run(b, ss, chs) == run(b2, ss.drop_first(), chs.drop_first()));
            if run(b, ss, chs) is Ok && !failed(run(s, ss, chs2)) {
                let (dw3, dt3) = choose|dw3: bool, dt3: bool| #[trigger] rel(run(b2, ss.drop_first(),
                    chs.drop_first())->Ok_0, run(s2, ss.drop_first(), rest)->Ok_0, dw3, dt3, pv) && (dw3
                    ==> (dw2 || b2.m.w is None)) && (dt3 ==> (dt2 || b2.m.t is None));
                assert(dw3 ==> (dw || b.m.w is None));
                assert(dt3 ==> (dt || b.m.t is None));
            }
            assert(sim_fin(b, s, dw, dt, pv, ss, chs, chs2));
        }
    }
}

/// From a call on, as `theorem_call_cont` with the stub's gate, and the end relation: if both
/// programs go on, they end related, with every slot filled at the call clean.
pub open spec fn cont_fin(k: Call, body: Seq<Stmt>, pv: ISet<nat>, c: Cfg, cont: Seq<Stmt>,
    chs: Seq<Ch>, chs2: Seq<Ch>) -> bool {
    let bo = run(c, call_body(k, body) + cont, chs);
    let so = run(c, call_stub_g(k) + cont, chs2);
    &&& chs2.len() == call_stub_g(k).len() + cont.len()
    &&& failed(bo) ==> failed(so)
    &&& bo is Ok ==> (failed(so) || exists|dw: bool, dt: bool| #[trigger] rel(bo->Ok_0, so->Ok_0, dw,
        dt, pv) && (dw ==> c.m.w is None) && (dt ==> c.m.t is None))
}

pub proof fn theorem_call_cont_fin(k: Call, body: Seq<Stmt>, fresh: bool, pv: ISet<nat>, c: Cfg,
    cont: Seq<Stmt>, chs: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        proof_ok(k, body, fresh),
        body_unprot(body),
        stmts_ok(cont, pv),
        cinv(c),
        fresh ==> (c.m.w is None && c.m.t is None),
        chs.len() == call_body(k, body).len() + cont.len(),
    ensures exists|chs2: Seq<Ch>| #[trigger] cont_fin(k, body, pv, c, cont, chs, chs2),
{
    let g = seg_g(k);
    let ng = k.cv.len();
    let stub = call_stub(k);
    assert(call_stub_g(k) + cont =~= g + (stub + cont));
    if !args_known(k, c) {
        let chs2 = nos(call_stub_g(k).len() + cont.len());
        let chg = chs2.subrange(0, ng as int);
        let chr = chs2.subrange(ng as int, chs2.len() as int);
        assert(chs2 =~= chg + chr);
        lemma_seg_g(k, c, chg);
        lemma_run_append(c, g, stub + cont, chg, chr);
        assert(cont_fin(k, body, pv, c, cont, chs, chs2));
    } else {
        let ne = k.cv.len() as int;
        let nb = body.len() as int;
        let np = seg_p(k).len() as int;
        let che = chs.subrange(0, ne);
        let chb = chs.subrange(ne, ne + nb);
        let chp = chs.subrange(ne + nb, ne + nb + np);
        let chc = chs.subrange(ne + nb + np, chs.len() as int);
        let chz = nos(seg_a(k).len() + seg_f(k).len() + seg_p(k).len());
        assert(call_body(k, body).len() == ne + nb + np);
        assert(chs =~= (che + chb + chp) + chc);
        lemma_run_append(c, call_body(k, body), cont, che + chb + chp, chc);
        lemma_call_same(k, body, fresh, pv, c, che, chb, chp, chz);
        let bo1 = run(c, call_body(k, body), che + chb + chp);
        let so1 = run(c, stub, che + chz);
        assert(stub.len() == (che + chz).len());
        let chg = nos(ng);
        if bo1 is Ok && so1 is Ok {
            let b1 = bo1->Ok_0;
            let s1 = so1->Ok_0;
            let (dw, dt) = choose|dw: bool, dt: bool| #[trigger] rel(b1, s1, dw, dt, pv) && (dw
                ==> c.m.w is None) && (dt ==> c.m.t is None);
            lemma_sim_run_fin(b1, s1, dw, dt, pv, cont, chc);
            let chc2 = choose|r: Seq<Ch>| #[trigger] sim_fin(b1, s1, dw, dt, pv, cont, chc, r);
            let chs2 = chg + ((che + chz) + chc2);
            assert(chs2.subrange(0, ng as int) =~= chg);
            lemma_seg_g(k, c, chg);
            lemma_run_append(c, g, stub + cont, chg, (che + chz) + chc2);
            lemma_run_append(c, stub, cont, che + chz, chc2);
            lemma_run_slots(c, call_body(k, body), che + chb + chp);
            if run(c, call_body(k, body) + cont, chs) is Ok && !failed(run(s1, cont, chc2)) {
                let (dw2, dt2) = choose|dw2: bool, dt2: bool| #[trigger] rel(run(b1, cont, chc)->Ok_0,
                    run(s1, cont, chc2)->Ok_0, dw2, dt2, pv) && (dw2 ==> (dw || b1.m.w is None)) && (
                    dt2 ==> (dt || b1.m.t is None));
                assert(dw2 ==> c.m.w is None);
                assert(dt2 ==> c.m.t is None);
            }
            assert(cont_fin(k, body, pv, c, cont, chs, chs2));
        } else {
            let chs2 = chg + ((che + chz) + chc);
            lemma_seg_g(k, c, chg);
            lemma_run_append(c, g, stub + cont, chg, (che + chz) + chc);
            lemma_run_append(c, stub, cont, che + chz, chc);
            assert(cont_fin(k, body, pv, c, cont, chs, chs2));
        }
    }
}


// ---------------------------------------------------------------------------------------------
// The outer proof's view of the inner call
// ---------------------------------------------------------------------------------------------

pub proof fn lemma_pbody_add(a: Seq<Stmt>, b: Seq<Stmt>, f: bool)
    ensures pbody(a + b, f) == pbody(a, f) + pbody(b, f),
{
    assert(pbody(a + b, f) =~= pbody(a, f) + pbody(b, f)) by {
        assert forall|i: int| 0 <= i < (a + b).len() implies pbody(a + b, f)[i] == (pbody(a, f)
            + pbody(b, f))[i] by {
            if i < a.len() {
                assert((a + b)[i] == a[i]);
            } else {
                assert((a + b)[i] == b[i - a.len()]);
            }
        }
    }
}

/// Statements the proof leaves as they are.
pub open spec fn p_plain(ss: Seq<Stmt>) -> bool {
    forall|i: int| 0 <= i < ss.len() ==> !(#[trigger] ss[i] is Dealloc || ss[i] is Expose
        || ss[i] is Indirect)
}

pub proof fn lemma_pbody_plain(ss: Seq<Stmt>, f: bool)
    requires p_plain(ss),
    ensures pbody(ss, f) == ss,
{
    assert(pbody(ss, f) =~= ss) by {
        assert forall|i: int| 0 <= i < ss.len() implies pbody(ss, f)[i] == ss[i] by {
            assert(!(ss[i] is Dealloc || ss[i] is Expose || ss[i] is Indirect));
        }
    }
}

/// The call's segments have no statement the proof changes.
pub proof fn lemma_segs_plain(k: Call)
    requires crate::watched_stub::no_frees(k),
    ensures p_plain(seg_e(k)), p_plain(seg_a(k)), p_plain(seg_f(k)), p_plain(seg_p(k)),
        p_plain(seg_g(k)),
{
    assert forall|i: int| 0 <= i < seg_e(k).len() implies !(#[trigger] seg_e(k)[i] is Dealloc
        || seg_e(k)[i] is Expose || seg_e(k)[i] is Indirect) by {
        assert(seg_e(k)[i] == crate::watched_stub::entry_stmt(k, i));
    }
    assert forall|i: int| 0 <= i < seg_p(k).len() implies !(#[trigger] seg_p(k)[i] is Dealloc
        || seg_p(k)[i] is Expose || seg_p(k)[i] is Indirect) by {
        let n = k.ends.len() as int;
        if i < n {
            assert(seg_p(k)[i] == Stmt::End { v: k.av[k.ends[i] as int] });
        } else {
            assert(seg_p(k)[i] == Stmt::Forget { dst: k.av[i - n] });
        }
    }
}

pub proof fn lemma_p_plain_add(a: Seq<Stmt>, b: Seq<Stmt>)
    requires p_plain(a), p_plain(b),
    ensures p_plain(a + b),
{
    assert forall|i: int| 0 <= i < (a + b).len() implies !(#[trigger] (a + b)[i] is Dealloc || (a
        + b)[i] is Expose || (a + b)[i] is Indirect) by {
        if i < a.len() {
            assert((a + b)[i] == a[i]);
        } else {
            assert((a + b)[i] == b[i - a.len()]);
        }
    }
}

/// The outer proof's view of the body with the inner call, and with its stub.
pub proof fn lemma_pbody_call(ki: Call, body: Seq<Stmt>, pre: Seq<Stmt>, cont: Seq<Stmt>, f: bool)
    requires crate::watched_stub::no_frees(ki),
    ensures
        pbody(pre + (call_body(ki, body) + cont), f) == pbody(pre, f) + (call_body(ki, pbody(body,
            f)) + pbody(cont, f)),
        pbody(pre + (call_stub_g(ki) + cont), f) == pbody(pre, f) + (call_stub_g(ki) + pbody(cont,
            f)),
{
    lemma_segs_plain(ki);
    lemma_pbody_add(pre, call_body(ki, body) + cont, f);
    lemma_pbody_add(call_body(ki, body), cont, f);
    lemma_pbody_add(seg_e(ki) + body, seg_p(ki), f);
    lemma_pbody_add(seg_e(ki), body, f);
    lemma_pbody_plain(seg_e(ki), f);
    lemma_pbody_plain(seg_p(ki), f);
    lemma_pbody_add(pre, call_stub_g(ki) + cont, f);
    lemma_pbody_add(call_stub_g(ki), cont, f);
    lemma_p_plain_add(seg_e(ki), seg_a(ki));
    lemma_p_plain_add(seg_e(ki) + seg_a(ki), seg_f(ki));
    lemma_p_plain_add(seg_e(ki) + seg_a(ki) + seg_f(ki), seg_p(ki));
    lemma_p_plain_add(seg_g(ki), call_stub(ki));
    lemma_pbody_plain(call_stub_g(ki), f);
}

/// The inner proof's view of the inner body, as the outer proof runs it: the outer's `pbody`
/// changes nothing the inner's does not, when memory the inner body allocates is memory the outer
/// body allocates (`fi ==> fo`).
pub proof fn lemma_pbody_twice(b: Seq<Stmt>, fo: bool, fi: bool)
    requires fi ==> fo,
    ensures pbody(pbody(b, fo), fi) == pbody(b, fi), pbody(b, fo).len() == b.len(),
{
    assert(pbody(pbody(b, fo), fi) =~= pbody(b, fi));
}

pub proof fn lemma_proof_ok_pbody(k: Call, b: Seq<Stmt>, fo: bool, fi: bool)
    requires proof_ok(k, b, fi), fi ==> fo,
    ensures proof_ok(k, pbody(b, fo), fi),
{
    lemma_pbody_twice(b, fo, fi);
    assert forall|c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>| havoc_ok(k, c0, fi) && che.len() == k.cv.len()
        && chb.len() == pbody(b, fo).len() implies #[trigger] proof_inst_ok(k, pbody(b, fo), fi, c0,
        che, chb) by {
        assert(proof_inst_ok(k, b, fi, c0, che, chb));
    }
}

pub proof fn lemma_call_wf_pbody(k: Call, b: Seq<Stmt>, pv: ISet<nat>, f: bool)
    requires call_wf(k, b, pv),
    ensures call_wf(k, pbody(b, f), pv),
{
    let pb = pbody(b, f);
    assert forall|n: int, v: nat| 0 <= n < pb.len() && #[trigger] st_writes(pb[n], v) implies exists|
        j: int| 0 <= j < k.outs.len() && k.outs[j] == v by {
        assert(st_writes(b[n], v));
    }
    assert forall|n: int| 0 <= n < pb.len() implies #[trigger] cv_ok(k, pb[n]) by {
        assert(cv_ok(k, b[n]));
    }
}

pub proof fn lemma_prot_closed_pbody(b: Seq<Stmt>, f: bool)
    requires prot_closed(b),
    ensures prot_closed(pbody(b, f)),
{
    let pb = pbody(b, f);
    assert forall|i: int| 0 <= i < pb.len() && (#[trigger] pb[i] matches Stmt::Retag { g, .. }) && pb[
        i]->Retag_g.is_protected implies exists|j: int| #[trigger] ends_at(pb, i, j) by {
        assert(pb[i] == b[i]);
        let j = choose|j: int| #[trigger] ends_at(b, i, j);
        assert forall|n: int| i < n < j implies !st_writes(#[trigger] pb[n], pb[i]->Retag_dst) by {
            assert(!st_writes(b[n], b[i]->Retag_dst));
        }
        assert(ends_at(pb, i, j));
    }
}

pub proof fn lemma_stmts_ok_pbody(ss: Seq<Stmt>, pv: ISet<nat>, f: bool)
    requires stmts_ok(ss, pv),
    ensures stmts_ok(pbody(ss, f), pv),
{
    assert forall|i: int| 0 <= i < pbody(ss, f).len() implies stmt_ok(#[trigger] pbody(ss, f)[i], pv) by {
        assert(stmt_ok(ss[i], pv));
    }
}

pub proof fn lemma_no_retag_pbody(ss: Seq<Stmt>, f: bool)
    requires no_retag(ss),
    ensures no_retag(pbody(ss, f)),
{
    assert forall|n: int| 0 <= n < pbody(ss, f).len() implies !(#[trigger] pbody(ss, f)[n] is Retag) by {
        assert(!(ss[n] is Retag));
    }
}

/// **A footprint stub inside the call of a footprint proof's target.** The outer function's body:
/// a prefix, a call of the inner function, the rest. If the outer footprint's proof passed with the
/// inner call replaced by its stub (with the stub's gate), the inner footprint's proof passed, and
/// memory the inner body allocates is memory the outer body allocates, then the outer proof's
/// obligation holds for the outer body with the inner body: the outer footprint is proved, and
/// `theorem_stub_sound` applies to its stub.
pub proof fn theorem_nested(ko: Call, ki: Call, body_i: Seq<Stmt>, fi: bool, fo: bool, pv: ISet<nat>,
    pvo: ISet<nat>, pre: Seq<Stmt>, cont: Seq<Stmt>)
    requires
        call_wf(ki, body_i, pv),
        crate::watched_stub::no_frees(ki),
        proof_ok(ki, body_i, fi),
        prot_closed(body_i),
        stmts_ok(cont, pv),
        fi ==> fo,
        fi ==> (no_retag(seg_e(ko)) && no_retag(pre)),
        call_wf(ko, pre + (call_stub_g(ki) + cont), pvo),
        proof_ok(ko, pre + (call_stub_g(ki) + cont), fo),
    ensures proof_ok(ko, pre + (call_body(ki, body_i) + cont), fo),
{
    let bs = pre + (call_stub_g(ki) + cont);
    let bb = pre + (call_body(ki, body_i) + cont);
    let bi = pbody(body_i, fo);
    let pp = pbody(pre, fo);
    let cc = pbody(cont, fo);
    lemma_pbody_call(ki, body_i, pre, cont, fo);
    lemma_call_wf_pbody(ki, body_i, pv, fo);
    lemma_proof_ok_pbody(ki, body_i, fo, fi);
    lemma_prot_closed_pbody(body_i, fo);
    lemma_prot_closed(bi);
    lemma_stmts_ok_pbody(cont, pv, fo);
    assert(bb.len() == bs.len() + body_i.len() + seg_e(ki).len() + seg_p(ki).len() - seg_g(ki).len()
        - call_stub(ki).len()) by {
        lemma_pbody_twice(body_i, fo, fo);
    }
    assert forall|c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>| havoc_ok(ko, c0, fo) && che.len() == ko.cv.len()
        && chb.len() == bb.len() implies #[trigger] proof_inst_ok(ko, bb, fo, c0, che, chb) by {
        lemma_nested_inst(ko, ki, body_i, fi, fo, pv, pvo, pre, cont, c0, che, chb);
    }
}

/// One instance of the outer proof.
#[verifier::spinoff_prover]
pub proof fn lemma_nested_inst(ko: Call, ki: Call, body_i: Seq<Stmt>, fi: bool, fo: bool,
    pv: ISet<nat>, pvo: ISet<nat>, pre: Seq<Stmt>, cont: Seq<Stmt>, c0: Cfg, che: Seq<Ch>,
    chb: Seq<Ch>)
    requires
        call_wf(ki, pbody(body_i, fo), pv),
        proof_ok(ki, pbody(body_i, fo), fi),
        body_unprot(pbody(body_i, fo)),
        stmts_ok(pbody(cont, fo), pv),
        fi ==> fo,
        fi ==> (no_retag(seg_e(ko)) && no_retag(pre)),
        call_wf(ko, pre + (call_stub_g(ki) + cont), pvo),
        proof_ok(ko, pre + (call_stub_g(ki) + cont), fo),
        pbody(pre + (call_body(ki, body_i) + cont), fo) == pbody(pre, fo) + (call_body(ki, pbody(
            body_i, fo)) + pbody(cont, fo)),
        pbody(pre + (call_stub_g(ki) + cont), fo) == pbody(pre, fo) + (call_stub_g(ki) + pbody(cont,
            fo)),
        havoc_ok(ko, c0, fo),
        che.len() == ko.cv.len(),
        chb.len() == (pre + (call_body(ki, body_i) + cont)).len(),
    ensures proof_inst_ok(ko, pre + (call_body(ki, body_i) + cont), fo, c0, che, chb),
{
    let bs = pre + (call_stub_g(ki) + cont);
    let bb = pre + (call_body(ki, body_i) + cont);
    let bi = pbody(body_i, fo);
    let pp = pbody(pre, fo);
    let cc = pbody(cont, fo);
    let na = nos(ko.fp.len());
    let nbs = bs.len();
    // Every instance of the outer proof with the stub passed.
    assert(proof_inst_ok(ko, bs, fo, c0, che, nos(nbs)));
    if let SOut::Ok(c1) = run(c0, seg_e(ko), che) {
        if let SOut::Ok(cs1) = run(c1, seg_a(ko), na) {
            let n = pp.len() as int;
            assert(pp.len() == pre.len());
            let chp = chb.subrange(0, n);
            let chr = chb.subrange(n, chb.len() as int);
            assert(chb =~= chp + chr);
            assert(pbody(bb, fo).len() == bb.len());
            lemma_run_append(c1, pp, call_body(ki, bi) + cc, chp, chr);
            assert(cinv(c0));
            lemma_run_inv(c0, seg_e(ko), che);
            // The prefix fails: so does the stub's outer run with the same prefix.
            if !(run(c1, pp, chp) is Ok) {
                let chs = chp + nos((call_stub_g(ki) + cc).len());
                lemma_run_append(c1, pp, call_stub_g(ki) + cc, chp, nos((call_stub_g(ki) + cc).len()));
                assert(chs.len() == nbs);
                lemma_obligation_body(ko, bs, fo, pvo, c0, che, chs);
                assert(proof_inst_ok(ko, bs, fo, c0, che, chs));
                lemma_pbody_run(c1, bs, fo, chs);
                assert(false);
            } else {
                let c = run(c1, pp, chp)->Ok_0;
                lemma_run_inv(c1, pp, chp);
                if fi {
                    lemma_no_retag_pbody(pre, fo);
                    crate::watched_stub::lemma_run_noretag(c0, seg_e(ko), che, che);
                    crate::watched_stub::lemma_run_noretag(c1, pp, chp, chp);
                }
                assert(chr.len() == call_body(ki, bi).len() + cc.len());
                theorem_call_cont_fin(ki, bi, fi, pv, c, cc, chr);
                let chr2 = choose|r: Seq<Ch>| #[trigger] cont_fin(ki, bi, pv, c, cc, chr, r);
                let chs = chp + chr2;
                lemma_run_append(c1, pp, call_stub_g(ki) + cc, chp, chr2);
                assert(chs.len() == nbs);
                lemma_obligation_body(ko, bs, fo, pvo, c0, che, chs);
                assert(proof_inst_ok(ko, bs, fo, c0, che, chs));
                lemma_pbody_run(c1, bs, fo, chs);
                // The stub's outer run goes on and passes the end check.
                let sfin = run(c1, pbody(bs, fo), chs);
                assert(sfin is Ok && endcheck(c1.m, cs1.m, sfin->Ok_0.m));
                assert(run(c, call_stub_g(ki) + cc, chr2) is Ok);
                let bo = run(c, call_body(ki, bi) + cc, chr);
                let so = run(c, call_stub_g(ki) + cc, chr2);
                assert(cont_fin(ki, bi, pv, c, cc, chr, chr2));
                assert(!failed(so));
                assert(bo is Ok);
                let c2 = bo->Ok_0;
                let s2 = so->Ok_0;
                assert(exists|dw: bool, dt: bool| #[trigger] rel(bo->Ok_0, so->Ok_0, dw, dt, pv) && (dw
                    ==> c.m.w is None) && (dt ==> c.m.t is None));
                let (dw, dt) = choose|dw: bool, dt: bool| #[trigger] rel(c2, s2, dw, dt, pv) && (dw
                    ==> c.m.w is None) && (dt ==> c.m.t is None);
                assert(cinv(c2) && cinv(s2));
                lemma_run_slots(c1, pp, chp);
                lemma_run_slots(c, call_body(ki, bi) + cc, chr);
                lemma_run_slots(c1, seg_a(ko), na);
                lemma_run_inv(c1, seg_a(ko), na);
                if c1.m.w is Some {
                    assert(!dw);
                    assert(dom(s2.m.w->Some_0, c2.m.w->Some_0));
                    lemma_dom_trans(cs1.m.w->Some_0, s2.m.w->Some_0, c2.m.w->Some_0);
                }
                if c1.m.t is Some {
                    assert(!dt);
                    assert(dom(s2.m.t->Some_0, c2.m.t->Some_0));
                    lemma_dom_trans(cs1.m.t->Some_0, s2.m.t->Some_0, c2.m.t->Some_0);
                }
                assert(endcheck(c1.m, cs1.m, c2.m));
            }
        } else {
            assert(proof_inst_ok(ko, bs, fo, c0, che, nos(nbs)));
        }
    }
}

} // verus!
