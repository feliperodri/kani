// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Keeps with recursion. Inside the proof of a function that calls itself, the inner call is its
//! stub with its gate and its keeps (`call_stub_gk`). The recursion theorem replaces an inner stub
//! by the inner body inside an instance of the outer proof: the outer instance with the body
//! passes where the one with the stub does. With keeps, the stub's state after the call is related
//! to the body's (`krel`: directly, or through the view of the body's state without a `T` the
//! body filled), so that the outer end check and the outer keeps' checks carry over.

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_stub::*;
use crate::watched_stub::{rel, lemma_sim_run};
use crate::watched_stub_keep::*;
use crate::watched_stub_rec::{dt_rel, dt_fin, dout, lemma_dt_run, drop_t_p};
use crate::watched_stub_own_call::{seg_g, call_stub_g, sim_fin, lemma_sim_run_fin, lemma_seg_g,
    p_plain,
    lemma_pbody_add, lemma_pbody_plain, lemma_segs_plain, lemma_p_plain_add, lemma_pbody_twice,
    lemma_call_wf_pbody, lemma_prot_closed_pbody, lemma_stmts_ok_pbody, lemma_pbody_run,
    lemma_no_retag_pbody};
use crate::watched_stub_loop_end::kept_known;

verus! {

/// The stub with its gate and its keeps.
pub open spec fn call_stub_gk(k: Call, ks: Seq<KItem>) -> Seq<Stmt> {
    seg_g(k) + call_stub_k(k, ks)
}

/// The end relation of a run with the body and one with the stub after a call with keeps: related,
/// or, where the body filled `T` (free at the call), related through the view of the body's state
/// without `T`. A slot is dead only where it was free at the call `c`.
pub open spec fn krel(b: Cfg, s: Cfg, pv: ISet<nat>, c: Cfg) -> bool {
    ||| exists|dw: bool, dt: bool| #[trigger] rel(b, s, dw, dt, pv) && (dw ==> c.m.w is None) && (dt
        ==> c.m.t is None)
    ||| c.m.t is None && exists|v: Cfg, dw1: bool, dw2: bool, dt2: bool|
        #![trigger dt_rel(b, v, dw1, pv), rel(v, s, dw2, dt2, pv)]
        dt_rel(b, v, dw1, pv) && rel(v, s, dw2, dt2, pv) && (dw1 ==> c.m.w is None) && (dw2
            ==> c.m.w is None)
}

/// From a call with keeps on: a failure Kani reports of the run with the body is a failure of the
/// run with the stub; where both go on, they end in `krel`.
pub open spec fn cont_fin_k(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, pv: ISet<nat>, c: Cfg,
    cont: Seq<Stmt>, chs: Seq<Ch>, chs2: Seq<Ch>) -> bool {
    let bo = run(c, call_body_k(k, body, ks) + cont, chs);
    let so = run(c, call_stub_gk(k, ks) + cont, chs2);
    &&& chs2.len() == call_stub_gk(k, ks).len() + cont.len()
    &&& kani_fails(bo) ==> failed(so)
    &&& bo is Ok ==> (failed(so) || krel(bo->Ok_0, so->Ok_0, pv, c))
}

/// The tail after the keeps' return, where the body did not fill `T`: from related states, the
/// protector ends and the rest.
pub proof fn lemma_tail_fin_rel(k: Call, body: Seq<Stmt>, pv: ISet<nat>, b: Cfg, s: Cfg, dw: bool,
    c: Cfg, cont: Seq<Stmt>, chs: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        rel(b, s, dw, false, pv.union(avs(k))),
        dw ==> c.m.w is None,
        stmts_ok(cont, pv),
        chs.len() == seg_p(k).len() + cont.len(),
        c.m.w is Some ==> b.m.w is Some,
        c.m.t is Some ==> b.m.t is Some,
    ensures
        exists|chs2: Seq<Ch>|
            chs2.len() == seg_p(k).len() + cont.len() && (failed(run(b, seg_p(k) + cont, chs))
                ==> failed(#[trigger] run(s, seg_p(k) + cont, chs2))) && (run(b, seg_p(k) + cont,
                chs) is Ok ==> (failed(run(s, seg_p(k) + cont, chs2)) || krel(
                run(b, seg_p(k) + cont, chs)->Ok_0,
                run(s, seg_p(k) + cont, chs2)->Ok_0,
                pv,
                c,
            ))),
{
    let p = seg_p(k);
    let pvf = pv.union(avs(k));
    let chp = chs.subrange(0, p.len() as int);
    let chc = chs.subrange(p.len() as int, chs.len() as int);
    assert(chs =~= chp + chc);
    lemma_run_append(b, p, cont, chp, chc);
    lemma_seg_p_ok(k, body, pv);
    lemma_sim_run_fin(b, s, dw, false, pvf, p, chp);
    let chp2 = choose|r: Seq<Ch>| #[trigger] sim_fin(b, s, dw, false, pvf, p, chp, r);
    let nc = nos(cont.len());
    if run(b, p, chp) is Ok && run(s, p, chp2) is Ok {
        let b2 = run(b, p, chp)->Ok_0;
        let s2 = run(s, p, chp2)->Ok_0;
        let (dw2, dt2) = choose|dw2: bool, dt2: bool| #[trigger] rel(b2, s2, dw2, dt2, pvf) && (dw2
            ==> (dw || b.m.w is None)) && (dt2 ==> (false || b.m.t is None));
        assert(pv.subset_of(pvf));
        lemma_rel_sub(b2, s2, dw2, dt2, pvf, pv);
        lemma_sim_run_fin(b2, s2, dw2, dt2, pv, cont, chc);
        let chc2 = choose|r: Seq<Ch>| #[trigger] sim_fin(b2, s2, dw2, dt2, pv, cont, chc, r);
        lemma_run_append(s, p, cont, chp2, chc2);
        let chs2 = chp2 + chc2;
        if run(b, p + cont, chs) is Ok && !failed(run(s, p + cont, chs2)) {
            let (dw3, dt3) = choose|dw3: bool, dt3: bool| #[trigger] rel(run(b2, cont, chc)->Ok_0,
                run(
                s2, cont, chc2)->Ok_0, dw3, dt3,
                    pv) && (dw3 ==> (dw2 || b2.m.w is None)) && (dt3 ==> (
                dt2 || b2.m.t is None));
            lemma_run_slots(b, p, chp);
            assert(dw3 ==> c.m.w is None);
            assert(dt3 ==> c.m.t is None);
            assert(krel(run(b, p + cont, chs)->Ok_0, run(s, p + cont, chs2)->Ok_0, pv, c));
        }
        assert(chs2.len() == p.len() + cont.len());
    } else {
        lemma_run_append(s, p, cont, chp2, nc);
        let chs2 = chp2 + nc;
        assert(chs2.len() == p.len() + cont.len());
        if failed(run(b, p, chp)) {
            assert(failed(run(s, p, chp2)));
        }
        assert(failed(run(s, p + cont, chs2)) || !(run(b, p, chp) is Ok));
        assert(chs2.len() == seg_p(k).len() + cont.len() && (failed(run(b, seg_p(k) + cont, chs))
            ==> failed(run(s, seg_p(k) + cont, chs2))) && (run(b, seg_p(k) + cont, chs) is Ok ==> (
            failed(run(s, seg_p(k) + cont, chs2)) || krel(run(b, seg_p(k) + cont, chs)->Ok_0, run(s,
            seg_p(k) + cont, chs2)->Ok_0, pv, c))));
    }
}


/// The tail after the keeps' return, where the body filled `T`: the body's state, its view
/// without `T`, and the stub's state, through the protector ends and the rest.
pub proof fn lemma_tail_fin_dt(k: Call, body: Seq<Stmt>, pv: ISet<nat>, b: Cfg, v: Cfg, s: Cfg,
    dw2: bool, c: Cfg, cont: Seq<Stmt>, chs: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        dt_rel(b, v, false, pv.union(avs(k))),
        rel(v, s, dw2, false, pv.union(avs(k))),
        dw2 ==> c.m.w is None,
        c.m.t is None,
        stmts_ok(cont, pv),
        chs.len() == seg_p(k).len() + cont.len(),
        c.m.w is Some ==> b.m.w is Some,
    ensures
        exists|chs2: Seq<Ch>|
            chs2.len() == seg_p(k).len() + cont.len() && (kani_fails(run(b, seg_p(k) + cont, chs))
                ==> failed(#[trigger] run(s, seg_p(k) + cont, chs2))) && (run(b, seg_p(k) + cont,
                chs) is Ok ==> (failed(run(s, seg_p(k) + cont, chs2)) || krel(
                run(b, seg_p(k) + cont, chs)->Ok_0,
                run(s, seg_p(k) + cont, chs2)->Ok_0,
                pv,
                c,
            ))),
{
    let p = seg_p(k);
    let pvf = pv.union(avs(k));
    let chp = chs.subrange(0, p.len() as int);
    let chc = chs.subrange(p.len() as int, chs.len() as int);
    assert(chs =~= chp + chc);
    lemma_run_append(b, p, cont, chp, chc);
    lemma_seg_p_ok(k, body, pv);
    lemma_dt_run(b, v, false, pvf, p, chp);
    let chpv = choose|r: Seq<Ch>| #[trigger] dt_fin(b, v, false, pvf, p, chp, r);
    lemma_sim_run_fin(v, s, dw2, false, pvf, p, chpv);
    let chps = choose|r: Seq<Ch>| #[trigger] sim_fin(v, s, dw2, false, pvf, p, chpv, r);
    let nc = nos(cont.len());
    assert(v.m.w == b.m.w);
    if run(b, p, chp) is Ok && run(v, p, chpv) is Ok && run(s, p, chps) is Ok {
        let b3 = run(b, p, chp)->Ok_0;
        let v3 = run(v, p, chpv)->Ok_0;
        let s3 = run(s, p, chps)->Ok_0;
        let dw3 = choose|dw3: bool| #[trigger] dt_rel(b3, v3, dw3, pvf) && (dw3 ==> (false
            || b.m.w is None));
        let (dw4, dt4) = choose|dw4: bool, dt4: bool| #[trigger] rel(v3, s3, dw4, dt4, pvf) && (dw4
            ==> (dw2 || v.m.w is None)) && (dt4 ==> (false || v.m.t is None));
        assert(pv.subset_of(pvf));
        lemma_dt_rel_sub(b3, v3, dw3, pvf, pv);
        lemma_rel_sub(v3, s3, dw4, dt4, pvf, pv);
        lemma_dt_run(b3, v3, dw3, pv, cont, chc);
        let chcv = choose|r: Seq<Ch>| #[trigger] dt_fin(b3, v3, dw3, pv, cont, chc, r);
        lemma_sim_run_fin(v3, s3, dw4, dt4, pv, cont, chcv);
        let chcs = choose|r: Seq<Ch>| #[trigger] sim_fin(v3, s3, dw4, dt4, pv, cont, chcv, r);
        lemma_run_append(s, p, cont, chps, chcs);
        let chs2 = chps + chcs;
        lemma_run_slots(b, p, chp);
        lemma_run_slots(v, p, chpv);
        if run(b, p + cont, chs) is Ok && !failed(run(s, p + cont, chs2)) {
            assert(run(b3, cont, chc) is Ok);
            if run(v3, cont, chcv) is Ok {
                let dw5 = choose|dw5: bool| #[trigger] dt_rel(run(b3, cont, chc)->Ok_0, run(v3,
                    cont,
                    chcv)->Ok_0, dw5, pv) && (dw5 ==> (dw3 || b3.m.w is None));
                let (dw6, dt6) = choose|dw6: bool, dt6: bool| #[trigger] rel(run(v3, cont,
                    chcv)->Ok_0,
                    run(s3, cont, chcs)->Ok_0, dw6, dt6,
                        pv) && (dw6 ==> (dw4 || v3.m.w is None)) && (
                    dt6 ==> (dt4 || v3.m.t is None));
                assert(dw5 ==> c.m.w is None);
                assert(dw6 ==> c.m.w is None);
                assert(dt_rel(run(b, p + cont, chs)->Ok_0, run(v3, cont, chcv)->Ok_0, dw5, pv)
                    && rel(run(v3, cont, chcv)->Ok_0, run(s, p + cont, chs2)->Ok_0, dw6, dt6, pv));
                assert(krel(run(b, p + cont, chs)->Ok_0, run(s, p + cont, chs2)->Ok_0, pv, c));
            } else {
                assert(failed(run(v3, cont, chcv)));
                assert(failed(run(s3, cont, chcs)));
            }
        }
        if kani_fails(run(b, p + cont, chs)) {
            assert(kani_fails(run(b3, cont, chc)));
            assert(failed(run(v3, cont, chcv)));
            assert(failed(run(s3, cont, chcs)));
        }
        assert(chs2.len() == seg_p(k).len() + cont.len() && (kani_fails(run(b, seg_p(k) + cont,
            chs))
            ==> failed(run(s, seg_p(k) + cont, chs2))) && (run(b, seg_p(k) + cont, chs) is Ok ==> (
            failed(run(s, seg_p(k) + cont, chs2)) || krel(run(b, seg_p(k) + cont, chs)->Ok_0, run(s,
            seg_p(k) + cont, chs2)->Ok_0, pv, c))));
    } else {
        lemma_run_append(s, p, cont, chps, nc);
        let chs2 = chps + nc;
        if run(b, p, chp) is Ok {
            if !(run(v, p, chpv) is Ok) {
                assert(failed(run(v, p, chpv)));
                assert(failed(run(s, p, chps)));
            }
        } else if kani_fails(run(b, p, chp)) {
            assert(failed(run(v, p, chpv)));
            assert(failed(run(s, p, chps)));
        }
        assert(chs2.len() == seg_p(k).len() + cont.len() && (kani_fails(run(b, seg_p(k) + cont,
            chs))
            ==> failed(run(s, seg_p(k) + cont, chs2))) && (run(b, seg_p(k) + cont, chs) is Ok ==> (
            failed(run(s, seg_p(k) + cont, chs2)) || krel(run(b, seg_p(k) + cont, chs)->Ok_0, run(s,
            seg_p(k) + cont, chs2)->Ok_0, pv, c))));
    }
}


/// **From a call with keeps on, with the end relation.** As `theorem_call_cont_k`, with the stub's
/// gate: a failure Kani reports of the run with the body is a failure of the run with the stub, and
/// where both go on they end in `krel`.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn theorem_call_cont_k_fin(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, fresh: bool,
    pv: ISet<nat>, c: Cfg, cont: Seq<Stmt>, chs: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        keeps_wf(k, ks),
        proof_ok_k(k, body, ks, fresh),
        body_unprot(body),
        stmts_ok(cont, pv),
        cinv(c),
        fresh ==> (c.m.w is None && c.m.t is None),
        chs.len() == call_body_k(k, body, ks).len() + cont.len(),
    ensures
        exists|chs2: Seq<Ch>| #[trigger] cont_fin_k(k, body, ks, pv, c, cont, chs, chs2),
{
    let g = seg_g(k);
    let ng = k.cv.len();
    let e = seg_e(k);
    let a = seg_a(k);
    let f = seg_f(k);
    let p = seg_p(k);
    let kk = seg_k(k, ks);
    let r = seg_r(ks);
    let n = ks.len();
    let ne = k.cv.len();
    let nb = body.len();
    let na = nos(k.fp.len());
    let nf = nos(k.outs.len());
    let nr = nos(n);
    let pvf = pv.union(avs(k));
    let stub = call_stub_k(k, ks);
    let tail_a = f + (kk + (r + (p + cont)));
    assert(call_stub_gk(k, ks) + cont =~= g + (stub + cont));
    assert(stub + cont =~= e + (a + tail_a));
    let che = chs.subrange(0, ne as int);
    let chb = chs.subrange(ne as int, (ne + nb) as int);
    let chq = chs.subrange((ne + nb) as int, chs.len() as int);
    assert(chs =~= che + (chb + chq));
    assert(call_body_k(k, body, ks) + cont =~= e + (body + (r + (p + cont))));
    lemma_run_append(c, e, body + (r + (p + cont)), che, chb + chq);
    let chg = nos(ng);
    lemma_seg_g(k, c, chg);
    if !args_known(k, c) {
        let z = nos((stub + cont).len());
        let chs2 = chg + z;
        lemma_run_append(c, g, stub + cont, chg, z);
        assert(cont_fin_k(k, body, ks, pv, c, cont, chs, chs2));
    } else if !(run(c, e, che) is Ok) {
        let z = nos((a + tail_a).len());
        let chs2 = chg + (che + z);
        lemma_run_append(c, g, stub + cont, chg, che + z);
        lemma_run_append(c, e, a + tail_a, che, z);
        assert(cont_fin_k(k, body, ks, pv, c, cont, chs, chs2));
    } else {
        let c1 = run(c, e, che)->Ok_0;
        lemma_run_inv(c, e, che);
        lemma_run_slots(c, e, che);
        if !(run(c1, a, na) is Ok) {
            let z = nos(tail_a.len());
            let chs2 = chg + (che + (na + z));
            lemma_run_append(c, g, stub + cont, chg, che + (na + z));
            lemma_run_append(c, e, a + tail_a, che, na + z);
            lemma_run_append(c1, a, tail_a, na, z);
            assert(cont_fin_k(k, body, ks, pv, c, cont, chs, chs2));
        } else {
            let cs1 = run(c1, a, na)->Ok_0;
            lemma_call_body_k(k, body, ks, fresh, pv, c, che, chb);
            let c2 = run(c1, body, chb)->Ok_0;
            lemma_run_append(c1, body, r + (p + cont), chb, chq);
            lemma_run_inv(c1, a, na);
            lemma_run_inv(c1, body, chb);
            lemma_seg_a_plain(k);
            lemma_run_noretag(c1, a, na, na);
            lemma_seg_f(k, cs1, nf);
            let sf = run(cs1, f, nf)->Ok_0;
            lemma_run_inv(cs1, f, nf);
            lemma_pre_p(k, body, pv, c1, cs1, c2, sf, chb);
            assert forall|v: nat| !is_out(k, v) implies get(cs1.env, v) == get(c1.env, v) && get(
                c2.env,
                v,
            ) == get(c1.env, v) by {
                assert(!writes_in(body, v)) by {
                    if writes_in(body, v) {
                        let m = choose|m: int| 0 <= m < body.len() && #[trigger] st_writes(body[m],
                            v);
                        assert(exists|j: int| 0 <= j < k.outs.len() && k.outs[j] == v);
                    }
                }
                lemma_run_frame(c1, body, chb, v);
                assert(!writes_in(a, v));
                lemma_run_frame(c1, a, na, v);
            }
            assert(sf_frame(k, c2, sf));
            assert forall|i: int| 0 <= i < k.av.len() implies get(c2.env,
                #[trigger] k.av[i]) == get(
                c1.env,
                k.av[i],
            ) by {
                lemma_av_not_out(k, body, pv, i);
            }
            if c1.m.w is None && c1.m.t is Some {
                lemma_inv_wt_run(c1, body, chb);
            }
            assert(kapp_ok(k, body, ks, pv, c1, c2, sf));
            lemma_keep_apply(k, body, ks, pv, c1, c2, sf);
            let jw = kw_index(ks, c1, c2);
            let chk = chk_of(n, jw);
            let sk = run(sf, kk, chk)->Ok_0;
            let skr = run(sk, r, nr)->Ok_0;
            let br = run(c2, r, nr)->Ok_0;
            let dw2 = c1.m.w is None && c2.m.w is Some && !keep_fills(sf, k, ks, jw);
            let chq_r = chq.subrange(0, n as int);
            let chq_t = chq.subrange(n as int, chq.len() as int);
            assert(chq =~= chq_r + chq_t);
            lemma_run_append(c2, r, p + cont, chq_r, chq_t);
            lemma_no_retag_r(ks);
            lemma_run_noretag(c2, r, chq_r, nr);
            lemma_run_slots(c1, body, chb);
            assert(br.m == c2.m);
            assert(dw2 ==> c.m.w is None);
            if c1.m.t is None && c2.m.t is Some {
                lemma_dt_start(br, pvf);
                assert(bview(c1, c2, br) == drop_t_c(br));
                lemma_tail_fin_dt(k, body, pv, br, drop_t_c(br), skr, dw2, c, cont, chq_t);
                let cht = choose|chs2: Seq<Ch>|
                    chs2.len() == seg_p(k).len() + cont.len() && (kani_fails(run(br,
                        seg_p(k) + cont,
                        chq_t)) ==> failed(#[trigger] run(skr, seg_p(k) + cont, chs2))) && (run(br,
                        seg_p(k) + cont, chq_t) is Ok ==> (failed(run(skr, seg_p(k) + cont, chs2))
                        || krel(run(br, seg_p(k) + cont, chq_t)->Ok_0, run(skr, seg_p(k) + cont,
                        chs2)->Ok_0, pv, c)));
                let chs2 = chg + (che + (na + (nf + (chk + (nr + cht)))));
                lemma_run_append(c, g, stub + cont, chg, che + (na + (nf + (chk + (nr + cht)))));
                lemma_run_append(c, e, a + tail_a, che, na + (nf + (chk + (nr + cht))));
                lemma_run_append(c1, a, tail_a, na, nf + (chk + (nr + cht)));
                lemma_run_append(cs1, f, kk + (r + (p + cont)), nf, chk + (nr + cht));
                lemma_run_append(sf, kk, r + (p + cont), chk, nr + cht);
                lemma_run_append(sk, r, p + cont, nr, cht);
                assert(run(c, call_stub_gk(k, ks) + cont, chs2) == run(skr, p + cont, cht));
                assert(run(c, call_body_k(k, body, ks) + cont, chs) == run(br, p + cont, chq_t));
                assert(cont_fin_k(k, body, ks, pv, c, cont, chs, chs2));
            } else {
                assert(bview(c1, c2, br) == br);
                lemma_tail_fin_rel(k, body, pv, br, skr, dw2, c, cont, chq_t);
                let cht = choose|chs2: Seq<Ch>|
                    chs2.len() == seg_p(k).len() + cont.len() && (failed(run(br, seg_p(k) + cont,
                        chq_t)) ==> failed(#[trigger] run(skr, seg_p(k) + cont, chs2))) && (run(br,
                        seg_p(k) + cont, chq_t) is Ok ==> (failed(run(skr, seg_p(k) + cont, chs2))
                        || krel(run(br, seg_p(k) + cont, chq_t)->Ok_0, run(skr, seg_p(k) + cont,
                        chs2)->Ok_0, pv, c)));
                let chs2 = chg + (che + (na + (nf + (chk + (nr + cht)))));
                lemma_run_append(c, g, stub + cont, chg, che + (na + (nf + (chk + (nr + cht)))));
                lemma_run_append(c, e, a + tail_a, che, na + (nf + (chk + (nr + cht))));
                lemma_run_append(c1, a, tail_a, na, nf + (chk + (nr + cht)));
                lemma_run_append(cs1, f, kk + (r + (p + cont)), nf, chk + (nr + cht));
                lemma_run_append(sf, kk, r + (p + cont), chk, nr + cht);
                lemma_run_append(sk, r, p + cont, nr, cht);
                assert(run(c, call_stub_gk(k, ks) + cont, chs2) == run(skr, p + cont, cht));
                assert(run(c, call_body_k(k, body, ks) + cont, chs) == run(br, p + cont, chq_t));
                assert(cont_fin_k(k, body, ks, pv, c, cont, chs, chs2));
            }
        }
    }
}


// =============================================================================================
// The outer proof's instance with the inner body
// =============================================================================================

/// The outer end check carries over `krel`, on the slots filled at the outer snapshot (filled at
/// the inner call too).
pub proof fn lemma_krel_endcheck(b: Cfg, s: Cfg, pv: ISet<nat>, c: Cfg, m1: SMon, sm: SMon)
    requires
        krel(b, s, pv, c),
        cinv(b),
        cinv(s),
        mon_ok(sm),
        endcheck(m1, sm, s.m),
        m1.w is Some ==> (c.m.w is Some && sm.w is Some),
        m1.t is Some ==> (c.m.t is Some && sm.t is Some),
        c.m.w is Some ==> b.m.w is Some,
        c.m.t is Some ==> b.m.t is Some,
    ensures
        endcheck(m1, sm, b.m),
{
    if exists|dw: bool, dt: bool| #[trigger] rel(b, s, dw, dt, pv) && (dw ==> c.m.w is None) && (dt
        ==> c.m.t is None) {
        let (dw, dt) = choose|dw: bool, dt: bool| #[trigger] rel(b, s, dw, dt, pv) && (dw ==> c.m.w
            is None) && (dt ==> c.m.t is None);
        if m1.w is Some {
            assert(!dw);
            assert(dom(s.m.w->Some_0, b.m.w->Some_0));
            lemma_dom_trans(sm.w->Some_0, s.m.w->Some_0, b.m.w->Some_0);
        }
        if m1.t is Some {
            assert(!dt);
            assert(dom(s.m.t->Some_0, b.m.t->Some_0));
            lemma_dom_trans(sm.t->Some_0, s.m.t->Some_0, b.m.t->Some_0);
        }
    } else {
        let (v, dw1, dw2, dt2) = choose|v: Cfg, dw1: bool, dw2: bool, dt2: bool|
            #![trigger dt_rel(b, v, dw1, pv), rel(v, s, dw2, dt2, pv)]
            dt_rel(b, v, dw1, pv) && rel(v, s, dw2, dt2, pv) && (dw1 ==> c.m.w is None) && (dw2
                ==> c.m.w is None);
        if m1.w is Some {
            assert(!dw1 && !dw2);
            assert(v.m.w == b.m.w);
            assert(dom(s.m.w->Some_0, v.m.w->Some_0));
            lemma_dom_trans(sm.w->Some_0, s.m.w->Some_0, b.m.w->Some_0);
        }
    }
}

/// The outer keeps' checks carry over `krel`, where the kept pointers the body's run keeps known
/// are known in the stub's run.
#[verifier::spinoff_prover]
pub proof fn lemma_krel_keeps(k: Call, ks: Seq<KItem>, c1: Cfg, b: Cfg, s: Cfg, pv: ISet<nat>, c: Cfg)
    requires
        krel(b, s, pv, c),
        cinv(b),
        cinv(s),
        keeps_ok(k, ks, c1, s),
        kept_known(ks, b, s),
        c1.m.w is Some ==> c.m.w is Some,
        c1.m.t is Some ==> c.m.t is Some,
    ensures
        keeps_ok(k, ks, c1, b),
{
    if exists|dw: bool, dt: bool| #[trigger] rel(b, s, dw, dt, pv) && (dw ==> c.m.w is None) && (dt
        ==> c.m.t is None) {
        let (dw, dt) = choose|dw: bool, dt: bool| #[trigger] rel(b, s, dw, dt, pv) && (dw ==> c.m.w
            is None) && (dt ==> c.m.t is None);
        assert forall|j: int| 0 <= j < ks.len() implies #[trigger] keep_ok(k, ks[j], c1, b) by {
            let kv = ks[j].kv;
            assert(keep_ok(k, ks[j], c1, s));
            lemma_var_rel(b.env, s.env, dw, dt, pv, kv);
            if !ks[j].cell {
                lemma_decl_sn(ks[j].node);
            }
            if !dw && b.m.w is Some && s.m.w is Some {
                if !ks[j].cell && get(c1.env, k.av[ks[j].src as int]) is Tag && c1.m.w is None
                    && get(b.env, kv) matches SPtr::Tag { w: true, .. } {
                    lemma_dom_trans(ks[j].node, s.m.w->Some_0, b.m.w->Some_0);
                }
            }
        }
        assert forall|i: int, j: int|
            0 <= i < j < ks.len() && c1.m.w is None && b.m.w is Some implies !(#[trigger] kbelow_w(
            b,
            ks[i].kv,
        ) && #[trigger] kbelow_w(b, ks[j].kv)) by {
            lemma_var_rel(b.env, s.env, dw, dt, pv, ks[i].kv);
            lemma_var_rel(b.env, s.env, dw, dt, pv, ks[j].kv);
            if kbelow_w(b, ks[i].kv) && kbelow_w(b, ks[j].kv) {
                assert(get(s.env, ks[i].kv) is Tag && get(s.env, ks[j].kv) is Tag);
                if !dw {
                    assert(kbelow_w(s, ks[i].kv) && kbelow_w(s, ks[j].kv));
                }
            }
        }
    } else {
        let (v, dw1, dw2, dt2) = choose|v: Cfg, dw1: bool, dw2: bool, dt2: bool|
            #![trigger dt_rel(b, v, dw1, pv), rel(v, s, dw2, dt2, pv)]
            dt_rel(b, v, dw1, pv) && rel(v, s, dw2, dt2, pv) && (dw1 ==> c.m.w is None) && (dw2
                ==> c.m.w is None);
        assert forall|j: int| 0 <= j < ks.len() implies #[trigger] keep_ok(k, ks[j], c1, b) by {
            let kv = ks[j].kv;
            assert(keep_ok(k, ks[j], c1, s));
            assert(get(v.env, kv) == drop_t_p(get(b.env, kv)) || get(v.env, kv) is Unknown);
            lemma_var_rel(v.env, s.env, dw2, dt2, pv, kv);
            if !ks[j].cell {
                lemma_decl_sn(ks[j].node);
            }
            if dw1 && get(v.env, kv) is Tag {
                assert(no_w(get(b.env, kv)));
            }
            if !dw1 && !dw2 && b.m.w is Some {
                assert(v.m.w == b.m.w);
                if !ks[j].cell && get(c1.env, k.av[ks[j].src as int]) is Tag && c1.m.w is None
                    && get(b.env, kv) matches SPtr::Tag { w: true, .. } {
                    lemma_dom_trans(ks[j].node, s.m.w->Some_0, b.m.w->Some_0);
                }
            }
        }
        assert forall|i: int, j: int|
            0 <= i < j < ks.len() && c1.m.w is None && b.m.w is Some implies !(#[trigger] kbelow_w(
            b,
            ks[i].kv,
        ) && #[trigger] kbelow_w(b, ks[j].kv)) by {
            let vi = ks[i].kv;
            let vj = ks[j].kv;
            assert(get(v.env, vi) == drop_t_p(get(b.env, vi)) || get(v.env, vi) is Unknown);
            assert(get(v.env, vj) == drop_t_p(get(b.env, vj)) || get(v.env, vj) is Unknown);
            lemma_var_rel(v.env, s.env, dw2, dt2, pv, vi);
            lemma_var_rel(v.env, s.env, dw2, dt2, pv, vj);
            if kbelow_w(b, vi) && kbelow_w(b, vj) {
                assert(get(s.env, vi) is Tag && get(s.env, vj) is Tag);
                if dw1 {
                    assert(no_w(get(b.env, vi)));
                } else if !dw2 {
                    assert(v.m.w == b.m.w);
                    assert(kbelow_w(s, vi) && kbelow_w(s, vj));
                }
            }
        }
    }
}


/// The kept pointers that the outer run with the inner body keeps known are known in the outer run
/// with the inner stub, in every pair of runs of this instance: the code's keep check fails as
/// unsupported where a kept pointer into the tracked object has an unknown tag, and whether a
/// pointer is a tag of the tracked allocation does not depend on the runs' choices.
pub open spec fn keeps_known_runs(ko: Call, bb: Seq<Stmt>, bs: Seq<Stmt>, kso: Seq<KItem>, fo: bool,
    c0: Cfg, che: Seq<Ch>) -> bool {
    match run(c0, seg_e(ko), che) {
        SOut::Ok(c1) => forall|x: Seq<Ch>, y: Seq<Ch>|
            #![trigger run(c1, pbody(bb, fo), x), run(c1, pbody(bs, fo), y)]
            x.len() == bb.len() && y.len() == bs.len() && run(c1, pbody(bb, fo), x) is Ok && run(
                c1,
                pbody(bs, fo),
                y,
            ) is Ok ==> kept_known(
                kso,
                run(c1, pbody(bb, fo), x)->Ok_0,
                run(c1, pbody(bs, fo), y)->Ok_0,
            ),
        _ => true,
    }
}

proof fn lemma_keep_segs_plain(k: Call, ks: Seq<KItem>)
    ensures
        p_plain(seg_k(k, ks)),
        p_plain(seg_r(ks)),
{
    assert forall|i: int| 0 <= i < seg_k(k, ks).len() implies !(#[trigger] seg_k(k,
        ks)[i] is Dealloc
        || seg_k(k, ks)[i] is Expose || seg_k(k, ks)[i] is Indirect) by {
        assert(seg_k(k, ks)[i] == kst(k, ks[i]));
    }
    assert forall|i: int| 0 <= i < seg_r(ks).len() implies !(#[trigger] seg_r(ks)[i] is Dealloc
        || seg_r(ks)[i] is Expose || seg_r(ks)[i] is Indirect) by {
        assert(seg_r(ks)[i] == Stmt::Pass { dst: ks[i].kv, src: ks[i].kv });
    }
}

/// The outer proof's view of the body with the inner call and its keeps, and with its stub.
pub proof fn lemma_pbody_call_k(ki: Call, ks: Seq<KItem>, body: Seq<Stmt>, pre: Seq<Stmt>,
    cont: Seq<Stmt>, f: bool)
    requires
        no_frees(ki),
    ensures
        pbody(pre + (call_body_k(ki, body, ks) + cont), f) == pbody(pre, f) + (call_body_k(
            ki,
            pbody(body, f),
            ks,
        ) + pbody(cont, f)),
        pbody(pre + (call_stub_gk(ki, ks) + cont), f) == pbody(pre, f) + (call_stub_gk(ki, ks)
            + pbody(cont, f)),
{
    lemma_segs_plain(ki);
    lemma_keep_segs_plain(ki, ks);
    lemma_pbody_add(pre, call_body_k(ki, body, ks) + cont, f);
    lemma_pbody_add(call_body_k(ki, body, ks), cont, f);
    lemma_pbody_add(seg_e(ki) + body + seg_r(ks), seg_p(ki), f);
    lemma_pbody_add(seg_e(ki) + body, seg_r(ks), f);
    lemma_pbody_add(seg_e(ki), body, f);
    lemma_pbody_plain(seg_e(ki), f);
    lemma_pbody_plain(seg_r(ks), f);
    lemma_pbody_plain(seg_p(ki), f);
    lemma_pbody_add(pre, call_stub_gk(ki, ks) + cont, f);
    lemma_pbody_add(call_stub_gk(ki, ks), cont, f);
    lemma_p_plain_add(seg_e(ki), seg_a(ki));
    lemma_p_plain_add(seg_e(ki) + seg_a(ki), seg_f(ki));
    lemma_p_plain_add(seg_e(ki) + seg_a(ki) + seg_f(ki), seg_k(ki, ks));
    lemma_p_plain_add(seg_e(ki) + seg_a(ki) + seg_f(ki) + seg_k(ki, ks), seg_r(ks));
    lemma_p_plain_add(seg_e(ki) + seg_a(ki) + seg_f(ki) + seg_k(ki, ks) + seg_r(ks), seg_p(ki));
    lemma_p_plain_add(seg_g(ki), call_stub_k(ki, ks));
    lemma_pbody_plain(call_stub_gk(ki, ks), f);
}

pub proof fn lemma_proof_ok_k_pbody(k: Call, b: Seq<Stmt>, ks: Seq<KItem>, fo: bool, fi: bool)
    requires
        proof_ok_k(k, b, ks, fi),
        fi ==> fo,
    ensures
        proof_ok_k(k, pbody(b, fo), ks, fi),
{
    lemma_pbody_twice(b, fo, fi);
    assert forall|c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>|
        havoc_ok(k, c0, fi) && che.len() == k.cv.len() && chb.len() == pbody(b,
            fo).len() implies #[trigger] proof_inst_ok_k(
        k,
        pbody(b, fo),
        ks,
        fi,
        c0,
        che,
        chb,
    ) by {
        assert(proof_inst_ok_k(k, b, ks, fi, c0, che, chb));
    }
}

/// One instance of the outer proof with keeps, the inner stub with keeps replaced by its body.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_nested_inst_k(ko: Call, kso: Seq<KItem>, ki: Call, ksi: Seq<KItem>,
    body_i: Seq<Stmt>, fi: bool, fo: bool, pv: ISet<nat>, pvo: ISet<nat>, pre: Seq<Stmt>,
    cont: Seq<Stmt>, c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>)
    requires
        call_wf(ki, pbody(body_i, fo), pv),
        keeps_wf(ki, ksi),
        proof_ok_k(ki, pbody(body_i, fo), ksi, fi),
        body_unprot(pbody(body_i, fo)),
        stmts_ok(pbody(cont, fo), pv),
        fi ==> fo,
        fi ==> (no_retag(seg_e(ko)) && no_retag(pre)),
        call_wf(ko, pre + (call_stub_gk(ki, ksi) + cont), pvo),
        proof_ok_k(ko, pre + (call_stub_gk(ki, ksi) + cont), kso, fo),
        pbody(pre + (call_body_k(ki, body_i, ksi) + cont), fo) == pbody(pre, fo) + (call_body_k(
            ki,
            pbody(body_i, fo),
            ksi,
        ) + pbody(cont, fo)),
        pbody(pre + (call_stub_gk(ki, ksi) + cont), fo) == pbody(pre, fo) + (call_stub_gk(ki, ksi)
            + pbody(cont, fo)),
        havoc_ok(ko, c0, fo),
        che.len() == ko.cv.len(),
        chb.len() == (pre + (call_body_k(ki, body_i, ksi) + cont)).len(),
        keeps_known_runs(
            ko,
            pre + (call_body_k(ki, body_i, ksi) + cont),
            pre + (call_stub_gk(ki, ksi) + cont),
            kso,
            fo,
            c0,
            che,
        ),
    ensures
        proof_inst_ok_k(ko, pre + (call_body_k(ki, body_i, ksi) + cont), kso, fo, c0, che, chb),
{
    let bs = pre + (call_stub_gk(ki, ksi) + cont);
    let bb = pre + (call_body_k(ki, body_i, ksi) + cont);
    let bi = pbody(body_i, fo);
    let pp = pbody(pre, fo);
    let cc = pbody(cont, fo);
    let na = nos(ko.fp.len());
    let nbs = bs.len();
    lemma_proof_ok_k(ko, bs, kso, fo);
    assert(proof_inst_ok_k(ko, bs, kso, fo, c0, che, nos(nbs)));
    if let SOut::Ok(c1) = run(c0, seg_e(ko), che) {
        if let SOut::Ok(cs1) = run(c1, seg_a(ko), na) {
            let n = pp.len() as int;
            assert(pp.len() == pre.len());
            let chp = chb.subrange(0, n);
            let chr = chb.subrange(n, chb.len() as int);
            assert(chb =~= chp + chr);
            assert(pbody(bb, fo).len() == bb.len());
            lemma_run_append(c1, pp, call_body_k(ki, bi, ksi) + cc, chp, chr);
            assert(cinv(c0));
            lemma_run_inv(c0, seg_e(ko), che);
            if !(run(c1, pp, chp) is Ok) {
                let chs = chp + nos((call_stub_gk(ki, ksi) + cc).len());
                lemma_run_append(c1, pp, call_stub_gk(ki, ksi) + cc, chp, nos(
                    (call_stub_gk(ki, ksi) + cc).len(),
                ));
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
                    lemma_run_noretag(c0, seg_e(ko), che, che);
                    lemma_run_noretag(c1, pp, chp, chp);
                }
                assert(chr.len() == call_body_k(ki, bi, ksi).len() + cc.len());
                theorem_call_cont_k_fin(ki, bi, ksi, fi, pv, c, cc, chr);
                let chr2 = choose|r: Seq<Ch>| #[trigger] cont_fin_k(ki, bi, ksi, pv, c, cc, chr, r);
                let chs = chp + chr2;
                lemma_run_append(c1, pp, call_stub_gk(ki, ksi) + cc, chp, chr2);
                assert(chs.len() == nbs);
                lemma_obligation_body(ko, bs, fo, pvo, c0, che, chs);
                assert(proof_inst_ok_k(ko, bs, kso, fo, c0, che, chs));
                lemma_pbody_run(c1, bs, fo, chs);
                let sfin = run(c1, pbody(bs, fo), chs);
                assert(sfin is Ok && endcheck(c1.m, cs1.m, sfin->Ok_0.m));
                let bo = run(c, call_body_k(ki, bi, ksi) + cc, chr);
                let so = run(c, call_stub_gk(ki, ksi) + cc, chr2);
                assert(sfin == so);
                assert(run(c1, pbody(bb, fo), chb) == bo);
                assert(!failed(so));
                assert(!kani_fails(bo));
                if bo is Ok {
                    let b2 = bo->Ok_0;
                    let s2 = so->Ok_0;
                    assert(krel(b2, s2, pv, c));
                    lemma_run_inv(c, call_body_k(ki, bi, ksi) + cc, chr);
                    lemma_run_inv(c, call_stub_gk(ki, ksi) + cc, chr2);
                    lemma_run_inv(c1, seg_a(ko), na);
                    lemma_run_slots(c1, pp, chp);
                    lemma_run_slots(c, call_body_k(ki, bi, ksi) + cc, chr);
                    lemma_run_slots(c1, seg_a(ko), na);
                    lemma_krel_endcheck(b2, s2, pv, c, c1.m, cs1.m);
                    assert(keeps_ok(ko, kso, c1, s2));
                    assert(kept_known(kso, b2, s2));
                    lemma_krel_keeps(ko, kso, c1, b2, s2, pv, c);
                }
            }
        }
    }
}

/// **The nested call with keeps.** In the proof of `ko`'s footprint, an inner call of `ki` with
/// keeps: if the outer proof passed with the inner call's stub (with its gate and its keeps), and
/// the inner proof passed with the keeps' checks, the outer proof passes with the inner body, under
/// `theorem_nested`'s shape conditions and the keeps' known-tag condition.
pub proof fn theorem_nested_k(ko: Call, kso: Seq<KItem>, ki: Call, ksi: Seq<KItem>,
    body_i: Seq<Stmt>, fi: bool, fo: bool, pv: ISet<nat>, pvo: ISet<nat>, pre: Seq<Stmt>,
    cont: Seq<Stmt>)
    requires
        call_wf(ki, body_i, pv),
        keeps_wf(ki, ksi),
        no_frees(ki),
        proof_ok_k(ki, body_i, ksi, fi),
        prot_closed(body_i),
        stmts_ok(cont, pv),
        fi ==> fo,
        fi ==> (no_retag(seg_e(ko)) && no_retag(pre)),
        call_wf(ko, pre + (call_stub_gk(ki, ksi) + cont), pvo),
        proof_ok_k(ko, pre + (call_stub_gk(ki, ksi) + cont), kso, fo),
        forall|c0: Cfg, che: Seq<Ch>| #[trigger] keeps_known_runs(
            ko,
            pre + (call_body_k(ki, body_i, ksi) + cont),
            pre + (call_stub_gk(ki, ksi) + cont),
            kso,
            fo,
            c0,
            che,
        ),
    ensures
        proof_ok_k(ko, pre + (call_body_k(ki, body_i, ksi) + cont), kso, fo),
{
    let bb = pre + (call_body_k(ki, body_i, ksi) + cont);
    lemma_pbody_call_k(ki, ksi, body_i, pre, cont, fo);
    lemma_call_wf_pbody(ki, body_i, pv, fo);
    lemma_proof_ok_k_pbody(ki, body_i, ksi, fo, fi);
    lemma_prot_closed_pbody(body_i, fo);
    lemma_prot_closed(pbody(body_i, fo));
    lemma_stmts_ok_pbody(cont, pv, fo);
    assert forall|c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>|
        havoc_ok(ko, c0,
            fo) && che.len() == ko.cv.len() && chb.len() == bb.len() implies #[trigger] proof_inst_ok_k(
        ko,
        bb,
        kso,
        fo,
        c0,
        che,
        chb,
    ) by {
        assert(keeps_known_runs(ko, bb, pre + (call_stub_gk(ki, ksi) + cont), kso, fo, c0, che));
        lemma_nested_inst_k(ko, kso, ki, ksi, body_i, fi, fo, pv, pvo, pre, cont, c0, che, chb);
    }
}


// =============================================================================================
// Recursion with keeps: any inner calls per frame
// =============================================================================================
//
// The frames of `watched_stub_n.rs`'s recursion theorem, each with its keeps (`ksf`): the inner
// calls are stubs with keeps in the proofs, and bodies with the keeps' raw return in the
// unfolding.

/// Frame `p`'s body from its `i`-th segment on, each inner frame's body unfolded `e` times (at 0,
/// or where the inner frame does not recurse, its base body).
pub open spec fn ufr_k(kf: spec_fn(nat) -> Call, ksf: spec_fn(nat) -> Seq<KItem>,
    kids: spec_fn(nat) -> Seq<nat>, segs: spec_fn(nat)
    -> Seq<Seq<Stmt>>, base: spec_fn(nat) -> Seq<Stmt>, leaf: spec_fn(nat) -> bool, p: nat, i: nat,
    e: nat) -> Seq<Stmt>
    decreases e, kids(p).len() - i,
{
    if i >= kids(p).len() {
        segs(p)[kids(p).len() as int]
    } else {
        let c = kids(p)[i as int];
        let cb = if e == 0 || leaf(c) {
            base(c)
        } else {
            ufr_k(kf, ksf, kids, segs, base, leaf, c, 0, (e - 1) as nat)
        };
        segs(p)[i as int] + (call_body_k(kf(c), cb, ksf(c)) + ufr_k(kf, ksf, kids, segs, base,
            leaf, p, i + 1, e))
    }
}

/// Frame `p`'s body with the recursion unfolded `d` times: the real execution's body is the
/// unfolding to its height.
pub open spec fn uf_k(kf: spec_fn(nat) -> Call, ksf: spec_fn(nat) -> Seq<KItem>,
    kids: spec_fn(nat) -> Seq<nat>, segs: spec_fn(nat)
    -> Seq<Seq<Stmt>>, base: spec_fn(nat) -> Seq<Stmt>, leaf: spec_fn(nat) -> bool, p: nat, d: nat)
    -> Seq<Stmt> {
    if d == 0 || leaf(p) {
        base(p)
    } else {
        ufr_k(kf, ksf, kids, segs, base, leaf, p, 0, (d - 1) as nat)
    }
}

/// Frame `p`'s body from its `i`-th segment on with every inner call stubbed: from 0, the body
/// the proof with inner stubs checks where the frame recurses.
pub open spec fn sfr_k(kf: spec_fn(nat) -> Call, ksf: spec_fn(nat) -> Seq<KItem>,
    kids: spec_fn(nat) -> Seq<nat>, segs: spec_fn(nat)
    -> Seq<Seq<Stmt>>, p: nat, i: nat) -> Seq<Stmt>
    decreases kids(p).len() - i,
{
    if i >= kids(p).len() {
        segs(p)[kids(p).len() as int]
    } else {
        segs(p)[i as int] + (call_stub_gk(kf(kids(p)[i as int]),
            ksf(kids(p)[i as int])) + sfr_k(kf, ksf, kids, segs, p, i + 1))
    }
}

/// Frame `p`'s body up to its `i`-th segment, the inner calls before it stubbed.
pub open spec fn spfx_k(kf: spec_fn(nat) -> Call, ksf: spec_fn(nat) -> Seq<KItem>,
    kids: spec_fn(nat) -> Seq<nat>, segs: spec_fn(nat)
    -> Seq<Seq<Stmt>>, p: nat, i: nat) -> Seq<Stmt>
    decreases i,
{
    if i == 0 {
        Seq::empty()
    } else {
        spfx_k(kf, ksf, kids, segs, p,
            (i - 1) as nat) + (segs(p)[i - 1] + call_stub_gk(kf(kids(p)[i - 1]),
            ksf(kids(p)[i - 1])))
    }
}

/// `theorem_nested_k`'s conditions for replacing the stub with keeps of the inner call `ki` between
/// `pre` and `cont` by its body `body_i`.
pub open spec fn nested_ok_k(ko: Call, kso: Seq<KItem>, ki: Call, ksi: Seq<KItem>,
    body_i: Seq<Stmt>,
    fi: bool, fo: bool, pv: ISet<nat>, pvo: ISet<nat>, pre: Seq<Stmt>, cont: Seq<Stmt>) -> bool {
    &&& call_wf(ki, body_i, pv)
    &&& keeps_wf(ki, ksi)
    &&& no_frees(ki)
    &&& prot_closed(body_i)
    &&& stmts_ok(cont, pv)
    &&& fi ==> fo
    &&& fi ==> (no_retag(seg_e(ko)) && no_retag(pre))
    &&& call_wf(ko, pre + (call_stub_gk(ki, ksi) + cont), pvo)
    &&& forall|c0: Cfg, che: Seq<Ch>| #[trigger] keeps_known_runs(
        ko,
        pre + (call_body_k(ki, body_i, ksi) + cont),
        pre + (call_stub_gk(ki, ksi) + cont),
        kso,
        fo,
        c0,
        che,
    )
}

/// The conditions at frame `p`'s inner call `i`, its inner frames unfolded `e` times: the calls
/// before it stubbed, the ones after it unfolded (the replacements go from the last call to the
/// first).
pub open spec fn rep_ok_k(kf: spec_fn(nat) -> Call, ksf: spec_fn(nat) -> Seq<KItem>,
    kids: spec_fn(nat) -> Seq<nat>, segs: spec_fn(nat)
    -> Seq<Seq<Stmt>>, base: spec_fn(nat) -> Seq<Stmt>, leaf: spec_fn(nat) -> bool, fr: spec_fn(nat)
    -> bool, pv: spec_fn(nat) -> ISet<nat>, pvo: spec_fn(nat) -> ISet<nat>, p: nat, i: nat, e: nat)
    -> bool {
    let c = kids(p)[i as int];
    nested_ok_k(kf(p), ksf(p), kf(c), ksf(c), uf_k(kf, ksf, kids, segs, base, leaf, c, e), fr(c),
        fr(p), pv(p), pvo(p), spfx_k(kf, ksf,
        kids, segs, p, i) + segs(p)[i as int], ufr_k(kf, ksf, kids, segs, base, leaf, p, i + 1, e))
}

pub open spec fn leveln_ok_k(kf: spec_fn(nat) -> Call, ksf: spec_fn(nat) -> Seq<KItem>,
    kids: spec_fn(nat) -> Seq<nat>, segs: spec_fn(
    nat) -> Seq<Seq<Stmt>>, base: spec_fn(nat) -> Seq<Stmt>, leaf: spec_fn(nat) -> bool,
        fr: spec_fn(
    nat) -> bool, pv: spec_fn(nat) -> ISet<nat>, pvo: spec_fn(nat) -> ISet<nat>, p: nat,
        e: nat) -> bool {
    forall|i: nat| i < kids(p).len() ==> #[trigger] rep_ok_k(kf, ksf, kids, segs, base, leaf, fr,
        pv, pvo, p,
        i, e)
}

/// The stubbed prefix and the stubbed rest make the stubbed body.
pub proof fn lemma_spfx_sfr_k(kf: spec_fn(nat) -> Call, ksf: spec_fn(nat) -> Seq<KItem>,
    kids: spec_fn(nat) -> Seq<nat>, segs: spec_fn(
    nat) -> Seq<Seq<Stmt>>, p: nat, i: nat)
    requires i <= kids(p).len(),
    ensures spfx_k(kf, ksf, kids, segs, p, i) + sfr_k(kf, ksf, kids, segs, p, i) == sfr_k(kf, ksf,
        kids, segs, p, 0),
    decreases i,
{
    if i == 0 {
        assert(Seq::<Stmt>::empty() + sfr_k(kf, ksf, kids, segs, p, 0) =~= sfr_k(kf, ksf, kids,
            segs, p, 0));
    } else {
        let j = (i - 1) as nat;
        lemma_spfx_sfr_k(kf, ksf, kids, segs, p, j);
        let a = spfx_k(kf, ksf, kids, segs, p, j);
        let s = segs(p)[j as int];
        let st = call_stub_gk(kf(kids(p)[j as int]), ksf(kids(p)[j as int]));
        let r = sfr_k(kf, ksf, kids, segs, p, i);
        assert(spfx_k(kf, ksf, kids, segs, p, i) == a + (s + st));
        assert(sfr_k(kf, ksf, kids, segs, p, j) == s + (st + r));
        assert((a + (s + st)) + r =~= a + (s + (st + r)));
    }
}

/// Frame `p`'s inner calls from the `i`-th on replaced by their bodies, the last first: if the
/// stubbed body's proof passed, each inner body meets its obligation, and the conditions hold at
/// each replacement, the body with the calls before `i` stubbed and the rest unfolded meets the
/// frame's obligation.
#[verifier::spinoff_prover]
pub proof fn lemma_rep_n_k(kf: spec_fn(nat) -> Call, ksf: spec_fn(nat) -> Seq<KItem>,
    kids: spec_fn(nat) -> Seq<nat>, segs: spec_fn(nat)
    -> Seq<Seq<Stmt>>, base: spec_fn(nat) -> Seq<Stmt>, leaf: spec_fn(nat) -> bool, fr: spec_fn(nat)
    -> bool, pv: spec_fn(nat) -> ISet<nat>, pvo: spec_fn(nat) -> ISet<nat>, p: nat, i: nat, e: nat)
    requires
        i <= kids(p).len(),
        proof_ok_k(kf(p), sfr_k(kf, ksf, kids, segs, p, 0), ksf(p), fr(p)),
        forall|j: nat| i <= j < kids(p).len() ==> #[trigger] proof_ok_k(kf(kids(p)[j as int]),
            uf_k(kf, ksf, kids,
            segs, base, leaf, kids(p)[j as int], e), ksf(kids(p)[j as int]), fr(kids(p)[j as int])),
        forall|j: nat| i <= j < kids(p).len() ==> #[trigger] rep_ok_k(kf, ksf, kids, segs, base,
            leaf, fr, pv,
            pvo, p, j, e),
    ensures
        proof_ok_k(kf(p), spfx_k(kf, ksf, kids, segs, p, i) + ufr_k(kf, ksf, kids, segs, base,
            leaf, p, i, e), ksf(p), fr(p)),
    decreases kids(p).len() - i,
{
    lemma_spfx_sfr_k(kf, ksf, kids, segs, p, i);
    if i == kids(p).len() {
        assert(ufr_k(kf, ksf, kids, segs, base, leaf, p, i, e) == sfr_k(kf, ksf, kids, segs, p, i));
    } else {
        lemma_rep_n_k(kf, ksf, kids, segs, base, leaf, fr, pv, pvo, p, i + 1, e);
        let c = kids(p)[i as int];
        let a = spfx_k(kf, ksf, kids, segs, p, i);
        let s = segs(p)[i as int];
        let pre = a + s;
        let cont = ufr_k(kf, ksf, kids, segs, base, leaf, p, i + 1, e);
        let cb = uf_k(kf, ksf, kids, segs, base, leaf, c, e);
        let st = call_stub_gk(kf(c), ksf(c));
        assert(spfx_k(kf, ksf, kids, segs, p, i + 1) == a + (s + st));
        assert((a + (s + st)) + cont =~= pre + (st + cont));
        assert(rep_ok_k(kf, ksf, kids, segs, base, leaf, fr, pv, pvo, p, i, e));
        assert(proof_ok_k(kf(c), cb, ksf(c), fr(c)));
        theorem_nested_k(kf(p), ksf(p), kf(c), ksf(c), cb, fr(c), fr(p), pv(p), pvo(p), pre, cont);
        assert(ufr_k(kf, ksf, kids, segs, base, leaf, p, i, e) == s + (call_body_k(kf(c), cb,
            ksf(c)) + cont));
        assert(pre + (call_body_k(kf(c), cb, ksf(c)) + cont) =~= a + (s + (call_body_k(kf(c), cb,
            ksf(c)) + cont)));
    }
}

/// **Recursion with keeps, for any number of inner calls per frame.** If the proof with inner stubs
/// passed for every frame's call (`proof_ok` of the body with every inner call stubbed where the
/// frame recurses, and of its base body), and the frames meet `theorem_nested`'s conditions at each
/// replacement (`leveln_ok_k`, with the keeps' conditions), every frame's body unfolded to any
/// depth meets the footprint's obligation: whatever the number of inner calls of each frame and the
/// depths of its branches.
pub proof fn theorem_rec_treen_k(kf: spec_fn(nat) -> Call, ksf: spec_fn(nat) -> Seq<KItem>,
    kids: spec_fn(nat) -> Seq<nat>, segs: spec_fn(
    nat) -> Seq<Seq<Stmt>>, base: spec_fn(nat) -> Seq<Stmt>, leaf: spec_fn(nat) -> bool,
        fr: spec_fn(
    nat) -> bool, pv: spec_fn(nat) -> ISet<nat>, pvo: spec_fn(nat) -> ISet<nat>, p: nat, d: nat)
    requires
        forall|x: nat| #[trigger] proof_ok_k(kf(x), base(x), ksf(x), fr(x)),
        forall|x: nat| !leaf(x) ==> #[trigger] proof_ok_k(kf(x), sfr_k(kf, ksf, kids, segs, x, 0),
            ksf(x), fr(x)),
        forall|x: nat, e: nat| !leaf(x) ==> #[trigger] leveln_ok_k(kf, ksf, kids, segs, base, leaf,
            fr, pv, pvo,
            x, e),
    ensures proof_ok_k(kf(p), uf_k(kf, ksf, kids, segs, base, leaf, p, d), ksf(p), fr(p)),
    decreases d,
{
    if d == 0 || leaf(p) {
        assert(proof_ok_k(kf(p), base(p), ksf(p), fr(p)));
    } else {
        let e = (d - 1) as nat;
        assert forall|j: nat| 0 <= j < kids(p).len() implies #[trigger] proof_ok_k(kf(kids(p)[j as int]),
            uf_k(kf, ksf, kids, segs, base, leaf, kids(p)[j as int], e), ksf(kids(p)[j as int]),
                fr(kids(p)[j as int])) by {
            theorem_rec_treen_k(kf, ksf, kids, segs, base, leaf, fr, pv, pvo, kids(p)[j as int], e);
        }
        assert(leveln_ok_k(kf, ksf, kids, segs, base, leaf, fr, pv, pvo, p, e));
        assert(proof_ok_k(kf(p), sfr_k(kf, ksf, kids, segs, p, 0), ksf(p), fr(p)));
        lemma_rep_n_k(kf, ksf, kids, segs, base, leaf, fr, pv, pvo, p, 0, e);
        assert(spfx_k(kf, ksf, kids, segs, p, 0) + ufr_k(kf, ksf, kids, segs, base, leaf, p, 0,
            e) =~= ufr_k(kf, ksf, kids,
            segs, base, leaf, p, 0, e));
    }
}

} // verus!
