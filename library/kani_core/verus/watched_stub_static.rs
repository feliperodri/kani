// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Static sources in the stub theorem (`theorem_stub_sound_r`). A footprint's `static PATH`
//! source accesses the static's bytes through its root tag, which no proof's havoc chooses: the
//! proof's harness, and every caller, reach the static by its name. The model passes the root's
//! pointer as a raw argument of the call, and restricts the proof's obligation to the runs in which
//! those arguments hold it (`proof_ok_r`). The caller-side chain of the stub theorem uses the
//! obligation only at the caller's own state (with the argument variables' own references
//! dropped) and at its slot swap and projection, where a root pointer stays the root's, so the
//! theorem holds as before.

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_stub::*;
use crate::watched_stub::{rel, lemma_sim_run};
use crate::watched_stub_keep::*;
use crate::watched_stub_frees::*;

verus! {

/// The pointer with the allocation's root tag (`Stmt::Root`): below no slot.
pub open spec fn root_ptr() -> SPtr {
    SPtr::Tag { w: false, t: false, own: Own::No }
}

/// The arguments `rs` are a static's root pointer, passed raw.
pub open spec fn havoc_root(k: Call, c: Cfg, rs: ISet<nat>) -> bool {
    forall|i: int|
        0 <= i < k.cv.len() && rs.contains(i as nat) ==> (#[trigger] k.entry[i]) is Raw && get(
            c.env,
            k.cv[i],
        ) == root_ptr()
}

/// The proof's obligation over the runs in which the root arguments hold the root's pointer.
pub open spec fn proof_ok_r(k: Call, body: Seq<Stmt>, fresh: bool, rs: ISet<nat>) -> bool {
    forall|c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>|
        havoc_ok(k, c0, fresh) && havoc_root(k, c0, rs) && che.len() == k.cv.len() && chb.len()
            == body.len() ==> #[trigger] proof_inst_ok(k, body, fresh, c0, che, chb)
}

/// The obligation over every run gives it over these.
pub proof fn lemma_proof_ok_r(k: Call, body: Seq<Stmt>, fresh: bool, rs: ISet<nat>)
    requires
        proof_ok(k, body, fresh),
    ensures
        proof_ok_r(k, body, fresh, rs),
{
}

proof fn lemma_root_swap(k: Call, c: Cfg, rs: ISet<nat>)
    requires
        havoc_root(k, c, rs),
    ensures
        havoc_root(k, swap_c(c), rs),
{
    assert forall|i: int| 0 <= i < k.cv.len() && rs.contains(i as nat) implies (
    #[trigger] k.entry[i]) is Raw && get(swap_c(c).env, k.cv[i]) == root_ptr() by {
        lemma_swap_get(c.env, k.cv[i]);
    }
}

proof fn lemma_root_proj(k: Call, c: Cfg, rs: ISet<nat>)
    requires
        havoc_root(k, c, rs),
    ensures
        havoc_root(k, proj_c(c), rs),
{
    assert forall|i: int| 0 <= i < k.cv.len() && rs.contains(i as nat) implies (
    #[trigger] k.entry[i]) is Raw && get(proj_c(c).env, k.cv[i]) == root_ptr() by {
        lemma_proj_get(c.env, k.cv[i]);
    }
}

/// The caller's state with the argument variables' own references dropped keeps the root's
/// pointer.
pub proof fn lemma_root_strip(k: Call, c: Cfg, rs: ISet<nat>)
    requires
        havoc_root(k, c, rs),
        env_ok(c.m, c.env),
    ensures
        havoc_root(k, mk(c.m, strip(k, c.env)), rs),
{
    lemma_strip(k, c.m, c.env);
    assert forall|i: int| 0 <= i < k.cv.len() && rs.contains(i as nat) implies (
    #[trigger] k.entry[i]) is Raw && get(mk(c.m, strip(k, c.env)).env, k.cv[i]) == root_ptr() by {
        assert(is_cv(k, k.cv[i]));
    }
}

/// A `Root` right before the call gives a root argument the root's pointer.
pub proof fn lemma_root_arg(c: Cfg, v: nat, ch: Ch)
    ensures
        sstep(c, Stmt::Root { dst: v }, ch) is Ok,
        get(sstep(c, Stmt::Root { dst: v }, ch)->Ok_0.env, v) == root_ptr(),
{
}

/// `lemma_obligation_body` with the proof's obligation over the runs in which the root arguments
/// hold the root's pointer.
pub proof fn lemma_obligation_body_r(k: Call, body: Seq<Stmt>, fresh: bool, pv: ISet<nat>,
    rs: ISet<nat>, c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        proof_ok_r(k, body, fresh, rs),
        havoc_ok(k, c0, fresh),
        havoc_root(k, c0, rs),
        che.len() == k.cv.len(),
        chb.len() == body.len(),
        run(c0, seg_e(k), che) is Ok,
        run(run(c0, seg_e(k), che)->Ok_0, seg_a(k), nos(k.fp.len())) is Ok,
    ensures ({
        let c1 = run(c0, seg_e(k), che)->Ok_0;
        let cs1 = run(c1, seg_a(k), nos(k.fp.len()))->Ok_0;
        run(c1, body, chb) is Ok && endcheck(c1.m, cs1.m, run(c1, body, chb)->Ok_0.m)
    }),
{
    let c1 = run(c0, seg_e(k), che)->Ok_0;
    let na = nos(k.fp.len());
    let cs1 = run(c1, seg_a(k), na)->Ok_0;
    let pb = pbody(body, fresh);
    assert(proof_inst_ok(k, body, fresh, c0, che, chb));
    if run(c1, pb, chb) == SOut::Ub(false) {
        lemma_w_witness(c1, pb, chb);
        lemma_seg_e_prot(k, pv, body);
        lemma_seg_a_plain(k);
        if run(swap_c(c1), pb, swap_chs(pb, chb)) == SOut::Ub(true) {
            let ches = swap_chs(seg_e(k), che);
            let chbs = swap_chs(pb, chb);
            lemma_all_nfu_prot(c0, seg_e(k), che);
            lemma_swap_run(c0, seg_e(k), che);
            lemma_all_nfu_prot(c1, seg_a(k), na);
            lemma_swap_run(c1, seg_a(k), na);
            lemma_run_noretag(swap_c(c1), seg_a(k), swap_chs(seg_a(k), na), na);
            lemma_havoc_swap(k, c0, fresh);
            lemma_root_swap(k, c0, rs);
            assert(proof_inst_ok(k, body, fresh, swap_c(c0), ches, chbs));
        } else {
            let chep = proj_chs(seg_e(k), che);
            let chbp = proj_chs(pb, chb);
            lemma_all_nwe_noend(c0, seg_e(k), che);
            lemma_proj_run(c0, seg_e(k), che);
            lemma_all_nwe_noend(c1, seg_a(k), na);
            lemma_proj_run(c1, seg_a(k), na);
            lemma_run_noretag(proj_c(c1), seg_a(k), proj_chs(seg_a(k), na), na);
            lemma_havoc_proj(k, c0, fresh);
            lemma_root_proj(k, c0, rs);
            assert(proof_inst_ok(k, body, fresh, proj_c(c0), chep, chbp));
        }
    }
    lemma_pbody(c1, body, fresh, chb);
}

/// `lemma_call_same` for a call with root arguments.
pub proof fn lemma_call_same_r(k: Call, body: Seq<Stmt>, fresh: bool, pv: ISet<nat>, rs: ISet<nat>,
    c: Cfg,
    che: Seq<Ch>, chb: Seq<Ch>, chp: Seq<Ch>, chz: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        proof_ok_r(k, body, fresh, rs),
        havoc_root(k, c, rs),
        body_unprot(body),
        cinv(c),
        args_known(k, c),
        fresh ==> (c.m.w is None && c.m.t is None),
        che.len() == k.cv.len(),
        chb.len() == body.len(),
        chp.len() == seg_p(k).len(),
        chz.len() == seg_a(k).len() + seg_f(k).len() + seg_p(k).len(),
    ensures ({
        let bo = run(c, call_body(k, body), che + chb + chp);
        let so = run(c, call_stub(k), che + chz);
        &&& failed(bo) ==> failed(so)
        &&& (bo is Ok && so is Ok) ==> exists|dw: bool, dt: bool| #[trigger] rel(bo->Ok_0, so->Ok_0,
            dw, dt, pv) && (dw ==> c.m.w is None) && (dt ==> c.m.t is None)
    }),
{
    let e = seg_e(k);
    let a = seg_a(k);
    let f = seg_f(k);
    let p = seg_p(k);
    let na = nos(k.fp.len());
    let cha = chz.subrange(0, a.len() as int);
    let chf = chz.subrange(a.len() as int, (a.len() + f.len()) as int);
    let chq = chz.subrange((a.len() + f.len()) as int, chz.len() as int);
    assert(chz =~= cha + chf + chq);
    assert(call_body(k, body) =~= e + (body + p));
    assert(che + chb + chp =~= che + (chb + chp));
    assert(call_stub(k) =~= e + (a + (f + p)));
    assert(che + chz =~= che + (cha + (chf + chq)));
    lemma_run_append(c, e, body + p, che, chb + chp);
    lemma_run_append(c, e, a + (f + p), che, cha + (chf + chq));
    // The proof's instance for this caller.
    lemma_strip(k, c.m, c.env);
    let c0 = mk(c.m, strip(k, c.env));
    assert forall|i: int| 0 <= i < k.cv.len() implies (#[trigger] k.entry[i] is Out || plain_tag(get(
        c0.env, k.cv[i]))) by {
        assert(is_cv(k, k.cv[i]));
    }
    assert(havoc_ok(k, c0, fresh));
    lemma_segs_cv(k, body, pv);
    lemma_up_run(k, c, c0, e, che);
    if let SOut::Ok(c1) = run(c, e, che) {
        let c1_0 = run(c0, e, che)->Ok_0;
        lemma_run_inv(c, e, che);
        lemma_run_append(c1, body, p, chb, chp);
        lemma_run_append(c1, a, f + p, cha, chf + chq);
        lemma_seg_a_plain(k);
        lemma_run_noretag(c1, a, cha, na);
        lemma_run_noretag(c1_0, a, na, na);
        lemma_up_run(k, c1, c1_0, a, na);
        if let SOut::Ok(cs1) = run(c1, a, na) {
            let cs1_0 = run(c1_0, a, na)->Ok_0;
            lemma_root_strip(k, c, rs);
            lemma_obligation_body_r(k, body, fresh, pv, rs, c0, che, chb);
            lemma_up_run(k, c1, c1_0, body, chb);
            let c2 = run(c1, body, chb)->Ok_0;
            lemma_run_inv(c1, a, na);
            lemma_run_append(cs1, f, p, chf, chq);
            lemma_seg_f(k, cs1, chf);
            let sf = run(cs1, f, chf)->Ok_0;
            lemma_run_inv(cs1, f, chf);
            lemma_pre_p(k, body, pv, c1, cs1, c2, sf, chb);
            let dw = c1.m.w is None && c2.m.w is Some;
            let dt = c1.m.t is None && c2.m.t is Some;
            let pvf = pv.union(avs(k));
            lemma_seg_p_ok(k, body, pv);
            lemma_run_noretag(sf, p, chq, chq);
            if failed(run(c2, p, chp)) {
                lemma_sim_run(c2, sf, dw, dt, pvf, p, chp);
                let chs2 = choose|chs2: Seq<Ch>| chs2.len() == p.len() && failed(#[trigger] run(sf,
                    p, chs2));
                lemma_run_noretag(sf, p, chs2, chq);
            } else if run(sf, p, chq) is Ok {
                lemma_sim_run_ok(c2, sf, dw, dt, pvf, p, chp, chq);
                let (dw2, dt2) = choose|dw2: bool, dt2: bool| #[trigger] rel(run(c2, p, chp)->Ok_0, run(
                    sf, p, chq)->Ok_0, dw2, dt2, pvf) && (dw2 ==> (dw || c2.m.w is None)) && (dt2 ==> (
                    dt || c2.m.t is None));
                lemma_rel_sub(run(c2, p, chp)->Ok_0, run(sf, p, chq)->Ok_0, dw2, dt2, pvf, pv);
                lemma_run_slots(c, e, che);
                lemma_run_slots(c1, body, chb);
                assert(dw2 ==> c.m.w is None);
                assert(dt2 ==> c.m.t is None);
            }
        }
    }
}

/// `theorem_call_cont` for a call with root arguments.
pub proof fn theorem_call_cont_r(k: Call, body: Seq<Stmt>, fresh: bool, pv: ISet<nat>,
    rs: ISet<nat>, c: Cfg, cont: Seq<Stmt>, chs: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        proof_ok_r(k, body, fresh, rs),
        havoc_root(k, c, rs),
        body_unprot(body),
        stmts_ok(cont, pv),
        cinv(c),
        args_known(k, c),
        fresh ==> (c.m.w is None && c.m.t is None),
        chs.len() == call_body(k, body).len() + cont.len(),
        failed(run(c, call_body(k, body) + cont, chs)),
    ensures exists|chs2: Seq<Ch>| chs2.len() == call_stub(k).len() + cont.len() && failed(
        #[trigger] run(c, call_stub(k) + cont, chs2)),
{
    let nb = call_body(k, body).len();
    let n_e = k.cv.len();
    let che = chs.subrange(0, n_e as int);
    let chb = chs.subrange(n_e as int, (n_e + body.len()) as int);
    let chp = chs.subrange((n_e + body.len()) as int, nb as int);
    let chc = chs.subrange(nb as int, chs.len() as int);
    let chz = nos(seg_a(k).len() + seg_f(k).len() + seg_p(k).len());
    assert(chs =~= (che + chb + chp) + chc);
    assert(call_body(k, body).len() == n_e + body.len() + seg_p(k).len());
    lemma_run_append(c, call_body(k, body), cont, che + chb + chp, chc);
    lemma_call_same_r(k, body, fresh, pv, rs, c, che, chb, chp, chz);
    assert(call_stub(k).len() == (che + chz).len());
    let bo = run(c, call_body(k, body), che + chb + chp);
    let so = run(c, call_stub(k), che + chz);
    if failed(bo) {
        lemma_run_append(c, call_stub(k), cont, che + chz, chc);
        assert(failed(run(c, call_stub(k) + cont, (che + chz) + chc)));
    } else if failed(so) {
        lemma_run_append(c, call_stub(k), cont, che + chz, chc);
        assert(failed(run(c, call_stub(k) + cont, (che + chz) + chc)));
    } else {
        let (dw, dt) = choose|dw: bool, dt: bool| rel(bo->Ok_0, so->Ok_0, dw, dt, pv);
        lemma_sim_run(bo->Ok_0, so->Ok_0, dw, dt, pv, cont, chc);
        let chs2 = choose|chs2: Seq<Ch>| chs2.len() == cont.len() && failed(#[trigger] run(
            so->Ok_0, cont, chs2));
        lemma_run_append(c, call_stub(k), cont, che + chz, chs2);
        assert(failed(run(c, call_stub(k) + cont, (che + chz) + chs2)));
    }
}

/// **Stub soundness with static sources, at a placement the proof covered.** A footprint item
/// whose source is a static (`static PATH`) accesses the static's bytes through the static's root
/// tag, which the body gets by naming the static (`Stmt::Root`, the same pointer). The model passes
/// it as an argument of the call, raw (`Entry::Raw`, the arguments `rs`), which holds the root's
/// pointer at the call (`havoc_root`, as a `Root` the caller runs right before the call gives
/// it). If the proof passed over the runs in which those arguments hold the root's pointer
/// (`proof_ok_r`: the proof's harness gives a static item the static's own root, which its havoc
/// does not choose), then whenever some instance of the program with the body fails, some
/// instance of the program with the stub fails as Kani reports it.
pub proof fn theorem_stub_sound_r(k: Call, body: Seq<Stmt>, fresh: bool, pv: ISet<nat>,
    rs: ISet<nat>, pre: Seq<Stmt>, cont: Seq<Stmt>, chs: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        proof_ok_r(k, body, fresh, rs),
        body_unprot(body),
        stmts_ok(cont, pv),
        chs.len() == pre.len() + call_body(k, body).len() + cont.len(),
        failed(run(init_cfg(), pre + (call_body(k, body) + cont), chs)),
        // At the call: every argument at this byte has a tag the checks know, and at memory the
        // body allocates no slot is filled yet.
        run(init_cfg(), pre, chs.subrange(0, pre.len() as int)) is Ok ==> ({
            let c = run(init_cfg(), pre, chs.subrange(0, pre.len() as int))->Ok_0;
            args_known(k, c) && (fresh ==> (c.m.w is None && c.m.t is None)) && havoc_root(k, c, rs)
        }),
    ensures
        exists|chs2: Seq<Ch>| chs2.len() == pre.len() + call_stub(k).len() + cont.len() && kani_fails(
            #[trigger] run(init_cfg(), pre + (call_stub(k) + cont), chs2)),
{
    let chp = chs.subrange(0, pre.len() as int);
    let chr = chs.subrange(pre.len() as int, chs.len() as int);
    assert(chs =~= chp + chr);
    lemma_init_fixed();
    lemma_run_append(init_cfg(), pre, call_body(k, body) + cont, chp, chr);
    let ps = pre + (call_stub(k) + cont);
    if let SOut::Ok(c) = run(init_cfg(), pre, chp) {
        lemma_run_inv(init_cfg(), pre, chp);
        theorem_call_cont_r(k, body, fresh, pv, rs, c, cont, chr);
        let chs3 = choose|chs2: Seq<Ch>| chs2.len() == call_stub(k).len() + cont.len() && failed(
            #[trigger] run(c, call_stub(k) + cont, chs2));
        lemma_run_append(init_cfg(), pre, call_stub(k) + cont, chp, chs3);
        lemma_kani_witness(ps, chp + chs3);
    } else {
        let chs3 = nos((call_stub(k) + cont).len());
        lemma_run_append(init_cfg(), pre, call_stub(k) + cont, chp, chs3);
        lemma_kani_witness(ps, chp + chs3);
    }
}


// =============================================================================================
// Static sources with keeps
// =============================================================================================

/// The keep theorem's obligation (`proof_ok_k`) over the runs in which the root arguments hold the
/// root's pointer.
pub open spec fn proof_ok_k_r(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, fresh: bool, rs: ISet<nat>)
    -> bool {
    forall|c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>|
        havoc_ok(k, c0, fresh) && havoc_root(k, c0, rs) && che.len() == k.cv.len() && chb.len()
            == body.len() ==> #[trigger] proof_inst_ok_k(k, body, ks, fresh, c0, che, chb)
}

pub proof fn lemma_proof_ok_k_r(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, fresh: bool,
    rs: ISet<nat>)
    requires
        proof_ok_k_r(k, body, ks, fresh, rs),
    ensures
        proof_ok_r(k, body, fresh, rs),
{
    assert forall|c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>|
        havoc_ok(k, c0, fresh) && havoc_root(k, c0, rs) && che.len() == k.cv.len() && chb.len()
            == body.len() implies #[trigger] proof_inst_ok(k, body, fresh, c0, che, chb) by {
        assert(proof_inst_ok_k(k, body, ks, fresh, c0, che, chb));
    }
}

/// Every instance that reaches the call has the root arguments holding the root's pointer.
pub open spec fn call_root_all(k: Call, rs: ISet<nat>, pre: Seq<Stmt>) -> bool {
    forall|chp: Seq<Ch>|
        chp.len() == pre.len() && #[trigger] run(init_cfg(), pre, chp) is Ok ==> havoc_root(
            k,
            run(init_cfg(), pre, chp)->Ok_0,
            rs,
        )
}

/// `lemma_call_body_k` for a call with root arguments.
pub proof fn lemma_call_body_k_r(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, fresh: bool, pv: ISet<nat>,
    rs: ISet<nat>, c: Cfg, che: Seq<Ch>, chb: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        proof_ok_k_r(k, body, ks, fresh, rs),
        havoc_root(k, c, rs),
        cinv(c),
        args_known(k, c),
        fresh ==> (c.m.w is None && c.m.t is None),
        che.len() == k.cv.len(),
        chb.len() == body.len(),
        run(c, seg_e(k), che) is Ok,
        run(run(c, seg_e(k), che)->Ok_0, seg_a(k), nos(k.fp.len())) is Ok,
    ensures ({
        let c1 = run(c, seg_e(k), che)->Ok_0;
        let cs1 = run(c1, seg_a(k), nos(k.fp.len()))->Ok_0;
        &&& run(c1, body, chb) is Ok
        &&& endcheck(c1.m, cs1.m, run(c1, body, chb)->Ok_0.m)
        &&& keeps_ok(k, ks, c1, run(c1, body, chb)->Ok_0)
    }),
{
    let e = seg_e(k);
    let a = seg_a(k);
    let na = nos(k.fp.len());
    lemma_proof_ok_k_r(k, body, ks, fresh, rs);
    lemma_strip(k, c.m, c.env);
    let c0 = mk(c.m, strip(k, c.env));
    assert forall|i: int| 0 <= i < k.cv.len() implies (#[trigger] k.entry[i] is Out || plain_tag(get(
        c0.env, k.cv[i]))) by {
        assert(is_cv(k, k.cv[i]));
    }
    assert(havoc_ok(k, c0, fresh));
    lemma_segs_cv(k, body, pv);
    lemma_up_run(k, c, c0, e, che);
    let c1 = run(c, e, che)->Ok_0;
    let c1_0 = run(c0, e, che)->Ok_0;
    lemma_up_run(k, c1, c1_0, a, na);
    lemma_root_strip(k, c, rs);
    lemma_obligation_body_r(k, body, fresh, pv, rs, c0, che, chb);
    lemma_up_run(k, c1, c1_0, body, chb);
    let c2 = run(c1, body, chb)->Ok_0;
    let c2_0 = run(c1_0, body, chb)->Ok_0;
    assert(proof_inst_ok_k(k, body, ks, fresh, c0, che, chb));
    assert(proof_inst_ok(k, body, fresh, c0, che, chb));
    lemma_pbody(c1_0, body, fresh, chb);
    assert(keeps_ok(k, ks, c1_0, c2_0));
    lemma_keeps_ok_up(k, ks, c1, c1_0, c2, c2_0);
}

/// `theorem_call_cont_k` for a call with root arguments.
pub proof fn theorem_call_cont_k_r(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, fresh: bool,
    pv: ISet<nat>, rs: ISet<nat>, c: Cfg, cont: Seq<Stmt>, chs: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        keeps_wf(k, ks),
        proof_ok_k_r(k, body, ks, fresh, rs),
        havoc_root(k, c, rs),
        body_unprot(body),
        stmts_ok(cont, pv),
        cinv(c),
        args_known(k, c),
        fresh ==> (c.m.w is None && c.m.t is None),
        chs.len() == call_body_k(k, body, ks).len() + cont.len(),
        kani_fails(run(c, call_body_k(k, body, ks) + cont, chs)),
    ensures
        exists|chs2: Seq<Ch>| chs2.len() == call_stub_k(k, ks).len() + cont.len() && failed(
            #[trigger] run(c, call_stub_k(k, ks) + cont, chs2)),
{
    let e = seg_e(k);
    let a = seg_a(k);
    let f = seg_f(k);
    let p = seg_p(k);
    let kk = seg_k(k, ks);
    let r = seg_r(ks);
    let ne = k.cv.len();
    let nb = body.len();
    let na = nos(k.fp.len());
    let che = chs.subrange(0, ne as int);
    let chb = chs.subrange(ne as int, (ne + nb) as int);
    let chq = chs.subrange((ne + nb) as int, chs.len() as int);
    assert(chs =~= che + (chb + chq));
    assert(call_body_k(k, body, ks) + cont =~= e + (body + (r + (p + cont))));
    lemma_run_append(c, e, body + (r + (p + cont)), che, chb + chq);
    let tail_a = f + (kk + (r + (p + cont)));
    let tail_s = a + tail_a;
    assert(call_stub_k(k, ks) + cont =~= e + tail_s);
    if !(run(c, e, che) is Ok) {
        let z = nos(tail_s.len());
        lemma_run_append(c, e, tail_s, che, z);
        assert(failed(run(c, call_stub_k(k, ks) + cont, che + z)));
    } else {
        let c1 = run(c, e, che)->Ok_0;
        lemma_run_inv(c, e, che);
        if !(run(c1, a, na) is Ok) {
            let z = nos(tail_a.len());
            lemma_run_append(c, e, tail_s, che, na + z);
            lemma_run_append(c1, a, tail_a, na, z);
            assert(failed(run(c, call_stub_k(k, ks) + cont, che + (na + z))));
        } else {
            let cs1 = run(c1, a, na)->Ok_0;
            lemma_call_body_k_r(k, body, ks, fresh, pv, rs, c, che, chb);
            lemma_run_append(c1, body, r + (p + cont), chb, chq);
            lemma_after_body_k(k, body, ks, pv, c1, chb, cont, chq);
            let ch6 = choose|ch6: Seq<Ch>| ch6.len() == tail_a.len() && failed(#[trigger] run(cs1,
                tail_a, ch6));
            lemma_run_append(c, e, tail_s, che, na + ch6);
            lemma_run_append(c1, a, tail_a, na, ch6);
            assert(failed(run(c, call_stub_k(k, ks) + cont, che + (na + ch6))));
        }
    }
}

/// **Stub soundness with static sources and keeps.** `theorem_stub_sound_k` for a call whose
/// root arguments (`rs`) hold the static's root pointer in every instance that reaches the call,
/// with the keeps' obligation over the runs in which they do (`proof_ok_k_r`).
pub proof fn theorem_stub_sound_k_r(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, fresh: bool,
    pv: ISet<nat>, rs: ISet<nat>, pre: Seq<Stmt>, cont: Seq<Stmt>, chs: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        keeps_wf(k, ks),
        proof_ok_k_r(k, body, ks, fresh, rs),
        body_unprot(body),
        stmts_ok(cont, pv),
        chs.len() == pre.len() + call_body_k(k, body, ks).len() + cont.len(),
        failed(run(init_cfg(), pre + (call_body_k(k, body, ks) + cont), chs)),
        call_ok_all(k, fresh, pre),
        call_root_all(k, rs, pre),
    ensures
        exists|chs2: Seq<Ch>| chs2.len() == pre.len() + call_stub_k(k, ks).len() + cont.len()
            && kani_fails(#[trigger] run(init_cfg(), pre + (call_stub_k(k, ks) + cont), chs2)),
{
    let bp = pre + (call_body_k(k, body, ks) + cont);
    let sp = pre + (call_stub_k(k, ks) + cont);
    lemma_kani_witness(bp, chs);
    let chs1 = choose|chs2: Seq<Ch>| chs2.len() == bp.len() && kani_fails(#[trigger] run(init_cfg(),
        bp, chs2));
    let chp = chs1.subrange(0, pre.len() as int);
    let chr = chs1.subrange(pre.len() as int, chs1.len() as int);
    assert(chs1 =~= chp + chr);
    lemma_init_fixed();
    lemma_run_append(init_cfg(), pre, call_body_k(k, body, ks) + cont, chp, chr);
    if let SOut::Ok(c) = run(init_cfg(), pre, chp) {
        lemma_run_inv(init_cfg(), pre, chp);
        theorem_call_cont_k_r(k, body, ks, fresh, pv, rs, c, cont, chr);
        let chs3 = choose|chs2: Seq<Ch>| chs2.len() == call_stub_k(k, ks).len() + cont.len() && failed(
            #[trigger] run(c, call_stub_k(k, ks) + cont, chs2));
        lemma_run_append(init_cfg(), pre, call_stub_k(k, ks) + cont, chp, chs3);
        lemma_kani_witness(sp, chp + chs3);
    } else {
        let chs3 = nos((call_stub_k(k, ks) + cont).len());
        lemma_run_append(init_cfg(), pre, call_stub_k(k, ks) + cont, chp, chs3);
        assert(kani_fails(run(init_cfg(), sp, chp + chs3)));
    }
}


// =============================================================================================
// Static sources with `frees` items
// =============================================================================================

/// The `frees` obligation (`proof_ok_d`) over the runs in which the root arguments hold the root's
/// pointer.
pub open spec fn proof_ok_d_r(k: Call, body: Seq<Stmt>, fresh: bool, rs: ISet<nat>) -> bool {
    forall|c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>|
        havoc_ok(k, c0, fresh) && havoc_root(k, c0, rs) && che.len() == k.cv.len() && chb.len()
            == body.len() ==> #[trigger] proof_inst_ok_d(k, body, fresh, c0, che, chb)
}

/// `lemma_obligation_body_d` with the restricted obligation.
pub proof fn lemma_obligation_body_d_r(k: Call, body: Seq<Stmt>, fresh: bool, pv: ISet<nat>,
    rs: ISet<nat>, c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        proof_ok_d_r(k, body, fresh, rs),
        havoc_ok(k, c0, fresh),
        havoc_root(k, c0, rs),
        che.len() == k.cv.len(),
        chb.len() == body.len(),
        run(c0, seg_e(k), che) is Ok,
        run(run(c0, seg_e(k), che)->Ok_0, seg_a(k), nos(k.fp.len())) is Ok,
    ensures ({
        let c1 = run(c0, seg_e(k), che)->Ok_0;
        let cs1 = run(c1, seg_a(k), nos(k.fp.len()))->Ok_0;
        run(c1, pbody(body, true), chb) is Ok && endcheck(c1.m, cs1.m, run(c1, pbody(body, true),
            chb)->Ok_0.m)
    }),
{
    let c1 = run(c0, seg_e(k), che)->Ok_0;
    let na = nos(k.fp.len());
    let cs1 = run(c1, seg_a(k), na)->Ok_0;
    let pb = pbody(body, true);
    assert(proof_inst_ok_d(k, body, fresh, c0, che, chb));
    if run(c1, pb, chb) == SOut::Ub(false) {
        lemma_w_witness(c1, pb, chb);
        lemma_seg_e_prot(k, pv, body);
        lemma_seg_a_plain(k);
        if run(swap_c(c1), pb, swap_chs(pb, chb)) == SOut::Ub(true) {
            let ches = swap_chs(seg_e(k), che);
            let chbs = swap_chs(pb, chb);
            lemma_all_nfu_prot(c0, seg_e(k), che);
            lemma_swap_run(c0, seg_e(k), che);
            lemma_all_nfu_prot(c1, seg_a(k), na);
            lemma_swap_run(c1, seg_a(k), na);
            lemma_run_noretag(swap_c(c1), seg_a(k), swap_chs(seg_a(k), na), na);
            lemma_havoc_swap(k, c0, fresh);
            lemma_root_swap(k, c0, rs);
            assert(proof_inst_ok_d(k, body, fresh, swap_c(c0), ches, chbs));
        } else {
            let chep = proj_chs(seg_e(k), che);
            let chbp = proj_chs(pb, chb);
            lemma_all_nwe_noend(c0, seg_e(k), che);
            lemma_proj_run(c0, seg_e(k), che);
            lemma_all_nwe_noend(c1, seg_a(k), na);
            lemma_proj_run(c1, seg_a(k), na);
            lemma_run_noretag(proj_c(c1), seg_a(k), proj_chs(seg_a(k), na), na);
            lemma_havoc_proj(k, c0, fresh);
            lemma_root_proj(k, c0, rs);
            assert(proof_inst_ok_d(k, body, fresh, proj_c(c0), chep, chbp));
        }
    }
}

/// `lemma_proof_ok_dacc` with the restricted obligation.
pub proof fn lemma_proof_ok_dacc_r(k: Call, body: Seq<Stmt>, fresh: bool, pv: ISet<nat>, rs: ISet<nat>)
    requires call_wf(k, body, pv), proof_ok_d_r(k, body, fresh, rs),
    ensures proof_ok_r(k, dacc(body), fresh, rs),
{
    assert forall|c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>| havoc_ok(k, c0, fresh) && havoc_root(k, c0, rs)
        && che.len() == k.cv.len() && chb.len() == dacc(body).len() implies #[trigger] proof_inst_ok(k,
        dacc(body), fresh, c0, che, chb) by {
        assert(proof_inst_ok_d(k, body, fresh, c0, che, chb));
        lemma_pbody_dacc(body, fresh);
        if let SOut::Ok(c1) = run(c0, seg_e(k), che) {
            if let SOut::Ok(cs1) = run(c1, seg_a(k), nos(k.fp.len())) {
                lemma_obligation_body_d_r(k, body, fresh, pv, rs, c0, che, chb);
                lemma_dacc_run(c1, pbody(body, true), chb);
            }
        }
    }
}

/// `lemma_call_dacc` for a call with root arguments.
pub proof fn lemma_call_dacc_r(k: Call, body: Seq<Stmt>, fresh: bool, pv: ISet<nat>, rs: ISet<nat>,
    c: Cfg, che: Seq<Ch>, chb: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        proof_ok_d_r(k, body, fresh, rs),
        havoc_root(k, c, rs),
        cinv(c),
        args_known(k, c),
        fresh ==> (c.m.w is None && c.m.t is None),
        che.len() == k.cv.len(),
        chb.len() == body.len(),
        run(c, seg_e(k), che) is Ok,
        run(run(c, seg_e(k), che)->Ok_0, seg_a(k), nos(k.fp.len())) is Ok,
    ensures ({
        let c1 = run(c, seg_e(k), che)->Ok_0;
        &&& run(c1, body, chb) is Ok
        &&& run(c1, dacc(body), chb) == run(c1, body, chb)
    }),
{
    let e = seg_e(k);
    let a = seg_a(k);
    let na = nos(k.fp.len());
    lemma_strip(k, c.m, c.env);
    let c0 = mk(c.m, strip(k, c.env));
    assert forall|i: int| 0 <= i < k.cv.len() implies (#[trigger] k.entry[i] is Out || plain_tag(get(
        c0.env, k.cv[i]))) by {
        assert(is_cv(k, k.cv[i]));
    }
    assert(havoc_ok(k, c0, fresh));
    lemma_segs_cv(k, body, pv);
    lemma_up_run(k, c, c0, e, che);
    let c1 = run(c, e, che)->Ok_0;
    let c1_0 = run(c0, e, che)->Ok_0;
    lemma_up_run(k, c1, c1_0, a, na);
    lemma_root_strip(k, c, rs);
    lemma_obligation_body_d_r(k, body, fresh, pv, rs, c0, che, chb);
    lemma_pbody(c1_0, body, true, chb);
    lemma_up_run(k, c1, c1_0, body, chb);
    lemma_dacc_run(c1, body, chb);
}

/// **Stub soundness with static sources and `frees` items.** `theorem_stub_sound_d` for a call
/// whose root arguments (`rs`) hold the static's root pointer at the call, with the `frees`
/// obligation over the runs in which they do (`proof_ok_d_r`).
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
pub proof fn theorem_stub_sound_d_r(k: Call, body: Seq<Stmt>, fresh: bool, pv: ISet<nat>,
    rs: ISet<nat>, pre: Seq<Stmt>, cont: Seq<Stmt>, chs: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        proof_ok_d_r(k, body, fresh, rs),
        prot_closed(body),
        stmts_ok(cont, pv),
        chs.len() == pre.len() + call_body(k, body).len() + cont.len(),
        failed(run(init_cfg(), pre + (call_body(k, body) + cont), chs)),
        run(init_cfg(), pre, chs.subrange(0, pre.len() as int)) is Ok ==> ({
            let c = run(init_cfg(), pre, chs.subrange(0, pre.len() as int))->Ok_0;
            args_known(k, c) && (fresh ==> (c.m.w is None && c.m.t is None)) && havoc_root(k, c, rs)
        }),
    ensures
        exists|chs2: Seq<Ch>| chs2.len() == pre.len() + call_stub(k).len() + cont.len() && kani_fails(
            #[trigger] run(init_cfg(), pre + (call_stub(k) + cont), chs2)),
{
    let db = dacc(body);
    lemma_call_wf_dacc(k, body, pv);
    lemma_prot_closed_dacc(body);
    lemma_prot_closed(db);
    lemma_proof_ok_dacc_r(k, body, fresh, pv, rs);
    let e = seg_e(k);
    let a = seg_a(k);
    let p = seg_p(k);
    let na = nos(k.fp.len());
    let ne = k.cv.len() as int;
    let nb = body.len() as int;
    let chp = chs.subrange(0, pre.len() as int);
    let chr = chs.subrange(pre.len() as int, chs.len() as int);
    assert(chs =~= chp + chr);
    let che = chr.subrange(0, ne);
    let chb = chr.subrange(ne, ne + nb);
    let chq = chr.subrange(ne + nb, chr.len() as int);
    assert(chr =~= che + (chb + chq));
    assert(call_body(k, body) + cont =~= e + (body + (p + cont)));
    assert(call_body(k, db) + cont =~= e + (db + (p + cont)));
    lemma_init_fixed();
    lemma_run_append(init_cfg(), pre, call_body(k, body) + cont, chp, chr);
    lemma_run_append(init_cfg(), pre, call_body(k, db) + cont, chp, chr);
    let pb = pre + (call_body(k, body) + cont);
    let pd = pre + (call_body(k, db) + cont);
    let ps = pre + (call_stub(k) + cont);
    if let SOut::Ok(c) = run(init_cfg(), pre, chp) {
        lemma_run_inv(init_cfg(), pre, chp);
        lemma_run_append(c, e, body + (p + cont), che, chb + chq);
        lemma_run_append(c, e, db + (p + cont), che, chb + chq);
        if let SOut::Ok(c1) = run(c, e, che) {
            lemma_run_append(c1, body, p + cont, chb, chq);
            lemma_run_append(c1, db, p + cont, chb, chq);
            if run(c1, a, na) is Ok {
                lemma_call_dacc_r(k, body, fresh, pv, rs, c, che, chb);
                assert(run(init_cfg(), pd, chs) == run(init_cfg(), pb, chs));
                theorem_stub_sound_r(k, db, fresh, pv, rs, pre, cont, chs);
            } else {
                // The stub's replay fails at the call.
                let rest = seg_f(k) + seg_p(k) + cont;
                let z = nos(rest.len());
                assert(call_stub(k) + cont =~= e + (a + rest));
                lemma_run_append(init_cfg(), pre, call_stub(k) + cont, chp, che + (na + z));
                lemma_run_append(c, e, a + rest, che, na + z);
                lemma_run_append(c1, a, rest, na, z);
                assert(failed(run(init_cfg(), ps, chp + (che + (na + z)))));
                lemma_kani_witness(ps, chp + (che + (na + z)));
            }
        } else {
            assert(run(init_cfg(), pd, chs) == run(init_cfg(), pb, chs));
            theorem_stub_sound_r(k, db, fresh, pv, rs, pre, cont, chs);
        }
    } else {
        assert(run(init_cfg(), pd, chs) == run(init_cfg(), pb, chs));
        theorem_stub_sound_r(k, db, fresh, pv, rs, pre, cont, chs);
    }
}

} // verus!
