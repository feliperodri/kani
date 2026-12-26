// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! `same(ret...)` keeps with static sources (`theorem_stub_sound_s_r`): `theorem_stub_sound_s`
//! for a call whose root arguments hold the static's root pointer in every instance that reaches
//! the call, with the keeps' and the `same(ret...)` obligations over the runs in which they do
//! (`proof_ok_k_r`, `proof_ok_s_r`). The reduction is `theorem_stub_sound_s`'s: the stub's copies
//! inserted after the call change nothing in the program with the body, and the keep theorem with
//! static sources (`theorem_stub_sound_k_r`) gives the failure of the program with the stub.

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_stub::*;
use crate::watched_stub_keep::*;
use crate::watched_stub_same::*;
use crate::watched_stub_static::*;

verus! {

/// The `same(ret...)` obligation (`proof_ok_s`) over the runs in which the root arguments hold
/// the root's pointer.
pub open spec fn proof_ok_s_r(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, ss: Seq<SItem>, fresh: bool,
    rs: ISet<nat>) -> bool {
    forall|c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>|
        havoc_ok(k, c0, fresh) && havoc_root(k, c0, rs) && che.len() == k.cv.len() && chb.len()
            == body.len() ==> #[trigger] proof_inst_ok_s(k, body, ks, ss, fresh, c0, che, chb)
}

/// The obligation over every run gives it over these.
pub proof fn lemma_proof_ok_s_r(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, ss: Seq<SItem>,
    fresh: bool, rs: ISet<nat>)
    requires
        proof_ok_s(k, body, ks, ss, fresh),
    ensures
        proof_ok_s_r(k, body, ks, ss, fresh, rs),
{
}

/// `lemma_call_body_s` for a call with root arguments: the `same(ret...)` checks hold of the
/// caller's run where the body returns.
proof fn lemma_call_body_s_r(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, ss: Seq<SItem>, fresh: bool,
    pv: ISet<nat>, rs: ISet<nat>, c: Cfg, che: Seq<Ch>, chb: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        proof_ok_r(k, body, fresh, rs),
        proof_ok_s_r(k, body, ks, ss, fresh, rs),
        havoc_root(k, c, rs),
        cinv(c),
        args_known(k, c),
        fresh ==> (c.m.w is None && c.m.t is None),
        che.len() == k.cv.len(),
        chb.len() == body.len(),
        run(c, seg_e(k), che) is Ok,
        run(run(c, seg_e(k), che)->Ok_0, seg_a(k), nos(k.fp.len())) is Ok,
        run(run(c, seg_e(k), che)->Ok_0, body, chb) is Ok,
    ensures
        sames_ok(ks, ss, run(run(c, seg_e(k), che)->Ok_0, body, chb)->Ok_0),
{
    let e = seg_e(k);
    let a = seg_a(k);
    let na = nos(k.fp.len());
    lemma_strip(k, c.m, c.env);
    let c0 = mk(c.m, strip(k, c.env));
    assert forall|i: int| 0 <= i < k.cv.len() implies (#[trigger] k.entry[i] is Out || plain_tag(
        get(c0.env, k.cv[i]),
    )) by {
        assert(is_cv(k, k.cv[i]));
    }
    assert(havoc_ok(k, c0, fresh));
    lemma_root_strip(k, c, rs);
    lemma_segs_cv(k, body, pv);
    lemma_up_run(k, c, c0, e, che);
    let c1 = run(c, e, che)->Ok_0;
    let c1_0 = run(c0, e, che)->Ok_0;
    lemma_up_run(k, c1, c1_0, a, na);
    lemma_obligation_body_r(k, body, fresh, pv, rs, c0, che, chb);
    lemma_up_run(k, c1, c1_0, body, chb);
    let c2 = run(c1, body, chb)->Ok_0;
    let c2_0 = run(c1_0, body, chb)->Ok_0;
    assert(proof_inst_ok(k, body, fresh, c0, che, chb));
    lemma_pbody(c1_0, body, fresh, chb);
    assert(proof_inst_ok_s(k, body, ks, ss, fresh, c0, che, chb));
    assert(sames_ok(ks, ss, c2_0));
    assert forall|j: int| 0 <= j < ss.len() implies #[trigger] same_ret_ok(ks, ss[j], c2) by {
        let v1 = ss[j].kv;
        let v2 = ks[ss[j].of as int].kv;
        assert(get(c2.env, v1) == get(c2_0.env, v1) || plain(get(c2.env, v1)) == plain(
            get(c2_0.env, v1),
        ));
        assert(get(c2.env, v2) == get(c2_0.env, v2) || plain(get(c2.env, v2)) == plain(
            get(c2_0.env, v2),
        ));
        assert(same_ret_ok(ks, ss[j], c2_0));
    }
}

/// `lemma_insert_same` for a call with root arguments: the program with the stub's
/// `same(ret...)` copies inserted after the call fails where the program with the body fails,
/// unless the footprint's replay fails at the call, where the program with the stub fails.
proof fn lemma_insert_same_r(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, ss: Seq<SItem>, fresh: bool,
    pv: ISet<nat>, rs: ISet<nat>, pre: Seq<Stmt>, cont: Seq<Stmt>, chs: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        keeps_wf(k, ks),
        sitems_wf(k, ks, ss),
        proof_ok_k_r(k, body, ks, fresh, rs),
        proof_ok_s_r(k, body, ks, ss, fresh, rs),
        chs.len() == pre.len() + call_body_k(k, body, ks).len() + (seg_rs(ss) + cont).len(),
        failed(run(init_cfg(), pre + (call_body_k(k, body, ks) + (seg_rs(ss) + cont)), chs)),
        call_ok_all(k, fresh, pre),
        call_root_all(k, rs, pre),
    ensures
        ({
            let cont2 = seg_rs(ss) + (seg_s(ks, ss) + cont);
            ||| exists|chs2: Seq<Ch>|
                chs2.len() == pre.len() + call_body_k(k, body, ks).len() + cont2.len() && failed(
                    #[trigger] run(init_cfg(), pre + (call_body_k(k, body, ks) + cont2), chs2),
                )
            ||| exists|chs2: Seq<Ch>|
                chs2.len() == pre.len() + call_stub_k(k, ks).len() + cont2.len() && failed(
                    #[trigger] run(init_cfg(), pre + (call_stub_k(k, ks) + cont2), chs2),
                )
        }),
{
    let cb = call_body_k(k, body, ks);
    let rs_seg = seg_rs(ss);
    let sg = seg_s(ks, ss);
    let cont2 = rs_seg + (sg + cont);
    let np = pre.len();
    let ncb = cb.len();
    let nrs = rs_seg.len();
    let ns = nos(ss.len());
    let chp = chs.subrange(0, np as int);
    let chcb = chs.subrange(np as int, (np + ncb) as int);
    let chrs = chs.subrange((np + ncb) as int, (np + ncb + nrs) as int);
    let chc = chs.subrange((np + ncb + nrs) as int, chs.len() as int);
    assert(chs =~= chp + (chcb + (chrs + chc)));
    let chs2 = chp + (chcb + (chrs + (ns + chc)));
    assert(chs2.len() == np + ncb + cont2.len());
    lemma_run_append(init_cfg(), pre, cb + (rs_seg + cont), chp, chcb + (chrs + chc));
    lemma_run_append(init_cfg(), pre, cb + cont2, chp, chcb + (chrs + (ns + chc)));
    let body_fails = failed(run(init_cfg(), pre + (cb + cont2), chs2));
    if let SOut::Ok(c) = run(init_cfg(), pre, chp) {
        lemma_init_fixed();
        lemma_run_inv(init_cfg(), pre, chp);
        assert(havoc_root(k, c, rs));
        lemma_run_append(c, cb, rs_seg + cont, chcb, chrs + chc);
        lemma_run_append(c, cb, cont2, chcb, chrs + (ns + chc));
        let e = seg_e(k);
        let r = seg_r(ks);
        let pp = seg_p(k);
        let ne = e.len();
        let nb = body.len();
        let nr = r.len();
        let che = chcb.subrange(0, ne as int);
        let chb = chcb.subrange(ne as int, (ne + nb) as int);
        let chr = chcb.subrange((ne + nb) as int, (ne + nb + nr) as int);
        let chpp = chcb.subrange((ne + nb + nr) as int, chcb.len() as int);
        assert(chcb =~= che + (chb + (chr + chpp)));
        assert(cb =~= e + (body + (r + pp)));
        lemma_run_append(c, e, body + (r + pp), che, chb + (chr + chpp));
        if let SOut::Ok(c1) = run(c, e, che) {
            let na = nos(k.fp.len());
            if !(run(c1, seg_a(k), na) is Ok) {
                // The footprint's replay fails at the call: so does the program with the stub.
                let tail = seg_f(k) + (seg_k(k, ks) + (r + (pp + cont2)));
                let z = nos(tail.len());
                assert(call_stub_k(k, ks) + cont2 =~= e + (seg_a(k) + tail));
                lemma_run_append(c, e, seg_a(k) + tail, che, na + z);
                lemma_run_append(c1, seg_a(k), tail, na, z);
                let chs3 = chp + (che + (na + z));
                lemma_run_append(init_cfg(), pre, call_stub_k(k, ks) + cont2, chp, che + (na + z));
                assert(failed(run(init_cfg(), pre + (call_stub_k(k, ks) + cont2), chs3)));
                assert(chs3.len() == pre.len() + call_stub_k(k, ks).len() + cont2.len());
            } else {
                lemma_run_append(c1, body, r + pp, chb, chr + chpp);
                if let SOut::Ok(c2) = run(c1, body, chb) {
                    lemma_run_append(c2, r, pp, chr, chpp);
                    lemma_seg_r(c2, ks, chr);
                    if run(run(c2, r, chr)->Ok_0, pp, chpp) is Ok {
                        lemma_proof_ok_k_r(k, body, ks, fresh, rs);
                        lemma_call_body_s_r(k, body, ks, ss, fresh, pv, rs, c, che, chb);
                        lemma_after_call_s(k, body, ks, ss, pv, c2, chr, chpp, chrs);
                        let c3 = run(run(c2, r, chr)->Ok_0, pp, chpp)->Ok_0;
                        let c4 = run(c3, rs_seg, chrs)->Ok_0;
                        lemma_run_append(c3, rs_seg, cont, chrs, chc);
                        lemma_run_append(c3, rs_seg, sg + cont, chrs, ns + chc);
                        lemma_run_append(c4, sg, cont, ns, chc);
                        assert(run(c3, cont2, chrs + (ns + chc)) == run(c3, rs_seg + cont, chrs
                            + chc));
                    }
                }
            }
        }
    }
    if body_fails {
        assert(failed(run(init_cfg(), pre + (cb + cont2), chs2)));
    }
}

/// **Stub soundness with `same(ret...)` keeps and static sources.** `theorem_stub_sound_s` for a
/// call whose root arguments (`rs`) hold the static's root pointer in every instance that reaches
/// the call, with the keeps' and the `same(ret...)` obligations over the runs in which they do: if
/// some instance of the program with `f`'s body fails (any slot), some instance of the program
/// with the stub, whose `same(ret...)` keeps copy the other keeps' tags, fails as Kani reports it.
pub proof fn theorem_stub_sound_s_r(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, ss: Seq<SItem>,
    fresh: bool, pv: ISet<nat>, rs: ISet<nat>, pre: Seq<Stmt>, cont: Seq<Stmt>, chs: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        keeps_wf(k, ks),
        sitems_wf(k, ks, ss),
        proof_ok_k_r(k, body, ks, fresh, rs),
        proof_ok_s_r(k, body, ks, ss, fresh, rs),
        body_unprot(body),
        stmts_ok(cont, pv),
        chs.len() == pre.len() + call_body_k(k, body, ks).len() + (seg_rs(ss) + cont).len(),
        failed(run(init_cfg(), pre + (call_body_k(k, body, ks) + (seg_rs(ss) + cont)), chs)),
        call_ok_all(k, fresh, pre),
        call_root_all(k, rs, pre),
    ensures
        exists|chs2: Seq<Ch>|
            chs2.len() == pre.len() + call_stub_k(k, ks).len() + (seg_rs(ss) + (seg_s(ks, ss)
                + cont)).len() && kani_fails(
                #[trigger] run(
                    init_cfg(),
                    pre + (call_stub_k(k, ks) + (seg_rs(ss) + (seg_s(ks, ss) + cont))),
                    chs2,
                ),
            ),
{
    let rs_seg = seg_rs(ss);
    let sg = seg_s(ks, ss);
    let cont2 = rs_seg + (sg + cont);
    assert(stmts_ok(cont2, pv)) by {
        assert forall|i: int| 0 <= i < cont2.len() implies stmt_ok(#[trigger] cont2[i], pv) by {
            if i < rs_seg.len() {
                assert(cont2[i] == rs_seg[i]);
            } else if i < rs_seg.len() + sg.len() {
                assert(cont2[i] == sg[i - rs_seg.len()]);
            } else {
                assert(cont2[i] == cont[i - rs_seg.len() - sg.len()]);
            }
        }
    }
    lemma_insert_same_r(k, body, ks, ss, fresh, pv, rs, pre, cont, chs);
    let bp = pre + (call_body_k(k, body, ks) + cont2);
    let sp = pre + (call_stub_k(k, ks) + cont2);
    if exists|chs2: Seq<Ch>| chs2.len() == pre.len() + call_body_k(k, body, ks).len() + cont2.len()
        && failed(#[trigger] run(init_cfg(), bp, chs2)) {
        let chs2 = choose|chs2: Seq<Ch>| chs2.len() == pre.len() + call_body_k(k, body, ks).len()
            + cont2.len() && failed(#[trigger] run(init_cfg(), bp, chs2));
        theorem_stub_sound_k_r(k, body, ks, fresh, pv, rs, pre, cont2, chs2);
    } else {
        let chs2 = choose|chs2: Seq<Ch>| chs2.len() == pre.len() + call_stub_k(k, ks).len()
            + cont2.len() && failed(#[trigger] run(init_cfg(), sp, chs2));
        lemma_kani_witness(sp, chs2);
    }
}

} // verus!
