// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! `frees` items in the stub theorem.
//!
//! `frees` items. A `frees` item at the tracked byte is a deallocation in the footprint's replay
//! (`seg_a`: a write, then the strong protectors' check). At a byte one covers, the proof lets the
//! body deallocate (elsewhere a deallocation in a proof of memory that existed at the call is
//! undecided): it checks the body's deallocations there (`proof_ok_d`) instead of failing them as
//! undecided. The theorem reduces such a body to one whose deallocations are writes (`dacc`):
//! where the body passes in the caller's instance (the obligation), the two run alike, and the
//! stub theorem applies to the reduced body.

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_stub::*;
use crate::watched_stub_keep::*;
use crate::watched_stub_rec::{agree_out, reads_none, reads_v, lemma_agree_step};

verus! {

// =============================================================================================
// Part 1. Deallocations the body may make (`frees` items)
// =============================================================================================

/// A deallocation as a write.
pub open spec fn dacc_st(st: Stmt) -> Stmt {
    match st {
        Stmt::Dealloc { v } => Stmt::Acc { v, wr: true },
        _ => st,
    }
}

pub open spec fn dacc(ss: Seq<Stmt>) -> Seq<Stmt> {
    Seq::new(ss.len(), |n: int| dacc_st(ss[n]))
}

/// Where a run passes, its deallocations as writes run alike (a deallocation is a write, then
/// a check).
pub proof fn lemma_dacc_run(c: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>)
    requires run(c, ss, chs) is Ok,
    ensures run(c, dacc(ss), chs) == run(c, ss, chs),
    decreases ss.len(),
{
    if ss.len() > 0 {
        assert(dacc(ss)[0] == dacc_st(ss[0]));
        assert(dacc(ss).drop_first() =~= dacc(ss.drop_first()));
        assert(sstep(c, dacc_st(ss[0]), chs[0]) == sstep(c, ss[0], chs[0]));
        lemma_dacc_run(sstep(c, ss[0], chs[0])->Ok_0, ss.drop_first(), chs.drop_first());
    }
}

/// The proof's view of the reduced body is the reduced view of the body with its deallocations
/// checked.
pub proof fn lemma_pbody_dacc(body: Seq<Stmt>, fresh: bool)
    ensures pbody(dacc(body), fresh) == dacc(pbody(body, true)),
{
    assert(pbody(dacc(body), fresh) =~= dacc(pbody(body, true)));
}

pub proof fn lemma_call_wf_dacc(k: Call, body: Seq<Stmt>, pv: ISet<nat>)
    requires call_wf(k, body, pv),
    ensures call_wf(k, dacc(body), pv),
{
    let db = dacc(body);
    assert forall|n: int, v: nat| 0 <= n < db.len() && #[trigger] st_writes(db[n], v) implies exists|
        j: int| 0 <= j < k.outs.len() && k.outs[j] == v by {
        assert(st_writes(body[n], v));
    }
    assert forall|n: int| 0 <= n < db.len() implies #[trigger] cv_ok(k, db[n]) by {
        assert(cv_ok(k, body[n]));
    }
}

pub proof fn lemma_prot_closed_dacc(body: Seq<Stmt>)
    requires prot_closed(body),
    ensures prot_closed(dacc(body)),
{
    let db = dacc(body);
    assert forall|i: int| 0 <= i < db.len() && (#[trigger] db[i] matches Stmt::Retag { g, .. })
        && db[i]->Retag_g.is_protected implies exists|j: int| #[trigger] ends_at(db, i, j) by {
        assert(db[i] == body[i]);
        let j = choose|j: int| #[trigger] ends_at(body, i, j);
        assert(db[j] == body[j]);
        assert forall|n: int| i < n < j implies !st_writes(#[trigger] db[n], db[i]->Retag_dst) by {
            assert(!st_writes(body[n], body[i]->Retag_dst));
        }
        assert(ends_at(db, i, j));
    }
}

/// One instance of the proof at a byte a `frees` item covers: the body may deallocate there,
/// so its deallocations are checked as the model's (a write, then the strong protectors).
pub open spec fn proof_inst_ok_d(k: Call, body: Seq<Stmt>, fresh: bool, c0: Cfg, che: Seq<Ch>,
    chb: Seq<Ch>) -> bool {
    match run(c0, seg_e(k), che) {
        SOut::Unsup => false,
        SOut::Ub(_) => true,
        SOut::Ok(c1) => match run(c1, seg_a(k), nos(k.fp.len())) {
            SOut::Unsup => false,
            SOut::Ub(_) => true,
            SOut::Ok(cs1) => match run(c1, pbody(body, true), chb) {
                SOut::Unsup => false,
                SOut::Ub(w) => !w,
                SOut::Ok(c2) => endcheck(c1.m, cs1.m, c2.m),
            },
        },
    }
}

pub open spec fn proof_ok_d(k: Call, body: Seq<Stmt>, fresh: bool) -> bool {
    forall|c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>| havoc_ok(k, c0, fresh) && che.len() == k.cv.len()
        && chb.len() == body.len() ==> #[trigger] proof_inst_ok_d(k, body, fresh, c0, che, chb)
}

/// The obligation gives, at every instance where the entry and the footprint are allowed: the
/// body's run, its deallocations checked, has no violation of either slot and is not
/// undecided, and the end check holds (`lemma_obligation_body`).
pub proof fn lemma_obligation_body_d(k: Call, body: Seq<Stmt>, fresh: bool, pv: ISet<nat>, c0: Cfg,
    che: Seq<Ch>, chb: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        proof_ok_d(k, body, fresh),
        havoc_ok(k, c0, fresh),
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
            assert(proof_inst_ok_d(k, body, fresh, proj_c(c0), chep, chbp));
        }
    }
}

/// The proof with the body's deallocations checked proves the footprint of the reduced body.
pub proof fn lemma_proof_ok_dacc(k: Call, body: Seq<Stmt>, fresh: bool, pv: ISet<nat>)
    requires call_wf(k, body, pv), proof_ok_d(k, body, fresh),
    ensures proof_ok(k, dacc(body), fresh),
{
    assert forall|c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>| havoc_ok(k, c0, fresh) && che.len()
        == k.cv.len() && chb.len() == dacc(body).len() implies #[trigger] proof_inst_ok(k, dacc(body),
        fresh, c0, che, chb) by {
        assert(proof_inst_ok_d(k, body, fresh, c0, che, chb));
        lemma_pbody_dacc(body, fresh);
        if let SOut::Ok(c1) = run(c0, seg_e(k), che) {
            if let SOut::Ok(cs1) = run(c1, seg_a(k), nos(k.fp.len())) {
                lemma_obligation_body_d(k, body, fresh, pv, c0, che, chb);
                lemma_dacc_run(c1, pbody(body, true), chb);
            }
        }
    }
}

/// In the caller's instance at the call, the body with its deallocations checked passes where
/// the footprint's replay does: the body and the reduced body run alike there.
pub proof fn lemma_call_dacc(k: Call, body: Seq<Stmt>, fresh: bool, pv: ISet<nat>, c: Cfg,
    che: Seq<Ch>, chb: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        proof_ok_d(k, body, fresh),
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
    lemma_obligation_body_d(k, body, fresh, pv, c0, che, chb);
    lemma_pbody(c1_0, body, true, chb);
    lemma_up_run(k, c1, c1_0, body, chb);
    lemma_dacc_run(c1, body, chb);
}

/// **Stub soundness with `frees` items, at a placement the proof covered.** As the stub
/// theorem, where the proof checks the body's deallocations at the byte (it lets them: a `frees`
/// item covers it) and the footprint's replay deallocates.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
pub proof fn theorem_stub_sound_d(k: Call, body: Seq<Stmt>, fresh: bool, pv: ISet<nat>,
    pre: Seq<Stmt>, cont: Seq<Stmt>, chs: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        proof_ok_d(k, body, fresh),
        prot_closed(body),
        stmts_ok(cont, pv),
        chs.len() == pre.len() + call_body(k, body).len() + cont.len(),
        failed(run(init_cfg(), pre + (call_body(k, body) + cont), chs)),
        run(init_cfg(), pre, chs.subrange(0, pre.len() as int)) is Ok ==> ({
            let c = run(init_cfg(), pre, chs.subrange(0, pre.len() as int))->Ok_0;
            args_known(k, c) && (fresh ==> (c.m.w is None && c.m.t is None))
        }),
    ensures
        exists|chs2: Seq<Ch>| chs2.len() == pre.len() + call_stub(k).len() + cont.len() && kani_fails(
            #[trigger] run(init_cfg(), pre + (call_stub(k) + cont), chs2)),
{
    let db = dacc(body);
    lemma_call_wf_dacc(k, body, pv);
    lemma_prot_closed_dacc(body);
    lemma_prot_closed(db);
    lemma_proof_ok_dacc(k, body, fresh, pv);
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
                lemma_call_dacc(k, body, fresh, pv, c, che, chb);
                assert(run(init_cfg(), pd, chs) == run(init_cfg(), pb, chs));
                theorem_stub_sound_same(k, db, fresh, pv, pre, cont, chs);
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
            theorem_stub_sound_same(k, db, fresh, pv, pre, cont, chs);
        }
    } else {
        assert(run(init_cfg(), pd, chs) == run(init_cfg(), pb, chs));
        theorem_stub_sound_same(k, db, fresh, pv, pre, cont, chs);
    }
}

} // verus!
