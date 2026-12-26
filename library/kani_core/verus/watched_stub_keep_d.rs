// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Keeps with `frees` items in the stub theorem (`theorem_stub_sound_k_d`). The proof checks the
//! body's deallocations at a byte a `frees` item covers (`proof_inst_ok_d`) and, on the same run
//! of the body, the keeps' checks at the return. As for `frees` alone, the theorem reduces such a
//! body to one whose deallocations are writes (`dacc`): the proof with the deallocations checked
//! is the keeps' proof of the reduced body (`lemma_proof_ok_dacc_k`), the two bodies run alike in
//! the caller's instance where the footprint's replay passes, and the keep theorem applies to the
//! reduced body. The stub's deallocation is in its replay (`seg_a`), before its keeps (`seg_k`),
//! as in the code, whose release of the saved `Box` at the stub's end makes no event.
//!
//! The same reduction gives the other combinations with `frees` items: with `same(ret...)` keeps
//! (`theorem_stub_sound_s_d`, ending in `theorem_stub_sound_s`), and with static sources too
//! (`theorem_stub_sound_k_d_r`, `theorem_stub_sound_s_d_r`, ending in `theorem_stub_sound_k_r` and
//! `theorem_stub_sound_s_r`), the obligations over the runs in which the root arguments hold the
//! static's root pointer.

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_stub::*;
use crate::watched_stub_keep::*;
use crate::watched_stub_frees::*;
use crate::watched_stub_same::*;
use crate::watched_stub_same_r::*;
use crate::watched_stub_static::*;

verus! {

/// One instance of the proof with keeps at a byte a `frees` item covers: the `frees` proof's
/// instance, and the keeps' checks at the return of the body with its deallocations checked.
pub open spec fn proof_inst_ok_k_d(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, fresh: bool, c0: Cfg,
    che: Seq<Ch>, chb: Seq<Ch>) -> bool {
    &&& proof_inst_ok_d(k, body, fresh, c0, che, chb)
    &&& match run(c0, seg_e(k), che) {
        SOut::Ok(c1) => match run(c1, seg_a(k), nos(k.fp.len())) {
            SOut::Ok(_) => match run(c1, pbody(body, true), chb) {
                SOut::Ok(c2) => keeps_ok(k, ks, c1, c2),
                _ => true,
            },
            _ => true,
        },
        _ => true,
    }
}

pub open spec fn proof_ok_k_d(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, fresh: bool) -> bool {
    forall|c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>| havoc_ok(k, c0, fresh) && che.len() == k.cv.len()
        && chb.len() == body.len() ==> #[trigger] proof_inst_ok_k_d(k, body, ks, fresh, c0, che, chb)
}

/// The keeps' proof with the deallocations checked gives the `frees` proof.
pub proof fn lemma_proof_ok_k_d(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, fresh: bool)
    requires
        proof_ok_k_d(k, body, ks, fresh),
    ensures
        proof_ok_d(k, body, fresh),
{
    assert forall|c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>| havoc_ok(k, c0, fresh) && che.len()
        == k.cv.len() && chb.len() == body.len() implies #[trigger] proof_inst_ok_d(k, body, fresh,
        c0, che, chb) by {
        assert(proof_inst_ok_k_d(k, body, ks, fresh, c0, che, chb));
    }
}

/// **The keeps' proof with the body's deallocations checked proves the keeps' footprint of the
/// reduced body.**
pub proof fn lemma_proof_ok_dacc_k(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, fresh: bool,
    pv: ISet<nat>)
    requires
        call_wf(k, body, pv),
        proof_ok_k_d(k, body, ks, fresh),
    ensures
        proof_ok_k(k, dacc(body), ks, fresh),
{
    lemma_proof_ok_k_d(k, body, ks, fresh);
    lemma_proof_ok_dacc(k, body, fresh, pv);
    let db = dacc(body);
    assert forall|c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>| havoc_ok(k, c0, fresh) && che.len()
        == k.cv.len() && chb.len() == db.len() implies #[trigger] proof_inst_ok_k(k, db, ks, fresh,
        c0, che, chb) by {
        assert(proof_inst_ok(k, db, fresh, c0, che, chb));
        assert(proof_inst_ok_k_d(k, body, ks, fresh, c0, che, chb));
        lemma_pbody_dacc(body, fresh);
        if let SOut::Ok(c1) = run(c0, seg_e(k), che) {
            if let SOut::Ok(_) = run(c1, seg_a(k), nos(k.fp.len())) {
                lemma_obligation_body_d(k, body, fresh, pv, c0, che, chb);
                lemma_dacc_run(c1, pbody(body, true), chb);
                assert(run(c1, pbody(db, fresh), chb) == run(c1, pbody(body, true), chb));
            }
        }
    }
}

/// **Stub soundness with keeps and `frees` items, at a placement the proof covered.** A program: a
/// prefix of the caller, a call of `f` whose footprint keeps pointers (`ks`) and frees arguments
/// (the footprint's replay deallocates), the rest of the caller. If `f`'s proof passed with the
/// body's deallocations checked at the byte and the keeps' checks (`proof_ok_k_d`), then whenever
/// some instance of the program with `f`'s body fails (any slot), some instance of the program
/// with the stub fails as Kani reports it.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
pub proof fn theorem_stub_sound_k_d(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, fresh: bool,
    pv: ISet<nat>, pre: Seq<Stmt>, cont: Seq<Stmt>, chs: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        keeps_wf(k, ks),
        proof_ok_k_d(k, body, ks, fresh),
        prot_closed(body),
        stmts_ok(cont, pv),
        chs.len() == pre.len() + call_body_k(k, body, ks).len() + cont.len(),
        failed(run(init_cfg(), pre + (call_body_k(k, body, ks) + cont), chs)),
        call_ok_all(k, fresh, pre),
    ensures
        exists|chs2: Seq<Ch>| chs2.len() == pre.len() + call_stub_k(k, ks).len() + cont.len()
            && kani_fails(#[trigger] run(init_cfg(), pre + (call_stub_k(k, ks) + cont), chs2)),
{
    let db = dacc(body);
    lemma_call_wf_dacc(k, body, pv);
    lemma_prot_closed_dacc(body);
    lemma_prot_closed(db);
    lemma_proof_ok_dacc_k(k, body, ks, fresh, pv);
    lemma_proof_ok_k_d(k, body, ks, fresh);
    let e = seg_e(k);
    let a = seg_a(k);
    let r = seg_r(ks);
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
    assert(call_body_k(k, body, ks) + cont =~= e + (body + (r + (p + cont))));
    assert(call_body_k(k, db, ks) + cont =~= e + (db + (r + (p + cont))));
    lemma_init_fixed();
    lemma_run_append(init_cfg(), pre, call_body_k(k, body, ks) + cont, chp, chr);
    lemma_run_append(init_cfg(), pre, call_body_k(k, db, ks) + cont, chp, chr);
    let pb = pre + (call_body_k(k, body, ks) + cont);
    let pd = pre + (call_body_k(k, db, ks) + cont);
    let ps = pre + (call_stub_k(k, ks) + cont);
    if let SOut::Ok(c) = run(init_cfg(), pre, chp) {
        lemma_run_inv(init_cfg(), pre, chp);
        lemma_run_append(c, e, body + (r + (p + cont)), che, chb + chq);
        lemma_run_append(c, e, db + (r + (p + cont)), che, chb + chq);
        if let SOut::Ok(c1) = run(c, e, che) {
            lemma_run_append(c1, body, r + (p + cont), chb, chq);
            lemma_run_append(c1, db, r + (p + cont), chb, chq);
            if run(c1, a, na) is Ok {
                lemma_call_dacc(k, body, fresh, pv, c, che, chb);
                assert(run(init_cfg(), pd, chs) == run(init_cfg(), pb, chs));
                theorem_stub_sound_k(k, db, ks, fresh, pv, pre, cont, chs);
            } else {
                // The stub's replay fails at the call.
                let rest = seg_f(k) + (seg_k(k, ks) + (r + (p + cont)));
                let z = nos(rest.len());
                assert(call_stub_k(k, ks) + cont =~= e + (a + rest));
                lemma_run_append(init_cfg(), pre, call_stub_k(k, ks) + cont, chp, che + (na + z));
                lemma_run_append(c, e, a + rest, che, na + z);
                lemma_run_append(c1, a, rest, na, z);
                assert(failed(run(init_cfg(), ps, chp + (che + (na + z)))));
                lemma_kani_witness(ps, chp + (che + (na + z)));
            }
        } else {
            assert(run(init_cfg(), pd, chs) == run(init_cfg(), pb, chs));
            theorem_stub_sound_k(k, db, ks, fresh, pv, pre, cont, chs);
        }
    } else {
        assert(run(init_cfg(), pd, chs) == run(init_cfg(), pb, chs));
        theorem_stub_sound_k(k, db, ks, fresh, pv, pre, cont, chs);
    }
}

// =============================================================================================
// `same(ret...)` keeps with `frees` items
// =============================================================================================

/// One instance of the `same(ret...)` checks at a byte a `frees` item covers: on the run of the
/// body with its deallocations checked.
pub open spec fn proof_inst_ok_s_d(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, ss: Seq<SItem>,
    c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>) -> bool {
    match run(c0, seg_e(k), che) {
        SOut::Ok(c1) => match run(c1, seg_a(k), nos(k.fp.len())) {
            SOut::Ok(_) => match run(c1, pbody(body, true), chb) {
                SOut::Ok(c2) => sames_ok(ks, ss, c2),
                _ => true,
            },
            _ => true,
        },
        _ => true,
    }
}

pub open spec fn proof_ok_s_d(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, ss: Seq<SItem>, fresh: bool)
    -> bool {
    forall|c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>| havoc_ok(k, c0, fresh) && che.len() == k.cv.len()
        && chb.len() == body.len() ==> #[trigger] proof_inst_ok_s_d(k, body, ks, ss, c0, che, chb)
}

/// The `same(ret...)` checks with the deallocations checked are those of the reduced body.
pub proof fn lemma_proof_ok_dacc_s(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, ss: Seq<SItem>,
    fresh: bool, pv: ISet<nat>)
    requires
        call_wf(k, body, pv),
        proof_ok_d(k, body, fresh),
        proof_ok_s_d(k, body, ks, ss, fresh),
    ensures
        proof_ok_s(k, dacc(body), ks, ss, fresh),
{
    let db = dacc(body);
    assert forall|c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>| havoc_ok(k, c0, fresh) && che.len()
        == k.cv.len() && chb.len() == db.len() implies #[trigger] proof_inst_ok_s(k, db, ks, ss, fresh,
        c0, che, chb) by {
        assert(proof_inst_ok_s_d(k, body, ks, ss, c0, che, chb));
        lemma_pbody_dacc(body, fresh);
        if let SOut::Ok(c1) = run(c0, seg_e(k), che) {
            if let SOut::Ok(_) = run(c1, seg_a(k), nos(k.fp.len())) {
                lemma_obligation_body_d(k, body, fresh, pv, c0, che, chb);
                lemma_dacc_run(c1, pbody(body, true), chb);
                assert(run(c1, pbody(db, fresh), chb) == run(c1, pbody(body, true), chb));
            }
        }
    }
}

/// **Stub soundness with `same(ret...)` keeps and `frees` items.** `theorem_stub_sound_s` for a
/// footprint that also frees arguments, with the keeps' and the `same(ret...)` checks on the run of
/// the body with its deallocations checked: the reduced body runs as the body does where the
/// footprint's replay passes, and `theorem_stub_sound_s` applies to it.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
pub proof fn theorem_stub_sound_s_d(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, ss: Seq<SItem>,
    fresh: bool, pv: ISet<nat>, pre: Seq<Stmt>, cont: Seq<Stmt>, chs: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        keeps_wf(k, ks),
        sitems_wf(k, ks, ss),
        proof_ok_k_d(k, body, ks, fresh),
        proof_ok_s_d(k, body, ks, ss, fresh),
        prot_closed(body),
        stmts_ok(cont, pv),
        chs.len() == pre.len() + call_body_k(k, body, ks).len() + (seg_rs(ss) + cont).len(),
        failed(run(init_cfg(), pre + (call_body_k(k, body, ks) + (seg_rs(ss) + cont)), chs)),
        call_ok_all(k, fresh, pre),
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
    let db = dacc(body);
    lemma_call_wf_dacc(k, body, pv);
    lemma_prot_closed_dacc(body);
    lemma_prot_closed(db);
    lemma_proof_ok_dacc_k(k, body, ks, fresh, pv);
    lemma_proof_ok_k_d(k, body, ks, fresh);
    lemma_proof_ok_dacc_s(k, body, ks, ss, fresh, pv);
    let cs = seg_rs(ss) + cont;
    let cont2 = seg_rs(ss) + (seg_s(ks, ss) + cont);
    let e = seg_e(k);
    let a = seg_a(k);
    let r = seg_r(ks);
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
    assert(call_body_k(k, body, ks) + cs =~= e + (body + (r + (p + cs))));
    assert(call_body_k(k, db, ks) + cs =~= e + (db + (r + (p + cs))));
    lemma_init_fixed();
    lemma_run_append(init_cfg(), pre, call_body_k(k, body, ks) + cs, chp, chr);
    lemma_run_append(init_cfg(), pre, call_body_k(k, db, ks) + cs, chp, chr);
    let pb = pre + (call_body_k(k, body, ks) + cs);
    let pd = pre + (call_body_k(k, db, ks) + cs);
    let ps = pre + (call_stub_k(k, ks) + cont2);
    if let SOut::Ok(c) = run(init_cfg(), pre, chp) {
        lemma_run_inv(init_cfg(), pre, chp);
        lemma_run_append(c, e, body + (r + (p + cs)), che, chb + chq);
        lemma_run_append(c, e, db + (r + (p + cs)), che, chb + chq);
        if let SOut::Ok(c1) = run(c, e, che) {
            lemma_run_append(c1, body, r + (p + cs), chb, chq);
            lemma_run_append(c1, db, r + (p + cs), chb, chq);
            if run(c1, a, na) is Ok {
                lemma_call_dacc(k, body, fresh, pv, c, che, chb);
                assert(run(init_cfg(), pd, chs) == run(init_cfg(), pb, chs));
                theorem_stub_sound_s(k, db, ks, ss, fresh, pv, pre, cont, chs);
            } else {
                // The stub's replay fails at the call.
                let rest = seg_f(k) + (seg_k(k, ks) + (r + (p + cont2)));
                let z = nos(rest.len());
                assert(call_stub_k(k, ks) + cont2 =~= e + (a + rest));
                lemma_run_append(init_cfg(), pre, call_stub_k(k, ks) + cont2, chp, che + (na + z));
                lemma_run_append(c, e, a + rest, che, na + z);
                lemma_run_append(c1, a, rest, na, z);
                assert(failed(run(init_cfg(), ps, chp + (che + (na + z)))));
                lemma_kani_witness(ps, chp + (che + (na + z)));
            }
        } else {
            assert(run(init_cfg(), pd, chs) == run(init_cfg(), pb, chs));
            theorem_stub_sound_s(k, db, ks, ss, fresh, pv, pre, cont, chs);
        }
    } else {
        assert(run(init_cfg(), pd, chs) == run(init_cfg(), pb, chs));
        theorem_stub_sound_s(k, db, ks, ss, fresh, pv, pre, cont, chs);
    }
}

// =============================================================================================
// With static sources too
// =============================================================================================

/// `proof_ok_k_d` over the runs in which the root arguments hold the root's pointer.
pub open spec fn proof_ok_k_d_r(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, fresh: bool,
    rs: ISet<nat>) -> bool {
    forall|c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>|
        havoc_ok(k, c0, fresh) && havoc_root(k, c0, rs) && che.len() == k.cv.len() && chb.len()
            == body.len() ==> #[trigger] proof_inst_ok_k_d(k, body, ks, fresh, c0, che, chb)
}

/// `proof_ok_s_d` over the runs in which the root arguments hold the root's pointer.
pub open spec fn proof_ok_s_d_r(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, ss: Seq<SItem>, fresh: bool,
    rs: ISet<nat>) -> bool {
    forall|c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>|
        havoc_ok(k, c0, fresh) && havoc_root(k, c0, rs) && che.len() == k.cv.len() && chb.len()
            == body.len() ==> #[trigger] proof_inst_ok_s_d(k, body, ks, ss, c0, che, chb)
}

pub proof fn lemma_proof_ok_k_d_r(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, fresh: bool,
    rs: ISet<nat>)
    requires
        proof_ok_k_d_r(k, body, ks, fresh, rs),
    ensures
        proof_ok_d_r(k, body, fresh, rs),
{
    assert forall|c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>| havoc_ok(k, c0, fresh) && havoc_root(k, c0, rs)
        && che.len() == k.cv.len() && chb.len() == body.len() implies #[trigger] proof_inst_ok_d(k,
        body, fresh, c0, che, chb) by {
        assert(proof_inst_ok_k_d(k, body, ks, fresh, c0, che, chb));
    }
}

/// The keeps' proof with the deallocations checked, over those runs, is the keeps' proof of the
/// reduced body over them.
pub proof fn lemma_proof_ok_dacc_k_r(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, fresh: bool,
    pv: ISet<nat>, rs: ISet<nat>)
    requires
        call_wf(k, body, pv),
        proof_ok_k_d_r(k, body, ks, fresh, rs),
    ensures
        proof_ok_k_r(k, dacc(body), ks, fresh, rs),
{
    lemma_proof_ok_k_d_r(k, body, ks, fresh, rs);
    lemma_proof_ok_dacc_r(k, body, fresh, pv, rs);
    let db = dacc(body);
    assert forall|c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>| havoc_ok(k, c0, fresh) && havoc_root(k, c0, rs)
        && che.len() == k.cv.len() && chb.len() == db.len() implies #[trigger] proof_inst_ok_k(k, db,
        ks, fresh, c0, che, chb) by {
        assert(proof_inst_ok(k, db, fresh, c0, che, chb));
        assert(proof_inst_ok_k_d(k, body, ks, fresh, c0, che, chb));
        lemma_pbody_dacc(body, fresh);
        if let SOut::Ok(c1) = run(c0, seg_e(k), che) {
            if let SOut::Ok(_) = run(c1, seg_a(k), nos(k.fp.len())) {
                lemma_obligation_body_d_r(k, body, fresh, pv, rs, c0, che, chb);
                lemma_dacc_run(c1, pbody(body, true), chb);
                assert(run(c1, pbody(db, fresh), chb) == run(c1, pbody(body, true), chb));
            }
        }
    }
}

/// The `same(ret...)` checks with the deallocations checked, over those runs, are the reduced
/// body's over them.
pub proof fn lemma_proof_ok_dacc_s_r(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, ss: Seq<SItem>,
    fresh: bool, pv: ISet<nat>, rs: ISet<nat>)
    requires
        call_wf(k, body, pv),
        proof_ok_d_r(k, body, fresh, rs),
        proof_ok_s_d_r(k, body, ks, ss, fresh, rs),
    ensures
        proof_ok_s_r(k, dacc(body), ks, ss, fresh, rs),
{
    let db = dacc(body);
    assert forall|c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>| havoc_ok(k, c0, fresh) && havoc_root(k, c0, rs)
        && che.len() == k.cv.len() && chb.len() == db.len() implies #[trigger] proof_inst_ok_s(k, db,
        ks, ss, fresh, c0, che, chb) by {
        assert(proof_inst_ok_s_d(k, body, ks, ss, c0, che, chb));
        lemma_pbody_dacc(body, fresh);
        if let SOut::Ok(c1) = run(c0, seg_e(k), che) {
            if let SOut::Ok(_) = run(c1, seg_a(k), nos(k.fp.len())) {
                lemma_obligation_body_d_r(k, body, fresh, pv, rs, c0, che, chb);
                lemma_dacc_run(c1, pbody(body, true), chb);
                assert(run(c1, pbody(db, fresh), chb) == run(c1, pbody(body, true), chb));
            }
        }
    }
}

/// **Stub soundness with keeps, `frees` items and static sources.** `theorem_stub_sound_k_d` for
/// a call whose root arguments (`rs`) hold the static's root pointer in every instance that
/// reaches the call, with its obligation over the runs in which they do.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
pub proof fn theorem_stub_sound_k_d_r(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, fresh: bool,
    pv: ISet<nat>, rs: ISet<nat>, pre: Seq<Stmt>, cont: Seq<Stmt>, chs: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        keeps_wf(k, ks),
        proof_ok_k_d_r(k, body, ks, fresh, rs),
        prot_closed(body),
        stmts_ok(cont, pv),
        chs.len() == pre.len() + call_body_k(k, body, ks).len() + cont.len(),
        failed(run(init_cfg(), pre + (call_body_k(k, body, ks) + cont), chs)),
        call_ok_all(k, fresh, pre),
        call_root_all(k, rs, pre),
    ensures
        exists|chs2: Seq<Ch>| chs2.len() == pre.len() + call_stub_k(k, ks).len() + cont.len()
            && kani_fails(#[trigger] run(init_cfg(), pre + (call_stub_k(k, ks) + cont), chs2)),
{
    let db = dacc(body);
    lemma_call_wf_dacc(k, body, pv);
    lemma_prot_closed_dacc(body);
    lemma_prot_closed(db);
    lemma_proof_ok_dacc_k_r(k, body, ks, fresh, pv, rs);
    lemma_proof_ok_k_d_r(k, body, ks, fresh, rs);
    let e = seg_e(k);
    let a = seg_a(k);
    let r = seg_r(ks);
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
    assert(call_body_k(k, body, ks) + cont =~= e + (body + (r + (p + cont))));
    assert(call_body_k(k, db, ks) + cont =~= e + (db + (r + (p + cont))));
    lemma_init_fixed();
    lemma_run_append(init_cfg(), pre, call_body_k(k, body, ks) + cont, chp, chr);
    lemma_run_append(init_cfg(), pre, call_body_k(k, db, ks) + cont, chp, chr);
    let pb = pre + (call_body_k(k, body, ks) + cont);
    let pd = pre + (call_body_k(k, db, ks) + cont);
    let ps = pre + (call_stub_k(k, ks) + cont);
    if let SOut::Ok(c) = run(init_cfg(), pre, chp) {
        lemma_run_inv(init_cfg(), pre, chp);
        assert(havoc_root(k, c, rs));
        lemma_run_append(c, e, body + (r + (p + cont)), che, chb + chq);
        lemma_run_append(c, e, db + (r + (p + cont)), che, chb + chq);
        if let SOut::Ok(c1) = run(c, e, che) {
            lemma_run_append(c1, body, r + (p + cont), chb, chq);
            lemma_run_append(c1, db, r + (p + cont), chb, chq);
            if run(c1, a, na) is Ok {
                lemma_call_dacc_r(k, body, fresh, pv, rs, c, che, chb);
                assert(run(init_cfg(), pd, chs) == run(init_cfg(), pb, chs));
                theorem_stub_sound_k_r(k, db, ks, fresh, pv, rs, pre, cont, chs);
            } else {
                // The stub's replay fails at the call.
                let rest = seg_f(k) + (seg_k(k, ks) + (r + (p + cont)));
                let z = nos(rest.len());
                assert(call_stub_k(k, ks) + cont =~= e + (a + rest));
                lemma_run_append(init_cfg(), pre, call_stub_k(k, ks) + cont, chp, che + (na + z));
                lemma_run_append(c, e, a + rest, che, na + z);
                lemma_run_append(c1, a, rest, na, z);
                assert(failed(run(init_cfg(), ps, chp + (che + (na + z)))));
                lemma_kani_witness(ps, chp + (che + (na + z)));
            }
        } else {
            assert(run(init_cfg(), pd, chs) == run(init_cfg(), pb, chs));
            theorem_stub_sound_k_r(k, db, ks, fresh, pv, rs, pre, cont, chs);
        }
    } else {
        assert(run(init_cfg(), pd, chs) == run(init_cfg(), pb, chs));
        theorem_stub_sound_k_r(k, db, ks, fresh, pv, rs, pre, cont, chs);
    }
}

/// **Stub soundness with `same(ret...)` keeps, `frees` items and static sources.**
/// `theorem_stub_sound_s_d` for a call whose root arguments (`rs`) hold the static's root pointer
/// in every instance that reaches the call, with its obligations over the runs in which they do.
#[verifier::spinoff_prover]
#[verifier::rlimit(30)]
pub proof fn theorem_stub_sound_s_d_r(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, ss: Seq<SItem>,
    fresh: bool, pv: ISet<nat>, rs: ISet<nat>, pre: Seq<Stmt>, cont: Seq<Stmt>, chs: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        keeps_wf(k, ks),
        sitems_wf(k, ks, ss),
        proof_ok_k_d_r(k, body, ks, fresh, rs),
        proof_ok_s_d_r(k, body, ks, ss, fresh, rs),
        prot_closed(body),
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
    let db = dacc(body);
    lemma_call_wf_dacc(k, body, pv);
    lemma_prot_closed_dacc(body);
    lemma_prot_closed(db);
    lemma_proof_ok_dacc_k_r(k, body, ks, fresh, pv, rs);
    lemma_proof_ok_k_d_r(k, body, ks, fresh, rs);
    lemma_proof_ok_dacc_s_r(k, body, ks, ss, fresh, pv, rs);
    let cs = seg_rs(ss) + cont;
    let cont2 = seg_rs(ss) + (seg_s(ks, ss) + cont);
    let e = seg_e(k);
    let a = seg_a(k);
    let r = seg_r(ks);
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
    assert(call_body_k(k, body, ks) + cs =~= e + (body + (r + (p + cs))));
    assert(call_body_k(k, db, ks) + cs =~= e + (db + (r + (p + cs))));
    lemma_init_fixed();
    lemma_run_append(init_cfg(), pre, call_body_k(k, body, ks) + cs, chp, chr);
    lemma_run_append(init_cfg(), pre, call_body_k(k, db, ks) + cs, chp, chr);
    let pb = pre + (call_body_k(k, body, ks) + cs);
    let pd = pre + (call_body_k(k, db, ks) + cs);
    let ps = pre + (call_stub_k(k, ks) + cont2);
    if let SOut::Ok(c) = run(init_cfg(), pre, chp) {
        lemma_run_inv(init_cfg(), pre, chp);
        assert(havoc_root(k, c, rs));
        lemma_run_append(c, e, body + (r + (p + cs)), che, chb + chq);
        lemma_run_append(c, e, db + (r + (p + cs)), che, chb + chq);
        if let SOut::Ok(c1) = run(c, e, che) {
            lemma_run_append(c1, body, r + (p + cs), chb, chq);
            lemma_run_append(c1, db, r + (p + cs), chb, chq);
            if run(c1, a, na) is Ok {
                lemma_call_dacc_r(k, body, fresh, pv, rs, c, che, chb);
                assert(run(init_cfg(), pd, chs) == run(init_cfg(), pb, chs));
                theorem_stub_sound_s_r(k, db, ks, ss, fresh, pv, rs, pre, cont, chs);
            } else {
                // The stub's replay fails at the call.
                let rest = seg_f(k) + (seg_k(k, ks) + (r + (p + cont2)));
                let z = nos(rest.len());
                assert(call_stub_k(k, ks) + cont2 =~= e + (a + rest));
                lemma_run_append(init_cfg(), pre, call_stub_k(k, ks) + cont2, chp, che + (na + z));
                lemma_run_append(c, e, a + rest, che, na + z);
                lemma_run_append(c1, a, rest, na, z);
                assert(failed(run(init_cfg(), ps, chp + (che + (na + z)))));
                lemma_kani_witness(ps, chp + (che + (na + z)));
            }
        } else {
            assert(run(init_cfg(), pd, chs) == run(init_cfg(), pb, chs));
            theorem_stub_sound_s_r(k, db, ks, ss, fresh, pv, rs, pre, cont, chs);
        }
    } else {
        assert(run(init_cfg(), pd, chs) == run(init_cfg(), pb, chs));
        theorem_stub_sound_s_r(k, db, ks, ss, fresh, pv, rs, pre, cont, chs);
    }
}

} // verus!
