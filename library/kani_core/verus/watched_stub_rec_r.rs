// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Static sources with recursion. A static item of a footprint accesses the static's bytes
//! through its root tag; the model passes the root's pointer as a raw argument of the call
//! (`havoc_root`), and each frame's obligation is over the runs in which its own root arguments
//! hold it (`proof_ok_r`). Inside the proof of a frame that recurses, an inner call is the inner
//! stub, whose static items reach the static by its name: in the model, the segment before the
//! inner call ends with the `Root`s that give the inner root arguments the root's pointer
//! (`pre_roots`, `lemma_pre_roots_seg`). The recursion theorem replaces an inner stub by the inner
//! body inside an instance of the outer proof: the inner call's state has its root arguments
//! holding the root's pointer, so the inner obligation applies there, and the outer obligation is
//! used only at instances the outer proof covers (`theorem_rec_treen_r`). With keeps, the same for
//! the keep theorem's obligation (`proof_ok_k_r`, `theorem_rec_treen_k_r`).

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_stub::*;
use crate::watched_stub::{rel, lemma_sim_run};
use crate::watched_stub_own_call::{seg_g, call_stub_g, cont_fin, sim_fin, lemma_sim_run_fin,
    lemma_seg_g, lemma_pbody_add, lemma_pbody_call, lemma_pbody_twice, lemma_call_wf_pbody,
    lemma_prot_closed_pbody, lemma_stmts_ok_pbody, lemma_pbody_run, lemma_no_retag_pbody};
use crate::watched_stub_static::{root_ptr, havoc_root, proof_ok_r, lemma_call_same_r,
    lemma_obligation_body_r};
use crate::watched_stub_n::{ufr, uf, sfr, spfx, rep_ok, nested_ok, lemma_spfx_sfr};
use crate::watched_stub_keep::*;
use crate::watched_stub_rec::{dt_rel, dt_fin, dout, lemma_dt_run, drop_t_p};
use crate::watched_stub_own_call::{p_plain, lemma_pbody_plain, lemma_segs_plain, lemma_p_plain_add};
use crate::watched_stub_loop_end::kept_known;
use crate::watched_stub_static::{proof_ok_k_r, lemma_proof_ok_k_r, lemma_call_body_k_r};
use crate::watched_stub_rec_k::{call_stub_gk, krel, cont_fin_k, lemma_tail_fin_rel, lemma_tail_fin_dt,
    lemma_krel_endcheck, lemma_krel_keeps, keeps_known_runs, lemma_pbody_call_k, ufr_k, uf_k, sfr_k,
    spfx_k, rep_ok_k, nested_ok_k, lemma_spfx_sfr_k};

verus! {

/// After `s`, from any state, the root arguments `rs` of the call `k` hold the root's pointer.
pub open spec fn pre_roots(k: Call, rs: ISet<nat>, s: Seq<Stmt>) -> bool {
    forall|c: Cfg, ch: Seq<Ch>|
        ch.len() == s.len() && #[trigger] run(c, s, ch) is Ok ==> havoc_root(
            k,
            run(c, s, ch)->Ok_0,
            rs,
        )
}

/// Every statement is a `Root`.
pub open spec fn all_roots(rts: Seq<Stmt>) -> bool {
    forall|n: int| 0 <= n < rts.len() ==> #[trigger] rts[n] is Root
}

/// Some `Root` of `rts` writes `v`.
pub open spec fn roots_has(rts: Seq<Stmt>, v: nat) -> bool {
    exists|n: int| 0 <= n < rts.len() && #[trigger] rts[n] == (Stmt::Root { dst: v })
}

/// The arguments `rs` of the call `k` are raw, and a `Root` of `rts` writes each one's variable.
pub open spec fn roots_cover(k: Call, rs: ISet<nat>, rts: Seq<Stmt>) -> bool {
    forall|i: int|
        0 <= i < k.cv.len() && rs.contains(i as nat) ==> (#[trigger] k.entry[i]) is Raw
            && roots_has(rts, k.cv[i])
}

/// `Root`s always run, and leave the root's pointer in the variables they write.
proof fn lemma_roots_run(c: Cfg, rts: Seq<Stmt>, ch: Seq<Ch>)
    requires
        all_roots(rts),
    ensures
        run(c, rts, ch) is Ok,
        forall|v: nat| #[trigger] get(run(c, rts, ch)->Ok_0.env, v) == if roots_has(rts, v) {
            root_ptr()
        } else {
            get(c.env, v)
        },
    decreases rts.len(),
{
    if rts.len() > 0 {
        assert(rts[0] is Root);
        let d = rts[0]->Root_dst;
        let c2 = set(c, d, root_ptr());
        assert(sstep(c, rts[0], ch[0]) == SOut::Ok(c2));
        let rest = rts.drop_first();
        assert forall|n: int| 0 <= n < rest.len() implies #[trigger] rest[n] is Root by {
            assert(rest[n] == rts[n + 1]);
        }
        lemma_roots_run(c2, rest, ch.drop_first());
        assert forall|v: nat| #[trigger] get(run(c, rts, ch)->Ok_0.env, v) == if roots_has(rts, v) {
            root_ptr()
        } else {
            get(c.env, v)
        } by {
            if roots_has(rest, v) {
                let m = choose|m: int| 0 <= m < rest.len() && #[trigger] rest[m] == (Stmt::Root {
                    dst: v,
                });
                assert(rts[m + 1] == rest[m]);
                assert(roots_has(rts, v));
            } else if v == d {
                assert(rts[0] == (Stmt::Root { dst: v }));
                assert(roots_has(rts, v));
            } else if roots_has(rts, v) {
                let n = choose|n: int| 0 <= n < rts.len() && #[trigger] rts[n] == (Stmt::Root {
                    dst: v,
                });
                assert(n != 0);
                assert(rest[n - 1] == rts[n]);
                assert(roots_has(rest, v));
            }
        }
    }
}

/// A segment that ends with `Root`s for the root arguments gives them the root's pointer, whatever
/// the state it starts from: `pre_roots` holds of the segment before a call with root arguments.
pub proof fn lemma_pre_roots_seg(k: Call, rs: ISet<nat>, s0: Seq<Stmt>, rts: Seq<Stmt>, f: bool)
    requires
        all_roots(rts),
        roots_cover(k, rs, rts),
    ensures
        pre_roots(k, rs, pbody(s0 + rts, f)),
{
    lemma_pbody_add(s0, rts, f);
    assert(pbody(rts, f) =~= rts) by {
        assert forall|n: int| 0 <= n < rts.len() implies #[trigger] pbody(rts, f)[n] == rts[n] by {
            assert(rts[n] is Root);
        }
    }
    let ps = pbody(s0, f);
    let s = pbody(s0 + rts, f);
    assert(s == ps + rts);
    assert forall|c: Cfg, ch: Seq<Ch>| ch.len() == s.len() && #[trigger] run(c, s, ch) is Ok
        implies havoc_root(k, run(c, s, ch)->Ok_0, rs) by {
        let ch1 = ch.subrange(0, ps.len() as int);
        let ch2 = ch.subrange(ps.len() as int, ch.len() as int);
        assert(ch =~= ch1 + ch2);
        lemma_run_append(c, ps, rts, ch1, ch2);
        let c1 = run(c, ps, ch1)->Ok_0;
        lemma_roots_run(c1, rts, ch2);
        assert forall|i: int| 0 <= i < k.cv.len() && rs.contains(i as nat) implies (
        #[trigger] k.entry[i]) is Raw && get(run(c, s, ch)->Ok_0.env, k.cv[i]) == root_ptr() by {
            assert(roots_has(rts, k.cv[i]));
        }
    }
}

/// The root arguments hold the root's pointer after `a + s` when they do after `s`.
pub proof fn lemma_pre_roots_append(k: Call, rs: ISet<nat>, a: Seq<Stmt>, s: Seq<Stmt>)
    requires
        pre_roots(k, rs, s),
    ensures
        pre_roots(k, rs, a + s),
{
    assert forall|c: Cfg, ch: Seq<Ch>| ch.len() == (a + s).len() && #[trigger] run(c, a + s, ch)
        is Ok implies havoc_root(k, run(c, a + s, ch)->Ok_0, rs) by {
        let ch1 = ch.subrange(0, a.len() as int);
        let ch2 = ch.subrange(a.len() as int, ch.len() as int);
        assert(ch =~= ch1 + ch2);
        lemma_run_append(c, a, s, ch1, ch2);
        let c1 = run(c, a, ch1)->Ok_0;
        assert(run(c1, s, ch2) is Ok);
    }
}

/// `theorem_call_cont_fin` for a call with root arguments.
pub proof fn theorem_call_cont_fin_r(k: Call, body: Seq<Stmt>, fresh: bool, pv: ISet<nat>,
    rs: ISet<nat>, c: Cfg, cont: Seq<Stmt>, chs: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        proof_ok_r(k, body, fresh, rs),
        havoc_root(k, c, rs),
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
        lemma_call_same_r(k, body, fresh, pv, rs, c, che, chb, chp, chz);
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

/// The obligation of the body over the runs with the root's pointer gives it for the body as an
/// outer proof runs it.
pub proof fn lemma_proof_ok_pbody_r(k: Call, b: Seq<Stmt>, fo: bool, fi: bool, rs: ISet<nat>)
    requires
        proof_ok_r(k, b, fi, rs),
        fi ==> fo,
    ensures
        proof_ok_r(k, pbody(b, fo), fi, rs),
{
    lemma_pbody_twice(b, fo, fi);
    assert forall|c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>| havoc_ok(k, c0, fi) && havoc_root(k, c0, rs)
        && che.len() == k.cv.len() && chb.len() == pbody(b, fo).len() implies #[trigger] proof_inst_ok(
        k, pbody(b, fo), fi, c0, che, chb) by {
        assert(proof_inst_ok(k, b, fi, c0, che, chb));
    }
}

/// `lemma_nested_inst` for root arguments: the outer instance has its root arguments holding the
/// root's pointer, and the segment before the inner call gives the inner ones the root's pointer.
#[verifier::spinoff_prover]
pub proof fn lemma_nested_inst_r(ko: Call, rso: ISet<nat>, ki: Call, rsi: ISet<nat>,
    body_i: Seq<Stmt>, fi: bool, fo: bool, pv: ISet<nat>, pvo: ISet<nat>, pre: Seq<Stmt>,
    cont: Seq<Stmt>, c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>)
    requires
        call_wf(ki, pbody(body_i, fo), pv),
        proof_ok_r(ki, pbody(body_i, fo), fi, rsi),
        body_unprot(pbody(body_i, fo)),
        stmts_ok(pbody(cont, fo), pv),
        fi ==> fo,
        fi ==> (no_retag(seg_e(ko)) && no_retag(pre)),
        call_wf(ko, pre + (call_stub_g(ki) + cont), pvo),
        proof_ok_r(ko, pre + (call_stub_g(ki) + cont), fo, rso),
        pbody(pre + (call_body(ki, body_i) + cont), fo) == pbody(pre, fo) + (call_body(ki, pbody(
            body_i, fo)) + pbody(cont, fo)),
        pbody(pre + (call_stub_g(ki) + cont), fo) == pbody(pre, fo) + (call_stub_g(ki) + pbody(cont,
            fo)),
        havoc_ok(ko, c0, fo),
        havoc_root(ko, c0, rso),
        pre_roots(ki, rsi, pbody(pre, fo)),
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
                lemma_obligation_body_r(ko, bs, fo, pvo, rso, c0, che, chs);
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
                assert(havoc_root(ki, c, rsi));
                theorem_call_cont_fin_r(ki, bi, fi, pv, rsi, c, cc, chr);
                let chr2 = choose|r: Seq<Ch>| #[trigger] cont_fin(ki, bi, pv, c, cc, chr, r);
                let chs = chp + chr2;
                lemma_run_append(c1, pp, call_stub_g(ki) + cc, chp, chr2);
                assert(chs.len() == nbs);
                lemma_obligation_body_r(ko, bs, fo, pvo, rso, c0, che, chs);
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

/// **A footprint stub with static sources inside the call of a footprint proof's target.**
/// `theorem_nested` with each proof's obligation over the runs in which its root arguments hold the
/// root's pointer: if the segment before the inner call gives the inner root arguments the root's
/// pointer (`pre_roots`), the outer obligation holds for the outer body with the inner body.
pub proof fn theorem_nested_r(ko: Call, rso: ISet<nat>, ki: Call, rsi: ISet<nat>, body_i: Seq<Stmt>,
    fi: bool, fo: bool, pv: ISet<nat>, pvo: ISet<nat>, pre: Seq<Stmt>, cont: Seq<Stmt>)
    requires
        call_wf(ki, body_i, pv),
        crate::watched_stub::no_frees(ki),
        proof_ok_r(ki, body_i, fi, rsi),
        prot_closed(body_i),
        stmts_ok(cont, pv),
        fi ==> fo,
        fi ==> (no_retag(seg_e(ko)) && no_retag(pre)),
        call_wf(ko, pre + (call_stub_g(ki) + cont), pvo),
        proof_ok_r(ko, pre + (call_stub_g(ki) + cont), fo, rso),
        pre_roots(ki, rsi, pbody(pre, fo)),
    ensures proof_ok_r(ko, pre + (call_body(ki, body_i) + cont), fo, rso),
{
    let bs = pre + (call_stub_g(ki) + cont);
    let bb = pre + (call_body(ki, body_i) + cont);
    let bi = pbody(body_i, fo);
    let pp = pbody(pre, fo);
    let cc = pbody(cont, fo);
    lemma_pbody_call(ki, body_i, pre, cont, fo);
    lemma_call_wf_pbody(ki, body_i, pv, fo);
    lemma_proof_ok_pbody_r(ki, body_i, fo, fi, rsi);
    lemma_prot_closed_pbody(body_i, fo);
    lemma_prot_closed(bi);
    lemma_stmts_ok_pbody(cont, pv, fo);
    assert(bb.len() == bs.len() + body_i.len() + seg_e(ki).len() + seg_p(ki).len() - seg_g(ki).len()
        - call_stub(ki).len()) by {
        lemma_pbody_twice(body_i, fo, fo);
    }
    assert forall|c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>| havoc_ok(ko, c0, fo) && havoc_root(ko, c0, rso)
        && che.len() == ko.cv.len() && chb.len() == bb.len() implies #[trigger] proof_inst_ok(ko, bb,
        fo, c0, che, chb) by {
        lemma_nested_inst_r(ko, rso, ki, rsi, body_i, fi, fo, pv, pvo, pre, cont, c0, che, chb);
    }
}

/// `rep_ok` with the inner call's root arguments: the segment before the call gives them the root's
/// pointer, whatever the state it starts from (`lemma_pre_roots_seg`).
pub open spec fn rep_ok_r(kf: spec_fn(nat) -> Call, kids: spec_fn(nat) -> Seq<nat>, segs: spec_fn(nat)
    -> Seq<Seq<Stmt>>, base: spec_fn(nat) -> Seq<Stmt>, leaf: spec_fn(nat) -> bool, fr: spec_fn(nat)
    -> bool, pv: spec_fn(nat) -> ISet<nat>, pvo: spec_fn(nat) -> ISet<nat>, rsf: spec_fn(nat)
    -> ISet<nat>, p: nat, i: nat, e: nat) -> bool {
    let c = kids(p)[i as int];
    &&& rep_ok(kf, kids, segs, base, leaf, fr, pv, pvo, p, i, e)
    &&& pre_roots(kf(c), rsf(c), pbody(segs(p)[i as int], fr(p)))
}

pub open spec fn leveln_ok_r(kf: spec_fn(nat) -> Call, kids: spec_fn(nat) -> Seq<nat>, segs: spec_fn(
    nat) -> Seq<Seq<Stmt>>, base: spec_fn(nat) -> Seq<Stmt>, leaf: spec_fn(nat) -> bool, fr: spec_fn(
    nat) -> bool, pv: spec_fn(nat) -> ISet<nat>, pvo: spec_fn(nat) -> ISet<nat>, rsf: spec_fn(nat)
    -> ISet<nat>, p: nat, e: nat) -> bool {
    forall|i: nat| i < kids(p).len() ==> #[trigger] rep_ok_r(kf, kids, segs, base, leaf, fr, pv, pvo,
        rsf, p, i, e)
}

/// `lemma_rep_n` with each frame's obligation over the runs in which its root arguments hold the
/// root's pointer.
#[verifier::spinoff_prover]
pub proof fn lemma_rep_n_r(kf: spec_fn(nat) -> Call, kids: spec_fn(nat) -> Seq<nat>, segs: spec_fn(nat)
    -> Seq<Seq<Stmt>>, base: spec_fn(nat) -> Seq<Stmt>, leaf: spec_fn(nat) -> bool, fr: spec_fn(nat)
    -> bool, pv: spec_fn(nat) -> ISet<nat>, pvo: spec_fn(nat) -> ISet<nat>, rsf: spec_fn(nat)
    -> ISet<nat>, p: nat, i: nat, e: nat)
    requires
        i <= kids(p).len(),
        proof_ok_r(kf(p), sfr(kf, kids, segs, p, 0), fr(p), rsf(p)),
        forall|j: nat| i <= j < kids(p).len() ==> #[trigger] proof_ok_r(kf(kids(p)[j as int]), uf(kf,
            kids, segs, base, leaf, kids(p)[j as int], e), fr(kids(p)[j as int]), rsf(kids(p)[j
            as int])),
        forall|j: nat| i <= j < kids(p).len() ==> #[trigger] rep_ok_r(kf, kids, segs, base, leaf, fr, pv,
            pvo, rsf, p, j, e),
    ensures
        proof_ok_r(kf(p), spfx(kf, kids, segs, p, i) + ufr(kf, kids, segs, base, leaf, p, i, e), fr(p),
            rsf(p)),
    decreases kids(p).len() - i,
{
    lemma_spfx_sfr(kf, kids, segs, p, i);
    if i == kids(p).len() {
        assert(ufr(kf, kids, segs, base, leaf, p, i, e) == sfr(kf, kids, segs, p, i));
    } else {
        lemma_rep_n_r(kf, kids, segs, base, leaf, fr, pv, pvo, rsf, p, i + 1, e);
        let c = kids(p)[i as int];
        let a = spfx(kf, kids, segs, p, i);
        let s = segs(p)[i as int];
        let pre = a + s;
        let cont = ufr(kf, kids, segs, base, leaf, p, i + 1, e);
        let cb = uf(kf, kids, segs, base, leaf, c, e);
        let st = call_stub_g(kf(c));
        assert(spfx(kf, kids, segs, p, i + 1) == a + (s + st));
        assert((a + (s + st)) + cont =~= pre + (st + cont));
        assert(rep_ok_r(kf, kids, segs, base, leaf, fr, pv, pvo, rsf, p, i, e));
        assert(proof_ok_r(kf(c), cb, fr(c), rsf(c)));
        // The segment before the call gives the inner root arguments the root's pointer.
        lemma_pbody_add(a, s, fr(p));
        lemma_pre_roots_append(kf(c), rsf(c), pbody(a, fr(p)), pbody(s, fr(p)));
        assert(pre_roots(kf(c), rsf(c), pbody(pre, fr(p))));
        theorem_nested_r(kf(p), rsf(p), kf(c), rsf(c), cb, fr(c), fr(p), pv(p), pvo(p), pre, cont);
        assert(ufr(kf, kids, segs, base, leaf, p, i, e) == s + (call_body(kf(c), cb) + cont));
        assert(pre + (call_body(kf(c), cb) + cont) =~= a + (s + (call_body(kf(c), cb) + cont)));
    }
}

/// **Recursion with static sources, for any number of inner calls per frame.** If the proof with
/// inner stubs passed for every frame's call over the runs in which the frame's root arguments
/// hold the root's pointer (`proof_ok_r` of the body with every inner call stubbed where the frame
/// recurses, and of its base body), and the frames meet `theorem_nested`'s conditions at each
/// replacement, with the segment before each inner call giving the inner root arguments the root's
/// pointer (`leveln_ok_r`), every frame's body unfolded to any depth meets the footprint's
/// obligation over those runs. `theorem_stub_sound_r` then applies to the frame's stub at any
/// caller that gives the root arguments the root's pointer.
pub proof fn theorem_rec_treen_r(kf: spec_fn(nat) -> Call, kids: spec_fn(nat) -> Seq<nat>, segs: spec_fn(
    nat) -> Seq<Seq<Stmt>>, base: spec_fn(nat) -> Seq<Stmt>, leaf: spec_fn(nat) -> bool, fr: spec_fn(
    nat) -> bool, pv: spec_fn(nat) -> ISet<nat>, pvo: spec_fn(nat) -> ISet<nat>, rsf: spec_fn(nat)
    -> ISet<nat>, p: nat, d: nat)
    requires
        forall|x: nat| #[trigger] proof_ok_r(kf(x), base(x), fr(x), rsf(x)),
        forall|x: nat| !leaf(x) ==> #[trigger] proof_ok_r(kf(x), sfr(kf, kids, segs, x, 0), fr(x), rsf(
            x)),
        forall|x: nat, e: nat| !leaf(x) ==> #[trigger] leveln_ok_r(kf, kids, segs, base, leaf, fr, pv,
            pvo, rsf, x, e),
    ensures proof_ok_r(kf(p), uf(kf, kids, segs, base, leaf, p, d), fr(p), rsf(p)),
    decreases d,
{
    if d == 0 || leaf(p) {
        assert(proof_ok_r(kf(p), base(p), fr(p), rsf(p)));
    } else {
        let e = (d - 1) as nat;
        assert forall|j: nat| 0 <= j < kids(p).len() implies #[trigger] proof_ok_r(kf(kids(p)[j as int]),
            uf(kf, kids, segs, base, leaf, kids(p)[j as int], e), fr(kids(p)[j as int]), rsf(kids(p)[j
            as int])) by {
            theorem_rec_treen_r(kf, kids, segs, base, leaf, fr, pv, pvo, rsf, kids(p)[j as int], e);
        }
        assert(leveln_ok_r(kf, kids, segs, base, leaf, fr, pv, pvo, rsf, p, e));
        assert(proof_ok_r(kf(p), sfr(kf, kids, segs, p, 0), fr(p), rsf(p)));
        lemma_rep_n_r(kf, kids, segs, base, leaf, fr, pv, pvo, rsf, p, 0, e);
        assert(spfx(kf, kids, segs, p, 0) + ufr(kf, kids, segs, base, leaf, p, 0, e) =~= ufr(kf, kids,
            segs, base, leaf, p, 0, e));
    }
}


// =============================================================================================
// Static sources with keeps and recursion
// =============================================================================================

/// `theorem_call_cont_k_fin` for a call with root arguments.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn theorem_call_cont_k_fin_r(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, fresh: bool,
    pv: ISet<nat>, rs: ISet<nat>, c: Cfg, cont: Seq<Stmt>, chs: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        keeps_wf(k, ks),
        proof_ok_k_r(k, body, ks, fresh, rs),
        havoc_root(k, c, rs),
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
            lemma_call_body_k_r(k, body, ks, fresh, pv, rs, c, che, chb);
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

/// `lemma_proof_ok_pbody_r` with keeps.
pub proof fn lemma_proof_ok_k_pbody_r(k: Call, b: Seq<Stmt>, ks: Seq<KItem>, fo: bool, fi: bool,
    rs: ISet<nat>)
    requires
        proof_ok_k_r(k, b, ks, fi, rs),
        fi ==> fo,
    ensures
        proof_ok_k_r(k, pbody(b, fo), ks, fi, rs),
{
    lemma_pbody_twice(b, fo, fi);
    assert forall|c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>|
        havoc_ok(k, c0, fi) && havoc_root(k, c0, rs) && che.len() == k.cv.len() && chb.len() == pbody(b,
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

/// `lemma_nested_inst_k` with root arguments.
#[verifier::spinoff_prover]
#[verifier::rlimit(60)]
pub proof fn lemma_nested_inst_k_r(ko: Call, kso: Seq<KItem>, rso: ISet<nat>, ki: Call,
    ksi: Seq<KItem>, rsi: ISet<nat>,
    body_i: Seq<Stmt>, fi: bool, fo: bool, pv: ISet<nat>, pvo: ISet<nat>, pre: Seq<Stmt>,
    cont: Seq<Stmt>, c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>)
    requires
        call_wf(ki, pbody(body_i, fo), pv),
        keeps_wf(ki, ksi),
        proof_ok_k_r(ki, pbody(body_i, fo), ksi, fi, rsi),
        body_unprot(pbody(body_i, fo)),
        stmts_ok(pbody(cont, fo), pv),
        fi ==> fo,
        fi ==> (no_retag(seg_e(ko)) && no_retag(pre)),
        call_wf(ko, pre + (call_stub_gk(ki, ksi) + cont), pvo),
        proof_ok_k_r(ko, pre + (call_stub_gk(ki, ksi) + cont), kso, fo, rso),
        pbody(pre + (call_body_k(ki, body_i, ksi) + cont), fo) == pbody(pre, fo) + (call_body_k(
            ki,
            pbody(body_i, fo),
            ksi,
        ) + pbody(cont, fo)),
        pbody(pre + (call_stub_gk(ki, ksi) + cont), fo) == pbody(pre, fo) + (call_stub_gk(ki, ksi)
            + pbody(cont, fo)),
        havoc_ok(ko, c0, fo),
        havoc_root(ko, c0, rso),
        pre_roots(ki, rsi, pbody(pre, fo)),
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
    lemma_proof_ok_k_r(ko, bs, kso, fo, rso);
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
                lemma_obligation_body_r(ko, bs, fo, pvo, rso, c0, che, chs);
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
                assert(havoc_root(ki, c, rsi));
                theorem_call_cont_k_fin_r(ki, bi, ksi, fi, pv, rsi, c, cc, chr);
                let chr2 = choose|r: Seq<Ch>| #[trigger] cont_fin_k(ki, bi, ksi, pv, c, cc, chr, r);
                let chs = chp + chr2;
                lemma_run_append(c1, pp, call_stub_gk(ki, ksi) + cc, chp, chr2);
                assert(chs.len() == nbs);
                lemma_obligation_body_r(ko, bs, fo, pvo, rso, c0, che, chs);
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

/// **The nested call with keeps and static sources.** `theorem_nested_k` with each proof's
/// obligation over the runs in which its root arguments hold the root's pointer, the segment before
/// the inner call giving the inner root arguments the root's pointer (`pre_roots`).
pub proof fn theorem_nested_k_r(ko: Call, kso: Seq<KItem>, rso: ISet<nat>, ki: Call,
    ksi: Seq<KItem>, rsi: ISet<nat>,
    body_i: Seq<Stmt>, fi: bool, fo: bool, pv: ISet<nat>, pvo: ISet<nat>, pre: Seq<Stmt>,
    cont: Seq<Stmt>)
    requires
        call_wf(ki, body_i, pv),
        keeps_wf(ki, ksi),
        no_frees(ki),
        proof_ok_k_r(ki, body_i, ksi, fi, rsi),
        prot_closed(body_i),
        stmts_ok(cont, pv),
        fi ==> fo,
        fi ==> (no_retag(seg_e(ko)) && no_retag(pre)),
        call_wf(ko, pre + (call_stub_gk(ki, ksi) + cont), pvo),
        proof_ok_k_r(ko, pre + (call_stub_gk(ki, ksi) + cont), kso, fo, rso),
        pre_roots(ki, rsi, pbody(pre, fo)),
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
        proof_ok_k_r(ko, pre + (call_body_k(ki, body_i, ksi) + cont), kso, fo, rso),
{
    let bb = pre + (call_body_k(ki, body_i, ksi) + cont);
    lemma_pbody_call_k(ki, ksi, body_i, pre, cont, fo);
    lemma_call_wf_pbody(ki, body_i, pv, fo);
    lemma_proof_ok_k_pbody_r(ki, body_i, ksi, fo, fi, rsi);
    lemma_prot_closed_pbody(body_i, fo);
    lemma_prot_closed(pbody(body_i, fo));
    lemma_stmts_ok_pbody(cont, pv, fo);
    assert forall|c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>|
        havoc_ok(ko, c0, fo) && havoc_root(ko, c0, rso) && che.len() == ko.cv.len() && chb.len()
            == bb.len() implies #[trigger] proof_inst_ok_k(
        ko,
        bb,
        kso,
        fo,
        c0,
        che,
        chb,
    ) by {
        assert(keeps_known_runs(ko, bb, pre + (call_stub_gk(ki, ksi) + cont), kso, fo, c0, che));
        lemma_nested_inst_k_r(ko, kso, rso, ki, ksi, rsi, body_i, fi, fo, pv, pvo, pre, cont, c0,
            che, chb);
    }
}

/// `rep_ok_k` with the inner call's root arguments: the segment before the call gives them the
/// root's pointer, whatever the state it starts from (`lemma_pre_roots_seg`).
pub open spec fn rep_ok_k_r(kf: spec_fn(nat) -> Call, ksf: spec_fn(nat) -> Seq<KItem>,
    kids: spec_fn(nat) -> Seq<nat>, segs: spec_fn(nat) -> Seq<Seq<Stmt>>, base: spec_fn(nat)
    -> Seq<Stmt>, leaf: spec_fn(nat) -> bool, fr: spec_fn(nat) -> bool, pv: spec_fn(nat)
    -> ISet<nat>, pvo: spec_fn(nat) -> ISet<nat>, rsf: spec_fn(nat) -> ISet<nat>, p: nat, i: nat,
    e: nat) -> bool {
    let c = kids(p)[i as int];
    &&& rep_ok_k(kf, ksf, kids, segs, base, leaf, fr, pv, pvo, p, i, e)
    &&& pre_roots(kf(c), rsf(c), pbody(segs(p)[i as int], fr(p)))
}

pub open spec fn leveln_ok_k_r(kf: spec_fn(nat) -> Call, ksf: spec_fn(nat) -> Seq<KItem>,
    kids: spec_fn(nat) -> Seq<nat>, segs: spec_fn(nat) -> Seq<Seq<Stmt>>, base: spec_fn(nat)
    -> Seq<Stmt>, leaf: spec_fn(nat) -> bool, fr: spec_fn(nat) -> bool, pv: spec_fn(nat)
    -> ISet<nat>, pvo: spec_fn(nat) -> ISet<nat>, rsf: spec_fn(nat) -> ISet<nat>, p: nat,
    e: nat) -> bool {
    forall|i: nat| i < kids(p).len() ==> #[trigger] rep_ok_k_r(kf, ksf, kids, segs, base, leaf, fr,
        pv, pvo, rsf, p, i, e)
}

/// `lemma_rep_n_k` with each frame's obligation over the runs in which its root arguments hold the
/// root's pointer.
#[verifier::spinoff_prover]
pub proof fn lemma_rep_n_k_r(kf: spec_fn(nat) -> Call, ksf: spec_fn(nat) -> Seq<KItem>,
    kids: spec_fn(nat) -> Seq<nat>, segs: spec_fn(nat) -> Seq<Seq<Stmt>>, base: spec_fn(nat)
    -> Seq<Stmt>, leaf: spec_fn(nat) -> bool, fr: spec_fn(nat) -> bool, pv: spec_fn(nat)
    -> ISet<nat>, pvo: spec_fn(nat) -> ISet<nat>, rsf: spec_fn(nat) -> ISet<nat>, p: nat, i: nat,
    e: nat)
    requires
        i <= kids(p).len(),
        proof_ok_k_r(kf(p), sfr_k(kf, ksf, kids, segs, p, 0), ksf(p), fr(p), rsf(p)),
        forall|j: nat| i <= j < kids(p).len() ==> #[trigger] proof_ok_k_r(kf(kids(p)[j as int]),
            uf_k(kf, ksf, kids, segs, base, leaf, kids(p)[j as int], e), ksf(kids(p)[j as int]),
            fr(kids(p)[j as int]), rsf(kids(p)[j as int])),
        forall|j: nat| i <= j < kids(p).len() ==> #[trigger] rep_ok_k_r(kf, ksf, kids, segs, base,
            leaf, fr, pv, pvo, rsf, p, j, e),
    ensures
        proof_ok_k_r(kf(p), spfx_k(kf, ksf, kids, segs, p, i) + ufr_k(kf, ksf, kids, segs, base,
            leaf, p, i, e), ksf(p), fr(p), rsf(p)),
    decreases kids(p).len() - i,
{
    lemma_spfx_sfr_k(kf, ksf, kids, segs, p, i);
    if i == kids(p).len() {
        assert(ufr_k(kf, ksf, kids, segs, base, leaf, p, i, e) == sfr_k(kf, ksf, kids, segs, p, i));
    } else {
        lemma_rep_n_k_r(kf, ksf, kids, segs, base, leaf, fr, pv, pvo, rsf, p, i + 1, e);
        let c = kids(p)[i as int];
        let a = spfx_k(kf, ksf, kids, segs, p, i);
        let s = segs(p)[i as int];
        let pre = a + s;
        let cont = ufr_k(kf, ksf, kids, segs, base, leaf, p, i + 1, e);
        let cb = uf_k(kf, ksf, kids, segs, base, leaf, c, e);
        let st = call_stub_gk(kf(c), ksf(c));
        assert(spfx_k(kf, ksf, kids, segs, p, i + 1) == a + (s + st));
        assert((a + (s + st)) + cont =~= pre + (st + cont));
        assert(rep_ok_k_r(kf, ksf, kids, segs, base, leaf, fr, pv, pvo, rsf, p, i, e));
        assert(proof_ok_k_r(kf(c), cb, ksf(c), fr(c), rsf(c)));
        // The segment before the call gives the inner root arguments the root's pointer.
        lemma_pbody_add(a, s, fr(p));
        lemma_pre_roots_append(kf(c), rsf(c), pbody(a, fr(p)), pbody(s, fr(p)));
        assert(pre_roots(kf(c), rsf(c), pbody(pre, fr(p))));
        theorem_nested_k_r(kf(p), ksf(p), rsf(p), kf(c), ksf(c), rsf(c), cb, fr(c), fr(p), pv(p),
            pvo(p), pre, cont);
        assert(ufr_k(kf, ksf, kids, segs, base, leaf, p, i, e) == s + (call_body_k(kf(c), cb,
            ksf(c)) + cont));
        assert(pre + (call_body_k(kf(c), cb, ksf(c)) + cont) =~= a + (s + (call_body_k(kf(c), cb,
            ksf(c)) + cont)));
    }
}

/// **Recursion with keeps and static sources, for any number of inner calls per frame.**
/// `theorem_rec_treen_k` with each frame's obligation over the runs in which its root arguments
/// hold the root's pointer, the segment before each inner call giving the inner root arguments the
/// root's pointer (`leveln_ok_k_r`). `theorem_stub_sound_k_r` then applies to the frame's stub at
/// any caller that gives the root arguments the root's pointer.
pub proof fn theorem_rec_treen_k_r(kf: spec_fn(nat) -> Call, ksf: spec_fn(nat) -> Seq<KItem>,
    kids: spec_fn(nat) -> Seq<nat>, segs: spec_fn(nat) -> Seq<Seq<Stmt>>, base: spec_fn(nat)
    -> Seq<Stmt>, leaf: spec_fn(nat) -> bool, fr: spec_fn(nat) -> bool, pv: spec_fn(nat)
    -> ISet<nat>, pvo: spec_fn(nat) -> ISet<nat>, rsf: spec_fn(nat) -> ISet<nat>, p: nat, d: nat)
    requires
        forall|x: nat| #[trigger] proof_ok_k_r(kf(x), base(x), ksf(x), fr(x), rsf(x)),
        forall|x: nat| !leaf(x) ==> #[trigger] proof_ok_k_r(kf(x), sfr_k(kf, ksf, kids, segs, x, 0),
            ksf(x), fr(x), rsf(x)),
        forall|x: nat, e: nat| !leaf(x) ==> #[trigger] leveln_ok_k_r(kf, ksf, kids, segs, base, leaf,
            fr, pv, pvo, rsf, x, e),
    ensures
        proof_ok_k_r(kf(p), uf_k(kf, ksf, kids, segs, base, leaf, p, d), ksf(p), fr(p), rsf(p)),
    decreases d,
{
    if d == 0 || leaf(p) {
        assert(proof_ok_k_r(kf(p), base(p), ksf(p), fr(p), rsf(p)));
    } else {
        let e = (d - 1) as nat;
        assert forall|j: nat| 0 <= j < kids(p).len() implies #[trigger] proof_ok_k_r(kf(kids(p)[j
            as int]), uf_k(kf, ksf, kids, segs, base, leaf, kids(p)[j as int], e), ksf(kids(p)[j
            as int]), fr(kids(p)[j as int]), rsf(kids(p)[j as int])) by {
            theorem_rec_treen_k_r(kf, ksf, kids, segs, base, leaf, fr, pv, pvo, rsf, kids(p)[j as int],
                e);
        }
        assert(leveln_ok_k_r(kf, ksf, kids, segs, base, leaf, fr, pv, pvo, rsf, p, e));
        assert(proof_ok_k_r(kf(p), sfr_k(kf, ksf, kids, segs, p, 0), ksf(p), fr(p), rsf(p)));
        lemma_rep_n_k_r(kf, ksf, kids, segs, base, leaf, fr, pv, pvo, rsf, p, 0, e);
        assert(spfx_k(kf, ksf, kids, segs, p, 0) + ufr_k(kf, ksf, kids, segs, base, leaf, p, 0, e)
            =~= ufr_k(kf, ksf, kids, segs, base, leaf, p, 0, e));
    }
}

} // verus!
