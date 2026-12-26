// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! `same(ret...)` keeps in the stub theorem. Such a keep gives a kept pointer the tag of another
//! keep's pointer (`watched_fp_keep`: the tag of keep `other`), and the proof checks that the body
//! returns the two with the same tag (`watched_fp_keep_check`). In the stub the copy runs after
//! the other keeps, before the return, which touches neither pointer; the model places it right
//! after the return (`seg_s`). There, in the program with the body, the same copy changes nothing,
//! so the program with the copies inserted fails wherever the program with the body does, and the
//! keep theorem gives the failure of the program with the stub (`theorem_stub_sound_s`).

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_stub::*;
use crate::watched_stub_keep::*;

verus! {

/// A `same(ret...)` keep: the kept variable `kv` (one of the call's `outs`, no other keep's) has
/// the tag of keep `of`'s pointer.
pub struct SItem {
    pub kv: nat,
    pub of: nat,
}

/// The shape of the `same(ret...)` keeps: each names a keep of `ks`, and their variables are
/// distinct outputs of the call, none a variable of `ks`.
pub open spec fn sitems_wf(k: Call, ks: Seq<KItem>, ss: Seq<SItem>) -> bool {
    &&& forall|j: int| 0 <= j < ss.len() ==> (#[trigger] ss[j]).of < ks.len()
    &&& forall|j: int| 0 <= j < ss.len() ==> is_out(k, (#[trigger] ss[j]).kv)
    &&& forall|j: int, i: int|
        0 <= j < ss.len() && 0 <= i < ks.len() ==> (#[trigger] ss[j]).kv != (#[trigger] ks[i]).kv
    &&& forall|i: int, j: int| 0 <= i < j < ss.len() ==> ss[i].kv != ss[j].kv
}

/// The raw return of the `same(ret...)` kept pointers (as `seg_r` for the other keeps).
pub open spec fn seg_rs(ss: Seq<SItem>) -> Seq<Stmt> {
    Seq::new(ss.len(), |j: int| Stmt::Pass { dst: ss[j].kv, src: ss[j].kv })
}

/// The stub's `same(ret...)` keeps: each kept pointer gets the other keep's tag.
pub open spec fn seg_s(ks: Seq<KItem>, ss: Seq<SItem>) -> Seq<Stmt> {
    Seq::new(ss.len(), |j: int| Stmt::Pass { dst: ss[j].kv, src: ks[ss[j].of as int].kv })
}

/// The proof's check of a `same(ret...)` keep at the return: the kept pointer has the other keep's
/// tag (the model sees a tag's bits).
pub open spec fn same_ret_ok(ks: Seq<KItem>, it: SItem, c2: Cfg) -> bool {
    plain(get(c2.env, it.kv)) == plain(get(c2.env, ks[it.of as int].kv))
}

pub open spec fn sames_ok(ks: Seq<KItem>, ss: Seq<SItem>, c2: Cfg) -> bool {
    forall|j: int| 0 <= j < ss.len() ==> #[trigger] same_ret_ok(ks, ss[j], c2)
}

/// One instance of the proof: where the entry and the footprint's replay pass and the body
/// returns, the `same(ret...)` checks hold.
pub open spec fn proof_inst_ok_s(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, ss: Seq<SItem>,
    fresh: bool, c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>) -> bool {
    match run(c0, seg_e(k), che) {
        SOut::Ok(c1) => match run(c1, seg_a(k), nos(k.fp.len())) {
            SOut::Ok(_) => match run(c1, pbody(body, fresh), chb) {
                SOut::Ok(c2) => sames_ok(ks, ss, c2),
                _ => true,
            },
            _ => true,
        },
        _ => true,
    }
}

pub open spec fn proof_ok_s(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, ss: Seq<SItem>, fresh: bool)
    -> bool {
    forall|c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>|
        havoc_ok(k, c0, fresh) && che.len() == k.cv.len() && chb.len() == body.len()
            ==> #[trigger] proof_inst_ok_s(k, body, ks, ss, fresh, c0, che, chb)
}

/// The `same(ret...)` checks hold of the caller's run where the body returns (the proof's instance
/// at the caller's state differs from it only in the argument variables' own-reference flags).
proof fn lemma_call_body_s(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, ss: Seq<SItem>, fresh: bool,
    pv: ISet<nat>, c: Cfg, che: Seq<Ch>, chb: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        proof_ok(k, body, fresh),
        proof_ok_s(k, body, ks, ss, fresh),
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
    lemma_segs_cv(k, body, pv);
    lemma_up_run(k, c, c0, e, che);
    let c1 = run(c, e, che)->Ok_0;
    let c1_0 = run(c0, e, che)->Ok_0;
    lemma_up_run(k, c1, c1_0, a, na);
    lemma_obligation_body(k, body, fresh, pv, c0, che, chb);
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

/// No `same(ret...)` keep writes `v`.
pub open spec fn sv_free(ss: Seq<SItem>, v: nat) -> bool {
    forall|j: int| 0 <= j < ss.len() ==> (#[trigger] ss[j]).kv != v
}

/// The raw return of the `same(ret...)` pointers: each gets its tag without the own-reference
/// flag.
proof fn lemma_seg_rs(c: Cfg, ss: Seq<SItem>, chs: Seq<Ch>)
    requires
        chs.len() == ss.len(),
        forall|i: int, j: int| 0 <= i < j < ss.len() ==> ss[i].kv != ss[j].kv,
    ensures
        ({
            let r = run(c, seg_rs(ss), chs);
            &&& r is Ok
            &&& r->Ok_0.m == c.m
            &&& forall|v: nat| c.env.dom().contains(v) ==> #[trigger] r->Ok_0.env.dom().contains(v)
            &&& forall|j: int|
                0 <= j < ss.len() ==> r->Ok_0.env.dom().contains(ss[j].kv) && #[trigger] get(
                    r->Ok_0.env,
                    ss[j].kv,
                ) == plain(get(c.env, ss[j].kv))
            &&& forall|v: nat| sv_free(ss, v) ==> #[trigger] get(r->Ok_0.env, v) == get(c.env, v)
        }),
    decreases ss.len(),
{
    if ss.len() > 0 {
        let it = ss[0];
        let st = Stmt::Pass { dst: it.kv, src: it.kv };
        assert(seg_rs(ss)[0] == st);
        let ss2 = ss.drop_first();
        assert(seg_rs(ss).drop_first() =~= seg_rs(ss2));
        let s1 = sstep(c, st, chs[0])->Ok_0;
        assert forall|v: nat| v != it.kv implies #[trigger] get(s1.env, v) == get(c.env, v) by {
            if c.env.dom().contains(v) {
                assert(s1.env[v] == c.env[v]);
            }
        }
        assert(s1.env.dom().contains(it.kv));
        assert(forall|i: int, j: int| 0 <= i < j < ss2.len() ==> ss2[i].kv != ss2[j].kv) by {
            assert forall|i: int, j: int| 0 <= i < j < ss2.len() implies ss2[i].kv != ss2[j].kv by {
                assert(ss2[i] == ss[i + 1] && ss2[j] == ss[j + 1]);
            }
        }
        lemma_seg_rs(s1, ss2, chs.drop_first());
        let r = run(c, seg_rs(ss), chs);
        assert(r == run(s1, seg_rs(ss2), chs.drop_first()));
        assert forall|v: nat| c.env.dom().contains(v) implies #[trigger] r->Ok_0.env.dom().contains(v)
            by {
            assert(s1.env.dom().contains(v));
        }
        assert forall|j: int| 0 <= j < ss.len() implies r->Ok_0.env.dom().contains(ss[j].kv)
            && #[trigger] get(r->Ok_0.env, ss[j].kv) == plain(get(c.env, ss[j].kv)) by {
            if j == 0 {
                assert(sv_free(ss2, it.kv)) by {
                    assert forall|j2: int| 0 <= j2 < ss2.len() implies (#[trigger] ss2[j2]).kv != it.kv
                        by {
                        assert(ss2[j2] == ss[j2 + 1]);
                    }
                }
                assert(get(r->Ok_0.env, it.kv) == get(s1.env, it.kv));
                assert(r->Ok_0.env.dom().contains(it.kv));
            } else {
                assert(ss2[j - 1] == ss[j]);
            }
        }
        assert forall|v: nat| sv_free(ss, v) implies #[trigger] get(r->Ok_0.env, v) == get(c.env, v)
            by {
            assert(ss[0].kv != v);
            assert(sv_free(ss2, v)) by {
                assert forall|j2: int| 0 <= j2 < ss2.len() implies (#[trigger] ss2[j2]).kv != v by {
                    assert(ss2[j2] == ss[j2 + 1]);
                }
            }
            assert(get(r->Ok_0.env, v) == get(s1.env, v));
        }
    }
}

proof fn lemma_plain_idem(p: SPtr)
    ensures
        plain(plain(p)) == plain(p),
{
}

/// The copies change nothing where each kept pointer already has the other keep's tag.
proof fn lemma_seg_s_noop(c: Cfg, ks: Seq<KItem>, ss: Seq<SItem>, chs: Seq<Ch>)
    requires
        chs.len() == ss.len(),
        forall|j: int| 0 <= j < ss.len() ==> (#[trigger] ss[j]).of < ks.len(),
        forall|j: int|
            0 <= j < ss.len() ==> c.env.dom().contains((#[trigger] ss[j]).kv) && c.env[ss[j].kv]
                == plain(get(c.env, ks[ss[j].of as int].kv)),
    ensures
        run(c, seg_s(ks, ss), chs) == SOut::Ok(c),
    decreases ss.len(),
{
    if ss.len() > 0 {
        let it = ss[0];
        let st = Stmt::Pass { dst: it.kv, src: ks[it.of as int].kv };
        assert(seg_s(ks, ss)[0] == st);
        let ss2 = ss.drop_first();
        assert(seg_s(ks, ss).drop_first() =~= seg_s(ks, ss2));
        assert(c.env.insert(it.kv, plain(get(c.env, ks[it.of as int].kv))) =~= c.env);
        assert(sstep(c, st, chs[0]) == SOut::Ok(c));
        assert forall|j: int| 0 <= j < ss2.len() implies (#[trigger] ss2[j]).of < ks.len() by {
            assert(ss2[j] == ss[j + 1]);
        }
        assert forall|j: int|
            0 <= j < ss2.len() implies c.env.dom().contains((#[trigger] ss2[j]).kv) && c.env[ss2[j].kv]
                == plain(get(c.env, ks[ss2[j].of as int].kv)) by {
            assert(ss2[j] == ss[j + 1]);
        }
        lemma_seg_s_noop(c, ks, ss2, chs.drop_first());
    }
}

/// The function's return writes only its tag locals.
proof fn lemma_seg_p_frame(k: Call, v: nat)
    requires
        forall|i: int| 0 <= i < k.av.len() ==> k.av[i] != v,
    ensures
        !writes_in(seg_p(k), v),
{
    let p = seg_p(k);
    let pe = Seq::new(k.ends.len(), |j: int| Stmt::End { v: k.av[k.ends[j] as int] });
    let pf = Seq::new(k.av.len(), |i: int| Stmt::Forget { dst: k.av[i] });
    assert(p == pe + pf);
    if writes_in(p, v) {
        let n = choose|n: int| 0 <= n < p.len() && #[trigger] st_writes(p[n], v);
        if n < pe.len() {
            assert(p[n] == pe[n]);
        } else {
            assert(p[n] == pf[n - pe.len()]);
        }
    }
}

/// An output of the call is none of its tag locals.
proof fn lemma_out_not_av(k: Call, body: Seq<Stmt>, pv: ISet<nat>, v: nat)
    requires
        call_wf(k, body, pv),
        is_out(k, v),
    ensures
        forall|i: int| 0 <= i < k.av.len() ==> k.av[i] != v,
{
    let o = choose|o: int| 0 <= o < k.outs.len() && k.outs[o] == v;
    assert forall|i: int| 0 <= i < k.av.len() implies k.av[i] != v by {
        assert(k.av[i] != k.outs[o]);
    }
}

/// After the call with the body and the raw return of the `same(ret...)` pointers, the stub's
/// copies change nothing.
pub proof fn lemma_after_call_s(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, ss: Seq<SItem>, pv: ISet<nat>,
    c2: Cfg, chr: Seq<Ch>, chpp: Seq<Ch>, chrs: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        keeps_wf(k, ks),
        sitems_wf(k, ks, ss),
        sames_ok(ks, ss, c2),
        chr.len() == ks.len(),
        chrs.len() == ss.len(),
        run(run(c2, seg_r(ks), chr)->Ok_0, seg_p(k), chpp) is Ok,
    ensures
        ({
            let c3 = run(run(c2, seg_r(ks), chr)->Ok_0, seg_p(k), chpp)->Ok_0;
            let c4 = run(c3, seg_rs(ss), chrs)->Ok_0;
            &&& run(c3, seg_rs(ss), chrs) is Ok
            &&& run(c4, seg_s(ks, ss), nos(ss.len())) == SOut::Ok(c4)
        }),
{
    lemma_seg_r(c2, ks, chr);
    let c2r = run(c2, seg_r(ks), chr)->Ok_0;
    let c3 = run(c2r, seg_p(k), chpp)->Ok_0;
    lemma_seg_rs(c3, ss, chrs);
    let c4 = run(c3, seg_rs(ss), chrs)->Ok_0;
    assert forall|j: int| 0 <= j < ss.len() implies c4.env.dom().contains((#[trigger] ss[j]).kv)
        && c4.env[ss[j].kv] == plain(get(c4.env, ks[ss[j].of as int].kv)) by {
        let b = ss[j].kv;
        let ia = ss[j].of as int;
        let a = ks[ia].kv;
        assert(is_out(k, b));
        assert(is_out(k, a));
        lemma_out_not_av(k, body, pv, b);
        lemma_out_not_av(k, body, pv, a);
        lemma_seg_p_frame(k, b);
        lemma_seg_p_frame(k, a);
        lemma_run_frame(c2r, seg_p(k), chpp, b);
        lemma_run_frame(c2r, seg_p(k), chpp, a);
        assert(kv_free(ks, b)) by {
            assert forall|i: int| 0 <= i < ks.len() implies (#[trigger] ks[i]).kv != b by {
                assert(ss[j].kv != ks[i].kv);
            }
        }
        assert(get(c2r.env, b) == get(c2.env, b));
        assert(get(c2r.env, a) == plain(get(c2.env, a)));
        assert(sv_free(ss, a)) by {
            assert forall|j2: int| 0 <= j2 < ss.len() implies (#[trigger] ss[j2]).kv != a by {
                assert(ss[j2].kv != ks[ia].kv);
            }
        }
        assert(get(c4.env, a) == get(c3.env, a));
        assert(get(c4.env, b) == plain(get(c3.env, b)));
        lemma_plain_idem(get(c2.env, a));
        assert(same_ret_ok(ks, ss[j], c2));
        assert(c4.env[b] == get(c4.env, b));
    }
    lemma_seg_s_noop(c4, ks, ss, nos(ss.len()));
}

/// The program with the stub's `same(ret...)` copies inserted after the call fails where the
/// program with the body fails, unless the footprint's replay fails at the call, where the
/// program with the stub fails.
proof fn lemma_insert_same(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, ss: Seq<SItem>, fresh: bool,
    pv: ISet<nat>, pre: Seq<Stmt>, cont: Seq<Stmt>, chs: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        keeps_wf(k, ks),
        sitems_wf(k, ks, ss),
        proof_ok_k(k, body, ks, fresh),
        proof_ok_s(k, body, ks, ss, fresh),
        chs.len() == pre.len() + call_body_k(k, body, ks).len() + (seg_rs(ss) + cont).len(),
        failed(run(init_cfg(), pre + (call_body_k(k, body, ks) + (seg_rs(ss) + cont)), chs)),
        call_ok_all(k, fresh, pre),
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
    let rs = seg_rs(ss);
    let sg = seg_s(ks, ss);
    let cont2 = rs + (sg + cont);
    let np = pre.len();
    let ncb = cb.len();
    let nrs = rs.len();
    let ns = nos(ss.len());
    let chp = chs.subrange(0, np as int);
    let chcb = chs.subrange(np as int, (np + ncb) as int);
    let chrs = chs.subrange((np + ncb) as int, (np + ncb + nrs) as int);
    let chc = chs.subrange((np + ncb + nrs) as int, chs.len() as int);
    assert(chs =~= chp + (chcb + (chrs + chc)));
    let chs2 = chp + (chcb + (chrs + (ns + chc)));
    assert(chs2.len() == np + ncb + cont2.len());
    lemma_run_append(init_cfg(), pre, cb + (rs + cont), chp, chcb + (chrs + chc));
    lemma_run_append(init_cfg(), pre, cb + cont2, chp, chcb + (chrs + (ns + chc)));
    let body_fails = failed(run(init_cfg(), pre + (cb + cont2), chs2));
    if let SOut::Ok(c) = run(init_cfg(), pre, chp) {
        lemma_init_fixed();
        lemma_run_inv(init_cfg(), pre, chp);
        lemma_run_append(c, cb, rs + cont, chcb, chrs + chc);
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
                        lemma_proof_ok_k(k, body, ks, fresh);
                        lemma_call_body_s(k, body, ks, ss, fresh, pv, c, che, chb);
                        lemma_after_call_s(k, body, ks, ss, pv, c2, chr, chpp, chrs);
                        let c3 = run(run(c2, r, chr)->Ok_0, pp, chpp)->Ok_0;
                        let c4 = run(c3, rs, chrs)->Ok_0;
                        lemma_run_append(c3, rs, cont, chrs, chc);
                        lemma_run_append(c3, rs, sg + cont, chrs, ns + chc);
                        lemma_run_append(c4, sg, cont, ns, chc);
                        assert(run(c3, cont2, chrs + (ns + chc)) == run(c3, rs + cont, chrs + chc));
                    }
                }
            }
        }
    }
    if body_fails {
        assert(failed(run(init_cfg(), pre + (cb + cont2), chs2)));
    }
}

/// **Stub soundness with `same(ret...)` keeps.** A program: a prefix of the caller, a call of `f`
/// whose footprint keeps pointers (`ks`, as in `theorem_stub_sound_k`) and pointers with another
/// keep's tag (`ss`), returned raw, then the rest of the caller. If `f`'s proof passed with the
/// keeps' checks and the `same(ret...)` checks, then whenever some instance of the program with
/// `f`'s body fails (any slot), some instance of the program with the stub, whose `same(ret...)`
/// keeps copy the other keeps' tags, fails as Kani reports it.
pub proof fn theorem_stub_sound_s(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, ss: Seq<SItem>,
    fresh: bool, pv: ISet<nat>, pre: Seq<Stmt>, cont: Seq<Stmt>, chs: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        keeps_wf(k, ks),
        sitems_wf(k, ks, ss),
        proof_ok_k(k, body, ks, fresh),
        proof_ok_s(k, body, ks, ss, fresh),
        body_unprot(body),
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
    let rs = seg_rs(ss);
    let sg = seg_s(ks, ss);
    let cont2 = rs + (sg + cont);
    assert(stmts_ok(cont2, pv)) by {
        assert forall|i: int| 0 <= i < cont2.len() implies stmt_ok(#[trigger] cont2[i], pv) by {
            if i < rs.len() {
                assert(cont2[i] == rs[i]);
            } else if i < rs.len() + sg.len() {
                assert(cont2[i] == sg[i - rs.len()]);
            } else {
                assert(cont2[i] == cont[i - rs.len() - sg.len()]);
            }
        }
    }
    lemma_insert_same(k, body, ks, ss, fresh, pv, pre, cont, chs);
    let bp = pre + (call_body_k(k, body, ks) + cont2);
    let sp = pre + (call_stub_k(k, ks) + cont2);
    if exists|chs2: Seq<Ch>| chs2.len() == pre.len() + call_body_k(k, body, ks).len() + cont2.len()
        && failed(#[trigger] run(init_cfg(), bp, chs2)) {
        let chs2 = choose|chs2: Seq<Ch>| chs2.len() == pre.len() + call_body_k(k, body, ks).len()
            + cont2.len() && failed(#[trigger] run(init_cfg(), bp, chs2));
        theorem_stub_sound_k(k, body, ks, fresh, pv, pre, cont2, chs2);
    } else {
        let chs2 = choose|chs2: Seq<Ch>| chs2.len() == pre.len() + call_stub_k(k, ks).len()
            + cont2.len() && failed(#[trigger] run(init_cfg(), sp, chs2));
        lemma_kani_witness(sp, chs2);
    }
}

} // verus!
