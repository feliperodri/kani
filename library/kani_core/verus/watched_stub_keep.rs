// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Keeps in the stub theorem (`theorem_stub_sound_k`). A footprint's keep (`returns`, `stores`
//! of a new borrow) makes the stub create the kept pointer from its source, without an access,
//! unprotected, filling `W` with the declared node where its choice says so. The proof checks
//! the kept pointer against its source on the slots filled at the snapshot, and, where the body
//! filled `W` with the kept pointer below it, the declared node against `W`'s (at or below it).

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_stub::*;
use crate::watched_stub_rec::{drop_t_p, dt_rel, lemma_dt_run, dt_fin, dout};

verus! {

// =============================================================================================
// Part 1. The call with keeps
// =============================================================================================

/// A keep of a footprint: the kept variable (one of the call's `outs`), the argument it is kept
/// from (an index of `av`), the declared node, and whether it keeps a `Cell` (a shared reference
/// at `UnsafeCell` bytes, which acts through its source).
pub struct KItem {
    pub kv: nat,
    pub src: nat,
    pub node: WNode,
    pub cell: bool,
}

/// The stub's statement for one keep: a new borrow (`fp_keep_new`), or for a `Cell` the source's
/// tag, as the model's `Cell` retag gives it (no node of its own, no slot).
pub open spec fn kst(k: Call, it: KItem) -> Stmt {
    if it.cell {
        Stmt::Pass { dst: it.kv, src: k.av[it.src as int] }
    } else {
        Stmt::Keep { dst: it.kv, src: k.av[it.src as int], node: it.node }
    }
}

/// The stub's keeps, after its value havoc (`watched_fp_keep`).
pub open spec fn seg_k(k: Call, ks: Seq<KItem>) -> Seq<Stmt> {
    Seq::new(ks.len(), |j: int| kst(k, ks[j]))
}

/// The return of the kept pointers to the caller: their tags, as raw copies (whether a kept
/// pointer is a slot's own reference is not observable: it is never a protector variable).
pub open spec fn seg_r(ks: Seq<KItem>) -> Seq<Stmt> {
    Seq::new(ks.len(), |j: int| Stmt::Pass { dst: ks[j].kv, src: ks[j].kv })
}

pub open spec fn call_body_k(k: Call, body: Seq<Stmt>, ks: Seq<KItem>) -> Seq<Stmt> {
    seg_e(k) + body + seg_r(ks) + seg_p(k)
}

pub open spec fn call_stub_k(k: Call, ks: Seq<KItem>) -> Seq<Stmt> {
    seg_e(k) + seg_a(k) + seg_f(k) + seg_k(k, ks) + seg_r(ks) + seg_p(k)
}

/// The shape of the keeps: distinct kept variables among the call's `outs`, sources among the
/// arguments.
pub open spec fn keeps_wf(k: Call, ks: Seq<KItem>) -> bool {
    &&& forall|j: int| 0 <= j < ks.len() ==> (#[trigger] ks[j]).src < k.av.len()
    &&& forall|j: int| 0 <= j < ks.len() ==> is_out(k, (#[trigger] ks[j]).kv)
    &&& forall|i: int, j: int| 0 <= i < j < ks.len() ==> ks[i].kv != ks[j].kv
}

/// One keep's check at the proof's return (`watched_fp_keep_check`), in an instance: the snapshot
/// `c1`, the body's return `c2`. The declared node is one `watched_lower` makes; where the source
/// is known at the snapshot, the kept pointer is known at the return, with the source's bits on
/// every slot filled at the snapshot; where the body filled `W` and the kept pointer is below it,
/// the declared node is at or below `W`'s (the stub's keep fills `W` with that node).
pub open spec fn keep_ok(k: Call, it: KItem, c1: Cfg, c2: Cfg) -> bool {
    let kp = get(c2.env, it.kv);
    let sp = get(c1.env, k.av[it.src as int]);
    &&& !it.cell ==> decl_ok(it.node)
    &&& sp is Tag ==> kp is Tag
    &&& (sp is Tag && c1.m.w is Some) ==> kp->Tag_w == sp->Tag_w
    &&& (sp is Tag && c1.m.t is Some) ==> kp->Tag_t == sp->Tag_t
    &&& (!it.cell && sp is Tag && c1.m.w is None && c2.m.w is Some && kp->Tag_w) ==> dom(it.node,
        c2.m.w->Some_0)
    // A `Cell` kept below a `W` the body filled is undecided (`watched_fp_keep_check`).
    &&& (it.cell && c1.m.w is None && c2.m.w is Some) ==> !kbelow_w(c2, it.kv)
}

/// Every keep's check, and at most one kept pointer below a `W` the body filled (two of them need
/// the stub's later keep foreign to `W` where the body's is local, which this theorem does not
/// cover).
pub open spec fn keeps_ok(k: Call, ks: Seq<KItem>, c1: Cfg, c2: Cfg) -> bool {
    &&& forall|j: int| 0 <= j < ks.len() ==> #[trigger] keep_ok(k, ks[j], c1, c2)
    &&& forall|i: int, j: int| 0 <= i < j < ks.len() && c1.m.w is None && c2.m.w is Some ==> !(
        #[trigger] kbelow_w(c2, ks[i].kv) && #[trigger] kbelow_w(c2, ks[j].kv))
}

/// The pointer in `v` is below `W`.
pub open spec fn kbelow_w(c: Cfg, v: nat) -> bool {
    get(c.env, v) matches SPtr::Tag { w: true, .. }
}

/// A keep of the source's own pointer (`same(src)`): the stub's statement is the `Cell` keep's
/// (`kst` with `cell`: the source's tag, no node, no slot), and the proof checks that the kept
/// pointer's tag at the return is the source's at the snapshot.
pub open spec fn same_ok(k: Call, it: KItem, c1: Cfg, c2: Cfg) -> bool {
    let kp = get(c2.env, it.kv);
    let sp = get(c1.env, k.av[it.src as int]);
    &&& sp is Tag
    &&& kp is Tag
    &&& kp->Tag_w == sp->Tag_w
    &&& kp->Tag_t == sp->Tag_t
}

/// A `same(src)` keep's check gives `keep_ok` for its `Cell`-keep statement: a pointer older than a
/// `W` the body filled is not below it. So `theorem_stub_sound_k` covers such a keep, with `cell`.
pub proof fn lemma_same_src_keep(k: Call, it: KItem, c1: Cfg, c2: Cfg)
    requires
        cinv(c1),
        it.cell,
        same_ok(k, it, c1, c2),
    ensures
        keep_ok(k, it, c1, c2),
{
    let v = k.av[it.src as int];
    assert(c1.env.dom().contains(v));
    assert(ptr_ok(c1.m, c1.env[v]));
}

/// One instance of the proof with keeps: the stub theorem's, and the keeps' checks at the return.
pub open spec fn proof_inst_ok_k(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, fresh: bool, c0: Cfg,
    che: Seq<Ch>, chb: Seq<Ch>) -> bool {
    &&& proof_inst_ok(k, body, fresh, c0, che, chb)
    &&& match run(c0, seg_e(k), che) {
        SOut::Ok(c1) => match run(c1, seg_a(k), nos(k.fp.len())) {
            SOut::Ok(_) => match run(c1, pbody(body, fresh), chb) {
                SOut::Ok(c2) => keeps_ok(k, ks, c1, c2),
                _ => true,
            },
            _ => true,
        },
        _ => true,
    }
}

pub open spec fn proof_ok_k(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, fresh: bool) -> bool {
    forall|c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>| havoc_ok(k, c0, fresh) && che.len() == k.cv.len()
        && chb.len() == body.len() ==> #[trigger] proof_inst_ok_k(k, body, ks, fresh, c0, che, chb)
}

/// A state with `T` dropped, and its pointers' bits of `T`.
pub open spec fn drop_t_c(c: Cfg) -> Cfg {
    mk(SMon { t: None, tw: false, wt: false, ..c.m }, Map::new(c.env.dom(), |v: nat| drop_t_p(
        c.env[v])))
}

pub proof fn lemma_drop_t_c(c: Cfg)
    requires cinv(c),
    ensures
        cinv(drop_t_c(c)),
        forall|v: nat| #[trigger] get(drop_t_c(c).env, v) == drop_t_p(get(c.env, v)),
{
    let d = drop_t_c(c);
    assert forall|v: nat| #[trigger] get(d.env, v) == drop_t_p(get(c.env, v)) by {}
    assert forall|v: nat| d.env.dom().contains(v) implies ptr_ok(d.m, #[trigger] d.env[v]) by {
        assert(ptr_ok(c.m, c.env[v]));
    }
}

// ---------------------------------------------------------------------------------------------
// The bits below `W` where `T` is fixed
// ---------------------------------------------------------------------------------------------

/// Where `W` and `T` are filled, a pointer below `W` is below `T` exactly where `T` is above `W`.
pub open spec fn inv_wt(c: Cfg) -> bool {
    (c.m.w is Some && c.m.t is Some) ==> forall|v: nat| (#[trigger] get(c.env, v)) matches SPtr::Tag {
        w: true, t, .. } ==> t == c.m.tw
}

/// With `T` filled already (so never filled again), every step keeps it.
pub proof fn lemma_inv_wt_step(c: Cfg, st: Stmt, ch: Ch)
    requires cinv(c), c.m.t is Some, inv_wt(c), sstep(c, st, ch) is Ok,
    ensures inv_wt(sstep(c, st, ch)->Ok_0),
{
    let c2 = sstep(c, st, ch)->Ok_0;
    lemma_step_inv(c, st, ch);
    lemma_step_slots(c, st, ch);
    assert forall|v: nat| (c2.m.w is Some && c2.m.t is Some) && (#[trigger] get(c2.env, v)) matches
        SPtr::Tag { w: true, t, .. } implies get(c2.env, v)->Tag_t == c2.m.tw by {
        match st {
            Stmt::Retag { dst, src, g } => {
                lemma_get_ok(c.m, c.env, src);
                lemma_get_ok(c.m, c.env, v);
                if let SPtr::Tag { w, t, own } = get(c.env, src) {
                    if g.covers && !new_is_cell(g) {
                        lemma_proj_acc(c.m, w, t, false);
                    }
                }
            },
            Stmt::Keep { dst, src, node } => {
                lemma_get_ok(c.m, c.env, src);
                lemma_get_ok(c.m, c.env, v);
            },
            Stmt::Acc { v: x, wr } => {
                if let SPtr::Tag { w, t, own } = get(c.env, x) {
                    lemma_proj_acc(c.m, w, t, wr);
                }
            },
            Stmt::Dealloc { v: x } => {
                if let SPtr::Tag { w, t, own } = get(c.env, x) {
                    lemma_proj_acc(c.m, w, t, true);
                }
            },
            Stmt::End { v: x } => {
                lemma_get_ok(c.m, c.env, x);
            },
            Stmt::Copy { dst, src } | Stmt::Pass { dst, src } => {
                lemma_get_ok(c.m, c.env, src);
            },
            _ => {},
        }
        lemma_get_ok(c.m, c.env, v);
    }
}

pub proof fn lemma_inv_wt_run(c: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>)
    requires cinv(c), c.m.t is Some, inv_wt(c), run(c, ss, chs) is Ok,
    ensures inv_wt(run(c, ss, chs)->Ok_0),
    decreases ss.len(),
{
    if ss.len() > 0 {
        lemma_inv_wt_step(c, ss[0], chs[0]);
        lemma_step_inv(c, ss[0], chs[0]);
        lemma_step_slots(c, ss[0], chs[0]);
        lemma_inv_wt_run(sstep(c, ss[0], chs[0])->Ok_0, ss.drop_first(), chs.drop_first());
    }
}

// ---------------------------------------------------------------------------------------------
// The stub's keeps, in closed form
// ---------------------------------------------------------------------------------------------

/// The keeps' choices: `W` at keep `jw` only (no keep fills `W` where `jw` is out of range).
pub open spec fn chk_of(n: nat, jw: int) -> Seq<Ch> {
    Seq::new(n, |j: int| if j == jw { Ch::W } else { Ch::No })
}

/// Keep `it`'s result from `s0`, where no earlier keep filled `W`.
pub open spec fn keep_res(s0: Cfg, k: Call, it: KItem, ch: Ch) -> SPtr {
    match get(s0.env, k.av[it.src as int]) {
        SPtr::Unknown => SPtr::Unknown,
        SPtr::Tag { w, t, .. } => if !it.cell && ch is W && s0.m.w is None { SPtr::Tag { w: true, t,
            own: Own::No } } else { SPtr::Tag { w, t, own: Own::No } },
    }
}

/// Keep `jw` fills `W`: its source is known and `W` is free.
pub open spec fn keep_fills(s0: Cfg, k: Call, ks: Seq<KItem>, jw: int) -> bool {
    0 <= jw < ks.len() && !ks[jw].cell && s0.m.w is None && get(s0.env, k.av[ks[jw].src as int]) is Tag
}

pub open spec fn keeps_m(s0: Cfg, k: Call, ks: Seq<KItem>, jw: int) -> SMon {
    if keep_fills(s0, k, ks, jw) {
        SMon { w: Some(ks[jw].node), tw: get(s0.env, k.av[ks[jw].src as int])->Tag_t, wt: false,
            ..s0.m }
    } else {
        s0.m
    }
}

/// The keeps' variables are none of the arguments' tag locals, and distinct.
pub open spec fn kvars_ok(k: Call, ks: Seq<KItem>) -> bool {
    &&& forall|j: int| 0 <= j < ks.len() ==> (#[trigger] ks[j]).src < k.av.len()
    &&& forall|j: int, i: int| 0 <= j < ks.len() && 0 <= i < k.av.len() ==> (#[trigger] ks[j]).kv
        != #[trigger] k.av[i]
    &&& forall|i: int, j: int| 0 <= i < j < ks.len() ==> ks[i].kv != ks[j].kv
}

/// One keep, from `s0`.
/// No keep writes `v`.
pub open spec fn kv_free(ks: Seq<KItem>, v: nat) -> bool {
    forall|j: int| 0 <= j < ks.len() ==> (#[trigger] ks[j]).kv != v
}

pub proof fn lemma_keep_step1(s0: Cfg, k: Call, it: KItem, ch: Ch)
    requires
        !it.cell ==> decl_ok(it.node),
        it.src < k.av.len(),
    ensures ({
        let o = sstep(s0, kst(k, it), ch);
        let sp = get(s0.env, k.av[it.src as int]);
        &&& o is Ok
        &&& o->Ok_0.m == (if !it.cell && ch is W && s0.m.w is None && sp is Tag { SMon { w: Some(
            it.node), tw: sp->Tag_t, wt: false, ..s0.m } } else { s0.m })
        &&& get(o->Ok_0.env, it.kv) == keep_res(s0, k, it, ch)
        &&& forall|v: nat| v != it.kv ==> #[trigger] get(o->Ok_0.env, v) == get(s0.env, v)
    }),
{
    let o = sstep(s0, kst(k, it), ch);
    if !it.cell {
        assert(o == skeep(s0, it.kv, k.av[it.src as int], it.node, ch));
    }
    let s1 = o->Ok_0;
    assert(s1.env.dom().contains(it.kv));
    assert forall|v: nat| v != it.kv implies #[trigger] get(s1.env, v) == get(s0.env, v) by {
        assert(s1.env.dom().contains(v) == s0.env.dom().contains(v));
        if s0.env.dom().contains(v) {
            assert(s1.env[v] == s0.env[v]);
        }
    }
}

pub proof fn lemma_keeps_run(s0: Cfg, k: Call, ks: Seq<KItem>, jw: int)
    requires
        cinv(s0),
        kvars_ok(k, ks),
        forall|j: int| 0 <= j < ks.len() ==> (!(#[trigger] ks[j]).cell ==> decl_ok(ks[j].node)),
    ensures ({
        let r = run(s0, seg_k(k, ks), chk_of(ks.len(), jw));
        &&& r is Ok
        &&& r->Ok_0.m == keeps_m(s0, k, ks, jw)
        &&& forall|j: int| 0 <= j < ks.len() ==> #[trigger] get(r->Ok_0.env, ks[j].kv) == keep_res(s0,
            k, ks[j], chk_of(ks.len(), jw)[j])
        &&& forall|v: nat| kv_free(ks, v) ==> #[trigger] get(r->Ok_0.env, v) == get(s0.env, v)
    }),
    decreases ks.len(),
{
    let chs = chk_of(ks.len(), jw);
    if ks.len() > 0 {
        let it = ks[0];
        let st = kst(k, it);
        assert(seg_k(k, ks)[0] == st);
        let ks2 = ks.drop_first();
        assert(seg_k(k, ks).drop_first() =~= seg_k(k, ks2));
        assert(chs.drop_first() =~= chk_of(ks2.len(), jw - 1));
        assert(!it.cell ==> decl_ok(it.node));
        let s1 = sstep(s0, st, chs[0])->Ok_0;
        lemma_step_inv(s0, st, chs[0]);
        assert(it.src < k.av.len());
        lemma_keep_step1(s0, k, it, chs[0]);
        assert(kvars_ok(k, ks2)) by {
            assert forall|j: int| 0 <= j < ks2.len() implies (#[trigger] ks2[j]).src < k.av.len() by {
                assert(ks2[j] == ks[j + 1]);
            }
            assert forall|j: int, i: int| 0 <= j < ks2.len() && 0 <= i < k.av.len() implies (
                #[trigger] ks2[j]).kv != #[trigger] k.av[i] by {
                assert(ks2[j] == ks[j + 1]);
            }
            assert forall|i: int, j: int| 0 <= i < j < ks2.len() implies ks2[i].kv != ks2[j].kv by {
                assert(ks2[i] == ks[i + 1] && ks2[j] == ks[j + 1]);
            }
        }
        assert forall|j: int| 0 <= j < ks2.len() implies (!(#[trigger] ks2[j]).cell ==> decl_ok(
            ks2[j].node)) by {
            assert(ks2[j] == ks[j + 1]);
        }
        lemma_keeps_run(s1, k, ks2, jw - 1);
        // The sources are the arguments' tag locals, which no keep writes.
        assert forall|i: int| 0 <= i < k.av.len() implies get(s1.env, #[trigger] k.av[i]) == get(
            s0.env, k.av[i]) by {
            assert(it.kv != k.av[i]);
        }
        assert(get(s1.env, k.av[it.src as int]) == get(s0.env, k.av[it.src as int]));
        if jw == 0 {
            assert(!keep_fills(s1, k, ks2, jw - 1));
        } else {
            assert(s1.m == s0.m);
            if keep_fills(s0, k, ks, jw) {
                assert(ks2[jw - 1] == ks[jw]);
                assert(keep_fills(s1, k, ks2, jw - 1));
            } else {
                if 0 <= jw - 1 < ks2.len() {
                    assert(ks2[jw - 1] == ks[jw]);
                }
            }
        }
        let r = run(s0, seg_k(k, ks), chs);
        assert(r == run(s1, seg_k(k, ks2), chk_of(ks2.len(), jw - 1)));
        assert forall|j: int| 0 <= j < ks.len() implies #[trigger] get(r->Ok_0.env, ks[j].kv)
            == keep_res(s0, k, ks[j], chs[j]) by {
            if j == 0 {
                assert(forall|j2: int| 0 <= j2 < ks2.len() ==> (#[trigger] ks2[j2]).kv != it.kv) by {
                    assert forall|j2: int| 0 <= j2 < ks2.len() implies (#[trigger] ks2[j2]).kv != it.kv
                        by {
                        assert(ks2[j2] == ks[j2 + 1]);
                    }
                }
            } else {
                assert(ks2[j - 1] == ks[j]);
                assert(chk_of(ks2.len(), jw - 1)[j - 1] == chs[j]);
                if chs[j] is W {
                    assert(jw == j);
                    assert(s1.m.w == s0.m.w);
                }
            }
        }
        assert forall|v: nat| kv_free(ks, v) implies #[trigger] get(r->Ok_0.env, v) == get(s0.env, v)
            by {
            assert(ks[0].kv != v);
            assert(kv_free(ks2, v)) by {
                assert forall|j2: int| 0 <= j2 < ks2.len() implies (#[trigger] ks2[j2]).kv != v by {
                    assert(ks2[j2] == ks[j2 + 1]);
                }
            }
            assert(get(r->Ok_0.env, v) == get(s1.env, v));
        }
    } else {
        assert(!keep_fills(s0, k, ks, jw));
    }
}

/// The raw return of the kept pointers: each gets its tag without the own-reference flag.
pub proof fn lemma_seg_r(c: Cfg, ks: Seq<KItem>, chs: Seq<Ch>)
    requires
        chs.len() == ks.len(),
        forall|i: int, j: int| 0 <= i < j < ks.len() ==> ks[i].kv != ks[j].kv,
    ensures ({
        let r = run(c, seg_r(ks), chs);
        &&& r is Ok
        &&& r->Ok_0.m == c.m
        &&& forall|j: int| 0 <= j < ks.len() ==> #[trigger] get(r->Ok_0.env, ks[j].kv) == plain(get(
            c.env, ks[j].kv))
        &&& forall|v: nat| kv_free(ks, v) ==> #[trigger] get(r->Ok_0.env, v) == get(c.env, v)
    }),
    decreases ks.len(),
{
    if ks.len() > 0 {
        let it = ks[0];
        let st = Stmt::Pass { dst: it.kv, src: it.kv };
        assert(seg_r(ks)[0] == st);
        let ks2 = ks.drop_first();
        assert(seg_r(ks).drop_first() =~= seg_r(ks2));
        let s1 = sstep(c, st, chs[0])->Ok_0;
        assert forall|v: nat| v != it.kv implies #[trigger] get(s1.env, v) == get(c.env, v) by {
            if c.env.dom().contains(v) {
                assert(s1.env[v] == c.env[v]);
            }
        }
        assert(s1.env.dom().contains(it.kv));
        assert(forall|i: int, j: int| 0 <= i < j < ks2.len() ==> ks2[i].kv != ks2[j].kv) by {
            assert forall|i: int, j: int| 0 <= i < j < ks2.len() implies ks2[i].kv != ks2[j].kv by {
                assert(ks2[i] == ks[i + 1] && ks2[j] == ks[j + 1]);
            }
        }
        lemma_seg_r(s1, ks2, chs.drop_first());
        let r = run(c, seg_r(ks), chs);
        assert(r == run(s1, seg_r(ks2), chs.drop_first()));
        assert forall|j: int| 0 <= j < ks.len() implies #[trigger] get(r->Ok_0.env, ks[j].kv) == plain(
            get(c.env, ks[j].kv)) by {
            if j == 0 {
                assert(kv_free(ks2, it.kv)) by {
                    assert forall|j2: int| 0 <= j2 < ks2.len() implies (#[trigger] ks2[j2]).kv != it.kv
                        by {
                        assert(ks2[j2] == ks[j2 + 1]);
                    }
                }
            } else {
                assert(ks2[j - 1] == ks[j]);
            }
        }
        assert forall|v: nat| kv_free(ks, v) implies #[trigger] get(r->Ok_0.env, v) == get(c.env, v)
            by {
            assert(ks[0].kv != v);
            assert(kv_free(ks2, v)) by {
                assert forall|j2: int| 0 <= j2 < ks2.len() implies (#[trigger] ks2[j2]).kv != v by {
                    assert(ks2[j2] == ks[j2 + 1]);
                }
            }
            assert(get(r->Ok_0.env, v) == get(s1.env, v));
        }
    }
}

// =============================================================================================
// Part 2. The keeps applied: the body's return and the stub's are related
// =============================================================================================

/// The keep whose pointer the body left below a `W` it filled (`-1` if there is none): the one
/// keep whose choice fills `W` in the stub.
pub open spec fn kw_index(ks: Seq<KItem>, c1: Cfg, c2: Cfg) -> int {
    if c1.m.w is None && c2.m.w is Some && exists|j: int| 0 <= j < ks.len() && #[trigger] kbelow_w(c2,
        ks[j].kv) {
        choose|j: int| 0 <= j < ks.len() && #[trigger] kbelow_w(c2, ks[j].kv)
    } else {
        -1
    }
}

pub proof fn lemma_kw_index(k: Call, ks: Seq<KItem>, c1: Cfg, c2: Cfg)
    requires keeps_ok(k, ks, c1, c2),
    ensures
        kw_index(ks, c1, c2) >= 0 ==> (0 <= kw_index(ks, c1, c2) < ks.len() && c1.m.w is None
            && c2.m.w is Some && kbelow_w(c2, ks[kw_index(ks, c1, c2)].kv)),
        forall|j: int| 0 <= j < ks.len() ==> (#[trigger] chk_of(ks.len(), kw_index(ks, c1, c2))[j] is W)
            == (c1.m.w is None && c2.m.w is Some && kbelow_w(c2, ks[j].kv)),
{
    let jw = kw_index(ks, c1, c2);
    assert forall|j: int| 0 <= j < ks.len() implies (#[trigger] chk_of(ks.len(), jw)[j] is W) == (
        c1.m.w is None && c2.m.w is Some && kbelow_w(c2, ks[j].kv)) by {
        if c1.m.w is None && c2.m.w is Some && kbelow_w(c2, ks[j].kv) {
            assert(jw >= 0);
            if jw != j {
                if jw < j {
                    assert(!(kbelow_w(c2, ks[jw].kv) && kbelow_w(c2, ks[j].kv)));
                } else {
                    assert(!(kbelow_w(c2, ks[j].kv) && kbelow_w(c2, ks[jw].kv)));
                }
            }
        }
    }
}

/// One kept variable after the return: the body's pointer (its raw return, with `T`'s bit
/// dropped where the body filled `T`) and the stub's (the keep's result).
pub proof fn lemma_keep_var(k: Call, it: KItem, c1: Cfg, c2: Cfg, sf: Cfg, ch: Ch, dw2: bool)
    requires
        cinv(c1),
        cinv(c2),
        keep_ok(k, it, c1, c2),
        it.src < k.av.len(),
        get(sf.env, k.av[it.src as int]) == get(c1.env, k.av[it.src as int]),
        sf.m.w is Some == c1.m.w is Some,
        (ch is W) == (c1.m.w is None && c2.m.w is Some && kbelow_w(c2, it.kv)),
        dw2 ==> (c1.m.w is None && c2.m.w is Some && (get(c1.env, k.av[it.src as int]) is Tag
            ==> !kbelow_w(c2, it.kv))),
    ensures ({
        let dt = c1.m.t is None && c2.m.t is Some;
        let bp = plain(get(c2.env, it.kv));
        var_rel(if dt { drop_t_p(bp) } else { bp }, keep_res(sf, k, it, ch), dw2, false, false)
    }),
{
    lemma_get_ok(c1.m, c1.env, k.av[it.src as int]);
    lemma_get_ok(c2.m, c2.env, it.kv);
}

/// The body's view after the return: `T` dropped where the body filled it.
pub open spec fn bview(c1: Cfg, c2: Cfg, br: Cfg) -> Cfg {
    if c1.m.t is None && c2.m.t is Some { drop_t_c(br) } else { br }
}

pub proof fn lemma_kvars_ok(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, pv: ISet<nat>)
    requires call_wf(k, body, pv), keeps_wf(k, ks),
    ensures kvars_ok(k, ks),
{
    assert forall|j: int, i: int| 0 <= j < ks.len() && 0 <= i < k.av.len() implies (
        #[trigger] ks[j]).kv != #[trigger] k.av[i] by {
        let o = choose|o: int| 0 <= o < k.outs.len() && k.outs[o] == ks[j].kv;
        assert(k.av[i] != k.outs[o]);
    }
}

/// The stub's havoc forgot the outputs; the rest is the body's.
pub open spec fn sf_frame(k: Call, c2: Cfg, sf: Cfg) -> bool {
    forall|v: nat| #[trigger] get(sf.env, v) == (if is_out(k, v) { SPtr::Unknown } else { get(c2.env,
        v) })
}

/// The hypotheses of the keeps' application, at the body's return `c2` and the stub's state
/// after its havoc `sf` (snapshot `c1`).
pub open spec fn kapp_ok(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, pv: ISet<nat>, c1: Cfg, c2: Cfg,
    sf: Cfg) -> bool {
    &&& call_wf(k, body, pv)
    &&& keeps_wf(k, ks)
    &&& cinv(c1) && cinv(c2) && cinv(sf)
    &&& keeps_ok(k, ks, c1, c2)
    &&& crate::watched_stub::rel(c2, sf, c1.m.w is None && c2.m.w is Some, c1.m.t is None && c2.m.t is Some, pv.union(
        avs(k)))
    &&& sf.m.w is Some == c1.m.w is Some
    &&& sf.m.t is Some == c1.m.t is Some
    &&& sf_frame(k, c2, sf)
    &&& forall|i: int| 0 <= i < k.av.len() ==> get(c2.env, #[trigger] k.av[i]) == get(c1.env, k.av[i])
    &&& (c1.m.w is None && c2.m.w is Some) ==> !c2.m.w->Some_0.protected
    &&& (c1.m.t is None && c2.m.t is Some) ==> !c2.m.t->Some_0.protected
    &&& (c1.m.w is None && c1.m.t is Some) ==> inv_wt(c2)
}

pub proof fn lemma_out_not_pv(k: Call, body: Seq<Stmt>, pv: ISet<nat>, v: nat)
    requires call_wf(k, body, pv), is_out(k, v),
    ensures !pv.union(avs(k)).contains(v),
{
    let o = choose|o: int| 0 <= o < k.outs.len() && k.outs[o] == v;
    assert(!pv.contains(k.outs[o]));
    if avs(k).contains(v) {
        let i = choose|i: int| 0 <= i < k.av.len() && k.av[i] == v;
        assert(k.av[i] != k.outs[o]);
    }
}

pub proof fn lemma_av_not_out(k: Call, body: Seq<Stmt>, pv: ISet<nat>, i: int)
    requires call_wf(k, body, pv), 0 <= i < k.av.len(),
    ensures !is_out(k, k.av[i]),
{
    if is_out(k, k.av[i]) {
        let o = choose|o: int| 0 <= o < k.outs.len() && k.outs[o] == k.av[i];
        assert(k.av[i] != k.outs[o]);
    }
}

/// The variables after the keeps and the return.
#[verifier::spinoff_prover]
pub proof fn lemma_keep_env(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, pv: ISet<nat>, c1: Cfg,
    c2: Cfg, sf: Cfg, sk: Cfg, skr: Cfg, br: Cfg)
    requires
        kapp_ok(k, body, ks, pv, c1, c2, sf),
        forall|j: int| 0 <= j < ks.len() ==> #[trigger] get(sk.env, ks[j].kv) == keep_res(sf, k,
            ks[j], chk_of(ks.len(), kw_index(ks, c1, c2))[j]),
        forall|v: nat| kv_free(ks, v) ==> #[trigger] get(sk.env, v) == get(sf.env, v),
        forall|j: int| 0 <= j < ks.len() ==> #[trigger] get(skr.env, ks[j].kv) == plain(get(sk.env,
            ks[j].kv)),
        forall|v: nat| kv_free(ks, v) ==> #[trigger] get(skr.env, v) == get(sk.env, v),
        forall|j: int| 0 <= j < ks.len() ==> #[trigger] get(br.env, ks[j].kv) == plain(get(c2.env,
            ks[j].kv)),
        forall|v: nat| kv_free(ks, v) ==> #[trigger] get(br.env, v) == get(c2.env, v),
        br.m == c2.m,
        cinv(br),
    ensures
        env_rel(bview(c1, c2, br).env, skr.env, c1.m.w is None && c2.m.w is Some && !keep_fills(sf,
            k, ks, kw_index(ks, c1, c2)), false, pv.union(avs(k))),
{
    let n = ks.len();
    let pvf = pv.union(avs(k));
    let dw = c1.m.w is None && c2.m.w is Some;
    let dt = c1.m.t is None && c2.m.t is Some;
    let jw = kw_index(ks, c1, c2);
    let chk = chk_of(n, jw);
    let dw2 = dw && !keep_fills(sf, k, ks, jw);
    let bb = bview(c1, c2, br);
    lemma_kw_index(k, ks, c1, c2);
    if dt {
        lemma_drop_t_c(br);
    }
    assert forall|v: nat| var_rel(#[trigger] get(bb.env, v), get(skr.env, v), dw2, false, pvf.contains(
        v)) by {
        if is_out(k, v) {
            lemma_out_not_pv(k, body, pv, v);
        }
        if exists|j: int| 0 <= j < n && (#[trigger] ks[j]).kv == v {
            let j = choose|j: int| 0 <= j < n && (#[trigger] ks[j]).kv == v;
            let it = ks[j];
            let o = choose|o: int| 0 <= o < k.outs.len() && k.outs[o] == (#[trigger] ks[j]).kv;
            assert(is_out(k, v));
            lemma_out_not_pv(k, body, pv, v);
            assert(it.src < k.av.len());
            lemma_av_not_out(k, body, pv, it.src as int);
            assert(get(sf.env, k.av[it.src as int]) == get(c1.env, k.av[it.src as int])) by {
                assert(get(c2.env, k.av[it.src as int]) == get(c1.env, k.av[it.src as int]));
            }
            assert(keep_ok(k, it, c1, c2));
            assert(dw2 ==> (dw && (get(c1.env, k.av[it.src as int]) is Tag ==> !kbelow_w(c2, it.kv))))
                by {
                if dw2 && get(c1.env, k.av[it.src as int]) is Tag && kbelow_w(c2, it.kv) {
                    assert(chk[j] is W);
                    assert(jw == j);
                    assert(keep_fills(sf, k, ks, jw));
                }
            }
            lemma_keep_var(k, it, c1, c2, sf, chk[j], dw2);
            assert(get(skr.env, v) == plain(get(sk.env, v)));
            assert(get(sk.env, v) == keep_res(sf, k, it, chk[j]));
            assert(get(br.env, v) == plain(get(c2.env, v)));
        } else {
            assert(kv_free(ks, v));
            assert(get(skr.env, v) == get(sf.env, v));
            assert(get(br.env, v) == get(c2.env, v));
            lemma_get_ok(sf.m, sf.env, v);
            lemma_get_ok(c2.m, c2.env, v);
            assert(var_rel(get(c2.env, v), get(sf.env, v), dw, dt, pvf.contains(v)));
        }
    }
}

/// **The keeps applied.** After the body's return and the stub's keeps and return, with the
/// stub's keep filling `W` where the body left its kept pointer below a `W` it filled: the
/// body's state (with `T` dropped where the body filled it) and the stub's are related. `W` is
/// dead only where the body filled it and no keep did; `T` is clean.
#[verifier::spinoff_prover]
pub proof fn lemma_keep_apply(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, pv: ISet<nat>, c1: Cfg,
    c2: Cfg, sf: Cfg)
    requires kapp_ok(k, body, ks, pv, c1, c2, sf),
    ensures ({
        let n = ks.len();
        let jw = kw_index(ks, c1, c2);
        let sk = run(sf, seg_k(k, ks), chk_of(n, jw));
        let br = run(c2, seg_r(ks), nos(n));
        &&& sk is Ok
        &&& br is Ok
        &&& run(sk->Ok_0, seg_r(ks), nos(n)) is Ok
        &&& br->Ok_0.m == c2.m
        &&& cinv(br->Ok_0)
        &&& crate::watched_stub::rel(bview(c1, c2, br->Ok_0), run(sk->Ok_0, seg_r(ks), nos(n))->Ok_0,
            c1.m.w is None && c2.m.w is Some && !keep_fills(sf, k, ks, jw), false, pv.union(avs(k)))
    }),
{
    let n = ks.len();
    let dw = c1.m.w is None && c2.m.w is Some;
    let dt = c1.m.t is None && c2.m.t is Some;
    let jw = kw_index(ks, c1, c2);
    let chk = chk_of(n, jw);
    lemma_kw_index(k, ks, c1, c2);
    lemma_kvars_ok(k, body, ks, pv);
    assert forall|j: int| 0 <= j < n implies (!(#[trigger] ks[j]).cell ==> decl_ok(ks[j].node)) by {
        assert(keep_ok(k, ks[j], c1, c2));
    }
    lemma_keeps_run(sf, k, ks, jw);
    let sk = run(sf, seg_k(k, ks), chk)->Ok_0;
    lemma_run_inv(sf, seg_k(k, ks), chk);
    lemma_seg_r(sk, ks, nos(n));
    lemma_seg_r(c2, ks, nos(n));
    let skr = run(sk, seg_r(ks), nos(n))->Ok_0;
    let br = run(c2, seg_r(ks), nos(n))->Ok_0;
    lemma_run_inv(sk, seg_r(ks), nos(n));
    lemma_run_inv(c2, seg_r(ks), nos(n));
    lemma_keep_env(k, body, ks, pv, c1, c2, sf, sk, skr, br);
    if dt {
        lemma_drop_t_c(br);
    }
    assert(skr.m == keeps_m(sf, k, ks, jw));
    if keep_fills(sf, k, ks, jw) {
        let it = ks[jw];
        assert(keep_ok(k, it, c1, c2));
        lemma_av_not_out(k, body, pv, it.src as int);
        assert(get(sf.env, k.av[it.src as int]) == get(c1.env, k.av[it.src as int])) by {
            assert(get(c2.env, k.av[it.src as int]) == get(c1.env, k.av[it.src as int]));
        }
        lemma_get_ok(c1.m, c1.env, k.av[it.src as int]);
        lemma_get_ok(c2.m, c2.env, it.kv);
        if !dt && c1.m.t is Some {
            assert(inv_wt(c2));
            assert(get(c2.env, it.kv)->Tag_t == c2.m.tw);
        }
    }
}

/// Where the body filled `T`: its real state and the state with `T` dropped are in the drop-`T`
/// relation, with `W` the same.
pub proof fn lemma_dt_start(br: Cfg, pv: ISet<nat>)
    requires cinv(br), br.m.t is Some, !br.m.t->Some_0.protected,
    ensures dt_rel(br, drop_t_c(br), false, pv),
{
    lemma_drop_t_c(br);
}

pub proof fn lemma_dt_rel_sub(b: Cfg, s: Cfg, dw: bool, pv: ISet<nat>, pv2: ISet<nat>)
    requires dt_rel(b, s, dw, pv), pv2.subset_of(pv),
    ensures dt_rel(b, s, dw, pv2),
{
    assert forall|v: nat| pv2.contains(v) && crate::watched_stub::is_own_w(#[trigger] get(b.env, v))
        && !dw && b.m.w->Some_0.protected implies get(s.env, v) == drop_t_p(get(b.env, v)) by {
        assert(pv.contains(v));
    }
}

// =============================================================================================
// Part 3. The call with keeps
// =============================================================================================

/// From the return on, with the relation: a failure of the body's run is one of the stub's.
pub proof fn lemma_tail_rel(k: Call, body: Seq<Stmt>, pv: ISet<nat>, b: Cfg, s: Cfg, dw: bool,
    dt: bool, cont: Seq<Stmt>, chs: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        crate::watched_stub::rel(b, s, dw, dt, pv.union(avs(k))),
        stmts_ok(cont, pv),
        chs.len() == seg_p(k).len() + cont.len(),
        failed(run(b, seg_p(k) + cont, chs)),
    ensures
        exists|chs2: Seq<Ch>| chs2.len() == seg_p(k).len() + cont.len() && failed(
            #[trigger] run(s, seg_p(k) + cont, chs2)),
{
    let p = seg_p(k);
    let pvf = pv.union(avs(k));
    let chp = chs.subrange(0, p.len() as int);
    let chc = chs.subrange(p.len() as int, chs.len() as int);
    assert(chs =~= chp + chc);
    lemma_run_append(b, p, cont, chp, chc);
    lemma_seg_p_ok(k, body, pv);
    let nq = nos(p.len());
    let nc = nos(cont.len());
    if failed(run(b, p, chp)) {
        crate::watched_stub::lemma_sim_run(b, s, dw, dt, pvf, p, chp);
        let chs2 = choose|chs2: Seq<Ch>| chs2.len() == p.len() && failed(#[trigger] run(s, p, chs2));
        lemma_run_append(s, p, cont, chs2, nc);
        assert(failed(run(s, p + cont, chs2 + nc)));
    } else if !(run(s, p, nq) is Ok) {
        lemma_run_append(s, p, cont, nq, nc);
        assert(failed(run(s, p + cont, nq + nc)));
    } else {
        lemma_sim_run_ok(b, s, dw, dt, pvf, p, chp, nq);
        let b2 = run(b, p, chp)->Ok_0;
        let s2 = run(s, p, nq)->Ok_0;
        let (dw2, dt2) = choose|dw2: bool, dt2: bool| #[trigger] crate::watched_stub::rel(run(b, p,
            chp)->Ok_0, run(s, p, nq)->Ok_0, dw2, dt2, pvf) && (dw2 ==> (dw || b.m.w is None)) && (
            dt2 ==> (dt || b.m.t is None));
        assert(pv.subset_of(pvf));
        lemma_rel_sub(b2, s2, dw2, dt2, pvf, pv);
        crate::watched_stub::lemma_sim_run(b2, s2, dw2, dt2, pv, cont, chc);
        let chs3 = choose|chs3: Seq<Ch>| chs3.len() == cont.len() && failed(#[trigger] run(s2, cont,
            chs3));
        lemma_run_append(s, p, cont, nq, chs3);
        assert(failed(run(s, p + cont, nq + chs3)));
    }
}

/// From the return on, with `T` dropped: a failure Kani reports of the real run is one Kani
/// reports of the run without `T`.
pub proof fn lemma_tail_dt(k: Call, body: Seq<Stmt>, pv: ISet<nat>, b: Cfg, s: Cfg,
    cont: Seq<Stmt>, chs: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        dt_rel(b, s, false, pv.union(avs(k))),
        stmts_ok(cont, pv),
        chs.len() == seg_p(k).len() + cont.len(),
        kani_fails(run(b, seg_p(k) + cont, chs)),
    ensures
        exists|chs2: Seq<Ch>| chs2.len() == seg_p(k).len() + cont.len() && kani_fails(
            #[trigger] run(s, seg_p(k) + cont, chs2)),
{
    let p = seg_p(k);
    let pvf = pv.union(avs(k));
    let chp = chs.subrange(0, p.len() as int);
    let chc = chs.subrange(p.len() as int, chs.len() as int);
    assert(chs =~= chp + chc);
    lemma_run_append(b, p, cont, chp, chc);
    lemma_seg_p_ok(k, body, pv);
    lemma_dt_run(b, s, false, pvf, p, chp);
    let chq = choose|chq: Seq<Ch>| #[trigger] dt_fin(b, s, false, pvf, p, chp, chq);
    let nc = nos(cont.len());
    if !(run(b, p, chp) is Ok) {
        lemma_run_append(s, p, cont, chq, nc);
        assert(kani_fails(run(s, p + cont, chq + nc)));
    } else if !(run(s, p, chq) is Ok) {
        lemma_run_append(s, p, cont, chq, nc);
        assert(kani_fails(run(s, p + cont, chq + nc)));
    } else {
        let b2 = run(b, p, chp)->Ok_0;
        let s2 = run(s, p, chq)->Ok_0;
        let dw2 = choose|dw2: bool| #[trigger] dt_rel(run(b, p, chp)->Ok_0, run(s, p, chq)->Ok_0, dw2,
            pvf) && (dw2 ==> (false || b.m.w is None));
        assert(pv.subset_of(pvf));
        lemma_dt_rel_sub(b2, s2, dw2, pvf, pv);
        lemma_dt_run(b2, s2, dw2, pv, cont, chc);
        let chs3 = choose|chs3: Seq<Ch>| #[trigger] dt_fin(b2, s2, dw2, pv, cont, chc, chs3);
        lemma_run_append(s, p, cont, chq, chs3);
        assert(kani_fails(run(s, p + cont, chq + chs3)));
    }
}

pub proof fn lemma_proof_ok_k(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, fresh: bool)
    requires proof_ok_k(k, body, ks, fresh),
    ensures proof_ok(k, body, fresh),
{
    assert forall|c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>| havoc_ok(k, c0, fresh) && che.len()
        == k.cv.len() && chb.len() == body.len() implies #[trigger] proof_inst_ok(k, body, fresh, c0,
        che, chb) by {
        assert(proof_inst_ok_k(k, body, ks, fresh, c0, che, chb));
    }
}

/// The keeps' checks hold of the caller's run where they hold of the proof's instance (the two
/// differ only in the argument variables' own-reference flags).
pub proof fn lemma_keeps_ok_up(k: Call, ks: Seq<KItem>, c1: Cfg, d1: Cfg, c2: Cfg, d2: Cfg)
    requires
        keeps_ok(k, ks, d1, d2),
        c1.m == d1.m,
        c2.m == d2.m,
        eq_up(k, c1.env, d1.env),
        eq_up(k, c2.env, d2.env),
    ensures keeps_ok(k, ks, c1, c2),
{
    assert forall|j: int| 0 <= j < ks.len() implies #[trigger] keep_ok(k, ks[j], c1, c2) by {
        assert(keep_ok(k, ks[j], d1, d2));
        let it = ks[j];
        assert(get(c2.env, it.kv) == get(d2.env, it.kv) || plain(get(c2.env, it.kv)) == plain(get(
            d2.env, it.kv)));
        assert(get(c1.env, k.av[it.src as int]) == get(d1.env, k.av[it.src as int]) || plain(get(
            c1.env, k.av[it.src as int])) == plain(get(d1.env, k.av[it.src as int])));
    }
    assert forall|i: int, j: int| 0 <= i < j < ks.len() && c1.m.w is None && c2.m.w is Some implies !(
        #[trigger] kbelow_w(c2, ks[i].kv) && #[trigger] kbelow_w(c2, ks[j].kv)) by {
        assert(!(kbelow_w(d2, ks[i].kv) && kbelow_w(d2, ks[j].kv)));
        assert(get(c2.env, ks[i].kv) == get(d2.env, ks[i].kv) || plain(get(c2.env, ks[i].kv))
            == plain(get(d2.env, ks[i].kv)));
        assert(get(c2.env, ks[j].kv) == get(d2.env, ks[j].kv) || plain(get(c2.env, ks[j].kv))
            == plain(get(d2.env, ks[j].kv)));
    }
}

/// The proof's obligation at the caller's instance: the body's run passes, with the end check
/// and the keeps' checks.
pub proof fn lemma_call_body_k(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, fresh: bool, pv: ISet<nat>,
    c: Cfg, che: Seq<Ch>, chb: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        proof_ok_k(k, body, ks, fresh),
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
    lemma_proof_ok_k(k, body, ks, fresh);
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
    lemma_obligation_body(k, body, fresh, pv, c0, che, chb);
    lemma_up_run(k, c1, c1_0, body, chb);
    let c2 = run(c1, body, chb)->Ok_0;
    let c2_0 = run(c1_0, body, chb)->Ok_0;
    assert(proof_inst_ok_k(k, body, ks, fresh, c0, che, chb));
    assert(proof_inst_ok(k, body, fresh, c0, che, chb));
    lemma_pbody(c1_0, body, fresh, chb);
    assert(keeps_ok(k, ks, c1_0, c2_0));
    lemma_keeps_ok_up(k, ks, c1, c1_0, c2, c2_0);
}

pub proof fn lemma_no_retag_r(ks: Seq<KItem>)
    ensures no_retag(seg_r(ks)),
{
    assert forall|n: int| 0 <= n < seg_r(ks).len() implies !(#[trigger] seg_r(ks)[n] is Retag) && !(
        seg_r(ks)[n] is Keep) by {
        assert(seg_r(ks)[n] == Stmt::Pass { dst: ks[n].kv, src: ks[n].kv });
    }
}

/// After the body: a failure Kani reports of the body's run from its return on is a failure of
/// the stub's run from its footprint replay on (its havoc, keeps, return).
#[verifier::spinoff_prover]
pub proof fn lemma_after_body_k(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, pv: ISet<nat>, c1: Cfg,
    chb: Seq<Ch>, cont: Seq<Stmt>, chq: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        keeps_wf(k, ks),
        body_unprot(body),
        stmts_ok(cont, pv),
        cinv(c1),
        chb.len() == body.len(),
        run(c1, seg_a(k), nos(k.fp.len())) is Ok,
        run(c1, body, chb) is Ok,
        endcheck(c1.m, run(c1, seg_a(k), nos(k.fp.len()))->Ok_0.m, run(c1, body, chb)->Ok_0.m),
        keeps_ok(k, ks, c1, run(c1, body, chb)->Ok_0),
        chq.len() == ks.len() + seg_p(k).len() + cont.len(),
        kani_fails(run(run(c1, body, chb)->Ok_0, seg_r(ks) + (seg_p(k) + cont), chq)),
    ensures ({
        let cs1 = run(c1, seg_a(k), nos(k.fp.len()))->Ok_0;
        let ss = seg_f(k) + (seg_k(k, ks) + (seg_r(ks) + (seg_p(k) + cont)));
        exists|chs2: Seq<Ch>| chs2.len() == ss.len() && failed(#[trigger] run(cs1, ss, chs2))
    }),
{
    let a = seg_a(k);
    let f = seg_f(k);
    let p = seg_p(k);
    let kk = seg_k(k, ks);
    let r = seg_r(ks);
    let n = ks.len();
    let na = nos(k.fp.len());
    let nf = nos(k.outs.len());
    let nr = nos(n);
    let pvf = pv.union(avs(k));
    let cs1 = run(c1, a, na)->Ok_0;
    let c2 = run(c1, body, chb)->Ok_0;
    lemma_run_inv(c1, a, na);
    lemma_run_inv(c1, body, chb);
    lemma_seg_a_plain(k);
    lemma_run_noretag(c1, a, na, na);
    lemma_seg_f(k, cs1, nf);
    let sf = run(cs1, f, nf)->Ok_0;
    lemma_run_inv(cs1, f, nf);
    lemma_pre_p(k, body, pv, c1, cs1, c2, sf, chb);
    assert forall|v: nat| !is_out(k, v) implies get(cs1.env, v) == get(c1.env, v) && get(c2.env, v)
        == get(c1.env, v) by {
        assert(!writes_in(body, v)) by {
            if writes_in(body, v) {
                let m = choose|m: int| 0 <= m < body.len() && #[trigger] st_writes(body[m], v);
                assert(exists|j: int| 0 <= j < k.outs.len() && k.outs[j] == v);
            }
        }
        lemma_run_frame(c1, body, chb, v);
        assert(!writes_in(a, v));
        lemma_run_frame(c1, a, na, v);
    }
    assert(sf_frame(k, c2, sf));
    assert forall|i: int| 0 <= i < k.av.len() implies get(c2.env, #[trigger] k.av[i]) == get(c1.env,
        k.av[i]) by {
        lemma_av_not_out(k, body, pv, i);
    }
    assert(cinv(c1) && chb.len() == body.len() && run(c1, body, chb) is Ok);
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
    assert(kani_fails(run(br, p + cont, chq_t)));
    if c1.m.t is None && c2.m.t is Some {
        lemma_dt_start(br, pvf);
        lemma_tail_dt(k, body, pv, br, drop_t_c(br), cont, chq_t);
        let ch4 = choose|ch4: Seq<Ch>| ch4.len() == p.len() + cont.len() && kani_fails(
            #[trigger] run(drop_t_c(br), p + cont, ch4));
        lemma_tail_rel(k, body, pv, drop_t_c(br), skr, dw2, false, cont, ch4);
    } else {
        lemma_tail_rel(k, body, pv, br, skr, dw2, false, cont, chq_t);
    }
    let ch5 = choose|ch5: Seq<Ch>| ch5.len() == p.len() + cont.len() && failed(#[trigger] run(skr, p
        + cont, ch5));
    lemma_run_append(cs1, f, kk + (r + (p + cont)), nf, chk + (nr + ch5));
    lemma_run_append(sf, kk, r + (p + cont), chk, nr + ch5);
    lemma_run_append(sk, r, p + cont, nr, ch5);
    let chs2 = nf + (chk + (nr + ch5));
    assert(failed(run(cs1, f + (kk + (r + (p + cont))), chs2)));
}

/// From the call on: if the program with the body fails in some instance as Kani reports it, the
/// program with the stub (and its keeps) fails in some instance.
pub proof fn theorem_call_cont_k(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, fresh: bool,
    pv: ISet<nat>, c: Cfg, cont: Seq<Stmt>, chs: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        keeps_wf(k, ks),
        proof_ok_k(k, body, ks, fresh),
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
            lemma_call_body_k(k, body, ks, fresh, pv, c, che, chb);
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

/// Every instance that reaches the call has the arguments' tags known, and at memory the body
/// allocates no slot filled. (The stub theorem states this of the failing instance; here it is
/// needed of the instance the witness picks, a slot swap or projection of it.)
pub open spec fn call_ok_all(k: Call, fresh: bool, pre: Seq<Stmt>) -> bool {
    forall|chp: Seq<Ch>| chp.len() == pre.len() && #[trigger] run(init_cfg(), pre, chp) is Ok ==> ({
        let c = run(init_cfg(), pre, chp)->Ok_0;
        args_known(k, c) && (fresh ==> (c.m.w is None && c.m.t is None))
    })
}

/// **Stub soundness with keeps, at a placement the proof covered.** A program: a
/// prefix of the caller, a call of `f` whose footprint keeps pointers (`returns`, `stores` of a
/// new borrow), the rest of the caller. If `f`'s proof passed at this byte, with the keeps'
/// checks (`proof_ok_k`), then whenever some instance of the program with `f`'s body fails (any
/// slot), some instance of the program with the stub fails as Kani reports it.
pub proof fn theorem_stub_sound_k(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, fresh: bool,
    pv: ISet<nat>, pre: Seq<Stmt>, cont: Seq<Stmt>, chs: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        keeps_wf(k, ks),
        proof_ok_k(k, body, ks, fresh),
        body_unprot(body),
        stmts_ok(cont, pv),
        chs.len() == pre.len() + call_body_k(k, body, ks).len() + cont.len(),
        failed(run(init_cfg(), pre + (call_body_k(k, body, ks) + cont), chs)),
        call_ok_all(k, fresh, pre),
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
        theorem_call_cont_k(k, body, ks, fresh, pv, c, cont, chr);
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

/// The same, with the body's protectors closed by its shape.
pub proof fn theorem_stub_sound_k_closed(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, fresh: bool,
    pv: ISet<nat>, pre: Seq<Stmt>, cont: Seq<Stmt>, chs: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        keeps_wf(k, ks),
        proof_ok_k(k, body, ks, fresh),
        prot_closed(body),
        stmts_ok(cont, pv),
        chs.len() == pre.len() + call_body_k(k, body, ks).len() + cont.len(),
        failed(run(init_cfg(), pre + (call_body_k(k, body, ks) + cont), chs)),
        call_ok_all(k, fresh, pre),
    ensures
        exists|chs2: Seq<Ch>| chs2.len() == pre.len() + call_stub_k(k, ks).len() + cont.len()
            && kani_fails(#[trigger] run(init_cfg(), pre + (call_stub_k(k, ks) + cont), chs2)),
{
    lemma_prot_closed(body);
    theorem_stub_sound_k(k, body, ks, fresh, pv, pre, cont, chs);
}

} // verus!
