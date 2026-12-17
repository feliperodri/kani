// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Argument tags the havoc keeps unknown, for arguments retagged at the entry: a footprint proof
//! whose instances keep an argument's tag unknown (`watched_fp_havoc_tag` keeps tags above `0xE0`)
//! where the argument is retagged at the function's entry. For raw arguments such a proof proves
//! the footprint for every placement (`theorem_unknown_raw`). For a retagged argument it does not:
//! an entry retag that does not read the byte fills a slot only where the tag is known, and that
//! slot can fail the end check while every instance with the tag unknown passes
//! (`theorem_unknown_ref_counterexample`). The rule that such a protected entry retag from an
//! unknown tag fails as undecided restores the theorem for every entry
//! (`theorem_unknown_ref_ruled`), and Kani then fails the counterexample's proof
//! (`lemma_kd_ruled`).

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_stub::*;
use crate::watched_stub_after_call::{havoc_ok_u, proof_ok_u, forget_args, agree_x, agree_ok, u_vars,
    lemma_agree_x_run, lemma_unknown_inst, lemma_forget_args_get};
use crate::watched_stub_rec::reads_v;

verus! {

// =============================================================================================
// Reads are idempotent
// =============================================================================================

/// A node that takes a read takes it again and stays as it is.
pub proof fn lemma_read_idem_node(n: WNode, k: K)
    requires kstep(n, k, false) is Some,
    ensures kstep(kstep(n, k, false)->Some_0, k, false) == kstep(n, k, false),
{
}

pub proof fn lemma_read_idem(m: SMon, w: bool, t: bool)
    requires sacc(m, w, t, false) is Ok,
    ensures sacc(sacc(m, w, t, false)->Ok_0, w, t, false) == sacc(m, w, t, false),
{
    if m.w is Some {
        lemma_read_idem_node(m.w->Some_0, bk(w));
    }
    if m.t is Some {
        lemma_read_idem_node(m.t->Some_0, bk(t));
    }
}

// =============================================================================================
// The counterexample
// =============================================================================================

/// The first argument's reference: protected, its pointee covers the byte, so its entry retag
/// reads it.
pub open spec fn rq() -> Retag {
    Retag { covers: true, in_cell: false, freeze: true, is_shared: false, is_protected: true,
        is_strong: true }
}

/// The second argument's reference: protected, its pointee does not cover the byte (another part
/// of the same allocation), so its entry retag does not read it.
pub open spec fn rp() -> Retag {
    Retag { covers: false, in_cell: false, freeze: true, is_shared: false, is_protected: true,
        is_strong: true }
}

/// `fn f(q: &mut u8, p: &mut [u8])` at a byte `q` covers and `p` does not, with a footprint
/// that declares nothing at the byte, and a body that reads through `q`.
pub open spec fn kd() -> Call {
    Call { cv: seq![0nat, 1nat], av: seq![2nat, 3nat], entry: seq![Entry::Ref(rq()), Entry::Ref(rp())],
        fp: seq![], ends: seq![0nat, 1nat], outs: seq![] }
}

pub open spec fn bd() -> Seq<Stmt> {
    seq![Stmt::Acc { v: 2nat, wr: false }]
}

/// The harness's tag of `p` is unknown.
pub open spec fn ud() -> ISet<int> {
    ISet::new(|i: int| i == 1)
}

pub proof fn lemma_kd_segs()
    ensures
        seg_e(kd()) == seq![Stmt::Retag { dst: 2nat, src: 0nat, g: rq() }, Stmt::Retag { dst: 3nat,
            src: 1nat, g: rp() }],
        seg_a(kd()) == Seq::<Stmt>::empty(),
        pbody(bd(), false) == bd(),
{
    assert(seg_e(kd()) =~= seq![Stmt::Retag { dst: 2nat, src: 0nat, g: rq() }, Stmt::Retag { dst: 3nat,
        src: 1nat, g: rp() }]) by {
        assert(seg_e(kd())[0] == entry_stmt(kd(), 0));
        assert(seg_e(kd())[1] == entry_stmt(kd(), 1));
    }
    assert(seg_a(kd()) =~= Seq::<Stmt>::empty());
    assert(pbody(bd(), false) =~= bd()) by {
        assert(pbody(bd(), false)[0] == pstmt(bd()[0], false));
    }
}

pub proof fn lemma_run2(c: Cfg, a: Stmt, b: Stmt, ca: Ch, cb: Ch)
    ensures run(c, seq![a, b], seq![ca, cb]) == (match sstep(c, a, ca) {
        SOut::Ok(c2) => sstep(c2, b, cb),
        o => o,
    }),
{
    assert(seq![a, b].drop_first() =~= seq![b]);
    assert(seq![ca, cb].drop_first() =~= seq![cb]);
    if let SOut::Ok(c2) = sstep(c, a, ca) {
        lemma_run_one(c2, b, cb);
    }
}

/// Every instance with `p`'s tag unknown passes: the body's read through `q` is the read of
/// `q`'s entry retag again, which changes no slot.
#[verifier::spinoff_prover]
pub proof fn lemma_kd_unknown_inst(c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>)
    requires havoc_ok_u(kd(), c0, false, ud()), che.len() == 2, chb.len() == 1,
    ensures proof_inst_ok(kd(), bd(), false, c0, che, chb),
{
    lemma_kd_segs();
    let e0 = Stmt::Retag { dst: 2nat, src: 0nat, g: rq() };
    let e1 = Stmt::Retag { dst: 3nat, src: 1nat, g: rp() };
    assert(che =~= seq![che[0], che[1]]);
    lemma_run2(c0, e0, e1, che[0], che[1]);
    assert(kd().entry[0] == Entry::Ref(rq()) && kd().cv[0] == 0nat);
    assert(kd().entry[1] == Entry::Ref(rp()) && kd().cv[1] == 1nat);
    assert(ud().contains(1) && !ud().contains(0));
    assert(plain_tag(get(c0.env, 0nat)));
    assert(get(c0.env, 1nat) is Unknown);
    if let SPtr::Tag { w, t, own } = get(c0.env, 0nat) {
        if let SOut2::Ok(m1) = sacc(c0.m, w, t, false) {
            let (m2, p) = sfill(m1, w, t, rq(), che[0]);
            let c1a = mk(m2, c0.env.insert(2nat, p));
            assert(sstep(c0, e0, che[0]) == SOut::Ok(c1a));
            let c1 = set(c1a, 3nat, SPtr::Unknown);
            assert(sstep(c1a, e1, che[1]) == SOut::Ok(c1));
            assert(run(c0, seg_e(kd()), che) == SOut::Ok(c1));
            assert(run(c1, seg_a(kd()), nos(0)) == SOut::Ok(c1));
            // The body's read.
            assert(get(c1.env, 2nat) == p);
            lemma_read_idem(c0.m, w, t);
            let p2 = p;
            if che[0] is W && m1.w is None {
                assert(m2 == SMon { w: Some(new_wnode(rq())), tw: t, wt: false, ..m1 });
                assert(p2 == SPtr::Tag { w: true, t, own: Own::W });
                assert(sacc(m2, true, t, false) == SOut2::Ok(m2)) by {
                    if m1.t is Some {
                        lemma_read_idem_node(c0.m.t->Some_0, bk(t));
                    }
                }
            } else if che[0] is T && m1.t is None {
                assert(m2 == SMon { t: Some(new_wnode(rq())), wt: w, tw: false, ..m1 });
                assert(sacc(m2, w, true, false) == SOut2::Ok(m2)) by {
                    if m1.w is Some {
                        lemma_read_idem_node(c0.m.w->Some_0, bk(w));
                    }
                }
            } else {
                assert(m2 == m1 && p2 == (SPtr::Tag { w, t, own: Own::No }));
            }
            let b = bd();
            assert(b =~= seq![Stmt::Acc { v: 2nat, wr: false }]);
            lemma_run_one(c1, Stmt::Acc { v: 2nat, wr: false }, chb[0]);
            assert(chb =~= seq![chb[0]]);
            let c2 = run(c1, pbody(b, false), chb);
            assert(c2 == SOut::Ok(c1));
            // The end check: every slot as at the snapshot.
            lemma_step_inv(c0, e0, che[0]);
            if c1.m.w is Some {
                lemma_dom_refl(c1.m.w->Some_0);
            }
            if c1.m.t is Some {
                lemma_dom_refl(c1.m.t->Some_0);
            }
        }
    }
}

pub proof fn lemma_kd_proof_ok_u()
    ensures proof_ok_u(kd(), bd(), false, ud()),
{
    assert forall|c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>| havoc_ok_u(kd(), c0, false, ud()) && che.len()
        == kd().cv.len() && chb.len() == bd().len() implies #[trigger] proof_inst_ok(kd(), bd(), false,
        c0, che, chb) by {
        lemma_kd_unknown_inst(c0, che, chb);
    }
}

/// The instance with `p`'s tag known whose entry retag of `p` fills `W`: the body's read through
/// `q` is foreign to `p`'s protected node, which it makes conflicted, while the footprint's
/// simulation, which has nothing at the byte, leaves it as it was. The end check fails.
pub proof fn lemma_kd_known_fails()
    ensures ({
        let c0 = Cfg { m: SMon { w: None, t: None, tw: false, wt: false }, env: Map::empty().insert(
            0nat, SPtr::Tag { w: false, t: false, own: Own::No }).insert(1nat, SPtr::Tag { w: false,
            t: false, own: Own::No }) };
        &&& havoc_ok(kd(), c0, false)
        &&& !proof_inst_ok(kd(), bd(), false, c0, seq![Ch::No, Ch::W], seq![Ch::No])
    }),
{
    let c0 = Cfg { m: SMon { w: None, t: None, tw: false, wt: false }, env: Map::empty().insert(0nat,
        SPtr::Tag { w: false, t: false, own: Own::No }).insert(1nat, SPtr::Tag { w: false, t: false,
        own: Own::No }) };
    lemma_kd_segs();
    assert forall|i: int| 0 <= i < kd().cv.len() implies (#[trigger] kd().entry[i] is Out || plain_tag(
        get(c0.env, kd().cv[i]))) by {
        assert(kd().cv[0] == 0nat && kd().cv[1] == 1nat);
    }
    assert(env_ok(c0.m, c0.env));
    assert(havoc_ok(kd(), c0, false));
    let e0 = Stmt::Retag { dst: 2nat, src: 0nat, g: rq() };
    let e1 = Stmt::Retag { dst: 3nat, src: 1nat, g: rp() };
    lemma_run2(c0, e0, e1, Ch::No, Ch::W);
    let c1a = set(c0, 2nat, SPtr::Tag { w: false, t: false, own: Own::No });
    assert(sstep(c0, e0, Ch::No) == SOut::Ok(c1a));
    let n = new_wnode(rp());
    let m1 = SMon { w: Some(n), tw: false, wt: false, ..c1a.m };
    let c1 = mk(m1, c1a.env.insert(3nat, SPtr::Tag { w: true, t: false, own: Own::W }));
    assert(get(c1a.env, 1nat) == (SPtr::Tag { w: false, t: false, own: Own::No }));
    assert(sstep(c1a, e1, Ch::W) == SOut::Ok(c1));
    assert(run(c0, seg_e(kd()), seq![Ch::No, Ch::W]) == SOut::Ok(c1));
    assert(run(c1, seg_a(kd()), nos(0)) == SOut::Ok(c1));
    let b = bd();
    lemma_run_one(c1, Stmt::Acc { v: 2nat, wr: false }, Ch::No);
    assert(get(c1.env, 2nat) == (SPtr::Tag { w: false, t: false, own: Own::No }));
    let n2 = w_foreign(n, false)->Some_0;
    assert(n2.perm == (Perm::Reserved { conflicted: true, interior: false }));
    assert(!dom(n, n2));
}

/// **Without the rule, a retagged argument is not covered.** The proof of `kd()`'s footprint passes
/// in every instance with `p`'s tag unknown (all of the code's), yet not in every instance with it
/// known: `theorem_unknown_raw`'s conclusion does not hold for an argument retagged at the entry.
/// (The failing instance's slot is `p`'s node outside its range, which no later event in a program
/// accesses; the obligation's end check is stronger than the stub needs there.)
pub proof fn theorem_unknown_ref_counterexample()
    ensures
        proof_ok_u(kd(), bd(), false, ud()),
        !proof_ok(kd(), bd(), false),
        call_wf(kd(), bd(), ISet::empty()),
        stmts_ok(pbody(bd(), false), ISet::empty()),
        forall|i: int, j: int| 0 <= i < kd().cv.len() && 0 <= j < kd().cv.len() && #[trigger] kd().cv[i]
            == #[trigger] kd().cv[j] ==> (ud().contains(i) == ud().contains(j)),
        kd().entry[1] is Ref && ud().contains(1),
{
    lemma_kd_proof_ok_u();
    lemma_kd_known_fails();
    let c0 = Cfg { m: SMon { w: None, t: None, tw: false, wt: false }, env: Map::empty().insert(0nat,
        SPtr::Tag { w: false, t: false, own: Own::No }).insert(1nat, SPtr::Tag { w: false, t: false,
        own: Own::No }) };
    assert(!proof_inst_ok(kd(), bd(), false, c0, seq![Ch::No, Ch::W], seq![Ch::No]));
    let k = kd();
    let b = bd();
    assert(forall|n: int, v: nat| 0 <= n < b.len() && #[trigger] st_writes(b[n], v) ==> exists|j: int|
        0 <= j < k.outs.len() && k.outs[j] == v) by {
        assert forall|n: int, v: nat| 0 <= n < b.len() && #[trigger] st_writes(b[n], v) implies exists|
            j: int| 0 <= j < k.outs.len() && k.outs[j] == v by {
            assert(b[n] == Stmt::Acc { v: 2nat, wr: false });
        }
    }
    assert forall|n: int| 0 <= n < b.len() implies #[trigger] cv_ok(k, b[n]) by {
        assert(b[n] == Stmt::Acc { v: 2nat, wr: false });
    }
    assert forall|i: int| 0 <= i < k.cv.len() implies ((#[trigger] k.entry[i]) matches Entry::Ref(g)
        ==> g.is_protected) by {
        assert(k.entry[0] == Entry::Ref(rq()) && k.entry[1] == Entry::Ref(rp()));
    }
    lemma_kd_segs();
    assert forall|i: int| 0 <= i < pbody(b, false).len() implies stmt_ok(#[trigger] pbody(b, false)[i],
        ISet::empty()) by {
        assert(pbody(b, false)[i] == Stmt::Acc { v: 2nat, wr: false });
    }
    assert forall|i: int, j: int| 0 <= i < k.cv.len() && 0 <= j < k.cv.len() && #[trigger] k.cv[i]
        == #[trigger] k.cv[j] implies (ud().contains(i) == ud().contains(j)) by {
        assert(k.cv[0] == 0nat && k.cv[1] == 1nat);
    }
    assert(ud().contains(1));
}

// =============================================================================================
// The entry-retag rule: an entry retag from an unknown tag that does not read the byte fails
// =============================================================================================
//
// The code checks the rule in assume mode, which is on exactly around the entry retags of the
// top-level call of the proof's target (`FpAssume`, `watched_fp_assume` at status 1), all of
// them protected: there, a protected retag of a pointer into the tracked allocation from a tag
// above `0xE0` (the model's unknown pointer, `kptr`) that does not read the tracked byte fails as
// undecided. One that reads the byte is undecided already, by its read (`sretag`). The model's
// entry segment holds exactly those retags (`Entry::Ref`; a pointer into another object is
// `Entry::Out`, with no event at the byte), so the rule is a step on `seg_e` only.

/// Whether a retag reads the tracked byte (`sretag`'s read).
pub open spec fn rreads(g: Retag) -> bool {
    g.covers && !new_is_cell(g)
}

/// A step under the rule.
pub open spec fn sstep_r(c: Cfg, st: Stmt, ch: Ch) -> SOut {
    match st {
        Stmt::Retag { src, g, .. } => if g.is_protected && !rreads(g) && get(c.env, src) is Unknown {
            SOut::Unsup
        } else {
            sstep(c, st, ch)
        },
        _ => sstep(c, st, ch),
    }
}

/// A run under the rule.
pub open spec fn run_r(c: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>) -> SOut
    decreases ss.len(),
{
    if ss.len() == 0 {
        SOut::Ok(c)
    } else {
        match sstep_r(c, ss[0], chs[0]) {
            SOut::Ok(c2) => run_r(c2, ss.drop_first(), chs.drop_first()),
            o => o,
        }
    }
}

/// One instance of the proof with the rule: `proof_inst_ok` with the entry run under it.
pub open spec fn proof_inst_ok_r(k: Call, body: Seq<Stmt>, fresh: bool, c0: Cfg, che: Seq<Ch>,
    chb: Seq<Ch>) -> bool {
    match run_r(c0, seg_e(k), che) {
        SOut::Unsup => false,
        SOut::Ub(_) => true,
        SOut::Ok(c1) => match run(c1, seg_a(k), nos(k.fp.len())) {
            SOut::Unsup => false,
            SOut::Ub(_) => true,
            SOut::Ok(cs1) => match run(c1, pbody(body, fresh), chb) {
                SOut::Unsup => false,
                SOut::Ub(w) => !w,
                SOut::Ok(c2) => endcheck(c1.m, cs1.m, c2.m),
            },
        },
    }
}

/// Kani passed the proof with the rule: every instance with the arguments `u` unknown passes.
pub open spec fn proof_ok_ur(k: Call, body: Seq<Stmt>, fresh: bool, u: ISet<int>) -> bool {
    forall|c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>| havoc_ok_u(k, c0, fresh, u) && che.len() == k.cv.len()
        && chb.len() == body.len() ==> #[trigger] proof_inst_ok_r(k, body, fresh, c0, che, chb)
}

/// The rule without its condition on the read gives the same steps: a retag from an unknown
/// pointer that reads the byte is undecided by its read. (The code may test either.)
pub proof fn lemma_rule_reads(c: Cfg, st: Stmt, ch: Ch)
    ensures
        sstep_r(c, st, ch) == (match st {
            Stmt::Retag { src, g, .. } => if g.is_protected && get(c.env, src) is Unknown {
                SOut::Unsup
            } else {
                sstep(c, st, ch)
            },
            _ => sstep(c, st, ch),
        }),
{
}

/// Where the rule does not stop a step, the step is the one without it.
pub proof fn lemma_step_r(c: Cfg, st: Stmt, ch: Ch)
    ensures !(sstep_r(c, st, ch) is Unsup) ==> sstep_r(c, st, ch) == sstep(c, st, ch),
{
}

/// Where the rule does not stop a run, the run is the one without it.
pub proof fn lemma_run_r(c: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>)
    ensures !(run_r(c, ss, chs) is Unsup) ==> run_r(c, ss, chs) == run(c, ss, chs),
    decreases ss.len(),
{
    if ss.len() > 0 {
        lemma_step_r(c, ss[0], chs[0]);
        if let SOut::Ok(c2) = sstep_r(c, ss[0], chs[0]) {
            lemma_run_r(c2, ss.drop_first(), chs.drop_first());
        }
    }
}

/// The rule only adds failures: an instance that passes with it passes without it.
pub proof fn lemma_inst_r(k: Call, body: Seq<Stmt>, fresh: bool, c0: Cfg, che: Seq<Ch>,
    chb: Seq<Ch>)
    requires proof_inst_ok_r(k, body, fresh, c0, che, chb),
    ensures
        proof_inst_ok(k, body, fresh, c0, che, chb),
        run_r(c0, seg_e(k), che) == run(c0, seg_e(k), che),
{
    lemma_run_r(c0, seg_e(k), che);
}

pub proof fn lemma_proof_ok_ur(k: Call, body: Seq<Stmt>, fresh: bool, u: ISet<int>)
    requires proof_ok_ur(k, body, fresh, u),
    ensures proof_ok_u(k, body, fresh, u),
{
    assert forall|c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>| havoc_ok_u(k, c0, fresh, u) && che.len()
        == k.cv.len() && chb.len() == body.len() implies #[trigger] proof_inst_ok(k, body, fresh, c0,
        che, chb) by {
        assert(proof_inst_ok_r(k, body, fresh, c0, che, chb));
        lemma_inst_r(k, body, fresh, c0, che, chb);
    }
}

/// The rule stops a run at a protected retag from a variable that is unknown at the start and
/// that no statement before it writes, unless a statement before it is undefined behavior.
pub proof fn lemma_run_r_stop(c: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>, j: int, v: nat)
    requires
        0 <= j < ss.len(),
        chs.len() == ss.len(),
        ss[j] matches Stmt::Retag { src, g, .. } && src == v && g.is_protected,
        get(c.env, v) is Unknown,
        forall|i: int| 0 <= i < j ==> !st_writes(#[trigger] ss[i], v),
        !(run(c, ss.take(j), chs.take(j)) is Ub),
    ensures run_r(c, ss, chs) is Unsup,
    decreases j,
{
    lemma_step_r(c, ss[0], chs[0]);
    if j == 0 {
        assert(sstep_r(c, ss[0], chs[0]) is Unsup);
    } else {
        let t = ss.take(j);
        let tc = chs.take(j);
        assert(t[0] == ss[0] && tc[0] == chs[0]);
        assert(!st_writes(ss[0], v));
        if let SOut::Ok(c2) = sstep_r(c, ss[0], chs[0]) {
            lemma_step_frame(c, ss[0], chs[0], v);
            assert(t.drop_first() =~= ss.drop_first().take(j - 1));
            assert(tc.drop_first() =~= chs.drop_first().take(j - 1));
            assert forall|i: int| 0 <= i < j - 1 implies !st_writes(#[trigger] ss.drop_first()[i], v)
                by {
                assert(ss.drop_first()[i] == ss[i + 1]);
            }
            assert(ss.drop_first()[j - 1] == ss[j]);
            lemma_run_r_stop(c2, ss.drop_first(), chs.drop_first(), j - 1, v);
        }
    }
}

/// The first argument of `u` that is retagged at the entry.
pub proof fn lemma_first_ref(k: Call, u: ISet<int>, j0: int) -> (j: int)
    requires 0 <= j0 < k.cv.len(), u.contains(j0), k.entry[j0] is Ref,
    ensures
        0 <= j <= j0,
        u.contains(j),
        k.entry[j] is Ref,
        forall|i: int| 0 <= i < j && u.contains(i) ==> !((#[trigger] k.entry[i]) is Ref),
    decreases j0,
{
    if exists|i: int| 0 <= i < j0 && u.contains(i) && (#[trigger] k.entry[i]) is Ref {
        let i = choose|i: int| 0 <= i < j0 && u.contains(i) && (#[trigger] k.entry[i]) is Ref;
        lemma_first_ref(k, u, i)
    } else {
        j0
    }
}

/// The instance with the arguments `u` forgotten is one of Kani's, and agrees with the instance
/// with them known but on their variables.
pub proof fn lemma_forgotten(k: Call, body: Seq<Stmt>, fresh: bool, pv: ISet<nat>, u: ISet<int>,
    b0: Cfg)
    requires
        forall|i: int| 0 <= i < k.cv.len() && u.contains(i) ==> !((#[trigger] k.entry[i]) is Out),
        forall|i: int, j: int| 0 <= i < k.cv.len() && 0 <= j < k.cv.len() && #[trigger] k.cv[i]
            == #[trigger] k.cv[j] ==> (u.contains(i) == u.contains(j)),
        call_wf(k, body, pv),
        havoc_ok(k, b0, fresh),
    ensures ({
        let s0 = mk(b0.m, forget_args(k, b0.env, u));
        &&& havoc_ok_u(k, s0, fresh, u)
        &&& agree_x(b0, s0, u_vars(k, u), pv)
        &&& forall|i: int| 0 <= i < k.cv.len() && u.contains(i) ==> get(s0.env, #[trigger] k.cv[i])
            is Unknown
    }),
{
    let s0 = mk(b0.m, forget_args(k, b0.env, u));
    let xs = u_vars(k, u);
    assert forall|v: nat| #[trigger] get(s0.env, v) == (if exists|i: int| 0 <= i < k.cv.len()
        && u.contains(i) && k.cv[i] == v { SPtr::Unknown } else { get(b0.env, v) }) by {
        lemma_forget_args_get(k, b0.env, u, v);
    }
    assert forall|v: nat| s0.env.dom().contains(v) implies ptr_ok(s0.m, #[trigger] s0.env[v]) by {
        assert(get(s0.env, v) == s0.env[v]);
        lemma_get_ok(b0.m, b0.env, v);
    }
    assert forall|i: int| 0 <= i < k.cv.len() implies (#[trigger] k.entry[i] is Out || (if u.contains(
        i) { get(s0.env, k.cv[i]) is Unknown } else { plain_tag(get(s0.env, k.cv[i])) })) by {
        if !u.contains(i) && !(k.entry[i] is Out) {
            if exists|j: int| 0 <= j < k.cv.len() && u.contains(j) && k.cv[j] == k.cv[i] {
                let j = choose|j: int| 0 <= j < k.cv.len() && u.contains(j) && k.cv[j] == k.cv[i];
                assert(u.contains(j) == u.contains(i));
            }
            assert(plain_tag(get(b0.env, k.cv[i])));
        }
        if u.contains(i) {
            assert(exists|j: int| 0 <= j < k.cv.len() && u.contains(j) && k.cv[j] == k.cv[i]);
        }
    }
    assert(havoc_ok_u(k, s0, fresh, u));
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
            assert(plain_tag(get(b0.env, k.cv[i])));
        }
    }
    assert(agree_x(b0, s0, xs, pv));
    assert forall|i: int| 0 <= i < k.cv.len() && u.contains(i) implies get(s0.env, #[trigger] k.cv[i])
        is Unknown by {
        assert(exists|j: int| 0 <= j < k.cv.len() && u.contains(j) && k.cv[j] == k.cv[i]);
    }
}

/// An entry statement of an argument outside `u`, or of a raw one in it, reads and writes none
/// of their variables but by a raw pass into one.
pub proof fn lemma_entry_agree(k: Call, body: Seq<Stmt>, pv: ISet<nat>, u: ISet<int>, j: int)
    requires
        forall|i: int, j: int| 0 <= i < k.cv.len() && 0 <= j < k.cv.len() && #[trigger] k.cv[i]
            == #[trigger] k.cv[j] ==> (u.contains(i) == u.contains(j)),
        call_wf(k, body, pv),
        0 <= j < k.cv.len(),
        u.contains(j) ==> k.entry[j] is Raw,
    ensures agree_ok(seg_e(k)[j], u_vars(k, u)),
{
    let e = seg_e(k);
    let xs = u_vars(k, u);
    assert(e[j] == entry_stmt(k, j));
    if u.contains(j) {
        assert(xs.contains(k.av[j]));
    } else {
        assert forall|v: nat| #![trigger reads_v(e[j], v)] #![trigger st_writes(e[j], v)] xs.contains(
            v) implies !reads_v(e[j], v) && !st_writes(e[j], v) by {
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

/// An instance with the arguments `u` known, where one of them is retagged at the entry: the
/// instance with them unknown passed with the rule, so its entry is undefined behavior before the
/// first such retag (the rule stops it there otherwise), and so is the known instance's.
#[verifier::spinoff_prover]
pub proof fn lemma_ruled_ref_inst(k: Call, body: Seq<Stmt>, fresh: bool, pv: ISet<nat>, u: ISet<int>,
    b0: Cfg, che: Seq<Ch>, chb: Seq<Ch>, j: int)
    requires
        proof_ok_ur(k, body, fresh, u),
        forall|i: int| 0 <= i < k.cv.len() && u.contains(i) ==> !((#[trigger] k.entry[i]) is Out),
        forall|i: int, j: int| 0 <= i < k.cv.len() && 0 <= j < k.cv.len() && #[trigger] k.cv[i]
            == #[trigger] k.cv[j] ==> (u.contains(i) == u.contains(j)),
        call_wf(k, body, pv),
        havoc_ok(k, b0, fresh),
        che.len() == k.cv.len(),
        chb.len() == body.len(),
        0 <= j < k.cv.len(),
        u.contains(j),
        k.entry[j] is Ref,
        forall|i: int| 0 <= i < j && u.contains(i) ==> !((#[trigger] k.entry[i]) is Ref),
    ensures proof_inst_ok(k, body, fresh, b0, che, chb),
{
    let s0 = mk(b0.m, forget_args(k, b0.env, u));
    let xs = u_vars(k, u);
    let e = seg_e(k);
    lemma_forgotten(k, body, fresh, pv, u, b0);
    assert(proof_inst_ok_r(k, body, fresh, s0, che, chb));
    assert(!(run_r(s0, e, che) is Unsup));
    // The rule's stop at the retag of argument `j`.
    assert(e[j] == entry_stmt(k, j));
    let g = k.entry[j]->Ref_0;
    assert(g.is_protected);
    assert(e[j] == Stmt::Retag { dst: k.av[j], src: k.cv[j], g });
    assert(get(s0.env, k.cv[j]) is Unknown);
    assert forall|i: int| 0 <= i < j implies !st_writes(#[trigger] e[i], k.cv[j]) by {
        assert(e[i] == entry_stmt(k, i));
        assert(k.av[i] != k.cv[j]);
    }
    if !(run(s0, e.take(j), che.take(j)) is Ub) {
        lemma_run_r_stop(s0, e, che, j, k.cv[j]);
    }
    assert(run(s0, e.take(j), che.take(j)) is Ub);
    // The known instance's entry up to `j` ends the same way.
    assert forall|i: int| 0 <= i < e.take(j).len() implies #[trigger] agree_ok(e.take(j)[i], xs) by {
        assert(e.take(j)[i] == e[i]);
        lemma_entry_agree(k, body, pv, u, i);
    }
    lemma_agree_x_run(b0, s0, xs, pv, e.take(j), che.take(j));
    assert(run(b0, e.take(j), che.take(j)) == run(s0, e.take(j), che.take(j)));
    lemma_run_append(b0, e.take(j), e.skip(j), che.take(j), che.skip(j));
    assert(e.take(j) + e.skip(j) =~= e);
    assert(che.take(j) + che.skip(j) =~= che);
    assert(run(b0, e, che) is Ub);
}

/// One instance with the arguments `u` known passes.
pub proof fn lemma_ruled_inst(k: Call, body: Seq<Stmt>, fresh: bool, pv: ISet<nat>, u: ISet<int>,
    b0: Cfg, che: Seq<Ch>, chb: Seq<Ch>)
    requires
        proof_ok_ur(k, body, fresh, u),
        forall|i: int| 0 <= i < k.cv.len() && u.contains(i) ==> !((#[trigger] k.entry[i]) is Out),
        forall|i: int, j: int| 0 <= i < k.cv.len() && 0 <= j < k.cv.len() && #[trigger] k.cv[i]
            == #[trigger] k.cv[j] ==> (u.contains(i) == u.contains(j)),
        call_wf(k, body, pv),
        stmts_ok(pbody(body, fresh), pv),
        havoc_ok(k, b0, fresh),
        che.len() == k.cv.len(),
        chb.len() == body.len(),
    ensures proof_inst_ok(k, body, fresh, b0, che, chb),
{
    if forall|i: int| 0 <= i < k.cv.len() && u.contains(i) ==> (#[trigger] k.entry[i]) is Raw {
        lemma_proof_ok_ur(k, body, fresh, u);
        lemma_unknown_inst(k, body, fresh, pv, u, b0, che, chb);
    } else {
        let j0 = choose|i: int| 0 <= i < k.cv.len() && u.contains(i) && !((#[trigger] k.entry[i])
            is Raw);
        assert(!(k.entry[j0] is Out));
        let j = lemma_first_ref(k, u, j0);
        lemma_ruled_ref_inst(k, body, fresh, pv, u, b0, che, chb, j);
    }
}

/// **The rule restores the theorem for retagged arguments.** A proof that Kani passes with the rule
/// (every instance with the arguments `u` unknown, as `watched_fp_havoc_tag` keeps their tags
/// above `0xE0`) proves the footprint for every placement, whatever the arguments' entries: raw
/// arguments as in `theorem_unknown_raw`; where one of `u` is retagged at the entry, the rule
/// stops every instance that reaches that retag, so Kani passes the proof only if every instance
/// is undefined behavior before it, and then every instance with the tags known is too. (`u`: the
/// arguments into the tracked allocation whose tags the havoc kept, with every argument of the
/// same caller variable as one of them.)
pub proof fn theorem_unknown_ref_ruled(k: Call, body: Seq<Stmt>, fresh: bool, pv: ISet<nat>,
    u: ISet<int>)
    requires
        proof_ok_ur(k, body, fresh, u),
        forall|i: int| 0 <= i < k.cv.len() && u.contains(i) ==> !((#[trigger] k.entry[i]) is Out),
        forall|i: int, j: int| 0 <= i < k.cv.len() && 0 <= j < k.cv.len() && #[trigger] k.cv[i]
            == #[trigger] k.cv[j] ==> (u.contains(i) == u.contains(j)),
        call_wf(k, body, pv),
        stmts_ok(pbody(body, fresh), pv),
    ensures proof_ok(k, body, fresh),
{
    assert forall|c0: Cfg, che: Seq<Ch>, chb: Seq<Ch>| havoc_ok(k, c0, fresh) && che.len() == k.cv.len()
        && chb.len() == body.len() implies #[trigger] proof_inst_ok(k, body, fresh, c0, che, chb) by {
        lemma_ruled_inst(k, body, fresh, pv, u, c0, che, chb);
    }
}

/// The counterexample's shape under the rule: Kani fails its proof as undecided. The instance
/// with no slot stops at `p`'s entry retag, which is protected, does not read the byte, and is
/// from `p`'s unknown tag.
pub proof fn lemma_kd_ruled()
    ensures !proof_ok_ur(kd(), bd(), false, ud()),
{
    let c0 = Cfg { m: SMon { w: None, t: None, tw: false, wt: false }, env: Map::empty().insert(0nat,
        SPtr::Tag { w: false, t: false, own: Own::No }) };
    lemma_kd_segs();
    assert forall|i: int| 0 <= i < kd().cv.len() implies (#[trigger] kd().entry[i] is Out || (if ud(
        ).contains(i) { get(c0.env, kd().cv[i]) is Unknown } else { plain_tag(get(c0.env,
        kd().cv[i])) })) by {
        assert(kd().cv[0] == 0nat && kd().cv[1] == 1nat);
        assert(ud().contains(1) && !ud().contains(0));
    }
    assert(env_ok(c0.m, c0.env));
    assert(havoc_ok_u(kd(), c0, false, ud()));
    let che = seq![Ch::No, Ch::No];
    let chb = seq![Ch::No];
    let e0 = Stmt::Retag { dst: 2nat, src: 0nat, g: rq() };
    let e1 = Stmt::Retag { dst: 3nat, src: 1nat, g: rp() };
    let c1 = set(c0, 2nat, SPtr::Tag { w: false, t: false, own: Own::No });
    assert(sstep_r(c0, e0, Ch::No) == SOut::Ok(c1));
    assert(get(c1.env, 1nat) is Unknown);
    assert(sstep_r(c1, e1, Ch::No) is Unsup);
    assert(seg_e(kd())[0] == e0 && seg_e(kd())[1] == e1);
    assert(seg_e(kd()).drop_first() =~= seq![e1]);
    assert(che.drop_first() =~= seq![Ch::No]);
    assert(seq![e1].drop_first() =~= Seq::<Stmt>::empty());
    assert(run_r(c1, seq![e1], seq![Ch::No]) is Unsup);
    assert(run_r(c0, seg_e(kd()), che) is Unsup);
    assert(!proof_inst_ok_r(kd(), bd(), false, c0, che, chb));
}

} // verus!
