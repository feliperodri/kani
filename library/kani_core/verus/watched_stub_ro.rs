// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! Footprint proofs at a tracked byte in read-only memory (`TRACKED_READ_ONLY`: the memory of a
//! constant, a promoted value, a literal, a static without interior mutability, or what their
//! initial data points to). There every write and every deallocation of the program is undefined
//! behavior whatever the tag (`read_only_write`): the premise, modelled by `rstep`, which fails a
//! writing statement that the borrow rules allow.
//!
//! The proof's caller there holds no tracked borrow (`watched_fp_enter`: both slots free), and
//! that stands for every caller. A real run at such a byte never writes it without failing, so
//! no node there is Disabled or a protected Active one (`jmon`): only a write makes a node Active,
//! and Disabled needs a foreign write or a foreign read of a protected Active node. From such a
//! state no other statement fails for the borrow rules (`lemma_jstep`): a statement fails only by
//! writing, or by reading a pointer whose tag the checks do not know. So the run's verdict depends
//! only on which pointers are unknown, and Kani's run, which knows no more pointers than the real
//! one (`unk_le`), fails at the same statement or earlier, whatever its slots hold
//! (`lemma_rstep_le`, `lemma_rrun_le`). The proof's run from the empty caller shows the body
//! makes no such failure (`theorem_ro_call`), and the stub's run leaves unknown every pointer the
//! body may write. The end check is not needed there: no later event at the byte can tell what
//! the body's reads did to a caller's node, since only a write could, and every write fails.

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_stub::*;
use crate::watched_stub_rec::{head_view, drop_t_p, unf, body_stub};
use crate::watched_stub_keep::{KItem, seg_k, seg_r, call_body_k, call_stub_k, keeps_wf, kvars_ok, kv_free,
    kst, lemma_seg_r, lemma_kvars_ok};
use crate::watched_stub_head_clauses::lemma_view_get;
use crate::watched_stub_own_call::{call_stub_g, seg_g, lemma_seg_g, lemma_pbody_call, lemma_call_wf_pbody,
    lemma_pbody_twice};

verus! {

// =============================================================================================
// The premise: a write or a deallocation at a read-only byte fails
// =============================================================================================

/// A statement that writes the tracked byte: an access that writes, or a deallocation.
pub open spec fn st_wr(st: Stmt) -> bool {
    (st matches Stmt::Acc { wr: true, .. }) || (st is Dealloc)
}

/// A step where the tracked byte is read-only: a write or a deallocation that the borrow rules
/// allow is undefined behavior; one they forbid, or cannot decide, keeps its result.
pub open spec fn rstep(c: Cfg, st: Stmt, ch: Ch) -> SOut {
    if st_wr(st) {
        match sstep(c, st, ch) {
            SOut::Ok(_) => SOut::Ub(true),
            o => o,
        }
    } else {
        sstep(c, st, ch)
    }
}

/// A run where the tracked byte is read-only.
pub open spec fn rrun(c: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>) -> SOut
    decreases ss.len(),
{
    if ss.len() == 0 {
        SOut::Ok(c)
    } else {
        match rstep(c, ss[0], chs[0]) {
            SOut::Ok(c2) => rrun(c2, ss.drop_first(), chs.drop_first()),
            o => o,
        }
    }
}

/// A writing statement never succeeds there.
pub proof fn lemma_rstep_wr(c: Cfg, st: Stmt, ch: Ch)
    requires st_wr(st),
    ensures !(rstep(c, st, ch) is Ok),
{
}

/// A step where only the program's own accesses follow the read-only rule (`ro`): a stub's
/// replayed items do not (`Action::FpItem` asserts only the borrow rules' codes).
pub open spec fn rstepf(c: Cfg, st: Stmt, ch: Ch, ro: bool) -> SOut {
    if ro { rstep(c, st, ch) } else { sstep(c, st, ch) }
}

pub open spec fn rrunf(c: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>, fl: Seq<bool>) -> SOut
    decreases ss.len(),
{
    if ss.len() == 0 {
        SOut::Ok(c)
    } else {
        match rstepf(c, ss[0], chs[0], fl[0]) {
            SOut::Ok(c2) => rrunf(c2, ss.drop_first(), chs.drop_first(), fl.drop_first()),
            o => o,
        }
    }
}

/// Every statement the program's.
pub open spec fn alltrue(n: nat) -> Seq<bool> {
    Seq::new(n, |i: int| true)
}

pub proof fn lemma_rrunf_true(c: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>)
    ensures rrunf(c, ss, chs, alltrue(ss.len())) == rrun(c, ss, chs),
    decreases ss.len(),
{
    if ss.len() > 0 {
        let fl = alltrue(ss.len());
        assert(fl[0]);
        assert(fl.drop_first() == alltrue(ss.drop_first().len()));
        if let SOut::Ok(c2) = rstep(c, ss[0], chs[0]) {
            lemma_rrunf_true(c2, ss.drop_first(), chs.drop_first());
        }
    }
}

/// A run in two parts.
pub proof fn lemma_rrunf_append(c: Cfg, s1: Seq<Stmt>, s2: Seq<Stmt>, ch1: Seq<Ch>, ch2: Seq<Ch>,
    f1: Seq<bool>, f2: Seq<bool>)
    requires ch1.len() == s1.len(), f1.len() == s1.len(),
    ensures
        rrunf(c, s1 + s2, ch1 + ch2, f1 + f2) == (match rrunf(c, s1, ch1, f1) {
            SOut::Ok(c1) => rrunf(c1, s2, ch2, f2),
            o => o,
        }),
    decreases s1.len(),
{
    if s1.len() > 0 {
        assert((s1 + s2)[0] == s1[0]);
        assert((ch1 + ch2)[0] == ch1[0]);
        assert((f1 + f2)[0] == f1[0]);
        assert((s1 + s2).drop_first() == s1.drop_first() + s2);
        assert((ch1 + ch2).drop_first() == ch1.drop_first() + ch2);
        assert((f1 + f2).drop_first() == f1.drop_first() + f2);
        match rstepf(c, s1[0], ch1[0], f1[0]) {
            SOut::Ok(c2) => {
                lemma_rrunf_append(c2, s1.drop_first(), s2, ch1.drop_first(), ch2, f1.drop_first(), f2);
            },
            _ => {},
        }
    } else {
        assert(s1 + s2 == s2);
        assert(ch1 + ch2 == ch2);
        assert(f1 + f2 == f2);
    }
}

/// Where no statement the rule applies to writes, the run is the plain one.
pub proof fn lemma_rrunf_plain(c: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>, fl: Seq<bool>)
    requires
        fl.len() == ss.len(),
        forall|i: int| 0 <= i < ss.len() && #[trigger] fl[i] ==> !st_wr(ss[i]),
    ensures rrunf(c, ss, chs, fl) == run(c, ss, chs),
    decreases ss.len(),
{
    if ss.len() > 0 {
        assert(fl[0] ==> !st_wr(ss[0]));
        let r = ss.drop_first();
        let rf = fl.drop_first();
        assert forall|i: int| 0 <= i < r.len() && #[trigger] rf[i] implies !st_wr(r[i]) by {
            assert(rf[i] == fl[i + 1]);
            assert(r[i] == ss[i + 1]);
        }
        if let SOut::Ok(c2) = sstep(c, ss[0], chs[0]) {
            lemma_rrunf_plain(c2, r, chs.drop_first(), rf);
        }
    }
}

// =============================================================================================
// The real run's slots: no Disabled node, no protected Active one
// =============================================================================================

pub open spec fn jslot(n: Option<WNode>) -> bool {
    match n {
        Some(x) => x.perm != Perm::Disabled && !(x.protected && x.perm == Perm::Active),
        None => true,
    }
}

pub open spec fn jmon(m: SMon) -> bool {
    jslot(m.w) && jslot(m.t)
}

/// A read of such a node succeeds, and leaves such a node.
pub proof fn lemma_jread(x: WNode, k: K)
    requires jslot(Some(x)),
    ensures kstep(x, k, false) is Some, jslot(Some(kstep(x, k, false)->Some_0)),
{
}

/// A read through any pointer succeeds on such slots, and leaves such slots.
pub proof fn lemma_jread_mon(m: SMon, kw: K, kt: K)
    requires jmon(m),
    ensures sapply(m, kw, kt, false) is Ok, jmon(sapply(m, kw, kt, false)->Ok_0),
{
    if m.w is Some {
        lemma_jread(m.w->Some_0, kw);
    }
    if m.t is Some {
        lemma_jread(m.t->Some_0, kt);
    }
}

/// A new borrow's node is never Disabled or Active.
pub proof fn lemma_new_wnode_j(g: Retag)
    ensures jslot(Some(new_wnode(g))),
{
}

/// A statement that a real run makes, other than a write: Kani's keeps are a stub's own.
pub open spec fn st_real(st: Stmt) -> bool {
    !st_wr(st) && !(st is Keep)
}

/// **No other statement fails for the borrow rules there.** From slots with no Disabled node and
/// no protected Active one, a statement that does not write fails only as undecided, and keeps
/// the slots so.
pub proof fn lemma_jstep(c: Cfg, st: Stmt, ch: Ch)
    requires jmon(c.m), st_real(st),
    ensures
        !(sstep(c, st, ch) is Ub),
        sstep(c, st, ch) is Ok ==> jmon(sstep(c, st, ch)->Ok_0.m),
{
    match st {
        Stmt::Acc { v, wr } => {
            if let SPtr::Tag { w, t, .. } = get(c.env, v) {
                lemma_jread_mon(c.m, bk(w), bk(t));
            }
        },
        Stmt::Retag { dst, src, g } => {
            if let SPtr::Tag { w, t, own } = get(c.env, src) {
                if g.covers && !new_is_cell(g) {
                    lemma_jread_mon(c.m, bk(w), bk(t));
                }
                lemma_new_wnode_j(g);
            }
        },
        Stmt::End { v } => {
            match get(c.env, v) {
                SPtr::Tag { own: Own::W, .. } => {
                    if c.m.w is Some && s_end(c.m.w->Some_0) {
                        assert(!s_end_write(c.m.w->Some_0));
                        lemma_jread_mon(c.m, K::L, kt_of_w_end(c.m));
                    }
                },
                SPtr::Tag { own: Own::T, .. } => {
                    if c.m.t is Some && s_end(c.m.t->Some_0) {
                        assert(!s_end_write(c.m.t->Some_0));
                        lemma_jread_mon(c.m, kw_of_t_end(c.m), K::L);
                    }
                },
                _ => {},
            }
        },
        _ => {},
    }
}

// =============================================================================================
// The verdict depends only on which pointers are unknown
// =============================================================================================

/// Every pointer unknown in the first environment is unknown in the second.
pub open spec fn unk_le(b: Map<nat, SPtr>, s: Map<nat, SPtr>) -> bool {
    forall|v: nat| (#[trigger] get(b, v)) is Unknown ==> get(s, v) is Unknown
}

pub proof fn lemma_unk_le_set(b: Map<nat, SPtr>, s: Map<nat, SPtr>, v: nat, p: SPtr, q: SPtr)
    requires unk_le(b, s), p is Unknown ==> q is Unknown,
    ensures unk_le(b.insert(v, p), s.insert(v, q)),
{
    assert forall|x: nat| (#[trigger] get(b.insert(v, p), x)) is Unknown implies get(s.insert(v, q), x)
        is Unknown by {
        if x != v {
            assert(get(b.insert(v, p), x) == get(b, x));
            assert(get(s.insert(v, q), x) == get(s, x));
        } else {
            assert(get(b.insert(v, p), x) == p);
            assert(get(s.insert(v, q), x) == q);
        }
    }
}

/// **One statement.** The real run's state `b` (no Disabled, no protected Active node) and Kani's
/// `s`, which knows no pointer `b` does not: where `b`'s step fails, so does `s`'s, whatever its
/// slots and its choice; where both go on, the relation and `b`'s slots stay so. `s`'s statement
/// may be the proof's version of `b`'s (`pstmt`), which fails where it differs.
pub proof fn lemma_rstep_le(b: Cfg, s: Cfg, st: Stmt, st2: Stmt, chb: Ch, chs: Ch)
    requires
        jmon(b.m),
        !(st is Keep),
        unk_le(b.env, s.env),
        st2 == st || st2 == Stmt::Wild,
    ensures
        !(rstep(b, st, chb) is Ok) ==> !(rstep(s, st2, chs) is Ok),
        (rstep(b, st, chb) is Ok && rstep(s, st2, chs) is Ok) ==> jmon(rstep(b, st, chb)->Ok_0.m)
            && unk_le(rstep(b, st, chb)->Ok_0.env, rstep(s, st2, chs)->Ok_0.env),
{
    if st2 == Stmt::Wild {
        assert(!(rstep(s, st2, chs) is Ok));
    } else if st_wr(st) {
        lemma_rstep_wr(s, st, chs);
        lemma_rstep_wr(b, st, chb);
    } else {
        lemma_jstep(b, st, chb);
        match st {
            Stmt::Acc { v, .. } => {
                assert(get(b.env, v) is Unknown ==> get(s.env, v) is Unknown);
            },
            Stmt::Retag { dst, src, g } => {
                assert(get(b.env, src) is Unknown ==> get(s.env, src) is Unknown);
                if rstep(b, st, chb) is Ok && rstep(s, st, chs) is Ok {
                    let b2 = rstep(b, st, chb)->Ok_0;
                    let s2 = rstep(s, st, chs)->Ok_0;
                    assert(b2.env == b.env.insert(dst, get(b2.env, dst)));
                    assert(s2.env == s.env.insert(dst, get(s2.env, dst)));
                    lemma_unk_le_set(b.env, s.env, dst, get(b2.env, dst), get(s2.env, dst));
                }
            },
            Stmt::Check { v, on } => {
                assert(get(b.env, v) is Unknown ==> get(s.env, v) is Unknown);
            },
            Stmt::Copy { dst, src } => {
                lemma_unk_le_set(b.env, s.env, dst, get(b.env, src), get(s.env, src));
            },
            Stmt::Pass { dst, src } => {
                lemma_unk_le_set(b.env, s.env, dst, plain(get(b.env, src)), plain(get(s.env, src)));
            },
            Stmt::Forget { dst } => {
                lemma_unk_le_set(b.env, s.env, dst, SPtr::Unknown, SPtr::Unknown);
            },
            Stmt::Root { dst } => {
                let p = SPtr::Tag { w: false, t: false, own: Own::No };
                lemma_unk_le_set(b.env, s.env, dst, p, p);
            },
            _ => {},
        }
    }
}

// =============================================================================================
// Runs
// =============================================================================================

/// No keep: the statements of a real run (Kani's keeps are a stub's own).
pub open spec fn no_keep(ss: Seq<Stmt>) -> bool {
    forall|i: int| 0 <= i < ss.len() ==> !(#[trigger] ss[i] is Keep)
}

/// Kani's statements: each the real one, or `Wild` (the proof's version, `pstmt`, of an
/// exposure, an indirect call, or a deallocation where the proof does not allow one).
pub open spec fn ss_le(ss: Seq<Stmt>, ss2: Seq<Stmt>) -> bool {
    &&& ss2.len() == ss.len()
    &&& forall|i: int| 0 <= i < ss.len() ==> (#[trigger] ss2[i] == ss[i] || ss2[i] == Stmt::Wild)
}

/// **A run.** Where the real run fails, Kani's fails at the same statement or earlier, whatever
/// its slots and choices; where both end, the relation and the real run's slots stay so.
pub proof fn lemma_rrun_le(b: Cfg, s: Cfg, ss: Seq<Stmt>, ss2: Seq<Stmt>, chb: Seq<Ch>,
    chs: Seq<Ch>)
    requires
        jmon(b.m),
        no_keep(ss),
        ss_le(ss, ss2),
        unk_le(b.env, s.env),
        chb.len() == ss.len(),
        chs.len() == ss.len(),
    ensures
        !(rrun(b, ss, chb) is Ok) ==> !(rrun(s, ss2, chs) is Ok),
        (rrun(b, ss, chb) is Ok && rrun(s, ss2, chs) is Ok) ==> jmon(rrun(b, ss, chb)->Ok_0.m)
            && unk_le(rrun(b, ss, chb)->Ok_0.env, rrun(s, ss2, chs)->Ok_0.env),
    decreases ss.len(),
{
    if ss.len() > 0 {
        assert(!(ss[0] is Keep));
        assert(ss2[0] == ss[0] || ss2[0] == Stmt::Wild);
        lemma_rstep_le(b, s, ss[0], ss2[0], chb[0], chs[0]);
        let bo = rstep(b, ss[0], chb[0]);
        let so = rstep(s, ss2[0], chs[0]);
        if bo is Ok && so is Ok {
            let r = ss.drop_first();
            let r2 = ss2.drop_first();
            assert(no_keep(r)) by {
                assert forall|i: int| 0 <= i < r.len() implies !(#[trigger] r[i] is Keep) by {
                    assert(r[i] == ss[i + 1]);
                }
            }
            assert(ss_le(r, r2)) by {
                assert forall|i: int| 0 <= i < r.len() implies (#[trigger] r2[i] == r[i] || r2[i]
                    == Stmt::Wild) by {
                    assert(r[i] == ss[i + 1]);
                    assert(r2[i] == ss2[i + 1]);
                }
            }
            lemma_rrun_le(bo->Ok_0, so->Ok_0, r, r2, chb.drop_first(), chs.drop_first());
        }
    }
}

/// A run in two parts.
pub proof fn lemma_rrun_append(c: Cfg, s1: Seq<Stmt>, s2: Seq<Stmt>, ch1: Seq<Ch>, ch2: Seq<Ch>)
    requires ch1.len() == s1.len(),
    ensures
        rrun(c, s1 + s2, ch1 + ch2) == (match rrun(c, s1, ch1) {
            SOut::Ok(c1) => rrun(c1, s2, ch2),
            o => o,
        }),
    decreases s1.len(),
{
    if s1.len() > 0 {
        assert((s1 + s2)[0] == s1[0]);
        assert((ch1 + ch2)[0] == ch1[0]);
        assert((s1 + s2).drop_first() == s1.drop_first() + s2);
        assert((ch1 + ch2).drop_first() == ch1.drop_first() + ch2);
        match rstep(c, s1[0], ch1[0]) {
            SOut::Ok(c2) => {
                lemma_rrun_append(c2, s1.drop_first(), s2, ch1.drop_first(), ch2);
            },
            _ => {},
        }
    } else {
        assert(s1 + s2 == s2);
        assert(ch1 + ch2 == ch2);
    }
}

/// A read-only run that ends is the run: it wrote nothing.
pub proof fn lemma_rrun_run(c: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>)
    requires rrun(c, ss, chs) is Ok,
    ensures run(c, ss, chs) == rrun(c, ss, chs),
    decreases ss.len(),
{
    if ss.len() > 0 {
        if st_wr(ss[0]) {
            lemma_rstep_wr(c, ss[0], chs[0]);
        }
        assert(rstep(c, ss[0], chs[0]) == sstep(c, ss[0], chs[0]));
        lemma_rrun_run(rstep(c, ss[0], chs[0])->Ok_0, ss.drop_first(), chs.drop_first());
    }
}

// =============================================================================================
// The proof's caller with no tracked borrow
// =============================================================================================

/// No slot filled.
pub open spec fn empty_m() -> SMon {
    SMon { w: None, t: None, tw: false, wt: false }
}

/// From no slot and with no choice, no step fails for the borrow rules, and no slot is filled.
pub proof fn lemma_empty_step(c: Cfg, st: Stmt)
    requires c.m == empty_m(),
    ensures
        !(sstep(c, st, Ch::No) is Ub),
        sstep(c, st, Ch::No) is Ok ==> sstep(c, st, Ch::No)->Ok_0.m == empty_m(),
{
}

/// From no slot and with no choice, a run's only failures are a write (`Ub(true)`) and
/// the undecided ones; no slot is filled.
pub proof fn lemma_empty_rrun(c: Cfg, ss: Seq<Stmt>)
    requires c.m == empty_m(), no_keep(ss),
    ensures
        rrun(c, ss, nos(ss.len())) != SOut::Ub(false),
        rrun(c, ss, nos(ss.len())) is Ok ==> rrun(c, ss, nos(ss.len()))->Ok_0.m == empty_m(),
    decreases ss.len(),
{
    if ss.len() > 0 {
        let chs = nos(ss.len());
        assert(chs[0] == Ch::No);
        assert(!(ss[0] is Keep));
        lemma_empty_step(c, ss[0]);
        let r = ss.drop_first();
        assert(no_keep(r)) by {
            assert forall|i: int| 0 <= i < r.len() implies !(#[trigger] r[i] is Keep) by {
                assert(r[i] == ss[i + 1]);
            }
        }
        assert(chs.drop_first() == nos(r.len()));
        if let SOut::Ok(c2) = rstep(c, ss[0], chs[0]) {
            lemma_empty_rrun(c2, r);
        }
    }
}

/// The same without the read-only rule (the stub's replay, the footprint's simulation).
pub proof fn lemma_empty_run(c: Cfg, ss: Seq<Stmt>)
    requires c.m == empty_m(), no_keep(ss),
    ensures
        !(run(c, ss, nos(ss.len())) is Ub),
        run(c, ss, nos(ss.len())) is Ok ==> run(c, ss, nos(ss.len()))->Ok_0.m == empty_m(),
    decreases ss.len(),
{
    if ss.len() > 0 {
        let chs = nos(ss.len());
        assert(chs[0] == Ch::No);
        assert(!(ss[0] is Keep));
        lemma_empty_step(c, ss[0]);
        let r = ss.drop_first();
        assert(no_keep(r)) by {
            assert forall|i: int| 0 <= i < r.len() implies !(#[trigger] r[i] is Keep) by {
                assert(r[i] == ss[i + 1]);
            }
        }
        assert(chs.drop_first() == nos(r.len()));
        if let SOut::Ok(c2) = sstep(c, ss[0], chs[0]) {
            lemma_empty_run(c2, r);
        }
    }
}

/// One instance of the proof where the tracked byte is read-only, for a caller `c0` with no
/// tracked borrow and with no choice: the footprint's simulation runs without the read-only rule
/// (it is no access of the program), the body with it where `fl` says the statement is the
/// program's own (an inner stub's replayed items are not).
pub open spec fn proof_inst_ro(k: Call, body: Seq<Stmt>, fresh: bool, c0: Cfg, fl: Seq<bool>) -> bool {
    match run(c0, seg_e(k), nos(k.cv.len())) {
        SOut::Unsup => false,
        SOut::Ub(_) => true,
        SOut::Ok(c1) => match run(c1, seg_a(k), nos(k.fp.len())) {
            SOut::Unsup => false,
            SOut::Ub(_) => true,
            SOut::Ok(cs1) => match rrunf(c1, pbody(body, fresh), nos(body.len()), fl) {
                SOut::Unsup => false,
                SOut::Ub(w) => !w,
                SOut::Ok(c2) => endcheck(c1.m, cs1.m, c2.m),
            },
        },
    }
}

/// **The proof passed at a read-only byte**, where its caller holds no tracked borrow
/// (`watched_fp_enter`'s assumption `!TRACKED_READ_ONLY || s.chosen == 0`): the instances with no
/// choice, which Kani's proof checks among the others.
pub open spec fn proof_ok_ro(k: Call, body: Seq<Stmt>, fresh: bool, fl: Seq<bool>) -> bool {
    forall|c0: Cfg| havoc_ok(k, c0, fresh) && c0.m == empty_m() ==> #[trigger] proof_inst_ro(k, body,
        fresh, c0, fl)
}

/// A pointer with its bits cleared: the same pointer known or unknown, above no slot.
pub open spec fn clear_p(p: SPtr) -> SPtr {
    match p {
        SPtr::Tag { .. } => SPtr::Tag { w: false, t: false, own: Own::No },
        SPtr::Unknown => SPtr::Unknown,
    }
}

/// The proof's caller that stands for the real caller `b`: no slot, and `b`'s pointers, the
/// same ones unknown, above no slot.
pub open spec fn ro_caller(b: Cfg) -> Cfg {
    Cfg { m: empty_m(), env: Map::new(b.env.dom(), |v: nat| clear_p(b.env[v])) }
}

pub proof fn lemma_ro_caller(k: Call, b: Cfg, fresh: bool)
    requires args_known(k, b),
    ensures
        havoc_ok(k, ro_caller(b), fresh),
        unk_le(b.env, ro_caller(b).env),
        forall|v: nat| (#[trigger] get(ro_caller(b).env, v)) is Unknown == get(b.env, v) is Unknown,
{
    let c0 = ro_caller(b);
    assert forall|v: nat| (#[trigger] get(c0.env, v)) == clear_p(get(b.env, v)) by {}
    assert forall|i: int| 0 <= i < k.cv.len() implies (#[trigger] k.entry[i] is Out || plain_tag(get(
        c0.env, k.cv[i]))) by {
        assert(get(c0.env, k.cv[i]) == clear_p(get(b.env, k.cv[i])));
    }
    assert forall|v: nat| c0.env.dom().contains(v) implies ptr_ok(c0.m, #[trigger] c0.env[v]) by {
        assert(c0.env[v] == clear_p(b.env[v]));
    }
}

// =============================================================================================
// A call
// =============================================================================================

/// No statement of the run writes the tracked byte.
pub open spec fn no_wr(ss: Seq<Stmt>) -> bool {
    forall|i: int| 0 <= i < ss.len() ==> !st_wr(#[trigger] ss[i])
}

/// Without a writing statement the read-only run is the run.
pub proof fn lemma_rrun_nowr(c: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>)
    requires no_wr(ss), chs.len() == ss.len(),
    ensures rrun(c, ss, chs) == run(c, ss, chs),
    decreases ss.len(),
{
    if ss.len() > 0 {
        assert(!st_wr(ss[0]));
        let r = ss.drop_first();
        assert(no_wr(r)) by {
            assert forall|i: int| 0 <= i < r.len() implies !st_wr(#[trigger] r[i]) by {
                assert(r[i] == ss[i + 1]);
            }
        }
        if let SOut::Ok(c2) = sstep(c, ss[0], chs[0]) {
            lemma_rrun_nowr(c2, r, chs.drop_first());
        }
    }
}

/// The function's entry and the footprint's simulation have no keep; the entry no write.
pub proof fn lemma_segs_plain(k: Call)
    ensures no_keep(seg_e(k)), no_wr(seg_e(k)), no_keep(seg_a(k)),
{
    assert forall|i: int| 0 <= i < seg_e(k).len() implies !(#[trigger] seg_e(k)[i] is Keep) by {
        assert(seg_e(k)[i] == entry_stmt(k, i));
    }
    assert forall|i: int| 0 <= i < seg_e(k).len() implies !st_wr(#[trigger] seg_e(k)[i]) by {
        assert(seg_e(k)[i] == entry_stmt(k, i));
    }
    assert forall|i: int| 0 <= i < seg_a(k).len() implies !(#[trigger] seg_a(k)[i] is Keep) by {}
}

/// The proof's version of the body: each statement the body's or `Wild`.
pub proof fn lemma_pbody_le(body: Seq<Stmt>, fresh: bool)
    requires no_keep(body),
    ensures ss_le(body, pbody(body, fresh)), no_keep(pbody(body, fresh)),
{
    assert forall|i: int| 0 <= i < body.len() implies (#[trigger] pbody(body, fresh)[i] == body[i]
        || pbody(body, fresh)[i] == Stmt::Wild) by {
        assert(pbody(body, fresh)[i] == pstmt(body[i], fresh));
    }
    assert forall|i: int| 0 <= i < pbody(body, fresh).len() implies !(
        #[trigger] pbody(body, fresh)[i] is Keep) by {
        assert(pbody(body, fresh)[i] == pstmt(body[i], fresh));
        assert(!(body[i] is Keep));
    }
}

/// The function's return: protector ends and forgets.
pub proof fn lemma_seg_p_shape(k: Call)
    ensures forall|i: int| 0 <= i < seg_p(k).len() ==> (#[trigger] seg_p(k)[i] is End || seg_p(k)[i]
        is Forget),
{
    let a = Seq::new(k.ends.len(), |j: int| Stmt::End { v: k.av[k.ends[j] as int] });
    let b = Seq::new(k.av.len(), |i: int| Stmt::Forget { dst: k.av[i] });
    assert(seg_p(k) == a + b);
    assert forall|i: int| 0 <= i < seg_p(k).len() implies (#[trigger] seg_p(k)[i] is End || seg_p(k)[i]
        is Forget) by {
        if i < a.len() {
            assert(seg_p(k)[i] == a[i]);
        } else {
            assert(seg_p(k)[i] == b[i - a.len()]);
        }
    }
}

/// Protector ends and forgets never fail from such slots, and keep them so.
pub proof fn lemma_rrun_ends(c: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>)
    requires
        jmon(c.m),
        chs.len() == ss.len(),
        forall|i: int| 0 <= i < ss.len() ==> (#[trigger] ss[i] is End || ss[i] is Forget),
    ensures rrun(c, ss, chs) is Ok, jmon(rrun(c, ss, chs)->Ok_0.m),
    decreases ss.len(),
{
    if ss.len() > 0 {
        assert(ss[0] is End || ss[0] is Forget);
        lemma_jstep(c, ss[0], chs[0]);
        assert(rstep(c, ss[0], chs[0]) is Ok);
        let r = ss.drop_first();
        assert forall|i: int| 0 <= i < r.len() implies (#[trigger] r[i] is End || r[i] is Forget) by {
            assert(r[i] == ss[i + 1]);
        }
        lemma_rrun_ends(rstep(c, ss[0], chs[0])->Ok_0, r, chs.drop_first());
    }
}

/// **A call at a read-only byte.** Where the proof passed for the caller with no tracked borrow
/// (`proof_ok_ro`), the call with the body never fails there for a real caller, whose slots hold
/// no Disabled node and no protected Active one, and leaves them so: the proof's instance for the
/// caller with no slot and the same pointers known runs the body's statements, or `Wild` where it
/// does not allow one, with no choice, and fails only by writing or on a pointer it does not know
/// (`lemma_empty_rrun`); the real run fails no earlier (`lemma_rrun_le`).
pub proof fn theorem_ro_call(k: Call, body: Seq<Stmt>, fresh: bool, pv: ISet<nat>, b: Cfg,
    chb: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        proof_ok_ro(k, body, fresh, alltrue(body.len())),
        no_keep(body),
        jmon(b.m),
        args_known(k, b),
        chb.len() == call_body(k, body).len(),
    ensures
        rrun(b, call_body(k, body), chb) is Ok,
        jmon(rrun(b, call_body(k, body), chb)->Ok_0.m),
{
    let e = seg_e(k);
    let p = seg_p(k);
    let ne = e.len();
    let nb = body.len();
    let che = chb.subrange(0, ne as int);
    let chbo = chb.subrange(ne as int, (ne + nb) as int);
    let chp = chb.subrange((ne + nb) as int, chb.len() as int);
    assert(call_body(k, body) =~= e + (body + p));
    assert(chb =~= che + (chbo + chp));
    lemma_rrun_append(b, e, body + p, che, chbo + chp);
    lemma_rrun_append(rrun(b, e, che)->Ok_0, body, p, chbo, chp);
    // The proof's instance for this caller: no slot, the same pointers known, no choice.
    let c0 = ro_caller(b);
    lemma_ro_caller(k, b, fresh);
    let che0 = nos(k.cv.len());
    let chb0 = nos(body.len());
    assert(proof_inst_ro(k, body, fresh, c0, alltrue(body.len())));
    lemma_segs_plain(k);
    lemma_empty_run(c0, e);
    assert(run(c0, e, che0) is Ok);
    let p1 = run(c0, e, che0)->Ok_0;
    // The real entry goes on where the proof's does.
    lemma_rrun_nowr(b, e, che);
    lemma_rrun_nowr(c0, e, che0);
    assert(ss_le(e, e));
    lemma_rrun_le(b, c0, e, e, che, che0);
    assert(rrun(b, e, che) is Ok);
    let b1 = rrun(b, e, che)->Ok_0;
    // The footprint's simulation from no slot.
    lemma_empty_run(p1, seg_a(k));
    assert(run(p1, seg_a(k), nos(k.fp.len())) is Ok);
    // The body: the proof's run ends, so the real one does.
    lemma_pbody_le(body, fresh);
    lemma_empty_rrun(p1, pbody(body, fresh));
    lemma_rrunf_true(p1, pbody(body, fresh), chb0);
    assert(rrun(p1, pbody(body, fresh), chb0) is Ok);
    lemma_rrun_le(b1, p1, body, pbody(body, fresh), chbo, chb0);
    assert(rrun(b1, body, chbo) is Ok);
    let b2 = rrun(b1, body, chbo)->Ok_0;
    // The return.
    lemma_seg_p_shape(k);
    lemma_rrun_ends(b2, p, chp);
}

/// Forgetting a list of variables makes each unknown.
pub proof fn lemma_forgets(c: Cfg, xs: Seq<nat>, chs: Seq<Ch>)
    requires chs.len() == xs.len(),
    ensures ({
        let ss = Seq::new(xs.len(), |i: int| Stmt::Forget { dst: xs[i] });
        &&& run(c, ss, chs) is Ok
        &&& forall|i: int| 0 <= i < xs.len() ==> (#[trigger] get(run(c, ss, chs)->Ok_0.env, xs[i])) is Unknown
        &&& forall|v: nat| !xs.contains(v) ==> #[trigger] get(run(c, ss, chs)->Ok_0.env, v) == get(c.env, v)
    }),
    decreases xs.len(),
{
    let ss = Seq::new(xs.len(), |i: int| Stmt::Forget { dst: xs[i] });
    if xs.len() > 0 {
        let c2 = set(c, xs[0], SPtr::Unknown);
        let r = xs.drop_first();
        let rs = Seq::new(r.len(), |i: int| Stmt::Forget { dst: r[i] });
        assert(ss.drop_first() =~= rs);
        assert(ss[0] == Stmt::Forget { dst: xs[0] });
        lemma_forgets(c2, r, chs.drop_first());
        let c3 = run(c2, rs, chs.drop_first())->Ok_0;
        assert(run(c, ss, chs) == run(c2, rs, chs.drop_first()));
        assert forall|i: int| 0 <= i < xs.len() implies (#[trigger] get(c3.env, xs[i])) is Unknown by {
            if i > 0 {
                assert(xs[i] == r[i - 1]);
            } else if r.contains(xs[0]) {
                let j = choose|j: int| 0 <= j < r.len() && r[j] == xs[0];
                assert(get(c3.env, r[j]) is Unknown);
            } else {
                assert(get(c3.env, xs[0]) == get(c2.env, xs[0]));
            }
        }
        assert forall|v: nat| !xs.contains(v) implies #[trigger] get(c3.env, v) == get(c.env, v) by {
            assert(!r.contains(v)) by {
                if r.contains(v) {
                    let j = choose|j: int| 0 <= j < r.len() && r[j] == v;
                    assert(xs[j + 1] == v);
                }
            }
            assert(v != xs[0]) by {
                assert(xs[0] == xs[0]);
                if v == xs[0] {
                    assert(xs.contains(v));
                }
            }
        }
    }
}

/// **After a call at a read-only byte**: wherever Kani's run of the stub goes on, it knows no
/// pointer the real run with the body does not. The body writes only the variables the stub
/// forgets, and both forget the function's arguments.
pub proof fn theorem_ro_after_call(k: Call, body: Seq<Stmt>, pv: ISet<nat>, b: Cfg, s: Cfg,
    chb: Seq<Ch>, chs: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        unk_le(b.env, s.env),
        chb.len() == call_body(k, body).len(),
        chs.len() == call_stub(k).len(),
        run(b, call_body(k, body), chb) is Ok,
        run(s, call_stub(k), chs) is Ok,
    ensures
        unk_le(run(b, call_body(k, body), chb)->Ok_0.env, run(s, call_stub(k), chs)->Ok_0.env),
{
    let b2 = run(b, call_body(k, body), chb)->Ok_0;
    let s2 = run(s, call_stub(k), chs)->Ok_0;
    // The stub: everything but the arguments' copies, the forgotten outputs, as at the call.
    let pre = seg_e(k) + seg_a(k) + seg_f(k) + Seq::new(k.ends.len(), |j: int| Stmt::End { v: k.av[k.ends[j] as int] });
    let fg = Seq::new(k.av.len(), |i: int| Stmt::Forget { dst: k.av[i] });
    assert(call_stub(k) =~= pre + fg);
    let chpre = chs.subrange(0, pre.len() as int);
    let chfg = chs.subrange(pre.len() as int, chs.len() as int);
    assert(chs =~= chpre + chfg);
    lemma_run_append(s, pre, fg, chpre, chfg);
    let s1 = run(s, pre, chpre)->Ok_0;
    lemma_forgets(s1, k.av, chfg);
    assert forall|v: nat| (#[trigger] get(b2.env, v)) is Unknown implies get(s2.env, v) is Unknown by {
        if k.av.contains(v) {
            let i = choose|i: int| 0 <= i < k.av.len() && k.av[i] == v;
            assert(get(s2.env, k.av[i]) is Unknown);
        } else if k.outs.contains(v) {
            // The stub forgot it (`seg_f`); the ends and the arguments' forgets do not write it.
            let ef = seg_e(k) + seg_a(k);
            let chef = chpre.subrange(0, ef.len() as int);
            let chf = chpre.subrange(ef.len() as int, (ef.len() + seg_f(k).len()) as int);
            let che2 = chpre.subrange((ef.len() + seg_f(k).len()) as int, chpre.len() as int);
            let ends = Seq::new(k.ends.len(), |j: int| Stmt::End { v: k.av[k.ends[j] as int] });
            assert(pre =~= ef + (seg_f(k) + ends));
            assert(chpre =~= chef + (chf + che2));
            lemma_run_append(s, ef, seg_f(k) + ends, chef, chf + che2);
            let sa = run(s, ef, chef)->Ok_0;
            lemma_run_append(sa, seg_f(k), ends, chf, che2);
            assert(seg_f(k) =~= Seq::new(k.outs.len(), |i: int| Stmt::Forget { dst: k.outs[i] }));
            lemma_forgets(sa, k.outs, chf);
            let sf = run(sa, seg_f(k), chf)->Ok_0;
            let j = choose|j: int| 0 <= j < k.outs.len() && k.outs[j] == v;
            assert(get(sf.env, k.outs[j]) is Unknown);
            assert(!writes_in(ends, v)) by {
                if writes_in(ends, v) {
                    let n = choose|n: int| 0 <= n < ends.len() && #[trigger] st_writes(ends[n], v);
                    assert(ends[n] == Stmt::End { v: k.av[k.ends[n] as int] });
                }
            }
            lemma_run_frame(sf, ends, che2, v);
            assert(get(s1.env, v) is Unknown);
        } else {
            // Neither run writes it.
            assert(!writes_in(call_body(k, body), v)) by {
                if writes_in(call_body(k, body), v) {
                    let n = choose|n: int| 0 <= n < call_body(k, body).len() && #[trigger] st_writes(
                        call_body(k, body)[n], v);
                    lemma_cb_writes(k, body, pv, n, v);
                }
            }
            assert(!writes_in(call_stub(k), v)) by {
                if writes_in(call_stub(k), v) {
                    let n = choose|n: int| 0 <= n < call_stub(k).len() && #[trigger] st_writes(
                        call_stub(k)[n], v);
                    lemma_cs_writes(k, n, v);
                }
            }
            lemma_run_frame(b, call_body(k, body), chb, v);
            lemma_run_frame(s, call_stub(k), chs, v);
        }
    }
}

/// What the call with the body writes: an argument's copy, or a variable the body may write.
pub proof fn lemma_cb_writes(k: Call, body: Seq<Stmt>, pv: ISet<nat>, n: int, v: nat)
    requires call_wf(k, body, pv), 0 <= n < call_body(k, body).len(), st_writes(call_body(k, body)[n], v),
    ensures k.av.contains(v) || k.outs.contains(v),
{
    let e = seg_e(k);
    let p = seg_p(k);
    assert(call_body(k, body) =~= e + body + p);
    if n < e.len() {
        assert(call_body(k, body)[n] == e[n]);
        assert(e[n] == entry_stmt(k, n));
        assert(k.av[n] == v);
    } else if n < e.len() + body.len() {
        assert(call_body(k, body)[n] == body[n - e.len()]);
        let j = choose|j: int| 0 <= j < k.outs.len() && k.outs[j] == v;
        assert(k.outs[j] == v);
    } else {
        let m = n - e.len() - body.len();
        assert(call_body(k, body)[n] == p[m]);
        let a = Seq::new(k.ends.len(), |j: int| Stmt::End { v: k.av[k.ends[j] as int] });
        let f = Seq::new(k.av.len(), |i: int| Stmt::Forget { dst: k.av[i] });
        assert(p == a + f);
        if m >= a.len() {
            assert(p[m] == f[m - a.len()]);
            assert(k.av[m - a.len()] == v);
        } else {
            assert(p[m] == a[m]);
        }
    }
}

/// What the call with the stub writes: an argument's copy, or a variable the body may write.
pub proof fn lemma_cs_writes(k: Call, n: int, v: nat)
    requires 0 <= n < call_stub(k).len(), st_writes(call_stub(k)[n], v), k.av.len() == k.cv.len(),
    ensures k.av.contains(v) || k.outs.contains(v),
{
    let e = seg_e(k);
    let a = seg_a(k);
    let f = seg_f(k);
    let p = seg_p(k);
    assert(call_stub(k) =~= e + a + f + p);
    if n < e.len() {
        assert(call_stub(k)[n] == e[n]);
        assert(e[n] == entry_stmt(k, n));
        assert(k.av[n] == v);
    } else if n < e.len() + a.len() {
        assert(call_stub(k)[n] == a[n - e.len()]);
    } else if n < e.len() + a.len() + f.len() {
        assert(call_stub(k)[n] == f[n - e.len() - a.len()]);
        assert(k.outs[n - e.len() - a.len()] == v);
    } else {
        let m = n - e.len() - a.len() - f.len();
        assert(call_stub(k)[n] == p[m]);
        let ea = Seq::new(k.ends.len(), |j: int| Stmt::End { v: k.av[k.ends[j] as int] });
        let fa = Seq::new(k.av.len(), |i: int| Stmt::Forget { dst: k.av[i] });
        assert(p == ea + fa);
        if m >= ea.len() {
            assert(p[m] == fa[m - ea.len()]);
            assert(k.av[m - ea.len()] == v);
        } else {
            assert(p[m] == ea[m]);
        }
    }
}

// =============================================================================================
// A loop head
// =============================================================================================

/// **At a loop head**, the head's view of the real state (and the view without a dead `W`, which
/// has its pointers) knows no pointer the real state does not: a carried pointer keeps its tag
/// less `T`, another one keeps the entry's where it still has it and is unknown elsewhere. So
/// from it Kani's iteration fails where the real one does (`lemma_rrun_le`).
pub proof fn lemma_ro_head(ce: Cfg, c: Cfg, cr: ISet<nat>)
    ensures unk_le(c.env, head_view(ce, c, cr).env),
{
    assert forall|v: nat| (#[trigger] get(c.env, v)) is Unknown implies get(head_view(ce, c, cr).env, v)
        is Unknown by {
        lemma_view_get(ce, c, cr, v);
    }
}

// =============================================================================================
// Nested stubs and recursion
// =============================================================================================

/// From no slot and with no choice, a run with any statements and any flags fails for no slot's
/// sake, and fills none.
pub proof fn lemma_empty_rrunf(c: Cfg, ss: Seq<Stmt>, fl: Seq<bool>)
    requires c.m == empty_m(), fl.len() == ss.len(),
    ensures
        rrunf(c, ss, nos(ss.len()), fl) != SOut::Ub(false),
        rrunf(c, ss, nos(ss.len()), fl) is Ok ==> rrunf(c, ss, nos(ss.len()), fl)->Ok_0.m == empty_m(),
    decreases ss.len(),
{
    if ss.len() > 0 {
        let chs = nos(ss.len());
        assert(chs[0] == Ch::No);
        lemma_empty_step(c, ss[0]);
        assert(chs.drop_first() == nos(ss.drop_first().len()));
        if let SOut::Ok(c2) = rstepf(c, ss[0], chs[0], fl[0]) {
            lemma_empty_rrunf(c2, ss.drop_first(), fl.drop_first());
        }
    }
}

/// A run that ends reaches no `Wild`.
pub proof fn lemma_rrunf_nowild(c: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>, fl: Seq<bool>, n: int)
    requires rrunf(c, ss, chs, fl) is Ok, 0 <= n < ss.len(),
    ensures ss[n] != Stmt::Wild,
    decreases ss.len(),
{
    if n > 0 {
        lemma_rrunf_nowild(rstepf(c, ss[0], chs[0], fl[0])->Ok_0, ss.drop_first(), chs.drop_first(),
            fl.drop_first(), n - 1);
        assert(ss[n] == ss.drop_first()[n - 1]);
    }
}

/// Where the proof's version of the body for a callee with less `fresh` runs to its end, the
/// version for the caller is the same: a deallocation it would keep is one the callee's turns
/// into `Wild`, which the run never reaches.
pub proof fn lemma_pbody_fresh(body: Seq<Stmt>, fi: bool, fo: bool, c: Cfg, chs: Seq<Ch>,
    fl: Seq<bool>)
    requires fi ==> fo, rrunf(c, pbody(body, fi), chs, fl) is Ok,
    ensures pbody(body, fo) == pbody(body, fi),
{
    assert forall|n: int| 0 <= n < body.len() implies #[trigger] pbody(body, fo)[n] == pbody(body,
        fi)[n] by {
        assert(pbody(body, fi)[n] == pstmt(body[n], fi));
        assert(pbody(body, fo)[n] == pstmt(body[n], fo));
        if !fi && body[n] is Dealloc {
            lemma_rrunf_nowild(c, pbody(body, fi), chs, fl, n);
        }
    }
    assert(pbody(body, fo) =~= pbody(body, fi));
}

/// The flags of a gated stub as the proof of its caller runs it: the replayed items are not the
/// program's own accesses.
pub open spec fn fl_gstub(k: Call) -> Seq<bool> {
    alltrue(seg_g(k).len() + seg_e(k).len()) + Seq::new(seg_a(k).len(), |i: int| false) + alltrue(
        seg_f(k).len() + seg_p(k).len())
}

/// The gated stub's only writing statements are its replayed items.
pub proof fn lemma_gstub_plain(k: Call, q: Cfg, chs: Seq<Ch>)
    ensures rrunf(q, call_stub_g(k), chs, fl_gstub(k)) == run(q, call_stub_g(k), chs),
{
    let g = seg_g(k);
    let e = seg_e(k);
    let a = seg_a(k);
    let f = seg_f(k);
    let p = seg_p(k);
    let st = call_stub_g(k);
    let fl = fl_gstub(k);
    assert(st =~= g + e + a + f + p);
    lemma_seg_p_shape(k);
    assert forall|i: int| 0 <= i < st.len() && #[trigger] fl[i] implies !st_wr(st[i]) by {
        if i < g.len() {
            assert(st[i] == g[i]);
        } else if i < g.len() + e.len() {
            assert(st[i] == e[i - g.len()]);
            assert(e[i - g.len()] == entry_stmt(k, i - g.len()));
        } else if i < g.len() + e.len() + a.len() {
            assert(fl[i] == false);
        } else if i < g.len() + e.len() + a.len() + f.len() {
            assert(st[i] == f[i - g.len() - e.len() - a.len()]);
        } else {
            assert(st[i] == p[i - g.len() - e.len() - a.len() - f.len()]);
        }
    }
    lemma_rrunf_plain(q, st, chs, fl);
}

/// The flags of the proof's body with one inner stub: the program's own accesses, but the inner
/// stub's replayed items.
pub open spec fn fl_nested(ki: Call, pre: Seq<Stmt>, cont: Seq<Stmt>) -> Seq<bool> {
    alltrue(pre.len()) + (fl_gstub(ki) + alltrue(cont.len()))
}

/// A state reached from a caller with no slot, with no choice, is such a caller of the inner
/// call: no slot, every known pointer a plain one.
pub proof fn lemma_empty_havoc(k: Call, q: Cfg, fresh: bool)
    requires
        q.m == empty_m(),
        cinv(q),
        args_known(k, q),
    ensures havoc_ok(k, q, fresh),
{
    assert forall|i: int| 0 <= i < k.cv.len() implies (#[trigger] k.entry[i] is Out || plain_tag(get(
        q.env, k.cv[i]))) by {
        lemma_get_ok(q.m, q.env, k.cv[i]);
    }
}

/// **A nested stub at a read-only byte.** Where the proof of the outer function passed with the
/// inner call stubbed (the inner stub's replayed items without the read-only rule), and the proof
/// of the inner function passed, both for the caller with no tracked borrow, the proof with the
/// inner call's real body passes too: the inner body runs where the inner proof's instance does
/// (the outer instance's state there is one, with no slot), and after it the outer instance
/// knows no pointer the stubbed one does not (`theorem_ro_after_call`), so it fails no earlier.
pub proof fn theorem_ro_nested(ko: Call, ki: Call, body_i: Seq<Stmt>, fi: bool, fo: bool, pv: ISet<nat>,
    pvo: ISet<nat>, pre: Seq<Stmt>, cont: Seq<Stmt>)
    requires
        call_wf(ki, body_i, pv),
        crate::watched_stub::no_frees(ki),
        proof_ok_ro(ki, body_i, fi, alltrue(body_i.len())),
        fi ==> fo,
        no_keep(cont),
        proof_ok_ro(ko, pre + (call_stub_g(ki) + cont), fo, fl_nested(ki, pre, cont)),
    ensures
        proof_ok_ro(ko, pre + (call_body(ki, body_i) + cont), fo, alltrue((pre + (call_body(ki, body_i)
            + cont)).len())),
{
    let bs = pre + (call_stub_g(ki) + cont);
    let bb = pre + (call_body(ki, body_i) + cont);
    lemma_pbody_call(ki, body_i, pre, cont, fo);
    let pp = pbody(pre, fo);
    let cc = pbody(cont, fo);
    let bib = pbody(body_i, fo);
    assert forall|c0: Cfg| havoc_ok(ko, c0, fo) && c0.m == empty_m() implies #[trigger] proof_inst_ro(ko,
        bb, fo, c0, alltrue(bb.len())) by {
        assert(proof_inst_ro(ko, bs, fo, c0, fl_nested(ki, pre, cont)));
        lemma_segs_plain(ko);
        lemma_empty_run(c0, seg_e(ko));
        if let SOut::Ok(c1) = run(c0, seg_e(ko), nos(ko.cv.len())) {
            lemma_empty_run(c1, seg_a(ko));
            if let SOut::Ok(cs1) = run(c1, seg_a(ko), nos(ko.fp.len())) {
                lemma_run_inv(c0, seg_e(ko), nos(ko.cv.len()));
                // The stubbed instance runs to its end.
                let fls = fl_nested(ki, pre, cont);
                assert(pbody(bs, fo).len() == bs.len());
                assert(fls.len() == bs.len());
                lemma_empty_rrunf(c1, pbody(bs, fo), fls);
                assert(nos(bs.len()) == nos(pbody(bs, fo).len()));
                assert(rrunf(c1, pbody(bs, fo), nos(bs.len()), fls) is Ok);
                // Its parts: the prefix, the inner stub, the rest.
                let gs = call_stub_g(ki);
                assert(pbody(bs, fo) == pp + (gs + cc));
                assert(nos(bs.len()) =~= nos(pp.len()) + (nos(gs.len()) + nos(cc.len())));
                assert(fls == alltrue(pp.len()) + (fl_gstub(ki) + alltrue(cc.len())));
                lemma_rrunf_append(c1, pp, gs + cc, nos(pp.len()), nos(gs.len()) + nos(cc.len()),
                    alltrue(pp.len()), fl_gstub(ki) + alltrue(cc.len()));
                lemma_rrunf_true(c1, pp, nos(pp.len()));
                let q = rrun(c1, pp, nos(pp.len()))->Ok_0;
                lemma_rrunf_append(q, gs, cc, nos(gs.len()), nos(cc.len()), fl_gstub(ki), alltrue(cc.len()));
                lemma_gstub_plain(ki, q, nos(gs.len()));
                let qs = run(q, gs, nos(gs.len()))->Ok_0;
                lemma_rrunf_true(qs, cc, nos(cc.len()));
                assert(rrun(qs, cc, nos(cc.len())) is Ok);
                // `q`: no slot; the gate passed, so the inner call's arguments are known.
                lemma_empty_rrunf(c1, pp, alltrue(pp.len()));
                assert(q.m == empty_m());
                lemma_rrun_run(c1, pp, nos(pp.len()));
                lemma_run_inv(c1, pp, nos(pp.len()));
                assert(gs =~= seg_g(ki) + call_stub(ki));
                assert(nos(gs.len()) =~= nos(seg_g(ki).len()) + nos(call_stub(ki).len()));
                lemma_run_append(q, seg_g(ki), call_stub(ki), nos(seg_g(ki).len()), nos(call_stub(ki).len()));
                lemma_seg_g(ki, q, nos(seg_g(ki).len()));
                assert(args_known(ki, q));
                assert(run(q, call_stub(ki), nos(call_stub(ki).len())) is Ok);
                // The inner proof's instance at `q`.
                lemma_empty_havoc(ki, q, fi);
                assert(proof_inst_ro(ki, body_i, fi, q, alltrue(body_i.len())));
                lemma_segs_plain(ki);
                let ei = seg_e(ki);
                let cstub = call_stub(ki);
                assert(cstub =~= ei + (seg_a(ki) + seg_f(ki) + seg_p(ki)));
                assert(nos(cstub.len()) =~= nos(ei.len()) + nos((seg_a(ki) + seg_f(ki) + seg_p(ki)).len()));
                lemma_run_append(q, ei, seg_a(ki) + seg_f(ki) + seg_p(ki), nos(ei.len()), nos((seg_a(ki)
                    + seg_f(ki) + seg_p(ki)).len()));
                assert(ei.len() == ki.cv.len());
                let q1 = run(q, ei, nos(ki.cv.len()))->Ok_0;
                lemma_empty_run(q, ei);
                assert(seg_a(ki) + seg_f(ki) + seg_p(ki) =~= seg_a(ki) + (seg_f(ki) + seg_p(ki)));
                assert(nos((seg_a(ki) + seg_f(ki) + seg_p(ki)).len()) =~= nos(seg_a(ki).len()) + nos((seg_f(
                    ki) + seg_p(ki)).len()));
                lemma_run_append(q1, seg_a(ki), seg_f(ki) + seg_p(ki), nos(seg_a(ki).len()), nos((seg_f(ki)
                    + seg_p(ki)).len()));
                assert(seg_a(ki).len() == ki.fp.len());
                assert(run(q1, seg_a(ki), nos(ki.fp.len())) is Ok);
                lemma_empty_rrunf(q1, pbody(body_i, fi), alltrue(body_i.len()));
                assert(pbody(body_i, fi).len() == body_i.len());
                assert(rrunf(q1, pbody(body_i, fi), nos(body_i.len()), alltrue(body_i.len())) is Ok);
                lemma_pbody_fresh(body_i, fi, fo, q1, nos(body_i.len()), alltrue(body_i.len()));
                assert(bib == pbody(body_i, fi));
                // The outer instance with the real inner body: the same prefix, the inner call.
                let cb = call_body(ki, bib);
                assert(cb =~= ei + (bib + seg_p(ki)));
                lemma_rrunf_true(q1, bib, nos(bib.len()));
                let q2 = rrun(q1, bib, nos(bib.len()))->Ok_0;
                lemma_empty_rrunf(q1, bib, alltrue(bib.len()));
                lemma_seg_p_shape(ki);
                lemma_rrun_ends(q2, seg_p(ki), nos(seg_p(ki).len()));
                assert(nos(cb.len()) =~= nos(ei.len()) + (nos(bib.len()) + nos(seg_p(ki).len())));
                lemma_rrun_nowr(q, ei, nos(ei.len()));
                lemma_rrun_append(q, ei, bib + seg_p(ki), nos(ei.len()), nos(bib.len()) + nos(seg_p(ki).len()));
                lemma_rrun_append(q1, bib, seg_p(ki), nos(bib.len()), nos(seg_p(ki).len()));
                assert(rrun(q, cb, nos(cb.len())) is Ok);
                let qb = rrun(q, cb, nos(cb.len()))->Ok_0;
                lemma_rrun_run(q, cb, nos(cb.len()));
                // After the inner call the real body's instance knows no pointer the stub's does not.
                lemma_call_wf_pbody(ki, body_i, pv, fo);
                assert(qs == run(q, cstub, nos(cstub.len()))->Ok_0);
                theorem_ro_after_call(ki, bib, pv, q, q, nos(cb.len()), nos(cstub.len()));
                // So the rest runs to its end there too.
                lemma_empty_rrunf(q, cb, alltrue(cb.len()));
                lemma_rrunf_true(q, cb, nos(cb.len()));
                assert(qb.m == empty_m());
                lemma_pbody_le(cont, fo);
                assert(ss_le(cc, cc));
                assert(no_keep(cc));
                lemma_rrun_le(qb, qs, cc, cc, nos(cc.len()), nos(cc.len()));
                assert(rrun(qb, cc, nos(cc.len())) is Ok);
                // The whole.
                assert(pbody(bb, fo) == pp + (cb + cc));
                assert(nos(bb.len()) =~= nos(pp.len()) + (nos(cb.len()) + nos(cc.len())));
                lemma_rrunf_true(c1, pbody(bb, fo), nos(bb.len()));
                lemma_rrun_append(c1, pp, cb + cc, nos(pp.len()), nos(cb.len()) + nos(cc.len()));
                lemma_rrun_append(q, cb, cc, nos(cb.len()), nos(cc.len()));
                assert(pbody(bb, fo).len() == bb.len());
                assert(rrunf(c1, pbody(bb, fo), nos(bb.len()), alltrue(bb.len())) is Ok);
                lemma_run_inv(c0, seg_e(ko), nos(ko.cv.len()));
                assert(c1.m == empty_m());
            }
        }
    }
}

/// The shape conditions of frame `m` at a read-only byte, whose inner body is unfolded `e` times:
/// `theorem_ro_nested`'s.
pub open spec fn level_ro(kf: spec_fn(nat) -> Call, pre: spec_fn(nat) -> Seq<Stmt>, cont: spec_fn(
    nat) -> Seq<Stmt>, base: spec_fn(nat) -> Seq<Stmt>, fr: spec_fn(nat) -> bool, pv: spec_fn(nat)
    -> ISet<nat>, m: nat, e: nat) -> bool {
    &&& call_wf(kf(m + 1), unf(kf, pre, cont, base, m + 1, e), pv(m))
    &&& crate::watched_stub::no_frees(kf(m + 1))
    &&& fr(m + 1) ==> fr(m)
    &&& no_keep(cont(m))
}

/// **Recursion at a read-only byte, by induction on depth.** If the proof with the inner call
/// stubbed passed for every frame (its replayed items without the read-only rule), and the proof
/// where it does not recurse, all for the caller with no tracked borrow, then the proof with the
/// real body of every depth passes: `theorem_ro_nested` at each frame.
pub proof fn theorem_ro_rec(kf: spec_fn(nat) -> Call, pre: spec_fn(nat) -> Seq<Stmt>,
    cont: spec_fn(nat) -> Seq<Stmt>, base: spec_fn(nat) -> Seq<Stmt>, fr: spec_fn(nat) -> bool,
    pv: spec_fn(nat) -> ISet<nat>, n: nat, d: nat)
    requires
        forall|m: nat| n <= m < n + d ==> #[trigger] proof_ok_ro(kf(m), body_stub(kf, pre, cont, m),
            fr(m), fl_nested(kf(m + 1), pre(m), cont(m))),
        proof_ok_ro(kf(n + d), base(n + d), fr(n + d), alltrue(base(n + d).len())),
        forall|m: nat| n <= m < n + d ==> #[trigger] level_ro(kf, pre, cont, base, fr, pv, m, (n + d - m
            - 1) as nat),
    ensures
        proof_ok_ro(kf(n), unf(kf, pre, cont, base, n, d), fr(n), alltrue(unf(kf, pre, cont, base, n,
            d).len())),
    decreases d,
{
    if d > 0 {
        assert forall|m: nat| n + 1 <= m < (n + 1) + (d - 1) implies #[trigger] level_ro(kf, pre, cont,
            base, fr, pv, m, ((n + 1) + (d - 1) as nat - m - 1) as nat) by {
            assert(level_ro(kf, pre, cont, base, fr, pv, m, (n + d - m - 1) as nat));
        }
        assert forall|m: nat| n + 1 <= m < (n + 1) + (d - 1) implies #[trigger] proof_ok_ro(kf(m),
            body_stub(kf, pre, cont, m), fr(m), fl_nested(kf(m + 1), pre(m), cont(m))) by {}
        assert(n + 1 + (d - 1) as nat == n + d);
        theorem_ro_rec(kf, pre, cont, base, fr, pv, n + 1, (d - 1) as nat);
        assert(level_ro(kf, pre, cont, base, fr, pv, n, (n + d - n - 1) as nat));
        assert((n + d - n - 1) as nat == (d - 1) as nat);
        assert(proof_ok_ro(kf(n), body_stub(kf, pre, cont, n), fr(n), fl_nested(kf(n + 1), pre(n),
            cont(n))));
        theorem_ro_nested(kf(n), kf(n + 1), unf(kf, pre, cont, base, n + 1, (d - 1) as nat), fr(n + 1),
            fr(n), pv(n), pv(n), pre(n), cont(n));
        assert(unf(kf, pre, cont, base, n, d) == pre(n) + (call_body(kf(n + 1), unf(kf, pre, cont,
            base, n + 1, (d - 1) as nat)) + cont(n)));
    }
}

/// Frame `m`'s own code has no keep.
pub open spec fn frame_nokeep(pre: spec_fn(nat) -> Seq<Stmt>, cont: spec_fn(nat) -> Seq<Stmt>, m: nat)
    -> bool {
    no_keep(pre(m)) && no_keep(cont(m))
}

/// The real body of every depth has no keep where the frames' code has none.
pub proof fn lemma_unf_nokeep(kf: spec_fn(nat) -> Call, pre: spec_fn(nat) -> Seq<Stmt>,
    cont: spec_fn(nat) -> Seq<Stmt>, base: spec_fn(nat) -> Seq<Stmt>, n: nat, d: nat)
    requires
        forall|m: nat| n <= m < n + d ==> #[trigger] frame_nokeep(pre, cont, m),
        no_keep(base(n + d)),
    ensures no_keep(unf(kf, pre, cont, base, n, d)),
    decreases d,
{
    if d > 0 {
        assert forall|m: nat| n + 1 <= m < (n + 1) + (d - 1) implies #[trigger] frame_nokeep(pre, cont,
            m) by {
            assert(n <= m < n + d);
        }
        assert(n + 1 + (d - 1) as nat == n + d);
        lemma_unf_nokeep(kf, pre, cont, base, n + 1, (d - 1) as nat);
        let bi = unf(kf, pre, cont, base, n + 1, (d - 1) as nat);
        let k = kf(n + 1);
        lemma_segs_plain(k);
        lemma_seg_p_shape(k);
        let u = pre(n) + (call_body(k, bi) + cont(n));
        assert(unf(kf, pre, cont, base, n, d) == u);
        assert(frame_nokeep(pre, cont, n));
        assert forall|i: int| 0 <= i < u.len() implies !(#[trigger] u[i] is Keep) by {
            let cb = seg_e(k) + bi + seg_p(k);
            assert(call_body(k, bi) == cb);
            if i < pre(n).len() {
                assert(u[i] == pre(n)[i]);
            } else if i < pre(n).len() + cb.len() {
                let j = i - pre(n).len();
                assert(u[i] == cb[j]);
                if j < seg_e(k).len() {
                    assert(cb[j] == seg_e(k)[j]);
                } else if j < seg_e(k).len() + bi.len() {
                    assert(cb[j] == bi[j - seg_e(k).len()]);
                } else {
                    assert(cb[j] == seg_p(k)[j - seg_e(k).len() - bi.len()]);
                }
            } else {
                assert(u[i] == cont(n)[i - pre(n).len() - cb.len()]);
            }
        }
    }
}

/// **The stub of a recursive function at a read-only byte**: for a real caller (no Disabled and
/// no protected Active node there) the call with the real body of any depth never fails, and
/// keeps the slots so (`theorem_ro_rec`, then `theorem_ro_call`).
pub proof fn theorem_ro_rec_call(kf: spec_fn(nat) -> Call, pre: spec_fn(nat) -> Seq<Stmt>,
    cont: spec_fn(nat) -> Seq<Stmt>, base: spec_fn(nat) -> Seq<Stmt>, fr: spec_fn(nat) -> bool,
    pv: spec_fn(nat) -> ISet<nat>, d: nat, pvh: ISet<nat>, b: Cfg, chb: Seq<Ch>)
    requires
        forall|m: nat| m < d ==> #[trigger] proof_ok_ro(kf(m), body_stub(kf, pre, cont, m), fr(m),
            fl_nested(kf(m + 1), pre(m), cont(m))),
        proof_ok_ro(kf(d), base(d), fr(d), alltrue(base(d).len())),
        forall|m: nat| m < d ==> #[trigger] level_ro(kf, pre, cont, base, fr, pv, m, (d - m - 1) as nat),
        forall|m: nat| m < d ==> #[trigger] frame_nokeep(pre, cont, m),
        no_keep(base(d)),
        call_wf(kf(0), unf(kf, pre, cont, base, 0, d), pvh),
        jmon(b.m),
        args_known(kf(0), b),
        chb.len() == call_body(kf(0), unf(kf, pre, cont, base, 0, d)).len(),
    ensures
        rrun(b, call_body(kf(0), unf(kf, pre, cont, base, 0, d)), chb) is Ok,
        jmon(rrun(b, call_body(kf(0), unf(kf, pre, cont, base, 0, d)), chb)->Ok_0.m),
{
    assert forall|m: nat| 0 <= m < 0 + d implies #[trigger] proof_ok_ro(kf(m), body_stub(kf, pre, cont,
        m), fr(m), fl_nested(kf(m + 1), pre(m), cont(m))) by {}
    assert forall|m: nat| 0 <= m < 0 + d implies #[trigger] level_ro(kf, pre, cont, base, fr, pv, m, (0
        + d - m - 1) as nat) by {}
    theorem_ro_rec(kf, pre, cont, base, fr, pv, 0, d);
    assert forall|m: nat| 0 <= m < 0 + d implies #[trigger] frame_nokeep(pre, cont, m) by {}
    lemma_unf_nokeep(kf, pre, cont, base, 0, d);
    theorem_ro_call(kf(0), unf(kf, pre, cont, base, 0, d), fr(0), pvh, b, chb);
}

// =============================================================================================
// Keeps
// =============================================================================================

/// The keeps' check that a kept pointer is known at the proof's return where its source is known
/// after the entry (`keep_ok`'s, which `watched_fp_keep_check` makes, failing closed).
pub open spec fn kept_known_ro(k: Call, ks: Seq<KItem>, c1: Cfg, c2: Cfg) -> bool {
    forall|j: int| 0 <= j < ks.len() ==> (get(c1.env, k.av[(#[trigger] ks[j]).src as int]) is Tag
        ==> get(c2.env, ks[j].kv) is Tag)
}

pub open spec fn keep_inst_ro(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, fresh: bool, c0: Cfg,
    fl: Seq<bool>) -> bool {
    match run(c0, seg_e(k), nos(k.cv.len())) {
        SOut::Ok(c1) => match run(c1, seg_a(k), nos(k.fp.len())) {
            SOut::Ok(_) => match rrunf(c1, pbody(body, fresh), nos(body.len()), fl) {
                SOut::Ok(c2) => kept_known_ro(k, ks, c1, c2),
                _ => true,
            },
            _ => true,
        },
        _ => true,
    }
}

/// **The proof with keeps passed at a read-only byte**, for the caller with no tracked borrow.
pub open spec fn proof_ok_ro_k(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, fresh: bool, fl: Seq<bool>)
    -> bool {
    &&& proof_ok_ro(k, body, fresh, fl)
    &&& forall|c0: Cfg| havoc_ok(k, c0, fresh) && c0.m == empty_m() ==> #[trigger] keep_inst_ro(k,
        body, ks, fresh, c0, fl)
}

/// **A call with keeps at a read-only byte.** As `theorem_ro_call`, and each kept pointer is known
/// at the return where its source is known after the entry: the proof's instance for the caller
/// with no slot and the same pointers known says so of its own run, which knows no pointer the
/// real one does not, and from the same entry knows the same ones.
pub proof fn theorem_ro_call_k(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, fresh: bool, pv: ISet<nat>,
    b: Cfg, chb: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        keeps_wf(k, ks),
        proof_ok_ro_k(k, body, ks, fresh, alltrue(body.len())),
        no_keep(body),
        jmon(b.m),
        args_known(k, b),
        chb.len() == call_body_k(k, body, ks).len(),
    ensures
        rrun(b, call_body_k(k, body, ks), chb) is Ok,
        jmon(rrun(b, call_body_k(k, body, ks), chb)->Ok_0.m),
        forall|j: int| 0 <= j < ks.len() ==> (get(rrun(b, seg_e(k), chb.subrange(0, seg_e(k).len()
            as int))->Ok_0.env, k.av[(#[trigger] ks[j]).src as int]) is Tag ==> get(rrun(b,
            call_body_k(k, body, ks), chb)->Ok_0.env, ks[j].kv) is Tag),
{
    let e = seg_e(k);
    let r = seg_r(ks);
    let p = seg_p(k);
    let ne = e.len();
    let nb = body.len();
    let nr = r.len();
    let che = chb.subrange(0, ne as int);
    let chbo = chb.subrange(ne as int, (ne + nb) as int);
    let chr = chb.subrange((ne + nb) as int, (ne + nb + nr) as int);
    let chp = chb.subrange((ne + nb + nr) as int, chb.len() as int);
    assert(call_body_k(k, body, ks) =~= e + (body + (r + p)));
    assert(chb =~= che + (chbo + (chr + chp)));
    lemma_rrun_append(b, e, body + (r + p), che, chbo + (chr + chp));
    // The proof's instance for this caller.
    let c0 = ro_caller(b);
    lemma_ro_caller(k, b, fresh);
    let che0 = nos(k.cv.len());
    let chb0 = nos(body.len());
    assert(proof_inst_ro(k, body, fresh, c0, alltrue(body.len())));
    assert(keep_inst_ro(k, body, ks, fresh, c0, alltrue(body.len())));
    lemma_segs_plain(k);
    lemma_empty_run(c0, e);
    assert(run(c0, e, che0) is Ok);
    let p1 = run(c0, e, che0)->Ok_0;
    lemma_rrun_nowr(b, e, che);
    lemma_rrun_nowr(c0, e, che0);
    assert(ss_le(e, e));
    lemma_rrun_le(b, c0, e, e, che, che0);
    assert(rrun(b, e, che) is Ok);
    let b1 = rrun(b, e, che)->Ok_0;
    // From the same entry the instance knows the same pointers.
    assert(unk_le(c0.env, b.env));
    lemma_rrun_le(c0, b, e, e, che0, che);
    assert(unk_le(p1.env, b1.env));
    lemma_empty_run(p1, seg_a(k));
    assert(run(p1, seg_a(k), nos(k.fp.len())) is Ok);
    lemma_pbody_le(body, fresh);
    lemma_empty_rrun(p1, pbody(body, fresh));
    lemma_rrunf_true(p1, pbody(body, fresh), chb0);
    assert(rrun(p1, pbody(body, fresh), chb0) is Ok);
    let p2 = rrun(p1, pbody(body, fresh), chb0)->Ok_0;
    assert(kept_known_ro(k, ks, p1, p2));
    lemma_rrun_le(b1, p1, body, pbody(body, fresh), chbo, chb0);
    assert(rrun(b1, body, chbo) is Ok);
    let b2 = rrun(b1, body, chbo)->Ok_0;
    // The kept pointers at the body's return.
    assert forall|j: int| 0 <= j < ks.len() implies (get(b1.env, k.av[(#[trigger] ks[j]).src as int])
        is Tag ==> get(b2.env, ks[j].kv) is Tag) by {
        let v = k.av[ks[j].src as int];
        if get(b1.env, v) is Tag {
            assert(get(p1.env, v) is Tag);
            assert(get(p2.env, ks[j].kv) is Tag);
        }
    }
    // The keeps' return and the function's.
    lemma_rrun_append(b1, body, r + p, chbo, chr + chp);
    lemma_rrun_append(b2, r, p, chr, chp);
    lemma_kvars_ok(k, body, ks, pv);
    lemma_seg_r(b2, ks, chr);
    assert(r.len() == ks.len());
    assert forall|i: int| 0 <= i < r.len() implies !st_wr(#[trigger] r[i]) by {}
    lemma_rrun_nowr(b2, r, chr);
    let b3 = run(b2, r, chr)->Ok_0;
    assert(jmon(b3.m));
    lemma_seg_p_shape(k);
    lemma_rrun_ends(b3, p, chp);
    let b4 = rrun(b3, p, chp)->Ok_0;
    lemma_rrun_run(b3, p, chp);
    assert forall|j: int| 0 <= j < ks.len() implies (get(b1.env, k.av[(#[trigger] ks[j]).src as int])
        is Tag ==> get(b4.env, ks[j].kv) is Tag) by {
        let kv = ks[j].kv;
        assert(get(b3.env, kv) == plain(get(b2.env, kv)));
        assert(!writes_in(p, kv)) by {
            if writes_in(p, kv) {
                let n = choose|n: int| 0 <= n < p.len() && #[trigger] st_writes(p[n], kv);
                let ea = Seq::new(k.ends.len(), |jj: int| Stmt::End { v: k.av[k.ends[jj] as int] });
                let fa = Seq::new(k.av.len(), |i: int| Stmt::Forget { dst: k.av[i] });
                assert(p == ea + fa);
                if n >= ea.len() {
                    assert(p[n] == fa[n - ea.len()]);
                    assert(k.av[n - ea.len()] == kv);
                } else {
                    assert(p[n] == ea[n]);
                }
            }
        }
        lemma_run_frame(b3, p, chp, kv);
    }
}

/// The stub's keeps: a kept pointer is unknown where its source is; nothing else changes.
pub proof fn lemma_seg_k_env(c: Cfg, k: Call, ks: Seq<KItem>, chs: Seq<Ch>)
    requires
        kvars_ok(k, ks),
        chs.len() == ks.len(),
        run(c, seg_k(k, ks), chs) is Ok,
    ensures
        forall|j: int| 0 <= j < ks.len() ==> (get(c.env, k.av[(#[trigger] ks[j]).src as int]) is Unknown
            ==> get(run(c, seg_k(k, ks), chs)->Ok_0.env, ks[j].kv) is Unknown),
        forall|v: nat| kv_free(ks, v) ==> #[trigger] get(run(c, seg_k(k, ks), chs)->Ok_0.env, v) == get(
            c.env, v),
    decreases ks.len(),
{
    if ks.len() > 0 {
        let it = ks[0];
        let st = kst(k, it);
        assert(seg_k(k, ks)[0] == st);
        let c2 = sstep(c, st, chs[0])->Ok_0;
        let ks2 = ks.drop_first();
        assert(seg_k(k, ks).drop_first() =~= seg_k(k, ks2));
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
        lemma_seg_k_env(c2, k, ks2, chs.drop_first());
        let c3 = run(c2, seg_k(k, ks2), chs.drop_first())->Ok_0;
        assert(run(c, seg_k(k, ks), chs) == run(c2, seg_k(k, ks2), chs.drop_first()));
        // The first keep writes only its kept variable, from its source.
        assert(c2.env == c.env.insert(it.kv, get(c2.env, it.kv)));
        assert(get(c.env, k.av[it.src as int]) is Unknown ==> get(c2.env, it.kv) is Unknown);
        assert forall|j: int| 0 <= j < ks.len() implies (get(c.env, k.av[(#[trigger] ks[j]).src as int])
            is Unknown ==> get(c3.env, ks[j].kv) is Unknown) by {
            if j > 0 {
                assert(ks[j] == ks2[j - 1]);
                assert(k.av[ks[j].src as int] != it.kv);
                assert(get(c2.env, k.av[ks[j].src as int]) == get(c.env, k.av[ks[j].src as int]));
            } else {
                assert(kv_free(ks2, it.kv)) by {
                    assert forall|i: int| 0 <= i < ks2.len() implies (#[trigger] ks2[i]).kv != it.kv by {
                        assert(ks2[i] == ks[i + 1]);
                    }
                }
                assert(get(c3.env, it.kv) == get(c2.env, it.kv));
            }
        }
        assert forall|v: nat| kv_free(ks, v) implies #[trigger] get(c3.env, v) == get(c.env, v) by {
            assert(v != it.kv);
            assert(kv_free(ks2, v)) by {
                assert forall|i: int| 0 <= i < ks2.len() implies (#[trigger] ks2[i]).kv != v by {
                    assert(ks2[i] == ks[i + 1]);
                }
            }
        }
    }
}

/// What the call with keeps writes, with the body or with the stub: an argument's copy, or one of
/// the call's outputs (the kept pointers among them).
pub proof fn lemma_ck_writes(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, pv: ISet<nat>, v: nat)
    requires call_wf(k, body, pv), keeps_wf(k, ks), !k.av.contains(v), !k.outs.contains(v),
    ensures !writes_in(call_body_k(k, body, ks), v), !writes_in(call_stub_k(k, ks), v),
{
    let e = seg_e(k);
    let a = seg_a(k);
    let f = seg_f(k);
    let kk = seg_k(k, ks);
    let r = seg_r(ks);
    let p = seg_p(k);
    let ea = Seq::new(k.ends.len(), |jj: int| Stmt::End { v: k.av[k.ends[jj] as int] });
    let fa = Seq::new(k.av.len(), |i: int| Stmt::Forget { dst: k.av[i] });
    assert(p == ea + fa);
    // A statement of one of the segments writes an argument's copy or an output.
    assert forall|n: int| 0 <= n < e.len() implies !st_writes(#[trigger] e[n], v) by {
        assert(e[n] == entry_stmt(k, n));
        if st_writes(e[n], v) {
            assert(k.av[n] == v);
        }
    }
    assert forall|n: int| 0 <= n < a.len() implies !st_writes(#[trigger] a[n], v) by {}
    assert forall|n: int| 0 <= n < f.len() implies !st_writes(#[trigger] f[n], v) by {
        if st_writes(f[n], v) {
            assert(k.outs[n] == v);
        }
    }
    assert forall|n: int| 0 <= n < kk.len() implies !st_writes(#[trigger] kk[n], v) by {
        assert(kk[n] == kst(k, ks[n]));
        if st_writes(kk[n], v) {
            assert(ks[n].kv == v);
            assert(crate::watched_stub::is_out(k, ks[n].kv));
            let o = choose|o: int| 0 <= o < k.outs.len() && k.outs[o] == ks[n].kv;
            assert(k.outs[o] == v);
        }
    }
    assert forall|n: int| 0 <= n < r.len() implies !st_writes(#[trigger] r[n], v) by {
        if st_writes(r[n], v) {
            assert(ks[n].kv == v);
            assert(crate::watched_stub::is_out(k, ks[n].kv));
            let o = choose|o: int| 0 <= o < k.outs.len() && k.outs[o] == ks[n].kv;
            assert(k.outs[o] == v);
        }
    }
    assert forall|n: int| 0 <= n < p.len() implies !st_writes(#[trigger] p[n], v) by {
        if n >= ea.len() {
            assert(p[n] == fa[n - ea.len()]);
            if st_writes(p[n], v) {
                assert(k.av[n - ea.len()] == v);
            }
        } else {
            assert(p[n] == ea[n]);
        }
    }
    assert forall|n: int| 0 <= n < body.len() implies !st_writes(#[trigger] body[n], v) by {
        if st_writes(body[n], v) {
            let j = choose|j: int| 0 <= j < k.outs.len() && k.outs[j] == v;
            assert(k.outs[j] == v);
        }
    }
    let cb = call_body_k(k, body, ks);
    assert(cb =~= e + body + r + p);
    assert(!writes_in(cb, v)) by {
        if writes_in(cb, v) {
            let n = choose|n: int| 0 <= n < cb.len() && #[trigger] st_writes(cb[n], v);
            if n < e.len() {
                assert(cb[n] == e[n]);
            } else if n < e.len() + body.len() {
                assert(cb[n] == body[n - e.len()]);
            } else if n < e.len() + body.len() + r.len() {
                assert(cb[n] == r[n - e.len() - body.len()]);
            } else {
                assert(cb[n] == p[n - e.len() - body.len() - r.len()]);
            }
        }
    }
    let cs = call_stub_k(k, ks);
    assert(cs =~= e + a + f + kk + r + p);
    assert(!writes_in(cs, v)) by {
        if writes_in(cs, v) {
            let n = choose|n: int| 0 <= n < cs.len() && #[trigger] st_writes(cs[n], v);
            let n1 = e.len();
            let n2 = n1 + a.len();
            let n3 = n2 + f.len();
            let n4 = n3 + kk.len();
            let n5 = n4 + r.len();
            if n < n1 {
                assert(cs[n] == e[n]);
            } else if n < n2 {
                assert(cs[n] == a[n - n1]);
            } else if n < n3 {
                assert(cs[n] == f[n - n2]);
            } else if n < n4 {
                assert(cs[n] == kk[n - n3]);
            } else if n < n5 {
                assert(cs[n] == r[n - n4]);
            } else {
                assert(cs[n] == p[n - n5]);
            }
        }
    }
}

/// **After a call with keeps at a read-only byte**: wherever the stub's run goes on, it knows no
/// pointer the body's does not. A kept pointer the body's run does not know has a source unknown
/// after the entry (`theorem_ro_call_k`), so unknown in the stub's run too, whose keep then makes
/// it unknown; the other outputs the stub forgets, and both forget the arguments' copies.
pub proof fn theorem_ro_after_call_k(k: Call, body: Seq<Stmt>, ks: Seq<KItem>, pv: ISet<nat>, b: Cfg,
    s: Cfg, chb: Seq<Ch>, chs: Seq<Ch>)
    requires
        call_wf(k, body, pv),
        keeps_wf(k, ks),
        jmon(b.m),
        unk_le(b.env, s.env),
        chb.len() == call_body_k(k, body, ks).len(),
        chs.len() == call_stub_k(k, ks).len(),
        run(b, call_body_k(k, body, ks), chb) is Ok,
        run(s, call_stub_k(k, ks), chs) is Ok,
        forall|j: int| 0 <= j < ks.len() ==> (get(run(b, seg_e(k), chb.subrange(0, seg_e(k).len()
            as int))->Ok_0.env, k.av[(#[trigger] ks[j]).src as int]) is Tag ==> get(run(b,
            call_body_k(k, body, ks), chb)->Ok_0.env, ks[j].kv) is Tag),
    ensures
        unk_le(run(b, call_body_k(k, body, ks), chb)->Ok_0.env, run(s, call_stub_k(k, ks),
            chs)->Ok_0.env),
{
    let e = seg_e(k);
    let a = seg_a(k);
    let f = seg_f(k);
    let kk = seg_k(k, ks);
    let r = seg_r(ks);
    let p = seg_p(k);
    let b2 = run(b, call_body_k(k, body, ks), chb)->Ok_0;
    let s2 = run(s, call_stub_k(k, ks), chs)->Ok_0;
    lemma_kvars_ok(k, body, ks, pv);
    // The entries.
    let che = chb.subrange(0, e.len() as int);
    let chbr = chb.subrange(e.len() as int, chb.len() as int);
    assert(call_body_k(k, body, ks) =~= e + (body + r + p));
    assert(chb =~= che + chbr);
    lemma_run_append(b, e, body + r + p, che, chbr);
    let n1 = e.len();
    let n2 = n1 + a.len();
    let n3 = n2 + f.len();
    let n4 = n3 + kk.len();
    let n5 = n4 + r.len();
    let cse = chs.subrange(0, n1 as int);
    let csa = chs.subrange(n1 as int, n2 as int);
    let csf = chs.subrange(n2 as int, n3 as int);
    let csk = chs.subrange(n3 as int, n4 as int);
    let csr = chs.subrange(n4 as int, n5 as int);
    let csp = chs.subrange(n5 as int, chs.len() as int);
    assert(call_stub_k(k, ks) =~= e + (a + (f + (kk + (r + p)))));
    assert(chs =~= cse + (csa + (csf + (csk + (csr + csp)))));
    lemma_run_append(s, e, a + (f + (kk + (r + p))), cse, csa + (csf + (csk + (csr + csp))));
    let s1 = run(s, e, cse)->Ok_0;
    lemma_run_append(s1, a, f + (kk + (r + p)), csa, csf + (csk + (csr + csp)));
    let sa = run(s1, a, csa)->Ok_0;
    lemma_run_append(sa, f, kk + (r + p), csf, csk + (csr + csp));
    let sf = run(sa, f, csf)->Ok_0;
    lemma_run_append(sf, kk, r + p, csk, csr + csp);
    let sk = run(sf, kk, csk)->Ok_0;
    lemma_run_append(sk, r, p, csr, csp);
    let sr = run(sk, r, csr)->Ok_0;
    lemma_segs_plain(k);
    lemma_rrun_nowr(b, e, che);
    lemma_rrun_nowr(s, e, cse);
    assert(ss_le(e, e));
    lemma_rrun_le(b, s, e, e, che, cse);
    let b1 = run(b, e, che)->Ok_0;
    assert(unk_le(b1.env, s1.env));
    // The stub's outputs and its keeps.
    assert(f =~= Seq::new(k.outs.len(), |i: int| Stmt::Forget { dst: k.outs[i] }));
    lemma_forgets(sa, k.outs, csf);
    lemma_seg_k_env(sf, k, ks, csk);
    lemma_seg_r(sk, ks, csr);
    let ea = Seq::new(k.ends.len(), |jj: int| Stmt::End { v: k.av[k.ends[jj] as int] });
    let fa = Seq::new(k.av.len(), |i: int| Stmt::Forget { dst: k.av[i] });
    assert(p =~= ea + fa);
    let csp1 = csp.subrange(0, ea.len() as int);
    let csp2 = csp.subrange(ea.len() as int, csp.len() as int);
    assert(csp =~= csp1 + csp2);
    lemma_run_append(sr, ea, fa, csp1, csp2);
    let se = run(sr, ea, csp1)->Ok_0;
    lemma_forgets(se, k.av, csp2);
    assert forall|v: nat| !writes_in(ea, v) by {
        if writes_in(ea, v) {
            let n = choose|n: int| 0 <= n < ea.len() && #[trigger] st_writes(ea[n], v);
            assert(ea[n] == Stmt::End { v: k.av[k.ends[n] as int] });
        }
    }
    assert forall|v: nat| !writes_in(a, v) by {
        if writes_in(a, v) {
            let n = choose|n: int| 0 <= n < a.len() && #[trigger] st_writes(a[n], v);
        }
    }
    assert forall|v: nat| (#[trigger] get(b2.env, v)) is Unknown implies get(s2.env, v) is Unknown by {
        lemma_run_frame(sr, ea, csp1, v);
        if k.av.contains(v) {
            let i = choose|i: int| 0 <= i < k.av.len() && k.av[i] == v;
            assert(get(s2.env, k.av[i]) is Unknown);
        } else if exists|j: int| 0 <= j < ks.len() && #[trigger] ks[j].kv == v {
            let j = choose|j: int| 0 <= j < ks.len() && #[trigger] ks[j].kv == v;
            let src = k.av[ks[j].src as int];
            // The body's run does not know it, so its source was unknown after the entry: so in
            // the stub's run, where neither the replay nor the forgets of the outputs write it.
            assert(!(get(b1.env, src) is Tag));
            assert(get(s1.env, src) is Unknown);
            lemma_run_frame(s1, a, csa, src);
            assert(!k.outs.contains(src)) by {
                if k.outs.contains(src) {
                    let o = choose|o: int| 0 <= o < k.outs.len() && k.outs[o] == src;
                    assert(k.av[ks[j].src as int] != k.outs[o]);
                }
            }
            assert(get(sf.env, src) == get(sa.env, src));
            assert(get(sk.env, v) is Unknown);
            assert(get(sr.env, v) == plain(get(sk.env, v)));
            assert(!fa.contains(Stmt::Forget { dst: v }) || true);
            assert(!k.av.contains(v));
            assert(get(s2.env, v) == get(se.env, v));
        } else if k.outs.contains(v) {
            let o = choose|o: int| 0 <= o < k.outs.len() && k.outs[o] == v;
            assert(get(sf.env, k.outs[o]) is Unknown);
            assert(kv_free(ks, v));
            assert(get(sk.env, v) == get(sf.env, v));
            assert(get(sr.env, v) == get(sk.env, v));
            assert(get(s2.env, v) == get(se.env, v));
        } else {
            lemma_ck_writes(k, body, ks, pv, v);
            lemma_run_frame(b, call_body_k(k, body, ks), chb, v);
            lemma_run_frame(s, call_stub_k(k, ks), chs, v);
        }
    }
}

} // verus!
