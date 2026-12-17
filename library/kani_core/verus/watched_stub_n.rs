// Copyright Kani Contributors
// SPDX-License-Identifier: Apache-2.0 OR MIT

//! The harness after the call, and recursion, for any number of calls. Both are list inductions:
//! - a footprint proof's harness with any number of top-level calls of the proof's target, every
//!   one but the last restoring the harness's state (`theorem_after_call_tops`), from the case of one later
//!   call (`theorem_after_call_from`) and the restore from a related state (`lemma_restore2`);
//! - recursion with any number of inner calls per frame (`theorem_rec_treen`), replacing the
//!   stubs of a frame by their bodies one at a time, the last first (`theorem_nested`).

#![allow(unused_imports)]

use vstd::prelude::*;
use crate::tree::*;
use crate::*;
use crate::watched_stub::*;
use crate::watched_stub_after_call::{exact, xfin, lemma_xrun_fin, touched, ends_in, leave_env,
    after_reports, later_reports, theorem_after_call_from, lemma_restore2, lemma_restore, theorem_after_call,
    after_call_reports, two_reports, acc_ev};
use crate::watched_stub_own_call::harness_reports;
use crate::watched_stub_own_call::{real_call_fails, real_inst, lemma_harness_call_from, call_stub_g,
    theorem_nested};
use crate::watched_stub_rec::{lt, rt, unf2, stub2, level2_ok};

verus! {

// =============================================================================================
// Part 1. Any number of top-level calls
// =============================================================================================

/// A top-level call of the proof's target in its harness, after the statements `mid` that follow
/// the call before it (for the first call, the harness's prefix). `pv`: the protector variables of
/// its shape (`call_wf`); `pc`: the tag locals through which the functions it enters end their
/// protectors.
pub struct Top {
    pub mid: Seq<Stmt>,
    pub k: Call,
    pub body: Seq<Stmt>,
    pub fresh: bool,
    pub pv: ISet<nat>,
    pub pc: ISet<nat>,
}

/// The harness from the first call's `mid` on: each call's `mid` and the call (its body), and
/// after the last, the rest `q`.
pub open spec fn tops_seq(ts: Seq<Top>, q: Seq<Stmt>) -> Seq<Stmt>
    decreases ts.len(),
{
    if ts.len() == 0 {
        q
    } else {
        ts[0].mid + (call_body(ts[0].k, ts[0].body) + tops_seq(ts.drop_first(), q))
    }
}

/// No statement before call `i` writes `x`.
pub open spec fn free_before(ts: Seq<Top>, i: int, x: nat) -> bool {
    &&& forall|j: int| 0 <= j <= i ==> !#[trigger] writes_in(ts[j].mid, x)
    &&& forall|j: int| 0 <= j < i ==> !#[trigger] writes_in(call_body(ts[j].k, ts[j].body), x)
}

/// The hypotheses of `theorem_after_call_from` at every call. Every call is well formed. Every
/// statement meets `stmts_ok` for `pvq`, the tag locals of the frames running at the calls and of
/// the functions the rest enters, which no call writes. Each call's `pc` is written by no
/// statement before it. Every call but the last touches nothing at the byte, so the code
/// restores the harness's state after it (`theorem_after_call_code_decision`; the call allocates no
/// tracked object either).
pub open spec fn tops_wf(ts: Seq<Top>, q: Seq<Stmt>, pvq: ISet<nat>) -> bool {
    &&& forall|i: int| 0 <= i < ts.len() ==> call_wf((#[trigger] ts[i]).k, ts[i].body, ts[i].pv)
    &&& forall|i: int| 0 <= i < ts.len() ==> stmts_ok((#[trigger] ts[i]).mid, pvq)
    &&& forall|i: int| 0 <= i < ts.len() ==> stmts_ok(call_body((#[trigger] ts[i]).k, ts[i].body),
        pvq)
    &&& stmts_ok(q, pvq)
    &&& forall|i: int| 0 <= i < ts.len() ==> ends_in(call_body((#[trigger] ts[i]).k, ts[i].body),
        ts[i].pc)
    &&& forall|i: int, x: nat| 0 <= i < ts.len() && #[trigger] ts[i].pc.contains(x) ==> free_before(
        ts, i, x)
    &&& forall|i: int, x: nat| 0 <= i < ts.len() && pvq.contains(x) ==> !#[trigger] writes_in(
        call_body(ts[i].k, ts[i].body), x)
    &&& forall|i: int| 0 <= i < ts.len() - 1 ==> !touched(call_body((#[trigger] ts[i]).k, ts[i].body))
}

/// `tops_wf` without `stmts_ok` for the first `mid` and call: from the initial state the code's
/// state is the run's, so neither is simulated (as in `theorem_after_call` and `theorem_after_call_two_restore`).
pub open spec fn tops_wf1(ts: Seq<Top>, q: Seq<Stmt>, pvq: ISet<nat>) -> bool {
    &&& forall|i: int| 0 <= i < ts.len() ==> call_wf((#[trigger] ts[i]).k, ts[i].body, ts[i].pv)
    &&& forall|i: int| 1 <= i < ts.len() ==> stmts_ok((#[trigger] ts[i]).mid, pvq)
    &&& forall|i: int| 1 <= i < ts.len() ==> stmts_ok(call_body((#[trigger] ts[i]).k, ts[i].body),
        pvq)
    &&& stmts_ok(q, pvq)
    &&& forall|i: int| 0 <= i < ts.len() ==> ends_in(call_body((#[trigger] ts[i]).k, ts[i].body),
        ts[i].pc)
    &&& forall|i: int, x: nat| 0 <= i < ts.len() && #[trigger] ts[i].pc.contains(x) ==> free_before(
        ts, i, x)
    &&& forall|i: int, x: nat| 0 <= i < ts.len() && pvq.contains(x) ==> !#[trigger] writes_in(
        call_body(ts[i].k, ts[i].body), x)
    &&& forall|i: int| 0 <= i < ts.len() - 1 ==> !touched(call_body((#[trigger] ts[i]).k, ts[i].body))
}

pub proof fn lemma_wf_wf1(ts: Seq<Top>, q: Seq<Stmt>, pvq: ISet<nat>)
    requires tops_wf(ts, q, pvq),
    ensures tops_wf1(ts, q, pvq),
{
}

/// `tops_wf`, and at the state `env` where the first `mid` starts, no call's `pc` holds a slot's
/// own reference.
pub open spec fn tops_ok(ts: Seq<Top>, q: Seq<Stmt>, pvq: ISet<nat>, env: Map<nat, SPtr>) -> bool {
    &&& tops_wf(ts, q, pvq)
    &&& forall|i: int, x: nat| 0 <= i < ts.len() && #[trigger] ts[i].pc.contains(x) ==> !is_own_w(get(
        env, x)) && !is_own_t(get(env, x))
}

/// The code's pointer states after the calls that restore (`sef(i, s2, h)` after call `i` of the
/// harness, from the code's state `s2` before it, `h` the choices of the execution so far) are
/// ones it may keep (`leave_env`). Which tags the code keeps is not modeled; a theorem for every
/// such function covers the code's, whichever it is.
pub open spec fn sef_ok(ts: Seq<Top>, pvq: ISet<nat>, sef: spec_fn(int, Cfg, Seq<Ch>) -> Map<nat,
    SPtr>, i0: int) -> bool {
    forall|i: int, s2: Cfg, h: Seq<Ch>| i0 <= i < i0 + ts.len() ==> leave_env(call_body(ts[i - i0].k,
        ts[i - i0].body), s2, #[trigger] sef(i, s2, h), pvq)
}

/// What Kani reports of the harness from the code's state `s0` (the run's, or the one an earlier
/// call restored), `ts` holding the calls `i0` on, `hist` the choices before. With one call left,
/// `later_reports`: its `mid` fails, or the call fails in the harness's own instance at the code's
/// state (`real_inst`), or the rest after it fails, from the restored state where the call touched
/// nothing and in post mode. With more, the same for the first `mid` and call, and after the call,
/// the same for the calls after it, from the restored state with the code's pointer state (`sef`).
pub open spec fn tops_reports(ts: Seq<Top>, s0: Cfg, q: Seq<Stmt>, pvq: ISet<nat>, chs: Seq<Ch>,
    sef: spec_fn(int, Cfg, Seq<Ch>) -> Map<nat, SPtr>, i0: int, hist: Seq<Ch>) -> bool
    decreases ts.len(),
{
    if ts.len() == 0 {
        kani_fails(run(s0, q, chs))
    } else if ts.len() == 1 {
        later_reports(ts[0].k, ts[0].body, ts[0].fresh, s0, ts[0].mid, q, pvq, chs)
    } else {
        let t = ts[0];
        let cc = call_body(t.k, t.body);
        let n = t.mid.len() as int;
        let ne = t.k.cv.len() as int;
        let nb = t.body.len() as int;
        let m = n + cc.len();
        let s2 = run(s0, t.mid, chs.subrange(0, n))->Ok_0;
        let h2 = hist + chs.subrange(0, m);
        ||| kani_fails(run(s0, t.mid, chs.subrange(0, n)))
        ||| (run(s0, t.mid, chs.subrange(0, n)) is Ok && real_call_fails(t.k, t.body, t.fresh,
            real_inst(t.k, s2), chs.subrange(n, n + ne), chs.subrange(n + ne, n + ne + nb),
            chs.subrange(n + ne + nb, m)))
        ||| (run(s0, t.mid, chs.subrange(0, n)) is Ok && run(s2, cc, chs.subrange(n, m)) is Ok
            && tops_reports(ts.drop_first(), mk(s2.m, sef(i0, s2, h2)), q, pvq, chs.subrange(m,
            chs.len() as int), sef, i0 + 1, h2))
    }
}

/// `tops_reports` from each of its three cases (the choices' bookkeeping).
pub proof fn lemma_tr_mid(ts: Seq<Top>, s0: Cfg, q: Seq<Stmt>, pvq: ISet<nat>, chp2: Seq<Ch>,
    nr: nat, sef: spec_fn(int, Cfg, Seq<Ch>) -> Map<nat, SPtr>, i0: int, hist: Seq<Ch>)
    requires ts.len() > 1, chp2.len() == ts[0].mid.len(), kani_fails(run(s0, ts[0].mid, chp2)),
    ensures tops_reports(ts, s0, q, pvq, chp2 + nos(nr), sef, i0, hist),
{
    let chs2 = chp2 + nos(nr);
    assert(chs2.subrange(0, ts[0].mid.len() as int) =~= chp2);
}

pub proof fn lemma_tr_call(ts: Seq<Top>, s0: Cfg, q: Seq<Stmt>, pvq: ISet<nat>, chp2: Seq<Ch>,
    chc2: Seq<Ch>, nr: nat, sef: spec_fn(int, Cfg, Seq<Ch>) -> Map<nat, SPtr>, i0: int, hist: Seq<Ch>)
    requires
        ts.len() > 1,
        chp2.len() == ts[0].mid.len(),
        chc2.len() == call_body(ts[0].k, ts[0].body).len(),
        run(s0, ts[0].mid, chp2) is Ok,
        ({
            let ne = ts[0].k.cv.len() as int;
            let nb = ts[0].body.len() as int;
            real_call_fails(ts[0].k, ts[0].body, ts[0].fresh, real_inst(ts[0].k, run(s0, ts[0].mid,
                chp2)->Ok_0), chc2.subrange(0, ne), chc2.subrange(ne, ne + nb), chc2.subrange(ne + nb,
                chc2.len() as int))
        }),
    ensures tops_reports(ts, s0, q, pvq, chp2 + (chc2 + nos(nr)), sef, i0, hist),
{
    let t = ts[0];
    let chs2 = chp2 + (chc2 + nos(nr));
    let n = t.mid.len() as int;
    let m = n + call_body(t.k, t.body).len();
    let ne = t.k.cv.len() as int;
    let nb = t.body.len() as int;
    assert(chs2.subrange(0, n) =~= chp2);
    assert(chs2.subrange(n, n + ne) =~= chc2.subrange(0, ne));
    assert(chs2.subrange(n + ne, n + ne + nb) =~= chc2.subrange(ne, ne + nb));
    assert(chs2.subrange(n + ne + nb, m) =~= chc2.subrange(ne + nb, chc2.len() as int));
}

pub proof fn lemma_tr_after(ts: Seq<Top>, s0: Cfg, q: Seq<Stmt>, pvq: ISet<nat>, chp2: Seq<Ch>,
    chc2: Seq<Ch>, chr: Seq<Ch>, sef: spec_fn(int, Cfg, Seq<Ch>) -> Map<nat, SPtr>, i0: int,
    hist: Seq<Ch>)
    requires
        ts.len() > 1,
        chp2.len() == ts[0].mid.len(),
        chc2.len() == call_body(ts[0].k, ts[0].body).len(),
        run(s0, ts[0].mid, chp2) is Ok,
        run(run(s0, ts[0].mid, chp2)->Ok_0, call_body(ts[0].k, ts[0].body), chc2) is Ok,
        ({
            let s2 = run(s0, ts[0].mid, chp2)->Ok_0;
            let h2 = hist + (chp2 + chc2);
            tops_reports(ts.drop_first(), mk(s2.m, sef(i0, s2, h2)), q, pvq, chr, sef, i0 + 1, h2)
        }),
    ensures tops_reports(ts, s0, q, pvq, chp2 + (chc2 + chr), sef, i0, hist),
{
    let t = ts[0];
    let chs2 = chp2 + (chc2 + chr);
    let n = t.mid.len() as int;
    let m = n + call_body(t.k, t.body).len();
    assert(chs2.subrange(0, n) =~= chp2);
    assert(chs2.subrange(n, m) =~= chc2);
    assert(chs2.subrange(0, m) =~= chp2 + chc2);
    assert(chs2.subrange(m, chs2.len() as int) =~= chr);
}

/// The hypotheses carry over to the calls after the first, from the state after it.
pub proof fn lemma_tops_ok_next(ts: Seq<Top>, q: Seq<Stmt>, pvq: ISet<nat>, b0: Cfg, chp: Seq<Ch>,
    chc: Seq<Ch>)
    requires
        ts.len() > 1,
        tops_wf1(ts, q, pvq),
        forall|i: int, x: nat| 0 <= i < ts.len() && #[trigger] ts[i].pc.contains(x) ==> !is_own_w(get(
            b0.env, x)) && !is_own_t(get(b0.env, x)),
        run(b0, ts[0].mid, chp) is Ok,
        run(run(b0, ts[0].mid, chp)->Ok_0, call_body(ts[0].k, ts[0].body), chc) is Ok,
    ensures ({
        let b2 = run(b0, ts[0].mid, chp)->Ok_0;
        tops_ok(ts.drop_first(), q, pvq, run(b2, call_body(ts[0].k, ts[0].body), chc)->Ok_0.env)
    }),
{
    let ts2 = ts.drop_first();
    let b2 = run(b0, ts[0].mid, chp)->Ok_0;
    let cc = call_body(ts[0].k, ts[0].body);
    let b3 = run(b2, cc, chc)->Ok_0;
    assert forall|i: int| 0 <= i < ts2.len() implies call_wf((#[trigger] ts2[i]).k, ts2[i].body,
        ts2[i].pv) by {
        assert(ts2[i] == ts[i + 1]);
    }
    assert forall|i: int| 0 <= i < ts2.len() implies stmts_ok((#[trigger] ts2[i]).mid, pvq) by {
        assert(ts2[i] == ts[i + 1]);
    }
    assert forall|i: int| 0 <= i < ts2.len() implies stmts_ok(call_body((#[trigger] ts2[i]).k,
        ts2[i].body), pvq) by {
        assert(ts2[i] == ts[i + 1]);
    }
    assert forall|i: int| 0 <= i < ts2.len() implies ends_in(call_body((#[trigger] ts2[i]).k,
        ts2[i].body), ts2[i].pc) by {
        assert(ts2[i] == ts[i + 1]);
    }
    assert forall|i: int, x: nat| 0 <= i < ts2.len() && #[trigger] ts2[i].pc.contains(x) implies
        free_before(ts2, i, x) by {
        assert(ts2[i] == ts[i + 1]);
        assert(ts[i + 1].pc.contains(x));
        assert(free_before(ts, i + 1, x));
        assert forall|j: int| 0 <= j <= i implies !#[trigger] writes_in(ts2[j].mid, x) by {
            assert(ts2[j] == ts[j + 1]);
            assert(!writes_in(ts[j + 1].mid, x));
        }
        assert forall|j: int| 0 <= j < i implies !#[trigger] writes_in(call_body(ts2[j].k,
            ts2[j].body), x) by {
            assert(ts2[j] == ts[j + 1]);
            assert(!writes_in(call_body(ts[j + 1].k, ts[j + 1].body), x));
        }
    }
    assert forall|i: int, x: nat| 0 <= i < ts2.len() && pvq.contains(x) implies !#[trigger] writes_in(
        call_body(ts2[i].k, ts2[i].body), x) by {
        assert(ts2[i] == ts[i + 1]);
        assert(!writes_in(call_body(ts[i + 1].k, ts[i + 1].body), x));
    }
    assert forall|i: int| 0 <= i < ts2.len() - 1 implies !touched(call_body((#[trigger] ts2[i]).k,
        ts2[i].body)) by {
        assert(ts2[i] == ts[i + 1]);
    }
    assert(tops_wf(ts2, q, pvq));
    assert forall|i: int, x: nat| 0 <= i < ts2.len() && #[trigger] ts2[i].pc.contains(x) implies
        !is_own_w(get(b3.env, x)) && !is_own_t(get(b3.env, x)) by {
        assert(ts2[i] == ts[i + 1]);
        assert(ts[i + 1].pc.contains(x));
        assert(free_before(ts, i + 1, x));
        assert(!writes_in(ts[0].mid, x));
        assert(!writes_in(call_body(ts[0].k, ts[0].body), x));
        lemma_run_frame(b0, ts[0].mid, chp, x);
        lemma_run_frame(b2, cc, chc, x);
    }
}

/// `sef_ok` for the calls after the first.
pub proof fn lemma_sef_next(ts: Seq<Top>, pvq: ISet<nat>, sef: spec_fn(int, Cfg, Seq<Ch>) -> Map<nat, SPtr>, i0: int)
    requires ts.len() > 1, sef_ok(ts, pvq, sef, i0),
    ensures sef_ok(ts.drop_first(), pvq, sef, i0 + 1),
{
    let ts2 = ts.drop_first();
    assert forall|i: int, s2: Cfg, h: Seq<Ch>| i0 + 1 <= i < i0 + 1 + ts2.len() implies leave_env(
        call_body(ts2[i - (i0 + 1)].k, ts2[i - (i0 + 1)].body), s2, #[trigger] sef(i, s2, h), pvq) by {
        assert(ts2[i - (i0 + 1)] == ts[i - i0]);
    }
}

/// One call left: `theorem_after_call_from`.
pub proof fn lemma_after_call_tops_one(ts: Seq<Top>, q: Seq<Stmt>, pvq: ISet<nat>, b0: Cfg, s0: Cfg,
    dw0: bool, dt0: bool, chs: Seq<Ch>, sef: spec_fn(int, Cfg, Seq<Ch>) -> Map<nat, SPtr>, i0: int, hist: Seq<Ch>)
    requires
        ts.len() == 1,
        crate::watched_stub::rel(b0, s0, dw0, dt0, pvq),
        exact(b0, s0, dw0, dt0),
        tops_ok(ts, q, pvq, b0.env),
        chs.len() == tops_seq(ts, q).len(),
        kani_fails(run(b0, tops_seq(ts, q), chs)),
    ensures
        exists|chs2: Seq<Ch>| chs2.len() == chs.len() && #[trigger] tops_reports(ts, s0, q, pvq, chs2,
            sef, i0, hist),
{
    let t = ts[0];
    let cc = call_body(t.k, t.body);
    assert(ts.drop_first().len() == 0);
    assert(tops_seq(ts.drop_first(), q) == q);
    assert(tops_seq(ts, q) == t.mid + (cc + q));
    assert(call_wf(t.k, t.body, t.pv));
    assert(stmts_ok(t.mid, pvq));
    assert(stmts_ok(cc, pvq));
    assert(ends_in(cc, t.pc));
    assert forall|x: nat| t.pc.contains(x) implies (!is_own_w(#[trigger] get(b0.env, x)) && !is_own_t(
        get(b0.env, x)) && !writes_in(t.mid, x)) by {
        assert(ts[0].pc.contains(x));
        assert(free_before(ts, 0, x));
        assert(!writes_in(ts[0].mid, x));
    }
    assert forall|x: nat| pvq.contains(x) implies !#[trigger] writes_in(cc, x) by {
        assert(!writes_in(call_body(ts[0].k, ts[0].body), x));
    }
    theorem_after_call_from(t.k, t.body, t.fresh, t.pv, t.pc, pvq, b0, s0, dw0, dt0, t.mid, q, chs);
    let chs2 = choose|chs2: Seq<Ch>| chs2.len() == chs.len() && #[trigger] later_reports(t.k, t.body,
        t.fresh, s0, t.mid, q, pvq, chs2);
    assert(tops_reports(ts, s0, q, pvq, chs2, sef, i0, hist));
}

/// **`theorem_after_call` at any number of later top-level calls.** From the run's state `b0` and the
/// code's `s0`, exactly related (the run's at the first call; after an earlier call restored them,
/// its dead slots), a run of the rest of the harness that fails as Kani reports makes Kani report a
/// failure from the code's state (`tops_reports`), where every call but the last touches nothing,
/// for every function `sef` the code may use for the pointer states it keeps.
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn theorem_after_call_tops_from(ts: Seq<Top>, q: Seq<Stmt>, pvq: ISet<nat>, b0: Cfg, s0: Cfg,
    dw0: bool, dt0: bool, chs: Seq<Ch>, sef: spec_fn(int, Cfg, Seq<Ch>) -> Map<nat, SPtr>, i0: int, hist: Seq<Ch>)
    requires
        ts.len() > 0,
        crate::watched_stub::rel(b0, s0, dw0, dt0, pvq),
        exact(b0, s0, dw0, dt0),
        tops_ok(ts, q, pvq, b0.env),
        sef_ok(ts, pvq, sef, i0),
        chs.len() == tops_seq(ts, q).len(),
        kani_fails(run(b0, tops_seq(ts, q), chs)),
    ensures
        exists|chs2: Seq<Ch>| chs2.len() == chs.len() && #[trigger] tops_reports(ts, s0, q, pvq, chs2,
            sef, i0, hist),
    decreases ts.len(),
{
    if ts.len() == 1 {
        lemma_after_call_tops_one(ts, q, pvq, b0, s0, dw0, dt0, chs, sef, i0, hist);
    } else {
        let t = ts[0];
        let ts2 = ts.drop_first();
        let cc = call_body(t.k, t.body);
        let rest = tops_seq(ts2, q);
        assert(tops_seq(ts, q) == t.mid + (cc + rest));
        assert(call_wf(t.k, t.body, t.pv));
        assert(stmts_ok(t.mid, pvq));
        assert(stmts_ok(cc, pvq));
        assert(ends_in(cc, t.pc));
        let n = t.mid.len() as int;
        let m = n + cc.len();
        let chp = chs.subrange(0, n);
        let chc = chs.subrange(n, m);
        let chr = chs.subrange(m, chs.len() as int);
        assert(chs =~= chp + (chc + chr));
        lemma_run_append(b0, t.mid, cc + rest, chp, chc + chr);
        lemma_xrun_fin(b0, s0, dw0, dt0, pvq, t.mid, chp);
        let chp2 = choose|r: Seq<Ch>| #[trigger] xfin(b0, s0, dw0, dt0, pvq, t.mid, chp, r);
        if !(run(b0, t.mid, chp) is Ok) || !(run(s0, t.mid, chp2) is Ok) {
            // The run fails in `mid`: so does the code's, or it fails undecided there.
            assert(kani_fails(run(s0, t.mid, chp2)));
            lemma_tr_mid(ts, s0, q, pvq, chp2, (cc + rest).len(), sef, i0, hist);
            assert((chp2 + nos((cc + rest).len())).len() == chs.len());
        } else {
            let b2 = run(b0, t.mid, chp)->Ok_0;
            let s2 = run(s0, t.mid, chp2)->Ok_0;
            let (dw2, dt2) = choose|dw2: bool, dt2: bool| #[trigger] crate::watched_stub::rel(b2, s2, dw2, dt2, pvq) && exact(
                b2, s2, dw2, dt2) && (dw2 ==> (dw0 || b0.m.w is None)) && (dt2 ==> (dt0 || b0.m.t
                is None)) && (dw0 ==> dw2) && (dt0 ==> dt2);
            lemma_run_append(b2, cc, rest, chc, chr);
            lemma_run_inv(b0, t.mid, chp);
            lemma_run_inv(s0, t.mid, chp2);
            lemma_xrun_fin(b2, s2, dw2, dt2, pvq, cc, chc);
            let chc2 = choose|r: Seq<Ch>| #[trigger] xfin(b2, s2, dw2, dt2, pvq, cc, chc, r);
            if !(run(b2, cc, chc) is Ok) || !(run(s2, cc, chc2) is Ok) {
                // The call fails (as Kani reports): so does the code's run of it, and
                // `lemma_harness_call_from` at the code's state reports it.
                assert(kani_fails(run(s2, cc, chc2)));
                lemma_harness_call_from(t.k, t.body, t.fresh, t.pv, s2, chc2);
                lemma_tr_call(ts, s0, q, pvq, chp2, chc2, rest.len(), sef, i0, hist);
                assert((chp2 + (chc2 + nos(rest.len()))).len() == chs.len());
            } else {
                // Both runs go on past the call, which touches nothing: the code restores, and
                // the calls after it are the induction's.
                let b3 = run(b2, cc, chc)->Ok_0;
                assert(kani_fails(run(b3, rest, chr)));
                assert(!touched(call_body(ts[0].k, ts[0].body)));
                assert forall|x: nat| t.pc.contains(x) implies !is_own_w(#[trigger] get(b2.env, x))
                    && !is_own_t(get(b2.env, x)) by {
                    assert(ts[0].pc.contains(x));
                    assert(free_before(ts, 0, x));
                    assert(!writes_in(ts[0].mid, x));
                    lemma_run_frame(b0, t.mid, chp, x);
                }
                assert forall|x: nat| pvq.contains(x) implies !writes_in(cc, x) by {
                    assert(!writes_in(call_body(ts[0].k, ts[0].body), x));
                }
                lemma_wf_wf1(ts, q, pvq);
                lemma_tops_ok_next(ts, q, pvq, b0, chp, chc);
                // The code's pointer state after the call, one it may keep.
                let h2 = hist + (chp2 + chc2);
                let se = sef(i0, s2, h2);
                assert(leave_env(call_body(ts[i0 - i0].k, ts[i0 - i0].body), s2, sef(i0, s2, h2),
                    pvq));
                assert(i0 - i0 == 0);
                assert(leave_env(cc, s2, se, pvq));
                lemma_restore2(b2, s2, dw2, dt2, cc, chc, t.pc, pvq, se);
                let dw = dw2 || (b2.m.w is None && b3.m.w is Some);
                let dt = dt2 || (b2.m.t is None && b3.m.t is Some);
                lemma_sef_next(ts, pvq, sef, i0);
                theorem_after_call_tops_from(ts2, q, pvq, b3, mk(s2.m, se), dw, dt, chr, sef, i0 + 1, h2);
                let chr2 = choose|chs3: Seq<Ch>| chs3.len() == chr.len() && #[trigger] tops_reports(ts2,
                    mk(s2.m, se), q, pvq, chs3, sef, i0 + 1, h2);
                lemma_tr_after(ts, s0, q, pvq, chp2, chc2, chr2, sef, i0, hist);
                assert((chp2 + (chc2 + chr2)).len() == chs.len());
            }
        }
    }
}

/// `after_call_reports` is `later_reports` from the initial state (one call: the choices' bookkeeping).
pub proof fn lemma_after_call_to_later(k: Call, body: Seq<Stmt>, fresh: bool, pre: Seq<Stmt>, q: Seq<Stmt>,
    pvq: ISet<nat>, chs: Seq<Ch>)
    requires
        chs.len() == pre.len() + call_body(k, body).len() + q.len(),
        after_call_reports(k, body, fresh, pre, q, pvq, chs),
    ensures later_reports(k, body, fresh, init_cfg(), pre, q, pvq, chs),
{
    let cc = call_body(k, body);
    let n = pre.len() as int;
    let m = n + cc.len();
    let ne = k.cv.len() as int;
    let nb = body.len() as int;
    let c = chs.subrange(0, m);
    assert(c.subrange(0, n) =~= chs.subrange(0, n));
    assert(c.subrange(n, n + ne) =~= chs.subrange(n, n + ne));
    assert(c.subrange(n + ne, n + ne + nb) =~= chs.subrange(n + ne, n + ne + nb));
    assert(c.subrange(n + ne + nb, c.len() as int) =~= chs.subrange(n + ne + nb, m));
    assert(c =~= chs.subrange(0, n) + chs.subrange(n, m));
    lemma_run_append(init_cfg(), pre, cc, chs.subrange(0, n), chs.subrange(n, m));
}

/// **`theorem_after_call` for any number of top-level calls.** A footprint proof's harness: its prefix and
/// a top-level call of the target, then any number of later `mid`s and calls, then the rest `q`. If
/// a run of it fails (any slot) and every call but the last touches nothing (the code restores
/// after each), Kani reports a failure (`tops_reports` from the initial state, where the code's
/// state is the run's): of a `mid` or of a call in the harness's own instance at the code's state,
/// first failure first, with the pointer states the code keeps after each earlier call (`sef`, any
/// function of the execution so far that `leave_env` admits); or of the rest after the last call,
/// from the restored state where it touched nothing, and in post mode. The first call needs no
/// `stmts_ok` (`tops_wf1`): it runs from the run's own state. (`tops_reports` takes the code's
/// pointer states as that function, not as a quantifier: Verus does not unfold a recursive spec
/// function whose recursive call is under a quantifier. The two say the same of the code, whose
/// kept tags are some such function of its execution: `theorem_after_call_two_restore`.)
#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn theorem_after_call_tops(ts: Seq<Top>, q: Seq<Stmt>, pvq: ISet<nat>, chs: Seq<Ch>,
    sef: spec_fn(int, Cfg, Seq<Ch>) -> Map<nat, SPtr>)
    requires
        ts.len() > 0,
        tops_wf1(ts, q, pvq),
        sef_ok(ts, pvq, sef, 0),
        chs.len() == tops_seq(ts, q).len(),
        failed(run(init_cfg(), tops_seq(ts, q), chs)),
    ensures
        exists|chs2: Seq<Ch>| chs2.len() == chs.len() && #[trigger] tops_reports(ts, init_cfg(), q,
            pvq, chs2, sef, 0, Seq::empty()),
{
    let t = ts[0];
    let c1s = call_body(t.k, t.body);
    assert(call_wf(t.k, t.body, t.pv));
    assert(ends_in(c1s, t.pc));
    assert forall|x: nat| t.pc.contains(x) implies !#[trigger] writes_in(t.mid, x) by {
        assert(ts[0].pc.contains(x));
        assert(free_before(ts, 0, x));
        assert(!writes_in(ts[0].mid, x));
    }
    assert forall|x: nat| pvq.contains(x) implies !#[trigger] writes_in(c1s, x) by {
        assert(!writes_in(call_body(ts[0].k, ts[0].body), x));
    }
    if ts.len() == 1 {
        // One call: `theorem_after_call`.
        assert(ts.drop_first().len() == 0);
        assert(tops_seq(ts.drop_first(), q) == q);
        assert(tops_seq(ts, q) == t.mid + (c1s + q));
        theorem_after_call(t.k, t.body, t.fresh, t.pv, t.pc, pvq, t.mid, q, chs);
        let chs2 = choose|chs2: Seq<Ch>| chs2.len() == chs.len() && #[trigger] after_call_reports(t.k, t.body,
            t.fresh, t.mid, q, pvq, chs2);
        lemma_after_call_to_later(t.k, t.body, t.fresh, t.mid, q, pvq, chs2);
        assert(tops_reports(ts, init_cfg(), q, pvq, chs2, sef, 0, Seq::empty()));
    } else {
        let ts2 = ts.drop_first();
        let rest = tops_seq(ts2, q);
        let vs = tops_seq(ts, q);
        assert(vs == t.mid + (c1s + rest));
        lemma_kani_witness(vs, chs);
        let chs1 = choose|chs2: Seq<Ch>| chs2.len() == vs.len() && kani_fails(#[trigger] run(init_cfg(),
            vs, chs2));
        let n = t.mid.len() as int;
        let m = n + c1s.len();
        let chp = chs1.subrange(0, n);
        let chc = chs1.subrange(n, m);
        let chr = chs1.subrange(m, chs1.len() as int);
        assert(chs1 =~= chp + (chc + chr));
        lemma_init_fixed();
        lemma_run_append(init_cfg(), t.mid, c1s + rest, chp, chc + chr);
        if !(run(init_cfg(), t.mid, chp) is Ok) {
            // The prefix fails as Kani reports: the code runs it as the harness does.
            lemma_tr_mid(ts, init_cfg(), q, pvq, chp, (c1s + rest).len(), sef, 0, Seq::empty());
            assert((chp + nos((c1s + rest).len())).len() == chs.len());
        } else {
            let c = run(init_cfg(), t.mid, chp)->Ok_0;
            lemma_run_inv(init_cfg(), t.mid, chp);
            lemma_run_append(c, c1s, rest, chc, chr);
            if !(run(c, c1s, chc) is Ok) {
                // The first call fails as Kani reports: it fails in the harness's own instance.
                lemma_harness_call_from(t.k, t.body, t.fresh, t.pv, c, chc);
                lemma_tr_call(ts, init_cfg(), q, pvq, chp, chc, rest.len(), sef, 0, Seq::empty());
                assert((chp + (chc + nos(rest.len()))).len() == chs.len());
            } else {
                // The first call touches nothing: the code restores the harness's state, with the
                // pointer state `sef` gives, and the calls after it are `theorem_after_call_tops_from`'s.
                let c1 = run(c, c1s, chc)->Ok_0;
                assert(kani_fails(run(c1, rest, chr)));
                assert(!touched(call_body(ts[0].k, ts[0].body)));
                assert forall|x: nat| t.pc.contains(x) implies !is_own_w(#[trigger] get(c.env, x))
                    && !is_own_t(get(c.env, x)) by {
                    lemma_run_frame(init_cfg(), t.mid, chp, x);
                }
                let h2 = Seq::<Ch>::empty() + (chp + chc);
                let se = sef(0, c, h2);
                assert(leave_env(call_body(ts[0 - 0].k, ts[0 - 0].body), c, sef(0, c, h2), pvq));
                assert(leave_env(c1s, c, se, pvq));
                lemma_restore(c, c1s, chc, t.pc, pvq, se);
                let dw = c.m.w is None && c1.m.w is Some;
                let dt = c.m.t is None && c1.m.t is Some;
                assert forall|i: int, x: nat| 0 <= i < ts.len() && #[trigger] ts[i].pc.contains(x)
                    implies !is_own_w(get(init_cfg().env, x)) && !is_own_t(get(init_cfg().env, x)) by {}
                lemma_tops_ok_next(ts, q, pvq, init_cfg(), chp, chc);
                lemma_sef_next(ts, pvq, sef, 0);
                theorem_after_call_tops_from(ts2, q, pvq, c1, mk(c.m, se), dw, dt, chr, sef, 1int, h2);
                let chr2 = choose|chs3: Seq<Ch>| chs3.len() == chr.len() && #[trigger] tops_reports(ts2,
                    mk(c.m, se), q, pvq, chs3, sef, 1int, h2);
                lemma_tr_after(ts, init_cfg(), q, pvq, chp, chc, chr2, sef, 0, Seq::empty());
                assert((chp + (chc + chr2)).len() == chs.len());
            }
        }
    }
}

/// A map with `env`'s pointers but the ones `cc` writes forgotten: a pointer state the code may
/// keep after `cc` where `cc` writes no variable of `pvq`.
pub open spec fn forget_writes(cc: Seq<Stmt>, env: Map<nat, SPtr>) -> Map<nat, SPtr> {
    Map::new(env.dom(), |v: nat| if writes_in(cc, v) { SPtr::Unknown } else { env[v] })
}

pub proof fn lemma_forget_writes(cc: Seq<Stmt>, s2: Cfg, pvq: ISet<nat>)
    requires forall|x: nat| pvq.contains(x) ==> !#[trigger] writes_in(cc, x),
    ensures leave_env(cc, s2, forget_writes(cc, s2.env), pvq),
{
    let se = forget_writes(cc, s2.env);
    assert forall|v: nat| #[trigger] get(se, v) == get(s2.env, v) || get(se, v) is Unknown by {}
    assert forall|v: nat| writes_in(cc, v) implies #[trigger] get(se, v) is Unknown by {}
    assert forall|v: nat| pvq.contains(v) implies #[trigger] get(se, v) == get(s2.env, v) by {
        assert(!writes_in(cc, v));
    }
}

/// The pointer state after the first of two calls for the bridge: one for which no choices of the
/// rest give `later_reports`, where there is one; otherwise any the code may keep.
pub open spec fn bad_se(k2: Call, b2: Seq<Stmt>, f2: bool, c1s: Seq<Stmt>, mid: Seq<Stmt>, q: Seq<Stmt>,
    pvq: ISet<nat>, nl: int, s2: Cfg, se: Map<nat, SPtr>) -> bool {
    &&& leave_env(c1s, s2, se, pvq)
    &&& forall|chs3: Seq<Ch>| chs3.len() == nl ==> !#[trigger] later_reports(k2, b2, f2, mk(s2.m, se),
        mid, q, pvq, chs3)
}

pub open spec fn bridge_sef(k2: Call, b2: Seq<Stmt>, f2: bool, c1s: Seq<Stmt>, c2s: Seq<Stmt>, mid:
    Seq<Stmt>, q: Seq<Stmt>, pvq: ISet<nat>, nl: int) -> spec_fn(int, Cfg, Seq<Ch>) -> Map<nat, SPtr> {
    |i: int, s2: Cfg, h: Seq<Ch>| if i == 0 {
        if exists|se: Map<nat, SPtr>| #[trigger] bad_se(k2, b2, f2, c1s, mid, q, pvq, nl, s2, se) {
            choose|se: Map<nat, SPtr>| #[trigger] bad_se(k2, b2, f2, c1s, mid, q, pvq, nl, s2, se)
        } else {
            forget_writes(c1s, s2.env)
        }
    } else {
        forget_writes(c2s, s2.env)
    }
}

/// **Two top-level calls, the first restoring** (restated from `theorem_after_call_tops`, under exactly
/// its hypotheses). The harness: a prefix, a top-level
/// call `c1` of the target, `mid`, a second one `c2`, the rest. If a run of it fails (any slot) and
/// the first call touches nothing (the code restores after it), Kani reports a failure: of the
/// prefix or of the first call in the harness's own instance, or, for every pointer state the code
/// keeps after the first call, of `mid`, of the second call in the harness's own instance at the
/// code's state, or of the rest after it (`two_reports`). The bridge between the two forms of the
/// reports: if no choices gave `two_reports`, then after the first call, for each state before it,
/// some pointer state the code may keep has no choices of the rest that report (`bad_se`). Taking
/// those as `sef`, `theorem_after_call_tops` gives choices that report with them: a contradiction.
pub proof fn theorem_after_call_two_restore(k1: Call, b1: Seq<Stmt>, f1: bool, pv1: ISet<nat>,
    pc1: ISet<nat>, k2: Call, b2: Seq<Stmt>, f2: bool, pv2: ISet<nat>, pc2: ISet<nat>, pvq: ISet<nat>,
    pre: Seq<Stmt>, mid: Seq<Stmt>, q: Seq<Stmt>, chs: Seq<Ch>)
    requires
        call_wf(k1, b1, pv1),
        call_wf(k2, b2, pv2),
        !touched(call_body(k1, b1)),
        ends_in(call_body(k1, b1), pc1),
        forall|v: nat| pc1.contains(v) ==> !#[trigger] writes_in(pre, v),
        ends_in(call_body(k2, b2), pc2),
        forall|v: nat| pc2.contains(v) ==> !#[trigger] writes_in(pre, v),
        forall|v: nat| pc2.contains(v) ==> !#[trigger] writes_in(call_body(k1, b1), v),
        forall|v: nat| pc2.contains(v) ==> !#[trigger] writes_in(mid, v),
        forall|v: nat| pvq.contains(v) ==> !#[trigger] writes_in(call_body(k1, b1), v),
        forall|v: nat| pvq.contains(v) ==> !#[trigger] writes_in(call_body(k2, b2), v),
        stmts_ok(mid, pvq),
        stmts_ok(call_body(k2, b2), pvq),
        stmts_ok(q, pvq),
        chs.len() == pre.len() + call_body(k1, b1).len() + (mid.len() + call_body(k2, b2).len()
            + q.len()),
        failed(run(init_cfg(), pre + (call_body(k1, b1) + (mid + (call_body(k2, b2) + q))), chs)),
    ensures
        exists|chs2: Seq<Ch>| chs2.len() == chs.len() && #[trigger] two_reports(k1, b1, f1, k2, b2, f2,
            pvq, pre, mid, q, chs2),
{
    let t1 = Top { mid: pre, k: k1, body: b1, fresh: f1, pv: pv1, pc: pc1 };
    let t2 = Top { mid: mid, k: k2, body: b2, fresh: f2, pv: pv2, pc: pc2 };
    let ts = seq![t1, t2];
    let c1s = call_body(k1, b1);
    let c2s = call_body(k2, b2);
    let n = pre.len() as int;
    let m = n + c1s.len();
    let nl = chs.len() - m;
    let sef = bridge_sef(k2, b2, f2, c1s, c2s, mid, q, pvq, nl);
    assert(ts[0] == t1 && ts[1] == t2 && ts.len() == 2);
    assert(ts.drop_first() =~= seq![t2]);
    assert(seq![t2].drop_first() =~= Seq::<Top>::empty());
    assert(tops_seq(Seq::<Top>::empty(), q) == q);
    assert(tops_seq(seq![t2], q) == mid + (c2s + q));
    assert(tops_seq(ts, q) == pre + (c1s + (mid + (c2s + q))));
    // `tops_wf1` from the hypotheses.
    assert forall|i: int, x: nat| 0 <= i < ts.len() && #[trigger] ts[i].pc.contains(x) implies
        free_before(ts, i, x) by {
        if i == 0 {
            assert forall|j: int| 0 <= j <= i implies !#[trigger] writes_in(ts[j].mid, x) by {}
        } else {
            assert forall|j: int| 0 <= j <= i implies !#[trigger] writes_in(ts[j].mid, x) by {
                if j == 0 {
                    assert(ts[0].mid == pre);
                } else {
                    assert(ts[1].mid == mid);
                }
            }
            assert forall|j: int| 0 <= j < i implies !#[trigger] writes_in(call_body(ts[j].k,
                ts[j].body), x) by {
                assert(j == 0);
            }
        }
    }
    assert forall|i: int, x: nat| 0 <= i < ts.len() && pvq.contains(x) implies !#[trigger] writes_in(
        call_body(ts[i].k, ts[i].body), x) by {
        if i == 0 {
            assert(!writes_in(c1s, x));
        } else {
            assert(!writes_in(c2s, x));
        }
    }
    assert(tops_wf1(ts, q, pvq));
    // The pointer states are ones the code may keep.
    assert forall|i: int, s2: Cfg, h: Seq<Ch>| 0 <= i < 0 + ts.len() implies leave_env(call_body(ts[i
        - 0].k, ts[i - 0].body), s2, #[trigger] sef(i, s2, h), pvq) by {
        if i == 0 {
            lemma_forget_writes(c1s, s2, pvq);
            if exists|se: Map<nat, SPtr>| #[trigger] bad_se(k2, b2, f2, c1s, mid, q, pvq, nl, s2, se) {
                let se = choose|se: Map<nat, SPtr>| #[trigger] bad_se(k2, b2, f2, c1s, mid, q, pvq, nl,
                    s2, se);
                assert(sef(i, s2, h) == se);
            }
        } else {
            lemma_forget_writes(c2s, s2, pvq);
            assert(sef(i, s2, h) == forget_writes(c2s, s2.env));
        }
    }
    assert(sef_ok(ts, pvq, sef, 0));
    theorem_after_call_tops(ts, q, pvq, chs, sef);
    let chs2 = choose|chs2: Seq<Ch>| chs2.len() == chs.len() && #[trigger] tops_reports(ts, init_cfg(),
        q, pvq, chs2, sef, 0, Seq::empty());
    // The choices give `two_reports`.
    let ne = k1.cv.len() as int;
    let nb = b1.len() as int;
    let cm = chs2.subrange(0, m);
    assert(cm.subrange(0, n) =~= chs2.subrange(0, n));
    assert(cm.subrange(n, n + ne) =~= chs2.subrange(n, n + ne));
    assert(cm.subrange(n + ne, n + ne + nb) =~= chs2.subrange(n + ne, n + ne + nb));
    assert(cm.subrange(n + ne + nb, cm.len() as int) =~= chs2.subrange(n + ne + nb, m));
    assert(cm =~= chs2.subrange(0, n) + chs2.subrange(n, m));
    lemma_run_append(init_cfg(), pre, c1s, chs2.subrange(0, n), chs2.subrange(n, m));
    if !two_reports(k1, b1, f1, k2, b2, f2, pvq, pre, mid, q, chs2) {
        let s2 = run(init_cfg(), pre, chs2.subrange(0, n))->Ok_0;
        let h2 = Seq::<Ch>::empty() + chs2.subrange(0, m);
        assert(run(init_cfg(), pre, chs2.subrange(0, n)) is Ok);
        assert(run(s2, c1s, chs2.subrange(n, m)) is Ok);
        assert(tops_reports(seq![t2], mk(s2.m, sef(0, s2, h2)), q, pvq, chs2.subrange(m, chs2.len()
            as int), sef, 1int, h2));
        assert(later_reports(k2, b2, f2, mk(s2.m, sef(0, s2, h2)), mid, q, pvq, chs2.subrange(m,
            chs2.len() as int)));
        // Some pointer state has no choices of the rest that report.
        assert(!(forall|se: Map<nat, SPtr>| #[trigger] leave_env(c1s, s2, se, pvq) ==> exists|chs3: Seq<
            Ch>| chs3.len() == chs2.len() - m && #[trigger] later_reports(k2, b2, f2, mk(s2.m, se), mid,
            q, pvq, chs3)));
        let seb = choose|se: Map<nat, SPtr>| !(#[trigger] leave_env(c1s, s2, se, pvq) ==> exists|chs3:
            Seq<Ch>| chs3.len() == chs2.len() - m && #[trigger] later_reports(k2, b2, f2, mk(s2.m, se),
            mid, q, pvq, chs3));
        assert(bad_se(k2, b2, f2, c1s, mid, q, pvq, nl, s2, seb));
        let se0 = sef(0, s2, h2);
        assert(bad_se(k2, b2, f2, c1s, mid, q, pvq, nl, s2, se0));
        assert(chs2.subrange(m, chs2.len() as int).len() == nl);
        assert(false);
    }
}

// =============================================================================================
// Part 3. The post-mode rule: a top-level call in post mode fails as undecided
// =============================================================================================
//
// The code checks it in `watched_fp_enter`: at a top-level call of the proof's target, when
// `watched_fp_after_call_enter` returns `true` (an earlier top-level call touched the tracked byte or
// allocated its object: the `FpAfterCall` flags' `post`), it fails as undecided, before the havoc. The
// code's harness then ends, for Kani's verdict, at that call's entry with an undecided statement
// (`Wild`). The call is the first one after a call that leaves post mode (`first_post`); that this
// is the code's condition is `theorem_post_rule_code` (watched_stub_code.rs, annotated build).

/// Whether call `i` leaves the harness in post mode: it touches the byte, or allocates the tracked
/// object (`al`, which the model's statements do not show; `theorem_after_call_code_decision`).
pub open spec fn leaves_post(ts: Seq<Top>, al: Seq<bool>, i: int) -> bool {
    touched(call_body(ts[i].k, ts[i].body)) || al[i]
}

/// The first call from `i` on, before the last, that leaves post mode; the last call if none.
pub open spec fn first_post(ts: Seq<Top>, al: Seq<bool>, i: int) -> int
    decreases ts.len() - i,
{
    if i >= ts.len() - 1 {
        ts.len() - 1
    } else if leaves_post(ts, al, i) {
        i
    } else {
        first_post(ts, al, i + 1)
    }
}

pub proof fn lemma_first_post(ts: Seq<Top>, al: Seq<bool>, i: int)
    requires 0 <= i <= ts.len() - 1,
    ensures
        i <= first_post(ts, al, i) <= ts.len() - 1,
        forall|k: int| i <= k < first_post(ts, al, i) ==> !#[trigger] leaves_post(ts, al, k),
        first_post(ts, al, i) < ts.len() - 1 ==> leaves_post(ts, al, first_post(ts, al, i)),
    decreases ts.len() - i,
{
    if i < ts.len() - 1 && !leaves_post(ts, al, i) {
        lemma_first_post(ts, al, i + 1);
    }
}

/// The harness as the code runs it with the rule: where a call before the last leaves post mode
/// (call `j`), the calls up to `j`, then call `j + 1`'s `mid`, then that call's entry, where the
/// rule fails; the whole harness otherwise.
pub open spec fn rule_cut(ts: Seq<Top>, q: Seq<Stmt>, al: Seq<bool>) -> (Seq<Top>, Seq<Stmt>) {
    let j = first_post(ts, al, 0);
    if j < ts.len() - 1 {
        (ts.take(j + 1), ts[j + 1].mid + seq![Stmt::Wild])
    } else {
        (ts, q)
    }
}

/// What Kani reports of the harness with the rule: `tops_reports` of the harness as the code
/// runs it.
pub open spec fn ruled_reports(ts: Seq<Top>, q: Seq<Stmt>, pvq: ISet<nat>, al: Seq<bool>, chs: Seq<
    Ch>, sef: spec_fn(int, Cfg, Seq<Ch>) -> Map<nat, SPtr>) -> bool {
    let ts2 = rule_cut(ts, q, al).0;
    let q2 = rule_cut(ts, q, al).1;
    chs.len() == tops_seq(ts2, q2).len() && tops_reports(ts2, init_cfg(), q2, pvq, chs, sef, 0,
        Seq::empty())
}

/// `tops_wf1` without the clause that every call but the last touches nothing.
pub open spec fn tops_wf1_any(ts: Seq<Top>, q: Seq<Stmt>, pvq: ISet<nat>) -> bool {
    &&& forall|i: int| 0 <= i < ts.len() ==> call_wf((#[trigger] ts[i]).k, ts[i].body, ts[i].pv)
    &&& forall|i: int| 1 <= i < ts.len() ==> stmts_ok((#[trigger] ts[i]).mid, pvq)
    &&& forall|i: int| 1 <= i < ts.len() ==> stmts_ok(call_body((#[trigger] ts[i]).k, ts[i].body),
        pvq)
    &&& stmts_ok(q, pvq)
    &&& forall|i: int| 0 <= i < ts.len() ==> ends_in(call_body((#[trigger] ts[i]).k, ts[i].body),
        ts[i].pc)
    &&& forall|i: int, x: nat| 0 <= i < ts.len() && #[trigger] ts[i].pc.contains(x) ==> free_before(
        ts, i, x)
    &&& forall|i: int, x: nat| 0 <= i < ts.len() && pvq.contains(x) ==> !#[trigger] writes_in(
        call_body(ts[i].k, ts[i].body), x)
}

/// The harness is its calls, then the rest.
pub proof fn lemma_tops_seq_q(ts: Seq<Top>, q: Seq<Stmt>)
    ensures tops_seq(ts, q) == tops_seq(ts, Seq::empty()) + q,
    decreases ts.len(),
{
    if ts.len() == 0 {
        assert(Seq::<Stmt>::empty() + q =~= q);
    } else {
        let t = ts[0];
        let cc = call_body(t.k, t.body);
        lemma_tops_seq_q(ts.drop_first(), q);
        let a = tops_seq(ts.drop_first(), Seq::empty());
        assert(t.mid + (cc + (a + q)) =~= (t.mid + (cc + a)) + q);
    }
}

/// A run whose last statement is `Wild` does not end well.
pub proof fn lemma_run_wild(c: Cfg, ss: Seq<Stmt>, chs: Seq<Ch>)
    requires chs.len() == ss.len() + 1,
    ensures failed(run(c, ss + seq![Stmt::Wild], chs)),
{
    let n = ss.len() as int;
    assert(chs =~= chs.subrange(0, n) + chs.subrange(n, n + 1));
    lemma_run_append(c, ss, seq![Stmt::Wild], chs.subrange(0, n), chs.subrange(n, n + 1));
    if let SOut::Ok(c1) = run(c, ss, chs.subrange(0, n)) {
        lemma_run_one(c1, Stmt::Wild, chs[n]);
        assert(chs.subrange(n, n + 1) =~= seq![chs[n]]);
    }
}

/// The cut harness meets `theorem_after_call_tops`'s hypotheses.
pub proof fn lemma_rule_cut_wf(ts: Seq<Top>, q: Seq<Stmt>, pvq: ISet<nat>, al: Seq<bool>, sef: spec_fn(
    int, Cfg, Seq<Ch>) -> Map<nat, SPtr>)
    requires
        ts.len() > 0,
        al.len() == ts.len(),
        tops_wf1_any(ts, q, pvq),
        sef_ok(ts, pvq, sef, 0),
    ensures
        rule_cut(ts, q, al).0.len() > 0,
        tops_wf1(rule_cut(ts, q, al).0, rule_cut(ts, q, al).1, pvq),
        sef_ok(rule_cut(ts, q, al).0, pvq, sef, 0),
{
    lemma_first_post(ts, al, 0);
    let j = first_post(ts, al, 0);
    let ts2 = rule_cut(ts, q, al).0;
    let q2 = rule_cut(ts, q, al).1;
    if j < ts.len() - 1 {
        assert(ts2 == ts.take(j + 1));
        assert(q2 == ts[j + 1].mid + seq![Stmt::Wild]);
        assert forall|i: int| 0 <= i < ts2.len() implies #[trigger] ts2[i] == ts[i] by {}
        assert(stmts_ok(ts[j + 1].mid, pvq));
        assert forall|i: int| 0 <= i < q2.len() implies stmt_ok(#[trigger] q2[i], pvq) by {
            if i < ts[j + 1].mid.len() {
                assert(q2[i] == ts[j + 1].mid[i]);
            } else {
                assert(q2[i] == Stmt::Wild);
            }
        }
        assert forall|i: int| 0 <= i < ts2.len() implies call_wf((#[trigger] ts2[i]).k, ts2[i].body,
            ts2[i].pv) by {
            assert(ts2[i] == ts[i]);
        }
        assert forall|i: int| 1 <= i < ts2.len() implies stmts_ok((#[trigger] ts2[i]).mid, pvq) by {
            assert(ts2[i] == ts[i]);
        }
        assert forall|i: int| 1 <= i < ts2.len() implies stmts_ok(call_body((#[trigger] ts2[i]).k,
            ts2[i].body), pvq) by {
            assert(ts2[i] == ts[i]);
        }
        assert forall|i: int| 0 <= i < ts2.len() implies ends_in(call_body((#[trigger] ts2[i]).k,
            ts2[i].body), ts2[i].pc) by {
            assert(ts2[i] == ts[i]);
        }
        assert forall|i: int, x: nat| 0 <= i < ts2.len() && #[trigger] ts2[i].pc.contains(x) implies
            free_before(ts2, i, x) by {
            assert(ts2[i] == ts[i]);
            assert(ts[i].pc.contains(x));
            assert(free_before(ts, i, x));
            assert forall|k: int| 0 <= k <= i implies !#[trigger] writes_in(ts2[k].mid, x) by {
                assert(ts2[k] == ts[k]);
                assert(!writes_in(ts[k].mid, x));
            }
            assert forall|k: int| 0 <= k < i implies !#[trigger] writes_in(call_body(ts2[k].k,
                ts2[k].body), x) by {
                assert(ts2[k] == ts[k]);
                assert(!writes_in(call_body(ts[k].k, ts[k].body), x));
            }
        }
        assert forall|i: int, x: nat| 0 <= i < ts2.len() && pvq.contains(x) implies !#[trigger] writes_in(
            call_body(ts2[i].k, ts2[i].body), x) by {
            assert(ts2[i] == ts[i]);
            assert(!writes_in(call_body(ts[i].k, ts[i].body), x));
        }
        assert forall|i: int| 0 <= i < ts2.len() - 1 implies !touched(call_body((#[trigger] ts2[i]).k,
            ts2[i].body)) by {
            assert(ts2[i] == ts[i]);
            assert(!leaves_post(ts, al, i));
        }
        assert forall|i: int, s2: Cfg, h: Seq<Ch>| 0 <= i < 0 + ts2.len() implies leave_env(call_body(
            ts2[i - 0].k, ts2[i - 0].body), s2, #[trigger] sef(i, s2, h), pvq) by {
            assert(ts2[i - 0] == ts[i - 0]);
        }
    } else {
        assert forall|i: int| 0 <= i < ts.len() - 1 implies !touched(call_body((#[trigger] ts[i]).k,
            ts[i].body)) by {
            assert(!leaves_post(ts, al, i));
        }
    }
}

/// **The post-mode rule makes the harness undecided where an earlier call left post mode.** If a
/// call before the last touches the byte or allocates its object, Kani reports a failure: the
/// code's harness fails at the next call's entry at the latest (the rule), or earlier as Kani
/// reports.
pub proof fn theorem_post_rule_undecided(ts: Seq<Top>, q: Seq<Stmt>, pvq: ISet<nat>, al: Seq<bool>,
    sef: spec_fn(int, Cfg, Seq<Ch>) -> Map<nat, SPtr>)
    requires
        ts.len() > 0,
        al.len() == ts.len(),
        tops_wf1_any(ts, q, pvq),
        sef_ok(ts, pvq, sef, 0),
        first_post(ts, al, 0) < ts.len() - 1,
    ensures exists|chs2: Seq<Ch>| #[trigger] ruled_reports(ts, q, pvq, al, chs2, sef),
{
    lemma_rule_cut_wf(ts, q, pvq, al, sef);
    let j = first_post(ts, al, 0);
    let ts2 = rule_cut(ts, q, al).0;
    let mid = ts[j + 1].mid;
    let q2 = rule_cut(ts, q, al).1;
    assert(q2 == mid + seq![Stmt::Wild]);
    lemma_tops_seq_q(ts2, q2);
    let a = tops_seq(ts2, Seq::empty());
    assert(tops_seq(ts2, q2) =~= (a + mid) + seq![Stmt::Wild]);
    let chs0 = nos(tops_seq(ts2, q2).len());
    lemma_run_wild(init_cfg(), a + mid, chs0);
    theorem_after_call_tops(ts2, q2, pvq, chs0, sef);
    let chs2 = choose|chs2: Seq<Ch>| chs2.len() == chs0.len() && #[trigger] tops_reports(ts2, init_cfg(),
        q2, pvq, chs2, sef, 0, Seq::empty());
    assert(ruled_reports(ts, q, pvq, al, chs2, sef));
}

/// **`theorem_after_call` for every harness, with the post-mode rule.** A footprint proof's harness with
/// any number of top-level calls of the target, touching the byte or not: if a run of it fails (any
/// slot), Kani reports a failure (`ruled_reports`). Where no call before the last leaves post mode,
/// that is `theorem_after_call_tops`; otherwise the rule fails the harness at the call after the first that
/// does (`theorem_post_rule_undecided`). So every harness Kani passes is one `theorem_after_call_tops`
/// covers, or has no failing run.
pub proof fn theorem_after_call_ruled(ts: Seq<Top>, q: Seq<Stmt>, pvq: ISet<nat>, al: Seq<bool>,
    chs: Seq<Ch>, sef: spec_fn(int, Cfg, Seq<Ch>) -> Map<nat, SPtr>)
    requires
        ts.len() > 0,
        al.len() == ts.len(),
        tops_wf1_any(ts, q, pvq),
        sef_ok(ts, pvq, sef, 0),
        chs.len() == tops_seq(ts, q).len(),
        failed(run(init_cfg(), tops_seq(ts, q), chs)),
    ensures exists|chs2: Seq<Ch>| #[trigger] ruled_reports(ts, q, pvq, al, chs2, sef),
{
    lemma_first_post(ts, al, 0);
    if first_post(ts, al, 0) < ts.len() - 1 {
        theorem_post_rule_undecided(ts, q, pvq, al, sef);
    } else {
        lemma_rule_cut_wf(ts, q, pvq, al, sef);
        assert(rule_cut(ts, q, al) == (ts, q));
        theorem_after_call_tops(ts, q, pvq, chs, sef);
        let chs2 = choose|chs2: Seq<Ch>| chs2.len() == chs.len() && #[trigger] tops_reports(ts,
            init_cfg(), q, pvq, chs2, sef, 0, Seq::empty());
        assert(ruled_reports(ts, q, pvq, al, chs2, sef));
    }
}

// =============================================================================================
// Part 2. Any number of inner calls per frame
// =============================================================================================
//
// Frame `p`, where it recurses, runs `segs(p)[0]`, the call of frame `kids(p)[0]`, `segs(p)[1]`,
// ..., the call of frame `kids(p)[n - 1]`, `segs(p)[n]`, with `n = kids(p).len()`; where it does
// not (`leaf(p)`), its base body. A chain is `kids(p) = [p + 1]`; tree recursion with two inner
// calls is `kids(p) = [2p + 1, 2p + 2]`.

/// Frame `p`'s body from its `i`-th segment on, each inner frame's body unfolded `e` times (at 0,
/// or where the inner frame does not recurse, its base body).
pub open spec fn ufr(kf: spec_fn(nat) -> Call, kids: spec_fn(nat) -> Seq<nat>, segs: spec_fn(nat)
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
            ufr(kf, kids, segs, base, leaf, c, 0, (e - 1) as nat)
        };
        segs(p)[i as int] + (call_body(kf(c), cb) + ufr(kf, kids, segs, base, leaf, p, i + 1, e))
    }
}

/// Frame `p`'s body with the recursion unfolded `d` times: the real execution's body is the
/// unfolding to its height.
pub open spec fn uf(kf: spec_fn(nat) -> Call, kids: spec_fn(nat) -> Seq<nat>, segs: spec_fn(nat)
    -> Seq<Seq<Stmt>>, base: spec_fn(nat) -> Seq<Stmt>, leaf: spec_fn(nat) -> bool, p: nat, d: nat)
    -> Seq<Stmt> {
    if d == 0 || leaf(p) {
        base(p)
    } else {
        ufr(kf, kids, segs, base, leaf, p, 0, (d - 1) as nat)
    }
}

/// Frame `p`'s body from its `i`-th segment on with every inner call stubbed: from 0, the body
/// the proof with inner stubs checks where the frame recurses.
pub open spec fn sfr(kf: spec_fn(nat) -> Call, kids: spec_fn(nat) -> Seq<nat>, segs: spec_fn(nat)
    -> Seq<Seq<Stmt>>, p: nat, i: nat) -> Seq<Stmt>
    decreases kids(p).len() - i,
{
    if i >= kids(p).len() {
        segs(p)[kids(p).len() as int]
    } else {
        segs(p)[i as int] + (call_stub_g(kf(kids(p)[i as int])) + sfr(kf, kids, segs, p, i + 1))
    }
}

/// Frame `p`'s body up to its `i`-th segment, the inner calls before it stubbed.
pub open spec fn spfx(kf: spec_fn(nat) -> Call, kids: spec_fn(nat) -> Seq<nat>, segs: spec_fn(nat)
    -> Seq<Seq<Stmt>>, p: nat, i: nat) -> Seq<Stmt>
    decreases i,
{
    if i == 0 {
        Seq::empty()
    } else {
        spfx(kf, kids, segs, p, (i - 1) as nat) + (segs(p)[i - 1] + call_stub_g(kf(kids(p)[i - 1])))
    }
}

/// `theorem_nested`'s shape conditions for replacing the stub of the inner call `ki` between `pre`
/// and `cont` by its body `body_i`.
pub open spec fn nested_ok(ko: Call, ki: Call, body_i: Seq<Stmt>, fi: bool, fo: bool, pv: ISet<nat>,
    pvo: ISet<nat>, pre: Seq<Stmt>, cont: Seq<Stmt>) -> bool {
    &&& call_wf(ki, body_i, pv)
    &&& no_frees(ki)
    &&& prot_closed(body_i)
    &&& stmts_ok(cont, pv)
    &&& fi ==> fo
    &&& fi ==> (no_retag(seg_e(ko)) && no_retag(pre))
    &&& call_wf(ko, pre + (call_stub_g(ki) + cont), pvo)
}

/// The conditions at frame `p`'s inner call `i`, its inner frames unfolded `e` times: the calls
/// before it stubbed, the ones after it unfolded (the replacements go from the last call to the
/// first).
pub open spec fn rep_ok(kf: spec_fn(nat) -> Call, kids: spec_fn(nat) -> Seq<nat>, segs: spec_fn(nat)
    -> Seq<Seq<Stmt>>, base: spec_fn(nat) -> Seq<Stmt>, leaf: spec_fn(nat) -> bool, fr: spec_fn(nat)
    -> bool, pv: spec_fn(nat) -> ISet<nat>, pvo: spec_fn(nat) -> ISet<nat>, p: nat, i: nat, e: nat)
    -> bool {
    let c = kids(p)[i as int];
    nested_ok(kf(p), kf(c), uf(kf, kids, segs, base, leaf, c, e), fr(c), fr(p), pv(p), pvo(p), spfx(kf,
        kids, segs, p, i) + segs(p)[i as int], ufr(kf, kids, segs, base, leaf, p, i + 1, e))
}

pub open spec fn leveln_ok(kf: spec_fn(nat) -> Call, kids: spec_fn(nat) -> Seq<nat>, segs: spec_fn(
    nat) -> Seq<Seq<Stmt>>, base: spec_fn(nat) -> Seq<Stmt>, leaf: spec_fn(nat) -> bool, fr: spec_fn(
    nat) -> bool, pv: spec_fn(nat) -> ISet<nat>, pvo: spec_fn(nat) -> ISet<nat>, p: nat, e: nat) -> bool {
    forall|i: nat| i < kids(p).len() ==> #[trigger] rep_ok(kf, kids, segs, base, leaf, fr, pv, pvo, p,
        i, e)
}

/// The stubbed prefix and the stubbed rest make the stubbed body.
pub proof fn lemma_spfx_sfr(kf: spec_fn(nat) -> Call, kids: spec_fn(nat) -> Seq<nat>, segs: spec_fn(
    nat) -> Seq<Seq<Stmt>>, p: nat, i: nat)
    requires i <= kids(p).len(),
    ensures spfx(kf, kids, segs, p, i) + sfr(kf, kids, segs, p, i) == sfr(kf, kids, segs, p, 0),
    decreases i,
{
    if i == 0 {
        assert(Seq::<Stmt>::empty() + sfr(kf, kids, segs, p, 0) =~= sfr(kf, kids, segs, p, 0));
    } else {
        let j = (i - 1) as nat;
        lemma_spfx_sfr(kf, kids, segs, p, j);
        let a = spfx(kf, kids, segs, p, j);
        let s = segs(p)[j as int];
        let st = call_stub_g(kf(kids(p)[j as int]));
        let r = sfr(kf, kids, segs, p, i);
        assert(spfx(kf, kids, segs, p, i) == a + (s + st));
        assert(sfr(kf, kids, segs, p, j) == s + (st + r));
        assert((a + (s + st)) + r =~= a + (s + (st + r)));
    }
}

/// Frame `p`'s inner calls from the `i`-th on replaced by their bodies, the last first: if the
/// stubbed body's proof passed, each inner body meets its obligation, and the conditions hold at
/// each replacement, the body with the calls before `i` stubbed and the rest unfolded meets the
/// frame's obligation.
#[verifier::spinoff_prover]
pub proof fn lemma_rep_n(kf: spec_fn(nat) -> Call, kids: spec_fn(nat) -> Seq<nat>, segs: spec_fn(nat)
    -> Seq<Seq<Stmt>>, base: spec_fn(nat) -> Seq<Stmt>, leaf: spec_fn(nat) -> bool, fr: spec_fn(nat)
    -> bool, pv: spec_fn(nat) -> ISet<nat>, pvo: spec_fn(nat) -> ISet<nat>, p: nat, i: nat, e: nat)
    requires
        i <= kids(p).len(),
        proof_ok(kf(p), sfr(kf, kids, segs, p, 0), fr(p)),
        forall|j: nat| i <= j < kids(p).len() ==> #[trigger] proof_ok(kf(kids(p)[j as int]), uf(kf, kids,
            segs, base, leaf, kids(p)[j as int], e), fr(kids(p)[j as int])),
        forall|j: nat| i <= j < kids(p).len() ==> #[trigger] rep_ok(kf, kids, segs, base, leaf, fr, pv,
            pvo, p, j, e),
    ensures
        proof_ok(kf(p), spfx(kf, kids, segs, p, i) + ufr(kf, kids, segs, base, leaf, p, i, e), fr(p)),
    decreases kids(p).len() - i,
{
    lemma_spfx_sfr(kf, kids, segs, p, i);
    if i == kids(p).len() {
        assert(ufr(kf, kids, segs, base, leaf, p, i, e) == sfr(kf, kids, segs, p, i));
    } else {
        lemma_rep_n(kf, kids, segs, base, leaf, fr, pv, pvo, p, i + 1, e);
        let c = kids(p)[i as int];
        let a = spfx(kf, kids, segs, p, i);
        let s = segs(p)[i as int];
        let pre = a + s;
        let cont = ufr(kf, kids, segs, base, leaf, p, i + 1, e);
        let cb = uf(kf, kids, segs, base, leaf, c, e);
        let st = call_stub_g(kf(c));
        assert(spfx(kf, kids, segs, p, i + 1) == a + (s + st));
        assert((a + (s + st)) + cont =~= pre + (st + cont));
        assert(rep_ok(kf, kids, segs, base, leaf, fr, pv, pvo, p, i, e));
        assert(proof_ok(kf(c), cb, fr(c)));
        theorem_nested(kf(p), kf(c), cb, fr(c), fr(p), pv(p), pvo(p), pre, cont);
        assert(ufr(kf, kids, segs, base, leaf, p, i, e) == s + (call_body(kf(c), cb) + cont));
        assert(pre + (call_body(kf(c), cb) + cont) =~= a + (s + (call_body(kf(c), cb) + cont)));
    }
}

/// **Recursion for any number of inner calls per frame.** If the proof with inner stubs passed for
/// every frame's call (`proof_ok` of the body with every inner call stubbed where the frame
/// recurses, and of its base body), and the frames meet `theorem_nested`'s conditions at each
/// replacement (`leveln_ok`), every frame's body unfolded to any depth meets the footprint's
/// obligation: whatever the number of inner calls of each frame and the depths of its branches.
pub proof fn theorem_rec_treen(kf: spec_fn(nat) -> Call, kids: spec_fn(nat) -> Seq<nat>, segs: spec_fn(
    nat) -> Seq<Seq<Stmt>>, base: spec_fn(nat) -> Seq<Stmt>, leaf: spec_fn(nat) -> bool, fr: spec_fn(
    nat) -> bool, pv: spec_fn(nat) -> ISet<nat>, pvo: spec_fn(nat) -> ISet<nat>, p: nat, d: nat)
    requires
        forall|x: nat| #[trigger] proof_ok(kf(x), base(x), fr(x)),
        forall|x: nat| !leaf(x) ==> #[trigger] proof_ok(kf(x), sfr(kf, kids, segs, x, 0), fr(x)),
        forall|x: nat, e: nat| !leaf(x) ==> #[trigger] leveln_ok(kf, kids, segs, base, leaf, fr, pv, pvo,
            x, e),
    ensures proof_ok(kf(p), uf(kf, kids, segs, base, leaf, p, d), fr(p)),
    decreases d,
{
    if d == 0 || leaf(p) {
        assert(proof_ok(kf(p), base(p), fr(p)));
    } else {
        let e = (d - 1) as nat;
        assert forall|j: nat| 0 <= j < kids(p).len() implies #[trigger] proof_ok(kf(kids(p)[j as int]),
            uf(kf, kids, segs, base, leaf, kids(p)[j as int], e), fr(kids(p)[j as int])) by {
            theorem_rec_treen(kf, kids, segs, base, leaf, fr, pv, pvo, kids(p)[j as int], e);
        }
        assert(leveln_ok(kf, kids, segs, base, leaf, fr, pv, pvo, p, e));
        assert(proof_ok(kf(p), sfr(kf, kids, segs, p, 0), fr(p)));
        lemma_rep_n(kf, kids, segs, base, leaf, fr, pv, pvo, p, 0, e);
        assert(spfx(kf, kids, segs, p, 0) + ufr(kf, kids, segs, base, leaf, p, 0, e) =~= ufr(kf, kids,
            segs, base, leaf, p, 0, e));
    }
}

// ---------------------------------------------------------------------------------------------
// Two inner calls per frame: `theorem_rec_tree2` is the case `kids(p) = [2p + 1, 2p + 2]`
// ---------------------------------------------------------------------------------------------

pub open spec fn kids_bin() -> spec_fn(nat) -> Seq<nat> {
    |p: nat| seq![lt(p), rt(p)]
}

pub open spec fn segs_bin(pre: spec_fn(nat) -> Seq<Stmt>, mid: spec_fn(nat) -> Seq<Stmt>, cont: spec_fn(
    nat) -> Seq<Stmt>) -> spec_fn(nat) -> Seq<Seq<Stmt>> {
    |p: nat| seq![pre(p), mid(p), cont(p)]
}

/// The unfolding with two inner calls per frame is `unf2`.
pub proof fn lemma_uf_bin(kf: spec_fn(nat) -> Call, pre: spec_fn(nat) -> Seq<Stmt>, mid: spec_fn(nat)
    -> Seq<Stmt>, cont: spec_fn(nat) -> Seq<Stmt>, base: spec_fn(nat) -> Seq<Stmt>, leaf: spec_fn(nat)
    -> bool, p: nat, d: nat)
    ensures
        uf(kf, kids_bin(), segs_bin(pre, mid, cont), base, leaf, p, d) == unf2(kf, pre, mid, cont, base,
            leaf, p, d),
    decreases d,
{
    let kids = kids_bin();
    let segs = segs_bin(pre, mid, cont);
    if !(d == 0 || leaf(p)) {
        let e = (d - 1) as nat;
        lemma_uf_bin(kf, pre, mid, cont, base, leaf, lt(p), e);
        lemma_uf_bin(kf, pre, mid, cont, base, leaf, rt(p), e);
        assert(kids(p) == seq![lt(p), rt(p)]);
        assert(kids(p).len() == 2);
        assert(kids(p)[0] == lt(p) && kids(p)[1] == rt(p));
        assert(segs(p) == seq![pre(p), mid(p), cont(p)]);
        assert(segs(p)[0] == pre(p) && segs(p)[1] == mid(p) && segs(p)[2] == cont(p));
        let bl = uf(kf, kids, segs, base, leaf, lt(p), e);
        let br = uf(kf, kids, segs, base, leaf, rt(p), e);
        assert(ufr(kf, kids, segs, base, leaf, p, 2, e) == cont(p));
        assert(ufr(kf, kids, segs, base, leaf, p, 1, e) == mid(p) + (call_body(kf(rt(p)), br) + cont(p)));
        assert(ufr(kf, kids, segs, base, leaf, p, 0, e) == pre(p) + (call_body(kf(lt(p)), bl) + (mid(p)
            + (call_body(kf(rt(p)), br) + cont(p)))));
    }
}

/// The stubbed body with two inner calls per frame is `stub2`.
pub proof fn lemma_sfr_bin(kf: spec_fn(nat) -> Call, pre: spec_fn(nat) -> Seq<Stmt>, mid: spec_fn(nat)
    -> Seq<Stmt>, cont: spec_fn(nat) -> Seq<Stmt>, p: nat)
    ensures sfr(kf, kids_bin(), segs_bin(pre, mid, cont), p, 0) == stub2(kf, pre, mid, cont, p),
{
    let kids = kids_bin();
    let segs = segs_bin(pre, mid, cont);
    assert(kids(p).len() == 2 && kids(p)[0] == lt(p) && kids(p)[1] == rt(p));
    assert(segs(p)[0] == pre(p) && segs(p)[1] == mid(p) && segs(p)[2] == cont(p));
    assert(sfr(kf, kids, segs, p, 2) == cont(p));
    assert(sfr(kf, kids, segs, p, 1) == mid(p) + (call_stub_g(kf(rt(p))) + cont(p)));
    assert(sfr(kf, kids, segs, p, 0) == pre(p) + (call_stub_g(kf(lt(p))) + (mid(p) + (call_stub_g(
        kf(rt(p))) + cont(p)))));
}

/// `level2_ok` gives `leveln_ok` with two inner calls per frame.
#[verifier::spinoff_prover]
pub proof fn lemma_level_bin(kf: spec_fn(nat) -> Call, pre: spec_fn(nat) -> Seq<Stmt>, mid: spec_fn(nat)
    -> Seq<Stmt>, cont: spec_fn(nat) -> Seq<Stmt>, base: spec_fn(nat) -> Seq<Stmt>, leaf: spec_fn(nat)
    -> bool, fr: spec_fn(nat) -> bool, pv: ISet<nat>, pvo: ISet<nat>, p: nat, e: nat)
    requires level2_ok(kf, pre, mid, cont, base, leaf, fr, pv, pvo, p, e),
    ensures leveln_ok(kf, kids_bin(), segs_bin(pre, mid, cont), base, leaf, fr, |x: nat| pv, |x: nat| pvo,
        p, e),
{
    let kids = kids_bin();
    let segs = segs_bin(pre, mid, cont);
    let fpv = |x: nat| pv;
    let fpvo = |x: nat| pvo;
    assert(kids(p).len() == 2 && kids(p)[0] == lt(p) && kids(p)[1] == rt(p));
    assert(segs(p)[0] == pre(p) && segs(p)[1] == mid(p) && segs(p)[2] == cont(p));
    lemma_uf_bin(kf, pre, mid, cont, base, leaf, lt(p), e);
    lemma_uf_bin(kf, pre, mid, cont, base, leaf, rt(p), e);
    let bl = unf2(kf, pre, mid, cont, base, leaf, lt(p), e);
    let br = unf2(kf, pre, mid, cont, base, leaf, rt(p), e);
    let sl = call_stub_g(kf(lt(p)));
    let rb = call_body(kf(rt(p)), br);
    assert(ufr(kf, kids, segs, base, leaf, p, 2, e) == cont(p));
    assert(ufr(kf, kids, segs, base, leaf, p, 1, e) == mid(p) + (rb + cont(p)));
    // The left call: nothing stubbed before it.
    assert(spfx(kf, kids, segs, p, 0) + segs(p)[0] =~= pre(p));
    assert(rep_ok(kf, kids, segs, base, leaf, fr, fpv, fpvo, p, 0, e));
    // The right call: the left one stubbed before it.
    assert(spfx(kf, kids, segs, p, 1) == spfx(kf, kids, segs, p, 0) + (pre(p) + sl));
    assert(spfx(kf, kids, segs, p, 1) + segs(p)[1] =~= pre(p) + (sl + mid(p)));
    assert(rep_ok(kf, kids, segs, base, leaf, fr, fpv, fpvo, p, 1, e));
    assert forall|i: nat| i < kids(p).len() implies #[trigger] rep_ok(kf, kids, segs, base, leaf, fr, fpv,
        fpvo, p, i, e) by {
        if i == 0 {
            assert(rep_ok(kf, kids, segs, base, leaf, fr, fpv, fpvo, p, 0, e));
        } else {
            assert(i == 1);
        }
    }
}

/// **`theorem_rec_tree2` from `theorem_rec_treen`**: the general theorem covers tree recursion
/// with two inner calls per frame, under exactly its hypotheses.
pub proof fn theorem_rec_tree2_from_n(kf: spec_fn(nat) -> Call, pre: spec_fn(nat) -> Seq<Stmt>, mid:
    spec_fn(nat) -> Seq<Stmt>, cont: spec_fn(nat) -> Seq<Stmt>, base: spec_fn(nat) -> Seq<Stmt>, leaf:
    spec_fn(nat) -> bool, fr: spec_fn(nat) -> bool, pv: ISet<nat>, pvo: ISet<nat>, p: nat, d: nat)
    requires
        forall|x: nat| #[trigger] proof_ok(kf(x), base(x), fr(x)),
        forall|x: nat| !leaf(x) ==> #[trigger] proof_ok(kf(x), stub2(kf, pre, mid, cont, x), fr(x)),
        forall|x: nat, e: nat| !leaf(x) ==> #[trigger] level2_ok(kf, pre, mid, cont, base, leaf, fr,
            pv, pvo, x, e),
    ensures proof_ok(kf(p), unf2(kf, pre, mid, cont, base, leaf, p, d), fr(p)),
{
    let kids = kids_bin();
    let segs = segs_bin(pre, mid, cont);
    let fpv = |x: nat| pv;
    let fpvo = |x: nat| pvo;
    assert forall|x: nat| !leaf(x) implies #[trigger] proof_ok(kf(x), sfr(kf, kids, segs, x, 0), fr(x))
        by {
        lemma_sfr_bin(kf, pre, mid, cont, x);
        assert(proof_ok(kf(x), stub2(kf, pre, mid, cont, x), fr(x)));
    }
    assert forall|x: nat, e: nat| !leaf(x) implies #[trigger] leveln_ok(kf, kids, segs, base, leaf, fr,
        fpv, fpvo, x, e) by {
        assert(level2_ok(kf, pre, mid, cont, base, leaf, fr, pv, pvo, x, e));
        lemma_level_bin(kf, pre, mid, cont, base, leaf, fr, pv, pvo, x, e);
    }
    theorem_rec_treen(kf, kids, segs, base, leaf, fr, fpv, fpvo, p, d);
    lemma_uf_bin(kf, pre, mid, cont, base, leaf, p, d);
}

} // verus!
